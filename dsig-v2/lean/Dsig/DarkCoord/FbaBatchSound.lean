import Dsig.DarkCoord.FbaSound
import Dsig.DarkCoord.DarkMechanismAndOpt

/-! # `Dsig.DarkCoord.FbaBatchSound` — what a verified batch auction certifies

`orderR_sound`: an assignment satisfying the order template, with an order statement's
parameters (canonical header state and digest limbs, the note's bits and top, a 7-bit public
tick `p`), a 6-bit reference tick `d` and running sums `a` as inputs, opens to an `OrderOpen`
satisfying `OrderOk`, and its nine output wires are `orderStep d p op a`. `OrderOk` is every
per-order check of `dark_fba::BatchRelation::residual`: the 16-bit quantity, 6-bit tick and fill
`≤` quantity (the 16-bit `diff`); the seal of `(packed, key, salts)` from the header-state
parameters to the public digest (`sealFromR_sound`; `sealWordsNat_eq_sponge` turns it into
`sealWordsNat` of the header words when the parameters are `headerStateNat`); empty quantity `→`
packed `= 0`; the owner key `keyLo + 2^32 keyHi = note ⊕ (packed << 16 | fill)` (`key_identity`,
from the per-bit `x + n - 2nx` of `xorBit`); the fill full strictly inside `d`, zero outside `d`
and outside the public tick; and a marginal order on a closed side unfilled.

`chain_sound` folds it over `FbaSound.ChainOk`; `batchR_sound` conjoins `headR_sound` and
`FbaSound.tailR_sound` into `BatchSpec`: for some `d < 64` and openings `ops` (`OrdersOk`), the
marginal ranking holds (`Ranked`), both sides fill the volume, the volume is `min(supply, demand)`
at `d` and the maximum over every tick (`crossing_bound`), and a positive volume is cleared at the
public tick, the lowest such tick (`DarkMechanismAndOpt.monotone_crossing_lex`, through
`crossing_check`; `batchSpec_crossing` states that a verified auction passes
`checkMonotoneCrossingLex`). The statement must be `FbaStmt.Canon`: in particular fewer than `2^18`
orders, so that no 34-bit running sum wraps, and a 34-bit volume (`tape_loader::batch_tape`
refuses parameter vectors outside it). `Canon` is wider than `dark_fba::statement_shape`, which
also requires a nonempty book and the tick `64` at volume `0`; the theorem covers both.

Falsifier: `batchSpec_pins_clearing` (the book on which owner receipts admit a forged clearing admits
only the maximum-volume, lowest tick under `BatchSpec`). The Rust falsifiers over the composed tape are
in `dark_fba::tests` (forged clearings, output wires and note bits, the marginal ranking and the
empty-quantity word).
-/

namespace Dsig.DarkCoord.Fba

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Bits and xor on numbers -/

/-- `Σ_{j < m} f j`. -/
def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumR f m + f m

theorem sumR_add (f g : Nat → Nat) : ∀ m, sumR (fun j => f j + g j) m = sumR f m + sumR g m
  | 0 => rfl
  | m + 1 => by simp only [sumR, sumR_add f g m]; omega

theorem sumR_mul (c : Nat) (f : Nat → Nat) : ∀ m, sumR (fun j => c * f j) m = c * sumR f m
  | 0 => rfl
  | m + 1 => by simp only [sumR, sumR_mul c f m, Nat.mul_add]

theorem sumR_congr {f g : Nat → Nat} : ∀ m, (∀ j < m, f j = g j) → sumR f m = sumR g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumR]
    rw [sumR_congr m (fun j hj => h j (by omega)), h m (by omega)]

theorem sumR_bits_lt {a : Nat → Nat} (ha : ∀ j, a j ≤ 1) : ∀ m, sumR (fun j => 2 ^ j * a j) m < 2 ^ m
  | 0 => by simp [sumR]
  | m + 1 => by
    have ih := sumR_bits_lt ha m
    have h1 := ha m
    simp only [sumR, Nat.pow_succ]
    have : 2 ^ m * a m ≤ 2 ^ m := by
      calc 2 ^ m * a m ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ h1
        _ = 2 ^ m := Nat.mul_one _
    omega

theorem xor_split {a0 a1 b0 b1 : Nat} (k : Nat) (ha : a0 < 2 ^ k) (hb : b0 < 2 ^ k) :
    (a0 + 2 ^ k * a1) ^^^ (b0 + 2 ^ k * b1) = (a0 ^^^ b0) + 2 ^ k * (a1 ^^^ b1) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have e := Nat.mod_add_div ((a0 + 2 ^ k * a1) ^^^ (b0 + 2 ^ k * b1)) (2 ^ k)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at e
  exact e.symm

/-- Bit `j` of `x`, as `Fba.OrderStmt.params` writes the note bits. -/
def bitAt (x j : Nat) : Nat := (x >>> j) &&& 1

theorem bitAt_le (x j : Nat) : bitAt x j ≤ 1 := by
  simp only [bitAt, Nat.and_one_is_mod]; omega

theorem bitAt_div (x k j : Nat) : bitAt (x / 2 ^ k) j = bitAt x (k + j) := by
  simp only [bitAt, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem mod_pow_eq_sumR (x : Nat) : ∀ m, x % 2 ^ m = sumR (fun j => 2 ^ j * bitAt x j) m
  | 0 => by simp [sumR, Nat.mod_one]
  | m + 1 => by
    rw [Nat.mod_pow_succ, mod_pow_eq_sumR x m]
    simp only [sumR, bitAt, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

theorem sumR_xor {a b : Nat → Nat} (ha : ∀ j, a j ≤ 1) (hb : ∀ j, b j ≤ 1) :
    ∀ m, sumR (fun j => 2 ^ j * a j) m ^^^ sumR (fun j => 2 ^ j * b j) m =
      sumR (fun j => 2 ^ j * (a j ^^^ b j)) m
  | 0 => by simp [sumR]
  | m + 1 => by
    simp only [sumR]
    rw [xor_split m (sumR_bits_lt ha m) (sumR_bits_lt hb m), sumR_xor ha hb m]

/-! ## 2. Field values -/

theorem val_ofNat_lt {n : Nat} (h : n < 2 ^ 60) : (Fp61.ofNat n).val = n :=
  ofNat_val_of_lt (Nat.lt_trans h (pow_le_p61 (Nat.le_refl 60)))

theorem ofNat_inj60 {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b := by
  have := congrArg Fp61.val h
  rwa [val_ofNat_lt ha, val_ofNat_lt hb] at this

theorem ofNat_mul_ring (a b : Nat) :
    Fp61.ofNat (a * b) = CommRingOps.mul (Fp61.ofNat a) (Fp61.ofNat b) := by
  apply Fp61.ext
  simp only [CommRingOps.mul, Fp61.mul_val, Fp61.ofNat]
  exact Nat.mul_mod a b p61

theorem evalR1csLin_linAdd_ofNat {w : Nat → Fp61} {x y : R1csLin} {a b : Nat}
    (hx : evalR1csLin x w = Fp61.ofNat a) (hy : evalR1csLin y w = Fp61.ofNat b) :
    evalR1csLin (linAdd x y) w = Fp61.ofNat (a + b) := by
  rw [evalR1csLin_linAdd, hx, hy, Fp61.ofNat_add_ring]

theorem eval_linScale_ofNat {w : Nat → Fp61} {x : R1csLin} {k a : Nat}
    (hx : evalR1csLin x w = Fp61.ofNat a) :
    evalR1csLin (linScale (Fp61.ofNat k) x) w = Fp61.ofNat (k * a) := by
  rw [evalR1csLin_linScale, hx, ofNat_mul_ring]

theorem eval_linSub_ofNat {w : Nat → Fp61} {x y : R1csLin} {a b : Nat}
    (hx : evalR1csLin x w = Fp61.ofNat a) (hy : evalR1csLin y w = Fp61.ofNat b) (hba : b ≤ a) :
    evalR1csLin (linSub x y) w = Fp61.ofNat (a - b) := by
  rw [evalR1csLin_linSub, hx, hy]
  have e : Fp61.ofNat a = CommRingOps.add (Fp61.ofNat (a - b)) (Fp61.ofNat b) := by
    rw [← Fp61.ofNat_add_ring, Nat.sub_add_cancel hba]
  rw [e]
  apply LawfulCommRing.add_right_cancel (c := Fp61.ofNat b)
  exact LawfulCommRing.sub_add_cancel _ _

/-- A field difference of small numbers that is a small number: `a = b + c`. -/
theorem sub_ofNat_small {a b c : Nat} (ha : a < 2 ^ 59) (hb : b < 2 ^ 59) (hc : c < 2 ^ 59)
    (h : CommRingOps.sub (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat c) : a = b + c := by
  have hV := congrArg Fp61.val h
  have h59 : (2 : Nat) ^ 59 = 576460752303423488 := by decide
  have hp : (2 : Nat) ^ 59 < p61 := by rw [p61_val]; omega
  simp only [CommRingOps.sub, Fp61.sub_val, ofNat_val_of_lt (Nat.lt_trans ha hp),
    ofNat_val_of_lt (Nat.lt_trans hb hp), ofNat_val_of_lt (Nat.lt_trans hc hp), p61_val] at hV
  omega

theorem isBit_ofNat {w : Nat → Fp61} {l : R1csLin} (h : IsBit w l) :
    ∃ x, x ≤ 1 ∧ evalR1csLin l w = Fp61.ofNat x := by
  rcases h with h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩

theorem isBit_of_ofNat {w : Nat → Fp61} {l : R1csLin} {x : Nat} (hx : x ≤ 1)
    (h : evalR1csLin l w = Fp61.ofNat x) : IsBit w l := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

/-! ## 3. Bit forms as booleans -/

/-- A boolean as `0`/`1`. -/
def bv (p : Bool) : Nat := if p then 1 else 0

theorem bv_le (p : Bool) : bv p ≤ 1 := by cases p <;> decide

theorem isBit_bv {w : Nat → Fp61} {l : R1csLin} {p : Bool} (h : evalR1csLin l w = Fp61.ofNat (bv p)) :
    IsBit w l := isBit_of_ofNat (bv_le p) h

theorem bv_of_iff {w : Nat → Fp61} {l : R1csLin} (hb : IsBit w l) (P : Prop) [Decidable P]
    (h : evalR1csLin l w = Fp61.ofNat 1 ↔ P) : evalR1csLin l w = Fp61.ofNat (bv (decide P)) := by
  by_cases hP : P
  · simp only [bv, hP, decide_true, ite_true]; exact h.mpr hP
  · simp only [bv, hP, decide_false]
    rcases hb with h0 | h1
    · exact h0
    · exact absurd (h.mp h1) hP

theorem andBit_bv {w : Nat → Fp61} {x y : R1csLin} {b : TB} {p q : Bool}
    (h : Holds w (andBit x y b).2) (hx : evalR1csLin x w = Fp61.ofNat (bv p))
    (hy : evalR1csLin y w = Fp61.ofNat (bv q)) :
    evalR1csLin (andBit x y b).1 w = Fp61.ofNat (bv (p && q)) := by
  have hm := mulW_sound h
  simp only [andBit] at hm ⊢
  rw [hm, hx, hy]
  cases p <;> cases q <;> decide

theorem orBit_bv {w : Nat → Fp61} {x y : R1csLin} {b : TB} {p q : Bool}
    (h : Holds w (orBit x y b).2) (hx : evalR1csLin x w = Fp61.ofNat (bv p))
    (hy : evalR1csLin y w = Fp61.ofNat (bv q)) :
    evalR1csLin (orBit x y b).1 w = Fp61.ofNat (bv (p || q)) := by
  have hm := mulW_sound (x := x) (y := y) (b := b) h
  simp only [orBit, evalR1csLin_linSub, evalR1csLin_linAdd, hm, hx, hy]
  cases p <;> cases q <;> decide

theorem notBit_bv {w : Nat → Fp61} {x : R1csLin} {p : Bool}
    (hx : evalR1csLin x w = Fp61.ofNat (bv p)) :
    evalR1csLin (notBit x) w = Fp61.ofNat (bv (!p)) := by
  simp only [notBit, evalR1csLin_linSub, evalR1csLin_one, hx]
  cases p <;> decide

theorem selectVal_bv {w : Nat → Fp61} {bit yes no : R1csLin} {b : TB} {p : Bool}
    (h : Holds w (selectVal bit yes no b).2) (hb : evalR1csLin bit w = Fp61.ofNat (bv p)) :
    evalR1csLin (selectVal bit yes no b).1 w = if p then evalR1csLin yes w else evalR1csLin no w := by
  rw [selectVal_sound h (isBit_bv hb), hb]
  cases p <;> rfl

theorem ltBounded_bv {w : Nat → Fp61} {x y : R1csLin} {n : Nat} {b : TB} {A B : Nat}
    (h : Holds w (ltBounded x y n b).2) (hn : n ≤ 59)
    (hA : evalR1csLin x w = Fp61.ofNat A) (hB : evalR1csLin y w = Fp61.ofNat B)
    (hAl : A < 2 ^ n) (hBl : B < 2 ^ n) :
    evalR1csLin (ltBounded x y n b).1 w = Fp61.ofNat (bv (decide (A < B))) := by
  have s := ltBounded_sound h hn hA hB hAl hBl
  exact bv_of_iff s.1 _ s.2

/-- `1 - s - a` on exclusive booleans is the indicator of neither. -/
theorem neither_bv {w : Nat → Fp61} {s a : R1csLin} {p q : Bool} (hpq : ¬ (p = true ∧ q = true))
    (hs : evalR1csLin s w = Fp61.ofNat (bv p)) (ha : evalR1csLin a w = Fp61.ofNat (bv q)) :
    evalR1csLin (linSub (linSub R1csLin.one s) a) w = Fp61.ofNat (bv (!(p || q))) := by
  simp only [evalR1csLin_linSub, evalR1csLin_one, hs, ha]
  cases p <;> cases q <;> simp_all <;> decide

theorem plus_bv {w : Nat → Fp61} {s a : R1csLin} {p q : Bool} (hpq : ¬ (p = true ∧ q = true))
    (hs : evalR1csLin s w = Fp61.ofNat (bv p)) (ha : evalR1csLin a w = Fp61.ofNat (bv q)) :
    evalR1csLin (linAdd s a) w = Fp61.ofNat (bv (p || q)) := by
  rw [evalR1csLin_linAdd_ofNat hs ha]
  cases p <;> cases q <;> simp_all <;> decide

/-- `eqZero x y` with `x` an indicator: when it is set, `y` is zero. -/
theorem eqZero_bv {w : Nat → Fp61} {x y : R1csLin} {b : TB} {p : Bool} {Y : Nat}
    (h : Holds w (eqZero x y b)) (hx : evalR1csLin x w = Fp61.ofNat (bv p))
    (hy : evalR1csLin y w = Fp61.ofNat Y) (hY : Y < 2 ^ 60) : p = true → Y = 0 := by
  intro hp
  rcases eqZero_sound h with e | e
  · rw [hx, hp] at e; exact absurd e (by decide)
  · rw [hy] at e; exact ofNat_inj60 hY (by decide) e

/-! ## 4. The order pieces -/

theorem keeps_xorBit (x n : R1csLin) (b : TB) : Keeps b (xorBit x n b).2 := keeps_mulW _ _ _

theorem xorBit_val {w : Nat → Fp61} {x n : R1csLin} {b : TB} {X N : Nat} (h : Holds w (xorBit x n b).2)
    (hX : X ≤ 1) (hN : N ≤ 1) (hx : evalR1csLin x w = Fp61.ofNat X) (hn : evalR1csLin n w = Fp61.ofNat N) :
    evalR1csLin (xorBit x n b).1 w = Fp61.ofNat (X ^^^ N) := by
  have hm := mulW_sound (x := n) (y := x) (b := b) h
  simp only [xorBit, evalR1csLin_linSub, evalR1csLin_linAdd, evalR1csLin_linScale, hm, hx, hn]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl <;> decide

/-- The values of an xor term `(x, n, s)`. -/
def termVal (w : Nat → Fp61) (t : R1csLin × R1csLin × Nat) : Nat × Nat × Nat :=
  ((evalR1csLin t.1 w).val, (evalR1csLin t.2.1 w).val, t.2.2)

def xorNat : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (x, n, s) :: rest => 2 ^ s * (x ^^^ n) + xorNat rest

theorem xorNat_append : ∀ (l m : List (Nat × Nat × Nat)), xorNat (l ++ m) = xorNat l + xorNat m
  | [], _ => by simp [xorNat]
  | (x, n, s) :: rest, m => by
    simp only [List.cons_append, xorNat, xorNat_append rest m, Nat.add_assoc]

theorem xorNat_flatMap_range (g : Nat → List (Nat × Nat × Nat)) :
    ∀ m, xorNat ((List.range m).flatMap g) = sumR (fun j => xorNat (g j)) m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, xorNat_append, xorNat_flatMap_range g m]
    simp [sumR]

theorem keeps_xorSum : ∀ (ts : List (R1csLin × R1csLin × Nat)) (acc : R1csLin) (b : TB),
    Keeps b (xorSum ts acc b).2
  | [], _, b => Keeps.refl b
  | (x, n, _) :: rest, _, b => (keeps_xorBit x n b).trans (keeps_xorSum rest _ _)

theorem xorSum_val {w : Nat → Fp61} :
    ∀ (ts : List (R1csLin × R1csLin × Nat)) (acc : R1csLin) (b : TB) (A : Nat),
      Holds w (xorSum ts acc b).2 → (∀ t ∈ ts, IsBit w t.1 ∧ IsBit w t.2.1) →
      evalR1csLin acc w = Fp61.ofNat A →
      evalR1csLin (xorSum ts acc b).1 w = Fp61.ofNat (A + xorNat (ts.map (termVal w)))
  | [], acc, b, A, _, _, hA => by simpa [xorSum, xorNat] using hA
  | (x, n, s) :: rest, acc, b, A, hH, hB, hA => by
    obtain ⟨hx, hn⟩ := hB (x, n, s) List.mem_cons_self
    have hX := isBit_val hx
    have hN := isBit_val hn
    have hB' := xorBit_val (Holds.of_keeps (keeps_xorSum rest _ _) hH) hX hN
      (fp_eq_ofNat_val _) (fp_eq_ofNat_val _)
    have hAcc : evalR1csLin (linAdd acc (linScale (Fp61.ofNat (2 ^ s)) (xorBit x n b).1)) w =
        Fp61.ofNat (A + 2 ^ s * ((evalR1csLin x w).val ^^^ (evalR1csLin n w).val)) :=
      evalR1csLin_linAdd_ofNat hA (eval_linScale_ofNat hB')
    have := xorSum_val rest _ _ _ hH (fun t ht => hB t (List.mem_cons_of_mem _ ht)) hAcc
    simp only [xorSum, List.map_cons, termVal, xorNat] at this ⊢
    rw [this, Nat.add_assoc]

/-- `addIf` on an indicator. -/
def addB (c : Bool) (x acc : Nat) : Nat := acc + if c then x else 0

theorem keeps_addIf (bit v acc : R1csLin) (b : TB) : Keeps b (addIf bit v acc b).2 :=
  keeps_selectVal _ _ _ _

theorem addIf_val {w : Nat → Fp61} {bit v acc : R1csLin} {b : TB} {p : Bool} {V A : Nat}
    (h : Holds w (addIf bit v acc b).2) (hb : evalR1csLin bit w = Fp61.ofNat (bv p))
    (hv : evalR1csLin v w = Fp61.ofNat V) (hA : evalR1csLin acc w = Fp61.ofNat A) :
    evalR1csLin (addIf bit v acc b).1 w = Fp61.ofNat (addB p V A) := by
  have hs := selectVal_bv (yes := v) (no := R1csLin.zero) h hb
  simp only [addIf]
  cases p
  · simp only [Bool.false_eq_true, ite_false, evalR1csLin_zero] at hs
    exact evalR1csLin_linAdd_ofNat hA hs
  · simp only [ite_true, hv] at hs
    exact evalR1csLin_linAdd_ofNat hA hs

/-- Strictly inside reference tick `r`: a buy above it, a sell below it. -/
def strictB (buy : Bool) (t r : Nat) : Bool := if buy then decide (r < t) else decide (t < r)

/-- Eligible at reference tick `r`: strictly inside or at it. -/
def eligB (buy : Bool) (t r : Nat) : Bool := strictB buy t r || decide (t = r)

theorem strict_at_excl (buy : Bool) (t r : Nat) : ¬ (strictB buy t r = true ∧ decide (t = r) = true) := by
  cases buy <;> simp [strictB] <;> omega

theorem keeps_eligR (tick buy r : R1csLin) (n : Nat) (b : TB) : Keeps b (eligR tick buy r n b).2 :=
  (keeps_ltBounded _ _ _ _).trans ((keeps_ltBounded _ _ _ _).trans (keeps_selectVal _ _ _ _))

theorem eligR_val {w : Nat → Fp61} {tick buy r : R1csLin} {n : Nat} {b : TB} {T R : Nat} {B : Bool}
    (h : Holds w (eligR tick buy r n b).2) (hn : n ≤ 59)
    (hT : evalR1csLin tick w = Fp61.ofNat T) (hB : evalR1csLin buy w = Fp61.ofNat (bv B))
    (hR : evalR1csLin r w = Fp61.ofNat R) (hTl : T < 2 ^ n) (hRl : R < 2 ^ n) :
    evalR1csLin (eligR tick buy r n b).1.1 w = Fp61.ofNat (bv (strictB B T R)) ∧
    evalR1csLin (eligR tick buy r n b).1.2 w = Fp61.ofNat (bv (decide (T = R))) := by
  let higher := ltBounded r tick n b
  let lower := ltBounded tick r n higher.2
  have hS : Holds w lower.2 := Holds.of_keeps (keeps_selectVal _ _ _ _) h
  have hH : Holds w higher.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hS
  have eH := ltBounded_bv hH hn hR hT hRl hTl
  have eL := ltBounded_bv hS hn hT hR hTl hRl
  refine ⟨?_, ?_⟩
  · show evalR1csLin (selectVal buy higher.1 lower.1 lower.2).1 w = _
    rw [selectVal_bv h hB, eH, eL]
    cases B <;> rfl
  · show evalR1csLin (linSub (linSub R1csLin.one higher.1) lower.1) w = _
    have hx : ¬ (decide (R < T) = true ∧ decide (T < R) = true) := by simp; omega
    rw [neither_bv hx eH eL]
    congr 2
    by_cases h1 : R < T <;> by_cases h2 : T < R <;> by_cases h3 : T = R <;> simp_all <;> omega

theorem keeps_sideR (side at_ fill short filled closed : R1csLin) (b : TB) :
    Keeps b (sideR side at_ fill short filled closed b).2 :=
  (keeps_addIf _ _ _ _).trans ((keeps_andBit _ _ _).trans ((keeps_andBit _ _ _).trans
    ((keeps_eqZero _ _ _).trans ((keeps_andBit _ _ _).trans (keeps_orBit _ _ _)))))

/-- One side of the marginal ranking: the filled sum advances; a marginal order on a closed side
    is unfilled; the side closes after a short marginal order. -/
theorem sideR_val {w : Nat → Fp61} {side at_ fill short filled closed : R1csLin} {b : TB}
    {sd pa sh c : Bool} {F A : Nat} (h : Holds w (sideR side at_ fill short filled closed b).2)
    (hS : evalR1csLin side w = Fp61.ofNat (bv sd)) (hA : evalR1csLin at_ w = Fp61.ofNat (bv pa))
    (hF : evalR1csLin fill w = Fp61.ofNat F) (hFl : F < 2 ^ 60)
    (hSh : evalR1csLin short w = Fp61.ofNat (bv sh)) (hFi : evalR1csLin filled w = Fp61.ofNat A)
    (hC : evalR1csLin closed w = Fp61.ofNat (bv c)) :
    evalR1csLin (sideR side at_ fill short filled closed b).1.1 w = Fp61.ofNat (addB sd F A) ∧
    evalR1csLin (sideR side at_ fill short filled closed b).1.2 w =
      Fp61.ofNat (bv (c || (sd && pa && sh))) ∧
    (sd = true → pa = true → c = true → F = 0) := by
  let f := addIf side fill filled b
  let marginal := andBit side at_ f.2
  let shut := andBit marginal.1 closed marginal.2
  let b1 := eqZero shut.1 fill shut.2
  let stop := andBit marginal.1 short b1
  have hSt : Holds w stop.2 := Holds.of_keeps (keeps_orBit _ _ _) h
  have hB1 : Holds w b1 := Holds.of_keeps (keeps_andBit _ _ _) hSt
  have hSh' : Holds w shut.2 := Holds.of_keeps (keeps_eqZero _ _ _) hB1
  have hM : Holds w marginal.2 := Holds.of_keeps (keeps_andBit _ _ _) hSh'
  have hFf : Holds w f.2 := Holds.of_keeps (keeps_andBit _ _ _) hM
  have eM := andBit_bv hM hS hA
  have eSh := andBit_bv hSh' eM hC
  have eSt := andBit_bv hSt eM hSh
  have eC := orBit_bv h hC eSt
  refine ⟨addIf_val hFf hS hF hFi, ?_, ?_⟩
  · show evalR1csLin (orBit closed stop.1 stop.2).1 w = _
    rw [eC]
  · intro h1 h2 h3
    exact eqZero_bv hB1 eSh hF hFl (by simp [h1, h2, h3])

/-! ## 5. Output wires -/

theorem keeps_fbaLinEqs : ∀ (os vs : List R1csLin) (b : TB), Keeps b (linEqs os vs b)
  | _ :: os, _ :: vs, b => (keeps_linEq _ _ b).trans (keeps_fbaLinEqs os vs _)
  | [], _, b => Keeps.refl b
  | _ :: _, [], b => Keeps.refl b

theorem fbaLinEqs_sound {w : Nat → Fp61} : ∀ (os vs : List R1csLin) (b : TB),
    Holds w (linEqs os vs b) → ∀ k < min os.length vs.length,
      evalR1csLin (os.getD k R1csLin.zero) w = evalR1csLin (vs.getD k R1csLin.zero) w
  | o :: os, v :: vs, b, h, k, hk => by
    match k with
    | 0 => exact linEq_sound (Holds.of_keeps (keeps_fbaLinEqs os vs _) h)
    | k + 1 =>
      simp only [List.getD_cons_succ]
      exact fbaLinEqs_sound os vs _ h k (by simp at hk ⊢; omega)
  | [], _, _, _, k, hk => by simp at hk
  | _ :: _, [], _, _, k, hk => by simp at hk

theorem allocBases_fst : ∀ (n : Nat) (b : TB),
    (allocBases n b).1 = (List.range n).map (fun k => R1csLin.wire (b.numWires + k))
  | 0, _ => rfl
  | n + 1, b => by
    simp only [allocBases, List.range_succ_eq_map, List.map_cons, List.map_map, allocBases_fst n,
      allocBase, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    congr 1
    omega

theorem allocBases_baseRev : ∀ (n : Nat) (b : TB),
    (allocBases n b).2.baseRev = ((List.range n).map (fun k => b.numWires + k)).reverse ++ b.baseRev
  | 0, _ => rfl
  | n + 1, b => by
    simp only [allocBases, allocBases_baseRev n, allocBase, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    omega

theorem keeps_allocBases : ∀ (n : Nat) (b : TB), Keeps b (allocBases n b).2
  | 0, b => Keeps.refl b
  | n + 1, b => (keeps_allocBase b).trans (keeps_allocBases n _)

/-- A template ending in `n` fresh output wires equated with `forms`: the outputs are the forms. -/
theorem outWire_alloc {w : Nat → Fp61} (b : TB) (n : Nat) (forms : List R1csLin)
    (hl : forms.length = n) (k0 k1 : Nat)
    (h : evalR1csTape (finish (linEqs (allocBases n b).1 forms (allocBases n b).2) k0 k1) w = true) :
    Holds w b ∧ ∀ k < n,
      w (outWire (finish (linEqs (allocBases n b).1 forms (allocBases n b).2) k0 k1) n k) =
        evalR1csLin (forms.getD k R1csLin.zero) w := by
  have hH := holds_of_finish h
  refine ⟨Holds.of_keeps (keeps_allocBases n b) (Holds.of_keeps (keeps_fbaLinEqs _ _ _) hH), ?_⟩
  intro k hk
  have hE := fbaLinEqs_sound _ _ _ hH k (by rw [allocBases_length, hl]; omega)
  rw [allocBases_fst] at hE
  have hg : ((List.range n).map (fun k => R1csLin.wire (b.numWires + k))).getD k R1csLin.zero =
      R1csLin.wire (b.numWires + k) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  rw [hg, evalR1csLin_wire] at hE
  rw [← hE]
  congr 1
  simp only [outWire, finish, linEqs_baseRev, allocBases_baseRev, List.reverse_append,
    List.reverse_reverse, List.length_append, List.length_reverse, List.length_map, List.length_range]
  rw [show b.baseRev.length + n - n = b.baseRev.length by omega,
    List.drop_left' (by rw [List.length_reverse])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

/-! ## 6. Bit blocks and the owner key -/

theorem sumR_succ_bottom (f : Nat → Nat) : ∀ n, sumR f (n + 1) = f 0 + sumR (fun j => f (j + 1)) n
  | 0 => by simp [sumR]
  | n + 1 => by
    rw [sumR, sumR_succ_bottom f n]
    simp only [sumR]
    omega

theorem bitsNat_eq_sumR (w : Nat → Fp61) : ∀ xs : List R1csLin,
    bitsNat w xs = sumR (fun j => 2 ^ j * (evalR1csLin (xs.getD j R1csLin.zero) w).val) xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, sumR_succ_bottom]
    simp only [bitsNat, List.getD_cons_zero, List.getD_cons_succ, Nat.pow_zero, Nat.one_mul,
      Nat.pow_succ]
    rw [bitsNat_eq_sumR w xs]
    have := sumR_mul 2 (fun j => 2 ^ j * (evalR1csLin (xs.getD j R1csLin.zero) w).val) xs.length
    rw [← this]
    congr 1
    apply sumR_congr
    intro j _
    rw [Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]

theorem getD_bit {w : Nat → Fp61} {xs : List R1csLin} (hb : ∀ x ∈ xs, IsBit w x) (j : Nat) :
    (evalR1csLin (xs.getD j R1csLin.zero) w).val ≤ 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[j]? with
  | none => simp only [Option.getD_none, evalR1csLin_zero]; decide
  | some x => exact isBit_val (hb x (List.mem_of_getElem? h))

/-- A block of xor terms over the bits of `xs` and of `y` is `bitsNat xs ⊕ (y mod 2^|xs|)`. -/
theorem xor_block {w : Nat → Fp61} (xs : List R1csLin) (hb : ∀ x ∈ xs, IsBit w x) (y : Nat) :
    sumR (fun j => 2 ^ j * ((evalR1csLin (xs.getD j R1csLin.zero) w).val ^^^ bitAt y j)) xs.length =
      bitsNat w xs ^^^ (y % 2 ^ xs.length) := by
  rw [bitsNat_eq_sumR, mod_pow_eq_sumR, sumR_xor (getD_bit hb) (bitAt_le y)]

theorem two_pow_mul_xor_lt {a b : Nat} (k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ^^^ b < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

/-- The owner key from its two halves: `lo = (F ⊕ n₀) + 2^16 (Q ⊕ n₁)` and
    `hi = 2^7 n₄ + (T ⊕ n₂) + 2^6 (B ⊕ n₃)` over the bit fields of the note, together, are the note
    XOR the packed fill word `2^16 (Q + 2^16 T + 2^22 B) + F`. -/
theorem key_identity (note F Q T B : Nat) (hF : F < 2 ^ 16) (hQ : Q < 2 ^ 16) (hT : T < 2 ^ 6)
    (hB : B ≤ 1) :
    ((F ^^^ note % 2 ^ 16) + 2 ^ 16 * (Q ^^^ (note / 2 ^ 16) % 2 ^ 16)) +
      2 ^ 32 * (2 ^ 7 * (note / 2 ^ 39) + (T ^^^ (note / 2 ^ 32) % 2 ^ 6) +
        2 ^ 6 * (B ^^^ bitAt note 38)) =
    note ^^^ (2 ^ 16 * (Q + 2 ^ 16 * T + 2 ^ 22 * B) + F) := by
  have e0 := Nat.mod_add_div note (2 ^ 16)
  have e1 := Nat.mod_add_div (note / 2 ^ 16) (2 ^ 16)
  have e2 := Nat.mod_add_div (note / 2 ^ 32) (2 ^ 6)
  have e3 := Nat.mod_add_div (note / 2 ^ 38) 2
  have d1 : note / 2 ^ 16 / 2 ^ 16 = note / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have d2 : note / 2 ^ 32 / 2 ^ 6 = note / 2 ^ 38 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have d3 : note / 2 ^ 38 / 2 = note / 2 ^ 39 := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ 38 * 2 = 2 ^ 39 from rfl]
  rw [d1] at e1; rw [d2] at e2; rw [d3] at e3
  have b38 : bitAt note 38 = note / 2 ^ 38 % 2 := by
    simp only [bitAt, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hw : 2 ^ 16 * (Q + 2 ^ 16 * T + 2 ^ 22 * B) + F =
      F + 2 ^ 16 * (Q + 2 ^ 16 * (T + 2 ^ 6 * (B + 2 * 0))) := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
    omega
  have hn : note = note % 2 ^ 16 + 2 ^ 16 * (note / 2 ^ 16 % 2 ^ 16 + 2 ^ 16 *
      (note / 2 ^ 32 % 2 ^ 6 + 2 ^ 6 * (note / 2 ^ 38 % 2 + 2 * (note / 2 ^ 39)))) := by
    rw [e3, e2, e1, e0]
  have m0 : note % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (Nat.two_pow_pos 16)
  have m1 : note / 2 ^ 16 % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (Nat.two_pow_pos 16)
  have m2 : note / 2 ^ 32 % 2 ^ 6 < 2 ^ 6 := Nat.mod_lt _ (Nat.two_pow_pos 6)
  have m3 : note / 2 ^ 38 % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
  have hB1 : B < 2 ^ 1 := by omega
  rw [hw, b38]
  conv => rhs; rw [hn]
  rw [xor_split 16 m0 hF, xor_split 16 m1 hQ, xor_split 6 m2 hT,
    show (2 : Nat) = 2 ^ 1 from rfl, xor_split 1 m3 hB1, Nat.xor_zero]
  simp only [Nat.xor_comm F, Nat.xor_comm Q, Nat.xor_comm T, Nat.xor_comm B]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.pow_one]
  omega

/-! ## 7. What a satisfied order template means -/

/-- One order's private opening: 16-bit quantity, 6-bit tick, side, 16-bit fill, the owner key as
    two `u32` limbs, and eight salt limbs. The template does not range-check the salts: they are
    field elements, bound only through the seal. -/
structure OrderOpen where
  qty : Nat
  tick : Nat
  buy : Bool
  fill : Nat
  keyLo : Nat
  keyHi : Nat
  salts : List Nat

/-- The packed order word `qty | tick << 16 | buy << 22`. -/
def OrderOpen.packed (op : OrderOpen) : Nat := op.qty + 2 ^ 16 * op.tick + 2 ^ 22 * bv op.buy

/-- The sealed body words: `(packed, key, salt[0..4])`. -/
def OrderOpen.body (op : OrderOpen) : List (Nat × Nat) :=
  [(op.packed, 0), (op.keyLo, op.keyHi)] ++ saltPairsNat op.salts

/-- The running sums of the batch: filled (sell, buy), demand and strict demand at `d`, supply
    and strict supply at `d`, supply strictly below the public tick, and the two
    `marginal_closed` flags (sell, buy). -/
structure Acc where
  fs : Nat
  fb : Nat
  dem : Nat
  sd : Nat
  sup : Nat
  ss : Nat
  es : Nat
  cs : Bool
  cb : Bool

def Acc.zero : Acc := ⟨0, 0, 0, 0, 0, 0, 0, false, false⟩

/-- The nine interface values, in wire order. -/
def Acc.outs (a : Acc) : List Nat := [a.fs, a.fb, a.dem, a.sd, a.sup, a.ss, a.es, bv a.cs, bv a.cb]

/-- `dark_fba::BatchRelation::residual`'s update of the running sums by one order, at reference
    tick `d` and public tick `p`. -/
def orderStep (d p : Nat) (op : OrderOpen) (a : Acc) : Acc :=
  let st := strictB op.buy op.tick d
  let el := eligB op.buy op.tick d
  let at_ := decide (op.tick = d)
  let sh := decide (op.fill < op.qty)
  ⟨addB (!op.buy) op.fill a.fs, addB op.buy op.fill a.fb, addB (op.buy && el) op.qty a.dem,
   addB (op.buy && st) op.qty a.sd, addB (!op.buy && el) op.qty a.sup,
   addB (!op.buy && st) op.qty a.ss, addB (!op.buy && decide (op.tick < p)) op.qty a.es,
   a.cs || (!op.buy && at_ && sh), a.cb || (op.buy && at_ && sh)⟩

/-- An order statement with canonical limbs (`8` `u32` header limbs + `13` digest limbs). -/
def OrderStmt.Canon (o : OrderStmt) : Prop :=
  o.state.length = 8 ∧ o.digest.length = 13 ∧ (∀ x ∈ o.state, x < p61) ∧
    (∀ x ∈ o.digest, x < p61) ∧ o.note < 2 ^ 64

/-- **What one satisfied order means** (`residual`'s per-order checks): the opening is in range;
    it is sealed to the public digest under `TurboSHAKE256`; an empty quantity forces
    the packed word to zero; the fill is at most the quantity; the owner key is the public note XOR
    the packed fill word; the fill is the quantity strictly inside `d`, zero outside `d` and
    outside the public tick `p`; and a marginal order (at `d`) on a side already closed by an
    earlier short marginal order is unfilled. -/
def OrderOk (o : OrderStmt) (p d : Nat) (a : Acc) (op : OrderOpen) : Prop :=
  op.qty < 2 ^ 16 ∧ op.tick < 2 ^ 6 ∧ op.fill ≤ op.qty ∧ op.salts.length = 8 ∧
  (∀ l < 13, o.digest.getD l 0 =
    atNat (sealLimbsNat o.state (pairsFlat op.body)) l) ∧
  (op.qty = 0 → op.packed = 0) ∧
  op.keyLo < 2 ^ 32 ∧ op.keyHi < 2 ^ 32 ∧
  op.keyLo + 2 ^ 32 * op.keyHi = o.note ^^^ (2 ^ 16 * op.packed + op.fill) ∧
  (strictB op.buy op.tick d = true → op.fill = op.qty) ∧
  (eligB op.buy op.tick d = false → op.fill = 0) ∧
  (eligB op.buy op.tick p = false → op.fill = 0) ∧
  (op.tick = d → (if op.buy then a.cb else a.cs) = true → op.fill = 0)

theorem getD_lt_of_mem {l : List Nat} {B : Nat} (hB : 0 < B) (h : ∀ x ∈ l, x < B) (j : Nat) :
    l.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[j]? with
  | none => simpa using hB
  | some x => exact h x (List.mem_of_getElem? e)

theorem orderB_eq : orderCircuit.tape =
    finish (linEqs (allocBases numOutputs (orderBody (allocBases (orderNumParams + numInputs) TB.empty).2).2).1
      (orderBody (allocBases (orderNumParams + numInputs) TB.empty).2).1
      (allocBases numOutputs (orderBody (allocBases (orderNumParams + numInputs) TB.empty).2).2).2) 0 1 :=
  rfl

theorem orderBody_length (b : TB) : (orderBody b).1.length = numOutputs := rfl

set_option maxHeartbeats 4000000 in
/-- **Soundness of the order template**: an assignment satisfying `orderCircuit` with the order's
    parameters, reference tick `d < 64`, public tick `p < 128` and the running sums `a` as its
    inputs opens to an order satisfying `OrderOk`, and its nine outputs are `orderStep d p op a`. -/
theorem orderR_sound {v : Nat → Fp61} (h : evalR1csTape orderCircuit.tape v = true)
    {o : OrderStmt} {p d : Nat} {a : Acc} (ho : o.Canon) (hp : p < 2 ^ 7) (hd : d < 2 ^ 6)
    (hSt : ∀ j < 8, v j = Fp61.ofNat (o.state.getD j 0))
    (hDg : ∀ l < 13, v (8 + l) = Fp61.ofNat (o.digest.getD l 0))
    (hNb : ∀ j < 39, v (21 + j) = Fp61.ofNat (bitAt o.note j))
    (hTop : v 60 = Fp61.ofNat (o.note / 2 ^ 39)) (hPt : v 61 = Fp61.ofNat p)
    (hD : v orderNumParams = Fp61.ofNat d)
    (hIn : ∀ k < numOutputs, v (orderNumParams + 1 + k) = Fp61.ofNat (a.outs.getD k 0)) :
    ∃ op : OrderOpen, OrderOk o p d a op ∧
      ∀ k < numOutputs, v (outWire orderCircuit.tape numOutputs k) =
        Fp61.ofNat ((orderStep d p op a).outs.getD k 0) := by
  obtain ⟨hStL, hDgL, hStLt, hDgLt, hNote⟩ := ho
  rw [orderB_eq] at h ⊢
  obtain ⟨hBody, hOut⟩ := outWire_alloc _ numOutputs _ (orderBody_length _) 0 1 h
  -- the body, step by step
  let b := (allocBases (orderNumParams + numInputs) TB.empty).2
  let i := inW orderNumParams
  let pTick := R1csLin.wire 61
  let qty := unpackBits 16 b
  let tick := unpackBits 6 qty.2
  let buy := unpackBits 1 tick.2
  let buyL := buy.1.2
  let sell := notBit buyL
  let packed := linAdd (linAdd qty.1.2 (linScale (Fp61.ofNat (2 ^ 16)) tick.1.2))
    (linScale (Fp61.ofNat (2 ^ 22)) buyL)
  let empty := isZeroFromBits qty.1.1 buy.2
  let b1 := eqZero empty.1 packed empty.2
  let fill := unpackBits 16 b1
  let fillL := fill.1.2
  let diff := unpackBits 16 fill.2
  let b2 := linEq (linSub qty.1.2 fillL) diff.1.2 diff.2
  let eqQ := isZeroFromBits diff.1.1 b2
  let short := notBit eqQ.1
  let keys := allocBases 2 eqQ.2
  let k0 := keys.1.getD 0 R1csLin.zero
  let k1 := keys.1.getD 1 R1csLin.zero
  let loTerms := (List.range 16).flatMap fun j =>
    [(fill.1.1.getD j R1csLin.zero, noteW j, j), (qty.1.1.getD j R1csLin.zero, noteW (16 + j), 16 + j)]
  let hiTerms := (List.range 6).map (fun j => (tick.1.1.getD j R1csLin.zero, noteW (32 + j), j)) ++
    [(buyL, noteW 38, 6)]
  let lo := xorSum loTerms R1csLin.zero keys.2
  let hi := xorSum hiTerms (linScale (Fp61.ofNat (2 ^ 7)) (R1csLin.wire 60)) lo.2
  let b3 := linEq k0 lo.1 hi.2
  let b4 := linEq k1 hi.1 b3
  let salts := allocBases 8 b4
  let body := [(packed, R1csLin.zero), (k0, k1)] ++ saltPairs salts.1
  let sealed := sealFromR (paramWires 0 8) (pairsFlat body) (paramWires 8 13) salts.2
  let e := eligR tick.1.2 buyL (i 0) 6 sealed
  let strict := e.1.1
  let at_ := e.1.2
  let b5 := eqZero strict (linSub qty.1.2 fillL) e.2
  let b6 := eqZero (linSub (linSub R1csLin.one strict) at_) fillL b5
  let pe := eligR tick.1.2 buyL pTick 7 b6
  let b7 := eqZero (linSub (linSub R1csLin.one pe.1.1) pe.1.2) fillL pe.2
  let eligible := linAdd strict at_
  let bid := andBit buyL eligible b7
  let demand := addIf bid.1 qty.1.2 (i 3) bid.2
  let ask := andBit sell eligible demand.2
  let supply := addIf ask.1 qty.1.2 (i 5) ask.2
  let bidS := andBit buyL strict supply.2
  let strictD := addIf bidS.1 qty.1.2 (i 4) bidS.2
  let askS := andBit sell strict strictD.2
  let strictS := addIf askS.1 qty.1.2 (i 6) askS.2
  let earlier := ltBounded tick.1.2 pTick 7 strictS.2
  let earlierAsk := andBit sell earlier.1 earlier.2
  let earlierS := addIf earlierAsk.1 qty.1.2 (i 7) earlierAsk.2
  let s0 := sideR sell at_ fillL short (i 1) (i 8) earlierS.2
  let s1 := sideR buyL at_ fillL short (i 2) (i 9) s0.2
  have hEqB : orderBody (allocBases (orderNumParams + numInputs) TB.empty).2 =
      ([s0.1.1, s1.1.1, demand.1, strictD.1, supply.1, strictS.1, earlierS.1, s0.1.2, s1.1.2], s1.2) :=
    rfl
  rw [hEqB] at hBody hOut ⊢
  -- every intermediate builder holds
  have hS1 : Holds v s1.2 := hBody
  have hS0 : Holds v s0.2 := Holds.of_keeps (keeps_sideR _ _ _ _ _ _ _) hS1
  have hES : Holds v earlierS.2 := Holds.of_keeps (keeps_sideR _ _ _ _ _ _ _) hS0
  have hEA : Holds v earlierAsk.2 := Holds.of_keeps (keeps_addIf _ _ _ _) hES
  have hEa : Holds v earlier.2 := Holds.of_keeps (keeps_andBit _ _ _) hEA
  have hSS : Holds v strictS.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hEa
  have hAS : Holds v askS.2 := Holds.of_keeps (keeps_addIf _ _ _ _) hSS
  have hSD : Holds v strictD.2 := Holds.of_keeps (keeps_andBit _ _ _) hAS
  have hBS : Holds v bidS.2 := Holds.of_keeps (keeps_addIf _ _ _ _) hSD
  have hSu : Holds v supply.2 := Holds.of_keeps (keeps_andBit _ _ _) hBS
  have hAk : Holds v ask.2 := Holds.of_keeps (keeps_addIf _ _ _ _) hSu
  have hDe : Holds v demand.2 := Holds.of_keeps (keeps_andBit _ _ _) hAk
  have hBi : Holds v bid.2 := Holds.of_keeps (keeps_addIf _ _ _ _) hDe
  have hB7 : Holds v b7 := Holds.of_keeps (keeps_andBit _ _ _) hBi
  have hPe : Holds v pe.2 := Holds.of_keeps (keeps_eqZero _ _ _) hB7
  have hB6 : Holds v b6 := Holds.of_keeps (keeps_eligR _ _ _ _ _) hPe
  have hB5 : Holds v b5 := Holds.of_keeps (keeps_eqZero _ _ _) hB6
  have hE : Holds v e.2 := Holds.of_keeps (keeps_eqZero _ _ _) hB5
  have hSe : Holds v sealed := Holds.of_keeps (keeps_eligR _ _ _ _ _) hE
  have hSa : Holds v salts.2 := Holds.of_keeps (keeps_sealFromR _ _ _ _) hSe
  have hB4 : Holds v b4 := Holds.of_keeps (keeps_allocBases _ _) hSa
  have hB3 : Holds v b3 := Holds.of_keeps (keeps_linEq _ _ _) hB4
  have hHi : Holds v hi.2 := Holds.of_keeps (keeps_linEq _ _ _) hB3
  have hLo : Holds v lo.2 := Holds.of_keeps (keeps_xorSum _ _ _) hHi
  have hKe : Holds v keys.2 := Holds.of_keeps (keeps_xorSum _ _ _) hLo
  have hEQ : Holds v eqQ.2 := Holds.of_keeps (keeps_allocBases _ _) hKe
  have hB2 : Holds v b2 := Holds.of_keeps (keeps_isZeroFromBits _ _) hEQ
  have hDi : Holds v diff.2 := Holds.of_keeps (keeps_linEq _ _ _) hB2
  have hFi : Holds v fill.2 := Holds.of_keeps (keeps_unpackBits _ _) hDi
  have hB1 : Holds v b1 := Holds.of_keeps (keeps_unpackBits _ _) hFi
  have hEm : Holds v empty.2 := Holds.of_keeps (keeps_eqZero _ _ _) hB1
  have hBu : Holds v buy.2 := Holds.of_keeps (keeps_isZeroFromBits _ _) hEm
  have hTi : Holds v tick.2 := Holds.of_keeps (keeps_unpackBits _ _) hBu
  have hQt : Holds v qty.2 := Holds.of_keeps (keeps_unpackBits _ _) hTi
  -- interface and parameter values
  have eI : ∀ k, evalR1csLin (i k) v = v (orderNumParams + k) := fun k => evalR1csLin_wire _ v
  have eD : evalR1csLin (i 0) v = Fp61.ofNat d := by rw [eI]; exact hD
  have eA : ∀ k < numOutputs, evalR1csLin (i (k + 1)) v = Fp61.ofNat (a.outs.getD k 0) := by
    intro k hk; rw [eI, show orderNumParams + (k + 1) = orderNumParams + 1 + k by omega]; exact hIn k hk
  have eP : evalR1csLin pTick v = Fp61.ofNat p := by rw [evalR1csLin_wire]; exact hPt
  have eN : ∀ j < 39, evalR1csLin (noteW j) v = Fp61.ofNat (bitAt o.note j) := by
    intro j hj; rw [noteW, evalR1csLin_wire]; exact hNb j hj
  -- the opening, as opaque numbers
  have qS : qty.1.1.length = 16 ∧ (∀ x ∈ qty.1.1, IsBit v x) ∧ bitsNat v qty.1.1 < 2 ^ 16 ∧
      evalR1csLin qty.1.2 v = Fp61.ofNat (bitsNat v qty.1.1) := unpackBits_sound hQt
  have tS : tick.1.1.length = 6 ∧ (∀ x ∈ tick.1.1, IsBit v x) ∧ bitsNat v tick.1.1 < 2 ^ 6 ∧
      evalR1csLin tick.1.2 v = Fp61.ofNat (bitsNat v tick.1.1) := unpackBits_sound hTi
  have bS : buy.1.1.length = 1 ∧ (∀ x ∈ buy.1.1, IsBit v x) ∧ bitsNat v buy.1.1 < 2 ^ 1 ∧
      evalR1csLin buy.1.2 v = Fp61.ofNat (bitsNat v buy.1.1) := unpackBits_sound hBu
  have fS : fill.1.1.length = 16 ∧ (∀ x ∈ fill.1.1, IsBit v x) ∧ bitsNat v fill.1.1 < 2 ^ 16 ∧
      evalR1csLin fill.1.2 v = Fp61.ofNat (bitsNat v fill.1.1) := unpackBits_sound hFi
  have dS : diff.1.1.length = 16 ∧ (∀ x ∈ diff.1.1, IsBit v x) ∧ bitsNat v diff.1.1 < 2 ^ 16 ∧
      evalR1csLin diff.1.2 v = Fp61.ofNat (bitsNat v diff.1.1) := unpackBits_sound hDi
  obtain ⟨Q, hQd⟩ : ∃ Q, bitsNat v qty.1.1 = Q := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, bitsNat v tick.1.1 = T := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, bitsNat v fill.1.1 = F := ⟨_, rfl⟩
  obtain ⟨Dv, hDd⟩ : ∃ Dv, bitsNat v diff.1.1 = Dv := ⟨_, rfl⟩
  rw [hQd] at qS; rw [hTd] at tS; rw [hFd] at fS; rw [hDd] at dS
  obtain ⟨qL, qB, qLt, eQ⟩ := qS
  obtain ⟨tL, tB, tLt, eT⟩ := tS
  obtain ⟨fL, fB, fLt, eF⟩ := fS
  obtain ⟨dL, dB, dLt, dE⟩ := dS
  obtain ⟨B, eB⟩ : ∃ B : Bool, evalR1csLin buyL v = Fp61.ofNat (bv B) := by
    obtain ⟨_, _, bLt, bE⟩ := bS
    show ∃ B : Bool, evalR1csLin buy.1.2 v = _
    rw [bE]
    generalize bitsNat v buy.1.1 = n at bLt ⊢
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have eS : evalR1csLin sell v = Fp61.ofNat (bv (!B)) := notBit_bv eB
  have hBle := bv_le B
  obtain ⟨P, hPd⟩ : ∃ P, Q + 2 ^ 16 * T + 2 ^ 22 * bv B = P := ⟨_, rfl⟩
  have hPlt : P < 2 ^ 23 := by
    rw [← hPd]
    have : (2 : Nat) ^ 16 = 65536 := rfl
    have : (2 : Nat) ^ 22 = 4194304 := rfl
    have : (2 : Nat) ^ 23 = 8388608 := rfl
    have : (2 : Nat) ^ 6 = 64 := rfl
    omega
  have ePk : evalR1csLin packed v = Fp61.ofNat P := by
    rw [← hPd]
    exact evalR1csLin_linAdd_ofNat (evalR1csLin_linAdd_ofNat eQ (eval_linScale_ofNat eT))
      (eval_linScale_ofNat eB)
  have h16 : (2 : Nat) ^ 16 < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h60 : (2 : Nat) ^ 59 < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h23 : (2 : Nat) ^ 23 < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) (by decide)
  -- empty quantity
  have zE := isZeroFromBits_sound hEm qB (by rw [qL]; decide)
  rw [hQd] at zE
  have eEm : evalR1csLin empty.1 v = Fp61.ofNat (bv (decide (Q = 0))) := bv_of_iff zE.1 _ zE.2
  have hEmpty : Q = 0 → P = 0 := fun hq =>
    eqZero_bv hB1 eEm ePk (by omega) (by simp [hq])
  -- fill and quantity
  have eSub := linEq_sound hB2
  have hQFD : Q = F + Dv := by
    rw [evalR1csLin_linSub, eQ, eF, dE] at eSub
    exact sub_ofNat_small (by omega) (by omega) (by omega) eSub
  have zQ := isZeroFromBits_sound hEQ dB (by rw [dL]; decide)
  rw [hDd] at zQ
  have eEqQ : evalR1csLin eqQ.1 v = Fp61.ofNat (bv (decide (Dv = 0))) := bv_of_iff zQ.1 _ zQ.2
  have hSh : (!decide (Dv = 0)) = decide (F < Q) := by
    by_cases hz : Dv = 0
    · simp only [hz, decide_true, Bool.not_true]; exact (decide_eq_false (by omega)).symm
    · simp only [hz, decide_false, Bool.not_false]; exact (decide_eq_true (by omega)).symm
  have eSh : evalR1csLin short v = Fp61.ofNat (bv (decide (F < Q))) := by
    rw [notBit_bv eEqQ, hSh]
  have eQF : evalR1csLin (linSub qty.1.2 fillL) v = Fp61.ofNat (Q - F) :=
    eval_linSub_ofNat eQ eF (by omega)
  -- the key
  have hNoteBit : ∀ j, j < 39 → IsBit v (noteW j) := fun j hj =>
    isBit_of_ofNat (bitAt_le _ _) (eN j hj)
  have qBit : ∀ j, IsBit v (qty.1.1.getD j R1csLin.zero) := fun j =>
    isBit_of_ofNat (getD_bit qB j) (fp_eq_ofNat_val _)
  have fBit : ∀ j, IsBit v (fill.1.1.getD j R1csLin.zero) := fun j =>
    isBit_of_ofNat (getD_bit fB j) (fp_eq_ofNat_val _)
  have tBit : ∀ j, IsBit v (tick.1.1.getD j R1csLin.zero) := fun j =>
    isBit_of_ofNat (getD_bit tB j) (fp_eq_ofNat_val _)
  have eLo := xorSum_val loTerms R1csLin.zero keys.2 0 hLo (by
      intro t ht
      simp only [loTerms, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      obtain ⟨j, hj, rfl | rfl⟩ := ht
      · exact ⟨fBit j, hNoteBit j (by omega)⟩
      · exact ⟨qBit j, hNoteBit (16 + j) (by omega)⟩) (evalR1csLin_zero v)
  have eTop : evalR1csLin (R1csLin.wire 60) v = Fp61.ofNat (o.note / 2 ^ 39) := by
    rw [evalR1csLin_wire]; exact hTop
  have eHi := xorSum_val hiTerms _ lo.2 (2 ^ 7 * (o.note / 2 ^ 39)) hHi (by
      intro t ht
      simp only [hiTerms, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ⟨j, hj, rfl⟩ | rfl
      · exact ⟨tBit j, hNoteBit (32 + j) (by omega)⟩
      · exact ⟨isBit_bv eB, hNoteBit 38 (by omega)⟩) (eval_linScale_ofNat eTop)
  -- the two halves as numbers
  have vN : ∀ j < 39, (evalR1csLin (noteW j) v).val = bitAt o.note j := by
    intro j hj; rw [eN j hj]; exact val_ofNat_lt (Nat.lt_of_le_of_lt (bitAt_le _ _) (by decide))
  let LO := (F ^^^ o.note % 2 ^ 16) + 2 ^ 16 * (Q ^^^ (o.note / 2 ^ 16) % 2 ^ 16)
  let HI := 2 ^ 7 * (o.note / 2 ^ 39) + (T ^^^ (o.note / 2 ^ 32) % 2 ^ 6) +
    2 ^ 6 * (bv B ^^^ bitAt o.note 38)
  have hLoN : 0 + xorNat (loTerms.map (termVal v)) = LO := by
    rw [Nat.zero_add, List.map_flatMap, xorNat_flatMap_range]
    simp only [List.map_cons, List.map_nil, termVal, xorNat, Nat.add_zero]
    rw [sumR_congr 16 (g := fun j => 2 ^ j * ((evalR1csLin (fill.1.1.getD j R1csLin.zero) v).val ^^^
        bitAt o.note j) + 2 ^ 16 * (2 ^ j * ((evalR1csLin (qty.1.1.getD j R1csLin.zero) v).val ^^^
        bitAt (o.note / 2 ^ 16) j))) (by
      intro j hj
      rw [vN j (by omega), vN (16 + j) (by omega), bitAt_div, Nat.pow_add, Nat.mul_assoc])]
    rw [sumR_add, sumR_mul]
    have x1 := xor_block fill.1.1 fB o.note
    have x2 := xor_block qty.1.1 qB (o.note / 2 ^ 16)
    rw [fL, hFd] at x1; rw [qL, hQd] at x2
    rw [x1, x2]
  have hHiN : 2 ^ 7 * (o.note / 2 ^ 39) + xorNat (hiTerms.map (termVal v)) = HI := by
    rw [List.map_append, xorNat_append]
    simp only [List.map_cons, List.map_nil, termVal, xorNat, Nat.add_zero, List.map_map]
    have hm : ∀ m, xorNat ((List.range m).map (termVal v ∘
        fun j => (tick.1.1.getD j R1csLin.zero, noteW (32 + j), j))) =
        sumR (fun j => 2 ^ j * ((evalR1csLin (tick.1.1.getD j R1csLin.zero) v).val ^^^
          (evalR1csLin (noteW (32 + j)) v).val)) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append, xorNat_append, ih]
        simp [sumR, termVal, xorNat]
    rw [hm, sumR_congr 6 (g := fun j => 2 ^ j * ((evalR1csLin (tick.1.1.getD j R1csLin.zero) v).val ^^^
        bitAt (o.note / 2 ^ 32) j)) (by intro j hj; rw [vN (32 + j) (by omega), bitAt_div])]
    have x3 := xor_block tick.1.1 tB (o.note / 2 ^ 32)
    rw [tL, hTd] at x3
    have vB : (evalR1csLin buyL v).val = bv B := by
      rw [eB]; exact val_ofNat_lt (Nat.lt_of_le_of_lt (bv_le B) (by decide))
    rw [x3, vN 38 (by omega), vB]
    simp only [HI, Nat.add_assoc]
  have hLOlt : LO < 2 ^ 32 := by
    have a1 : F ^^^ o.note % 2 ^ 16 < 2 ^ 16 :=
      Nat.xor_lt_two_pow fLt (Nat.mod_lt _ (Nat.two_pow_pos 16))
    have a2 : Q ^^^ (o.note / 2 ^ 16) % 2 ^ 16 < 2 ^ 16 :=
      Nat.xor_lt_two_pow qLt (Nat.mod_lt _ (Nat.two_pow_pos 16))
    simp only [LO]
    have : (2 : Nat) ^ 16 = 65536 := rfl
    have : (2 : Nat) ^ 32 = 4294967296 := rfl
    omega
  have hHIlt : HI < 2 ^ 32 := by
    have a1 : T ^^^ (o.note / 2 ^ 32) % 2 ^ 6 < 2 ^ 6 :=
      Nat.xor_lt_two_pow tLt (Nat.mod_lt _ (Nat.two_pow_pos 6))
    have a2 : bv B ^^^ bitAt o.note 38 < 2 ^ 1 :=
      Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (bv_le B) (by decide))
        (Nat.lt_of_le_of_lt (bitAt_le _ _) (by decide))
    have a3 : o.note / 2 ^ 39 < 2 ^ 25 := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]; exact hNote
    simp only [HI]
    have : (2 : Nat) ^ 25 = 33554432 := rfl
    have : (2 : Nat) ^ 32 = 4294967296 := rfl
    have : (2 : Nat) ^ 7 = 128 := rfl
    have : (2 : Nat) ^ 6 = 64 := rfl
    have : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have eK0 : evalR1csLin k0 v = Fp61.ofNat LO := by
    rw [linEq_sound hB3, eLo, hLoN]
  have eK1 : evalR1csLin k1 v = Fp61.ofNat HI := by
    rw [linEq_sound hB4, eHi, hHiN]
  -- the seal
  let saltV := salts.1.map fun x => (evalR1csLin x v).val
  have hSaltL : saltV.length = 8 := by
    show (salts.1.map fun x => (evalR1csLin x v).val).length = 8
    rw [List.length_map]; exact allocBases_length 8 b4
  let op : OrderOpen := ⟨Q, T, B, F, LO, HI, saltV⟩
  have hPreV : (paramWires 0 8).map (fun x => (evalR1csLin x v).val) = o.state := by
    apply List.ext_getElem (by simp [paramWires, hStL])
    intro j h1 _
    have hj : j < 8 := by simpa [paramWires] using h1
    simp only [paramWires, List.getElem_map, List.getElem_range, evalR1csLin_wire, Nat.zero_add]
    rw [hSt j hj, ofNat_val_of_lt (getD_lt_of_mem (by rw [p61_val]; omega) hStLt j),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hBodyV : (pairsFlat body).map (fun x => (evalR1csLin x v).val) = pairsFlat op.body := by
    rw [← pairsFlat_map (fun x => (evalR1csLin x v).val)]
    have hb : body.map (fun q => ((evalR1csLin q.1 v).val, (evalR1csLin q.2 v).val)) =
        [(P, 0), (LO, HI)] ++ saltPairsNat saltV := by
      have e1 : (Fp61.ofNat P).val = P := val_ofNat_lt (by omega)
      have e2 : (Fp61.ofNat LO).val = LO := val_ofNat_lt (by omega)
      have e3 : (Fp61.ofNat HI).val = HI := val_ofNat_lt (by omega)
      have e0 : (evalR1csLin R1csLin.zero v).val = 0 := by rw [evalR1csLin_zero]; rfl
      simp only [body, List.map_append, List.map_cons, List.map_nil, ePk, eK0, eK1, e0, e1, e2, e3]
      rw [saltPairs_map (fun x => (evalR1csLin x v).val)]
    rw [hb]
    show pairsFlat ([(P, 0), (LO, HI)] ++ saltPairsNat saltV) =
      pairsFlat ([(Q + 2 ^ 16 * T + 2 ^ 22 * bv B, 0), (LO, HI)] ++ saltPairsNat saltV)
    rw [hPd]
  have hSeal : ∀ l < 13, o.digest.getD l 0 =
      atNat (sealLimbsNat o.state (pairsFlat op.body)) l := by
    intro l hl
    have hS := sealFromR_sound (paramWires 0 8) (pairsFlat body) (paramWires 8 13) salts.2 hSe l hl
    rw [paramWires_at hl, evalR1csLin_wire, hDg l hl,
      ofNat_val_of_lt (getD_lt_of_mem (by rw [p61_val]; omega) hDgLt l), hPreV, hBodyV] at hS
    exact hS
  -- eligibility at `d` and at the public tick
  have tLt6 : T < 2 ^ 6 := tLt
  have hQF : F ≤ Q := by omega
  obtain ⟨eSt, eAt⟩ := eligR_val hE (by decide) eT eB eD tLt6 hd
  have hExcl := strict_at_excl B T d
  have eEl : evalR1csLin eligible v = Fp61.ofNat (bv (eligB B T d)) := plus_bv hExcl eSt eAt
  have hInside : strictB B T d = true → F = Q := fun hs => by
    have := eqZero_bv hB5 eSt eQF (by omega) hs; omega
  have hOutside : eligB B T d = false → F = 0 := fun hn =>
    eqZero_bv hB6 (neither_bv hExcl eSt eAt) eF (by omega) (by simp [eligB] at hn ⊢; exact hn)
  obtain ⟨ePSt, ePAt⟩ := eligR_val hPe (by decide) eT eB eP (by omega) hp
  have hOffLimit : eligB B T p = false → F = 0 := fun hn =>
    eqZero_bv hB7 (neither_bv (strict_at_excl B T p) ePSt ePAt) eF (by omega)
      (by simp [eligB] at hn ⊢; exact hn)
  -- the running sums
  have eDem := addIf_val hDe (andBit_bv hBi eB eEl) eQ (eA 2 (by decide))
  have eSup := addIf_val hSu (andBit_bv hAk eS eEl) eQ (eA 4 (by decide))
  have eSD := addIf_val hSD (andBit_bv hBS eB eSt) eQ (eA 3 (by decide))
  have eSS := addIf_val hSS (andBit_bv hAS eS eSt) eQ (eA 5 (by decide))
  have eEar := ltBounded_bv hEa (by decide) eT eP (by omega) hp
  have eES := addIf_val hES (andBit_bv hEA eS eEar) eQ (eA 6 (by decide))
  obtain ⟨eF0, eC0, hM0⟩ := sideR_val hS0 eS eAt eF (by omega) eSh (eA 0 (by decide)) (eA 7 (by decide))
  obtain ⟨eF1, eC1, hM1⟩ := sideR_val hS1 eB eAt eF (by omega) eSh (eA 1 (by decide)) (eA 8 (by decide))
  refine ⟨op, ⟨qLt, tLt6, hQF, hSaltL, hSeal, fun hq => by
    show Q + 2 ^ 16 * T + 2 ^ 22 * bv B = 0
    rw [hPd]; exact hEmpty hq, hLOlt, hHIlt, ?_, hInside, hOutside,
    hOffLimit, ?_⟩, ?_⟩
  · show LO + 2 ^ 32 * HI = o.note ^^^ (2 ^ 16 * (Q + 2 ^ 16 * T + 2 ^ 22 * bv B) + F)
    exact key_identity o.note F Q T (bv B) fLt qLt tLt (bv_le B)
  · intro ht hc
    change T = d at ht
    change (if B = true then a.cb else a.cs) = true at hc
    change F = 0
    cases B
    · simp only [Bool.false_eq_true, ite_false] at hc
      exact hM0 rfl (by simp [ht]) hc
    · simp only [ite_true] at hc
      exact hM1 rfl (by simp [ht]) hc
  · intro k hk
    rw [hOut k hk]
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      simp only [numOutputs] at hk; omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eF0
    · exact eF1
    · exact eDem
    · exact eSD
    · exact eSup
    · exact eSS
    · exact eES
    · exact eC0
    · exact eC1

/-! ## 8. The statement's parameters and the head -/

theorem getD_map_ofNat' (l : List Nat) (j : Nat) :
    (l.map Fp61.ofNat).getD j (Fp61.ofNat 0) = Fp61.ofNat (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem getD_app_left {l l' : List Nat} {j : Nat} (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {l l' : List Nat} {j : Nat} (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem bitsOf_getD {k x j : Nat} (h : j < k) : (bitsOf k x).getD j 0 = bitAt x j := by
  simp only [bitsOf, bitAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]

/-- The order parameters as values: header limbs (8), digest limbs (13), note bits (39), note top, tick. -/
theorem params_vals {v : Nat → Fp61} {o : OrderStmt} {p : Nat} (hL : o.state.length = 8)
    (hD : o.digest.length = 13)
    (hPar : ∀ j < orderNumParams, v j = (o.params p).getD j (Fp61.ofNat 0)) :
    (∀ j < 8, v j = Fp61.ofNat (o.state.getD j 0)) ∧
    (∀ l < 13, v (8 + l) = Fp61.ofNat (o.digest.getD l 0)) ∧
    (∀ j < 39, v (21 + j) = Fp61.ofNat (bitAt o.note j)) ∧
    v 60 = Fp61.ofNat (o.note / 2 ^ 39) ∧ v 61 = Fp61.ofNat p := by
  have e : ∀ j < orderNumParams, v j =
      Fp61.ofNat ((o.state ++ o.digest ++ bitsOf 39 o.note ++ [o.note / 2 ^ 39, p]).getD j 0) := by
    intro j hj; rw [hPar j hj, OrderStmt.params, getD_map_ofNat']
  have lB : (bitsOf 39 o.note).length = 39 := by simp [bitsOf]
  simp only [orderNumParams] at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [e j (by omega), List.append_assoc, List.append_assoc, getD_app_left (by omega)]
  · intro l hl
    rw [e (8 + l) (by omega), List.append_assoc, List.append_assoc, getD_app_right (by omega), hL,
      getD_app_left (by omega), show 8 + l - 8 = l by omega]
  · intro j hj
    rw [e (21 + j) (by omega), getD_app_left (by simp [hL, hD, lB]; omega),
      getD_app_right (by simp [hL, hD]), List.length_append, hL, hD,
      show 21 + j - (8 + 13) = j by omega, bitsOf_getD hj]
  · rw [e 60 (by omega), getD_app_right (by simp [hL, hD, lB]), List.length_append,
      List.length_append, hL, hD, lB]
    rfl
  · rw [e 61 (by omega), getD_app_right (by simp [hL, hD, lB]), List.length_append,
      List.length_append, hL, hD, lB]
    rfl

theorem headB_eq : headCircuit.tape =
    finish (linEqs (allocBases 1 (unpackBits 6 TB.empty).2).1 [(unpackBits 6 TB.empty).1.2]
      (allocBases 1 (unpackBits 6 TB.empty).2).2) 0 1 := rfl

/-- **The head**: its output is a 6-bit reference tick. -/
theorem headR_sound {hv : Nat → Fp61} (h : evalR1csTape headCircuit.tape hv = true) :
    ∃ d, d < 2 ^ 6 ∧ hv (outWire headCircuit.tape 1 0) = Fp61.ofNat d := by
  rw [headB_eq] at h ⊢
  obtain ⟨hH, hO⟩ := outWire_alloc _ 1 _ rfl 0 1 h
  obtain ⟨_, _, hLt, hE⟩ := unpackBits_sound hH
  exact ⟨_, hLt, (hO 0 (by decide)).trans hE⟩

/-! ## 9. The chain of orders -/

/-- Each order satisfies `OrderOk` with the running sums of the orders before it. -/
def OrdersOk (p d : Nat) : List OrderStmt → List OrderOpen → Acc → Prop
  | [], [], _ => True
  | o :: os, op :: ops, a => OrderOk o p d a op ∧ OrdersOk p d os ops (orderStep d p op a)
  | _, _, _ => False

/-- The running sums after `ops`, from `a`. -/
def accAfter (d p : Nat) (ops : List OrderOpen) (a : Acc) : Acc :=
  ops.foldl (fun a op => orderStep d p op a) a

theorem chain_sound {p d : Nat} (hp : p < 2 ^ 7) (hd : d < 2 ^ 6) :
    ∀ (os : List OrderStmt) (prev : Nat → Fp61) (ws : List (Nat → Fp61)) (fin : Nat → Fp61) (a : Acc),
      ChainOk p (Fp61.ofNat d) os prev ws fin → (∀ o ∈ os, o.Canon) →
      (∀ k < numOutputs, prev k = Fp61.ofNat (a.outs.getD k 0)) →
      ∃ ops : List OrderOpen, OrdersOk p d os ops a ∧
        ∀ k < numOutputs, fin k = Fp61.ofNat ((accAfter d p ops a).outs.getD k 0)
  | [], prev, ws, fin, a, hC, _, hPrev => by
    obtain ⟨_, hF⟩ := hC
    exact ⟨[], trivial, fun k hk => (hF k hk).trans (hPrev k hk)⟩
  | o :: os, prev, ws, fin, a, hC, hCan, hPrev => by
    obtain ⟨v, rest, _, hT, hPar, hD, hIn, next, hNext, hRest⟩ := hC
    have hoC := hCan o List.mem_cons_self
    obtain ⟨hSt, hDg, hNb, hTop, hPt⟩ := params_vals hoC.1 hoC.2.1 hPar
    obtain ⟨op, hOk, hOut⟩ := orderR_sound hT hoC hp hd hSt hDg hNb hTop hPt hD
      (fun k hk => (hIn k hk).trans (hPrev k hk))
    obtain ⟨ops, hOks, hFin⟩ := chain_sound hp hd os next rest fin (orderStep d p op a) hRest
      (fun o' h' => hCan o' (List.mem_cons_of_mem _ h')) (fun k hk => (hNext k hk).trans (hOut k hk))
    exact ⟨op :: ops, ⟨hOk, hOks⟩, hFin⟩

/-! ## 10. Sums over the book -/

/-- `Σ f` over the orders satisfying `c`. -/
def sumIf (c : OrderOpen → Bool) (f : OrderOpen → Nat) : List OrderOpen → Nat
  | [] => 0
  | op :: ops => (if c op then f op else 0) + sumIf c f ops

/-- Supply at tick `t`: the sells at or below `t`. -/
def supplyAt (ops : List OrderOpen) (t : Nat) : Nat :=
  sumIf (fun op => !op.buy && decide (op.tick ≤ t)) OrderOpen.qty ops
/-- Supply strictly below tick `t`. -/
def supplyBelow (ops : List OrderOpen) (t : Nat) : Nat :=
  sumIf (fun op => !op.buy && decide (op.tick < t)) OrderOpen.qty ops
/-- Demand at tick `t`: the buys at or above `t`. -/
def demandAt (ops : List OrderOpen) (t : Nat) : Nat :=
  sumIf (fun op => op.buy && decide (t ≤ op.tick)) OrderOpen.qty ops
def sellFilled (ops : List OrderOpen) : Nat := sumIf (fun op => !op.buy) OrderOpen.fill ops
def buyFilled (ops : List OrderOpen) : Nat := sumIf (fun op => op.buy) OrderOpen.fill ops

theorem sumIf_mono {c c' : OrderOpen → Bool} {f : OrderOpen → Nat} (hc : ∀ op, c op = true → c' op = true) :
    ∀ ops, sumIf c f ops ≤ sumIf c' f ops
  | [] => Nat.le_refl 0
  | op :: ops => by
    simp only [sumIf]
    have ih := sumIf_mono (f := f) hc ops
    by_cases h1 : c op = true
    · simp only [h1, hc op h1, ite_true]; omega
    · simp only [h1, Bool.false_eq_true, ite_false]; split <;> omega

theorem sumIf_congr {c c' : OrderOpen → Bool} {f : OrderOpen → Nat} (hc : ∀ op, c op = c' op) :
    ∀ ops, sumIf c f ops = sumIf c' f ops
  | [] => rfl
  | op :: ops => by simp only [sumIf, hc op, sumIf_congr hc ops]

theorem supplyAt_mono (ops : List OrderOpen) {t t' : Nat} (h : t ≤ t') : supplyAt ops t ≤ supplyAt ops t' :=
  sumIf_mono (fun op hop => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hop ⊢; exact ⟨hop.1, by omega⟩) ops

theorem demandAt_anti (ops : List OrderOpen) {t t' : Nat} (h : t ≤ t') : demandAt ops t' ≤ demandAt ops t :=
  sumIf_mono (fun op hop => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hop ⊢; exact ⟨hop.1, by omega⟩) ops

theorem supplyBelow_eq (ops : List OrderOpen) (t : Nat) (ht : 0 < t) : supplyBelow ops t = supplyAt ops (t - 1) :=
  sumIf_congr (fun op => by
    have e : decide (op.tick < t) = decide (op.tick ≤ t - 1) := by
      simp only [decide_eq_decide]; omega
    rw [e]) ops

theorem supplyBelow_zero : ∀ ops : List OrderOpen, supplyBelow ops 0 = 0
  | [] => rfl
  | op :: ops => by
    have ih := supplyBelow_zero ops
    simp only [supplyBelow, sumIf] at ih ⊢
    simp at ih ⊢
    exact ih

theorem eligB_sell (t r : Nat) : eligB false t r = decide (t ≤ r) := by
  simp only [eligB, strictB, Bool.false_eq_true, ite_false]
  by_cases h : t < r <;> by_cases h' : t = r <;> simp [h, h'] <;> omega

theorem eligB_buy (t r : Nat) : eligB true t r = decide (r ≤ t) := by
  simp only [eligB, strictB, ite_true]
  by_cases h : r < t <;> by_cases h' : t = r <;> simp [h, h'] <;> omega

theorem and_eligB_buy (b : Bool) (t r : Nat) : (b && eligB b t r) = (b && decide (r ≤ t)) := by
  cases b
  · rfl
  · simp only [Bool.true_and, eligB_buy]

theorem and_eligB_sell (b : Bool) (t r : Nat) : (!b && eligB b t r) = (!b && decide (t ≤ r)) := by
  cases b
  · simp only [Bool.not_false, Bool.true_and, eligB_sell]
  · rfl

theorem and_strictB_buy (b : Bool) (t r : Nat) : (b && strictB b t r) = (b && decide (r + 1 ≤ t)) := by
  cases b
  · rfl
  · simp only [Bool.true_and, strictB, ite_true, decide_eq_decide]; omega

theorem and_strictB_sell (b : Bool) (t r : Nat) : (!b && strictB b t r) = (!b && decide (t < r)) := by
  cases b
  · simp only [Bool.not_false, Bool.true_and, strictB, Bool.false_eq_true, ite_false]
  · rfl

/-- The running sums are the book's sums. -/
theorem accAfter_vals (d p : Nat) : ∀ (ops : List OrderOpen) (a : Acc),
    (accAfter d p ops a).fs = a.fs + sellFilled ops ∧ (accAfter d p ops a).fb = a.fb + buyFilled ops ∧
    (accAfter d p ops a).dem = a.dem + demandAt ops d ∧
    (accAfter d p ops a).sd = a.sd + demandAt ops (d + 1) ∧
    (accAfter d p ops a).sup = a.sup + supplyAt ops d ∧
    (accAfter d p ops a).ss = a.ss + supplyBelow ops d ∧
    (accAfter d p ops a).es = a.es + supplyBelow ops p
  | [], a => by simp [accAfter, sellFilled, buyFilled, demandAt, supplyAt, supplyBelow, sumIf]
  | op :: ops, a => by
    have ih := accAfter_vals d p ops (orderStep d p op a)
    simp only [accAfter, List.foldl_cons] at ih ⊢
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
    rw [i1, i2, i3, i4, i5, i6, i7]
    simp only [orderStep, addB, sellFilled, buyFilled, demandAt, supplyAt, supplyBelow, sumIf,
      and_eligB_buy, and_eligB_sell, and_strictB_buy, and_strictB_sell]
    exact ⟨Nat.add_assoc _ _ _, Nat.add_assoc _ _ _, Nat.add_assoc _ _ _, Nat.add_assoc _ _ _,
      Nat.add_assoc _ _ _, Nat.add_assoc _ _ _, Nat.add_assoc _ _ _⟩

/-- Every order of an `OrdersOk` chain is in range with its fill at most its quantity. -/
theorem OrdersOk.ranges {p d : Nat} : ∀ {os : List OrderStmt} {ops : List OrderOpen} {a : Acc},
    OrdersOk p d os ops a → ops.length = os.length ∧ ∀ op ∈ ops, op.qty < 2 ^ 16 ∧ op.fill ≤ op.qty ∧
      op.tick < 2 ^ 6
  | [], [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | _ :: _, op :: _, _, ⟨hOk, hRest⟩ => by
    obtain ⟨hl, hr⟩ := OrdersOk.ranges hRest
    refine ⟨by simp [hl], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hOk.1, hOk.2.2.1, hOk.2.1⟩
    · exact hr x hx
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

theorem sumIf_le_len {c : OrderOpen → Bool} {f : OrderOpen → Nat} :
    ∀ ops : List OrderOpen, (∀ op ∈ ops, f op < 2 ^ 16) → sumIf c f ops ≤ ops.length * 2 ^ 16
  | [], _ => Nat.zero_le _
  | op :: ops, h => by
    have h1 := h op List.mem_cons_self
    have ih := sumIf_le_len (c := c) ops (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [sumIf, List.length_cons, Nat.succ_mul]
    split <;> omega

/-- Fills are bounded by the quantities eligible at the public tick. -/
theorem OrdersOk.filled_le {p d : Nat} : ∀ {os : List OrderStmt} {ops : List OrderOpen} {a : Acc},
    OrdersOk p d os ops a → sellFilled ops ≤ supplyAt ops p ∧ buyFilled ops ≤ demandAt ops p
  | [], [], _, _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | _ :: _, op :: _, _, ⟨hOk, hRest⟩ => by
    obtain ⟨ih1, ih2⟩ := OrdersOk.filled_le hRest
    obtain ⟨_, _, hFQ, _, _, _, _, _, _, _, _, hOff, _⟩ := hOk
    simp only [sellFilled, buyFilled, supplyAt, demandAt, sumIf] at ih1 ih2 ⊢
    rcases Bool.eq_false_or_eq_true op.buy with hb | hb
    · rw [hb, eligB_buy] at hOff
      simp only [hb, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false,
        ite_true, Nat.zero_add]
      by_cases h : p ≤ op.tick
      · simp only [h, decide_true, ite_true]; omega
      · have := hOff (by simp [h]); simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega
    · rw [hb, eligB_sell] at hOff
      simp only [hb, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false,
        ite_true, Nat.zero_add]
      by_cases h : op.tick ≤ p
      · simp only [h, decide_true, ite_true]; omega
      · have := hOff (by simp [h]); simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

/-- The marginal ranking: after a short marginal order, every later marginal order on its side is
    unfilled. -/
def Ranked (d : Nat) : List OrderOpen → Prop
  | [] => True
  | op :: ops => (op.tick = d → op.fill < op.qty →
      ∀ op' ∈ ops, op'.buy = op.buy → op'.tick = d → op'.fill = 0) ∧ Ranked d ops

theorem OrdersOk.closed {p d : Nat} : ∀ {os : List OrderStmt} {ops : List OrderOpen} {a : Acc},
    OrdersOk p d os ops a → ∀ side : Bool, (if side then a.cb else a.cs) = true →
      ∀ op ∈ ops, op.buy = side → op.tick = d → op.fill = 0
  | [], [], _, _ => fun _ _ _ h => nomatch h
  | _ :: _, op :: _, a, ⟨hOk, hRest⟩ => by
    intro side hc x hx hxs hxt
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hOk.2.2.2.2.2.2.2.2.2.2.2.2 hxt (by rw [hxs]; exact hc)
    · refine OrdersOk.closed hRest side ?_ x hx hxs hxt
      cases side <;> simp_all [orderStep]
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

theorem OrdersOk.ranked {p d : Nat} : ∀ {os : List OrderStmt} {ops : List OrderOpen} {a : Acc},
    OrdersOk p d os ops a → Ranked d ops
  | [], [], _, _ => trivial
  | _ :: _, op :: _, a, ⟨_, hRest⟩ => by
    refine ⟨fun ht hs x hx hxs hxt => OrdersOk.closed hRest op.buy ?_ x hx hxs hxt,
      OrdersOk.ranked hRest⟩
    cases hb : op.buy <;> simp [orderStep, hb, ht, hs]
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

/-! ## 11. The clearing -/

/-- With supply non-decreasing and demand non-increasing in the tick, the three facts the tail
    proves at `d` (`min` is the volume, the demand above `d` does not exceed the supply at `d`,
    the supply below `d` is under the demand at `d`) make the volume the maximum over all ticks. -/
theorem crossing_bound {S D : Nat → Nat} (hS : ∀ t t', t ≤ t' → S t ≤ S t')
    (hD : ∀ t t', t ≤ t' → D t' ≤ D t) {d V : Nat} (h1 : min (S d) (D d) = V)
    (h2 : D (d + 1) ≤ S d) (h3 : 0 < d → S (d - 1) < D d) : ∀ t, min (S t) (D t) ≤ V := by
  intro t
  by_cases ht : t < d
  · have e1 := hS t (d - 1) (by omega)
    have e2 := hS (d - 1) d (by omega)
    have e3 := h3 (by omega)
    have : min (S t) (D t) ≤ S t := Nat.min_le_left _ _
    omega
  · by_cases ht' : t = d
    · subst ht'; omega
    · have e1 := hD (d + 1) t (by omega)
      have e2 := hD d (d + 1) (by omega)
      have : min (S t) (D t) ≤ D t := Nat.min_le_right _ _
      omega

/-- The tail's facts at `d` and at the public tick `p` pass the `O(1)` crossing certificate of
    `DarkMechanismAndOpt.checkMonotoneCrossingLex` over the 128 ticks of a 7-bit public tick. -/
theorem crossing_check {S D : Nat → Nat} {p d V : Nat} (hp : p < 128) (hd : d < 128)
    (h1 : min (S d) (D d) = V) (h2 : D (d + 1) ≤ S d) (h3 : 0 < d → S (d - 1) < D d)
    (h4 : V ≤ S p) (h5 : V ≤ D p) (h6 : 0 < p → S (p - 1) < V) :
    checkMonotoneCrossingLex (K := 128) (fun i => S i.val) (fun i => D i.val) ⟨p, hp⟩ ⟨d, hd⟩ V =
      true := by
  unfold checkMonotoneCrossingLex
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨h1, ?_⟩, ?_⟩, ⟨h4, h5⟩⟩, ?_⟩
  · split
    · exact decide_eq_true (Nat.le_of_lt (h3 ‹_›))
    · rfl
  · split
    · exact decide_eq_true h2
    · rfl
  · split
    · exact decide_eq_true (h6 ‹_›)
    · rfl

/-- A batch statement the loader accepts: canonical order statements, a 7-bit public tick, a
    34-bit volume and fewer than `2^18` orders (so that no running sum wraps). -/
def FbaStmt.Canon (s : FbaStmt) : Prop :=
  (∀ o ∈ s.orders, o.Canon) ∧ s.tick < 2 ^ 7 ∧ s.volume < 2 ^ 34 ∧ s.orders.length < 2 ^ 18

/-- **What a verified auction certifies.** There are a reference tick `d < 64` and openings `ops`
    of the sealed orders, each satisfying `OrderOk` with the running sums of the orders before it
    (seal, ranges, empty quantity, fill bounds, owner key, eligibility at `d` and at the public
    tick, the marginal ranking flags), such that: later marginal orders on a side after a short
    one are unfilled (`Ranked`); both sides fill exactly the public volume; the volume is
    `min(supply, demand)` at `d` and the maximum of `min(supply, demand)` over every tick; and
    when it is positive, the public tick clears it and is the lowest tick that does, with the
    supply strictly below it short of the volume. -/
def BatchSpec (s : FbaStmt) (d : Nat) (ops : List OrderOpen) : Prop :=
  d < 2 ^ 6 ∧ OrdersOk s.tick d s.orders ops Acc.zero ∧ Ranked d ops ∧
  sellFilled ops = s.volume ∧ buyFilled ops = s.volume ∧
  min (supplyAt ops d) (demandAt ops d) = s.volume ∧
  demandAt ops (d + 1) ≤ supplyAt ops d ∧ (0 < d → supplyAt ops (d - 1) < demandAt ops d) ∧
  (∀ t, min (supplyAt ops t) (demandAt ops t) ≤ s.volume) ∧
  (0 < s.volume →
    min (supplyAt ops s.tick) (demandAt ops s.tick) = s.volume ∧
    (0 < s.tick → supplyAt ops (s.tick - 1) < s.volume) ∧
    ∀ t, min (supplyAt ops t) (demandAt ops t) = s.volume → s.tick ≤ t)

theorem Acc.zero_outs (k : Nat) : Acc.zero.outs.getD k 0 = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

theorem FbaStmt.Canon.wf {s : FbaStmt} (hs : s.Canon) : s.WF :=
  fun o ho => ⟨(hs.1 o ho).1, (hs.1 o ho).2.1⟩

/-- **Soundness of the batch**: an assignment satisfying the batch tape of a canonical statement
    certifies `BatchSpec`. -/
theorem batchR_sound (s : FbaStmt) (hs : s.Canon) (w : Nat → Fp61)
    (h : evalR1csTape (batchTape s) w = true) : ∃ d ops, BatchSpec s d ops := by
  obtain ⟨hv, ws, fin, tv, hH, hC, hT, hTP, hTD, hTI⟩ := batchTape_sound s hs.wf w h
  obtain ⟨hCan, hp, hvol, hlen⟩ := hs
  obtain ⟨d, hd, hdv⟩ := headR_sound hH
  rw [hdv] at hC hTD
  obtain ⟨ops, hOks, hFin⟩ := chain_sound hp hd s.orders _ ws fin Acc.zero hC hCan
    (fun k _ => by rw [Acc.zero_outs])
  obtain ⟨hLen, hRng⟩ := hOks.ranges
  obtain ⟨vFs, vFb, vDem, vSd, vSup, vSs, vEs⟩ := accAfter_vals d s.tick ops Acc.zero
  obtain ⟨F, hFd⟩ : ∃ F, accAfter d s.tick ops Acc.zero = F := ⟨_, rfl⟩
  rw [hFd] at hFin vFs vFb vDem vSd vSup vSs vEs
  simp only [Acc.zero, Nat.zero_add] at vFs vFb vDem vSd vSup vSs vEs
  have hBound : ∀ c f, (∀ op ∈ ops, f op < 2 ^ 16) → sumIf c f ops < 2 ^ 34 := by
    intro c f hf
    have := sumIf_le_len (c := c) ops hf
    rw [hLen] at this
    have : s.orders.length * 2 ^ 16 < 2 ^ 34 := by
      have : (2 : Nat) ^ 34 = 2 ^ 18 * 2 ^ 16 := by rw [← Nat.pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hlen (Nat.two_pow_pos 16)
    omega
  have bQ : ∀ op ∈ ops, op.qty < 2 ^ 16 := fun op h => (hRng op h).1
  have bF : ∀ op ∈ ops, op.fill < 2 ^ 16 := fun op h => Nat.lt_of_le_of_lt (hRng op h).2.1 (hRng op h).1
  have eF : ∀ k < numOutputs, tv (tailNumParams + 1 + k) = Fp61.ofNat (F.outs.getD k 0) :=
    fun k hk => (hTI k hk).trans (hFin k hk)
  have tl := tailR_sound hT (vol := s.volume) (vpos := if 0 < s.volume then 1 else 0) (dv := d)
    (f0 := F.fs) (f1 := F.fb) (dem := F.dem) (sd := F.sd) (sup := F.sup) (ss := F.ss) (es := F.es)
    (hTP 0 (by decide)) (hTP 1 (by decide)) hTD (eF 0 (by decide)) (eF 1 (by decide))
    (eF 2 (by decide)) (eF 3 (by decide)) (eF 4 (by decide)) (eF 5 (by decide)) (eF 6 (by decide))
    hvol (by omega) (by rw [vFs]; exact hBound _ _ bF) (by rw [vFb]; exact hBound _ _ bF)
    (by rw [vDem]; exact hBound _ _ bQ) (by rw [vSd]; exact hBound _ _ bQ)
    (by rw [vSup]; exact hBound _ _ bQ) (by rw [vSs]; exact hBound _ _ bQ)
    (by rw [vEs]; exact hBound _ _ bQ)
  rw [vFs, vFb, vDem, vSd, vSup, vSs, vEs] at tl
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tl
  have h3 : 0 < d → supplyAt ops (d - 1) < demandAt ops d := by
    intro hd0
    rw [← supplyBelow_eq ops d hd0]
    by_cases hle : demandAt ops d ≤ supplyBelow ops d
    · exact absurd (t5 hle) (by omega)
    · omega
  have hMono := fun t t' (h : t ≤ t') => supplyAt_mono ops h
  have hAnti := fun t t' (h : t ≤ t') => demandAt_anti ops h
  refine ⟨d, ops, hd, hOks, hOks.ranked, t1, t2, t3, t4, h3,
    crossing_bound hMono hAnti t3 t4 h3, fun hpos => ?_⟩
  obtain ⟨hf1, hf2⟩ := hOks.filled_le
  have h6 : 0 < s.tick → supplyAt ops (s.tick - 1) < s.volume := by
    intro hp0
    rw [← supplyBelow_eq ops s.tick hp0]
    exact t6 (by simp [hpos])
  have hp' : s.tick < 128 := hp
  have hd' : d < 128 := by omega
  have ck := crossing_check (S := supplyAt ops) (D := demandAt ops) hp' hd' t3 t4 h3
    (by omega) (by omega) h6
  obtain ⟨m1, _, m3⟩ := monotone_crossing_lex
    (s := fun i : Fin 128 => supplyAt ops i.val) (b := fun i : Fin 128 => demandAt ops i.val)
    (fun i j hij => supplyAt_mono ops hij) (fun i j hij => demandAt_anti ops hij) ck
  refine ⟨m1, h6, fun t ht => ?_⟩
  by_cases h128 : t < 128
  · exact m3 ⟨t, h128⟩ ht
  · omega

/-- The relation to the mechanism layer: a verified auction with positive volume passes the
    crossing certificate `checkMonotoneCrossingLex` at its public tick and reference tick. -/
theorem batchSpec_crossing {s : FbaStmt} {d : Nat} {ops : List OrderOpen} (hb : BatchSpec s d ops)
    (hpos : 0 < s.volume) (hp : s.tick < 128) :
    checkMonotoneCrossingLex (K := 128) (fun i => supplyAt ops i.val) (fun i => demandAt ops i.val)
      ⟨s.tick, hp⟩ ⟨d, by have := hb.1; omega⟩ s.volume = true := by
  obtain ⟨_, hOks, _, t1, t2, t3, t4, h3, _, hP⟩ := hb
  obtain ⟨_, h6, _⟩ := hP hpos
  obtain ⟨hf1, hf2⟩ := hOks.filled_le
  exact crossing_check hp _ t3 t4 h3 (by omega) (by omega) h6

/-! ## 12. Falsifier: the specification pins the clearing -/

/-- On the book of `falsifier_ownerReceiptsOnly_admits_forged_clearing` (a buy of 4 at tick 3, a sell
    of 4 at tick 1), on which owner receipts admit the clearing `(tick 2, volume 2)`, `BatchSpec`
    admits only volume 4 at tick 1, whatever the reference tick, fills and keys. -/
theorem batchSpec_pins_clearing {s : FbaStmt} {d : Nat} {op0 op1 : OrderOpen}
    (h0 : op0.buy = true ∧ op0.tick = 3 ∧ op0.qty = 4) (h1 : op1.buy = false ∧ op1.tick = 1 ∧ op1.qty = 4)
    (hb : BatchSpec s d [op0, op1]) : s.volume = 4 ∧ s.tick = 1 := by
  obtain ⟨_, _, _, _, _, hd, _, _, hMax, hPos⟩ := hb
  obtain ⟨b0, t0, q0⟩ := h0
  obtain ⟨b1, t1, q1⟩ := h1
  have sA : ∀ t, supplyAt [op0, op1] t = if 1 ≤ t then 4 else 0 := by
    intro t; simp [supplyAt, sumIf, b0, b1, t1, q1]
  have dA : ∀ t, demandAt [op0, op1] t = if t ≤ 3 then 4 else 0 := by
    intro t; simp [demandAt, sumIf, b0, b1, t0, q0]
  have m1 := hMax 1
  rw [sA, dA] at m1 hd
  simp only [Nat.le_refl, ite_true, show (1 : Nat) ≤ 3 from by decide, Nat.min_self] at m1
  have hV : s.volume = 4 := by
    have : min (if 1 ≤ d then 4 else 0) (if d ≤ 3 then 4 else 0) ≤ 4 := by split <;> split <;> simp
    omega
  obtain ⟨hAt, _, hLow⟩ := hPos (by omega)
  have hle := hLow 1 (by rw [sA, dA, hV]; decide)
  rw [sA, dA, hV] at hAt
  refine ⟨hV, ?_⟩
  by_cases h : 1 ≤ s.tick
  · omega
  · simp [h] at hAt


def OrderStmt.checkEncoding (o : OrderStmt) : Bool :=
  decide (o.state.length = 8) && decide (o.digest.length = 13) &&
  o.state.all (fun x => decide (x < p61)) && o.digest.all (fun x => decide (x < p61)) &&
  decide (o.note < 2 ^ 64)

theorem OrderStmt.canon_of_check {o : OrderStmt} (h : o.checkEncoding = true) : o.Canon := by
  simpa only [OrderStmt.checkEncoding, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    OrderStmt.Canon, and_assoc] using h

def FbaStmt.checkEncoding (s : FbaStmt) : Bool :=
  s.orders.all OrderStmt.checkEncoding && decide (s.tick < 2 ^ 7) &&
    decide (s.volume < 2 ^ 34) && decide (s.orders.length < 2 ^ 18)

theorem FbaStmt.canon_of_check {s : FbaStmt} (h : s.checkEncoding = true) : s.Canon := by
  simp only [FbaStmt.checkEncoding, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at h
  exact ⟨fun o ho => OrderStmt.canon_of_check (h.1 o ho), h.2⟩

/-- Load the canonical public statement before running the tape. -/
def checkBatch (s : FbaStmt) (w : Nat → Fp61) : Bool :=
  s.checkEncoding && evalR1csTape (batchTape s) w

theorem batch_of_check (s : FbaStmt) (w : Nat → Fp61) (h : checkBatch s w = true) :
    ∃ d ops, BatchSpec s d ops ∧ OrdersOk s.tick d s.orders ops Acc.zero := by
  obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨d, ops, hb⟩ := batchR_sound s (FbaStmt.canon_of_check he) w ht
  exact ⟨d, ops, hb, hb.2.1⟩

/-- The crossing and the fill bounds refer to the same extracted orders. -/
theorem checked_crossing (s : FbaStmt) (w : Nat → Fp61) (h : checkBatch s w = true)
    (hpos : 0 < s.volume) :
    ∃ (d : Fin 128) (t : Fin 128) (ops : List OrderOpen), t.val = s.tick ∧
      ops.length = s.orders.length ∧ (∀ op ∈ ops, op.fill ≤ op.qty) ∧
      checkMonotoneCrossingLex (K := 128) (fun i => supplyAt ops i.val)
        (fun i => demandAt ops i.val) t d s.volume = true := by
  obtain ⟨d, ops, hb, ho⟩ := batch_of_check s w h
  have hp : s.tick < 128 := (FbaStmt.canon_of_check (Bool.and_eq_true_iff.mp h).1).2.1
  obtain ⟨hlen, hr⟩ := ho.ranges
  exact ⟨⟨d, by have := hb.1; omega⟩, ⟨s.tick, hp⟩, ops, rfl, hlen,
    fun op hm => (hr op hm).2.1, batchSpec_crossing hb hpos hp⟩

end Dsig.DarkCoord.Fba
