import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabSum

/-!
# `Dsig.Curves.Limbs` — multi-word integers in `SLBC` circuits

Big integers are little-endian lists of 64-bit limbs, each limb a `SlabLin` (a witness word or a
`GF(2)`-linear form of witness words). A circuit fragment is a `Piece`: AND rows, 64×64-bit
multiplication rows and sum rows (`Dsig.Compiler.SlabSum.SumRow`), and the *witness steps* that compute every word the fragment introduces from
words computed before it. The steps are what a prover runs (`dsig-curves` interprets them); the
rows are what a verifier checks. Soundness never depends on the steps.

Gadgets, each with a soundness theorem over every witness trace:
* `adcChain xs ys cin base` — `val xs + val ys + cin = val sums + 2^(64 n) * cout`, one AND row and
  one carry word per limb (`SlabDsl.carryRow`); the sums are linear forms, never committed.
* `mulPiece x y lo hi` — one multiplication row, `x * y = lo + 2^64 hi`.
* `widePiece x0 x1 y0 y1 p` — one sum row, `(x0 + 2^64 x1) (y0 + 2^64 y1) = p .. p + 3`.
* `matPiece xs base` — the limbs `xs` copied into fresh words, one linear row each.
* `shlLimbs k xs` — `2^k * val xs` as linear forms over the words `xs` (`0 < k < 64`), no rows.
-/

namespace Dsig.Curves

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-! ## Witness steps and pieces -/

/-- How a prover computes one witness word from words computed earlier. -/
inductive WitOp where
  /-- The carry word of `a + b + bit0(cin)`: bit `i` is the carry out of bit `i`. -/
  | carry (a b cin : SlabLin)
  /-- Low 64 bits of `a * b`. -/
  | mulLo (a b : SlabLin)
  /-- High 64 bits of `a * b`. -/
  | mulHi (a b : SlabLin)
  /-- The value of a linear form. -/
  | lin (a : SlabLin)
  /-- Output word `k` of hint `kind` applied to the words `args` (computed by the prover;
  the rows that follow check whatever the circuit needs of it). -/
  | hint (kind : Nat) (args : List SlabLin) (k : Nat)
  /-- `(a ∧ b) ⊕ c`. -/
  | andXor (a b c : SlabLin)
  /-- Word `k` (of four) of `(a0 + 2^64 a1) * (b0 + 2^64 b1)`. -/
  | mulWide (a0 a1 b0 b1 : SlabLin) (k : Nat)
  deriving DecidableEq, Repr, Inhabited

open Dsig.Compiler.SlabSum in
/-- A multiplication row of a piece: `64×64` (`SLBC` `mulRows`) or a sum row (`SLBC` v4). -/
inductive MulRow where
  | m64 (r : SlabMul64Row)
  | sum (r : SumRow)
  deriving Repr, Inhabited

/-- What a row means. The curve circuits' sum rows are written for the multiplier over
`GF(2^320)` (`Dsig.BinField.bin320`): a sum row means its congruence modulo `2^320 - 1`. -/
def MulRow.Sat : MulRow → (Nat → BitVec 64) → Prop
  | .m64 r, w => r.Sat w
  | .sum r, w => r.Sat 320 w

/-- A circuit fragment: AND rows, multiplication rows and the witness steps of its fresh words. -/
structure Piece where
  ands : List SlabAndRow := []
  muls : List MulRow := []
  steps : List (Nat × WitOp) := []
  deriving Repr, Inhabited

def Piece.empty : Piece := {}

def Piece.append (P Q : Piece) : Piece :=
  ⟨P.ands ++ Q.ands, P.muls ++ Q.muls, P.steps ++ Q.steps⟩

instance : Append Piece := ⟨Piece.append⟩

/-- Every row of the piece holds on `w`. -/
def Piece.Sat (P : Piece) (w : Nat → BitVec 64) : Prop :=
  (∀ r ∈ P.ands, r.Sat w) ∧ (∀ r ∈ P.muls, r.Sat w)

theorem Piece.sat_append {P Q : Piece} {w : Nat → BitVec 64} :
    (P ++ Q).Sat w ↔ P.Sat w ∧ Q.Sat w := by
  show (∀ r ∈ P.ands ++ Q.ands, r.Sat w) ∧ (∀ r ∈ P.muls ++ Q.muls, r.Sat w) ↔ _
  simp only [Piece.Sat, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun r hr => h1 r (Or.inl hr), fun r hr => h2 r (Or.inl hr)⟩,
      ⟨fun r hr => h1 r (Or.inr hr), fun r hr => h2 r (Or.inr hr)⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨fun r hr => hr.elim (a1 r) (b1 r), fun r hr => hr.elim (a2 r) (b2 r)⟩

theorem Piece.sat_empty (w : Nat → BitVec 64) : Piece.empty.Sat w :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-! ## Limb values -/

/-- Value of a little-endian limb list. -/
def limbVal (w : Nat → BitVec 64) : List SlabLin → Nat
  | [] => 0
  | x :: xs => (x.eval w).toNat + 2 ^ 64 * limbVal w xs

@[simp] theorem limbVal_nil (w : Nat → BitVec 64) : limbVal w [] = 0 := rfl

@[simp] theorem limbVal_cons (w : Nat → BitVec 64) (x : SlabLin) (xs : List SlabLin) :
    limbVal w (x :: xs) = (x.eval w).toNat + 2 ^ 64 * limbVal w xs := rfl

theorem limbVal_lt (w : Nat → BitVec 64) : ∀ xs : List SlabLin, limbVal w xs < 2 ^ (64 * xs.length)
  | [] => by simp
  | x :: xs => by
    have h1 := (x.eval w).isLt
    have h2 := limbVal_lt w xs
    have hp : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [limbVal_cons, List.length_cons, hp]
    have : 2 ^ 64 * limbVal w xs + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem limbVal_append (w : Nat → BitVec 64) : ∀ xs ys : List SlabLin,
    limbVal w (xs ++ ys) = limbVal w xs + 2 ^ (64 * xs.length) * limbVal w ys
  | [], ys => by simp
  | x :: xs, ys => by
    have ih := limbVal_append w xs ys
    have hp : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [List.cons_append, limbVal_cons, ih, List.length_cons, hp]
    grind

theorem limbVal_take_drop (w : Nat → BitVec 64) (xs : List SlabLin) (k : Nat) (hk : k ≤ xs.length) :
    limbVal w xs = limbVal w (xs.take k) + 2 ^ (64 * k) * limbVal w (xs.drop k) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [limbVal_append, List.length_take, Nat.min_eq_left hk]

/-- A piece built by appending `f x` for every `x` of a list holds iff each `f x` holds. -/
theorem foldr_sat {α : Type} (f : α → Piece) (w : Nat → BitVec 64) :
    ∀ xs : List α, (xs.foldr (fun x acc => f x ++ acc) Piece.empty).Sat w → ∀ x ∈ xs, (f x).Sat w
  | [], _, _, hx => nomatch hx
  | y :: ys, h, x, hx => by
    rw [List.foldr_cons] at h
    obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact foldr_sat f w ys h2 x hx

/-- The limbs of a list of witness words. -/
def wordsLin (idx : List Nat) : List SlabLin := idx.map SlabLin.word

theorem limbVal_wordsLin (w : Nat → BitVec 64) : ∀ idx : List Nat,
    limbVal w (wordsLin idx) = limbVal w (idx.map fun i => SlabLin.word i)
  | _ => rfl

/-! ## Carry chains -/

/-- `x >>> 63` has no bit above bit 0. -/
theorem sr63_bits (x : BitVec 64) : ∀ i, 0 < i → (x >>> 63).getLsbD i = false := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact shr63_bit_succ x j

theorem sr63_toNat (x : BitVec 64) : ((x >>> 63).getLsbD 0).toNat = (x >>> 63).toNat := by
  rw [shr63_bit_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq]
  have := x.isLt
  have : x.toNat / 2 ^ 63 < 2 := by omega
  by_cases hh : x.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega

theorem sr63_le_one (x : BitVec 64) : (x >>> 63).toNat ≤ 1 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- Bit-0 carry-in of a linear form whose value has no bit above bit 0. -/
def CinOk (w : Nat → BitVec 64) (cin : SlabLin) : Prop :=
  ∀ i, 0 < i → (cin.eval w).getLsbD i = false

theorem cinOk_sr63 (w : Nat → BitVec 64) (c : Nat) : CinOk w (sr63 c) := by
  intro i hi; rw [eval_sr63]; exact sr63_bits _ i hi

theorem cinOk_zero (w : Nat → BitVec 64) : CinOk w SlabLin.zero := by
  intro i _; rw [eval_zero]; simp

/-- Numeric value of a carry-in. -/
def cinVal (w : Nat → BitVec 64) (cin : SlabLin) : Nat := ((cin.eval w).getLsbD 0).toNat

/-- A carry-in is its own value: bit 0 is all it has. -/
theorem cinOk_toNat {w : Nat → BitVec 64} {cin : SlabLin} (h : CinOk w cin) :
    (cin.eval w).toNat = cinVal w cin := by
  have hx : cin.eval w = BitVec.setWidth 64 (BitVec.ofBool ((cin.eval w).getLsbD 0)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => cases (cin.eval w).getLsbD 0 <;> simp
    | succ n => rw [h (n + 1) (by omega)]; simp
  unfold cinVal
  conv => lhs; rw [hx]
  cases (cin.eval w).getLsbD 0 <;> simp

theorem cinVal_sr63 (w : Nat → BitVec 64) (c : Nat) : cinVal w (sr63 c) = (w c >>> 63).toNat := by
  rw [cinVal, eval_sr63, sr63_toNat]

theorem cinVal_zero (w : Nat → BitVec 64) : cinVal w SlabLin.zero = 0 := by
  simp [cinVal, eval_zero]

/-- The sum limb of `carryRow a b cin c`. -/
def sumLin (a b cin : SlabLin) (c : Nat) : SlabLin := (a.xor b).xor ((sl1 c).xor cin)

/-- One `carryRow` as an addition with carry: `a + b + cin = s + 2^64 * cout`. -/
theorem adc_sound {w : Nat → BitVec 64} {a b cin : SlabLin} {c : Nat} (hci : CinOk w cin)
    (h : (carryRow a b cin c).Sat w) :
    (a.eval w).toNat + (b.eval w).toNat + cinVal w cin =
      ((sumLin a b cin c).eval w).toNat + 2 ^ 64 * (w c >>> 63).toNat := by
  obtain ⟨hc, hs⟩ := carryRow_spec hci h
  have hse : (sumLin a b cin c).eval w = a.eval w ^^^ b.eval w ^^^ ((w c <<< 1) ^^^ cin.eval w) := by
    simp only [sumLin, eval_xor, eval_sl1]
  rw [hse, hs, hc]
  unfold cinVal
  have := (a.eval w).isLt
  have := (b.eval w).isLt
  have : ((cin.eval w).getLsbD 0).toNat ≤ 1 := Bool.toNat_le _
  split <;> omega

/-- Add `ys` (zero-padded) to `xs` with carry-in `cin`, carry words at `base, base + 1, …`.
Returns the piece, the sum limbs and the carry out (a linear form, `0` or `1`). -/
def adcChain : List SlabLin → List SlabLin → SlabLin → Nat → Piece × List SlabLin × SlabLin
  | [], _, cin, _ => (Piece.empty, [], cin)
  | x :: xs, ys, cin, base =>
    let y := ys.headD SlabLin.zero
    let r := adcChain xs ys.tail (sr63 base) (base + 1)
    (⟨carryRow x y cin base :: r.1.ands, r.1.muls, (base, .carry x y cin) :: r.1.steps⟩,
      sumLin x y cin base :: r.2.1, r.2.2)

theorem adcChain_len : ∀ (xs ys : List SlabLin) (cin : SlabLin) (base : Nat),
    (adcChain xs ys cin base).2.1.length = xs.length
  | [], _, _, _ => rfl
  | x :: xs, ys, cin, base => by
    simp only [adcChain, List.length_cons, adcChain_len xs ys.tail (sr63 base) (base + 1)]

theorem adcChain_cout_ok (w : Nat → BitVec 64) : ∀ (xs ys : List SlabLin) (cin : SlabLin) (base : Nat),
    CinOk w cin → CinOk w (adcChain xs ys cin base).2.2
  | [], _, _, _, h => h
  | _ :: xs, ys, _, base, _ => adcChain_cout_ok w xs ys.tail (sr63 base) (base + 1) (cinOk_sr63 w base)

theorem limbVal_pad (w : Nat → BitVec 64) (ys : List SlabLin) :
    limbVal w ys = ((ys.headD SlabLin.zero).eval w).toNat + 2 ^ 64 * limbVal w ys.tail := by
  cases ys with
  | nil => simp [eval_zero]
  | cons y ys => rfl

/-- **Soundness of a carry chain.** -/
theorem adcChain_sound (w : Nat → BitVec 64) : ∀ (xs ys : List SlabLin) (cin : SlabLin) (base : Nat),
    ys.length ≤ xs.length → CinOk w cin → (adcChain xs ys cin base).1.Sat w →
    limbVal w xs + limbVal w ys + cinVal w cin =
      limbVal w (adcChain xs ys cin base).2.1 +
        2 ^ (64 * xs.length) * cinVal w (adcChain xs ys cin base).2.2
  | [], ys, cin, _, hl, _, _ => by
    have : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp [adcChain]
  | x :: xs, ys, cin, base, hl, hci, h => by
    have hrow : (carryRow x (ys.headD SlabLin.zero) cin base).Sat w := h.1 _ (List.mem_cons_self ..)
    have hrest : (adcChain xs ys.tail (sr63 base) (base + 1)).1.Sat w :=
      ⟨fun r hr => h.1 r (List.mem_cons_of_mem _ hr), h.2⟩
    have hl' : ys.tail.length ≤ xs.length := by simp at hl ⊢; omega
    have ih := adcChain_sound w xs ys.tail (sr63 base) (base + 1) hl' (cinOk_sr63 w base) hrest
    have hstep := adc_sound hci hrow
    rw [cinVal_sr63] at ih
    have hp : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [adcChain, limbVal_cons, List.length_cons, hp]
    rw [limbVal_pad w ys]
    grind

/-- A carry chain whose carry out is constrained to `0`: `val xs + val ys = val sums`. -/
def addChain (xs ys : List SlabLin) (base : Nat) : Piece × List SlabLin :=
  let r := adcChain xs ys SlabLin.zero base
  (r.1 ++ ⟨[SlabAndRow.eqLin r.2.2 SlabLin.zero], [], []⟩, r.2.1)

theorem addChain_len (xs ys : List SlabLin) (base : Nat) : (addChain xs ys base).2.length = xs.length :=
  adcChain_len xs ys SlabLin.zero base

/-- **Soundness of a carry chain without carry out.** -/
theorem addChain_sound {w : Nat → BitVec 64} {xs ys : List SlabLin} {base : Nat}
    (hl : ys.length ≤ xs.length) (h : (addChain xs ys base).1.Sat w) :
    limbVal w xs + limbVal w ys = limbVal w (addChain xs ys base).2 := by
  obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
  have hs := adcChain_sound w xs ys SlabLin.zero base hl (cinOk_zero w) h1
  have hz : ((adcChain xs ys SlabLin.zero base).2.2).eval w = 0#64 := by
    have := (eqLin_sat_iff w _ _).1 (h2.1 _ (List.mem_singleton_self _))
    rw [this, eval_zero]
  have hc : cinVal w (adcChain xs ys SlabLin.zero base).2.2 = 0 := by
    simp [cinVal, hz]
  rw [cinVal_zero, hc] at hs
  simpa [addChain] using hs

/-! ## Multiplication rows -/

/-- One `64×64 → 128` row: `x * y = w lo + 2^64 * w hi`. -/
def mulPiece (x y : SlabLin) (lo hi : Nat) : Piece :=
  ⟨[], [.m64 ⟨x, y, SlabLin.word lo, SlabLin.word hi⟩], [(lo, .mulLo x y), (hi, .mulHi x y)]⟩

theorem mulPiece_sound {w : Nat → BitVec 64} {x y : SlabLin} {lo hi : Nat}
    (h : (mulPiece x y lo hi).Sat w) :
    (x.eval w).toNat * (y.eval w).toNat = (w lo).toNat + 2 ^ 64 * (w hi).toNat := by
  have := h.2 _ (List.mem_singleton_self _)
  simpa [MulRow.Sat, SlabMul64Row.Sat, eval_word] using this

/-- One wide row: the words `x0, x1` times `y0, y1` in the four words `p .. p + 3`, a sum row of
one product. -/
def widePiece (x0 x1 y0 y1 p : Nat) : Piece :=
  ⟨[], [.sum (Dsig.Compiler.SlabSum.SumRow.product [x0, x1] [y0, y1] [p, p + 1, p + 2, p + 3])],
    (List.range 4).map fun k => (p + k,
      .mulWide (SlabLin.word x0) (SlabLin.word x1) (SlabLin.word y0) (SlabLin.word y1) k)⟩

theorem widePiece_sound {w : Nat → BitVec 64} {x0 x1 y0 y1 p : Nat} (h : (widePiece x0 x1 y0 y1 p).Sat w) :
    ((w x0).toNat + 2 ^ 64 * (w x1).toNat) * ((w y0).toNat + 2 ^ 64 * (w y1).toNat) =
      (w p).toNat + 2 ^ 64 * (w (p + 1)).toNat + 2 ^ 128 * (w (p + 2)).toNat + 2 ^ 192 * (w (p + 3)).toNat := by
  have hr : MulRow.Sat (.sum (Dsig.Compiler.SlabSum.SumRow.product [x0, x1] [y0, y1] [p, p + 1, p + 2, p + 3])) w :=
    h.2 _ (List.mem_singleton_self _)
  have := Dsig.Compiler.SlabSum.SumRow.product_sound (by simp) (by simp) hr
  simp only [Dsig.Compiler.SlabSum.wordsVal_cons, Dsig.Compiler.SlabSum.wordsVal_nil, Nat.mul_zero,
    Nat.add_zero] at this
  rw [this]
  have e1 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  have e2 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add, ← Nat.pow_add]
  rw [e1, e2]
  grind

/-- The words `idx` as limbs have the value of the words. -/
theorem limbVal_wordsLin_eq (w : Nat → BitVec 64) : ∀ idx : List Nat,
    limbVal w (wordsLin idx) = Dsig.Compiler.SlabSum.wordsVal w idx
  | [] => rfl
  | i :: is => by
    simp only [wordsLin, List.map_cons, limbVal_cons, Dsig.Compiler.SlabSum.wordsVal_cons, eval_word]
    rw [← limbVal_wordsLin_eq w is]
    rfl

/-! ## Materialization -/

/-- Copy the limbs `xs` into the words `base, base + 1, …` (one linear row each). -/
def matPiece : List SlabLin → Nat → Piece
  | [], _ => Piece.empty
  | x :: xs, base =>
    let r := matPiece xs (base + 1)
    ⟨SlabAndRow.eqLin (SlabLin.word base) x :: r.ands, r.muls, (base, .lin x) :: r.steps⟩

/-- The fresh words of `matPiece xs base`. -/
def matWords (n base : Nat) : List SlabLin := (List.range n).map fun i => SlabLin.word (base + i)

theorem matWords_succ (n base : Nat) :
    matWords (n + 1) base = SlabLin.word base :: matWords n (base + 1) := by
  simp only [matWords, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]

theorem matWords_length (n base : Nat) : (matWords n base).length = n := by simp [matWords]

theorem matPiece_sound (w : Nat → BitVec 64) : ∀ (xs : List SlabLin) (base : Nat),
    (matPiece xs base).Sat w → limbVal w (matWords xs.length base) = limbVal w xs
  | [], _, _ => by simp [matWords]
  | x :: xs, base, h => by
    have hrow : (SlabAndRow.eqLin (SlabLin.word base) x).Sat w := h.1 _ (List.mem_cons_self ..)
    have hrest : (matPiece xs (base + 1)).Sat w :=
      ⟨fun r hr => h.1 r (List.mem_cons_of_mem _ hr), h.2⟩
    have ih := matPiece_sound w xs (base + 1) hrest
    have he := (eqLin_sat_iff w _ _).1 hrow
    rw [List.length_cons, matWords_succ, limbVal_cons, limbVal_cons, ih, he]

/-! ## Shifts across limbs -/

/-- `w i <<< k`. -/
def shlW (k : Nat) (i : Nat) : SlabLin := SlabLin.shift i (.sll (UInt8.ofNat k))
/-- `w i >>> (64 - k)`. -/
def shrW (k : Nat) (i : Nat) : SlabLin := SlabLin.shift i (.srl (UInt8.ofNat (64 - k)))

/-- The limbs of `2^k * val (words idx)`: one limb longer than `idx`. -/
def shlAux (k : Nat) : SlabLin → List Nat → List SlabLin
  | carry, [] => [carry]
  | carry, i :: is => (shlW k i).xor carry :: shlAux k (shrW k i) is

def shlLimbs (k : Nat) (idx : List Nat) : List SlabLin := shlAux k SlabLin.zero idx

theorem shlAux_length (k : Nat) : ∀ (c : SlabLin) (idx : List Nat), (shlAux k c idx).length = idx.length + 1
  | _, [] => rfl
  | _, _ :: is => by simp [shlAux, shlAux_length k _ is]

theorem xor_toNat_of_disjoint (a b : BitVec 64) (h : a &&& b = 0#64) :
    (a ^^^ b).toNat = a.toNat + b.toNat := by
  have hx : a ^^^ b = a + b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add hi, BitVec.carry_of_and_eq_zero h]
    simp
  rw [hx, BitVec.toNat_add_of_and_eq_zero h]

theorem shl_eval (w : Nat → BitVec 64) (k i : Nat) (hk : 0 < k) (hk' : k < 64) :
    ((shlW k i).eval w).toNat = (w i).toNat * 2 ^ k % 2 ^ 64 := by
  have hs : (UInt8.ofNat k).toNat = k := by
    simp; omega
  rw [shlW, eval_shift, eval_sll _ _ (by rw [hs]; exact hk'), hs, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]

theorem shr_eval (w : Nat → BitVec 64) (k i : Nat) (hk : 0 < k) (hk' : k < 64) :
    ((shrW k i).eval w).toNat = (w i).toNat / 2 ^ (64 - k) := by
  have hs : (UInt8.ofNat (64 - k)).toNat = 64 - k := by
    simp; omega
  rw [shrW, eval_shift, eval_srl _ _ (by rw [hs]; omega), hs, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

/-- **Shift soundness:** for `0 < k < 64`, the limbs `shlAux k c idx` hold
`2^k * val idx + c` when `c < 2^k`. -/
theorem shlAux_val (w : Nat → BitVec 64) (k : Nat) (hk : 0 < k) (hk' : k < 64) :
    ∀ (c : SlabLin) (idx : List Nat), (c.eval w).toNat < 2 ^ k →
      limbVal w (shlAux k c idx) = 2 ^ k * limbVal w (wordsLin idx) + (c.eval w).toNat
  | c, [], _ => by simp [shlAux, wordsLin]
  | c, i :: is, hc => by
    have hlo := shl_eval w k i hk hk'
    have hhi := shr_eval w k i hk hk'
    have hx := (w i).isLt
    -- the shifted word and the carry occupy disjoint bits
    have hdis : (shlW k i).eval w &&& c.eval w = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hjk : j < k
      · have : ((shlW k i).eval w).getLsbD j = false := by
          have hs : (UInt8.ofNat k).toNat = k := by simp; omega
          rw [shlW, eval_shift, eval_sll _ _ (by rw [hs]; exact hk'), hs, BitVec.getLsbD_shiftLeft]
          simp [hjk]
        rw [this, Bool.false_and]
      · have : (c.eval w).getLsbD j = false := by
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
          have : (c.eval w).toNat / 2 ^ j = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [this]
        rw [this, Bool.and_false]
    have hcar : ((shrW k i).eval w).toNat < 2 ^ k := by
      rw [hhi]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, show 64 - k + k = 64 by omega]
      exact hx
    have ih := shlAux_val w k hk hk' (shrW k i) is hcar
    simp only [shlAux, limbVal_cons, eval_xor, wordsLin, List.map_cons, eval_word] at ih ⊢
    rw [xor_toNat_of_disjoint _ _ hdis, ih, hlo, hhi]
    -- `x * 2^k = (x * 2^k) % 2^64 + 2^64 * (x / 2^(64 - k))`
    have hsplit : (w i).toNat * 2 ^ k = (w i).toNat * 2 ^ k % 2 ^ 64 + 2 ^ 64 * ((w i).toNat / 2 ^ (64 - k)) := by
      have h1 := Nat.mod_add_div ((w i).toNat * 2 ^ k) (2 ^ 64)
      have h2 : (w i).toNat * 2 ^ k / 2 ^ 64 = (w i).toNat / 2 ^ (64 - k) := by
        rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← Nat.pow_add]; congr 1; omega,
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      omega
    grind

theorem shlLimbs_val (w : Nat → BitVec 64) (k : Nat) (hk : 0 < k) (hk' : k < 64) (idx : List Nat) :
    limbVal w (shlLimbs k idx) = 2 ^ k * limbVal w (wordsLin idx) := by
  have := shlAux_val w k hk hk' SlabLin.zero idx (by rw [eval_zero]; simpa using Nat.two_pow_pos k)
  rw [shlLimbs, this, eval_zero]
  simp

theorem shlLimbs_length (k : Nat) (idx : List Nat) : (shlLimbs k idx).length = idx.length + 1 :=
  shlAux_length k _ idx

/-! ## `38 c` for a word `c ∈ {0, 1}` -/

/-- `38 · w i` as a linear form, exact when `w i ≤ 1`. -/
def k38 (i : Nat) : SlabLin := (shlW 5 i).xor ((shlW 2 i).xor (shlW 1 i))

theorem k38_eval (w : Nat → BitVec 64) (i : Nat) (h : (w i).toNat ≤ 1) :
    ((k38 i).eval w).toNat = 38 * (w i).toNat := by
  have hk : ∀ k : Nat, 0 < k → k < 64 → (UInt8.ofNat k).toNat = k := by intro k _ hk; simp; omega
  simp only [k38, eval_xor, shlW, eval_shift]
  rw [eval_sll _ _ (by rw [hk 5 (by decide) (by decide)]; decide),
    eval_sll _ _ (by rw [hk 2 (by decide) (by decide)]; decide),
    eval_sll _ _ (by rw [hk 1 (by decide) (by decide)]; decide)]
  have : w i = 0#64 ∨ w i = 1#64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
    · right; exact BitVec.eq_of_toNat_eq (by simpa using h1)
  rcases this with h0 | h0 <;> simp [h0] <;> decide


end Dsig.Curves
