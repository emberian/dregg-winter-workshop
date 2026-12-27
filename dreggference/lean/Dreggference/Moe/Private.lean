-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Moe.Nibbles

/-!
# A routed `MXFP4` network with private weights, as a circuit

A receipt in the clear gives its weights away (`PublicRows`). Hiding the claims under one-time pads does not help while the
verifier runs the network on the activations: whatever it needs for that is what determines the weights. Here everything between the
input and the verdict is private: the weights with their block scales, the router's logits, the route, the activations. The public words are
a salted Keccak-256 commitment to the weights, the input and the verdict.

**The network** (`verdict`). The input is a row of features, each set or not. A router gives each expert a logit; the largest one's expert
is taken, the first among equals (`best`). An expert has a hidden layer, `clip` of its products, and one row that gives the logit of the
verdict. Matrices are rows of blocks: thirty-two codes and a scale, `twice code * 2^shift`, the shift from the scale's byte above the unit
(`Mxfp4`). Products are exact. `clip` drops what is negative, takes off `17` places and saturates at `2^15 - 1`: activations in units of `2^-8`.

**The circuit** (`circuit`). A hidden layer takes about two and a half rows for each weight of the expert that was taken; the other experts
cost one row for each word of their codes, for the choice among them and, as every weight does, their part of the hash.

`circuit_sound`: a trace that satisfies the circuit holds a salt and weights that open the commitment, and the verdict is theirs.
`same_weights`: so two verdicts under one commitment are of the same weights, or the two traces show a Keccak-256 collision.
That the public words and the proof say nothing more is the proof system's hiding, and that the commitment says nothing is Keccak's,
with 32 random bytes in front of the weights.
-/

namespace Dreggference.Moe.Private
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabDsl PanZk.Zkvm.WithdrawalScreen
open PanZk.Keccak.Keccak256Slab (keccak256FlatW keccak256FlatW_sound keccak256Words)
open Mxfp4 (twice)
open Nibbles
set_option autoImplicit false

/-! ## The network -/

/-- Words of weights by their place. -/
abbrev Words := Nat → BitVec 64

/-- Block `k` of a matrix of `n` at word `o`: two words of codes each, then the scales, eight to a word. -/
def codes (m : Words) (o k half : Nat) : BitVec 64 := m (o + 2 * k + half)

def shiftBits (x : BitVec 64) (k : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => shiftBits x k b + if x.getLsbD (8 * (k % 8) + b) then 2 ^ b else 0

/-- What the scale's byte takes the block's integers up by. -/
def shift (m : Words) (o n k : Nat) : Nat := shiftBits (m (o + 2 * n + k / 8)) k 5

/-- A block's product with thirty-two features. -/
def blockDot (m : Words) (o n k : Nat) (x0 x1 : BitVec 64) : Int :=
  2 ^ shift m o n k * (part (codes m o k 0) x0 + part (codes m o k 1) x1)

/-- The product of `q` blocks from `k` on with the features `x`, a lane for each. -/
def rowDot (m : Words) (o n k q : Nat) (x : Words) : Int := total (fun j => blockDot m o n (k + j) (x (2 * j)) (x (2 * j + 1))) q 0

def clip (z : Int) : Nat := min (z.toNat / 2 ^ 17) 32767

/-- A code of a block, as twice its element. -/
def element (m : Words) (o k j : Nat) : Int := twice (codeOf (nib (codes m o k (j / 16)) (j % 16)))

/-- A block's product with thirty-two activations. -/
def blockMul (m : Words) (o n k : Nat) (h : Nat → Nat) : Int :=
  2 ^ shift m o n k * total (fun j => (h j : Int) * element m o k j) 32 0

/-- The first of the largest among `f 0 … f n`. -/
def best (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | n + 1 => if f (n + 1) ≤ f (best f n) then best f n else n + 1

theorem best_le (f : Nat → Int) : ∀ n, best f n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by have := best_le f n; rw [best]; split <;> omega

theorem best_spec (f : Nat → Int) : ∀ n, (∀ j ≤ n, f j ≤ f (best f n)) ∧ ∀ j < best f n, f j < f (best f n)
  | 0 => ⟨fun j h => by rw [Nat.le_zero.mp h]; exact Int.le_refl _, fun j h => absurd h (Nat.not_lt_zero j)⟩
  | n + 1 => by
    have ih := best_spec f n
    rw [best]
    split
    · next h => exact ⟨fun j hj => by rcases Nat.lt_or_eq_of_le hj with hj | rfl; exact ih.1 j (by omega); exact h, ih.2⟩
    · next h =>
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · have := ih.1 j (by omega); omega
        · exact Int.le_refl _
      · have := ih.1 j (by omega); omega

structure Shape where
  /-- One less than the experts. -/
  others : Nat
  /-- Blocks in a row of features. -/
  q : Nat
  /-- Blocks in a row of activations. -/
  r : Nat

namespace Shape

/-- Words of a matrix of `n` blocks. -/
def words (n : Nat) : Nat := 2 * n + (n + 7) / 8

def routerBlocks (s : Shape) : Nat := (s.others + 1) * s.q
/-- An expert's: a row for each of its `32 r` activations, and the last row. -/
def expertBlocks (s : Shape) : Nat := 32 * s.r * s.q + s.r
def expertWords (s : Shape) : Nat := words s.expertBlocks
def expertAt (s : Shape) (e : Nat) : Nat := words s.routerBlocks + e * s.expertWords
def total (s : Shape) : Nat := s.expertAt (s.others + 1)

structure Ok (s : Shape) : Prop where
  q : s.q ≤ 2 ^ 20
  r : s.r ≤ 2 ^ 5

end Shape

variable (s : Shape)

def router (m : Words) (x : Words) (e : Nat) : Int := rowDot m 0 s.routerBlocks (e * s.q) s.q x

/-- The verdict's logit from an expert whose words are `m`. -/
def hidden (m : Words) (x : Words) (i : Nat) : Nat := clip (rowDot m 0 s.expertBlocks (i * s.q) s.q x)

def expert (m : Words) (x : Words) : Int :=
  total (fun t => blockMul m 0 s.expertBlocks (32 * s.r * s.q + t) fun j => hidden s m x (32 * t + j)) s.r 0

def logit (m : Words) (x : Words) : Int := expert s (fun i => m (s.expertAt (best (router s m x) s.others) + i)) x

/-- `1` clean, `2` suspicious. -/
def verdict (m : Words) (x : Words) : Nat := if 0 < logit s m x then 2 else 1

/-! ## Sizes -/

theorem total_abs (f : Nat → Int) (b : Nat) : ∀ k i, (∀ j, (f j).natAbs ≤ b) → (total f k i).natAbs ≤ k * b
  | 0, _, _ => by simp [total]
  | k + 1, i, h => by have := total_abs f b k (i + 1) h; have := h i; rw [total, Nat.succ_mul]; omega

theorem part_abs (p x : BitVec 64) : (part p x).natAbs ≤ 192 := total_abs _ 12 16 0 fun _ => Mxfp4.twice_bound _

theorem shiftBits_lt (x : BitVec 64) (k : Nat) : ∀ b, shiftBits x k b < 2 ^ b
  | 0 => by simp [shiftBits]
  | b + 1 => by have := shiftBits_lt x k b; rw [shiftBits, Nat.pow_succ]; split <;> omega

theorem scaled_abs (m : Words) (o n k b : Nat) (z : Int) (h : z.natAbs ≤ b) : (2 ^ shift m o n k * z).natAbs ≤ 2 ^ 31 * b := by
  have : shift m o n k ≤ 31 := by have := shiftBits_lt (m (o + 2 * n + k / 8)) k 5; unfold shift; omega
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) this) h

theorem rowDot_abs (m : Words) (o n k q : Nat) (x : Words) (hq : q ≤ 2 ^ 20) : (rowDot m o n k q x).natAbs < 2 ^ 61 := by
  have := total_abs (fun j => blockDot m o n (k + j) (x (2 * j)) (x (2 * j + 1))) (2 ^ 31 * 384) q 0 fun j =>
    scaled_abs m o n (k + j) 384 _ (by have := part_abs (codes m o (k + j) 0) (x (2 * j)); have := part_abs (codes m o (k + j) 1) (x (2 * j + 1)); omega)
  have := Nat.mul_le_mul_right (2 ^ 31 * 384) hq
  unfold rowDot
  omega

theorem clip_le (z : Int) : clip z ≤ 32767 := Nat.min_le_right _ _

theorem expert_abs (ok : s.Ok) (m x : Words) : (expert s m x).natAbs < 2 ^ 61 := by
  have := total_abs (fun t => blockMul m 0 s.expertBlocks (32 * s.r * s.q + t) fun j => hidden s m x (32 * t + j)) (2 ^ 31 * (32 * (32767 * 12)))
    s.r 0 fun t => scaled_abs m _ _ _ _ _ (total_abs _ _ 32 0 fun j => by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (clip_le _) (Mxfp4.twice_bound _))
  have := Nat.mul_le_mul_right (2 ^ 31 * (32 * (32767 * 12))) ok.r
  unfold expert
  omega

/-! ## Rows -/

/-- `if keep then a else b`, for a word `keep` that is all ones or zero: one row. -/
def muxW (keep a b : SlabLin) : SlabM WWord := defW fun x => ⟨keep, a.xor b, x.lin.xor b⟩

theorem muxW_sound (w : Nat → BitVec 64) (keep a b : SlabLin) (c : Bool) (h : keep.eval w = maskOf c) :
    SlabSound w (muxW keep a b) (fun x => x.val w = if c then a.eval w else b.eval w) := by
  refine (defW_sound w _).weaken fun x hx => ?_
  have hx := (PanZk.Keccak.Keccak256Slab.andRow_sat_iff w _ _ _).1 hx
  rw [eval_xor, eval_xor, WWord.eval_lin, h] at hx
  have : x.val w = (maskOf c &&& (a.eval w ^^^ b.eval w)) ^^^ b.eval w := by rw [← hx, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [this]
  cases c
  · simp [maskOf]
  · rw [maskOf, ite_eq_left rfl, BitVec.allOnes_and, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, ite_eq_left rfl]

/-- `acc + f i + …`, `k` terms. -/
def totalW (f : Nat → SlabM WWord) : Nat → Nat → Opd → SlabM Opd
  | 0, _, acc => pure acc
  | k + 1, i, acc => do
    let t ← f i
    let y ← addW acc (.word t)
    totalW f k (i + 1) (.word y)

theorem word0 (w : Nat → BitVec 64) (x : WWord) : (Opd.word x).val w = x.val w := by simp

theorem totalW_sound (w : Nat → BitVec 64) (f : Nat → SlabM WWord) (g : Nat → Int) : ∀ (k i : Nat) (acc : Opd) (z : Int),
    acc.val w = BitVec.ofInt 64 z → (∀ j, i ≤ j → j < i + k → SlabSound w (f j) fun t => t.val w = BitVec.ofInt 64 (g j)) →
    SlabSound w (totalW f k i acc) (fun y => y.val w = BitVec.ofInt 64 (z + total g k i))
  | 0, _, _, _, h, _ => .pure w _ (by rw [h, total, Int.add_zero])
  | k + 1, i, acc, z, h, hf => by
    unfold totalW
    apply (hf i (by omega) (by omega)).step; intro t ht
    apply (addW_sound w _ _).step; intro y hy
    refine (totalW_sound w f g k (i + 1) _ (z + g i) ?_ fun j h1 h2 => hf j (by omega) (by omega)).weaken fun o ho => ?_
    · rw [word0, hy, h, word0, ht, BitVec.ofInt_add]
    · rw [ho, total, Int.add_assoc]

/-- A word taken up by the shift in a scale's byte: two rows for each of `b` bits. -/
def scaleW (x : WWord) (k : Nat) : Nat → WWord → SlabM WWord
  | 0, y => pure y
  | b + 1, y => do
    let y ← scaleW x k b y
    let c ← bitW x (Fin.ofNat 64 (8 * (k % 8) + b))
    muxW c (y.shift (shOp (2 ^ b))) y.lin

theorem scaleW_sound (w : Nat → BitVec 64) (x : WWord) (k : Nat) (y : WWord) (z : Int) (hy : y.val w = BitVec.ofInt 64 z) : ∀ b ≤ 5,
    SlabSound w (scaleW x k b y) (fun t => t.val w = BitVec.ofInt 64 (2 ^ shiftBits (x.val w) k b * z))
  | 0, _ => .pure w _ (by simp [hy, shiftBits])
  | b + 1, hb => by
    unfold scaleW
    apply (scaleW_sound w x k y z hy b (by omega)).step; intro t ht
    apply (bitW_sound w x _).step; intro c hc
    refine (muxW_sound w _ _ _ _ hc).weaken fun u hu => ?_
    have two : 2 ^ b ≤ 64 := Nat.le_trans (Nat.pow_le_pow_right (by decide) (show b ≤ 4 by omega)) (by decide)
    have fin : (Fin.ofNat 64 (8 * (k % 8) + b)).val = 8 * (k % 8) + b := by simp [Fin.ofNat]; omega
    rw [hu, WWord.eval_shift, eval_shOp _ two, WWord.eval_lin, ht, fin, shiftBits, shl_ofInt]
    split
    · rw [Int.pow_add, ← Int.mul_assoc, Int.mul_comm (2 ^ 2 ^ b)]
    · rw [Nat.add_zero]

/-- The words of a matrix in the trace, by their place. -/
abbrev Wires := Nat → WWord

/-- `p - n`. -/
def subW (p n : Opd) : SlabM WWord := do
  let d ← addW p.not n
  linW ((Opd.word d).not.lin 0)

theorem subW_sound (w : Nat → BitVec 64) (p n : Opd) (a b : Int) (hp : p.val w = BitVec.ofInt 64 a) (hn : n.val w = BitVec.ofInt 64 b) :
    SlabSound w (subW p n) (fun y => y.val w = BitVec.ofInt 64 (a - b)) := by
  unfold subW
  apply (addW_sound w _ _).step; intro d hd
  refine (linW_sound w _).weaken fun y hy => ?_
  rw [hy, Opd.eval_lin, Fin.val_zero, BitVec.shiftLeft_zero, Opd.val_not, word0, hd, Opd.val_not, hp, hn, not_ofInt, ← BitVec.ofInt_add, not_ofInt]
  congr 1; omega

def blockDotW (m : Wires) (o n k : Nat) (x0 x1 : WWord) : SlabM WWord := do
  let a ← laneW (m (o + 2 * k + 0)).lin x0.lin
  let b ← laneW (m (o + 2 * k + 1)).lin x1.lin
  let p ← addW (.word a.1) (.word b.1)
  let q ← addW (.word a.2) (.word b.2)
  let d ← subW (.word p) (.word q)
  scaleW (m (o + 2 * n + k / 8)) k 5 d

theorem ofNat_ofInt (x : BitVec 64) : x = BitVec.ofInt 64 (x.toNat : Int) := by simp

/-- What a trace holds at some wires. -/
def held (w : Nat → BitVec 64) (m : Wires) : Words := fun i => (m i).val w

theorem blockDotW_sound (w : Nat → BitVec 64) (m : Wires) (o n k : Nat) (x0 x1 : WWord) :
    SlabSound w (blockDotW m o n k x0 x1) (fun y => y.val w = BitVec.ofInt 64 (blockDot (held w m) o n k (x0.val w) (x1.val w))) := by
  unfold blockDotW
  apply (laneW_sound w _ _).step; intro a ha
  apply (laneW_sound w _ _).step; intro b hb
  apply (addW_sound w _ _).step; intro p hp
  apply (addW_sound w _ _).step; intro q hq
  rw [word0, word0, ofNat_ofInt (a.1.val w), ofNat_ofInt (b.1.val w), ← BitVec.ofInt_add] at hp
  rw [word0, word0, ofNat_ofInt (a.2.val w), ofNat_ofInt (b.2.val w), ← BitVec.ofInt_add] at hq
  apply (subW_sound w _ _ _ _ ((word0 w p).trans hp) ((word0 w q).trans hq)).step; intro d hd
  refine (scaleW_sound w _ k d _ hd 5 (Nat.le_refl 5)).weaken fun y hy => ?_
  rw [hy]
  congr 2
  rw [WWord.eval_lin, WWord.eval_lin] at ha hb
  show _ = part ((m _).val w) _ + part ((m _).val w) _
  omega

def rowDotW (m : Wires) (o n k q : Nat) (x : Wires) : SlabM Opd :=
  totalW (fun j => blockDotW m o n (k + j) (x (2 * j)) (x (2 * j + 1))) q 0 (.const 0)

theorem rowDotW_sound (w : Nat → BitVec 64) (m : Wires) (o n k q : Nat) (x : Wires) :
    SlabSound w (rowDotW m o n k q x) (fun y => y.val w = BitVec.ofInt 64 (rowDot (held w m) o n k q (held w x))) := by
  refine (totalW_sound w _ (fun j => blockDot (held w m) o n (k + j) (held w x (2 * j)) (held w x (2 * j + 1))) q 0 _ 0 (by simp)
    fun j _ _ => blockDotW_sound w m o n (k + j) _ _).weaken fun y hy => ?_
  rw [hy, Int.zero_add]; rfl

/-- Three rows. -/
def clipW (z : WWord) : SlabM WWord := do
  let r ← reluW z
  let over ← leW (.const (BitVec.ofNat 64 (2 ^ 32))) (.word r)
  muxW over (.const (BitVec.ofNat 64 32767)) (r.shift (.srl 17))

theorem clipW_sound (w : Nat → BitVec 64) (x : WWord) (z : Int) (hx : x.val w = BitVec.ofInt 64 z) (hz : z.natAbs < 2 ^ 61) :
    SlabSound w (clipW x) (fun y => y.val w = BitVec.ofNat 64 (clip z)) := by
  unfold clipW
  apply (reluW_sound w x z hx (by omega) (by omega)).step; intro r hr
  have hr : r.val w = BitVec.ofNat 64 z.toNat := by
    rw [hr, ← BitVec.ofInt_natCast]; congr 1; omega
  apply (leW_sound w _ _ (2 ^ 32) z.toNat (Opd.val_const _ _) ((word0 w r).trans hr) (by decide) (by omega)).step; intro over ho
  refine (muxW_sound w _ _ _ _ ho).weaken fun y hy => ?_
  rw [hy, eval_const, WWord.eval_shift, hr]
  have hs : (SlabShiftOp.srl 17).eval (BitVec.ofNat 64 z.toNat) = BitVec.ofNat 64 (z.toNat / 2 ^ 17) := by
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 z.toNat >>> 17).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hs]
  unfold clip
  by_cases h : 2 ^ 32 ≤ z.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_right (by omega)]
  · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_left (by omega)]

/-! ## Activations against codes -/

def mag (a b c : Bool) : Int :=
  match c, b, a with
  | false, false, false => 0
  | false, false, true => 1
  | false, true, false => 2
  | false, true, true => 3
  | true, false, false => 4
  | true, false, true => 6
  | true, true, false => 8
  | true, true, true => 12

theorem twice_mag : ∀ x : BitVec 4, twice (codeOf x) =
    mag (x.getLsbD 0) (x.getLsbD 1) (x.getLsbD 2) - 2 * if x.getLsbD 3 then mag (x.getLsbD 0) (x.getLsbD 1) (x.getLsbD 2) else 0 := by decide

theorem maskOf_xor (a b : Bool) : maskOf a ^^^ maskOf b = maskOf (a ^^ b) := by cases a <;> cases b <;> simp [maskOf]
theorem maskOf_and_mask (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> simp [maskOf]
theorem maskOf_and_word (a : Bool) (x : BitVec 64) : maskOf a &&& x = if a then x else 0 := by
  cases a
  · simp [maskOf]
  · rw [maskOf, ite_eq_left rfl, BitVec.allOnes_and, ite_eq_left rfl]

/-- An activation times a code's magnitude, and the same if the code is negative: thirteen rows. -/
def elementW (p : WWord) (i : Nat) (h : WWord) : SlabM (WWord × WWord) := do
  let bit := fun j => bitW p (Fin.ofNat 64 (4 * i + j))
  let a ← bit 0
  let b ← bit 1
  let c ← bit 2
  let s ← bit 3
  let bc ← andW b c
  let ac ← andW a c
  let abc ← andW ac.lin b
  let t0 ← andW (a.xor ac.lin) h.lin
  let t1 ← andW ((b.xor bc.lin).xor (ac.lin.xor abc.lin)) (h.shift (shOp 1))
  let t2 ← andW ((c.xor bc.lin).xor abc.lin) (h.shift (shOp 2))
  let t3 ← andW bc.lin (h.shift (shOp 3))
  let v ← addW ⟨0, [(t0.idx, 0), (t2.idx, 0)]⟩ ⟨0, [(t1.idx, 0), (t3.idx, 0)]⟩
  let n ← andW v.lin s
  return (v, n)

theorem two_words (w : Nat → BitVec 64) (x y : WWord) : (⟨0, [(x.idx, 0), (y.idx, 0)]⟩ : Opd).val w = x.val w ^^^ y.val w := by
  unfold Opd.val Opd.lin
  rw [eval_eq]
  simp [termsXor_cons, termsXor_nil, eval_shOp _ (show 0 ≤ 64 by omega), WWord.val]

theorem planes_mul (a b c : Bool) (h : Int) :
    ((if a ^^ (a && c) then BitVec.ofInt 64 h else 0) ^^^ (if (c ^^ (b && c)) ^^ ((a && c) && b) then BitVec.ofInt 64 h <<< 2 else 0)) +
      ((if (b ^^ (b && c)) ^^ ((a && c) ^^ ((a && c) && b)) then BitVec.ofInt 64 h <<< 1 else 0) ^^^
        (if b && c then BitVec.ofInt 64 h <<< 3 else 0)) = BitVec.ofInt 64 (h * mag a b c) := by
  simp only [shl_ofInt]
  cases a <;> cases b <;> cases c <;> simp [mag, ← BitVec.ofInt_add] <;> congr 1 <;> omega

/-- The code at lane `i` of a word. -/
def codeAt (p : BitVec 64) (i : Nat) : BitVec 4 := nib p i

theorem codeAt_bit (p : BitVec 64) (i j : Nat) (hj : j < 4) : (codeAt p i).getLsbD j = p.getLsbD (4 * i + j) := by
  rw [codeAt, nib, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]

def magAt (p : BitVec 64) (i : Nat) : Int := mag ((codeAt p i).getLsbD 0) ((codeAt p i).getLsbD 1) ((codeAt p i).getLsbD 2)

theorem elementW_sound (w : Nat → BitVec 64) (p : WWord) (i : Nat) (hi : i < 16) (h : WWord) (z : Int) (hh : h.val w = BitVec.ofInt 64 z) :
    SlabSound w (elementW p i h) (fun r => r.1.val w = BitVec.ofInt 64 (z * magAt (p.val w) i) ∧
      r.2.val w = BitVec.ofInt 64 (if (codeAt (p.val w) i).getLsbD 3 then z * magAt (p.val w) i else 0)) := by
  have bit : ∀ j < 4, SlabSound w (bitW p (Fin.ofNat 64 (4 * i + j))) (fun m => m.eval w = maskOf ((codeAt (p.val w) i).getLsbD j)) := by
    intro j hj
    refine (bitW_sound w p _).weaken fun m hm => ?_
    rw [hm, codeAt_bit _ _ _ hj]
    congr 2
    simp [Fin.ofNat]; omega
  unfold elementW
  apply (bit 0 (by decide)).step; intro a ha
  apply (bit 1 (by decide)).step; intro b hb
  apply (bit 2 (by decide)).step; intro c hc
  apply (bit 3 (by decide)).step; intro s hs
  apply (andW_sound w _ _).step; intro bc hbc
  apply (andW_sound w _ _).step; intro ac hac
  apply (andW_sound w _ _).step; intro abc habc
  rw [hb, hc, maskOf_and_mask] at hbc
  rw [ha, hc, maskOf_and_mask] at hac
  rw [WWord.eval_lin, hac, hb, maskOf_and_mask] at habc
  apply (andW_sound w _ _).step; intro t0 h0
  apply (andW_sound w _ _).step; intro t1 h1
  apply (andW_sound w _ _).step; intro t2 h2
  apply (andW_sound w _ _).step; intro t3 h3
  simp only [eval_xor, WWord.eval_lin, WWord.eval_shift, eval_shOp _ (show 1 ≤ 64 by decide), eval_shOp _ (show 2 ≤ 64 by decide),
    eval_shOp _ (show 3 ≤ 64 by decide), ha, hb, hc, hbc, hac, habc, hh, maskOf_xor, maskOf_and_word] at h0 h1 h2 h3
  apply (addW_sound w _ _).step; intro v hv
  rw [two_words, two_words, h0, h1, h2, h3, planes_mul] at hv
  apply (andW_sound w _ _).step; intro n hn
  refine .pure w _ ⟨hv, ?_⟩
  rw [hn, WWord.eval_lin, hs, BitVec.and_comm, maskOf_and_word, hv]
  split <;> simp [magAt]

def mulsW (p : Wires) (h : Wires) : Nat → Nat → Opd → Opd → SlabM (Opd × Opd)
  | 0, _, a, b => pure (a, b)
  | k + 1, i, a, b => do
    let t ← elementW (p (i / 16)) (i % 16) (h i)
    let a ← addW a (.word t.1)
    let b ← addW b (.word t.2 1)
    mulsW p h k (i + 1) (.word a) (.word b)

theorem mulsW_sound (w : Nat → BitVec 64) (p h : Wires) (z : Nat → Int) : ∀ (k i : Nat) (a b : Opd) (x y : Int),
    a.val w = BitVec.ofInt 64 x → b.val w = BitVec.ofInt 64 y → (∀ j, i ≤ j → j < i + k → (h j).val w = BitVec.ofInt 64 (z j)) →
    SlabSound w (mulsW p h k i a b) (fun r => ∃ x' y', r.1.val w = BitVec.ofInt 64 x' ∧ r.2.val w = BitVec.ofInt 64 y' ∧
      x' - y' = x - y + total (fun j => z j * twice (codeOf (nib ((p (j / 16)).val w) (j % 16)))) k i)
  | 0, _, _, _, x, y, ha, hb, _ => .pure w _ ⟨x, y, ha, hb, by simp [total]⟩
  | k + 1, i, a, b, x, y, ha, hb, hz => by
    unfold mulsW
    apply (elementW_sound w (p (i / 16)) (i % 16) (Nat.mod_lt _ (by decide)) (h i) (z i) (hz i (by omega) (by omega))).step; intro t ⟨h1, h2⟩
    apply (addW_sound w _ _).step; intro a' ha'
    apply (addW_sound w _ _).step; intro b' hb'
    rw [ha, word0, h1, ← BitVec.ofInt_add] at ha'
    rw [hb, Opd.val_word, h2, Fin.val_one, shl_ofInt, ← BitVec.ofInt_add] at hb'
    refine (mulsW_sound w p h z k (i + 1) _ _ _ _ ((word0 w a').trans ha') ((word0 w b').trans hb') fun j h1 h2 =>
      hz j (by omega) (by omega)).weaken fun r ⟨x', y', e1, e2, e⟩ => ⟨x', y', e1, e2, ?_⟩
    rw [e, total, twice_mag, Int.mul_sub]
    show _ = _ + (z i * magAt ((p (i / 16)).val w) (i % 16) - z i * (2 * if (codeAt ((p (i / 16)).val w) (i % 16)).getLsbD 3 then
      magAt ((p (i / 16)).val w) (i % 16) else 0) + _)
    generalize magAt ((p (i / 16)).val w) (i % 16) = q
    split
    · rw [Int.mul_left_comm (z i) 2 q]; omega
    · omega

def blockMulW (m : Wires) (o n k : Nat) (h : Wires) : SlabM WWord := do
  let r ← mulsW (fun half => m (o + 2 * k + half)) h 32 0 (.const 0) (.const 0)
  let d ← subW r.1 r.2
  scaleW (m (o + 2 * n + k / 8)) k 5 d

theorem blockMulW_sound (w : Nat → BitVec 64) (m : Wires) (o n k : Nat) (h : Wires) (z : Nat → Nat)
    (hz : ∀ j < 32, (h j).val w = BitVec.ofNat 64 (z j)) :
    SlabSound w (blockMulW m o n k h) (fun y => y.val w = BitVec.ofInt 64 (blockMul (held w m) o n k z)) := by
  unfold blockMulW
  apply (mulsW_sound w _ h (fun j => z j) 32 0 _ _ 0 0 (by simp) (by simp) fun j _ hj => by
    rw [hz j (by omega), BitVec.ofInt_natCast]).step
  intro r ⟨x, y, h1, h2, e⟩
  apply (subW_sound w _ _ _ _ h1 h2).step; intro d hd
  refine (scaleW_sound w _ k d _ hd 5 (Nat.le_refl 5)).weaken fun t ht => ?_
  rw [ht, e, Int.sub_self, Int.zero_add]; rfl

/-! ## The expert -/

/-- A list of wires by place. -/
def at_ (l : List WWord) : Wires := fun i => l.getD i ⟨0⟩

theorem at_val {w : Nat → BitVec 64} {l : List WWord} {n : Nat} {g : Nat → BitVec 64} (h : l.map (·.val w) = (List.range n).map g) :
    ∀ i < n, (at_ l i).val w = g i := by
  intro i hi
  have len : l.length = n := by simpa using congrArg List.length h
  have e : (l.map (·.val w))[i]? = ((List.range n).map g)[i]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (by omega)] at e
  rw [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact Option.some.inj e

def hiddenW (m x : Wires) (i : Nat) : SlabM WWord := do
  let z ← rowDotW m 0 s.expertBlocks (i * s.q) s.q x
  let z ← z.asWord
  clipW z

def expertW (m x : Wires) : SlabM Opd := do
  let hs ← eachW (hiddenW s m x) (List.range (32 * s.r))
  totalW (fun t => blockMulW m 0 s.expertBlocks (32 * s.r * s.q + t) fun j => at_ hs (32 * t + j)) s.r 0 (.const (BitVec.ofInt 64 (-1)))

theorem expertW_sound (ok : s.Ok) (w : Nat → BitVec 64) (m x : Wires) :
    SlabSound w (expertW s m x) (fun y => y.val w = BitVec.ofInt 64 (expert s (held w m) (held w x) - 1)) := by
  unfold expertW
  apply (eachW_sound w _ (·.val w) (fun i => BitVec.ofNat 64 (hidden s (held w m) (held w x) i)) _ fun i _ => ?_).step
  · intro hs hhs
    refine (totalW_sound w _ (fun t => blockMul (held w m) 0 s.expertBlocks (32 * s.r * s.q + t) fun j => hidden s (held w m) (held w x) (32 * t + j))
      s.r 0 _ (-1) (Opd.val_const _ _) fun t _ ht => blockMulW_sound w m _ _ _ _ _ fun j hj => at_val hhs _ (by omega)).weaken fun y hy => ?_
    rw [hy, Int.add_comm]; rfl
  · unfold hiddenW
    apply (rowDotW_sound w _ _ _ _ _ _).step; intro z hz
    apply (asWord_sound w _).step; intro z' hz'
    exact clipW_sound w z' _ (hz'.trans hz) (rowDot_abs _ _ _ _ _ _ ok.q)

/-! ## The route -/

def routerW (m x : Wires) (e : Nat) : SlabM WWord := do
  let z ← rowDotW m 0 s.routerBlocks (e * s.q) s.q x
  z.asWord

/-- The best logit so far and its expert's words. -/
def chooseW (m x : Wires) : Nat → SlabM (WWord × List WWord)
  | 0 => do
    let l ← routerW s m x 0
    return (l, (List.range s.expertWords).map fun i => m (s.expertAt 0 + i))
  | n + 1 => do
    let b ← chooseW m x n
    let l ← routerW s m x (n + 1)
    let d ← addW (.word l) (Opd.word b.1).not
    let top ← muxW (signOf d) b.1.lin l.lin
    let words ← eachW (fun i => muxW (signOf d) (at_ b.2 i).lin (m (s.expertAt (n + 1) + i)).lin) (List.range s.expertWords)
    return (top, words)

theorem routerW_sound (w : Nat → BitVec 64) (m x : Wires) (e : Nat) :
    SlabSound w (routerW s m x e) (fun y => y.val w = BitVec.ofInt 64 (router s (held w m) (held w x) e)) := by
  unfold routerW
  apply (rowDotW_sound w _ _ _ _ _ _).step; intro z hz
  exact (asWord_sound w _).weaken fun y hy => hy.trans hz

theorem chooseW_sound (ok : s.Ok) (w : Nat → BitVec 64) (m x : Wires) : ∀ n, SlabSound w (chooseW s m x n) (fun r =>
    let e := best (router s (held w m) (held w x)) n
    r.1.val w = BitVec.ofInt 64 (router s (held w m) (held w x) e) ∧
    r.2.map (·.val w) = (List.range s.expertWords).map fun i => held w m (s.expertAt e + i))
  | 0 => by
    unfold chooseW
    apply (routerW_sound s w m x 0).step; intro l hl
    exact .pure w _ ⟨hl, by simp [held, best]⟩
  | n + 1 => by
    unfold chooseW
    apply (chooseW_sound ok w m x n).step; intro b ⟨h1, h2⟩
    apply (routerW_sound s w m x (n + 1)).step; intro l hl
    apply (addW_sound w _ _).step; intro d hd
    have a1 := rowDot_abs (held w m) 0 s.routerBlocks (best (router s (held w m) (held w x)) n * s.q) s.q (held w x) ok.q
    have a2 := rowDot_abs (held w m) 0 s.routerBlocks ((n + 1) * s.q) s.q (held w x) ok.q
    have keep : (signOf d).eval w = maskOf (decide (router s (held w m) (held w x) (n + 1) ≤
        router s (held w m) (held w x) (best (router s (held w m) (held w x)) n))) := by
      rw [eval_signOf, hd, Opd.val_not, word0, word0, hl, h1, not_ofInt, ← BitVec.ofInt_add]
      change (router s (held w m) (held w x) (n + 1)).natAbs < _ at a2
      change (router s (held w m) (held w x) (best (router s (held w m) (held w x)) n)).natAbs < _ at a1
      rw [sign_ofInt (by omega) (by omega)]
      congr 1
      exact decide_eq_decide.mpr (by omega)
    apply (muxW_sound w _ _ _ _ keep).step; intro top ht
    apply (eachW_sound w _ (·.val w) (fun i => if decide (router s (held w m) (held w x) (n + 1) ≤
        router s (held w m) (held w x) (best (router s (held w m) (held w x)) n)) then (at_ b.2 i).lin.eval w
        else (m (s.expertAt (n + 1) + i)).lin.eval w) _ fun i _ => muxW_sound w _ _ _ _ keep).step
    intro words hw
    refine .pure w _ ⟨?_, ?_⟩
    · show top.val w = _
      rw [ht, WWord.eval_lin, WWord.eval_lin, h1, hl, best]
      by_cases q : router s (held w m) (held w x) (n + 1) ≤ router s (held w m) (held w x) (best (router s (held w m) (held w x)) n) <;> simp [q]
    · show words.map _ = _
      rw [hw]
      refine List.map_congr_left fun i hi => ?_
      rw [WWord.eval_lin, WWord.eval_lin, at_val h2 i (List.mem_range.mp hi), best]
      by_cases q : router s (held w m) (held w x) (n + 1) ≤ router s (held w m) (held w x) (best (router s (held w m) (held w x)) n) <;> simp [q, held]

/-! ## The circuit -/

structure Pub where
  digest : WVec 4
  input : WVec (2 * s.q)
  verdict : WWord

def Pub.vals (p : Pub s) (w : Nat → BitVec 64) : List (BitVec 64) := p.digest.vals w ++ p.input.vals w ++ [p.verdict.val w]

def pubW : SlabM (Pub s) := do
  let digest ← allocPubVec 4
  let input ← allocPubVec (2 * s.q)
  let verdict ← allocPubWord
  return ⟨digest, input, verdict⟩

/-- Words of salt in front of the weights. -/
def saltWords : Nat := 4

/-- The private half: the opening of the commitment, and the network on it. -/
def netW (p : Pub s) : SlabM (Pub s × WVec (saltWords + s.total)) := do
  let opened ← allocPrivVec (saltWords + s.total)
  let digest ← keccak256FlatW [] opened
  assertEqVec digest p.digest
  let x := at_ p.input.words
  let r ← chooseW s (fun i => at_ opened.words (saltWords + i)) x s.others
  let y ← expertW s (at_ r.2) x
  let y ← y.asWord
  emitRow ⟨signOf y, .const 3#64, p.verdict.lin.xor (.const 2#64)⟩
  return (p, opened)

def netAll : SlabM (Pub s × WVec (saltWords + s.total)) := do netW s (← pubW s)

/-- **The circuit.** Public: the commitment (4 words), the input (`2 q` words, sixteen lanes each), the verdict. -/
def circuit : SlabCircuit := SlabM.build (netAll s)

/-! ## Only the public words are published -/

class Quiet {α : Type} (m : SlabM α) : Prop where
  same : ∀ s, (m.run s).2.pubIoRev = s.pubIoRev

instance {α : Type} (a : α) : Quiet (pure a) := ⟨fun _ => rfl⟩
instance {α β : Type} (m : SlabM α) (k : α → SlabM β) [hm : Quiet m] [hk : ∀ a, Quiet (k a)] : Quiet (m >>= k) :=
  ⟨fun s => ((hk _).same _).trans (hm.same s)⟩
instance (row : WWord → SlabAndRow) : Quiet (defW row) := ⟨fun _ => rfl⟩
instance (a b : Opd) : Quiet (addW a b) := inferInstanceAs (Quiet (defW _))
instance (a b : SlabLin) : Quiet (andW a b) := inferInstanceAs (Quiet (defW _))
instance (a : SlabLin) : Quiet (linW a) := inferInstanceAs (Quiet (defW _))
instance (a b c : SlabLin) : Quiet (muxW a b c) := inferInstanceAs (Quiet (defW _))
instance (o : Opd) : Quiet o.asWord := ⟨asWord_pub o⟩
instance (n : Nat) : Quiet (allocPrivVec n) := ⟨fun _ => rfl⟩
instance (r : SlabAndRow) : Quiet (emitRow r) := ⟨fun _ => rfl⟩
instance {n : Nat} (a b : WVec n) : Quiet (assertEqVec a b) := ⟨fun _ => rfl⟩
instance {n : Nat} (p : List UInt8) (m : WVec n) : Quiet (keccak256FlatW p m) := ⟨PanZk.Keccak.Keccak256Slab.keccak256FlatW_pubIoRev p m⟩
instance (h : WWord) (b : Fin 64) : Quiet (bitW h b) := by unfold bitW; infer_instance
instance (a : WWord) : Quiet (reluW a) := by unfold reluW; infer_instance
instance (a b : Opd) : Quiet (leW a b) := by unfold leW; infer_instance
instance (a b : Opd) : Quiet (subW a b) := by unfold subW; infer_instance
instance (z : WWord) : Quiet (clipW z) := by unfold clipW; infer_instance
instance (t k : Nat) (x : WWord) : Quiet (halveW t k x) := by unfold halveW; infer_instance
instance (x : WWord) : Quiet (sumW x) := by unfold sumW; infer_instance
instance (x : WWord) (j : Fin 4) : Quiet (planeW x j) := by unfold planeW; infer_instance
instance (p x : SlabLin) : Quiet (planesW p x) := by unfold planesW; infer_instance
instance (p x : SlabLin) : Quiet (laneW p x) := by unfold laneW; infer_instance
set_option synthInstance.maxSize 1024 in
instance (p : WWord) (i : Nat) (h : WWord) : Quiet (elementW p i h) := by unfold elementW; dsimp only; infer_instance
instance scaleW_quiet (x : WWord) (k : Nat) (y : WWord) : ∀ b, Quiet (scaleW x k b y)
  | 0 => by unfold scaleW; infer_instance
  | b + 1 => by have := scaleW_quiet x k y b; unfold scaleW; infer_instance
instance totalW_quiet (f : Nat → SlabM WWord) [hf : ∀ i, Quiet (f i)] : ∀ k i acc, Quiet (totalW f k i acc)
  | 0, _, _ => by unfold totalW; infer_instance
  | k + 1, _, _ => by have := totalW_quiet f k; unfold totalW; infer_instance
instance mulsW_quiet (p h : Wires) : ∀ k i a b, Quiet (mulsW p h k i a b)
  | 0, _, _, _ => by unfold mulsW; infer_instance
  | k + 1, _, _, _ => by have := mulsW_quiet p h k; unfold mulsW; infer_instance
instance eachW_quiet {α β : Type} (f : α → SlabM β) [hf : ∀ a, Quiet (f a)] (l : List α) : Quiet (eachW f l) :=
  ⟨eachW_pub f (fun a => (hf a).same) l⟩
instance (m : Wires) (o n k : Nat) (x y : WWord) : Quiet (blockDotW m o n k x y) := by unfold blockDotW; infer_instance
instance (m : Wires) (o n k : Nat) (h : Wires) : Quiet (blockMulW m o n k h) := by unfold blockMulW; infer_instance
instance (m : Wires) (o n k q : Nat) (x : Wires) : Quiet (rowDotW m o n k q x) := by unfold rowDotW; infer_instance
instance (m x : Wires) (i : Nat) : Quiet (hiddenW s m x i) := by unfold hiddenW; infer_instance
instance (m x : Wires) (i : Nat) : Quiet (routerW s m x i) := by unfold routerW; infer_instance
instance (m x : Wires) : Quiet (expertW s m x) := by unfold expertW; infer_instance
instance chooseW_quiet (m x : Wires) : ∀ n, Quiet (chooseW s m x n)
  | 0 => by unfold chooseW; infer_instance
  | n + 1 => by have := chooseW_quiet m x n; unfold chooseW; infer_instance
instance (p : Pub s) : Quiet (netW s p) := by unfold netW; infer_instance

theorem pubW_pub (w : Nat → BitVec 64) (t : SlabSt) :
    (((pubW s).run t).2.pubIoRev.reverse).map w = (t.pubIoRev.reverse).map w ++ ((pubW s).run t).1.vals s w := by
  simp [pubW, allocPubVec, allocPubWord, WVec.indices, WVec.vals, Pub.vals, WWord.val, List.map_map, Function.comp_def]

/-! ## Weights that agree where the network reads -/

theorem rowDot_congr {m m' x x' : Words} {o n k q : Nat} (hk : k + q ≤ n) (hm : ∀ i < Shape.words n, m (o + i) = m' (o + i))
    (hx : ∀ i < 2 * q, x i = x' i) : rowDot m o n k q x = rowDot m' o n k q x' := by
  refine total_congr q 0 fun j _ hj => ?_
  unfold Shape.words at hm
  have e0 := hm (2 * (k + j)) (by omega)
  have e1 := hm (2 * (k + j) + 1) (by omega)
  have e2 := hm (2 * n + (k + j) / 8) (by omega)
  simp only [blockDot, codes, shift, Nat.add_assoc, Nat.add_zero] at *
  rw [e0, e1, e2, hx _ (by omega), hx _ (by omega)]

theorem blockMul_congr {m m' : Words} {h h' : Nat → Nat} {o n k : Nat} (hk : k < n) (hm : ∀ i < Shape.words n, m (o + i) = m' (o + i))
    (hh : ∀ j < 32, h j = h' j) : blockMul m o n k h = blockMul m' o n k h' := by
  unfold Shape.words at hm
  have e2 := hm (2 * n + k / 8) (by omega)
  have e : ∀ half < 2, codes m o k half = codes m' o k half := fun half hj => by
    have := hm (2 * k + half) (by omega); simpa only [codes, Nat.add_assoc] using this
  simp only [blockMul, shift, Nat.add_assoc] at *
  rw [e2]
  congr 1
  refine total_congr 32 0 fun j _ hj => ?_
  rw [element, element, e _ (by omega), hh j (by omega)]

theorem expert_congr {m m' x x' : Words} (hm : ∀ i < s.expertWords, m i = m' i) (hx : ∀ i < 2 * s.q, x i = x' i) :
    expert s m x = expert s m' x' := by
  have hm : ∀ i < Shape.words s.expertBlocks, m (0 + i) = m' (0 + i) := fun i hi => by rw [Nat.zero_add]; exact hm i hi
  refine total_congr s.r 0 fun t _ ht => blockMul_congr (by unfold Shape.expertBlocks; omega) hm fun j hj => ?_
  unfold hidden
  rw [rowDot_congr ?_ hm hx]
  have := Nat.mul_le_mul_right s.q (show 32 * t + j + 1 ≤ 32 * s.r by omega)
  rw [Nat.succ_mul] at this
  unfold Shape.expertBlocks; omega

theorem best_congr {f g : Nat → Int} : ∀ n, (∀ j ≤ n, f j = g j) → best f n = best g n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := best_congr n fun j hj => h j (by omega)
    rw [best, best, ih, h (n + 1) (Nat.le_refl _), h (best g n) (by have := best_le g n; omega)]

theorem verdict_congr {m m' x x' : Words} (hm : ∀ i < s.total, m i = m' i) (hx : ∀ i < 2 * s.q, x i = x' i) :
    verdict s m x = verdict s m' x' := by
  have top : ∀ e ≤ s.others, s.expertAt e + s.expertWords ≤ s.total := fun e he => by
    have := Nat.mul_le_mul_right s.expertWords (show e + 1 ≤ s.others + 1 by omega)
    rw [Nat.succ_mul] at this
    unfold Shape.total Shape.expertAt; omega
  have route : ∀ e ≤ s.others, router s m x e = router s m' x' e := fun e he => by
    refine rowDot_congr ?_ (fun i hi => ?_) hx
    · have := Nat.mul_le_mul_right s.q (Nat.succ_le_succ he)
      rw [Nat.succ_mul] at this
      exact this
    · rw [Nat.zero_add]; refine hm i ?_
      have := top 0 (Nat.zero_le _); unfold Shape.expertAt at this; omega
  have choice := best_congr s.others route
  have : logit s m x = logit s m' x' := by
    unfold logit
    rw [choice]
    exact expert_congr s (fun i hi => hm _ (by have := top _ (best_le (router s m' x') s.others); omega)) hx
  unfold verdict; rw [this]

/-! ## Soundness -/

/-- A list of words by place. -/
def ofList (l : List (BitVec 64)) : Words := fun i => l.getD i 0

/-- The salt and the weights a trace holds. -/
def opened (w : Nat → BitVec 64) : List (BitVec 64) := ((netAll s).run SlabSt.empty).1.2.vals w

/-- The verdict of the weights behind the salt. -/
def verdictOf (l x : List (BitVec 64)) : Nat := verdict s (fun i => ofList l (saltWords + i)) (ofList x)

theorem at_ofList (w : Nat → BitVec 64) {n : Nat} (v : WVec n) (i : Nat) (hi : i < n) : (at_ v.words i).val w = ofList (v.vals w) i := by
  have hl : i < v.words.length := by rw [v.len_eq]; exact hi
  simp only [at_, ofList, WVec.vals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]

theorem netW_sound (ok : s.Ok) (w : Nat → BitVec 64) (p : Pub s) : SlabSound w (netW s p) (fun r => r.1 = p ∧
    p.digest.vals w = keccak256Words ((r.2.vals w).flatMap le8) ∧ p.verdict.val w = BitVec.ofNat 64 (verdictOf s (r.2.vals w) (p.input.vals w))) := by
  unfold netW
  apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro v _
  apply (keccak256FlatW_sound w [] v).step; intro d hd
  apply (assertEqVec_sound w _ _).step; intro _ he
  apply (chooseW_sound s ok w _ _ s.others).step; intro r ⟨_, hr⟩
  apply (expertW_sound s ok w _ _).step; intro y hy
  apply (asWord_sound w _).step; intro y' hy'
  apply (emitRow_sound w _).step; intro _ row
  refine .pure w _ ⟨rfl, he ▸ hd, ?_⟩
  have row := (PanZk.Keccak.Keccak256Slab.andRow_sat_iff w _ _ _).1 row
  rw [eval_xor, WWord.eval_lin, eval_const, eval_const, eval_signOf] at row
  have hv : p.verdict.val w = (maskOf ((y'.val w).getLsbD 63) &&& 3#64) ^^^ 2#64 := by
    rw [← row, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have size := expert_abs s ok (held w (at_ r.2)) (held w (at_ p.input.words))
  rw [hv, hy', hy, sign_ofInt (by omega) (by omega)]
  have e : expert s (held w (at_ r.2)) (held w (at_ p.input.words)) =
      logit s (held w fun i => at_ v.words (saltWords + i)) (held w (at_ p.input.words)) :=
    expert_congr s (fun i hi => at_val hr i hi) fun _ _ => rfl
  have e' : verdict s (held w fun i => at_ v.words (saltWords + i)) (held w (at_ p.input.words)) = verdictOf s (v.vals w) (p.input.vals w) :=
    verdict_congr s (fun i hi => at_ofList w v _ (by omega)) fun i hi => at_ofList w p.input i hi
  rw [← e', verdict, ← e]
  by_cases q : 0 < expert s (held w (at_ r.2)) (held w (at_ p.input.words))
  · rw [ite_eq_left q, decide_eq_false (by omega)]; decide
  · rw [ite_eq_right q, decide_eq_true (by omega)]; decide

/-- **What a satisfied circuit says.** The trace opens the commitment, and the verdict is that of the weights in the opening. -/
theorem circuit_sound (ok : s.Ok) {d x : List (BitVec 64)} {v : BitVec 64} (hd : d.length = 4) (hx : x.length = 2 * s.q)
    {w : Nat → BitVec 64} (h : (circuit s).Sat (d ++ x ++ [v]) w) :
    d = keccak256Words ((opened s w).flatMap le8) ∧ v = BitVec.ofNat 64 (verdictOf s (opened s w) x) := by
  have spec : SlabSoundPub w (netAll s) (fun r => r.1.vals s w) (fun r => r.1.digest.vals w = keccak256Words ((r.2.vals w).flatMap le8) ∧
      r.1.verdict.val w = BitVec.ofNat 64 (verdictOf s (r.2.vals w) (r.1.input.vals w))) := by
    refine SlabSoundPub.then_priv (pub₁ := fun p => p.vals s w) (P := fun _ => True) ⟨pubW_pub s w, ⟨fun _ _ => trivial⟩⟩
      (fun p t => (inferInstance : Quiet (netW s p)).same t) (fun p t => ?_) fun p _ => (netW_sound s ok w p).weaken fun r ⟨e, h1, h2⟩ => ?_
    · rfl
    · rw [e]; exact ⟨h1, h2⟩
  obtain ⟨io, h1, h2⟩ := SlabM.run_sound spec h
  obtain ⟨io, hv⟩ := List.append_inj io (by simp [hd, hx, WVec.vals, WVec.len_eq])
  obtain ⟨hd', hx'⟩ := List.append_inj io (by simp [hd, WVec.vals, WVec.len_eq])
  have hv : v = _ := List.singleton_inj.mp hv
  subst hd' hx' hv
  exact ⟨h1, h2⟩

theorem le8_inj {x y : BitVec 64} (h : le8 x = le8 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : byteOf x (i / 8) = byteOf y (i / 8) := by
    have := congrArg (fun l => byteAt l (i / 8)) h
    rwa [byteAt_le8 _ _ (by omega), byteAt_le8 _ _ (by omega)] at this
  have := congrArg (fun b : UInt8 => b.toNat.testBit (i % 8)) hb
  rwa [byteOf_bit _ _ _ (by omega), byteOf_bit _ _ _ (by omega), show 8 * (i / 8) + i % 8 = i by omega] at this

theorem bytes_inj : ∀ {x y : List (BitVec 64)}, x.flatMap le8 = y.flatMap le8 → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [le8] at h
  | _ :: _, [], h => by simp [le8] at h
  | a :: x, b :: y, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e1, e2⟩ := List.append_inj h rfl
    rw [le8_inj e1, bytes_inj e2]

/-- **The weights are fixed.** Two verdicts on one input that differ under one commitment: the two traces' openings are different bytes with
one Keccak-256. -/
theorem same_weights (ok : s.Ok) {d x : List (BitVec 64)} {v v' : BitVec 64} (hd : d.length = 4) (hx : x.length = 2 * s.q)
    {w w' : Nat → BitVec 64} (h : (circuit s).Sat (d ++ x ++ [v]) w) (h' : (circuit s).Sat (d ++ x ++ [v']) w') (ne : v ≠ v') :
    (opened s w).flatMap le8 ≠ (opened s w').flatMap le8 ∧
      keccak256Words ((opened s w).flatMap le8) = keccak256Words ((opened s w').flatMap le8) := by
  obtain ⟨a, b⟩ := circuit_sound s ok hd hx h
  obtain ⟨a', b'⟩ := circuit_sound s ok hd hx h'
  exact ⟨fun e => ne (by rw [b, b', bytes_inj e]), a.symm.trans a'⟩

/-! ## The input and the blocks -/

/-- A word of the input: a lane is all ones where the feature is set. -/
def Lanes (x : BitVec 64) (f : Nat → Bool) : Prop := ∀ i < 16, nib x i = if f i then 15#4 else 0#4

/-- With such a word, a word of codes gives the sum of the elements whose features are set. -/
theorem part_lanes {x : BitVec 64} {f : Nat → Bool} (h : Lanes x f) (p : BitVec 64) :
    part p x = total (fun i => if f i then twice (codeOf (nib p i)) else 0) 16 0 := by
  refine total_congr 16 0 fun i _ hi => ?_
  rw [nib_and, h i (by omega)]
  cases f i
  · rw [ite_eq_right (by decide), BitVec.and_zero, ite_eq_right (by decide)]; decide
  · rw [ite_eq_left rfl, ite_eq_left rfl]; congr 2; exact BitVec.and_allOnes

/-- `private::Circuit::public` packs sixteen consecutive features,
low nibble first, by replicating each bit four times. -/
def packFeatures (f : Nat → Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun j => f (j / 4))).cast (by simp)

theorem lanes_of_features (f : Nat → Bool) : Lanes (packFeatures f) f := by
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have pos : 4 * i + k < 64 := by omega
  have bitAt : (packFeatures f).getLsbD (4 * i + k) = f i := by
    rw [packFeatures, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD, pos, show (4 * i + k) / 4 = i by omega]
  rw [nib, BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and, bitAt]
  exact (by decide : ∀ b : Bool, ∀ j < 4, b = (if b then 15#4 else 0#4).getLsbD j)
    (f i) k hk

/-- A block run on the public encoding sums exactly the selected
elements of the two private code words before scaling. -/
theorem blockDotW_features (w : Nat → BitVec 64) (m : Wires) (o n k : Nat)
    (x0 x1 : WWord) (f g : Nat → Bool)
    (lo : x0.val w = packFeatures f) (hi : x1.val w = packFeatures g) :
    SlabSound w (blockDotW m o n k x0 x1) (fun y =>
      y.val w = BitVec.ofInt 64 (2 ^ shift (held w m) o n k *
        (total (fun i => if f i then twice (codeOf (nib (codes (held w m) o k 0) i)) else 0) 16 0 +
         total (fun i => if g i then twice (codeOf (nib (codes (held w m) o k 1) i)) else 0) 16 0))) := by
  refine (blockDotW_sound w m o n k x0 x1).weaken fun y eq => ?_
  rw [eq, blockDot, lo, hi, part_lanes (lanes_of_features f), part_lanes (lanes_of_features g)]

#assert_std_axioms lanes_of_features blockDotW_features

#assert_std_axioms circuit_sound same_weights best_spec part_lanes

end Dreggference.Moe.Private
