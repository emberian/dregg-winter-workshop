import PanZk.Solana.Blake3Tree
import PanZk.Solana.Blake3Arx
import PanZk.Passkey.Sha256Slab
import Dsig.Compiler.SlabCallArx

/-!
# Lattice coordinates four to a word

A lattice vector of `1024` coordinates in `Z/2^16` is held in `256` words, coordinate `4 r + k` in
bits `16 k .. 16 k + 15` of word `r` (`laneOf`, `coordOf`). The BLAKE3 root compressions of a term
write exactly that layout when they run as packed calls (`Dsig.Compiler.SlabCall.arxCoPacked`, two
32-bit values a word): output word `j` of root block `t` holds output values `2 j`, `2 j + 1`, so
its four lanes are coordinates `32 t + 4 j .. 32 t + 4 j + 3` (`pinst`, `pinst_lanes`).

Adding a term to an accumulator is a carry row and a sum row per word (`laneRows`): the carry
word `c` with the carry-in `L = sll16 (c, 1) ⊕ cin` (`c` shifted by one within each 16-bit lane,
`cin = 0` to add, `0x0001000100010001` to subtract the complement) and the sum `s = x ⊕ acc ⊕ L`.
The lane shift drops each lane's carry out, so each lane adds modulo `2^16` (`lane_bits`,
`laneCarry_sound`, `laneRows_sound`). A sum need not be committed: the next term's carry row can
read it as its accumulator operand, the linear form `x ⊕ acc ⊕ L` (`Acc.pend`), so a term whose sum
is left open costs one row and one word per word. The `256` words of one term are one uniform row
block of `256` instances, every port of stride `1` but the committed accumulator's (`laneBlock`,
`laneBlock_sound`).

Value functions, for a trace built from values (`laneCarry`, `laneSum`): the carry and sum words
of the lane-wise sum `a + x + cin`, on which the rows hold (`laneRows_complete`,
`laneBlock_complete`).
-/

namespace PanZk.Solana.LatticePack

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (unpackList)
open PanZk.Passkey.Sha256Slab (u wd andRow_eq)
open PanZk.Solana.Blake3

set_option autoImplicit false

/-! ## Lanes -/

/-- Lane `k` of a word: bits `16 k .. 16 k + 15`. -/
def laneOf (x : BitVec 64) (k : Nat) : Nat := x.toNat / 2 ^ (16 * k) % 65536

theorem laneOf_lt (x : BitVec 64) (k : Nat) : laneOf x k < 65536 := Nat.mod_lt _ (by decide)

theorem laneOf_extract (x : BitVec 64) (k : Nat) : laneOf x k = (x.extractLsb' (16 * k) 16).toNat := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; rfl

/-- The accumulator whose word `r` is `A.1 + A.2 r`. -/
def accWord (A : Nat × Nat) (r : Nat) : Nat := A.1 + A.2 * r

/-- Coordinate `i` of the vector the accumulator `A` holds. -/
def coordOf (w : Nat → BitVec 64) (A : Nat × Nat) (i : Nat) : Nat := laneOf (w (accWord A (i / 4))) (i % 4)

/-- The carries and sum of one 16-bit lane from bit `p`: a carry row whose carry-in at the lane's
first bit is `cin` and at each other bit the carry out of the bit below adds the lane. -/
theorem lane_bits (A B C L : BitVec 64) (p : Nat) (cin : Bool) (hp : p + 16 ≤ 64)
    (h : ((A ^^^ L) &&& (B ^^^ L)) ^^^ (C ^^^ L) = 0#64)
    (hL0 : L.getLsbD p = cin) (hLs : ∀ j, j + 1 < 16 → L.getLsbD (p + (j + 1)) = C.getLsbD (p + j)) :
    (A ^^^ B ^^^ L).extractLsb' p 16 =
      A.extractLsb' p 16 + B.extractLsb' p 16 + (BitVec.ofBool cin).setWidth 16 := by
  have key : ∀ i, i < 64 →
      (((A.getLsbD i ^^ L.getLsbD i) && (B.getLsbD i ^^ L.getLsbD i)) ^^
        (C.getLsbD i ^^ L.getLsbD i)) = false := by
    intro i hi
    have := congrArg (fun x => BitVec.getLsbD x i) h
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
  have cbits : ∀ j, j < 16 → C.getLsbD (p + j) =
      BitVec.carry (j + 1) (A.extractLsb' p 16) (B.extractLsb' p 16) cin := by
    intro j
    induction j with
    | zero =>
      intro _
      have hb := key p (by omega)
      rw [hL0] at hb
      rw [Nat.add_zero, bool_maj _ _ _ _ hb, BitVec.carry_succ, BitVec.carry_zero]
      simp
    | succ n ih =>
      intro hn
      have hb := key (p + (n + 1)) (by omega)
      rw [hLs n hn, ih (by omega)] at hb
      rw [bool_maj _ _ _ _ hb, BitVec.carry_succ (n + 1)]
      simp [show n + 1 < 16 from hn]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add_add_bool hi]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  cases i with
  | zero => simp [hL0, BitVec.carry_zero]
  | succ n => rw [hLs n hi, cbits n (by omega), Bool.xor_assoc]

/-! ## The lane adder -/

/-- Bits `0 .. 14` of every lane. -/
def laneMask : BitVec 64 := 0x7FFF7FFF7FFF7FFF#64

/-- Bit `0` of every lane. -/
def laneOnes : BitVec 64 := 0x0001000100010001#64

theorem laneMask_bit : ∀ i, i < 64 → laneMask.getLsbD i = decide (i % 16 ≠ 15) := by decide

theorem laneOnes_bit : ∀ i, i < 64 → laneOnes.getLsbD i = decide (i % 16 = 0) := by decide

/-- The operand: the term (`add`), or its complement. -/
def laneX (add : Bool) (x : SlabLin) : SlabLin := if add then x else x.not

/-- The carry-in word: `0` to add, a one in every lane to subtract. -/
def laneCin (add : Bool) : BitVec 64 := if add then 0#64 else laneOnes

/-- The carry into every bit from the carries `c`: `c` shifted by one within each lane, and `cin`. -/
def laneL (add : Bool) (c : Nat) : SlabLin :=
  (SlabLin.shift c (.sll16 1)).xor (SlabLin.const (laneCin add))

/-- The sum of the accumulator operand `a` and the term `x` (or `a - x`), lane by lane, as a
linear form of `a`, `x` and the carries `c`. -/
def laneSumLin (add : Bool) (a x : SlabLin) (c : Nat) : SlabLin := ((laneX add x).xor a).xor (laneL add c)

/-- The carry row: `c` holds the carries of `a + x` (or `a + ~x + 1`) lane by lane. -/
def laneCarryRow (add : Bool) (a x : SlabLin) (c : Nat) : SlabAndRow :=
  ⟨(laneX add x).xor (laneL add c), a.xor (laneL add c), (wd c).xor (laneL add c)⟩

/-- `s` holds `a + x` (`add`) or `a - x` lane by lane, with carry word `c`: the carry row and the
sum row. -/
def laneRows (add : Bool) (a x : SlabLin) (c s : Nat) : List SlabAndRow :=
  [laneCarryRow add a x c, SlabAndRow.eqLin (wd s) (laneSumLin add a x c)]

/-- The lane-wise operand: `x`, or its complement. -/
def laneXv (add : Bool) (x : BitVec 64) : BitVec 64 := if add then x else ~~~x

/-- The word a carry row's sum form takes on the accumulator word `a`, the term word `x` and the
carry word `c`. -/
def laneSumV (add : Bool) (a x c : BitVec 64) : BitVec 64 :=
  laneXv add x ^^^ a ^^^ (((c &&& laneMask) <<< 1) ^^^ laneCin add)

theorem eval_laneL (add : Bool) (c : Nat) (w : Nat → BitVec 64) :
    (laneL add c).eval w = ((w c &&& laneMask) <<< 1) ^^^ laneCin add := by
  simp only [laneL, eval_xor, eval_shift, eval_const, SlabShiftOp.sll16_one]
  rfl

theorem eval_laneX (add : Bool) (x : SlabLin) (w : Nat → BitVec 64) :
    (laneX add x).eval w = laneXv add (x.eval w) := by
  cases add <;> simp [laneX, laneXv, eval_not]

theorem eval_laneSumLin (add : Bool) (a x : SlabLin) (c : Nat) (w : Nat → BitVec 64) :
    (laneSumLin add a x c).eval w = laneSumV add (a.eval w) (x.eval w) (w c) := by
  simp only [laneSumLin, eval_xor, eval_laneX, eval_laneL, laneSumV]

theorem laneOf_not (x : BitVec 64) (k : Nat) (hk : k < 4) : laneOf (~~~x) k = 65535 - laneOf x k := by
  unfold laneOf
  rw [BitVec.toNat_not]
  have := x.isLt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow] <;> omega

/-- **The lane adder's carry row.** On a trace satisfying it, each lane `k < 4` of the sum form
is lane `k` of `a` plus (or minus) lane `k` of `x`, modulo `2^16`. -/
theorem laneCarry_sound (add : Bool) (a x : SlabLin) (c : Nat) (w : Nat → BitVec 64)
    (h : (laneCarryRow add a x c).Sat w) (k : Nat) (hk : k < 4) :
    (laneOf ((laneSumLin add a x c).eval w) k : Int) =
      ((laneOf (a.eval w) k : Int) + (if add then 1 else -1) * (laneOf (x.eval w) k : Int)) % 65536 := by
  have hcr : ((((laneX add x).eval w ^^^ (laneL add c).eval w) &&& (a.eval w ^^^ (laneL add c).eval w)) ^^^
      (w c ^^^ (laneL add c).eval w)) = 0#64 := by
    have := h
    unfold SlabAndRow.Sat laneCarryRow at this
    simpa only [eval_xor, eval_word] using this
  have eL := eval_laneL add c w
  have hb := lane_bits _ (a.eval w) (w c) _ (16 * k) (!add) (by omega) hcr
    (by
      rw [eL, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
      have hlow : (decide (16 * k < 64) && !decide (16 * k < 1) && (w c &&& laneMask).getLsbD (16 * k - 1)) = false := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; simp
        · rw [BitVec.getLsbD_and, laneMask_bit _ (by omega)]
          simp [show (16 * k - 1) % 16 = 15 by omega]
      rw [hlow, Bool.false_xor]
      cases add <;> simp [laneCin, laneOnes_bit _ (show 16 * k < 64 by omega)])
    (by
      intro j hj
      rw [eL, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
        laneMask_bit _ (by omega)]
      have hc0 : (laneCin add).getLsbD (16 * k + (j + 1)) = false := by
        cases add <;> simp [laneCin, laneOnes_bit _ (show 16 * k + (j + 1) < 64 by omega)] <;> omega
      rw [hc0, Bool.xor_false, show 16 * k + (j + 1) - 1 = 16 * k + j by omega]
      simp [show 16 * k + (j + 1) < 64 by omega, show j % 16 ≠ 15 by omega])
  have es : (laneSumLin add a x c).eval w = (laneX add x).eval w ^^^ a.eval w ^^^ (laneL add c).eval w := by
    simp only [laneSumLin, eval_xor]
  rw [← es] at hb
  have hn := congrArg BitVec.toNat hb
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
    ← laneOf_extract, ← laneOf_extract, ← laneOf_extract] at hn
  have la := laneOf_lt (a.eval w) k
  have lx := laneOf_lt (x.eval w) k
  cases add with
  | true =>
    simp only [laneX, ↓reduceIte, Bool.not_true, Bool.toNat_false] at hn ⊢
    rw [hn]; omega
  | false =>
    simp only [laneX, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.toNat_true, eval_not] at hn ⊢
    rw [hn, laneOf_not _ _ hk]; omega

/-- **The lane adder.** On a trace satisfying `laneRows`, each lane `k < 4` of `s` is lane `k` of
`a` plus (or minus) lane `k` of `x`, modulo `2^16`. -/
theorem laneRows_sound (add : Bool) (a x : SlabLin) (c s : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ laneRows add a x c s, r.Sat w) (k : Nat) (hk : k < 4) :
    (laneOf (w s) k : Int) =
      ((laneOf (a.eval w) k : Int) + (if add then 1 else -1) * (laneOf (x.eval w) k : Int)) % 65536 := by
  simp only [laneRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  have es := (eqLin_sat_iff w _ _).1 h.2
  rw [eval_word] at es
  rw [es]
  exact laneCarry_sound add a x c w h.1 k hk

/-! ## Values: the words a trace built from values holds -/

/-- The carry into bit `i` of `X + a` lane by lane: `cin`'s bit at a lane's first bit, else the
carry out of the bit below. -/
def laneIn (X a cin : BitVec 64) : Nat → Bool
  | 0 => cin.getLsbD 0
  | i + 1 => if (i + 1) % 16 = 0 then cin.getLsbD (i + 1)
    else Bool.atLeastTwo (X.getLsbD i) (a.getLsbD i) (laneIn X a cin i)

/-- The carry word of `X + a + cin` lane by lane: bit `i` is the carry out of bit `i`. -/
def laneCarryOf (X a cin : BitVec 64) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun i =>
    Bool.atLeastTwo (X.getLsbD i) (a.getLsbD i) (laneIn X a cin i))).setWidth 64

/-- The carry word of `a + x` (`add`) or `a + ~x + 1`, lane by lane. -/
def laneCarry (add : Bool) (a x : BitVec 64) : BitVec 64 := laneCarryOf (laneXv add x) a (laneCin add)

/-- The sum word: `a + x` or `a - x` lane by lane (`laneRows_sound`). -/
def laneSum (add : Bool) (a x : BitVec 64) : BitVec 64 := laneSumV add a x (laneCarry add a x)

theorem laneCarryOf_bit (X a cin : BitVec 64) (i : Nat) (hi : i < 64) :
    (laneCarryOf X a cin).getLsbD i = Bool.atLeastTwo (X.getLsbD i) (a.getLsbD i) (laneIn X a cin i) := by
  unfold laneCarryOf
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

theorem laneCin_bit (add : Bool) (i : Nat) (hi : i < 64) :
    (laneCin add).getLsbD i = (!add && decide (i % 16 = 0)) := by
  cases add <;> simp [laneCin, laneOnes_bit i hi]

theorem maj_row (x y l : Bool) :
    (((x ^^ l) && (y ^^ l)) ^^ (Bool.atLeastTwo x y l ^^ l)) = false := by
  cases x <;> cases y <;> cases l <;> decide

/-- **The carry row holds** on the carry word `laneCarry`. -/
theorem laneCarryRow_complete (add : Bool) (a x : SlabLin) (c : Nat) (w : Nat → BitVec 64)
    (hc : w c = laneCarry add (a.eval w) (x.eval w)) : (laneCarryRow add a x c).Sat w := by
  show (((laneX add x).xor (laneL add c)).eval w &&& (a.xor (laneL add c)).eval w) ^^^
    ((wd c).xor (laneL add c)).eval w = 0#64
  simp only [eval_xor, PanZk.Passkey.Sha256Slab.wd, eval_word, eval_laneX, eval_laneL]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bitL : (((w c &&& laneMask) <<< 1) ^^^ laneCin add).getLsbD i =
      laneIn (laneXv add (x.eval w)) (a.eval w) (laneCin add) i := by
    cases i with
    | zero =>
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, laneIn]
      simp
    | succ j =>
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, laneCin_bit add (j + 1) hi]
      simp only [Nat.add_sub_cancel, decide_eq_true hi, decide_eq_false (show ¬ (j + 1 < 1) by omega),
        Bool.not_false, Bool.true_and]
      rw [BitVec.getLsbD_and, laneMask_bit j (by omega), hc, laneCarry, laneCarryOf_bit _ _ _ j (by omega)]
      by_cases e : (j + 1) % 16 = 0
      · rw [laneIn, ite_cond_eq_true _ _ (eq_true e), laneCin_bit add (j + 1) hi]
        simp [e, show j % 16 = 15 by omega]
      · rw [laneIn, ite_cond_eq_false _ _ (eq_false e)]
        simp [e, show j % 16 ≠ 15 by omega]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, bitL]
  rw [hc, laneCarry, laneCarryOf_bit _ _ _ i hi]
  exact maj_row _ _ _

/-- **The lane adder's rows hold** on the carry word `laneCarry` and the sum word `laneSum`. -/
theorem laneRows_complete (add : Bool) (a x : SlabLin) (c s : Nat) (w : Nat → BitVec 64)
    (hc : w c = laneCarry add (a.eval w) (x.eval w))
    (hs : w s = laneSum add (a.eval w) (x.eval w)) : ∀ r ∈ laneRows add a x c s, r.Sat w := by
  simp only [laneRows, List.mem_cons, List.mem_nil_iff, or_false]
  rintro r (rfl | rfl)
  · exact laneCarryRow_complete add a x c w hc
  · rw [eqLin_sat_iff, eval_laneSumLin, eval_word, hs, laneSum, hc]

/-! ## Accumulators

An accumulator is committed words, or a term's sum left uncommitted: its value is the sum form of
the term's carry row over the accumulator before it (`laneSumV`), read by the next carry row as its
accumulator operand. Committing every second term's sum halves the sum rows and words. -/

/-- Committed words (word `A.1 + A.2 r`), or the uncommitted sum of the term at `n` (carries at `c`)
added to (`add`) or subtracted from `A`. -/
inductive Acc where
  | words (A : Nat × Nat)
  | pend (A : Acc) (add : Bool) (n c : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The word references of an accumulator in a block. -/
def Acc.refs : Acc → List BlockRef
  | .words A => [.affine A.1 A.2]
  | .pend A _ n c => A.refs ++ [.affine n 1, .affine c 1]

/-- The accumulator as a linear form over its references' codes. -/
def Acc.lin : Acc → SlabLin
  | .words _ => wd 0
  | .pend A add _ _ => laneSumLin add A.lin (wd A.refs.length) (A.refs.length + 1)

/-- Word `r` of the vector an accumulator holds. -/
def Acc.val (w : Nat → BitVec 64) : Acc → Nat → BitVec 64
  | .words A, r => w (accWord A r)
  | .pend A add n c, r => laneSumV add (A.val w r) (w (n + r)) (w (c + r))

/-- Coordinate `i` of the vector an accumulator holds. -/
def Acc.coord (w : Nat → BitVec 64) (A : Acc) (i : Nat) : Nat := laneOf (A.val w (i / 4)) (i % 4)

theorem Acc.coord_words (w : Nat → BitVec 64) (A : Nat × Nat) (i : Nat) :
    (Acc.words A).coord w i = coordOf w A i := rfl

theorem view_affine (b : UniformRowBlock) (r : Nat) (w : Nat → BitVec 64) (k off st : Nat)
    (e : b.refs[k]? = some (.affine off st)) : b.view r w k = w (off + r * st) := by
  simp [UniformRowBlock.view, e, BlockRef.value]

/-- An accumulator's linear form, read in instance `r` of a block whose references start with the
accumulator's, is word `r` of its vector. -/
theorem Acc.lin_eval (w : Nat → BitVec 64) (r : Nat) : ∀ (A : Acc) (b : UniformRowBlock) (rest : List BlockRef),
    b.refs = A.refs ++ rest → A.lin.eval (b.view r w) = A.val w r
  | .words A, b, rest, hb => by
    rw [Acc.lin, PanZk.Passkey.Sha256Slab.wd, eval_word, view_affine b r w 0 A.1 A.2 (by simp [hb, Acc.refs]),
      Acc.val, accWord, Nat.mul_comm]
  | .pend A add n c, b, rest, hb => by
    have hb' : b.refs = A.refs ++ ([.affine n 1, .affine c 1] ++ rest) := by
      rw [hb, Acc.refs, List.append_assoc]
    rw [Acc.lin, eval_laneSumLin, Acc.lin_eval w r A b _ hb', PanZk.Passkey.Sha256Slab.wd, eval_word,
      view_affine b r w A.refs.length n 1 (by simp [hb']),
      view_affine b r w (A.refs.length + 1) c 1 (by simp [hb']), Acc.val, Nat.mul_one]

/-! ## The accumulation as one uniform row block -/

/-- The `256` words of a term at `n` added to (or subtracted from) the accumulator `A`: carries from
`c`, and when `commit`, sums from `c + 256`. -/
def laneBlock (add : Bool) (A : Acc) (n c : Nat) (commit : Bool) : UniformRowBlock :=
  ⟨256, 0, A.refs ++ [.affine n 1, .affine c 1] ++ (if commit then [.affine (c + 256) 1] else []),
    if commit then laneRows add A.lin (wd A.refs.length) (A.refs.length + 1) (A.refs.length + 2)
    else [laneCarryRow add A.lin (wd A.refs.length) (A.refs.length + 1)], []⟩

/-- The words a block writes: its carries, and its sums when it commits. -/
def laneWords (commit : Bool) : Nat := if commit then 512 else 256

/-- The accumulator after a block: its sums, or the term left uncommitted. -/
def laneOut (add : Bool) (A : Acc) (n c : Nat) (commit : Bool) : Acc :=
  if commit then .words (c + 256, 1) else .pend A add n c

/-- The accumulator a committing block's sums form. -/
def laneSumAcc (c : Nat) : Nat × Nat := (c + 256, 1)

/-- **The block computes every coordinate.** On a trace satisfying the block's rows, coordinate `i`
of the accumulator after it is coordinate `i` of `A` plus (or minus) lane `i mod 4` of term word
`i / 4`, modulo `2^16`. -/
theorem laneBlock_sound (add : Bool) (A : Acc) (n c : Nat) (commit : Bool) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (laneBlock add A n c commit).unrollAnd, r.Sat w) (i : Nat) (hi : i < 1024) :
    ((laneOut add A n c commit).coord w i : Int) =
      ((A.coord w i : Int) + (if add then 1 else -1) * (laneOf (w (n + i / 4)) (i % 4) : Int)) % 65536 := by
  let r := i / 4
  have hr : r < 256 := by omega
  have tm : ∀ row ∈ (laneBlock add A n c commit).templateAndRows,
      row.Sat ((laneBlock add A n c commit).view r w) := fun row hrow =>
    (UniformRowBlock.instAnd_sat _ r w row).1
      (h _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨row, hrow, rfl⟩⟩))
  have hrefs : (laneBlock add A n c commit).refs =
      A.refs ++ ([.affine n 1, .affine c 1] ++ (if commit then [.affine (c + 256) 1] else [])) := by
    simp [laneBlock, List.append_assoc]
  have hA := Acc.lin_eval w r A _ _ hrefs
  have vn : (laneBlock add A n c commit).view r w A.refs.length = w (n + r) := by
    rw [view_affine _ r w _ n 1 (by simp [hrefs]), Nat.mul_one]
  have vc : (laneBlock add A n c commit).view r w (A.refs.length + 1) = w (c + r) := by
    rw [view_affine _ r w _ c 1 (by simp [hrefs]), Nat.mul_one]
  cases commit with
  | true =>
    have s := laneRows_sound add A.lin (wd A.refs.length) (A.refs.length + 1) (A.refs.length + 2) _
      (fun row hrow => tm row (by simpa [laneBlock] using hrow)) (i % 4) (by omega)
    have vs : (laneBlock add A n c true).view r w (A.refs.length + 2) = w (c + 256 + r) := by
      rw [view_affine _ r w _ (c + 256) 1 (by simp [hrefs]), Nat.mul_one]
    rw [vs, hA, PanZk.Passkey.Sha256Slab.wd, eval_word, vn] at s
    simp only [laneOut, ↓reduceIte, Acc.coord, Acc.val, accWord, Nat.one_mul]
    exact s
  | false =>
    have s := laneCarry_sound add A.lin (wd A.refs.length) (A.refs.length + 1) _
      (tm _ (by simp [laneBlock])) (i % 4) (by omega)
    rw [eval_laneSumLin, hA, PanZk.Passkey.Sha256Slab.wd, eval_word, vn, vc] at s
    simp only [laneOut, Bool.false_eq_true, ↓reduceIte, Acc.coord, Acc.val]
    exact s

/-- `laneBlock_sound` for a committing block over committed words. -/
theorem laneBlock_sound_words (add : Bool) (A : Nat × Nat) (n c : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (laneBlock add (.words A) n c true).unrollAnd, r.Sat w) (i : Nat) (hi : i < 1024) :
    (coordOf w (laneSumAcc c) i : Int) =
      ((coordOf w A i : Int) + (if add then 1 else -1) * (laneOf (w (n + i / 4)) (i % 4) : Int)) % 65536 :=
  laneBlock_sound add (.words A) n c true w h i hi

/-- **The accumulation block holds** when word `r` of the carries holds `laneCarry` of accumulator
word `r` and term word `r`, and, when it commits, word `r` of the sums holds `laneSum`. -/
theorem laneBlock_complete (add : Bool) (A : Acc) (n c : Nat) (commit : Bool) (w : Nat → BitVec 64)
    (h : ∀ r, r < 256 → w (c + r) = laneCarry add (A.val w r) (w (n + r)) ∧
      (commit = true → w (c + 256 + r) = laneSum add (A.val w r) (w (n + r)))) :
    ∀ row ∈ (laneBlock add A n c commit).unrollAnd, row.Sat w := by
  intro row hrow
  obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.1 hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hrow
  have hr : r < 256 := by simpa [laneBlock] using List.mem_range.1 hr
  rw [UniformRowBlock.instAnd_sat]
  have hrefs : (laneBlock add A n c commit).refs =
      A.refs ++ ([.affine n 1, .affine c 1] ++ (if commit then [.affine (c + 256) 1] else [])) := by
    simp [laneBlock, List.append_assoc]
  have hA := Acc.lin_eval w r A _ _ hrefs
  have vn : (laneBlock add A n c commit).view r w A.refs.length = w (n + r) := by
    rw [view_affine _ r w _ n 1 (by simp [hrefs]), Nat.mul_one]
  have vc : (laneBlock add A n c commit).view r w (A.refs.length + 1) = w (c + r) := by
    rw [view_affine _ r w _ c 1 (by simp [hrefs]), Nat.mul_one]
  obtain ⟨h1, h2⟩ := h r hr
  have hc : (laneBlock add A n c commit).view r w (A.refs.length + 1) =
      laneCarry add (A.lin.eval ((laneBlock add A n c commit).view r w))
        ((wd A.refs.length).eval ((laneBlock add A n c commit).view r w)) := by
    rw [vc, hA, PanZk.Passkey.Sha256Slab.wd, eval_word, vn, h1]
  cases commit with
  | true =>
    have vs : (laneBlock add A n c true).view r w (A.refs.length + 2) = w (c + 256 + r) := by
      rw [view_affine _ r w _ (c + 256) 1 (by simp [hrefs]), Nat.mul_one]
    refine laneRows_complete add _ _ _ _ _ hc ?_ t (by simpa [laneBlock] using ht)
    rw [vs, hA, PanZk.Passkey.Sha256Slab.wd, eval_word, vn, h2 rfl]
  | false =>
    have ht' : t = laneCarryRow add A.lin (wd A.refs.length) (A.refs.length + 1) := by
      simpa [laneBlock] using ht
    rw [ht']
    exact laneCarryRow_complete add _ _ _ _ hc

/-- The accumulator after a block whose carries are `laneCarry` holds the lane-wise sum. -/
theorem laneOut_val (add : Bool) (A : Acc) (n c : Nat) (commit : Bool) (w : Nat → BitVec 64) (r : Nat)
    (hc : w (c + r) = laneCarry add (A.val w r) (w (n + r)))
    (hs : commit = true → w (c + 256 + r) = laneSum add (A.val w r) (w (n + r))) :
    (laneOut add A n c commit).val w r = laneSum add (A.val w r) (w (n + r)) := by
  cases commit with
  | true => simp only [laneOut, ↓reduceIte, Acc.val, accWord, Nat.one_mul]; exact hs rfl
  | false => simp only [laneOut, Bool.false_eq_true, ↓reduceIte, Acc.val, laneSum, hc]

/-! ## Root compressions as packed calls -/

/-- Value `h mod 2` of a word: its low half, or its high half. -/
def hv (x : BitVec 64) (h : Nat) : BitVec 32 := if h % 2 = 0 then x.setWidth 32 else (x >>> 32).setWidth 32

theorem unpack_getElem? : ∀ (ws : List (BitVec 64)) (k : Nat),
    (unpackList ws)[k]? = ws[k / 2]?.map (hv · k)
  | [], k => by simp [unpackList]
  | x :: ws, 0 => by simp [unpackList, hv]
  | x :: ws, 1 => by simp [unpackList, hv]
  | x :: ws, k + 2 => by
    have ih := unpack_getElem? ws k
    have e : unpackList (x :: ws) = [x.setWidth 32, (x >>> 32).setWidth 32] ++ unpackList ws := by
      simp [unpackList]
    rw [e, List.getElem?_append_right (by simp), show k + 2 - [x.setWidth 32, (x >>> 32).setWidth 32].length = k by simp,
      ih, show (k + 2) / 2 = k / 2 + 1 by omega, List.getElem?_cons_succ]
    cases ws[k / 2]? <;> simp [hv, show (k + 2) % 2 = k % 2 by omega]

/-- One root compression as a packed call of `Blake3Arx.prog`: chaining value pairs at `cv`,
message pairs at `msg`, the counter word `ctr` (`t`, high half zero), the word `lf` (block length,
flags in its high half), its eight output words from `out`. -/
def pinst (cv : Fin 4 → Nat) (msg : Fin 8 → Nat) (ctr lf out : Nat) : List Nat × List Nat :=
  (List.ofFn cv ++ List.ofFn msg ++ [ctr, lf], (List.range 8).map (out + ·))

/-- A packed instance holds on `w`: what `SlabCall.ofPackedBlock_sat` states per instance. -/
def PInstSat (w : Nat → BitVec 64) (x : List Nat × List Nat) : Prop :=
  unpackList (x.2.map w) = PanZk.Solana.Blake3Arx.prog.eval (unpackList (x.1.map w))

theorem hv_sub8 (x : BitVec 64) (k : Nat) : hv x (k - 8) = hv x k ∨ k < 8 := by
  by_cases h : k < 8
  · exact .inr h
  · left; unfold hv; rw [show (k - 8) % 2 = k % 2 by omega]

/-- **One packed root compression.** If its input words carry `cvs`, `m`, the counter `t`, `len`
and `flags`, value `j` of its output words (word `j / 2`, half `j mod 2`) is word `j` of
`compress cvs m t len flags`. -/
theorem pinst_sound (w : Nat → BitVec 64) (cv : Fin 4 → Nat) (msg : Fin 8 → Nat) (ctr lf out : Nat)
    (h : PInstSat w (pinst cv msg ctr lf out)) (cvs : W8) (m : W16) (t : Nat) (len flags : UInt32)
    (hcv : ∀ i : Fin 8, hv (w (cv ⟨i.val / 2, by omega⟩)) i.val = cvs[i].toBitVec)
    (hm : ∀ i : Fin 16, hv (w (msg ⟨i.val / 2, by omega⟩)) i.val = m[i].toBitVec)
    (hctr : w ctr = BitVec.ofNat 64 t) (ht : t < 2 ^ 32)
    (hl : hv (w lf) 0 = len.toBitVec) (hf : hv (w lf) 1 = flags.toBitVec) :
    ∀ j : Fin 16, hv (w (out + j.val / 2)) j.val = (compress cvs m t len flags)[j].toBitVec := by
  have hin : unpackList ((pinst cv msg ctr lf out).1.map w) = Blake3Arx.inputs cvs m t len flags := by
    apply List.ext_getElem?
    intro k
    rw [unpack_getElem?, Blake3Arx.inputs, List.getElem?_ofFn]
    simp only [pinst, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
    by_cases k8 : k < 8
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_ofFn]
      simp only [show k / 2 < 4 by omega, ↓reduceDIte, Option.map_some, show k < 28 by omega,
        Function.comp_apply]
      rw [hcv ⟨k, k8⟩]
      simp [Blake3Arx.inWord, k8, Nat.mod_eq_of_lt k8]
    by_cases k24 : k < 24
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
        List.getElem?_ofFn]
      simp only [List.length_ofFn, show k / 2 - 4 < 8 by omega, ↓reduceDIte, Option.map_some,
        show k < 28 by omega, Function.comp_apply]
      have e := hm ⟨k - 8, by omega⟩
      simp only [show (k - 8) / 2 = k / 2 - 4 by omega] at e
      rcases hv_sub8 (w (msg ⟨k / 2 - 4, by omega⟩)) k with e' | e'
      · rw [← e', e]
        simp [Blake3Arx.inWord, k8, k24, Nat.mod_eq_of_lt (show k - 8 < 16 by omega)]
      · omega
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_ofFn]
    by_cases k28 : k < 28
    · simp only [k28, ↓reduceDIte]
      rcases (by omega : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27) with rfl | rfl | rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.map_some, show 24 / 2 - (4 + 8) = 0 by rfl, hctr]
        simp [hv, Blake3Arx.inWord]
        rfl
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          show 25 / 2 - (4 + 8) = 0 by rfl, hctr]
        simp only [hv, Blake3Arx.inWord, Nat.div_eq_of_lt ht]
        apply congrArg some
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ht]
        omega
      · simpa [Blake3Arx.inWord, hv] using hl
      · simpa [Blake3Arx.inWord, hv] using hf
    · simp only [k28, ↓reduceDIte]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
  have he := h
  unfold PInstSat at he
  rw [hin, Blake3Arx.prog_eval] at he
  intro j
  have := congrArg (fun l => l[j.val]?) he
  simp only [unpack_getElem?, pinst, List.map_map, List.getElem?_map,
    List.getElem?_range (show j.val / 2 < 8 by omega), Option.map_some, Function.comp_apply,
    Vector.getElem?_toList, Vector.getElem?_eq_getElem j.isLt, Option.some.injEq] at this
  exact this

/-- Lane `k < 4` of a word from its two values. -/
theorem laneOf_hv (x : BitVec 64) (k : Nat) (hk : k < 4) :
    laneOf x k = ((hv x (k / 2)).toNat >>> (16 * (k % 2))) % 65536 := by
  unfold laneOf hv
  have := x.isLt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega

/-- The 32 root compressions of the output `ol`-like data, packed: compression `t` writes words
`n + 8 t .. n + 8 t + 7`, reading the chaining value pairs at `cv`, the message pairs at `msg`, the
counter word `ctr t` and the word `lf`. -/
def rootPInsts (cv : Fin 4 → Nat) (msg : Fin 8 → Nat) (ctr : Nat → Nat) (lf n : Nat) :
    List (List Nat × List Nat) :=
  (List.range 32).map fun t => pinst cv msg (ctr t) lf (n + 8 * t)

/-- **The packed root words are the lattice coordinates.** When every root compression holds and
its inputs carry the output `o` (the counter word of compression `t` holding `t`), lane `i mod 4`
of word `n + i / 4` is lattice coordinate `i` of `o`. -/
theorem rootPInsts_lanes (w : Nat → BitVec 64) (cv : Fin 4 → Nat) (msg : Fin 8 → Nat) (ctr : Nat → Nat)
    (lf n : Nat) (h : ∀ x ∈ rootPInsts cv msg ctr lf n, PInstSat w x) (o : Output)
    (hcv : ∀ i : Fin 8, hv (w (cv ⟨i.val / 2, by omega⟩)) i.val = o.cv[i].toBitVec)
    (hm : ∀ i : Fin 16, hv (w (msg ⟨i.val / 2, by omega⟩)) i.val = o.block[i].toBitVec)
    (hctr : ∀ t, t < 32 → w (ctr t) = BitVec.ofNat 64 t)
    (hl : hv (w lf) 0 = o.len.toBitVec) (hf : hv (w lf) 1 = (o.flags ||| rootFlag).toBitVec) :
    ∀ i : Fin 1024, laneOf (w (n + i.val / 4)) (i.val % 4) = (o.lat i).val := by
  intro ⟨i, hi⟩
  have one := pinst_sound w cv msg (ctr (i / 32)) lf (n + 8 * (i / 32))
    (h _ (List.mem_map.2 ⟨i / 32, List.mem_range.2 (by omega), rfl⟩)) o.cv o.block (i / 32) o.len
    (o.flags ||| rootFlag) hcv hm (hctr (i / 32) (by omega)) (by omega) hl hf ⟨i % 32 / 2, by omega⟩
  simp only at one
  rw [show n + 8 * (i / 32) + i % 32 / 2 / 2 = n + i / 4 by omega] at one
  simp only
  rw [laneOf_hv _ _ (by omega)]
  have e2 : hv (w (n + i / 4)) (i % 4 / 2) = hv (w (n + i / 4)) (i % 32 / 2) := by
    unfold hv; rw [show i % 4 / 2 % 2 = i % 32 / 2 % 2 by omega]
  rw [e2, one]
  simp only [Output.lat, Output.root]
  rw [show i % 4 % 2 = i % 2 by omega]
  rfl

/-! ## Packing two 32-bit values into one port word -/

/-- `p` holds the low half of `lo` in its low half and the low half of `hi` in its high half. -/
def packRow (lo hi p : Nat) : SlabAndRow :=
  ⟨wd lo, SlabLin.const 0xFFFFFFFF#64, (wd p).xor (SlabLin.shift hi (.sll 32))⟩

theorem packRow_sound {lo hi p : Nat} {w : Nat → BitVec 64} (h : (packRow lo hi p).Sat w) :
    hv (w p) 0 = (w lo).setWidth 32 ∧ hv (w p) 1 = (w hi).setWidth 32 := by
  have e := andRow_eq h
  simp only [eval_xor, eval_word, eval_shift, eval_const,
    eval_sll _ _ (by decide : (32 : UInt8).toNat < 64)] at e
  have e' : w p = (w lo &&& 0xFFFFFFFF#64) ^^^ (w hi <<< (32 : UInt8).toNat) := by
    rw [← e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  unfold hv
  rw [e']
  have m : ∀ i, i < 32 → (0xFFFFFFFF#64).getLsbD i = true := by decide
  have m' : ∀ i, i < 32 → (0xFFFFFFFF#64).getLsbD (32 + i) = false := by decide
  have s32 : (32 : UInt8).toNat = 32 := rfl
  constructor
  · simp only [Nat.reduceMod, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      m i hi, s32, decide_eq_true hi, decide_eq_true (show i < 64 by omega), Bool.not_true,
      Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and, Bool.xor_false]
  · simp only [Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, m' i hi, s32, decide_eq_true hi, decide_eq_true (show 32 + i < 64 by omega),
      decide_eq_false (show ¬ 32 + i < 32 by omega), Nat.add_sub_cancel_left, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_xor]

/-- The word packing two values: the low half of `lo`, the low half of `hi`. -/
def packW (lo hi : BitVec 64) : BitVec 64 := (lo &&& 0xFFFFFFFF#64) ^^^ (hi <<< 32)

theorem packRow_complete {lo hi p : Nat} {w : Nat → BitVec 64} (h : w p = packW (w lo) (w hi)) :
    (packRow lo hi p).Sat w := by
  show ((wd lo).eval w &&& (SlabLin.const 0xFFFFFFFF#64).eval w) ^^^
    ((wd p).xor (SlabLin.shift hi (.sll 32))).eval w = 0#64
  simp only [PanZk.Passkey.Sha256Slab.wd, eval_word, eval_const, eval_xor, eval_shift,
    eval_sll _ _ (by decide : (32 : UInt8).toNat < 64), h, packW]
  rw [show (32 : UInt8).toNat = 32 from rfl]
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem hv_packW (lo hi : BitVec 64) : hv (packW lo hi) 0 = lo.setWidth 32 ∧ hv (packW lo hi) 1 = hi.setWidth 32 := by
  have hr : (packRow 0 1 2).Sat (fun k => if k = 0 then lo else if k = 1 then hi else packW lo hi) :=
    packRow_complete (by simp)
  simpa using packRow_sound hr

/-- **A packed instance holds** on output words packing the program's values at its input words'. -/
theorem pinstSat_of (w : Nat → BitVec 64) (x : List Nat × List Nat)
    (h : x.2.map w = Dsig.Compiler.SlabCall.packList (PanZk.Solana.Blake3Arx.prog.eval (unpackList (x.1.map w)))) :
    PInstSat w x := by
  unfold PInstSat
  rw [h, Dsig.Compiler.SlabCall.unpack_packList]
  simp [Dsig.Compiler.Arx.Prog.eval, PanZk.Solana.Blake3Arx.prog]

end PanZk.Solana.LatticePack
