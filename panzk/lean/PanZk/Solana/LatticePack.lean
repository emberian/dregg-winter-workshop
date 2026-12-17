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

Adding a term to an accumulator is three rows per word (`laneRows`): a carry word `c`, its lane-
local part `c' = c ∧ 0x7FFF7FFF7FFF7FFF` (an AND row with a constant), the carry row with the
carry-in `L = (c' ≪ 1) ⊕ cin` (`cin = 0` to add, `0x0001000100010001` to subtract the complement)
and the sum `s = x ⊕ acc ⊕ L`. The mask drops each lane's carry out, so each lane adds modulo
`2^16` (`lane_bits`, `laneRows_sound`). The `256` words of one term are one uniform row block of
`256` instances, every port of stride `1` but the accumulator's (`laneBlock`, `laneBlock_sound`).

Value functions, for a trace built from values (`laneCarry`): the carry word of the lane-wise sum
`a + x + cin` and `laneCarry_rows` that the three rows hold on it.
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

/-- The carry into every bit, from the lane-local carries `m`. -/
def laneL (add : Bool) (m : Nat) : SlabLin := (SlabLin.shift m (.sll 1)).xor (SlabLin.const (laneCin add))

/-- `s` holds `a + x` (`add`) or `a - x` lane by lane, with carry word `c` and its lane-local part
`m`. -/
def laneRows (add : Bool) (a : Nat) (x : SlabLin) (c m s : Nat) : List SlabAndRow :=
  [⟨wd c, SlabLin.const laneMask, wd m⟩,
   ⟨(laneX add x).xor (laneL add m), (wd a).xor (laneL add m), (wd c).xor (laneL add m)⟩,
   SlabAndRow.eqLin (wd s) (((laneX add x).xor (wd a)).xor (laneL add m))]

theorem laneOf_not (x : BitVec 64) (k : Nat) (hk : k < 4) : laneOf (~~~x) k = 65535 - laneOf x k := by
  unfold laneOf
  rw [BitVec.toNat_not]
  have := x.isLt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow] <;> omega

/-- **The lane adder.** On a trace satisfying `laneRows`, each lane `k < 4` of `s` is lane `k` of
`a` plus (or minus) lane `k` of `x`, modulo `2^16`. -/
theorem laneRows_sound (add : Bool) (a : Nat) (x : SlabLin) (c m s : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ laneRows add a x c m s, r.Sat w) (k : Nat) (hk : k < 4) :
    (laneOf (w s) k : Int) =
      ((laneOf (w a) k : Int) + (if add then 1 else -1) * (laneOf (x.eval w) k : Int)) % 65536 := by
  simp only [laneRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hm, hc, hs⟩ := h
  have em := andRow_eq hm
  simp only [eval_word, eval_const] at em
  have es := (eqLin_sat_iff w _ _).1 hs
  simp only [eval_word, eval_xor] at es
  have hcr : ((((laneX add x).eval w ^^^ (laneL add m).eval w) &&& (w a ^^^ (laneL add m).eval w)) ^^^
      (w c ^^^ (laneL add m).eval w)) = 0#64 := by
    have := hc
    unfold SlabAndRow.Sat at this
    simpa only [eval_xor, eval_word] using this
  have eL : (laneL add m).eval w = (w m <<< 1) ^^^ laneCin add := by
    simp only [laneL, eval_xor, eval_shift, eval_const, eval_sll _ _ (by decide : (1 : UInt8).toNat < 64)]
    rfl
  have hb := lane_bits _ (w a) (w c) _ (16 * k) (!add) (by omega) hcr
    (by
      rw [eL, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
      have hlow : (decide (16 * k < 64) && !decide (16 * k < 1) && (w m).getLsbD (16 * k - 1)) = false := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; simp
        · rw [em, BitVec.getLsbD_and, laneMask_bit _ (by omega)]
          simp [show (16 * k - 1) % 16 = 15 by omega]
      rw [hlow, Bool.false_xor]
      cases add <;> simp [laneCin, laneOnes_bit _ (show 16 * k < 64 by omega)])
    (by
      intro j hj
      rw [eL, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, em, BitVec.getLsbD_and,
        laneMask_bit _ (by omega)]
      have hc0 : (laneCin add).getLsbD (16 * k + (j + 1)) = false := by
        cases add <;> simp [laneCin, laneOnes_bit _ (show 16 * k + (j + 1) < 64 by omega)] <;> omega
      rw [hc0, Bool.xor_false, show 16 * k + (j + 1) - 1 = 16 * k + j by omega]
      simp [show 16 * k + (j + 1) < 64 by omega, show j % 16 ≠ 15 by omega])
  rw [← es] at hb
  have hn := congrArg BitVec.toNat hb
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
    ← laneOf_extract, ← laneOf_extract, ← laneOf_extract] at hn
  have la := laneOf_lt (w a) k
  have lx := laneOf_lt (x.eval w) k
  cases add with
  | true =>
    simp only [laneX, ↓reduceIte, Bool.not_true, Bool.toNat_false] at hn ⊢
    rw [hn]; omega
  | false =>
    simp only [laneX, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.toNat_true, eval_not] at hn ⊢
    rw [hn, laneOf_not _ _ hk]; omega

/-! ## Values: the words a trace built from values holds -/

/-- The lane-wise operand: `x`, or its complement. -/
def laneXv (add : Bool) (x : BitVec 64) : BitVec 64 := if add then x else ~~~x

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

/-- The sum word the rows write: `a + x` or `a - x` lane by lane (`laneRows_sound`). -/
def laneSum (add : Bool) (a x : BitVec 64) : BitVec 64 :=
  laneXv add x ^^^ a ^^^ (((laneCarry add a x &&& laneMask) <<< 1) ^^^ laneCin add)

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

/-- **The lane adder's rows hold** on the carry word `laneCarry`, its lane-local part and the sum
word `laneSum`. -/
theorem laneRows_complete (add : Bool) (a : Nat) (x : SlabLin) (c m s : Nat) (w : Nat → BitVec 64)
    (hc : w c = laneCarry add (w a) (x.eval w)) (hm : w m = w c &&& laneMask)
    (hs : w s = laneSum add (w a) (x.eval w)) : ∀ r ∈ laneRows add a x c m s, r.Sat w := by
  have hX : (laneX add x).eval w = laneXv add (x.eval w) := by
    cases add <;> simp [laneX, laneXv, eval_not]
  have hL : (laneL add m).eval w = ((w c &&& laneMask) <<< 1) ^^^ laneCin add := by
    simp only [laneL, eval_xor, eval_shift, eval_const, eval_sll _ _ (by decide : (1 : UInt8).toNat < 64), hm]
    rfl
  simp only [laneRows, List.mem_cons, List.mem_nil_iff, or_false]
  rintro r (rfl | rfl | rfl)
  · simp only [SlabAndRow.Sat, PanZk.Passkey.Sha256Slab.wd, eval_word, eval_const, hm, BitVec.xor_self]
  · show (((laneX add x).xor (laneL add m)).eval w &&& ((wd a).xor (laneL add m)).eval w) ^^^
      ((wd c).xor (laneL add m)).eval w = 0#64
    simp only [eval_xor, PanZk.Passkey.Sha256Slab.wd, eval_word, hX, hL]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have bitL : (((w c &&& laneMask) <<< 1) ^^^ laneCin add).getLsbD i =
        laneIn (laneXv add (x.eval w)) (w a) (laneCin add) i := by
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
  · rw [eqLin_sat_iff]
    simp only [eval_xor, PanZk.Passkey.Sha256Slab.wd, eval_word, hX, hL, hs, laneSum, hc]

/-! ## The accumulation as one uniform row block -/

/-- Template words: `0` the accumulator word, `1` the term word, `2` carry, `3` lane-local carry,
`4` sum. -/
def laneTemplate (add : Bool) : List SlabAndRow := laneRows add 0 (wd 1) 2 3 4

/-- The `256` words of a term at `n` added to (or subtracted from) the accumulator `A`; carries
from `c`, lane-local carries from `c + 256`, sums from `c + 512`. -/
def laneBlock (add : Bool) (A : Nat × Nat) (n c : Nat) : UniformRowBlock :=
  ⟨256, 0, [.affine A.1 A.2, .affine n 1, .affine c 1, .affine (c + 256) 1, .affine (c + 512) 1],
    laneTemplate add, []⟩

/-- The accumulator a block's sums form. -/
def laneSumAcc (c : Nat) : Nat × Nat := (c + 512, 1)

/-- **The block computes every coordinate.** On a trace satisfying the block's rows, coordinate `i`
of the sums is coordinate `i` of `A` plus (or minus) lane `i mod 4` of term word `i / 4`, modulo
`2^16`. -/
theorem laneBlock_sound (add : Bool) (A : Nat × Nat) (n c : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (laneBlock add A n c).unrollAnd, r.Sat w) (i : Nat) (hi : i < 1024) :
    (coordOf w (laneSumAcc c) i : Int) =
      ((coordOf w A i : Int) + (if add then 1 else -1) * (laneOf (w (n + i / 4)) (i % 4) : Int)) % 65536 := by
  let r := i / 4
  have hr : r < 256 := by omega
  have tm : ∀ row ∈ laneTemplate add, row.Sat ((laneBlock add A n c).view r w) := fun row hrow =>
    (UniformRowBlock.instAnd_sat _ r w row).1
      (h _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨row, hrow, rfl⟩⟩))
  have s := laneRows_sound add 0 (wd 1) 2 3 4 _ tm (i % 4) (by omega)
  have v : ∀ k off st, (laneBlock add A n c).refs[k]? = some (.affine off st) →
      (laneBlock add A n c).view r w k = w (off + r * st) := by
    intro k off st e
    simp [UniformRowBlock.view, e, BlockRef.value]
  rw [v 4 (c + 512) 1 rfl, v 0 A.1 A.2 rfl, eval_word, v 1 n 1 rfl] at s
  simp only [Nat.mul_one] at s
  simp only [coordOf, accWord, laneSumAcc, Nat.one_mul]
  rw [show A.1 + A.2 * (i / 4) = A.1 + r * A.2 by simp only [r]; rw [Nat.mul_comm]]
  exact s

/-- **The accumulation block holds** when word `r` of the carries, lane-local carries and sums
holds `laneCarry`, its lane-local part and `laneSum` of accumulator word `r` and term word `r`. -/
theorem laneBlock_complete (add : Bool) (A : Nat × Nat) (n c : Nat) (w : Nat → BitVec 64)
    (h : ∀ r, r < 256 → w (c + r) = laneCarry add (w (accWord A r)) (w (n + r)) ∧
      w (c + 256 + r) = w (c + r) &&& laneMask ∧
      w (c + 512 + r) = laneSum add (w (accWord A r)) (w (n + r))) :
    ∀ row ∈ (laneBlock add A n c).unrollAnd, row.Sat w := by
  intro row hrow
  obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.1 hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hrow
  have hr : r < 256 := by simpa [laneBlock] using List.mem_range.1 hr
  rw [UniformRowBlock.instAnd_sat]
  have v : ∀ k off st, (laneBlock add A n c).refs[k]? = some (.affine off st) →
      (laneBlock add A n c).view r w k = w (off + r * st) := by
    intro k off st e
    simp [UniformRowBlock.view, e, BlockRef.value]
  obtain ⟨h1, h2, h3⟩ := h r hr
  refine laneRows_complete add 0 (wd 1) 2 3 4 _ ?_ ?_ ?_ t ht
  · rw [v 2 c 1 rfl, v 0 A.1 A.2 rfl, PanZk.Passkey.Sha256Slab.wd, eval_word, v 1 n 1 rfl]
    simp only [Nat.mul_one]
    rw [h1, accWord, Nat.mul_comm]
  · rw [v 3 (c + 256) 1 rfl, v 2 c 1 rfl]
    simp only [Nat.mul_one]
    exact h2
  · rw [v 4 (c + 512) 1 rfl, v 0 A.1 A.2 rfl, PanZk.Passkey.Sha256Slab.wd, eval_word, v 1 n 1 rfl]
    simp only [Nat.mul_one]
    rw [h3, accWord, Nat.mul_comm]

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
