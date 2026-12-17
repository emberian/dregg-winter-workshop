import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabKeccak
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabDsl` — selector-muxed row programs compiled to AND and lookup rows

A *row program* (`RowProg`) is a list of `MuxRow`s over a witness trace. A `MuxRow` has
*common* atoms, which must hold, and a list of alternative *kinds*, one of which must hold
entirely. Atoms (`Atom`) compare, add, range-check, mask and look up 64-bit operands (`Op`, a
witness word or a constant):

| atom              | meaning                                  | AND rows | temporaries |
|-------------------|------------------------------------------|----------|-------------|
| `eq a b`          | `a = b`                                  | 1        | 0           |
| `ne a b`          | `a ≠ b`                                  | 2        | 1           |
| `lt a b`          | `a < b` (unsigned)                       | 2        | 1           |
| `le a b`          | `a ≤ b` (unsigned)                       | 2        | 1           |
| `add a b c`       | `a + b = c` over `ℕ` (no wraparound)     | 3        | 1           |
| `u32 a`           | `a < 2^32`                               | 1        | 0           |
| `andMask a b c`   | `a &&& b = c`                            | 1 / 2    | 0 / 1       |
| `read t addr vs`  | `vs` is entry `addr` of lookup table `t` | 0 / 1+n  | 0 / 1+n     |

(For `andMask` and `read`, the second figure is the selector-gated form.)

`compileRowProg` emits only `SlabAndRow`s and `ShoutReadRow`s: its `mulRows` field is `[]`
(`compileRowProg_mulRows`), so a row program costs no integer-multiplication rows.

Gadgets:
* **Selectors.** Kind `i` of a row has a selector word `s_i`, forced into `{0, 2^64-1}` by
  `s_i = s_i >>>ₛ 63` (`boolRow`), and the XOR of all selectors is `2^64-1` (`oneRow`), so at
  least one selector is all-ones.
* **Gating.** The final constraint `L = 0` of an atom of kind `i` is the row
  `s_i &&& L = 0` (`gatedRow`); common atoms use the plain row `L = 0`.
* **Carry word.** Comparisons and addition use one row whose temporary `c` holds the carries of
  `x + y + cin` (`carryRow`, `carry_spec`): `x < y` is no carry out of `x + ¬y + 1`, `x ≤ y` a
  carry out of `y + ¬x + 1`, `x ≠ y` a carry out of `(x ⊕ y) + (2^64 - 1)`, and `x + y = z` is
  `z = x ⊕ y ⊕ (c ≪ 1)` with no carry out. The carry row itself is ungated; only the bit-63 test
  and the sum equality are gated.

`compileRowProg_sound`: a satisfying trace of the compiled circuit satisfies every `MuxRow` of
the program (`MuxRow.Holds`) and matches the public statement.
-/

namespace Dsig.Compiler.SlabDsl

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets

set_option autoImplicit false

/-! ## Operands -/

/-- An operand: a witness word or a 64-bit constant. -/
inductive Op where
  | word (i : Nat)
  | const (c : BitVec 64)
  deriving DecidableEq, Repr, Inhabited

def Op.lin : Op → SlabLin
  | .word i => SlabLin.word i
  | .const c => SlabLin.const c

/-- The operand shifted right by 32 bits. -/
def Op.hi32 : Op → SlabLin
  | .word i => SlabLin.shift i (.srl 32)
  | .const c => SlabLin.const (c >>> 32)

/-- The value of an operand under a witness trace. -/
def Op.val (w : Nat → BitVec 64) (o : Op) : BitVec 64 := o.lin.eval w

theorem Op.eval_hi32 (w : Nat → BitVec 64) (o : Op) : o.hi32.eval w = o.val w >>> 32 := by
  cases o with
  | word i =>
    rw [Op.hi32, Op.val, Op.lin, eval_shift, eval_word, eval_srl _ _ (by decide)]
    rfl
  | const c => rfl

/-! ## Gated rows -/

/-- Which rows an atom's final constraint is conditioned on. -/
inductive Gate where
  /-- Unconditional (common atoms). -/
  | always
  /-- Conditioned on selector word `i` being all-ones. -/
  | sel (i : Nat)
  deriving DecidableEq, Repr, Inhabited

def Gate.Active (w : Nat → BitVec 64) : Gate → Prop
  | .always => True
  | .sel i => w i = BitVec.allOnes 64

def Gate.gated : Gate → Bool
  | .always => false
  | .sel _ => true

/-- `L = 0` when the gate is active: `L = 0` itself for `always`, `s &&& L = 0` for `sel s`. -/
def gatedRow : Gate → SlabLin → SlabAndRow
  | .always, L => ⟨SlabLin.zero, SlabLin.zero, L⟩
  | .sel i, L => ⟨SlabLin.word i, L, SlabLin.zero⟩

theorem gatedRow_sound {g : Gate} {L : SlabLin} {w : Nat → BitVec 64}
    (h : (gatedRow g L).Sat w) (hg : g.Active w) : L.eval w = 0#64 := by
  cases g with
  | always =>
    have h' : (0#64 &&& 0#64) ^^^ L.eval w = 0#64 := h
    rw [BitVec.and_self, BitVec.zero_xor] at h'
    exact h'
  | sel i =>
    have h' : (w i &&& L.eval w) ^^^ 0#64 = 0#64 := by
      have := (andZero_sat_iff w (SlabLin.word i) L).1 h
      rw [eval_word] at this
      rw [this]
      rfl
    rw [show w i = BitVec.allOnes 64 from hg, BitVec.allOnes_and, BitVec.xor_zero] at h'
    exact h'

theorem eq_of_xor_lin_zero {x y : SlabLin} {w : Nat → BitVec 64} (h : (x.xor y).eval w = 0#64) :
    x.eval w = y.eval w := by
  rw [eval_xor] at h
  exact BitVec.xor_eq_zero_iff.1 h

/-! ## The carry gadget -/

/-- Word `c` holds the carries of `a + b + cin` (`cin` a word that is `0` or `1`):
`(a ⊕ L) ∧ (b ⊕ L) = c ⊕ L` with `L = (c ≪ 1) ⊕ cin` the carry into each bit. -/
def carryRow (a b cin : SlabLin) (c : Nat) : SlabAndRow :=
  let L := (sl1 c).xor cin
  ⟨a.xor L, b.xor L, (SlabLin.word c).xor L⟩

theorem bool_maj (a b c l : Bool) (h : (((a ^^ l) && (b ^^ l)) ^^ (c ^^ l)) = false) :
    c = Bool.atLeastTwo a b l := by
  revert h; cases a <;> cases b <;> cases c <;> cases l <;> decide

theorem carry_bits {A B C ci : BitVec 64} (hci : ∀ i, 0 < i → ci.getLsbD i = false)
    (h : ((A ^^^ ((C <<< 1) ^^^ ci)) &&& (B ^^^ ((C <<< 1) ^^^ ci))) ^^^
      (C ^^^ ((C <<< 1) ^^^ ci)) = 0#64) :
    ∀ i, i < 64 → C.getLsbD i = BitVec.carry (i + 1) A B (ci.getLsbD 0) := by
  have key : ∀ i, i < 64 →
      (((A.getLsbD i ^^ ((C <<< 1) ^^^ ci).getLsbD i) &&
          (B.getLsbD i ^^ ((C <<< 1) ^^^ ci).getLsbD i)) ^^
        (C.getLsbD i ^^ ((C <<< 1) ^^^ ci).getLsbD i)) = false := by
    intro i hi
    have := congrArg (fun x => BitVec.getLsbD x i) h
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
  have hL0 : ((C <<< 1) ^^^ ci).getLsbD 0 = ci.getLsbD 0 := by
    simp
  have hLs : ∀ n, n + 1 < 64 → ((C <<< 1) ^^^ ci).getLsbD (n + 1) = C.getLsbD n := by
    intro n hn
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hci (n + 1) (by omega),
      decide_eq_true hn, decide_eq_false (show ¬ n + 1 < 1 by omega)]
    simp
  intro i
  induction i with
  | zero =>
    intro _
    have hb := key 0 (by decide)
    rw [hL0] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ, BitVec.carry_zero]
  | succ n ih =>
    intro hn
    have hb := key (n + 1) hn
    rw [hLs n hn, ih (by omega)] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ (n + 1)]

/-- The carry word gives the carry out of bit 63 and the 64-bit sum. -/
theorem carry_spec {A B C ci : BitVec 64} (hci : ∀ i, 0 < i → ci.getLsbD i = false)
    (h : ((A ^^^ ((C <<< 1) ^^^ ci)) &&& (B ^^^ ((C <<< 1) ^^^ ci))) ^^^
      (C ^^^ ((C <<< 1) ^^^ ci)) = 0#64) :
    (C >>> 63).toNat = (if 2 ^ 64 ≤ A.toNat + B.toNat + (ci.getLsbD 0).toNat then 1 else 0) ∧
    (A ^^^ B ^^^ ((C <<< 1) ^^^ ci)).toNat =
      (A.toNat + B.toNat + (ci.getLsbD 0).toNat) % 2 ^ 64 := by
  have hb := carry_bits hci h
  constructor
  · have h63 := hb 63 (by decide)
    rw [BitVec.carry, Nat.mod_eq_of_lt A.isLt, Nat.mod_eq_of_lt B.isLt] at h63
    have hc : (C >>> 63).toNat = (C.getLsbD 63).toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
        Nat.testBit_eq_decide_div_mod_eq]
      have := C.isLt
      have : C.toNat / 2 ^ 63 < 2 := by omega
      by_cases hh : C.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
    rw [hc, h63, show (2 : Nat) ^ (63 + 1) = 2 ^ 64 from rfl]
    by_cases hh : 2 ^ 64 ≤ A.toNat + B.toNat + (ci.getLsbD 0).toNat
    · have hd : (A.toNat + B.toNat + (ci.getLsbD 0).toNat ≥ 2 ^ 64) := hh
      simp only [hd, decide_true, Bool.toNat_true, ite_true]
    · have hd : ¬ (A.toNat + B.toNat + (ci.getLsbD 0).toNat ≥ 2 ^ 64) := hh
      simp only [hd, decide_false, Bool.toNat_false, ite_false]
  · have hsum : A ^^^ B ^^^ ((C <<< 1) ^^^ ci) =
        A + B + BitVec.setWidth 64 (BitVec.ofBool (ci.getLsbD 0)) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_add_add_bool hi]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
      cases i with
      | zero =>
        simp [BitVec.carry_zero]
      | succ n =>
        simp only [hci (n + 1) (by omega), Bool.xor_false]
        have h1 : decide (n + 1 < 64) = true := by simp; omega
        simp only [h1, Bool.true_and, Nat.add_sub_cancel,
          show (!decide (n + 1 < 1)) = true from by simp]
        rw [hb n (by omega), Bool.xor_assoc]
    rw [hsum, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool]
    have : (ci.getLsbD 0).toNat % 2 ^ 64 = (ci.getLsbD 0).toNat := by
      cases ci.getLsbD 0 <;> simp
    rw [this]
    omega

theorem carryRow_spec {a b cin : SlabLin} {c : Nat} {w : Nat → BitVec 64}
    (hci : ∀ i, 0 < i → (cin.eval w).getLsbD i = false) (h : (carryRow a b cin c).Sat w) :
    (w c >>> 63).toNat =
        (if 2 ^ 64 ≤ (a.eval w).toNat + (b.eval w).toNat + ((cin.eval w).getLsbD 0).toNat
          then 1 else 0) ∧
    (a.eval w ^^^ b.eval w ^^^ ((w c <<< 1) ^^^ cin.eval w)).toNat =
      ((a.eval w).toNat + (b.eval w).toNat + ((cin.eval w).getLsbD 0).toNat) % 2 ^ 64 := by
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1] at h
  exact carry_spec hci h

theorem zero_bits : ∀ i, 0 < i → (0#64).getLsbD i = false := by
  intro i _
  simp

theorem one_bits : ∀ i, 0 < i → (1#64).getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD_ofNat]
  have : (1 : Nat).testBit i = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    simp [this]
  simp [this]

/-- `x < y` from the carry out of `x + ¬y + 1`. -/
theorem lt_iff_no_carry {X Y c : BitVec 64}
    (hc : (c >>> 63).toNat = (if 2 ^ 64 ≤ X.toNat + (~~~Y).toNat + 1 then 1 else 0)) :
    (c >>> 63).toNat = 0 ↔ X.toNat < Y.toNat := by
  rw [hc, BitVec.toNat_not]
  have := X.isLt; have := Y.isLt
  by_cases h : 2 ^ 64 ≤ X.toNat + (2 ^ 64 - 1 - Y.toNat) + 1 <;> simp [h] <;> omega

/-- The row `(w c >>> 63) ⊕ v = 0`, gated. -/
def topBitRow (g : Gate) (c : Nat) (v : BitVec 64) : SlabAndRow :=
  gatedRow g ((sr63 c).xor (SlabLin.const v))

theorem topBitRow_sound {g : Gate} {c : Nat} {v : BitVec 64} {w : Nat → BitVec 64}
    (h : (topBitRow g c v).Sat w) (hg : g.Active w) : w c >>> 63 = v := by
  have := eq_of_xor_lin_zero (gatedRow_sound h hg)
  rw [eval_sr63, eval_const] at this
  exact this

/-! ## Atoms -/

inductive Atom where
  | eq (a b : Op)
  | ne (a b : Op)
  | lt (a b : Op)
  | le (a b : Op)
  /-- `a + b = c` over the naturals. -/
  | add (a b c : Op)
  /-- `a < 2^32`. -/
  | u32 (a : Op)
  /-- `a &&& b = c`. -/
  | andMask (a b c : Op)
  /-- `vals` is entry `addr` of lookup table `table`. -/
  | read (table : Nat) (addr : Op) (vals : List Op)
  deriving DecidableEq, Repr, Inhabited

/-- What an atom means for a witness trace. -/
def Atom.Holds (tables : List ShoutTableDecl) (w : Nat → BitVec 64) : Atom → Prop
  | .eq a b => a.val w = b.val w
  | .ne a b => a.val w ≠ b.val w
  | .lt a b => (a.val w).toNat < (b.val w).toNat
  | .le a b => (a.val w).toNat ≤ (b.val w).toNat
  | .add a b c => (a.val w).toNat + (b.val w).toNat = (c.val w).toNat
  | .u32 a => (a.val w).toNat < 2 ^ 32
  | .andMask a b c => a.val w &&& b.val w = c.val w
  | .read t addr vals => ∃ decl, tables[t]? = some decl ∧ vals.length = decl.tupleWords ∧
      (addr.val w).toNat < 2 ^ decl.addrBits ∧
      ∀ (j : Nat) (hj : j < vals.length), (vals[j]'hj).val w = decl.entryWord w (addr.val w).toNat j

/-- Temporary words used by an atom, gated or not. -/
def Atom.need (gated : Bool) : Atom → Nat
  | .eq _ _ => 0
  | .ne _ _ => 1
  | .lt _ _ => 1
  | .le _ _ => 1
  | .add _ _ _ => 1
  | .u32 _ => 0
  | .andMask _ _ _ => if gated then 1 else 0
  | .read _ _ vals => if gated then vals.length + 1 else 0

/-- Rows of one atom under gate `g`, with temporaries `e, e + 1, …`. -/
def Atom.compile (g : Gate) (e : Nat) : Atom → List SlabAndRow × List ShoutReadRow
  | .eq a b => ([gatedRow g (a.lin.xor b.lin)], [])
  | .ne a b =>
    ([carryRow (a.lin.xor b.lin) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero e,
      topBitRow g e 1#64], [])
  | .lt a b => ([carryRow a.lin b.lin.not (SlabLin.const 1#64) e, topBitRow g e 0#64], [])
  | .le a b => ([carryRow b.lin a.lin.not (SlabLin.const 1#64) e, topBitRow g e 1#64], [])
  | .add a b c =>
    ([carryRow a.lin b.lin SlabLin.zero e,
      gatedRow g (((a.lin.xor b.lin).xor ((sl1 e).xor SlabLin.zero)).xor c.lin),
      topBitRow g e 0#64], [])
  | .u32 a => ([gatedRow g a.hi32], [])
  | .andMask a b c =>
    match g with
    | .always => ([⟨a.lin, b.lin, c.lin⟩], [])
    | .sel _ => ([⟨a.lin, b.lin, SlabLin.word e⟩, gatedRow g ((SlabLin.word e).xor c.lin)], [])
  | .read t addr vals =>
    match g with
    | .always => ([], [⟨t, addr.lin, vals.map Op.lin⟩])
    | .sel _ =>
      (gatedRow g ((SlabLin.word e).xor addr.lin) ::
          vals.zipIdx.map (fun vj => gatedRow g ((SlabLin.word (e + 1 + vj.2)).xor vj.1.lin)),
        [⟨t, SlabLin.word e, (List.range vals.length).map (fun j => SlabLin.word (e + 1 + j))⟩])

theorem Atom.compile_sound (g : Gate) (e : Nat) (a : Atom) (tables : List ShoutTableDecl)
    (w : Nat → BitVec 64) (hr : ∀ r ∈ (a.compile g e).1, r.Sat w)
    (hs : ∀ rd ∈ (a.compile g e).2, rd.Sat tables w) (hg : g.Active w) : a.Holds tables w := by
  cases a with
  | eq x y =>
    simp only [Atom.compile, List.mem_singleton, forall_eq] at hr
    exact eq_of_xor_lin_zero (gatedRow_sound hr hg)
  | ne x y =>
    simp only [Atom.compile, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at hr
    have hc := carryRow_spec (by rw [eval_zero]; exact zero_bits) hr.1
    have hb := topBitRow_sound hr.2 hg
    simp only [Atom.Holds, Op.val]
    intro heq
    have hc1 := hc.1
    rw [hb, eval_xor, eval_const, eval_zero, heq, BitVec.xor_self] at hc1
    rw [show (1#64).toNat = 1 from rfl, show ((0#64).getLsbD 0).toNat = 0 from rfl,
      BitVec.toNat_zero, BitVec.toNat_allOnes] at hc1
    have : ¬ (2 ^ 64 ≤ 0 + (2 ^ 64 - 1) + 0) := by decide
    simp only [this, ↓reduceIte] at hc1
    exact absurd hc1 (by decide)
  | lt x y =>
    simp only [Atom.compile, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at hr
    have hc := carryRow_spec (by rw [eval_const]; exact one_bits) hr.1
    have hb := topBitRow_sound hr.2 hg
    rw [eval_const, eval_not, show ((1#64).getLsbD 0).toNat = 1 from rfl] at hc
    simp only [Atom.Holds, Op.val]
    exact (lt_iff_no_carry hc.1).1 (by rw [hb]; rfl)
  | le x y =>
    simp only [Atom.compile, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at hr
    have hc := carryRow_spec (by rw [eval_const]; exact one_bits) hr.1
    have hb := topBitRow_sound hr.2 hg
    rw [eval_const, eval_not, show ((1#64).getLsbD 0).toNat = 1 from rfl] at hc
    have hlt := lt_iff_no_carry hc.1
    rw [hb, show (1#64).toNat = 1 from rfl] at hlt
    simp only [Atom.Holds, Op.val]
    have : ¬ (y.lin.eval w).toNat < (x.lin.eval w).toNat := fun h => absurd (hlt.2 h) (by decide)
    omega
  | add x y z =>
    simp only [Atom.compile, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at hr
    obtain ⟨hcr, hsr, htr⟩ := hr
    have hc := carryRow_spec (by rw [eval_zero]; exact zero_bits) hcr
    have hb := topBitRow_sound htr hg
    have hsum := eq_of_xor_lin_zero (gatedRow_sound hsr hg)
    simp only [eval_xor, eval_sl1, eval_zero] at hsum
    rw [eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl, hsum, hb,
      show (0#64).toNat = 0 from rfl, Nat.add_zero] at hc
    obtain ⟨h1, h2⟩ := hc
    simp only [Atom.Holds, Op.val]
    have := (x.lin.eval w).isLt
    have := (y.lin.eval w).isLt
    by_cases hov : 2 ^ 64 ≤ (x.lin.eval w).toNat + (y.lin.eval w).toNat
    · simp only [hov, ↓reduceIte] at h1
      exact absurd h1 (by decide)
    · rw [h2, Nat.mod_eq_of_lt (by omega)]
  | u32 x =>
    simp only [Atom.compile, List.mem_singleton, forall_eq] at hr
    have h := gatedRow_sound hr hg
    rw [Op.eval_hi32] at h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero] at h'
    simp only [Atom.Holds]
    have hpos : 0 < 2 ^ 32 := Nat.two_pow_pos 32
    exact (Nat.div_eq_zero_iff_lt hpos).1 h'
  | andMask x y z =>
    simp only [Atom.Holds, Op.val]
    cases g with
    | always =>
      simp only [Atom.compile, List.mem_singleton, forall_eq] at hr
      exact BitVec.xor_eq_zero_iff.1 hr
    | sel s =>
      simp only [Atom.compile, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq] at hr
      have h1 : x.lin.eval w &&& y.lin.eval w = (SlabLin.word e).eval w :=
        BitVec.xor_eq_zero_iff.1 hr.1
      rw [h1]
      exact eq_of_xor_lin_zero (gatedRow_sound hr.2 hg)
  | read t addr vals =>
    cases g with
    | always =>
      simp only [Atom.compile, List.mem_singleton, forall_eq] at hs
      obtain ⟨decl, hd, hl, hb, hv⟩ := hs
      rw [List.length_map] at hl
      refine ⟨decl, hd, hl, hb, fun j hj => ?_⟩
      have := hv j (by rw [List.length_map]; exact hj)
      rw [List.getElem_map] at this
      exact this
    | sel s =>
      simp only [Atom.compile, List.mem_cons, forall_eq_or_imp] at hr
      simp only [Atom.compile, List.mem_singleton, forall_eq] at hs
      have hA : w e = addr.val w := by
        have := eq_of_xor_lin_zero (gatedRow_sound hr.1 hg)
        rw [eval_word] at this
        exact this
      have hV : ∀ (j : Nat) (hj : j < vals.length), w (e + 1 + j) = (vals[j]'hj).val w := by
        intro j hj
        have hmem : gatedRow (.sel s) ((SlabLin.word (e + 1 + j)).xor (vals[j]'hj).lin) ∈
            vals.zipIdx.map (fun vj => gatedRow (.sel s)
              ((SlabLin.word (e + 1 + vj.2)).xor vj.1.lin)) :=
          List.mem_map.2 ⟨(vals[j]'hj, j),
            List.mem_iff_getElem?.2 ⟨j, by simp [hj]⟩, rfl⟩
        have := eq_of_xor_lin_zero (gatedRow_sound (hr.2 _ hmem) hg)
        rw [eval_word] at this
        exact this
      obtain ⟨decl, hd, hl, hb, hv⟩ := hs
      rw [List.length_map, List.length_range] at hl
      rw [eval_word, hA] at hb
      refine ⟨decl, hd, hl, hb, fun j hj => ?_⟩
      have := hv j (by rw [List.length_map, List.length_range]; exact hj)
      rw [List.getElem_map, List.getElem_range, eval_word, eval_word, hA] at this
      rw [← hV j hj]
      exact this

/-! ## Lists of atoms -/

/-- Compile atoms one after another under one gate; temporaries start at `e`. -/
def compileAtoms (g : Gate) : List Atom → Nat → List SlabAndRow × List ShoutReadRow
  | [], _ => ([], [])
  | a :: as, e =>
    let p := a.compile g e
    let q := compileAtoms g as (e + a.need g.gated)
    (p.1 ++ q.1, p.2 ++ q.2)

def atomsNeed (gated : Bool) (as : List Atom) : Nat := (as.map (Atom.need gated)).sum

theorem compileAtoms_sound (tables : List ShoutTableDecl) (w : Nat → BitVec 64) (g : Gate)
    (hg : g.Active w) :
    ∀ (as : List Atom) (e : Nat), (∀ r ∈ (compileAtoms g as e).1, r.Sat w) →
      (∀ rd ∈ (compileAtoms g as e).2, rd.Sat tables w) → ∀ a ∈ as, a.Holds tables w
  | [], _, _, _ => by simp
  | a :: as, e, hr, hs => by
    simp only [compileAtoms, List.mem_append] at hr hs
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact Atom.compile_sound g e a' tables w (fun r h => hr r (Or.inl h))
        (fun r h => hs r (Or.inl h)) hg
    · exact compileAtoms_sound tables w g hg as _ (fun r h => hr r (Or.inr h))
        (fun r h => hs r (Or.inr h)) a' ha'

/-- Kind `i` is gated by selector word `s + i`; its temporaries follow those of kind `i - 1`. -/
def compileKinds : List (List Atom) → Nat → Nat → List SlabAndRow × List ShoutReadRow
  | [], _, _ => ([], [])
  | as :: ks, s, t =>
    let p := compileAtoms (.sel s) as t
    let q := compileKinds ks (s + 1) (t + atomsNeed true as)
    (p.1 ++ q.1, p.2 ++ q.2)

theorem compileKinds_sound (tables : List ShoutTableDecl) (w : Nat → BitVec 64) :
    ∀ (ks : List (List Atom)) (s t : Nat), (∀ r ∈ (compileKinds ks s t).1, r.Sat w) →
      (∀ rd ∈ (compileKinds ks s t).2, rd.Sat tables w) →
      ∀ (i : Nat) (hi : i < ks.length), w (s + i) = BitVec.allOnes 64 →
        ∀ a ∈ ks[i], a.Holds tables w
  | [], _, _, _, _, i, hi, _ => absurd hi (by simp)
  | as :: ks, s, t, hr, hs, i, hi, hsel => by
    simp only [compileKinds, List.mem_append] at hr hs
    cases i with
    | zero =>
      exact compileAtoms_sound tables w (.sel s) hsel as t (fun r h => hr r (Or.inl h))
        (fun r h => hs r (Or.inl h))
    | succ i =>
      exact compileKinds_sound tables w ks (s + 1) _ (fun r h => hr r (Or.inr h))
        (fun r h => hs r (Or.inr h)) i (by simpa using hi)
        (by rw [show s + 1 + i = s + (i + 1) by omega]; exact hsel)

/-! ## Selectors -/

/-- `s = s >>>ₛ 63`, i.e. `s ∈ {0, 2^64-1}`. -/
def boolRow (i : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word i) (SlabLin.shift i (.sar 63))

theorem boolRow_sound (i : Nat) (w : Nat → BitVec 64) (h : (boolRow i).Sat w) :
    w i = 0#64 ∨ w i = BitVec.allOnes 64 := by
  rw [boolRow, eqLin_sat_iff, eval_word, eval_shift] at h
  have hs : (SlabShiftOp.sar 63).eval (w i) = (w i).sshiftRight 63 := rfl
  rw [hs] at h
  generalize w i = s at h ⊢
  have hbit : ∀ j, j < 64 → s.getLsbD j = s.msb := by
    intro j hj
    have := congrArg (fun x => x.getLsbD j) h
    simp only [BitVec.getLsbD_sshiftRight] at this
    rw [this]
    by_cases hj0 : j = 0
    · subst hj0; simp [BitVec.msb_eq_getLsbD_last]
    · have : ¬ (63 + j < 64) := by omega
      simp [this, show ¬ (64 ≤ j) by omega]
  cases hm : s.msb
  · left
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [hbit j hj, hm]; simp
  · right
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [hbit j hj, hm, BitVec.getLsbD_allOnes]; simp [hj]

/-- XOR of the selector words. -/
def selSum (sels : List Nat) : SlabLin := ⟨0#64, sels.map (fun i => (i, SlabShiftOp.id))⟩

/-- The selector words XOR to `2^64-1`. -/
def oneRow (sels : List Nat) : SlabAndRow :=
  SlabAndRow.eqLin (selSum sels) (SlabLin.const (BitVec.allOnes 64))

theorem selSum_zero (w : Nat → BitVec 64) :
    ∀ (sels : List Nat), (∀ i ∈ sels, w i = 0#64) → (selSum sels).eval w = 0#64
  | [], _ => rfl
  | i :: sels, h => by
    have ih := selSum_zero w sels (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i List.mem_cons_self
    rw [eval_eq] at ih ⊢
    simp only [selSum, List.map_cons, termsXor_cons] at ih ⊢
    rw [eval_id, hi, BitVec.zero_xor]
    exact ih

theorem oneRow_sound (sels : List Nat) (w : Nat → BitVec 64) (h : (oneRow sels).Sat w)
    (hb : ∀ i ∈ sels, w i = 0#64 ∨ w i = BitVec.allOnes 64) :
    ∃ i ∈ sels, w i = BitVec.allOnes 64 := by
  apply Classical.byContradiction
  intro hne
  have hz : ∀ i ∈ sels, w i = 0#64 := by
    intro i hi
    rcases hb i hi with h0 | h1
    · exact h0
    · exact absurd ⟨i, hi, h1⟩ hne
  rw [oneRow, eqLin_sat_iff, selSum_zero w sels hz, eval_const] at h
  exact absurd h (by decide)

/-! ## Rows -/

/-- One row of a row program: common atoms, and alternative kinds of which one must hold. -/
structure MuxRow where
  common : List Atom
  kinds : List (List Atom)
  deriving Repr, Inhabited

def MuxRow.Holds (tables : List ShoutTableDecl) (w : Nat → BitVec 64) (r : MuxRow) : Prop :=
  (∀ a ∈ r.common, a.Holds tables w) ∧
    (r.kinds = [] ∨ ∃ as ∈ r.kinds, ∀ a ∈ as, a.Holds tables w)

/-- Temporaries of all kinds. -/
def MuxRow.kindNeed (r : MuxRow) : Nat := (r.kinds.map (atomsNeed true)).sum

/-- Auxiliary words of one row: selectors, kind temporaries, common temporaries. -/
def MuxRow.width (r : MuxRow) : Nat :=
  r.kinds.length + r.kindNeed + atomsNeed false r.common

def MuxRow.sels (r : MuxRow) (e : Nat) : List Nat := (List.range r.kinds.length).map (e + ·)

/-- Rows of one `MuxRow` with auxiliary words starting at `e`. -/
def MuxRow.compile (r : MuxRow) (e : Nat) : List SlabAndRow × List ShoutReadRow :=
  let K := r.kinds.length
  let selRows := if K = 0 then [] else (r.sels e).map boolRow ++ [oneRow (r.sels e)]
  let ks := compileKinds r.kinds e (e + K)
  let cm := compileAtoms .always r.common (e + K + r.kindNeed)
  (selRows ++ ks.1 ++ cm.1, ks.2 ++ cm.2)

theorem MuxRow.compile_sound (r : MuxRow) (e : Nat) (tables : List ShoutTableDecl)
    (w : Nat → BitVec 64) (hr : ∀ x ∈ (r.compile e).1, x.Sat w)
    (hs : ∀ rd ∈ (r.compile e).2, rd.Sat tables w) : r.Holds tables w := by
  simp only [MuxRow.compile, List.mem_append] at hr hs
  refine ⟨compileAtoms_sound tables w .always trivial r.common _
    (fun x h => hr x (Or.inr h)) (fun x h => hs x (Or.inr h)), ?_⟩
  by_cases hK : r.kinds = []
  · exact Or.inl hK
  · right
    have hK' : r.kinds.length ≠ 0 := fun h => hK (List.length_eq_zero_iff.1 h)
    have hsel : ∀ x ∈ (r.sels e).map boolRow ++ [oneRow (r.sels e)], x.Sat w := by
      intro x hx
      apply hr x
      left; left
      simp only [hK', ↓reduceIte]
      exact hx
    simp only [List.mem_append, List.mem_singleton] at hsel
    have hbool : ∀ i ∈ r.sels e, w i = 0#64 ∨ w i = BitVec.allOnes 64 :=
      fun i hi => boolRow_sound i w (hsel _ (Or.inl (List.mem_map.2 ⟨i, hi, rfl⟩)))
    obtain ⟨si, hsi, hone⟩ := oneRow_sound _ w (hsel _ (Or.inr rfl)) hbool
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hsi
    have hi' : i < r.kinds.length := List.mem_range.1 hi
    exact ⟨r.kinds[i], List.getElem_mem hi',
      compileKinds_sound tables w r.kinds e _ (fun x h => hr x (Or.inl (Or.inr h)))
        (fun x h => hs x (Or.inl h)) i hi' hone⟩

/-! ## Row programs -/

/-- A row program over `baseWords` primary witness words. -/
structure RowProg where
  baseWords : Nat
  pubIoWords : List Nat
  tables : List ShoutTableDecl
  rows : List MuxRow
  deriving Repr, Inhabited

/-- Rows laid out one after another; row `k`'s auxiliary words follow row `k - 1`'s. -/
def compileRows : List MuxRow → Nat → List SlabAndRow × List ShoutReadRow
  | [], _ => ([], [])
  | r :: rs, e =>
    let p := r.compile e
    let q := compileRows rs (e + r.width)
    (p.1 ++ q.1, p.2 ++ q.2)

theorem compileRows_sound (tables : List ShoutTableDecl) (w : Nat → BitVec 64) :
    ∀ (rs : List MuxRow) (e : Nat), (∀ x ∈ (compileRows rs e).1, x.Sat w) →
      (∀ rd ∈ (compileRows rs e).2, rd.Sat tables w) → ∀ r ∈ rs, r.Holds tables w
  | [], _, _, _ => by simp
  | r :: rs, e, hr, hs => by
    simp only [compileRows, List.mem_append] at hr hs
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact MuxRow.compile_sound r' e tables w (fun x h => hr x (Or.inl h))
        (fun x h => hs x (Or.inl h))
    · exact compileRows_sound tables w rs _ (fun x h => hr x (Or.inr h))
        (fun x h => hs x (Or.inr h)) r' hr'

/-- The circuit of a row program: auxiliary words follow the `baseWords` primary words. -/
def compileRowProg (P : RowProg) : SlabCircuit :=
  let p := compileRows P.rows P.baseWords
  { numWords := P.baseWords + (P.rows.map MuxRow.width).sum
    pubIoWords := P.pubIoWords
    andRows := p.1
    mulRows := []
    shoutTables := P.tables
    shoutReads := p.2 }

/-- A compiled row program has no integer-multiplication rows. -/
theorem compileRowProg_mulRows (P : RowProg) : (compileRowProg P).mulRows = [] := rfl

/-- **Soundness of the row-program compiler.** A trace satisfying the compiled circuit matches the
public statement and satisfies every row of the program. -/
theorem compileRowProg_sound {P : RowProg} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (compileRowProg P).Sat pubIo w) :
    pubIo = P.pubIoWords.map w ∧ ∀ r ∈ P.rows, r.Holds P.tables w := by
  obtain ⟨hio, hand, _, hrd⟩ := (sat_iff_pubIo _ pubIo w).1 h
  exact ⟨hio, compileRows_sound P.tables w P.rows P.baseWords hand hrd⟩

/-! ## `SlabM` — Auto-Offset Certified Monadic `SlabCircuit` Builder

Compositional, zero-magic-offset monadic circuit builder over `SlabCircuit`. Tracks sequential
`nextWord`, `pubIoRev`, the AND rows `rowsRev` and the 64×64-bit multiplication rows
`mulRowsRev` (`emitMulRow`, the circuit's `mulRows`), exposing typed wire handles (`WWord`,
`WVec n`), monotonic row-satisfaction transport (`sat_mono`), and step-by-step soundness
combinators (`SlabSound`, `SlabSoundPub`, `SlabM.run_sound`, `foldRangeM_sound`). A state's
rows hold (`SlabSt.RowsSat`) when its AND rows and its multiplication rows all hold. -/

/-- Incremental builder state of a `SlabM` circuit. -/
structure SlabSt where
  nextWord : Nat := 0
  pubIoRev : List Nat := []
  rowsRev  : List SlabAndRow := []
  mulRowsRev : List SlabMul64Row := []
  deriving DecidableEq, Repr, Inhabited

def SlabSt.empty : SlabSt := {}

/-- Finalize a `SlabSt` into a `SlabCircuit` with chronological `pubIoWords`, `andRows` and
`mulRows`. -/
def SlabSt.toCircuit (s : SlabSt) : SlabCircuit where
  numWords   := s.nextWord
  pubIoWords := s.pubIoRev.reverse
  andRows    := s.rowsRev.reverse
  mulRows    := s.mulRowsRev.reverse

/-- All accumulated AND rows and multiplication rows in `s` hold under witness trace `w`. -/
def SlabSt.RowsSat (w : Nat → BitVec 64) (s : SlabSt) : Prop :=
  (∀ r ∈ s.rowsRev, r.Sat w) ∧ ∀ r ∈ s.mulRowsRev, r.Sat w

/-- Monotonic state extension: `s₂` preserves all allocated word indices, public I/O prefix,
and constraint rows of `s₁`. -/
structure SlabSt.Extends (s₁ s₂ : SlabSt) : Prop where
  next_le : s₁.nextWord ≤ s₂.nextWord
  rows_sub : ∀ r ∈ s₁.rowsRev, r ∈ s₂.rowsRev
  pub_ext : ∃ extra, s₂.pubIoRev.reverse = s₁.pubIoRev.reverse ++ extra
  muls_sub : ∀ r ∈ s₁.mulRowsRev, r ∈ s₂.mulRowsRev

theorem SlabSt.Extends.refl (s : SlabSt) : s.Extends s :=
  ⟨Nat.le_refl _, fun _ h => h, ⟨[], by simp⟩, fun _ h => h⟩

theorem SlabSt.Extends.trans {s₁ s₂ s₃ : SlabSt}
    (h₁₂ : s₁.Extends s₂) (h₂₃ : s₂.Extends s₃) : s₁.Extends s₃ := by
  obtain ⟨e₁, hp₁⟩ := h₁₂.pub_ext
  obtain ⟨e₂, hp₂⟩ := h₂₃.pub_ext
  exact ⟨Nat.le_trans h₁₂.next_le h₂₃.next_le,
    fun r hr => h₂₃.rows_sub r (h₁₂.rows_sub r hr),
    ⟨e₁ ++ e₂, by rw [hp₂, hp₁, List.append_assoc]⟩,
    fun r hr => h₂₃.muls_sub r (h₁₂.muls_sub r hr)⟩

/-- **Monotonic satisfaction transport (`sat_mono`):** any constraint row satisfied in `s₂`
was already satisfied on every earlier state `s₁` that `s₂` extends. -/
theorem sat_mono {w : Nat → BitVec 64} {s₁ s₂ : SlabSt}
    (hext : s₁.Extends s₂) (hsat : s₂.RowsSat w) : s₁.RowsSat w :=
  ⟨fun r hr => hsat.1 r (hext.rows_sub r hr), fun r hr => hsat.2 r (hext.muls_sub r hr)⟩

theorem toCircuit_rows_iff (w : Nat → BitVec 64) (s : SlabSt) :
    ((∀ r ∈ s.toCircuit.allAndRows, r.Sat w) ∧ ∀ r ∈ s.toCircuit.mulRows, r.Sat w) ↔
      s.RowsSat w := by
  simp only [SlabSt.toCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
    SlabSt.RowsSat, List.mem_reverse]

/-! ### Typed Wire Handles (`WWord`, `WVec n`) -/

/-- Typed handle to one 64-bit witness word in a `SlabCircuit`. -/
structure WWord where
  idx : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Value of wire `x` under witness trace `w`. -/
def WWord.val (x : WWord) (w : Nat → BitVec 64) : BitVec 64 := w x.idx

/-- `x` as a `GF(2)`-linear form. -/
def WWord.lin (x : WWord) : SlabLin := SlabLin.word x.idx

/-- `x` shifted/rotated by `op` as a `GF(2)`-linear form. -/
def WWord.shift (x : WWord) (op : SlabShiftOp) : SlabLin := SlabLin.shift x.idx op

@[simp] theorem WWord.eval_lin (x : WWord) (w : Nat → BitVec 64) :
    x.lin.eval w = x.val w := eval_word w x.idx

@[simp] theorem WWord.eval_shift (x : WWord) (op : SlabShiftOp) (w : Nat → BitVec 64) :
    (x.shift op).eval w = op.eval (x.val w) := SlabGadgets.eval_shift w x.idx op

/-- Length-indexed vector of `n` 64-bit wire handles. -/
structure WVec (n : Nat) where
  words : List WWord
  len_eq : words.length = n
  deriving DecidableEq, Repr

/-- Underlying word indices of `v`. -/
def WVec.indices {n : Nat} (v : WVec n) : List Nat :=
  v.words.map WWord.idx

/-- Evaluate all `n` wires of `v` under witness trace `w`. -/
def WVec.vals {n : Nat} (v : WVec n) (w : Nat → BitVec 64) : List (BitVec 64) :=
  v.words.map (fun x => x.val w)

@[simp] theorem WVec.vals_length {n : Nat} (v : WVec n) (w : Nat → BitVec 64) :
    (v.vals w).length = n := by
  simp [WVec.vals, v.len_eq]

@[simp] theorem WVec.indices_length {n : Nat} (v : WVec n) :
    v.indices.length = n := by
  simp [WVec.indices, v.len_eq]

@[simp] theorem WVec.map_indices {n : Nat} (v : WVec n) (w : Nat → BitVec 64) :
    v.indices.map w = v.vals w := by
  simp [WVec.indices, WVec.vals, List.map_map, Function.comp_def, WWord.val]

def WVec.nil : WVec 0 := ⟨[], rfl⟩

def WVec.ofSingle (x : WWord) : WVec 1 := ⟨[x], rfl⟩

def WVec.cons {n : Nat} (x : WWord) (v : WVec n) : WVec (n + 1) :=
  ⟨x :: v.words, by simp [v.len_eq]⟩

def WVec.append {m n : Nat} (u : WVec m) (v : WVec n) : WVec (m + n) :=
  ⟨u.words ++ v.words, by simp [u.len_eq, v.len_eq]⟩

infixr:65 " ++w " => WVec.append

@[simp] theorem WVec.vals_nil (w : Nat → BitVec 64) :
    WVec.nil.vals w = [] := rfl

@[simp] theorem WVec.vals_ofSingle (x : WWord) (w : Nat → BitVec 64) :
    (WVec.ofSingle x).vals w = [x.val w] := rfl

@[simp] theorem WVec.vals_cons {n : Nat} (x : WWord) (v : WVec n) (w : Nat → BitVec 64) :
    (WVec.cons x v).vals w = x.val w :: v.vals w := rfl

@[simp] theorem WVec.vals_append {m n : Nat} (u : WVec m) (v : WVec n) (w : Nat → BitVec 64) :
    (u ++w v).vals w = u.vals w ++ v.vals w := by
  simp [WVec.append, WVec.vals]

/-- Sequential `WWord` range `[base, base + 1, ..., base + n - 1]`. -/
def allocRangeWords (base : Nat) : (n : Nat) → List WWord
  | 0 => []
  | n + 1 => ⟨base⟩ :: allocRangeWords (base + 1) n

theorem allocRangeWords_length (base n : Nat) : (allocRangeWords base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [allocRangeWords, ih]

theorem allocRangeWords_getElem (base : Nat) :
    ∀ (n k : Nat) (hk : k < (allocRangeWords base n).length),
      (allocRangeWords base n)[k]'hk = ⟨base + k⟩
  | 0, _, hk => nomatch hk
  | n + 1, 0, _ => by simp [allocRangeWords]
  | n + 1, k + 1, hk => by
    simp only [allocRangeWords, List.getElem_cons_succ]
    rw [allocRangeWords_getElem (base + 1) n k (by simpa [allocRangeWords] using hk)]
    congr 1
    omega

/-! ### `SlabM` Intrinsically Monotonic Monad & Soundness Combinators -/

/-- Intrinsically monotonic circuit-building state monad over `SlabSt`.
Every `SlabM` action carries a proof-irrelevant `Prop` witness `lawful` guaranteeing that
`nextWord`, `rowsRev`, and `pubIoRev` only grow monotonically (`SlabSt.Extends`). -/
structure SlabM (α : Type) where
  run    : SlabSt → α × SlabSt
  lawful : ∀ (s : SlabSt), s.Extends (run s).2

namespace SlabM

@[inline] def pure {α : Type} (a : α) : SlabM α :=
  ⟨fun s => (a, s), fun s => SlabSt.Extends.refl s⟩

@[inline] def bind {α β : Type} (m : SlabM α) (k : α → SlabM β) : SlabM β :=
  ⟨fun s =>
    let r := m.run s
    (k r.1).run r.2,
   fun s => SlabSt.Extends.trans (m.lawful s) ((k (m.run s).1).lawful (m.run s).2)⟩

instance : Monad SlabM where
  pure := SlabM.pure
  bind := SlabM.bind

@[simp] theorem run_pure {α : Type} (a : α) (s : SlabSt) :
    (Pure.pure a : SlabM α).run s = (a, s) := rfl

@[simp] theorem run_bind {α β : Type} (m : SlabM α) (k : α → SlabM β) (s : SlabSt) :
    (m >>= k).run s = (k (m.run s).1).run (m.run s).2 := rfl

@[simp] theorem run_map {α β : Type} (f : α → β) (m : SlabM α) (s : SlabSt) :
    (f <$> m).run s = (f (m.run s).1, (m.run s).2) := rfl

@[simp] theorem run_seqRight {α β : Type} (m : SlabM α) (n : SlabM β) (s : SlabSt) :
    (m *> n).run s = n.run (m.run s).2 := rfl

instance : LawfulMonad SlabM := LawfulMonad.mk'
  (id_map := fun _ => by cases ‹_›; rfl)
  (pure_bind := fun _ _ => by dsimp only [Bind.bind, Pure.pure, SlabM.bind, SlabM.pure])
  (bind_assoc := fun _ _ _ => by dsimp only [Bind.bind, SlabM.bind])

/-- Build the `SlabCircuit` emitted by `m` starting from `SlabSt.empty`. -/
def build {α : Type} (m : SlabM α) : SlabCircuit :=
  (m.run SlabSt.empty).2.toCircuit

/-- Build both the returned handle value and the `SlabCircuit` starting from `SlabSt.empty`. -/
def buildWith {α : Type} (m : SlabM α) : α × SlabCircuit :=
  let r := m.run SlabSt.empty
  (r.1, r.2.toCircuit)

end SlabM

/-- Soundness specification for a `SlabM α` builder under witness trace `w`:
from any starting state `s`, if all rows in the resulting state hold on `w`, then `P (m.run s).1` holds. -/
structure SlabSound (w : Nat → BitVec 64) {α : Type} (m : SlabM α) (P : α → Prop) : Prop where
  hold : ∀ (s : SlabSt), (m.run s).2.RowsSat w → P (m.run s).1

/-- Soundness + public-I/O specification for a `SlabM α` builder under witness trace `w`:
tracks the exact public word values `pubFn a` appended to `pubIoWords.map w`. -/
structure SlabSoundPub (w : Nat → BitVec 64) {α : Type} (m : SlabM α)
    (pubFn : α → List (BitVec 64)) (P : α → Prop) : Prop where
  pub_map : ∀ (s : SlabSt), ((m.run s).2.pubIoRev.reverse).map w =
    (s.pubIoRev.reverse).map w ++ pubFn (m.run s).1
  sound   : SlabSound w m P

theorem SlabSound.pure (w : Nat → BitVec 64) {α : Type} (a : α) {P : α → Prop} (hP : P a) :
    SlabSound w (Pure.pure a : SlabM α) P :=
  ⟨fun _ _ => hP⟩

theorem SlabSound.weaken {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P Q : α → Prop}
    (hm : SlabSound w m P) (himp : ∀ a, P a → Q a) : SlabSound w m Q :=
  ⟨fun s hsat => himp _ (hm.hold s hsat)⟩

/-- **Compositional Monadic Step Lemma (`SlabSound.step`).**
Given `hm : SlabSound w m P` and any continuation `k : α → SlabM β`, row satisfaction at the end of
`m >>= k` automatically transports back to `m.run s` via `sat_mono ((k a).lawful _)` to supply `P a`
to `hk` — in `O(1)` with zero word-offset arithmetic and zero typeclass search! -/
theorem SlabSound.step {w : Nat → BitVec 64} {α β : Type}
    {m : SlabM α} {k : α → SlabM β} {P : α → Prop} {Goal : β → Prop}
    (hm : SlabSound w m P)
    (hk : ∀ a, P a → SlabSound w (k a) Goal) :
    SlabSound w (m >>= k) Goal := ⟨by
  intro s hsat
  simp only [SlabM.run_bind] at hsat ⊢
  have hs₁ : (m.run s).2.RowsSat w := sat_mono ((k (m.run s).1).lawful (m.run s).2) hsat
  exact (hk (m.run s).1 (hm.hold s hs₁)).hold (m.run s).2 hsat⟩

theorem SlabSound.seq {w : Nat → BitVec 64} {α β : Type}
    {m : SlabM α} {n : SlabM β} {P : α → Prop} {Goal : β → Prop}
    (hm : SlabSound w m P)
    (hn : (∃ a, P a) → SlabSound w n Goal) :
    SlabSound w (m *> n) Goal := ⟨by
  intro s hsat
  simp only [SlabM.run_seqRight] at hsat ⊢
  have hs₁ : (m.run s).2.RowsSat w := sat_mono (n.lawful (m.run s).2) hsat
  exact (hn ⟨(m.run s).1, hm.hold s hs₁⟩).hold (m.run s).2 hsat⟩

theorem SlabSoundPub.pure (w : Nat → BitVec 64) {α : Type} (a : α)
    {pubFn : α → List (BitVec 64)} {P : α → Prop}
    (hpub : pubFn a = []) (hP : P a) :
    SlabSoundPub w (Pure.pure a : SlabM α) pubFn P :=
  ⟨fun s => by simp [hpub], ⟨fun _ _ => hP⟩⟩

theorem SlabSoundPub.step_pub {w : Nat → BitVec 64} {α β : Type}
    {m : SlabM α} {k : α → SlabM β}
    {pub₁ : α → List (BitVec 64)} {pub₂ : α → β → List (BitVec 64)}
    {pubTotal : β → List (BitVec 64)}
    {P : α → Prop} {Goal : β → Prop}
    (hm : SlabSoundPub w m pub₁ P)
    (hk_pub : ∀ a s, (((k a).run s).2.pubIoRev.reverse).map w =
      (s.pubIoRev.reverse).map w ++ pub₂ a ((k a).run s).1)
    (hjoin : ∀ a s, pub₁ a ++ pub₂ a ((k a).run s).1 = pubTotal ((k a).run s).1)
    (hk : ∀ a, P a → SlabSound w (k a) Goal) :
    SlabSoundPub w (m >>= k) pubTotal Goal where
  pub_map s := by
    simp only [SlabM.run_bind]
    rw [hk_pub (m.run s).1 (m.run s).2, hm.pub_map s, List.append_assoc, hjoin]
  sound := hm.sound.step hk

theorem SlabSoundPub.then_priv {w : Nat → BitVec 64} {α β : Type}
    {m : SlabM α} {k : α → SlabM β}
    {pub₁ : α → List (BitVec 64)} {pubTotal : β → List (BitVec 64)}
    {P : α → Prop} {Goal : β → Prop}
    (hm : SlabSoundPub w m pub₁ P)
    (hnopub : ∀ a s, ((k a).run s).2.pubIoRev = s.pubIoRev)
    (hjoin : ∀ a s, pub₁ a = pubTotal ((k a).run s).1)
    (hk : ∀ a, P a → SlabSound w (k a) Goal) :
    SlabSoundPub w (m >>= k) pubTotal Goal where
  pub_map s := by
    simp only [SlabM.run_bind, hnopub (m.run s).1 (m.run s).2]
    rw [hm.pub_map s, hjoin]
  sound := hm.sound.step hk

/-- **Top-Level `SlabM` Circuit Soundness Bridge (`SlabM.run_sound`).**
Any witness trace `w` satisfying `(SlabM.build m).Sat pubIo w` satisfies `pubIo = pubFn a` and `P a`
for the circuit's returned handle `a = (m.run SlabSt.empty).1`. -/
theorem SlabM.run_sound {w : Nat → BitVec 64} {α : Type} {m : SlabM α}
    {pubFn : α → List (BitVec 64)} {P : α → Prop}
    (hspec : SlabSoundPub w m pubFn P)
    {pubIo : List (BitVec 64)}
    (hsat : (SlabM.build m).Sat pubIo w) :
    let a := (m.run SlabSt.empty).1
    pubIo = pubFn a ∧ P a := by
  obtain ⟨hio, hand, hmul, _⟩ := (sat_iff_pubIo (SlabM.build m) pubIo w).1 hsat
  have hrows : (m.run SlabSt.empty).2.RowsSat w := (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  have hpub := hspec.pub_map SlabSt.empty
  simp only [SlabSt.empty, List.reverse_nil, List.map_nil, List.nil_append] at hpub
  refine ⟨?_, hspec.sound.hold SlabSt.empty hrows⟩
  rw [hio]
  exact hpub

/-! ### Wire Allocation & Assertion Combinators -/

/-- Allocate one public I/O 64-bit wire. -/
def allocPubWord : SlabM WWord :=
  ⟨fun s =>
    let x : WWord := ⟨s.nextWord⟩
    (x, { s with nextWord := s.nextWord + 1, pubIoRev := x.idx :: s.pubIoRev }),
   fun s => ⟨by simp, fun _ h => h, ⟨[s.nextWord], by simp⟩, fun _ h => h⟩⟩

theorem allocPubWord_sound (w : Nat → BitVec 64) :
    SlabSound w allocPubWord (fun _ => True) := ⟨fun _ _ => trivial⟩

theorem allocPubWord_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocPubWord (fun x => [x.val w]) (fun _ => True) where
  pub_map s := by simp [allocPubWord, WWord.val]
  sound := allocPubWord_sound w

/-- Allocate a vector of `n` consecutive public I/O 64-bit wires. -/
def allocPubVec (n : Nat) : SlabM (WVec n) :=
  ⟨fun s =>
    let v : WVec n := ⟨allocRangeWords s.nextWord n, allocRangeWords_length s.nextWord n⟩
    (v, { s with nextWord := s.nextWord + n, pubIoRev := v.indices.reverse ++ s.pubIoRev }),
   fun s => ⟨by simp, fun _ h => h,
     ⟨(allocRangeWords s.nextWord n).map WWord.idx, by simp [WVec.indices]⟩, fun _ h => h⟩⟩

theorem allocPubVec_sound (w : Nat → BitVec 64) (n : Nat) :
    SlabSound w (allocPubVec n) (fun _ => True) := ⟨fun _ _ => trivial⟩

theorem allocPubVec_pubSound (w : Nat → BitVec 64) (n : Nat) :
    SlabSoundPub w (allocPubVec n) (fun v => v.vals w) (fun _ => True) where
  pub_map s := by simp [allocPubVec]
  sound := allocPubVec_sound w n

/-- Allocate one private witness 64-bit wire. -/
def allocPrivWord : SlabM WWord :=
  ⟨fun s => (⟨s.nextWord⟩, { s with nextWord := s.nextWord + 1 }),
   fun _ => ⟨by simp, fun _ h => h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem allocPrivWord_pubIoRev (s : SlabSt) :
    (allocPrivWord.run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocPrivWord_sound (w : Nat → BitVec 64) :
    SlabSound w allocPrivWord (fun _ => True) := ⟨fun _ _ => trivial⟩

/-- Allocate a vector of `n` consecutive private witness 64-bit wires. -/
def allocPrivVec (n : Nat) : SlabM (WVec n) :=
  ⟨fun s =>
    (⟨allocRangeWords s.nextWord n, allocRangeWords_length s.nextWord n⟩,
     { s with nextWord := s.nextWord + n }),
   fun _ => ⟨by simp, fun _ h => h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem allocPrivVec_pubIoRev (n : Nat) (s : SlabSt) :
    ((allocPrivVec n).run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocPrivVec_sound (w : Nat → BitVec 64) (n : Nat) :
    SlabSound w (allocPrivVec n) (fun _ => True) := ⟨fun _ _ => trivial⟩

/-- Emit a single `SlabAndRow` constraint. -/
def emitRow (r : SlabAndRow) : SlabM Unit :=
  ⟨fun s => ((), { s with rowsRev := r :: s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem emitRow_pubIoRev (r : SlabAndRow) (s : SlabSt) :
    ((emitRow r).run s).2.pubIoRev = s.pubIoRev := rfl

theorem emitRow_sound (w : Nat → BitVec 64) (r : SlabAndRow) :
    SlabSound w (emitRow r) (fun _ => r.Sat w) :=
  ⟨fun _ hsat => hsat.1 r List.mem_cons_self⟩

/-- Emit a list of `SlabAndRow` constraints in chronological order. -/
def emitRows (rs : List SlabAndRow) : SlabM Unit :=
  ⟨fun s => ((), { s with rowsRev := rs.reverse ++ s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem emitRows_pubIoRev (rs : List SlabAndRow) (s : SlabSt) :
    ((emitRows rs).run s).2.pubIoRev = s.pubIoRev := rfl

theorem emitRows_sound (w : Nat → BitVec 64) (rs : List SlabAndRow) :
    SlabSound w (emitRows rs) (fun _ => ∀ r ∈ rs, r.Sat w) :=
  ⟨fun _ hsat r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))⟩

/-- Emit one 64×64-bit multiplication row (`SlabCircuit.mulRows`). -/
def emitMulRow (r : SlabMul64Row) : SlabM Unit :=
  ⟨fun s => ((), { s with mulRowsRev := r :: s.mulRowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => h, ⟨[], by simp⟩, fun _ h => List.mem_cons_of_mem _ h⟩⟩

@[simp] theorem emitMulRow_pubIoRev (r : SlabMul64Row) (s : SlabSt) :
    ((emitMulRow r).run s).2.pubIoRev = s.pubIoRev := rfl

theorem emitMulRow_sound (w : Nat → BitVec 64) (r : SlabMul64Row) :
    SlabSound w (emitMulRow r) (fun _ => r.Sat w) :=
  ⟨fun _ hsat => hsat.2 r List.mem_cons_self⟩

/-- Constrain two wires to be equal: `a.val w = b.val w`. -/
def assertEqW (a b : WWord) : SlabM Unit :=
  emitRow (SlabAndRow.eqLin a.lin b.lin)

@[simp] theorem assertEqW_pubIoRev (a b : WWord) (s : SlabSt) :
    ((assertEqW a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertEqW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (assertEqW a b) (fun _ => a.val w = b.val w) := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  simpa [eqLin_sat_iff] using h

/-- Constrain wire `a` to equal constant `c`: `a.val w = c`. -/
def assertEqConstW (a : WWord) (c : BitVec 64) : SlabM Unit :=
  emitRow (SlabAndRow.eqLin a.lin (SlabLin.const c))

@[simp] theorem assertEqConstW_pubIoRev (a : WWord) (c : BitVec 64) (s : SlabSt) :
    ((assertEqConstW a c).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertEqConstW_sound (w : Nat → BitVec 64) (a : WWord) (c : BitVec 64) :
    SlabSound w (assertEqConstW a c) (fun _ => a.val w = c) := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  simpa [eqLin_sat_iff, eval_const] using h

private theorem list_eq_of_zip_sat (w : Nat → BitVec 64) :
    ∀ (xs ys : List WWord), xs.length = ys.length →
      (∀ r ∈ (xs.zip ys).map (fun p => SlabAndRow.eqLin p.1.lin p.2.lin), r.Sat w) →
      xs.map (fun x => x.val w) = ys.map (fun y => y.val w)
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => nomatch hlen
  | [], _ :: _, hlen, _ => nomatch hlen
  | x :: xs, y :: ys, hlen, hsat => by
    simp only [List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at hsat
    have hxy : x.val w = y.val w := by simpa [eqLin_sat_iff] using hsat.1
    have hrest := list_eq_of_zip_sat w xs ys (Nat.succ.inj hlen) hsat.2
    simp [hxy, hrest]

/-- Constrain two `n`-word vectors to be elementwise equal: `a.vals w = b.vals w`. -/
def assertEqVec {n : Nat} (a b : WVec n) : SlabM Unit :=
  emitRows ((a.words.zip b.words).map fun p => SlabAndRow.eqLin p.1.lin p.2.lin)

@[simp] theorem assertEqVec_pubIoRev {n : Nat} (a b : WVec n) (s : SlabSt) :
    ((assertEqVec a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertEqVec_sound (w : Nat → BitVec 64) {n : Nat} (a b : WVec n) :
    SlabSound w (assertEqVec a b) (fun _ => a.vals w = b.vals w) :=
  (emitRows_sound w _).weaken fun _ h =>
    list_eq_of_zip_sat w a.words b.words (a.len_eq.trans b.len_eq.symm) h

/-- Constrain every word of `a` to be `0#64`: `a.vals w = List.replicate n 0#64`. -/
def assertZeroVec {n : Nat} (a : WVec n) : SlabM Unit :=
  emitRows (a.words.map fun x => SlabAndRow.eqLin x.lin SlabLin.zero)

@[simp] theorem assertZeroVec_pubIoRev {n : Nat} (a : WVec n) (s : SlabSt) :
    ((assertZeroVec a).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem list_zero_of_map_sat (w : Nat → BitVec 64) :
    ∀ (xs : List WWord),
      (∀ r ∈ xs.map (fun x => SlabAndRow.eqLin x.lin SlabLin.zero), r.Sat w) →
      xs.map (fun x => x.val w) = List.replicate xs.length 0#64
  | [], _ => rfl
  | x :: xs, hsat => by
    simp only [List.map_cons, List.forall_mem_cons] at hsat
    have hx : x.val w = 0#64 := by simpa [eqLin_sat_iff, eval_zero] using hsat.1
    simp [hx, List.replicate_succ, list_zero_of_map_sat w xs hsat.2]

theorem assertZeroVec_sound (w : Nat → BitVec 64) {n : Nat} (a : WVec n) :
    SlabSound w (assertZeroVec a) (fun _ => a.vals w = List.replicate n 0#64) := by
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hz := list_zero_of_map_sat w a.words h
  simpa [WVec.vals, a.len_eq] using hz

/-- Constrain wire `m` to be a 64-bit boolean mask (`0#64` or `BitVec.allOnes 64`). -/
def assertBoolW (m : WWord) : SlabM Unit :=
  emitRow (boolRow m.idx)

@[simp] theorem assertBoolW_pubIoRev (m : WWord) (s : SlabSt) :
    ((assertBoolW m).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertBoolW_sound (w : Nat → BitVec 64) (m : WWord) :
    SlabSound w (assertBoolW m) (fun _ => m.val w = 0#64 ∨ m.val w = BitVec.allOnes 64) :=
  (emitRow_sound w _).weaken fun _ h => boolRow_sound m.idx w h

/-- Mask-gated word equality: when `mask.val w = BitVec.allOnes 64`, forces `a.val w = b.val w`. -/
def assertGatedEqW (mask a b : WWord) : SlabM Unit :=
  emitRow ⟨mask.lin, a.lin.xor b.lin, SlabLin.zero⟩

@[simp] theorem assertGatedEqW_pubIoRev (mask a b : WWord) (s : SlabSt) :
    ((assertGatedEqW mask a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertGatedEqW_sound (w : Nat → BitVec 64) (mask a b : WWord) :
    SlabSound w (assertGatedEqW mask a b)
      (fun _ => mask.val w = BitVec.allOnes 64 → a.val w = b.val w) := by
  refine (emitRow_sound w _).weaken fun _ h hmask => ?_
  rw [andZero_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin,
    hmask, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h
  exact h

private theorem list_gated_eq_of_zip_sat (w : Nat → BitVec 64) (mask : WWord)
    (hmask : mask.val w = BitVec.allOnes 64) :
    ∀ (xs ys : List WWord), xs.length = ys.length →
      (∀ r ∈ (xs.zip ys).map (fun p => (⟨mask.lin, p.1.lin.xor p.2.lin, SlabLin.zero⟩ : SlabAndRow)), r.Sat w) →
      xs.map (fun x => x.val w) = ys.map (fun y => y.val w)
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => nomatch hlen
  | [], _ :: _, hlen, _ => nomatch hlen
  | x :: xs, y :: ys, hlen, hsat => by
    simp only [List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at hsat
    have h0 := hsat.1
    rw [andZero_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin,
      hmask, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h0
    simp [h0, list_gated_eq_of_zip_sat w mask hmask xs ys (Nat.succ.inj hlen) hsat.2]

/-- Mask-gated vector equality: when `mask.val w = BitVec.allOnes 64`, forces `a.vals w = b.vals w`. -/
def assertGatedEqVec {n : Nat} (mask : WWord) (a b : WVec n) : SlabM Unit :=
  emitRows ((a.words.zip b.words).map fun p => ⟨mask.lin, p.1.lin.xor p.2.lin, SlabLin.zero⟩)

@[simp] theorem assertGatedEqVec_pubIoRev {n : Nat} (mask : WWord) (a b : WVec n) (s : SlabSt) :
    ((assertGatedEqVec mask a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertGatedEqVec_sound (w : Nat → BitVec 64) {n : Nat} (mask : WWord) (a b : WVec n) :
    SlabSound w (assertGatedEqVec mask a b)
      (fun _ => mask.val w = BitVec.allOnes 64 → a.vals w = b.vals w) :=
  (emitRows_sound w _).weaken fun _ h hmask =>
    list_gated_eq_of_zip_sat w mask hmask a.words b.words (a.len_eq.trans b.len_eq.symm) h

/-- Complement-gated zero vector: when `mask.val w = 0#64`, forces `a.vals w = List.replicate n 0#64`. -/
def assertZeroWhenMaskZeroVec {n : Nat} (mask : WWord) (a : WVec n) : SlabM Unit :=
  emitRows (a.words.map fun x => ⟨mask.lin.not, x.lin, SlabLin.zero⟩)

@[simp] theorem assertZeroWhenMaskZeroVec_pubIoRev {n : Nat} (mask : WWord) (a : WVec n) (s : SlabSt) :
    ((assertZeroWhenMaskZeroVec mask a).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem list_zero_when_mask_zero (w : Nat → BitVec 64) (mask : WWord)
    (hmask : mask.val w = 0#64) :
    ∀ (xs : List WWord),
      (∀ r ∈ xs.map (fun x => (⟨mask.lin.not, x.lin, SlabLin.zero⟩ : SlabAndRow)), r.Sat w) →
      xs.map (fun x => x.val w) = List.replicate xs.length 0#64
  | [], _ => rfl
  | x :: xs, hsat => by
    simp only [List.map_cons, List.forall_mem_cons] at hsat
    have h0 := hsat.1
    rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin, hmask,
      BitVec.not_zero, BitVec.allOnes_and] at h0
    simp [h0, List.replicate_succ, list_zero_when_mask_zero w mask hmask xs hsat.2]

theorem assertZeroWhenMaskZeroVec_sound (w : Nat → BitVec 64) {n : Nat} (mask : WWord) (a : WVec n) :
    SlabSound w (assertZeroWhenMaskZeroVec mask a)
      (fun _ => mask.val w = 0#64 → a.vals w = List.replicate n 0#64) := by
  refine (emitRows_sound w _).weaken fun _ h hmask => ?_
  have hz := list_zero_when_mask_zero w mask hmask a.words h
  simpa [WVec.vals, a.len_eq] using hz

/-- Bitwise multiplexer constraint `dst = (mask &&& (t ^^^ f)) ^^^ f` (`t` if `mask = allOnes`, `f` if `mask = 0`). -/
def assertMuxW (mask t f dst : WWord) : SlabM Unit :=
  emitRow ⟨mask.lin, t.lin.xor f.lin, dst.lin.xor f.lin⟩

@[simp] theorem assertMuxW_pubIoRev (mask t f dst : WWord) (s : SlabSt) :
    ((assertMuxW mask t f dst).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertMuxW_sound (w : Nat → BitVec 64) (mask t f dst : WWord) :
    SlabSound w (assertMuxW mask t f dst)
      (fun _ => dst.val w = ((mask.val w &&& (t.val w ^^^ f.val w)) ^^^ f.val w) ∧
        (mask.val w = BitVec.allOnes 64 → dst.val w = t.val w) ∧
        (mask.val w = 0#64 → dst.val w = f.val w)) := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin] at h
  have hdst : dst.val w = ((mask.val w &&& (t.val w ^^^ f.val w)) ^^^ f.val w) := by
    have h1 : (mask.val w &&& (t.val w ^^^ f.val w)) = (dst.val w ^^^ f.val w) :=
      BitVec.xor_eq_zero_iff.1 h
    rw [h1]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases (dst.val w).getLsbD i <;> cases (f.val w).getLsbD i <;> rfl
  refine ⟨hdst, fun h1 => ?_, fun h0 => ?_⟩
  · rw [hdst, h1, BitVec.allOnes_and]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases (t.val w).getLsbD i <;> cases (f.val w).getLsbD i <;> rfl
  · rw [hdst, h0, BitVec.zero_and, BitVec.zero_xor]

/-- Allocate a fresh wire holding `t` when `mask = allOnes` and `f` when `mask = 0`. -/
def selectMaskW (mask t f : WWord) : SlabM WWord := do
  let dst ← allocPrivWord
  assertMuxW mask t f dst
  return dst

@[simp] theorem selectMaskW_pubIoRev (mask t f : WWord) (s : SlabSt) :
    ((selectMaskW mask t f).run s).2.pubIoRev = s.pubIoRev := rfl

theorem selectMaskW_sound (w : Nat → BitVec 64) (mask t f : WWord) :
    SlabSound w (selectMaskW mask t f)
      (fun dst => dst.val w = ((mask.val w &&& (t.val w ^^^ f.val w)) ^^^ f.val w) ∧
        (mask.val w = BitVec.allOnes 64 → dst.val w = t.val w) ∧
        (mask.val w = 0#64 → dst.val w = f.val w)) := by
  unfold selectMaskW
  apply (allocPrivWord_sound w).step; intro dst _
  apply (assertMuxW_sound w mask t f dst).step; intro _ hMux
  exact SlabSound.pure w dst hMux

/-! ### Non-Zero, Comparisons, and Overflow-Free 64-Bit Addition -/

/-- Constrain `x.val w ≠ 0#64` (`0 < (x.val w).toNat`) using 1 auto-allocated carry word and 2 AND rows. -/
def assertNonZeroW (x : WWord) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow x.lin (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c.idx,
            topBitRow .always c.idx 1#64]

@[simp] theorem assertNonZeroW_pubIoRev (x : WWord) (s : SlabSt) :
    ((assertNonZeroW x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertNonZeroW_sound (w : Nat → BitVec 64) (x : WWord) :
    SlabSound w (assertNonZeroW x) (fun _ => x.val w ≠ 0#64) := by
  unfold assertNonZeroW
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hAtom : Atom.Holds [] w (.ne (.word x.idx) (.const 0#64)) := by
    apply Atom.compile_sound .always c.idx (.ne (.word x.idx) (.const 0#64)) [] w _
      (by simp [Atom.compile]) trivial
    intro r hr
    simp only [Atom.compile, Op.lin] at hr
    have hcr : carryRow ((SlabLin.word x.idx).xor (SlabLin.const 0#64))
          (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c.idx =
        carryRow x.lin (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c.idx := by
      simp [WWord.lin, SlabLin.word, SlabLin.const, SlabLin.xor]
    rw [hcr] at hr
    exact h r hr
  simpa [Atom.Holds, Op.val, Op.lin, eval_word, eval_const, WWord.val] using hAtom

/-- Compute an exact certified boolean mask `m` such that:
`m.val w = BitVec.allOnes 64` iff `x.val w ≠ 0#64`, and `m.val w = 0#64` iff `x.val w = 0#64`
(2 auto-allocated private words, 2 AND rows). -/
def isNonZeroMaskW (x : WWord) : SlabM WWord := do
  let c ← allocPrivWord
  let m ← allocPrivWord
  emitRows [carryRow x.lin (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c.idx,
            SlabAndRow.eqLin m.lin (SlabLin.shift c.idx (.sar 63))]
  return m

@[simp] theorem isNonZeroMaskW_pubIoRev (x : WWord) (s : SlabSt) :
    ((isNonZeroMaskW x).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem sar63_of_srl63 (v : BitVec 64) :
    v.sshiftRight 63 = if (v >>> 63).toNat = 1 then BitVec.allOnes 64 else 0#64 := by
  have hmsb : (v >>> 63).toNat = v.msb.toNat := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := v.isLt
    have : v.toNat / 2 ^ 63 < 2 := by omega
    by_cases hh : v.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
  rw [hmsb]
  cases hm : v.msb
  · simp only [Bool.toNat_false, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]
  · simp only [Bool.toNat_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, decide_eq_true hi]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]

theorem isNonZeroMaskW_sound (w : Nat → BitVec 64) (x : WWord) :
    SlabSound w (isNonZeroMaskW x)
      (fun m => m.val w = if x.val w = 0#64 then 0#64 else BitVec.allOnes 64) := by
  unfold isNonZeroMaskW
  apply (allocPrivWord_sound w).step; intro c _
  apply (allocPrivWord_sound w).step; intro m _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  have hcr := hrows _ (List.mem_cons_self)
  have hmr := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc := (carryRow_spec (by rw [eval_zero]; exact zero_bits) hcr).1
  rw [WWord.eval_lin, eval_const, eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl,
    BitVec.toNat_allOnes, Nat.add_zero] at hc
  rw [eqLin_sat_iff, WWord.eval_lin, eval_shift] at hmr
  have hsar : (SlabShiftOp.sar 63).eval (w c.idx) = (w c.idx).sshiftRight 63 := rfl
  rw [hsar, sar63_of_srl63, hc] at hmr
  rw [hmr]
  by_cases hz : x.val w = 0#64
  · simp [hz]
  · have hpos : 0 < (x.val w).toNat := by
      rcases Nat.eq_zero_or_pos (x.val w).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hz
      · exact h0
    have hge : 2 ^ 64 ≤ (x.val w).toNat + (2 ^ 64 - 1) := by omega
    simp [hz, hge]

/-- Constrain `(a.val w).toNat < (b.val w).toNat` (unsigned 64-bit strict inequality). -/
def assertLtW (a b : WWord) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow a.lin b.lin.not (SlabLin.const 1#64) c.idx, topBitRow .always c.idx 0#64]

@[simp] theorem assertLtW_pubIoRev (a b : WWord) (s : SlabSt) :
    ((assertLtW a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLtW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (assertLtW a b) (fun _ => (a.val w).toNat < (b.val w).toNat) := by
  unfold assertLtW
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hAtom := Atom.compile_sound .always c.idx (.lt (.word a.idx) (.word b.idx)) [] w h
    (by simp [Atom.compile]) trivial
  simpa [Atom.Holds, Op.val, Op.lin, eval_word, WWord.val] using hAtom

/-- Constrain `(a.val w).toNat ≤ (b.val w).toNat` (unsigned 64-bit inequality). -/
def assertLeW (a b : WWord) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow b.lin a.lin.not (SlabLin.const 1#64) c.idx, topBitRow .always c.idx 1#64]

@[simp] theorem assertLeW_pubIoRev (a b : WWord) (s : SlabSt) :
    ((assertLeW a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLeW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (assertLeW a b) (fun _ => (a.val w).toNat ≤ (b.val w).toNat) := by
  unfold assertLeW
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hAtom := Atom.compile_sound .always c.idx (.le (.word a.idx) (.word b.idx)) [] w h
    (by simp [Atom.compile]) trivial
  simpa [Atom.Holds, Op.val, Op.lin, eval_word, WWord.val] using hAtom

/-- Constrain `(a.val w).toNat + (b.val w).toNat = (sum.val w).toNat` over `Nat` (zero 64-bit wraparound,
0 temporary words, 2 AND rows via `SlabGadgets.addNoOverflowRows`). -/
def assertAddNoOverflowW (a b sum : WWord) : SlabM Unit :=
  emitRows (addNoOverflowRows a.idx b.idx sum.idx)

@[simp] theorem assertAddNoOverflowW_pubIoRev (a b sum : WWord) (s : SlabSt) :
    ((assertAddNoOverflowW a b sum).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertAddNoOverflowW_sound (w : Nat → BitVec 64) (a b sum : WWord) :
    SlabSound w (assertAddNoOverflowW a b sum)
      (fun _ => (a.val w).toNat + (b.val w).toNat = (sum.val w).toNat) :=
  (emitRows_sound w _).weaken fun _ h => addNoOverflowRows_sound h

/-- Allocate a fresh wire holding `a + b` and constrain it not to overflow 64 bits. -/
def addNoOverflowW (a b : WWord) : SlabM WWord := do
  let sum ← allocPrivWord
  assertAddNoOverflowW a b sum
  return sum

@[simp] theorem addNoOverflowW_pubIoRev (a b : WWord) (s : SlabSt) :
    ((addNoOverflowW a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem addNoOverflowW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (addNoOverflowW a b)
      (fun sum => (a.val w).toNat + (b.val w).toNat = (sum.val w).toNat) := by
  unfold addNoOverflowW
  apply (allocPrivWord_sound w).step; intro sum _
  apply (assertAddNoOverflowW_sound w a b sum).step; intro _ hAdd
  exact SlabSound.pure w sum hAdd

/-! ### Strict 4-Way One-Hot & 4-Ary Merkle Index Bit Binding -/

/-- Exactly one of the four 64-bit masks `(a, b, c, d)` is `BitVec.allOnes 64` and the other three are `0#64`. -/
def StrictOneHot4 (a b c d : BitVec 64) : Prop :=
  (a = BitVec.allOnes 64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64) ∨
  (a = 0#64 ∧ b = BitVec.allOnes 64 ∧ c = 0#64 ∧ d = 0#64) ∨
  (a = 0#64 ∧ b = 0#64 ∧ c = BitVec.allOnes 64 ∧ d = 0#64) ∨
  (a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = BitVec.allOnes 64)

theorem strictOneHot4_of_rows {a b c d : BitVec 64}
    (ha : a = 0#64 ∨ a = BitVec.allOnes 64) (hb : b = 0#64 ∨ b = BitVec.allOnes 64)
    (hc : c = 0#64 ∨ c = BitVec.allOnes 64) (hd : d = 0#64 ∨ d = BitVec.allOnes 64)
    (hxor : a ^^^ b ^^^ c ^^^ d = BitVec.allOnes 64)
    (hab : a &&& b = 0#64) (hcd : c &&& d = 0#64)
    (habcd : (a ^^^ b) &&& (c ^^^ d) = 0#64) :
    StrictOneHot4 a b c d := by
  unfold StrictOneHot4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    | exact absurd hxor (by decide)
    | exact absurd hab (by decide)
    | exact absurd hcd (by decide)
    | exact absurd habcd (by decide)

/-- Constrain `(m0, m1, m2, m3)` to be strictly one-hot 64-bit masks (8 AND rows, 0 scratch words). -/
def assertStrictOneHot4 (m0 m1 m2 m3 : WWord) : SlabM Unit :=
  emitRows
    [ boolRow m0.idx
    , boolRow m1.idx
    , boolRow m2.idx
    , boolRow m3.idx
    , SlabAndRow.eqLin (((m0.lin.xor m1.lin).xor m2.lin).xor m3.lin) (SlabLin.const (BitVec.allOnes 64))
    , ⟨m0.lin, m1.lin, SlabLin.zero⟩
    , ⟨m2.lin, m3.lin, SlabLin.zero⟩
    , ⟨m0.lin.xor m1.lin, m2.lin.xor m3.lin, SlabLin.zero⟩ ]

@[simp] theorem assertStrictOneHot4_pubIoRev (m0 m1 m2 m3 : WWord) (s : SlabSt) :
    ((assertStrictOneHot4 m0 m1 m2 m3).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertStrictOneHot4_sound (w : Nat → BitVec 64) (m0 m1 m2 m3 : WWord) :
    SlabSound w (assertStrictOneHot4 m0 m1 m2 m3)
      (fun _ => StrictOneHot4 (m0.val w) (m1.val w) (m2.val w) (m3.val w)) := by
  refine (emitRows_sound w _).weaken fun _ h => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨hb0, hb1, hb2, hb3, hxor, hab, hcd, habcd⟩ := h
  rw [eqLin_sat_iff] at hxor
  simp only [eval_xor, WWord.eval_lin, eval_const] at hxor
  rw [andZero_sat_iff] at hab hcd habcd
  simp only [eval_xor, WWord.eval_lin] at hab hcd habcd
  exact strictOneHot4_of_rows
    (boolRow_sound m0.idx w hb0) (boolRow_sound m1.idx w hb1)
    (boolRow_sound m2.idx w hb2) (boolRow_sound m3.idx w hb3)
    hxor hab hcd habcd

/-- Bind bits `2 * t` and `2 * t + 1` of `leafIdx` to the active mask among `(m0, m1, m2, m3)`. -/
def assertQuadIndexBits (leafIdx : WWord) (t : Nat) (m0 m1 m2 m3 : WWord) : SlabM Unit :=
  let _ := m0
  emitRows
    [ ⟨SlabLin.const (1#64 <<< (2 * t)),
       leafIdx.lin.xor (m1.lin.xor m3.lin), SlabLin.zero⟩
    , ⟨SlabLin.const (1#64 <<< (2 * t + 1)),
       leafIdx.lin.xor (m2.lin.xor m3.lin), SlabLin.zero⟩ ]

@[simp] theorem assertQuadIndexBits_pubIoRev (leafIdx : WWord) (t : Nat)
    (m0 m1 m2 m3 : WWord) (s : SlabSt) :
    ((assertQuadIndexBits leafIdx t m0 m1 m2 m3).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem bit_mask_eq (k : Nat) (hk : k < 64) (x m : BitVec 64)
    (h : (1#64 <<< k) &&& (x ^^^ m) = 0#64) :
    x.getLsbD k = m.getLsbD k := by
  have hb := congrArg (fun v : BitVec 64 => v.getLsbD k) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero, hk, decide_true, Nat.sub_self, Nat.not_lt.mpr (Nat.le_refl k),
    decide_false, Bool.not_false, Bool.true_and] at hb
  have h1 : (1#64).getLsbD 0 = true := by decide
  rw [h1, Bool.true_and] at hb
  cases hx : x.getLsbD k <;> cases hm : m.getLsbD k <;> simp_all

theorem assertQuadIndexBits_sound (w : Nat → BitVec 64) (leafIdx : WWord) (t : Nat)
    (ht : 2 * t + 1 < 64) (m0 m1 m2 m3 : WWord) :
    SlabSound w (assertQuadIndexBits leafIdx t m0 m1 m2 m3)
      (fun _ =>
        (leafIdx.val w).getLsbD (2 * t) = (m1.val w ^^^ m3.val w).getLsbD (2 * t) ∧
        (leafIdx.val w).getLsbD (2 * t + 1) = (m2.val w ^^^ m3.val w).getLsbD (2 * t + 1)) := by
  refine (emitRows_sound w _).weaken fun _ h => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h0, h1⟩ := h
  rw [andZero_sat_iff] at h0 h1
  simp only [eval_const, eval_xor, WWord.eval_lin] at h0 h1
  exact ⟨bit_mask_eq (2 * t) (by omega) _ _ h0, bit_mask_eq (2 * t + 1) ht _ _ h1⟩

/-- Constrain `(x.val w) >>> bits = 0#64`, ensuring `(x.val w).toNat < 2 ^ bits` when `bits < 64`. -/
def assertShiftRightZeroW (x : WWord) (bits : Nat) : SlabM Unit :=
  emitRow (SlabAndRow.eqLin (x.shift (.srl (UInt8.ofNat bits))) SlabLin.zero)

@[simp] theorem assertShiftRightZeroW_pubIoRev (x : WWord) (bits : Nat) (s : SlabSt) :
    ((assertShiftRightZeroW x bits).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertShiftRightZeroW_sound (w : Nat → BitVec 64) (x : WWord) (bits : Nat)
    (hbits : bits < 64) :
    SlabSound w (assertShiftRightZeroW x bits)
      (fun _ => (x.val w).toNat < 2 ^ bits) := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  rw [eqLin_sat_iff, WWord.eval_shift, eval_zero] at h
  have hu8 : (UInt8.ofNat bits).toNat = bits :=
    SlabKeccak.u8_toNat_ofNat bits (by omega)
  rw [eval_srl _ _ (by omega), hu8] at h
  have hdiv0 : (x.val w).toNat / 2 ^ bits = 0 := by
    have h0 := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] using h0
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos bits)).1 hdiv0

/-! ### Auto-Offset One-Block `TurboSHAKE256` (`Keccak-p[1600,12]`) Sponge Combinators -/

/-- First 32 bytes (4 little-endian `u64` words) of one-block `TurboSHAKE256(pfx ++ LE(words), domain)`. -/
def turboShake1Block32 (pfx : List UInt8) (words : List (BitVec 64)) (domain : UInt8 := 0x1F) :
    List (BitVec 64) :=
  let msg := pfx ++ words.flatMap SlabKeccak.le8
  [ SlabKeccak.turboShakeOut msg domain 0
  , SlabKeccak.turboShakeOut msg domain 1
  , SlabKeccak.turboShakeOut msg domain 2
  , SlabKeccak.turboShakeOut msg domain 3 ]

@[simp] theorem turboShake1Block32_length (pfx : List UInt8) (words : List (BitVec 64))
    (domain : UInt8 := 0x1F) :
    (turboShake1Block32 pfx words domain).length = 4 := rfl

/-- Absorb `pfx ++ LE(msg)` (`≤ 135` bytes) and permute through 12 rounds of `Keccak-p[1600,12]`,
auto-allocating the 325 state words (`13 × 25` limbs) and returning all 25 output state words. -/
def turboShake1BlockFullW {n : Nat} (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8 := 0x1F) : SlabM (WVec 25) :=
  ⟨fun s =>
    let base := s.nextWord
    let rows := (List.range 25).map (SlabKeccak.absorbRow base pfx msg.indices domain) ++
      SlabKeccak.emitTurboShake12OneBlock base
    let out : WVec 25 := ⟨allocRangeWords (base + 300) 25, allocRangeWords_length (base + 300) 25⟩
    (out, { s with nextWord := base + 325, rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨by simp, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem turboShake1BlockFullW_pubIoRev {n : Nat} (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8) (s : SlabSt) :
    ((turboShake1BlockFullW pfx msg domain).run s).2.pubIoRev = s.pubIoRev := rfl

theorem turboShake1BlockFullW_sound (w : Nat → BitVec 64) {n : Nat}
    (pfx : List UInt8) (msg : WVec n) (domain : UInt8 := 0x1F) :
    SlabSound w (turboShake1BlockFullW pfx msg domain)
      (fun out => out.vals w =
        (List.range 25).map fun m =>
          SlabKeccak.turboShakeOut (pfx ++ (msg.vals w).flatMap SlabKeccak.le8) domain m) := ⟨by
  intro s hsat
  let base := s.nextWord
  have hrows : ∀ r ∈ (List.range 25).map (SlabKeccak.absorbRow base pfx msg.indices domain) ++
      SlabKeccak.emitTurboShake12OneBlock base, r.Sat w :=
    fun r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))
  rw [forall_mem_append', forall_mem_map_range, SlabKeccak.turboShake12OneBlock_sat_iff] at hrows
  obtain ⟨h0, hr⟩ := hrows
  have h0' : ∀ j, j < 25 →
      w (base + j) = SlabKeccak.limbOfBytes
        (SlabKeccak.padBlockByte (pfx ++ (msg.vals w).flatMap SlabKeccak.le8) domain) j := by
    intro j hj
    have ha := (SlabKeccak.absorbRow_sat_iff w base pfx msg.indices domain j).1 (h0 j hj)
    rwa [WVec.map_indices] at ha
  have hout : ∀ m, m < 25 →
      w (base + 300 + m) =
        SlabKeccak.turboShakeOut (pfx ++ (msg.vals w).flatMap SlabKeccak.le8) domain m := by
    intro m hm
    have h3 := SlabKeccak.rounds_of_rel base w hr 12 (Nat.le_refl _) m hm
    have he : base + 25 * 12 + m = base + 300 + m := by omega
    rw [he] at h3
    exact h3.trans (SlabKeccak.keccakRounds_congr h0' 12 m hm)
  apply List.ext_getElem
  · simp [turboShake1BlockFullW, WVec.vals, allocRangeWords_length]
  · intro m h1 h2
    simp only [turboShake1BlockFullW, WVec.vals, List.getElem_map, List.getElem_range] at h1 h2 ⊢
    have hm : m < 25 := by simpa [WVec.vals, allocRangeWords_length] using h1
    rw [allocRangeWords_getElem (base + 300) 25 m (by rw [allocRangeWords_length]; exact hm)]
    exact hout m hm⟩

/-- Absorb `pfx ++ LE(msg)` (`≤ 135` bytes) in one `Keccak-p[1600,12]` block and return the
32-byte (`WVec 4`) squeezed digest, with zero hardcoded word offsets. -/
def turboShake1BlockW {n : Nat} (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8 := 0x1F) : SlabM (WVec 4) :=
  ⟨fun s =>
    let r := (turboShake1BlockFullW pfx msg domain).run s
    let out4 : WVec 4 := ⟨r.1.words.take 4, by simp [r.1.len_eq]⟩
    (out4, r.2),
   fun s => (turboShake1BlockFullW pfx msg domain).lawful s⟩

@[simp] theorem turboShake1BlockW_pubIoRev {n : Nat} (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8) (s : SlabSt) :
    ((turboShake1BlockW pfx msg domain).run s).2.pubIoRev = s.pubIoRev := rfl

theorem turboShake1BlockW_sound (w : Nat → BitVec 64) {n : Nat}
    (pfx : List UInt8) (msg : WVec n) (domain : UInt8 := 0x1F) :
    SlabSound w (turboShake1BlockW pfx msg domain)
      (fun out => out.vals w = turboShake1Block32 pfx (msg.vals w) domain) := ⟨by
  intro s hsat
  have hfull := (turboShake1BlockFullW_sound w pfx msg domain).hold s hsat
  have htake : (((turboShake1BlockFullW pfx msg domain).run s).1.vals w).take 4 =
      ((List.range 25).map fun m =>
        SlabKeccak.turboShakeOut (pfx ++ (msg.vals w).flatMap SlabKeccak.le8) domain m).take 4 :=
    congrArg (List.take 4) hfull
  have hlhs : ((turboShake1BlockW pfx msg domain).run s).1.vals w =
      (((turboShake1BlockFullW pfx msg domain).run s).1.vals w).take 4 := by
    simp [turboShake1BlockW, WVec.vals, List.map_take]
  rw [hlhs, htake]
  rfl⟩

/-! ### Bounded Loop Combinator (`foldRangeM`) -/

/-- Run `body t acc` for `t = 0, 1, ..., d - 1` sequentially inside `SlabM`. -/
def foldRangeM {α : Type} (d : Nat) (init : α) (body : Nat → α → SlabM α) : SlabM α :=
  match d with
  | 0 => pure init
  | t + 1 => do
    let prev ← foldRangeM t init body
    body t prev

theorem foldRangeM_pubIoRev {α : Type} (d : Nat) (init : α) (body : Nat → α → SlabM α)
    (hbody : ∀ t acc s, ((body t acc).run s).2.pubIoRev = s.pubIoRev) (s : SlabSt) :
    ((foldRangeM d init body).run s).2.pubIoRev = s.pubIoRev := by
  induction d generalizing s with
  | zero => rfl
  | succ t ih =>
    simp [foldRangeM, hbody, ih]

/-- Inductive loop invariant rule for `foldRangeM`. -/
theorem foldRangeM_sound {w : Nat → BitVec 64} {α : Type}
    (d : Nat) (init : α) (body : Nat → α → SlabM α)
    (Inv : Nat → α → Prop)
    (h0 : Inv 0 init)
    (hstep : ∀ t acc, t < d → Inv t acc → SlabSound w (body t acc) (Inv (t + 1))) :
    SlabSound w (foldRangeM d init body) (Inv d) := by
  induction d with
  | zero =>
    unfold foldRangeM
    exact SlabSound.pure w init h0
  | succ t ih =>
    unfold foldRangeM
    have hprev := ih (fun k acc hk => hstep k acc (by omega))
    exact hprev.step fun acc hInv => hstep t acc (Nat.lt_succ_self t) hInv

end Dsig.Compiler.SlabDsl

#assert_std_axioms
  Dsig.Compiler.SlabDsl.compileRowProg_sound
  Dsig.Compiler.SlabDsl.sat_mono
  Dsig.Compiler.SlabDsl.SlabSound.step
  Dsig.Compiler.SlabDsl.SlabM.run_sound
  Dsig.Compiler.SlabDsl.allocPubWord_pubSound
  Dsig.Compiler.SlabDsl.allocPubVec_pubSound
  Dsig.Compiler.SlabDsl.assertEqW_sound
  Dsig.Compiler.SlabDsl.assertEqVec_sound
  Dsig.Compiler.SlabDsl.assertBoolW_sound
  Dsig.Compiler.SlabDsl.assertMuxW_sound
  Dsig.Compiler.SlabDsl.selectMaskW_sound
  Dsig.Compiler.SlabDsl.assertNonZeroW_sound
  Dsig.Compiler.SlabDsl.isNonZeroMaskW_sound
  Dsig.Compiler.SlabDsl.assertLtW_sound
  Dsig.Compiler.SlabDsl.assertLeW_sound
  Dsig.Compiler.SlabDsl.assertAddNoOverflowW_sound
  Dsig.Compiler.SlabDsl.addNoOverflowW_sound
  Dsig.Compiler.SlabDsl.assertStrictOneHot4_sound
  Dsig.Compiler.SlabDsl.assertQuadIndexBits_sound
  Dsig.Compiler.SlabDsl.assertShiftRightZeroW_sound
  Dsig.Compiler.SlabDsl.turboShake1BlockFullW_sound
  Dsig.Compiler.SlabDsl.turboShake1BlockW_sound
  Dsig.Compiler.SlabDsl.foldRangeM_sound
