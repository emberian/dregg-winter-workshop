import Dsig.Compiler.SlabGadgets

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

end Dsig.Compiler.SlabDsl
