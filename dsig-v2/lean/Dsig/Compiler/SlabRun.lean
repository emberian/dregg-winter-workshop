import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabDiv
import Dsig.Compiler.SlabDivWide
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# `Dsig.Compiler.SlabRun` — a circuit's definitions in order, and what running them gives

`Circuit.Sat` is a relation. A prover needs the witness. This module is the account of how it is
computed, carried by the circuit instead of rebuilt by a solver.

A `Def` names what determines a word: row `idx` of the circuit determines word `dst` (`dst`
occurs once in the row, unshifted, in its `c` side: `rowDefines`, so the row is
`w dst = (a & b) ⊕ (c without dst)`); row `idx` is the carry row of `dst` (`SlabDsl.carryRow`
whose carry in is a constant `0` or `1` or the top bit of a word, which fixes `dst` as the carries
of its two operands: `carry_unique`); multiplication row `idx` determines its two result words
from its two operands (`mulDefines`, all four bare words: `mul_unique`); the quotient and
remainder words of a one-word division (`Dsig.Compiler.SlabDiv.divW`) are determined by its rows
from the dividend and divisor words (`divOk` re-emits the gadget's rows and finds each in the
circuit; `divW_sound`), and those of a division of two words by one (`Dsig.Compiler.SlabDivWide`,
`wdivOk`) in the same way;
a carry row whose carry in is its own masked carries determines `dst` with its mask row
(`mcarry_unique`); the one-row lane adder of `dst = a + b` in 16-bit lanes determines `dst`
(`ladd_unique`; `LatticePack.laneRow`);
a row of an instance of a uniform block determines `dst` or is its carry row, as a flat row does
(`UniformRowBlock.instAnd`: the template row read in that instance); or an instance of a call
block determines its output words (for a coprocessor that is a function: `FnOk`; one that fixes
only part of its outputs, an `arx` block, gives its canonical outputs: `FnOkOn`, `Canon`). A list of `Def`s in an order in which each reads
only the circuit's inputs and words defined before it (`stepsOk`) is run by `runSteps`.

`Circuit.run_eq`: for **every** satisfying witness `w` of the circuit, running the definitions
from `w`'s input words gives `w` on every word the definitions reach, which `Circuit.runOk` checks
is every word of the circuit. So a prover that knows the inputs runs the list and has the
witness, if there is one; the rows that define nothing are the circuit's checks on the inputs.

`Circuit.run_eq_on` is the same for the satisfying witnesses whose call outputs are canonical.
`Circuit.runOkFast` checks an order of millions of definitions in one pass over arrays
(`runOk_of_fast`).

`Circuit.schedule` finds an order. It is not trusted: `runOk` checks its output.

## Encoding (`SLRN` v1), beside a circuit's `SLCL`

Little-endian `u32`s: `"SLRN" 1 inputs <word source>* defs` (each input is a word of the circuit and
an index into the vector of input values the prover is given), then per definition a kind word:
`0 dst idx` (row `idx` of the circuit's flat AND rows defines `dst`), `2 dst idx` (row `idx` is
the carry row of `dst`: with `dst` read as zero and the row's sides `a`, `b`, `c`, the word is
the carries of `(a ⊕ c) + (b ⊕ c) + (c & 1)`, bit `i` the carry out of bit `i`) or `1 block instance`
(instance `instance` of call block `block`, counting the block's families in order and each
family's instances in order), `3 dst block instance row` or `4 dst block instance row` (template
row `row` of instance `instance` of uniform block `block` defines `dst`, or is its carry row),
`5 lo hi idx` (multiplication row `idx`, `a * b = lo + 2^64 hi` on bare words, defines `lo` and
`hi`), `6 q r n d` (`q`, `r` are `n / d` and `n % d`, both `0` when `d = 0`: the advice of
`SlabDiv.divW n d`), `7 dst m idx midx` (row `idx` is the carry row of `dst` whose carry in is
`(m ≪ 1) ⊕ K`, row `midx` its mask row `m = dst ∧ M`: `mcWord`), `8 dst m block instance row mrow`
(the same for template rows `row`, `mrow` of one instance of a uniform block), `9 dst idx` (row `idx`
is the one-row lane adder of `dst`, `laddRow`: `dst` is `laddWord` of its operands) and
`10 dst block instance row` (the same for a template row), `11 dst idx` (flat read `idx`, of a public
table, gives `dst` the first word of the entry at its address), `12 dst idx` and
`13 dst block instance row` (a flat or template row that is the one-row adder of `dst`: `sumWord` of its sides
with `dst` read as zero), `14 q r hi lo d` (`q`, `r` are quotient and remainder of `2^64 hi + lo` by `d`, both `0` unless
`hi < d`: the advice of `SlabDivWide.rows`).
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-! ## A row that determines a word -/

def upd (w : Nat → BitVec 64) (i : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = i then v else w j

def updMany (w : Nat → BitVec 64) : List Nat → List (BitVec 64) → Nat → BitVec 64
  | i :: is, v :: vs => updMany (upd w i v) is vs
  | _, _ => w

/-- A linear form without its terms on word `dst`. -/
def dropWord (dst : Nat) (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.filter fun t => !(t.1 == dst)⟩

/-- Row `r` determines word `dst`: `dst` occurs once in the row, unshifted, in `c`. -/
def rowDefines (dst : Nat) (r : SlabAndRow) : Bool :=
  !(linWords r.a).contains dst && !(linWords r.b).contains dst &&
    (r.c.terms.filter fun t => t.1 == dst) == [(dst, SlabShiftOp.id)]

/-- The value a defining row gives its word. -/
def rowVal (dst : Nat) (r : SlabAndRow) (w : Nat → BitVec 64) : BitVec 64 :=
  (r.a.eval w &&& r.b.eval w) ^^^ (dropWord dst r.c).eval w

theorem termsXor_split (w : Nat → BitVec 64) (p : Nat × SlabShiftOp → Bool) :
    ∀ ts : List (Nat × SlabShiftOp),
      termsXor w ts = termsXor w (ts.filter p) ^^^ termsXor w (ts.filter fun t => !p t)
  | [] => by simp [termsXor_nil]
  | (i, op) :: ts => by
    rw [termsXor_cons, termsXor_split w p ts]
    by_cases hp : p (i, op) = true
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, termsXor_cons]
      rw [BitVec.xor_assoc]
    · have hp' : p (i, op) = false := by simpa using hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte, Bool.not_false, termsXor_cons]
      ac_rfl

theorem xor_solve (X D x : BitVec 64) : X ^^^ (D ^^^ x) = 0#64 ↔ x = X ^^^ D := by
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases D.getLsbD i <;> cases x.getLsbD i <;> rfl
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases D.getLsbD i <;> cases X.getLsbD i <;> rfl

/-- A defining row holds exactly when its word has the row's value. -/
theorem rowDefines_sat {dst : Nat} {r : SlabAndRow} (h : rowDefines dst r = true)
    (w : Nat → BitVec 64) : r.Sat w ↔ w dst = rowVal dst r w := by
  unfold rowDefines at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hc : r.c.eval w = (dropWord dst r.c).eval w ^^^ w dst := by
    rw [eval_eq, eval_eq, termsXor_split w (fun t => t.1 == dst) r.c.terms, h.2, termsXor_cons,
      termsXor_nil]
    show r.c.constWord ^^^ ((w dst ^^^ 0#64) ^^^ termsXor w (r.c.terms.filter fun t => !(t.1 == dst))) =
      (r.c.constWord ^^^ termsXor w (r.c.terms.filter fun t => !(t.1 == dst))) ^^^ w dst
    rw [BitVec.xor_zero]
    ac_rfl
  unfold SlabAndRow.Sat rowVal
  rw [hc]
  exact xor_solve _ _ _

/-- The words a defining row reads to give its value. -/
def rowReads (dst : Nat) (r : SlabAndRow) : List Nat := (rowWords r).filter fun i => !(i == dst)

theorem rowVal_congr {dst : Nat} {r : SlabAndRow} (h : rowDefines dst r = true)
    {w w' : Nat → BitVec 64} (hw : ∀ i ∈ rowReads dst r, w i = w' i) :
    rowVal dst r w = rowVal dst r w' := by
  unfold rowDefines at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  have hin : ∀ i ∈ rowWords r, i ≠ dst → w i = w' i := fun i hi hne =>
    hw i (List.mem_filter.2 ⟨hi, by simpa using hne⟩)
  have ha : r.a.eval w = r.a.eval w' := eval_congr fun i hi =>
    hin i (List.mem_append.2 (.inl (List.mem_append.2 (.inl hi)))) (fun e => h.1.1 (e ▸ hi))
  have hb : r.b.eval w = r.b.eval w' := eval_congr fun i hi =>
    hin i (List.mem_append.2 (.inl (List.mem_append.2 (.inr hi)))) (fun e => h.1.2 (e ▸ hi))
  have hc : (dropWord dst r.c).eval w = (dropWord dst r.c).eval w' := eval_congr fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
    have ht' := List.mem_filter.1 ht
    exact hin t.1 (List.mem_append.2 (.inr (List.mem_map.2 ⟨t, ht'.1, rfl⟩))) (by simpa using ht'.2)
  unfold rowVal
  rw [ha, hb, hc]

/-! ## A carry row determines its word -/

/-- The carries of `A + B + c0`: bit `i` is the carry out of bit `i`. -/
def carryWord (A B : BitVec 64) (c0 : Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun i => BitVec.carry (i + 1) A B c0)).setWidth 64

theorem carryWord_bit (A B : BitVec 64) (c0 : Bool) (i : Nat) (hi : i < 64) :
    (carryWord A B c0).getLsbD i = BitVec.carry (i + 1) A B c0 := by
  rw [carryWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

/-- A carry in that is one bit: a constant `0` or `1`, or the top bit of a word. -/
def cinOk (cin : SlabLin) : Bool :=
  (cin.terms.isEmpty && decide (cin.constWord.toNat ≤ 1)) ||
    match cin.terms with
    | [(p, _)] => cin == SlabLin.shift p (.srl 63)
    | _ => false

theorem cinOk_bits {cin : SlabLin} (h : cinOk cin = true) (w : Nat → BitVec 64) :
    ∀ i, 0 < i → (cin.eval w).getLsbD i = false := by
  unfold cinOk at h
  rcases Bool.or_eq_true_iff.1 h with h1 | h1
  · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h1
    obtain ⟨ht, hk⟩ := h1
    have he : cin.eval w = cin.constWord := by
      unfold SlabLin.eval
      rw [ht]
      rfl
    rw [he]
    have hk' : cin.constWord = 0#64 ∨ cin.constWord = 1#64 := by
      rcases (show cin.constWord.toNat = 0 ∨ cin.constWord.toNat = 1 by omega) with e | e
      · exact .inl (BitVec.eq_of_toNat_eq (by simpa using e))
      · exact .inr (BitVec.eq_of_toNat_eq (by simpa using e))
    rcases hk' with e | e
    · rw [e]; exact zero_bits
    · rw [e]; exact one_bits
  · split at h1
    · rename_i p op _
      have e : cin = SlabLin.shift p (.srl 63) := by simpa using h1
      rw [e, eval_shift, eval_srl _ _ (by decide)]
      intro i hi
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      exact shr63_bit_succ _ n
    · cases h1

/-- What the scheduler and `Step.wf` check of a carry row: it is `carryRow A B cin dst` for a
one-bit carry in. -/
def rowCarries (dst : Nat) (A B cin : SlabLin) (r : SlabAndRow) : Bool :=
  carryRow A B cin dst == r && cinOk cin

theorem carry_unique {dst : Nat} {A B cin : SlabLin} {r : SlabAndRow}
    (h : rowCarries dst A B cin r = true) (w : Nat → BitVec 64) (hs : r.Sat w) :
    w dst = carryWord (A.eval w) (B.eval w) ((cin.eval w).getLsbD 0) := by
  unfold rowCarries at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr, hk⟩ := h
  subst hr
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1] at hs
  have hb := carry_bits (cinOk_bits hk w) hs
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [hb i hi, carryWord_bit _ _ _ i hi]

/-! ## A carry row whose carry in is its own masked carries

`LatticePack.laneRows` adds four 16-bit lanes in one word: a carry word `c`, its lane-local part
`m = c ∧ M` (the mask row `⟨c, M, m⟩`), and a carry row of `c` whose carry into each bit is
`L = (m ≪ 1) ⊕ K`. Neither row has one unknown word, but the two rows fix `c` bit by bit: bit `i`
of `c` is the majority of bit `i` of the operands and of `L`, and bit `i + 1` of `L` is bit `i` of
`c` where `M` is set, xor bit `i + 1` of `K` (`mcarry_bits`). Once `c` is known the mask row
defines `m`. -/

/-- Bit `i` of the carries of `A + B` whose carry into bit `i + 1` is the carry out of bit `i`
where `M` is set, xor bit `i + 1` of `K`, and whose carry into bit `0` is bit `0` of `K`. -/
def mcBit (A B M K : BitVec 64) : Nat → Bool
  | 0 => Bool.atLeastTwo (A.getLsbD 0) (B.getLsbD 0) (K.getLsbD 0)
  | i + 1 => Bool.atLeastTwo (A.getLsbD (i + 1)) (B.getLsbD (i + 1))
      ((mcBit A B M K i && M.getLsbD i) ^^ K.getLsbD (i + 1))

/-- The word of the bits `mcBit`. -/
def mcWord (A B M K : BitVec 64) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map (mcBit A B M K))).setWidth 64

theorem mcWord_bit (A B M K : BitVec 64) (i : Nat) (hi : i < 64) :
    (mcWord A B M K).getLsbD i = mcBit A B M K i := by
  rw [mcWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

theorem mcarry_bits {A B C M K : BitVec 64}
    (h : ((A ^^^ (((C &&& M) <<< 1) ^^^ K)) &&& (B ^^^ (((C &&& M) <<< 1) ^^^ K))) ^^^
      (C ^^^ (((C &&& M) <<< 1) ^^^ K)) = 0#64) :
    ∀ i, i < 64 → C.getLsbD i = mcBit A B M K i := by
  have key : ∀ i, i < 64 →
      (((A.getLsbD i ^^ (((C &&& M) <<< 1) ^^^ K).getLsbD i) &&
          (B.getLsbD i ^^ (((C &&& M) <<< 1) ^^^ K).getLsbD i)) ^^
        (C.getLsbD i ^^ (((C &&& M) <<< 1) ^^^ K).getLsbD i)) = false := by
    intro i hi
    have := congrArg (fun x => BitVec.getLsbD x i) h
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
  have hL0 : (((C &&& M) <<< 1) ^^^ K).getLsbD 0 = K.getLsbD 0 := by simp
  have hLs : ∀ n, n + 1 < 64 → (((C &&& M) <<< 1) ^^^ K).getLsbD (n + 1) =
      ((C.getLsbD n && M.getLsbD n) ^^ K.getLsbD (n + 1)) := by
    intro n hn
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, decide_eq_true hn,
      decide_eq_false (show ¬ n + 1 < 1 by omega), BitVec.getLsbD_and]
    simp
  intro i
  induction i with
  | zero =>
    intro _
    have hb := key 0 (by decide)
    rw [hL0] at hb
    rw [bool_maj _ _ _ _ hb]
    rfl
  | succ n ih =>
    intro hn
    have hb := key (n + 1) hn
    rw [hLs n hn, ih (by omega)] at hb
    rw [bool_maj _ _ _ _ hb]
    rfl

/-- The carry row of `dst` whose carry in is `(m ≪ 1) ⊕ K`. -/
def mcarryRow (A B : SlabLin) (dst m : Nat) (K : BitVec 64) : SlabAndRow :=
  let L := (sl1 m).xor (SlabLin.const K)
  ⟨A.xor L, B.xor L, (SlabLin.word dst).xor L⟩

/-- The mask row `m = dst ∧ M`. -/
def maskRow (dst m : Nat) (M : BitVec 64) : SlabAndRow := ⟨SlabLin.word dst, SlabLin.const M, SlabLin.word m⟩

/-- What the scheduler and `Step.wf` check of the two rows. -/
def rowMCarries (dst m : Nat) (A B : SlabLin) (M K : BitVec 64) (rc rm : SlabAndRow) : Bool :=
  mcarryRow A B dst m K == rc && maskRow dst m M == rm

theorem mcarry_unique {dst m : Nat} {A B : SlabLin} {M K : BitVec 64} {rc rm : SlabAndRow}
    (h : rowMCarries dst m A B M K rc rm = true) (w : Nat → BitVec 64) (hc : rc.Sat w)
    (hm : rm.Sat w) : w dst = mcWord (A.eval w) (B.eval w) M K := by
  simp only [rowMCarries, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hmv : w m = w dst &&& M := by
    have h' := hm
    simp only [SlabAndRow.Sat, maskRow, eval_word, eval_const] at h'
    exact (BitVec.xor_eq_zero_iff.1 h').symm
  simp only [SlabAndRow.Sat, mcarryRow, eval_xor, eval_word, eval_sl1, eval_const] at hc
  rw [hmv] at hc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [mcWord_bit _ _ _ _ i hi]
  exact mcarry_bits hc i hi

/-! ## A one-row lane adder

Binary Jolt's adder (section 2.2): `S = A + B + cin` in four 16-bit lanes with no carry word. The
carry into bit `i` is `L_i = A_i ⊕ B_i ⊕ S_i`, a linear form, and one AND row checks every carry at
once: `(sll16 (B ⊕ S) ∧ sll16 (A ⊕ S)) ⊕ sll16 L ⊕ L ⊕ cin = 0` (`laddRow`, `sll16` by one, `B ⊕ S
= A ⊕ L`, `A ⊕ S = B ⊕ L`). At a lane's first bit it says `L_i = cin_i`, at any other bit
`L_i = maj (A, B, L)_{i - 1}`, the carry out of the bit below (`laddRow_bits`). So the row fixes
`S` (`ladd_unique`): the word `laddWord`, whose carries are `mcWord`'s with the mask
`lane16Mask`. `B` is a word `b` xor a constant `K` (`K` all ones to subtract the complement). -/

/-- Bit `0` of every 16-bit lane. -/
def lane16Ones : BitVec 64 := 0x0001000100010001#64

theorem lane16Ones_getLsbD : ∀ i, i < 64 → lane16Ones.getLsbD i = decide (i % 16 = 0) := by decide

/-- A word shifted by one within its 16-bit lanes. -/
def sl16 (i : Nat) : SlabLin := SlabLin.shift i (.sll16 1)

/-- The one-row lane adder of `dst = a + (b ⊕ K) + cin` lane by lane. -/
def laddRow (a b : Nat) (K cin : BitVec 64) (dst : Nat) : SlabAndRow :=
  ⟨((sl16 b).xor (sl16 dst)).xor (SlabLin.const ((SlabShiftOp.sll16 1).eval K)),
   (sl16 a).xor (sl16 dst),
   ((((((sl16 b).xor (sl16 a)).xor (sl16 dst)).xor (SlabLin.word b)).xor (SlabLin.word a)).xor
      (SlabLin.word dst)).xor (SlabLin.const ((SlabShiftOp.sll16 1).eval K ^^^ K ^^^ cin))⟩

/-- The carry into every bit of `A + B + cin` lane by lane: `cin` at a lane's first bit, else the
carry out of the bit below. -/
def laddIn (A B cin : BitVec 64) : BitVec 64 := ((mcWord A B lane16Mask cin &&& lane16Mask) <<< 1) ^^^ cin

/-- `A + B + cin` in four 16-bit lanes. -/
def laddWord (A B cin : BitVec 64) : BitVec 64 := A ^^^ B ^^^ laddIn A B cin

theorem laddIn_zero (A B cin : BitVec 64) : (laddIn A B cin).getLsbD 0 = cin.getLsbD 0 := by
  simp [laddIn]

theorem laddIn_succ (A B cin : BitVec 64) (j : Nat) (hj : j + 1 < 64) :
    (laddIn A B cin).getLsbD (j + 1) =
      ((mcBit A B lane16Mask cin j && decide (j % 16 ≠ 15)) ^^ cin.getLsbD (j + 1)) := by
  rw [laddIn, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, Nat.add_sub_cancel,
    mcWord_bit _ _ _ _ j (by omega), lane16Mask_getLsbD j (by omega)]
  simp [hj]

/-- The carries `mcWord` computes are the majority of the operands and `laddIn`. -/
theorem mcBit_ladd (A B cin : BitVec 64) (i : Nat) (hi : i < 64) :
    mcBit A B lane16Mask cin i = Bool.atLeastTwo (A.getLsbD i) (B.getLsbD i) ((laddIn A B cin).getLsbD i) := by
  cases i with
  | zero => rw [laddIn_zero]; rfl
  | succ j =>
    rw [laddIn_succ A B cin j hi, mcBit, lane16Mask_getLsbD j (by omega)]

theorem maj_xor_row (x y l : Bool) :
    (((x ^^ l) && (y ^^ l)) ^^ l) = Bool.atLeastTwo x y l := by
  cases x <;> cases y <;> cases l <;> decide

/-- **What the row says, bit by bit.** With `L = A ⊕ B ⊕ S`, the row holds iff `L` is `cin` at
every lane's first bit and the carry out of the bit below (xor `cin`, zero there when `cin` sits at
lanes' first bits) at every other bit. -/
theorem laddRow_bits (a b dst : Nat) (K cin : BitVec 64) (w : Nat → BitVec 64) :
    (laddRow a b K cin dst).Sat w ↔ ∀ i, i < 64 →
      (w a ^^^ (w b ^^^ K) ^^^ w dst).getLsbD i =
        if i % 16 = 0 then cin.getLsbD i
        else (Bool.atLeastTwo ((w a).getLsbD (i - 1)) ((w b ^^^ K).getLsbD (i - 1))
          ((w a ^^^ (w b ^^^ K) ^^^ w dst).getLsbD (i - 1)) ^^ cin.getLsbD i) := by
  have key : (laddRow a b K cin dst).Sat w ↔ ∀ i, i < 64 →
      (((((laddRow a b K cin dst).a.eval w).getLsbD i && ((laddRow a b K cin dst).b.eval w).getLsbD i) ^^
        ((laddRow a b K cin dst).c.eval w).getLsbD i) = false) := by
    constructor
    · intro h i hi
      have := congrArg (fun x => BitVec.getLsbD x i) h
      simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using h i hi
  rw [key]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  simp only [laddRow, sl16, eval_xor, eval_shift, eval_word, eval_const, BitVec.getLsbD_xor,
    SlabShiftOp.sll16_getLsbD 1 (by decide) _ i hi, show (1 : UInt8).toNat = 1 from rfl]
  by_cases h0 : i % 16 = 0
  · simp only [h0, show ¬ (1 ≤ 0) by omega, decide_false, Bool.false_and, Bool.false_xor, ↓reduceIte]
    cases (w a).getLsbD i <;> cases (w b).getLsbD i <;> cases (w dst).getLsbD i <;>
      cases K.getLsbD i <;> cases cin.getLsbD i <;> decide
  · simp only [h0, show 1 ≤ i % 16 by omega, decide_true, Bool.true_and, ↓reduceIte]
    generalize (w a).getLsbD (i - 1) = A1
    generalize (w b).getLsbD (i - 1) = B1
    generalize (w dst).getLsbD (i - 1) = S1
    generalize K.getLsbD (i - 1) = K1
    cases A1 <;> cases B1 <;> cases S1 <;> cases K1 <;> cases (w a).getLsbD i <;>
      cases (w b).getLsbD i <;> cases (w dst).getLsbD i <;> cases K.getLsbD i <;> cases cin.getLsbD i <;> decide

/-- **The row fixes its sum.** On a trace satisfying `laddRow` whose carry in sits at lanes' first
bits, `dst` is `laddWord` of `a` and `b ⊕ K`. -/
theorem ladd_unique {a b dst : Nat} {K cin : BitVec 64} (hcin : cin &&& ~~~lane16Ones = 0#64)
    (w : Nat → BitVec 64) (hs : (laddRow a b K cin dst).Sat w) :
    w dst = laddWord (w a) (w b ^^^ K) cin := by
  have bits := (laddRow_bits a b dst K cin w).1 hs
  have c0 : ∀ i, i < 64 → i % 16 ≠ 0 → cin.getLsbD i = false := by
    intro i hi hn
    have := congrArg (fun x => BitVec.getLsbD x i) hcin
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, lane16Ones_getLsbD i hi, BitVec.getLsbD_zero,
      hi, decide_true, hn, decide_false, Bool.not_false, Bool.and_true] at this
    exact this
  -- `L = A ⊕ B' ⊕ S` is `laddIn` bit by bit
  have hL : ∀ i, i < 64 → (w a ^^^ (w b ^^^ K) ^^^ w dst).getLsbD i = (laddIn (w a) (w b ^^^ K) cin).getLsbD i := by
    intro i
    induction i with
    | zero => intro h; rw [bits 0 h, laddIn_zero]; rfl
    | succ j ih =>
      intro h
      rw [bits (j + 1) h, laddIn_succ _ _ _ j h]
      by_cases e : (j + 1) % 16 = 0
      · simp [e, show j % 16 = 15 by omega]
      · simp only [e, ↓reduceIte, Nat.add_sub_cancel, c0 (j + 1) h e, Bool.xor_false,
          mcBit_ladd _ _ _ j (by omega), ih (by omega), BitVec.getLsbD_xor]
        simp [show j % 16 ≠ 15 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := hL i hi
  simp only [laddWord, BitVec.getLsbD_xor] at this ⊢
  rw [← this]
  cases (w a).getLsbD i <;> cases (w b).getLsbD i <;> cases K.getLsbD i <;> cases (w dst).getLsbD i <;> rfl

/-- **The row holds on its sum.** -/
theorem ladd_complete {a b dst : Nat} {K cin : BitVec 64} (hcin : cin &&& ~~~lane16Ones = 0#64)
    (w : Nat → BitVec 64) (hd : w dst = laddWord (w a) (w b ^^^ K) cin) :
    (laddRow a b K cin dst).Sat w := by
  have c0 : ∀ i, i < 64 → i % 16 ≠ 0 → cin.getLsbD i = false := by
    intro i hi hn
    have := congrArg (fun x => BitVec.getLsbD x i) hcin
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, lane16Ones_getLsbD i hi, BitVec.getLsbD_zero,
      hi, decide_true, hn, decide_false, Bool.not_false, Bool.and_true] at this
    exact this
  have hL : w a ^^^ (w b ^^^ K) ^^^ w dst = laddIn (w a) (w b ^^^ K) cin := by
    rw [hd, laddWord]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor]
    generalize (w a).getLsbD i = x
    generalize (w b).getLsbD i = y
    generalize K.getLsbD i = z
    generalize (laddIn (w a) (w b ^^^ K) cin).getLsbD i = t
    cases x <;> cases y <;> cases z <;> cases t <;> rfl
  rw [laddRow_bits, hL]
  intro i hi
  cases i with
  | zero => rw [laddIn_zero]; rfl
  | succ j =>
    rw [laddIn_succ _ _ _ j hi]
    by_cases e : (j + 1) % 16 = 0
    · simp [e, show j % 16 = 15 by omega]
    · simp only [e, ↓reduceIte, Nat.add_sub_cancel, c0 (j + 1) hi e, Bool.xor_false,
        mcBit_ladd _ _ _ j (by omega), BitVec.getLsbD_xor]
      simp [show j % 16 ≠ 15 by omega]

/-! ## The one-row adder of 64-bit words

`x + y + k = s` in one row, over the sum and not the carries: with `L = x ⊕ y ⊕ s` the carry into each bit,
`((y≪1 ⊕ s≪1) ∧ (x≪1 ⊕ s≪1)) = (x≪1 ⊕ y≪1 ⊕ s≪1) ⊕ L ⊕ k` (`sumRow_iff`). Such a row has its word `s` once under
`≪ 1` on each side and once bare in `c`, so bit `i + 1` of `s` is fixed by bit `i`: `sumDefines` checks only
those positions, and `sum_unique` gives the word (`sumWord`). -/

theorem sumRow_iff (A B S : BitVec 64) (k : Bool) :
    ((B <<< 1 ^^^ S <<< 1) &&& (A <<< 1 ^^^ S <<< 1)) ^^^
        (((A <<< 1 ^^^ B <<< 1) ^^^ S <<< 1) ^^^ (((A ^^^ B) ^^^ S) ^^^ (if k then 1#64 else 0#64))) = 0#64 ↔
      S = A + B + (if k then 1#64 else 0#64) := by
  have key : ∀ K : BitVec 64, K = (if k then 1#64 else 0#64) → ∀ S, S = A ^^^ B ^^^ ((carryWord A B k <<< 1) ^^^ K) →
      S = A + B + K := by
    intro K hK S hS
    have hk : ∀ i, 0 < i → K.getLsbD i = false := by
      rw [hK]; cases k
      · exact zero_bits
      · exact one_bits
    have hk0 : K.getLsbD 0 = k := by rw [hK]; cases k <;> rfl
    have h := (carry_spec (A := A) (B := B) (C := carryWord A B k) hk ?_).2
    · rw [hS]
      apply BitVec.eq_of_toNat_eq
      rw [h, hk0, BitVec.toNat_add, BitVec.toNat_add, hK]
      cases k <;> simp
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hL : ((carryWord A B k <<< 1) ^^^ K).getLsbD i = BitVec.carry i A B k := by
        cases i with
        | zero => rw [BitVec.getLsbD_xor, shl1_bit_zero, hk0, BitVec.carry_zero, Bool.false_xor]
        | succ n =>
          rw [BitVec.getLsbD_xor, hk (n + 1) (by omega), shl1_bit_succ _ _ hi, Bool.xor_false]
          exact carryWord_bit A B _ n (by omega)
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hL ⊢
      rw [hL, carryWord_bit A B k i hi, BitVec.carry_succ]
      cases A.getLsbD i <;> cases B.getLsbD i <;> cases BitVec.carry i A B k <;> rfl
  generalize hK : (if k then 1#64 else 0#64 : BitVec 64) = K at key ⊢
  have key := key K rfl
  have hk0 : K.getLsbD 0 = k := by rw [← hK]; cases k <;> rfl
  have hk : ∀ i, 0 < i → K.getLsbD i = false := by
    rw [← hK]; cases k
    · exact zero_bits
    · exact one_bits
  -- the row, bit by bit, is the recurrence of the carries
  have bits : ((B <<< 1 ^^^ S <<< 1) &&& (A <<< 1 ^^^ S <<< 1)) ^^^
        (((A <<< 1 ^^^ B <<< 1) ^^^ S <<< 1) ^^^ (((A ^^^ B) ^^^ S) ^^^ K)) = 0#64 ↔
      ∀ i, i < 64 → (A.getLsbD i ^^ B.getLsbD i ^^ S.getLsbD i) = BitVec.carry i A B k := by
    constructor
    · intro h i
      have hb := fun j => congrArg (·.getLsbD j) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      induction i with
      | zero =>
        intro _
        have h0 := hb 0
        simp only [shl1_bit_zero, hk0] at h0
        rw [BitVec.carry_zero]
        revert h0
        cases A.getLsbD 0 <;> cases B.getLsbD 0 <;> cases S.getLsbD 0 <;> cases k <;> decide
      | succ n ih =>
        intro hn
        have h1 := hb (n + 1)
        have h2 := ih (by omega)
        simp only [shl1_bit_succ _ _ hn, hk (n + 1) (by omega)] at h1
        rw [BitVec.carry_succ, ← h2]
        revert h1
        cases A.getLsbD n <;> cases B.getLsbD n <;> cases S.getLsbD n <;> cases A.getLsbD (n + 1) <;>
          cases B.getLsbD (n + 1) <;> cases S.getLsbD (n + 1) <;> decide
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases i with
      | zero =>
        have h0 := h 0 hi
        rw [BitVec.carry_zero] at h0
        simp only [shl1_bit_zero, hk0]
        revert h0
        cases A.getLsbD 0 <;> cases B.getLsbD 0 <;> cases S.getLsbD 0 <;> cases k <;> decide
      | succ n =>
        have h1 := h (n + 1) hi
        rw [BitVec.carry_succ, ← h n (by omega)] at h1
        simp only [shl1_bit_succ _ _ hi, hk (n + 1) (by omega)]
        revert h1
        cases A.getLsbD n <;> cases B.getLsbD n <;> cases S.getLsbD n <;> cases A.getLsbD (n + 1) <;>
          cases B.getLsbD (n + 1) <;> cases S.getLsbD (n + 1) <;> decide
  have hL : ∀ i, i < 64 → ((carryWord A B k <<< 1) ^^^ K).getLsbD i = BitVec.carry i A B k := fun i hi => by
    cases i with
    | zero => rw [BitVec.getLsbD_xor, shl1_bit_zero, hk0, BitVec.carry_zero, Bool.false_xor]
    | succ n =>
      rw [BitVec.getLsbD_xor, hk (n + 1) (by omega), shl1_bit_succ _ _ hi, Bool.xor_false]
      exact carryWord_bit A B _ n (by omega)
  have eq : S = A ^^^ B ^^^ ((carryWord A B k <<< 1) ^^^ K) ↔
      ∀ i, i < 64 → (A.getLsbD i ^^ B.getLsbD i ^^ S.getLsbD i) = BitVec.carry i A B k := by
    constructor
    · intro h i hi
      rw [← hL i hi]
      conv => lhs; rw [h]
      simp only [BitVec.getLsbD_xor]
      cases A.getLsbD i <;> cases B.getLsbD i <;> simp
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_xor, hL i hi, ← h i hi, BitVec.getLsbD_xor]
      cases A.getLsbD i <;> cases B.getLsbD i <;> cases S.getLsbD i <;> rfl
  rw [bits, ← eq]
  exact ⟨key S, fun h => h.trans (key _ rfl).symm⟩

/-- Bit `i` of the word a sum row determines, from its sides without that word. -/
def sumBit (P Q C : BitVec 64) : Nat → Bool
  | 0 => (P.getLsbD 0 && Q.getLsbD 0) ^^ C.getLsbD 0
  | i + 1 => ((P.getLsbD (i + 1) ^^ sumBit P Q C i) && (Q.getLsbD (i + 1) ^^ sumBit P Q C i)) ^^
      (C.getLsbD (i + 1) ^^ sumBit P Q C i)

def sumWord (P Q C : BitVec 64) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map (sumBit P Q C))).setWidth 64

theorem sumWord_bit (P Q C : BitVec 64) (i : Nat) (hi : i < 64) : (sumWord P Q C).getLsbD i = sumBit P Q C i := by
  rw [sumWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

/-- The terms of `l` on `dst`. -/
def termsOn (dst : Nat) (l : SlabLin) : List (Nat × SlabShiftOp) := l.terms.filter fun t => t.1 == dst

/-- `dst` occurs once under `≪ 1` in each of `a` and `b`, and once bare and once under `≪ 1` in `c`. -/
def sumDefines (dst : Nat) (r : SlabAndRow) : Bool :=
  termsOn dst r.a == [(dst, .sll 1)] && termsOn dst r.b == [(dst, .sll 1)] &&
    (termsOn dst r.c == [(dst, .sll 1), (dst, .id)] || termsOn dst r.c == [(dst, .id), (dst, .sll 1)])

theorem eval_dropWord (dst : Nat) (l : SlabLin) (w : Nat → BitVec 64) :
    l.eval w = (dropWord dst l).eval w ^^^ termsXor w (termsOn dst l) := by
  rw [eval_eq, eval_eq (dropWord dst l), termsXor_split w (fun t => t.1 == dst) l.terms]
  show l.constWord ^^^ (termsXor w (termsOn dst l) ^^^ termsXor w (dropWord dst l).terms) = l.constWord ^^^ _ ^^^ _
  rw [BitVec.xor_assoc, BitVec.xor_comm (termsXor w (termsOn dst l))]

theorem sum_unique {dst : Nat} {r : SlabAndRow} (h : sumDefines dst r = true) (w : Nat → BitVec 64) (hs : r.Sat w) :
    w dst = sumWord ((dropWord dst r.a).eval w) ((dropWord dst r.b).eval w) ((dropWord dst r.c).eval w) := by
  simp only [sumDefines, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  have s1 : SlabShiftOp.eval (.sll 1) (w dst) = w dst <<< 1 := eval_sll 1 _ (by decide)
  have ea := eval_dropWord dst r.a w
  have eb := eval_dropWord dst r.b w
  have ec := eval_dropWord dst r.c w
  rw [ha, termsXor_cons, termsXor_nil, BitVec.xor_zero, s1] at ea
  rw [hb, termsXor_cons, termsXor_nil, BitVec.xor_zero, s1] at eb
  have ec : r.c.eval w = (dropWord dst r.c).eval w ^^^ (w dst <<< 1 ^^^ w dst) := by
    rcases hc with hc | hc
    · rw [ec, hc, termsXor_cons, termsXor_cons, termsXor_nil, BitVec.xor_zero, s1]; rfl
    · rw [ec, hc, termsXor_cons, termsXor_cons, termsXor_nil, BitVec.xor_zero, s1, BitVec.xor_comm (SlabShiftOp.id.eval _)]; rfl
  unfold SlabAndRow.Sat at hs
  rw [ea, eb, ec] at hs
  generalize (dropWord dst r.a).eval w = P at hs ⊢
  generalize (dropWord dst r.b).eval w = Q at hs ⊢
  generalize (dropWord dst r.c).eval w = C at hs ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sumWord_bit _ _ _ i hi]
  have hb := fun j => congrArg (·.getLsbD j) hs
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
  induction i with
  | zero =>
    have h0 := hb 0
    simp only [shl1_bit_zero] at h0
    unfold sumBit
    revert h0
    cases P.getLsbD 0 <;> cases Q.getLsbD 0 <;> cases C.getLsbD 0 <;> cases (w dst).getLsbD 0 <;> decide
  | succ n ih =>
    have h1 := hb (n + 1)
    simp only [shl1_bit_succ _ _ hi] at h1
    unfold sumBit
    rw [← ih (by omega)]
    revert h1
    cases P.getLsbD (n + 1) <;> cases Q.getLsbD (n + 1) <;> cases C.getLsbD (n + 1) <;> cases (w dst).getLsbD n <;>
      cases (w dst).getLsbD (n + 1) <;> decide

/-! ## A multiplication row determines its two result words -/

/-- The word `l` is, when it is one bare word. -/
def bareWord? (l : SlabLin) : Option Nat :=
  match l.terms with
  | [(i, _)] => if l = SlabLin.word i then some i else none
  | _ => none

theorem bareWord?_eq {l : SlabLin} {i : Nat} (h : bareWord? l = some i) : l = SlabLin.word i := by
  unfold bareWord? at h
  split at h
  · rename_i j _ _
    by_cases hl : l = SlabLin.word j
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hl
    · simp only [hl, ↓reduceIte] at h
      cases h
  · cases h

/-- Row `r` determines words `lo` and `hi`: its four forms are bare words, the result words
are two words, and neither is an operand. The run computes the product of the operands. -/
def mulDefines (lo hi : Nat) (r : SlabMul64Row) : Bool :=
  bareWord? r.lo == some lo && bareWord? r.hi == some hi && lo != hi &&
    (bareWord? r.lhs).isSome && (bareWord? r.rhs).isSome &&
    !(linWords r.lhs).contains lo && !(linWords r.lhs).contains hi &&
    !(linWords r.rhs).contains lo && !(linWords r.rhs).contains hi

/-- The low word of the product of the operands. -/
def mulLo (r : SlabMul64Row) (w : Nat → BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((r.lhs.eval w).toNat * (r.rhs.eval w).toNat)

/-- The high word of the product of the operands. -/
def mulHi (r : SlabMul64Row) (w : Nat → BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((r.lhs.eval w).toNat * (r.rhs.eval w).toNat / 2 ^ 64)

/-- A satisfied multiplication row's result words are the halves of the product. -/
theorem mul_unique {lo hi : Nat} {r : SlabMul64Row} {w : Nat → BitVec 64}
    (hlo : r.lo = SlabLin.word lo) (hhi : r.hi = SlabLin.word hi) (hs : r.Sat w) :
    w lo = mulLo r w ∧ w hi = mulHi r w := by
  unfold SlabMul64Row.Sat at hs
  rw [hlo, hhi, eval_word, eval_word] at hs
  have hl := (w lo).isLt
  have hh := (w hi).isLt
  unfold mulLo mulHi
  rw [hs]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_ofNat]
    have : ((w lo).toNat + 2 ^ 64 * (w hi).toNat) / 2 ^ 64 = (w hi).toNat := by omega
    rw [this]; omega

theorem mulLo_congr {r : SlabMul64Row} {w w' : Nat → BitVec 64}
    (h : ∀ i ∈ linWords r.lhs ++ linWords r.rhs, w i = w' i) :
    mulLo r w = mulLo r w' ∧ mulHi r w = mulHi r w' := by
  have ha : r.lhs.eval w = r.lhs.eval w' := eval_congr fun i hi => h i (List.mem_append.2 (.inl hi))
  have hb : r.rhs.eval w = r.rhs.eval w' := eval_congr fun i hi => h i (List.mem_append.2 (.inr hi))
  unfold mulLo mulHi
  rw [ha, hb]
  exact ⟨rfl, rfl⟩

/-! ## One-word division -/

/-- `n / d` and `n % d` (both `0` when `d = 0`), as a function of the two words. -/
def divRun : List (BitVec 64) → List (BitVec 64)
  | [n, d] => [(SlabDiv.divVal n d).1, (SlabDiv.divVal n d).2]
  | _ => []

/-- Words `q`, `r` are the quotient and remainder `SlabDiv.divW n d` returns, and every row it
emits from the word before `q`'s two predecessors is a row of `c`. -/
def divOk (c : SlabCircuit) (q r n d : Nat) : Bool :=
  let st := (SlabDiv.divW n d).run { nextWord := q - 2 }
  decide (2 ≤ q) && st.1 == (q, r) && st.2.rowsRev.all (c.andRows.contains ·) &&
    st.2.mulRowsRev.all (c.mulRows.contains ·)

/-- The quotient and remainder words of a checked division hold `divRun` of its operands in every
satisfying witness. -/
theorem divOk_holds {c : SlabCircuit} {q r n d : Nat} (h : divOk c q r n d = true)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hs : c.Sat pubIo w) :
    [q, r].map w = divRun ([n, d].map w) := by
  unfold divOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hqr⟩, hrows⟩, hmuls⟩ := h
  have hsat : ((SlabDiv.divW n d).run { nextWord := q - 2 }).2.RowsSat w :=
    ⟨fun x hx => hs.2.2.1 x (List.mem_append.2 (.inr (hrows x hx))),
     fun x hx => hs.2.2.2.1 x (hmuls x hx)⟩
  have := (SlabDiv.divW_sound w n d).hold _ hsat
  rw [hqr] at this
  simp only [List.map_cons, List.map_nil, divRun, this.1, this.2]

/-! ## Steps -/

/-- One definition, resolved: a defining row, or a function from input words to output words. -/
inductive Step where
  | row (dst : Nat) (r : SlabAndRow)
  | carry (dst : Nat) (A B cin : SlabLin) (r : SlabAndRow)
  | call (run : List (BitVec 64) → List (BitVec 64)) (ins outs : List Nat)
  | mul (lo hi : Nat) (r : SlabMul64Row)
  | mcarry (dst m : Nat) (A B : SlabLin) (M K : BitVec 64) (rc rm : SlabAndRow)
  | ladd (dst a b : Nat) (K cin : BitVec 64) (r : SlabAndRow)
  | read (dst : Nat) (addr : SlabLin) (rows : List (List (BitVec 64)))
  | sum (dst : Nat) (r : SlabAndRow)

def Step.dsts : Step → List Nat
  | .row dst _ => [dst]
  | .carry dst .. => [dst]
  | .mul lo hi _ => [lo, hi]
  | .call _ _ outs => outs
  | .mcarry dst .. => [dst]
  | .ladd dst .. => [dst]
  | .read dst .. => [dst]
  | .sum dst _ => [dst]

def Step.reads : Step → List Nat
  | .row dst r => rowReads dst r
  | .carry _ A B cin _ => linWords A ++ linWords B ++ linWords cin
  | .call _ ins _ => ins
  | .mul _ _ r => linWords r.lhs ++ linWords r.rhs
  | .mcarry _ _ A B .. => linWords A ++ linWords B
  | .ladd _ a b .. => [a, b]
  | .read _ addr _ => linWords addr
  | .sum dst r => linWords (dropWord dst r.a) ++ linWords (dropWord dst r.b) ++ linWords (dropWord dst r.c)

def Step.wf : Step → Bool
  | .row dst r => rowDefines dst r
  | .carry dst A B cin r => rowCarries dst A B cin r
  | .mul lo hi r => mulDefines lo hi r
  | .call .. => true
  | .read .. => true
  | .sum dst r => sumDefines dst r
  | .mcarry dst m A B M K rc rm => rowMCarries dst m A B M K rc rm
  | .ladd dst a b K cin r => laddRow a b K cin dst == r && cin &&& ~~~lane16Ones == 0#64

/-- What a step says of a witness. -/
def Step.Holds (w : Nat → BitVec 64) : Step → Prop
  | .row _ r => r.Sat w
  | .carry _ _ _ _ r => r.Sat w
  | .call run ins outs => outs.map w = run (ins.map w)
  | .mul _ _ r => r.Sat w
  | .mcarry _ _ _ _ _ _ rc rm => rc.Sat w ∧ rm.Sat w
  | .ladd _ _ _ _ _ r => r.Sat w
  | .sum _ r => r.Sat w
  | .read dst addr rows => w dst = (rows.getD (addr.eval w).toNat []).getD 0 0#64

def Step.exec (w : Nat → BitVec 64) : Step → Nat → BitVec 64
  | .row dst r => upd w dst (rowVal dst r w)
  | .carry dst A B cin _ => upd w dst (carryWord (A.eval w) (B.eval w) ((cin.eval w).getLsbD 0))
  | .call run ins outs => updMany w outs (run (ins.map w))
  | .mul lo hi r => upd (upd w lo (mulLo r w)) hi (mulHi r w)
  | .mcarry dst _ A B M K _ _ => upd w dst (mcWord (A.eval w) (B.eval w) M K)
  | .ladd dst a b K cin _ => upd w dst (laddWord (w a) (w b ^^^ K) cin)
  | .sum dst r => upd w dst (sumWord ((dropWord dst r.a).eval w) ((dropWord dst r.b).eval w) ((dropWord dst r.c).eval w))
  | .read dst addr rows => upd w dst ((rows.getD (addr.eval w).toNat []).getD 0 0#64)

def runSteps : List Step → (Nat → BitVec 64) → Nat → BitVec 64
  | [], w => w
  | s :: ss, w => runSteps ss (s.exec w)

def insAll (m : Std.HashSet Nat) (l : List Nat) : Std.HashSet Nat := l.foldl (fun m i => m.insert i) m

/-- Each step is well formed and reads only words in `known` or defined by a step before it. -/
def stepsOk : Std.HashSet Nat → List Step → Bool
  | _, [] => true
  | known, s :: ss => s.wf && s.reads.all known.contains && stepsOk (insAll known s.dsts) ss

/-- The words known after the steps. -/
def knownAfter : Std.HashSet Nat → List Step → Std.HashSet Nat
  | known, [] => known
  | known, s :: ss => knownAfter (insAll known s.dsts) ss

theorem contains_insAll : ∀ (l : List Nat) (m : Std.HashSet Nat) (a : Nat),
    (insAll m l).contains a = true → a ∈ l ∨ m.contains a = true
  | [], _, _, h => .inr h
  | i :: l, m, a, h => by
    rcases contains_insAll l (m.insert i) a h with h1 | h1
    · exact .inl (List.mem_cons_of_mem _ h1)
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
      · exact .inl (by simp only [beq_iff_eq] at h2; exact h2 ▸ List.mem_cons_self ..)
      · exact .inr h2

theorem updMany_map (w0 w : Nat → BitVec 64) : ∀ (outs : List Nat) (cur : Nat → BitVec 64) (j : Nat),
    updMany cur outs (outs.map w) j = if j ∈ outs then w j else cur j
  | [], _, _ => by simp [updMany]
  | i :: outs, cur, j => by
    simp only [List.map_cons, updMany]
    rw [updMany_map w0 w outs (upd cur i (w i)) j]
    by_cases h1 : j ∈ outs
    · simp [h1]
    · by_cases h2 : j = i
      · subst h2
        simp [h1, upd]
      · simp [h1, h2, upd]

/-- **Running the steps reproduces a witness.** If every step holds of `w` and the starting
words agree with `w` on `known`, the run agrees with `w` on every word known after the steps. -/
theorem runSteps_eq (w : Nat → BitVec 64) : ∀ (ss : List Step) (known : Std.HashSet Nat)
    (cur : Nat → BitVec 64), stepsOk known ss = true → (∀ s ∈ ss, s.Holds w) →
    (∀ i, known.contains i = true → cur i = w i) →
    ∀ i, (knownAfter known ss).contains i = true → runSteps ss cur i = w i
  | [], _, _, _, _, hk => fun i hi => hk i hi
  | s :: ss, known, cur, hok, hh, hk => by
    simp only [stepsOk, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨hwf, hreads⟩, hrest⟩ := hok
    have hs := hh s (List.mem_cons_self ..)
    have hnext : ∀ i, (insAll known s.dsts).contains i = true → s.exec cur i = w i := by
      intro i hi
      cases s with
      | row dst r =>
        have hval : rowVal dst r cur = w dst := by
          rw [rowVal_congr hwf (fun j hj => hk j (hreads j hj))]
          exact ((rowDefines_sat hwf w).1 hs).symm
        show upd cur dst (rowVal dst r cur) i = w i
        unfold upd
        by_cases hid : i = dst
        · simp [hid, hval]
        · simp only [hid, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd (List.mem_singleton.1 h1) hid
          · exact hk i h1
      | carry dst A B cin r =>
        have hA : A.eval cur = A.eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inl (List.mem_append.2 (.inl hj)))))
        have hB : B.eval cur = B.eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inl (List.mem_append.2 (.inr hj)))))
        have hC : cin.eval cur = cin.eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inr hj)))
        have hval : carryWord (A.eval cur) (B.eval cur) ((cin.eval cur).getLsbD 0) = w dst := by
          rw [hA, hB, hC]
          exact (carry_unique hwf w hs).symm
        show upd cur dst (carryWord (A.eval cur) (B.eval cur) ((cin.eval cur).getLsbD 0)) i = w i
        unfold upd
        by_cases hid : i = dst
        · subst hid
          simp only [↓reduceIte]
          exact hval
        · simp only [hid, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd (List.mem_singleton.1 h1) hid
          · exact hk i h1
      | call run ins outs =>
        have hin : ins.map cur = ins.map w := List.map_congr_left fun j hj => hk j (hreads j hj)
        have hs' : outs.map w = run (ins.map w) := hs
        show updMany cur outs (run (ins.map cur)) i = w i
        rw [hin, ← hs', updMany_map cur w]
        by_cases hio : i ∈ outs
        · simp [hio]
        · simp only [hio, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd h1 hio
          · exact hk i h1
      | mul lo hw r =>
        simp only [Step.wf, mulDefines, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hwf
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hne⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hwf
        obtain ⟨hL, hH⟩ := mul_unique (bareWord?_eq hlo) (bareWord?_eq hhi) hs
        obtain ⟨hL', hH'⟩ := mulLo_congr (r := r) (w := cur) (w' := w) fun j hj => hk j (hreads j hj)
        show upd (upd cur lo (mulLo r cur)) hw (mulHi r cur) i = w i
        unfold upd
        by_cases h2 : i = hw
        · subst h2; simp only [↓reduceIte]; rw [hH', ← hH]
        · simp only [h2, ↓reduceIte]
          by_cases h1 : i = lo
          · subst h1; simp only [↓reduceIte]; rw [hL', ← hL]
          · simp only [h1, ↓reduceIte]
            rcases contains_insAll _ _ _ hi with h3 | h3
            · simp only [Step.dsts, List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with h3 | h3
              · exact absurd h3 h1
              · exact absurd h3 h2
            · exact hk i h3
      | mcarry dst m A B M K rc rm =>
        have hA : A.eval cur = A.eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inl hj)))
        have hB : B.eval cur = B.eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inr hj)))
        have hval : mcWord (A.eval cur) (B.eval cur) M K = w dst := by
          rw [hA, hB]
          exact (mcarry_unique hwf w hs.1 hs.2).symm
        show upd cur dst (mcWord (A.eval cur) (B.eval cur) M K) i = w i
        unfold upd
        by_cases hid : i = dst
        · subst hid
          simp only [↓reduceIte]
          exact hval
        · simp only [hid, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd (List.mem_singleton.1 h1) hid
          · exact hk i h1
      | ladd dst a b K cin r =>
        simp only [Step.wf, Bool.and_eq_true, beq_iff_eq] at hwf
        obtain ⟨rfl, hcin⟩ := hwf
        have hA : cur a = w a := hk a (hreads a (by simp [Step.reads]))
        have hB : cur b = w b := hk b (hreads b (by simp [Step.reads]))
        have hval : laddWord (cur a) (cur b ^^^ K) cin = w dst := by
          rw [hA, hB]
          exact (ladd_unique hcin w hs).symm
        show upd cur dst (laddWord (cur a) (cur b ^^^ K) cin) i = w i
        unfold upd
        by_cases hid : i = dst
        · subst hid
          simp only [↓reduceIte]
          exact hval
        · simp only [hid, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd (List.mem_singleton.1 h1) hid
          · exact hk i h1
      | sum dst r =>
        have hA : (dropWord dst r.a).eval cur = (dropWord dst r.a).eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inl (List.mem_append.2 (.inl hj)))))
        have hB : (dropWord dst r.b).eval cur = (dropWord dst r.b).eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inl (List.mem_append.2 (.inr hj)))))
        have hC : (dropWord dst r.c).eval cur = (dropWord dst r.c).eval w := eval_congr fun j hj =>
          hk j (hreads j (List.mem_append.2 (.inr hj)))
        have hval := (sum_unique hwf w hs).symm
        rw [← hA, ← hB, ← hC] at hval
        show upd cur dst (sumWord ((dropWord dst r.a).eval cur) ((dropWord dst r.b).eval cur) ((dropWord dst r.c).eval cur)) i = w i
        unfold upd
        by_cases hid : i = dst
        · subst hid
          simp only [↓reduceIte]
          exact hval
        · simp only [hid, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd (List.mem_singleton.1 h1) hid
          · exact hk i h1
      | read dst addr rows =>
        have hA : addr.eval cur = addr.eval w := eval_congr fun j hj => hk j (hreads j hj)
        have hval : (rows.getD (addr.eval cur).toNat []).getD 0 0#64 = w dst := by rw [hA]; exact hs.symm
        show upd cur dst ((rows.getD (addr.eval cur).toNat []).getD 0 0#64) i = w i
        unfold upd
        by_cases hid : i = dst
        · subst hid
          simp only [↓reduceIte]
          exact hval
        · simp only [hid, ↓reduceIte]
          rcases contains_insAll _ _ _ hi with h1 | h1
          · exact absurd (List.mem_singleton.1 h1) hid
          · exact hk i h1
    exact runSteps_eq w ss _ _ hrest (fun t ht => hh t (List.mem_cons_of_mem _ ht)) hnext

/-! ## The definitions of a circuit -/

/-- The step of a carry row: its operands and carry in read off `carryRow`'s shape (`c` is
`dst`, `dst ≪ 1`, then the carry in; `a` and `b` end in `dst ≪ 1` and the carry in). `Step.wf`
checks them. -/
def carryStep (dst : Nat) (r : SlabAndRow) : Step :=
  let cin : SlabLin := ⟨r.c.constWord, r.c.terms.drop 2⟩
  let cut := fun (l : SlabLin) =>
    (⟨l.constWord ^^^ cin.constWord, l.terms.take (l.terms.length - 1 - cin.terms.length)⟩ : SlabLin)
  .carry dst (cut r.a) (cut r.b) cin r

/-- The step of a carry row `rc` of `dst` whose carry in is `(m ≪ 1) ⊕ K`, with its mask row
`rm`: the operands are the row's sides without their last term (`m ≪ 1`) and constant `K` (the
constant of `rc.c`), the mask the constant of `rm.b`. `Step.wf` checks them. -/
def mcarryStep (dst m : Nat) (rc rm : SlabAndRow) : Step :=
  let K := rc.c.constWord
  let cut := fun (l : SlabLin) => (⟨l.constWord ^^^ K, l.terms.take (l.terms.length - 1)⟩ : SlabLin)
  .mcarry dst m (cut rc.a) (cut rc.b) rm.b.constWord K rc rm

/-- The step of a one-row lane adder `r` of `dst`: the operand words are the first terms of its
`b` and `a` sides, `K`'s bits below each lane's top from the constant of `a` (`sll16 K`) and its
lanes' top bits and the carry in from the constant of `c` (`sll16 K ⊕ K ⊕ cin`). `Step.wf` checks
them by rebuilding the row. -/
def laddStep (dst : Nat) (r : SlabAndRow) : Step :=
  let ac := r.a.constWord
  let K := ((ac >>> 1) &&& lane16Mask) ||| ((r.c.constWord ^^^ ac) &&& ~~~lane16Mask)
  .ladd dst ((r.b.terms.head?.map (·.1)).getD 0) ((r.a.terms.head?.map (·.1)).getD 0) K
    (r.c.constWord ^^^ ac ^^^ K) r

/-- What determines a word: row `idx` of the circuit's AND rows determines `dst`, row `idx` is
the carry row of `dst`, instance
`inst` of family `fam` of call block `block` determines its output words, multiplication row
`idx` determines its two result words, a one-word division of `n` by `d` determines its
quotient `q` and remainder `r` (`wdiv`: of the two words `hi`, `lo` by `d`), or row `idx` is the carry row of `dst` whose carry in is its
masked carries `m`, row `midx` the mask row (`mcarry`; `bmcarry` for template rows `j`, `jm` of
one instance of a uniform block), or row `idx` is the one-row lane adder of `dst`
(`ladd`; `bladd` for template row `j` of one instance), or read `idx` of a public table gives `dst`
the first word of its entry, or row `idx` determines the sum `dst` it has on both sides under `≪ 1`
(`sumDefines`; `bsum` for template row `j` of one instance). -/
inductive Def where
  | row (dst idx : Nat)
  | carry (dst idx : Nat)
  | call (block fam inst : Nat)
  | brow (dst block inst j : Nat)
  | bcarry (dst block inst j : Nat)
  | mul (idx : Nat)
  | div (q r n d : Nat)
  | wdiv (q r hi lo d : Nat)
  | mcarry (dst m idx midx : Nat)
  | bmcarry (dst m block inst j jm : Nat)
  | ladd (dst idx : Nat)
  | bladd (dst block inst j : Nat)
  | read (dst idx : Nat)
  | sum (dst idx : Nat)
  | bsum (dst block inst j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The result words of a multiplication row whose result forms are bare words. -/
def mulOut (r : SlabMul64Row) : Option (Nat × Nat) :=
  match bareWord? r.lo, bareWord? r.hi with
  | some lo, some hi => some (lo, hi)
  | _, _ => none

/-- The function of each call block that is one, by block index. -/
abbrev Fns := Nat → Option (List (BitVec 64) → List (BitVec 64))

/-- Each function given for a block is what the block's coprocessor enforces: its relation
determines the outputs. Who discharges it: the coprocessor's own module (`KeccakCall.fns_ok`). -/
def FnOk (c : Circuit) (fn : Fns) : Prop :=
  ∀ k b run, c.calls[k]? = some b → fn k = some run → ∀ i o, b.co.Rel i o → o = run i

/-- `FnOk` for the witnesses whose output words are canonical (`canon k` of block `k`'s output
words): for a coprocessor whose relation fixes only part of its output words (an `arx` block fixes
their low `width` bits), the function gives the canonical outputs. Who discharges it: the
coprocessor's module (`SlabRunArx.arxFns_ok`). -/
def FnOkOn (c : Circuit) (fn : Fns) (canon : Nat → List (BitVec 64) → Prop) : Prop :=
  ∀ k b run, c.calls[k]? = some b → fn k = some run → ∀ i o, b.co.Rel i o → canon k o → o = run i

/-- Every instance of call block `k` has output words `canon k` accepts. -/
def Circuit.Canon (c : Circuit) (canon : Nat → List (BitVec 64) → Prop) (w : Nat → BitVec 64) : Prop :=
  ∀ k b, c.calls[k]? = some b → ∀ fam ∈ b.families, ∀ r, r < fam.count → canon k ((fam.outWords r).map w)

theorem FnOk.on {c : Circuit} {fn : Fns} (h : FnOk c fn) : FnOkOn c fn fun _ _ => True :=
  fun k b run hb hr i o hrel _ => h k b run hb hr i o hrel

/-- Template row `j` of instance `i` of uniform block `k`, read in that instance. -/
def Circuit.blockRow (c : Circuit) (k i j : Nat) : Option SlabAndRow :=
  match c.base.blocks[k]? with
  | some b => if i < b.count then (b.templateAndRows[j]?).map (b.instAnd i) else none
  | none => none

theorem Circuit.blockRow_mem {c : Circuit} {k i j : Nat} {r : SlabAndRow} (h : c.blockRow k i j = some r) :
    r ∈ c.base.allAndRows := by
  unfold Circuit.blockRow at h
  split at h
  · rename_i b hb
    split at h
    · rename_i hi
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨b, List.mem_of_getElem? hb,
        List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨t, List.mem_of_getElem? ht, rfl⟩⟩⟩))
    · cases h
  · cases h

/-- Read `idx` as the definition of `dst`: its table is public and the first word it returns is `dst`. -/
def readStep (c : SlabCircuit) (dst idx : Nat) : Option Step :=
  match c.shoutReads[idx]? with
  | some ⟨tid, addr, v :: _⟩ =>
    match c.shoutTables[tid]? with
    | some ⟨_, _, .publicTable rows⟩ => if bareWord? v = some dst then some (.read dst addr rows) else none
    | _ => none
  | _ => none

theorem readStep_holds {c : SlabCircuit} {dst idx : Nat} {s : Step} (h : readStep c dst idx = some s)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hs : c.Sat pubIo w) : s.Holds w := by
  unfold readStep at h
  split at h
  · rename_i tid addr v vs hr
    split at h
    · rename_i ab tw rows ht
      split at h
      · rename_i hv
        cases h
        obtain ⟨d, e, _, _, hval⟩ := hs.2.2.2.2 _ (List.mem_append.2 (.inr (List.mem_of_getElem? hr)))
        have e : c.shoutTables[tid]? = some d := e
        rw [ht] at e
        cases e
        have h0 := hval 0 (by simp)
        have h0 : v.eval w = (rows.getD (addr.eval w).toNat []).getD 0 0#64 := h0
        rw [bareWord?_eq hv, eval_word] at h0
        exact h0
      · cases h
    · cases h
  · cases h

def Circuit.step (c : Circuit) (fn : Fns) : Def → Option Step
  | .read dst idx => readStep c.base dst idx
  | .row dst idx => (c.base.andRows[idx]?).map (Step.row dst)
  | .carry dst idx => (c.base.andRows[idx]?).map (carryStep dst)
  | .call k f r =>
    match c.calls[k]?, fn k with
    | some b, some run =>
      match b.families[f]? with
      | some fam => if r < fam.count then some (.call run (fam.inWords r) (fam.outWords r)) else none
      | none => none
    | _, _ => none
  | .brow dst k i j => (c.blockRow k i j).map (Step.row dst)
  | .bcarry dst k i j => (c.blockRow k i j).map (carryStep dst)
  | .mul idx =>
    match c.base.mulRows[idx]? with
    | some r => (mulOut r).map fun p => .mul p.1 p.2 r
    | none => none
  | .div q r n d => if divOk c.base q r n d then some (.call divRun [n, d] [q, r]) else none
  | .wdiv q r hi lo d => if SlabDivWide.wdivOk c.base q r hi lo d then some (.call SlabDivWide.wdivRun [hi, lo, d] [q, r]) else none
  | .mcarry dst m idx midx =>
    match c.base.andRows[idx]?, c.base.andRows[midx]? with
    | some rc, some rm => some (mcarryStep dst m rc rm)
    | _, _ => none
  | .bmcarry dst m k i j jm =>
    match c.blockRow k i j, c.blockRow k i jm with
    | some rc, some rm => some (mcarryStep dst m rc rm)
    | _, _ => none
  | .ladd dst idx => (c.base.andRows[idx]?).map (laddStep dst)
  | .sum dst idx => (c.base.andRows[idx]?).map (Step.sum dst)
  | .bsum dst k i j => (c.blockRow k i j).map (Step.sum dst)
  | .bladd dst k i j => (c.blockRow k i j).map (laddStep dst)

def Circuit.steps (c : Circuit) (fn : Fns) : List Def → Option (List Step)
  | [] => some []
  | d :: ds =>
    match c.step fn d, Circuit.steps c fn ds with
    | some s, some ss => some (s :: ss)
    | _, _ => none

theorem Circuit.step_holds (c : Circuit) (fn : Fns) {canon : Nat → List (BitVec 64) → Prop}
    (hfn : FnOkOn c fn canon) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w)
    (hcan : c.Canon canon w) (d : Def) (s : Step) (h : c.step fn d = some s) : s.Holds w := by
  cases d with
  | row dst idx =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (List.mem_append.2 (.inr (List.mem_of_getElem? hr)))
  | carry dst idx =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (List.mem_append.2 (.inr (List.mem_of_getElem? hr)))
  | call k f r =>
    simp only [Circuit.step] at h
    split at h
    · rename_i b run hb hrun
      split at h
      · rename_i fam hfam
        split at h
        · rename_i hr
          cases h
          have hrel := hs.2 b (List.mem_of_getElem? hb) fam (List.mem_of_getElem? hfam) r hr
          exact hfn k b run hb hrun _ _ hrel (hcan k b hb fam (List.mem_of_getElem? hfam) r hr)
        · cases h
      · cases h
    · cases h
  | brow dst k i j =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (Circuit.blockRow_mem hr)
  | bcarry dst k i j =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (Circuit.blockRow_mem hr)
  | mul idx =>
    simp only [Circuit.step] at h
    split at h
    · rename_i r hr
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hs.1.2.2.2.1 r (List.mem_of_getElem? hr)
    · cases h
  | div q r n d =>
    simp only [Circuit.step] at h
    split at h
    · rename_i hd
      cases h
      exact divOk_holds hd hs.1
    · cases h
  | wdiv q r hi lo d =>
    simp only [Circuit.step] at h
    split at h
    · rename_i hd
      cases h
      exact SlabDivWide.wdivOk_holds hd hs.1
    · cases h
  | mcarry dst m idx midx =>
    simp only [Circuit.step] at h
    split at h
    · rename_i rc rm h1 h2
      cases h
      exact ⟨hs.1.2.2.1 rc (List.mem_append.2 (.inr (List.mem_of_getElem? h1))),
        hs.1.2.2.1 rm (List.mem_append.2 (.inr (List.mem_of_getElem? h2)))⟩
    · cases h
  | bmcarry dst m k i j jm =>
    simp only [Circuit.step] at h
    split at h
    · rename_i rc rm h1 h2
      cases h
      exact ⟨hs.1.2.2.1 rc (Circuit.blockRow_mem h1), hs.1.2.2.1 rm (Circuit.blockRow_mem h2)⟩
    · cases h
  | ladd dst idx =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (List.mem_append.2 (.inr (List.mem_of_getElem? hr)))
  | read dst idx => exact readStep_holds h hs.1
  | sum dst idx =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (List.mem_append.2 (.inr (List.mem_of_getElem? hr)))
  | bsum dst k i j =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (Circuit.blockRow_mem hr)
  | bladd dst k i j =>
    simp only [Circuit.step, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hs.1.2.2.1 r (Circuit.blockRow_mem hr)

theorem Circuit.steps_hold (c : Circuit) (fn : Fns) {canon : Nat → List (BitVec 64) → Prop}
    (hfn : FnOkOn c fn canon) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w)
    (hcan : c.Canon canon w) : ∀ (ds : List Def) (ss : List Step),
    c.steps fn ds = some ss → ∀ s ∈ ss, s.Holds w
  | [], ss, h => by
    simp only [Circuit.steps, Option.some.injEq] at h
    subst h
    intro s hs'
    cases hs'
  | d :: ds, ss, h => by
    simp only [Circuit.steps] at h
    split at h
    · rename_i s0 ss0 h1 h2
      cases h
      intro s hs'
      rcases List.mem_cons.1 hs' with rfl | hm
      · exact c.step_holds fn hfn pubIo w hs hcan d _ h1
      · exact Circuit.steps_hold c fn hfn pubIo w hs hcan ds ss0 h2 s hm
    · cases h

/-- What `run` needs: the definitions resolve, are in an order that reads only inputs and
earlier definitions, and reach every word of the circuit. -/
def Circuit.runOk (c : Circuit) (fn : Fns) (inputs : List Nat) (ds : List Def) : Bool :=
  match c.steps fn ds with
  | some ss =>
    let known := insAll {} inputs
    stepsOk known ss &&
      let after := knownAfter known ss
      (List.range c.base.numWords).all after.contains
  | none => false

/-- The witness the definitions compute from the input words of `w0`. -/
def Circuit.run (c : Circuit) (fn : Fns) (ds : List Def) (w0 : Nat → BitVec 64) : Nat → BitVec 64 :=
  match c.steps fn ds with
  | some ss => runSteps ss w0
  | none => w0

/-- **Running a circuit's definitions gives its canonical witness.** For every satisfying witness
`w` whose call outputs are canonical (`Canon`), the run from any `w0` that agrees with `w` on the
inputs is `w` on every word of the circuit. Who discharges `hfn`: the coprocessors' modules
(`SlabRunArx.arxFns_ok`); `hok`: the emitter, which writes the definitions only when
`Circuit.runOkFast` accepts them (`runOk_of_fast`). -/
theorem Circuit.run_eq_on (c : Circuit) (fn : Fns) {canon : Nat → List (BitVec 64) → Prop}
    (hfn : FnOkOn c fn canon) (inputs : List Nat) (ds : List Def) (hok : c.runOk fn inputs ds = true)
    (pubIo : List (BitVec 64)) (w w0 : Nat → BitVec 64) (hs : c.Sat pubIo w) (hcan : c.Canon canon w)
    (hw0 : ∀ i ∈ inputs, w0 i = w i) : ∀ k, k < c.base.numWords → c.run fn ds w0 k = w k := by
  unfold Circuit.runOk at hok
  unfold Circuit.run
  cases hss : c.steps fn ds with
  | none => simp [hss] at hok
  | some ss =>
    simp only [hss, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    intro k hk
    refine runSteps_eq w ss (insAll {} inputs) w0 hok.1
      (c.steps_hold fn hfn pubIo w hs hcan ds ss hss) ?_ k (hok.2 k hk)
    intro i hi
    rcases contains_insAll _ _ _ hi with h1 | h1
    · exact hw0 i h1
    · simp at h1

/-- **Running a circuit's definitions gives its witness.** For every satisfying witness `w`,
the run from any `w0` that agrees with `w` on the inputs is `w` on every word of the circuit. -/
theorem Circuit.run_eq (c : Circuit) (fn : Fns) (hfn : FnOk c fn) (inputs : List Nat)
    (ds : List Def) (hok : c.runOk fn inputs ds = true) (pubIo : List (BitVec 64))
    (w w0 : Nat → BitVec 64) (hs : c.Sat pubIo w) (hw0 : ∀ i ∈ inputs, w0 i = w i) :
    ∀ k, k < c.base.numWords → c.run fn ds w0 k = w k :=
  c.run_eq_on fn hfn.on inputs ds hok pubIo w w0 hs (fun _ _ _ _ _ _ _ => trivial) hw0

/-! ## Checking an order of millions of definitions

`runOk` reads rows by list index and builds the whole step list. `runOkFast` reads them from
arrays made once (`Circuit.ix`: `ix_step`, the same steps) and checks each step as it resolves
it, in one tail-recursive pass (`Ix.check`); `runOk_of_fast` says it implies `runOk`. -/

def narrowOk (ix : SlabDivWide.RowLookup) (q r n d : Nat) : Bool :=
  let st := (SlabDiv.divW n d).run { nextWord := q - 2 }
  decide (2 ≤ q) && st.1 == (q, r) && st.2.rowsRev.all ix.row && st.2.mulRowsRev.all ix.mul

theorem narrowOk_eq (c : SlabCircuit) : narrowOk (SlabDivWide.lookup c).get = divOk c := rfl

/-- A circuit's rows, blocks, call blocks and multiplication rows as arrays. -/
structure Circuit.Ix where
  c : Circuit
  rows : Array SlabAndRow
  blocks : Array (UniformRowBlock × Array SlabAndRow)
  calls : Array (CallBlock × Array Family)
  muls : Array SlabMul64Row
  divRows : Thunk SlabDivWide.RowLookup

def Circuit.ix (c : Circuit) : Circuit.Ix where
  c := c
  rows := c.base.andRows.toArray
  blocks := (c.base.blocks.map fun b => (b, b.templateAndRows.toArray)).toArray
  calls := (c.calls.map fun b => (b, b.families.toArray)).toArray
  muls := c.base.mulRows.toArray
  divRows := SlabDivWide.lookup c.base

def Circuit.Ix.blockRow (x : Circuit.Ix) (k i j : Nat) : Option SlabAndRow :=
  match x.blocks[k]? with
  | some (b, ts) => if i < b.count then (ts[j]?).map (b.instAnd i) else none
  | none => none

/-- `Circuit.step`, reading the arrays. -/
def Circuit.Ix.step (x : Circuit.Ix) (fn : Fns) : Def → Option Step
  | .read dst idx => readStep x.c.base dst idx
  | .row dst idx => (x.rows[idx]?).map (Step.row dst)
  | .carry dst idx => (x.rows[idx]?).map (carryStep dst)
  | .call k f r =>
    match x.calls[k]?, fn k with
    | some (_, fams), some run =>
      match fams[f]? with
      | some fam => if r < fam.count then some (.call run (fam.inWords r) (fam.outWords r)) else none
      | none => none
    | _, _ => none
  | .brow dst k i j => (x.blockRow k i j).map (Step.row dst)
  | .bcarry dst k i j => (x.blockRow k i j).map (carryStep dst)
  | .mul idx =>
    match x.muls[idx]? with
    | some r => (mulOut r).map fun p => .mul p.1 p.2 r
    | none => none
  | .div q r n d => if narrowOk x.divRows.get q r n d then some (.call divRun [n, d] [q, r]) else none
  | .wdiv q r hi lo d => if SlabDivWide.wideOk x.divRows.get q r hi lo d then some (.call SlabDivWide.wdivRun [hi, lo, d] [q, r]) else none
  | .mcarry dst m idx midx =>
    match x.rows[idx]?, x.rows[midx]? with
    | some rc, some rm => some (mcarryStep dst m rc rm)
    | _, _ => none
  | .bmcarry dst m k i j jm =>
    match x.blockRow k i j, x.blockRow k i jm with
    | some rc, some rm => some (mcarryStep dst m rc rm)
    | _, _ => none
  | .ladd dst idx => (x.rows[idx]?).map (laddStep dst)
  | .sum dst idx => (x.rows[idx]?).map (Step.sum dst)
  | .bsum dst k i j => (x.blockRow k i j).map (Step.sum dst)
  | .bladd dst k i j => (x.blockRow k i j).map (laddStep dst)

theorem Circuit.ix_blockRow (c : Circuit) (k i j : Nat) : c.ix.blockRow k i j = c.blockRow k i j := by
  simp only [Circuit.Ix.blockRow, Circuit.blockRow, Circuit.ix, List.getElem?_toArray, List.getElem?_map]
  cases c.base.blocks[k]? <;> simp

theorem Circuit.ix_step (c : Circuit) (fn : Fns) (d : Def) : c.ix.step fn d = c.step fn d := by
  cases d with
  | call k f r =>
    simp only [Circuit.Ix.step, Circuit.step, Circuit.ix, List.getElem?_toArray, List.getElem?_map]
    cases c.calls[k]? <;> cases fn k <;> simp
  | brow => simp only [Circuit.Ix.step, Circuit.step, Circuit.ix_blockRow]
  | bcarry => simp only [Circuit.Ix.step, Circuit.step, Circuit.ix_blockRow]
  | bmcarry => simp only [Circuit.Ix.step, Circuit.step, Circuit.ix_blockRow]
  | bladd => simp only [Circuit.Ix.step, Circuit.step, Circuit.ix_blockRow]
  | bsum => simp only [Circuit.Ix.step, Circuit.step, Circuit.ix_blockRow]
  | div => rfl
  | wdiv => rfl
  | read => rfl
  | _ => simp [Circuit.Ix.step, Circuit.step, Circuit.ix, List.getElem?_toArray]

/-- Resolve and check each definition in turn, adding its words to `known`; the words known at
the end, or `none` at the first definition that does not resolve or reads an unknown word. -/
def Circuit.Ix.check (x : Circuit.Ix) (fn : Fns) : Std.HashSet Nat → List Def → Option (Std.HashSet Nat)
  | known, [] => some known
  | known, d :: ds =>
    match x.step fn d with
    | some s => if s.wf && s.reads.all known.contains then x.check fn (insAll known s.dsts) ds else none
    | none => none

theorem Circuit.ix_check (c : Circuit) (fn : Fns) : ∀ (known : Std.HashSet Nat) (ds : List Def)
    (after : Std.HashSet Nat), c.ix.check fn known ds = some after →
    ∃ ss, c.steps fn ds = some ss ∧ stepsOk known ss = true ∧ knownAfter known ss = after
  | known, [], after, h => by
    simp only [Circuit.Ix.check, Option.some.injEq] at h
    exact ⟨[], rfl, rfl, h⟩
  | known, d :: ds, after, h => by
    simp only [Circuit.Ix.check] at h
    split at h
    · rename_i s hs
      rw [Circuit.ix_step] at hs
      split at h
      · rename_i hok
        obtain ⟨ss, h1, h2, h3⟩ := Circuit.ix_check c fn _ ds after h
        refine ⟨s :: ss, ?_, ?_, h3⟩
        · simp only [Circuit.steps, hs, h1]
        · simp only [stepsOk, hok, h2, Bool.and_self]
      · cases h
    · cases h

/-- `runOk`, checked in one pass over arrays. -/
def Circuit.runOkFast (c : Circuit) (fn : Fns) (inputs : List Nat) (ds : List Def) : Bool :=
  match c.ix.check fn (insAll {} inputs) ds with
  | some after => (List.range c.base.numWords).all after.contains
  | none => false

theorem Circuit.runOk_of_fast {c : Circuit} {fn : Fns} {inputs : List Nat} {ds : List Def}
    (h : c.runOkFast fn inputs ds = true) : c.runOk fn inputs ds = true := by
  unfold Circuit.runOkFast at h
  split at h
  · rename_i after hc
    obtain ⟨ss, h1, h2, h3⟩ := c.ix_check fn _ ds after hc
    simp only [Circuit.runOk, h1, h2, h3, h, Bool.and_self]
  · cases h

/-! ## The coprocessors of a lifted and compacted circuit -/

theorem lift_calls_co {co : Coprocessor} (g : Gadget co) (bases : List Nat) (c : SlabCircuit)
    (c' : Circuit) (h : lift g bases c = some c') : ∀ b ∈ c'.calls, b.co = co := by
  unfold lift at h
  by_cases hok : liftOk g.toSlot bases c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    intro b hb
    obtain rfl := List.mem_singleton.1 hb
    rfl
  · simp [hok] at h

theorem compact_calls_co (c c' : Circuit) (h : c.compact = some c') :
    ∀ b ∈ c'.calls, ∃ b0 ∈ c.calls, b.co = b0.co := by
  unfold Circuit.compact at h
  by_cases hok : c.compactOk = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (show b ∈ c.calls.map (renBlock _) from hb)
    exact ⟨b0, hb0, rfl⟩
  · simp [hok] at h

/-! ## Finding an order -/

/-- The instances of the call blocks: block, family, instance, input words, output words. -/
def Circuit.instances (c : Circuit) : Array (Nat × Nat × Nat × List Nat × List Nat) := Id.run do
  let mut out := #[]
  let mut k := 0
  for b in c.calls do
    let mut f := 0
    for fam in b.families do
      for r in [0:fam.count] do
        out := out.push (k, f, r, fam.inWords r, fam.outWords r)
      f := f + 1
    k := k + 1
  return out

/-- The bare dividends with this mask and output, in row order. -/
private def dividends (rs : List SlabAndRow) : SlabLin × SlabLin → List Nat :=
  fun key => rs.filterMap fun r => if (r.b, r.c) = key then bareWord? r.a else none

-- Prepending from the right preserves duplicates without copying long buckets.
private def bucket (r : SlabAndRow) (m : Std.HashMap (SlabLin × SlabLin) (List Nat)) :=
  match bareWord? r.a with
  | none => m
  | some n => m.insert (r.b, r.c) (n :: m[(r.b, r.c)]?.getD [])

-- Return the table itself. A curried lookup lets the compiler eta-expand
-- the producer and re-run the fold for every product.
private def dividendIndex (rs : List SlabAndRow) := rs.foldr bucket {}

private theorem dividends_eq (rs : List SlabAndRow) (key : SlabLin × SlabLin) :
    dividends rs key = (dividendIndex rs)[key]?.getD [] := by
  unfold dividends dividendIndex
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filterMap_cons, List.foldr_cons, bucket]
    cases h : bareWord? r.a <;> by_cases e : (r.b, r.c) = key <;>
      simp [e, ih, Std.HashMap.getElem?_insert]

/-- Each bare product probes only its matching mask rows. -/
private def Circuit.divisionsWith (c : Circuit) (ix : Thunk SlabDivWide.RowLookup) :
    Array (Nat × Nat × Nat × Nat) := Id.run do
  if c.base.mulRows.isEmpty then return #[]
  let index := dividendIndex c.base.andRows
  let mut out := #[]
  for m in c.base.mulRows do
    match bareWord? m.lhs, bareWord? m.rhs with
    | some q, some d =>
      if 2 ≤ q then
        let key := ((SlabDiv.topMask (q - 2)).not, SlabLin.word (q - 1))
        for n in index[key]?.getD [] do
          if narrowOk ix.get q (q + 1) n d then out := out.push (q, q + 1, n, d)
    | _, _ => pure ()
  return out

def Circuit.divisions (c : Circuit) := c.divisionsWith (SlabDivWide.lookup c.base)

#assert_std_axioms dividends_eq narrowOk_eq

/-- An order of definitions from the words `inputs`, found by a work list: each row, call instance,
multiplication row, division and table read waits on its distinct unknown words, and each word lists who reads
it. When a word becomes known its readers' counts drop; a row with one unknown word that it
defines or carries, or two that are a carry word and its mask (`mcarryStep`), and an instance,
multiplication row or division whose operands are known, is taken. Every row, instance and word is
visited a bounded number of times, so millions of rows are scheduled in one sweep. Its output is
checked by `Circuit.runOk` (`runOkFast`), not trusted. -/
def Circuit.schedule (c : Circuit) (inputs : List Nat) : List Def := Id.run do
  let n := c.base.numWords
  -- every row: the flat rows, then each block's instance rows, with where it came from
  let mut rows : Array (SlabAndRow × Option (Nat × Nat × Nat)) := c.base.andRows.toArray.map (·, none)
  let mut bk := 0
  for b in c.base.blocks do
    for i in [0:b.count] do
      let mut j := 0
      for t in b.templateAndRows do
        rows := rows.push (b.instAnd i t, some (bk, i, j))
        j := j + 1
    bk := bk + 1
  let insts := c.instances
  let muls := c.base.mulRows.toArray
  let ix := SlabDivWide.lookup c.base
  let divs := c.divisionsWith ix
  let wides := SlabDivWide.divisionsWith c.base ix
  let nR := rows.size
  let nI := insts.size
  let nM := muls.size
  let nD := divs.size
  let nW := wides.size
  let looks := c.base.shoutReads.toArray
  let total := nR + nI + nM + nD + nW + looks.size
  -- the mask rows `⟨d, M, m⟩`, by `(d, m)`
  let mut masks : Std.HashMap (Nat × Nat) Nat := {}
  for idx in [0:nR] do
    let r := rows[idx]!.1
    if r.b.terms.isEmpty then
      match bareWord? r.a, bareWord? r.c with
      | some d, some m => if !masks.contains (d, m) then masks := masks.insert (d, m) idx
      | _, _ => pure ()
  -- the distinct words each item reads
  let mut waits : Array (Array Nat) := Array.mkEmpty total
  for (r, _) in rows do waits := waits.push (rowWords r).eraseDups.toArray
  for (_, _, _, ins, _) in insts do waits := waits.push ins.eraseDups.toArray
  for m in muls do waits := waits.push (linWords m.lhs ++ linWords m.rhs).eraseDups.toArray
  for (_, _, nn, dd) in divs do waits := waits.push [nn, dd].eraseDups.toArray
  for (_, _, hi, lo, dd) in wides do waits := waits.push [hi, lo, dd].eraseDups.toArray
  for rd in looks do waits := waits.push (linWords rd.addr).eraseDups.toArray
  -- who reads each word, as offsets into one array
  let mut off : Array Nat := Array.replicate (n + 1) 0
  for ws in waits do
    for x in ws do
      if x < n then off := off.modify (x + 1) (· + 1)
  for x in [0:n] do off := off.set! (x + 1) (off[x + 1]! + off[x]!)
  let mut cur := off
  let mut readers : Array Nat := Array.replicate (off[n]!) 0
  for id in [0:total] do
    for x in waits[id]! do
      if x < n then
        let p := cur[x]!
        readers := readers.set! p id
        cur := cur.set! x (p + 1)
  let mut known : Array Bool := Array.replicate n false
  for i in inputs do
    if i < n then known := known.set! i true
  let mut unk : Array Nat := Array.mkEmpty total
  for ws in waits do
    unk := unk.push (ws.foldl (fun a x => if known.getD x false then a else a + 1) 0)
  -- a row is worth a look with at most two unknown words, anything else with none
  let ready := fun (id u : Nat) => if id < nR then decide (u ≤ 2) else u == 0
  let mut queue : Array Nat := #[]
  for id in [0:total] do
    if ready id unk[id]! then queue := queue.push id
  let mut done : Array Bool := Array.replicate total false
  let mut defs : Array Def := #[]
  let mut head := 0
  let mut fuel := 4 * (total + readers.size) + 4
  while head < queue.size && fuel > 0 do
    fuel := fuel - 1
    let id := queue[head]!
    head := head + 1
    if done[id]! then continue
    let mut newly : List Nat := []
    if id < nR then
      let (r, src) := rows[id]!
      match (waits[id]!).toList.filter fun i => !(known.getD i false) with
      | [] => done := done.set! id true
      | [dst] =>
        if rowDefines dst r then
          defs := defs.push (match src with
            | none => .row dst id
            | some (k, i, j) => .brow dst k i j)
          newly := [dst]
          done := done.set! id true
        else if (carryStep dst r).wf then
          defs := defs.push (match src with
            | none => .carry dst id
            | some (k, i, j) => .bcarry dst k i j)
          newly := [dst]
          done := done.set! id true
        else if (laddStep dst r).wf then
          defs := defs.push (match src with
            | none => .ladd dst id
            | some (k, i, j) => .bladd dst k i j)
          newly := [dst]
          done := done.set! id true
        else if sumDefines dst r then
          defs := defs.push (match src with
            | none => .sum dst id
            | some (k, i, j) => .bsum dst k i j)
          newly := [dst]
          done := done.set! id true
      | [u, v] =>
        -- a carry row whose carry in is its own masked carries
        match r.c.terms with
        | [(d, _), (m, _)] =>
          if (u == d && v == m) || (u == m && v == d) then
            match masks[(d, m)]? with
            | some mi =>
              let (rm, msrc) := rows[mi]!
              let def? : Option Def := match src, msrc with
                | none, none => some (.mcarry d m id mi)
                | some (k, i, j), some (k', i', jm) =>
                  if k == k' && i == i' then some (.bmcarry d m k i j jm) else none
                | _, _ => none
              match def? with
              | some df =>
                if (mcarryStep d m r rm).wf then
                  defs := defs.push df
                  newly := [d]
              | none => pure ()
            | none => pure ()
        | _ => pure ()
      | _ => pure ()
    else if id < nR + nI then
      let (k, f, r, _, outs) := insts[id - nR]!
      defs := defs.push (.call k f r)
      newly := outs
      done := done.set! id true
    else if id < nR + nI + nM then
      let r := muls[id - nR - nI]!
      match mulOut r with
      | some (lo, hi) =>
        if !(known.getD lo false && known.getD hi false) && mulDefines lo hi r then
          defs := defs.push (.mul (id - nR - nI))
          newly := [lo, hi]
      | none => pure ()
      done := done.set! id true
    else if id < nR + nI + nM + nD then
      let (q, r, nn, dd) := divs[id - nR - nI - nM]!
      if !(known.getD q false && known.getD r false) then
        defs := defs.push (.div q r nn dd)
        newly := [q, r]
      done := done.set! id true
    else if id < nR + nI + nM + nD + nW then
      let (q, r, hi, lo, dd) := wides[id - nR - nI - nM - nD]!
      if !(known.getD q false && known.getD r false) then
        defs := defs.push (.wdiv q r hi lo dd)
        newly := [q, r]
      done := done.set! id true
    else
      let idx := id - nR - nI - nM - nD - nW
      match (looks[idx]!.vals.head?).bind bareWord? with
      | some dst =>
        if !known.getD dst false && (readStep c.base dst idx).isSome then
          defs := defs.push (.read dst idx)
          newly := [dst]
      | none => pure ()
      done := done.set! id true
    for x in newly do
      if x < n && !known[x]! then
        known := known.set! x true
        for p in [off[x]!:off[x + 1]!] do
          let j := readers[p]!
          let u := unk[j]! - 1
          unk := unk.set! j u
          if !done[j]! && ready j u then queue := queue.push j
  return defs.toList

private def runDemoBlock : UniformRowBlock :=
  { count := 2, idxBase := 0, refs := [.affine 0 2, .affine 1 2],
    templateAndRows := [SlabAndRow.eqLin (SlabLin.word 1) (SlabLin.word 0)] }

private def runDemo : Circuit := ⟨{ numWords := 4, pubIoWords := [], andRows := [], blocks := [runDemoBlock] }, []⟩

-- Two instances of a one-row block (`w (2 i + 1) = w (2 i)`) are run from their input words.
#guard runDemo.runOk (fun _ => none) [0, 2] (runDemo.schedule [0, 2]) &&
  runDemo.schedule [0, 2] == [.brow 1 0 0 0, .brow 3 0 1 0]

/-- Two public words `n`, `d` and `SlabDiv.divW 0 1`: the quotient is word 4, the remainder 5. -/
private def divDemo : Circuit :=
  ⟨SlabM.build (do let _ ← allocPubWord; let _ ← allocPubWord; let _ ← SlabDiv.divW 0 1; pure ()),
    []⟩

-- Two eligible products with the same mask and two dividends. Both the
-- product order and the mask-row order matter to the scheduler's queue.
#guard Id.run do
  let a := (SlabDiv.divW 0 1).run { nextWord := 3 }
  let b := (SlabDiv.divW 2 1).run { nextWord := 3 }
  let c : Circuit :=
    ⟨{ numWords := 11, pubIoWords := [], andRows := a.2.rowsRev ++ b.2.rowsRev,
       mulRows := a.2.mulRowsRev ++ b.2.mulRowsRev }, []⟩
  return c.divisions == #[(5,6,0,1), (5,6,2,1), (5,6,0,1), (5,6,2,1)]

private def divDemoRun (n d : BitVec 64) : Nat → BitVec 64 :=
  divDemo.run (fun _ => none) (divDemo.schedule [0, 1])
    (fun i => if i = 0 then n else if i = 1 then d else 0#64)

-- The division and its multiplication row are scheduled, every word is reached, and the run
-- gives the quotient and remainder, `0` and `0` for a zero divisor.
#guard divDemo.runOk (fun _ => none) [0, 1] (divDemo.schedule [0, 1]) &&
  (divDemo.schedule [0, 1]).contains (.div 4 5 0 1) && (divDemo.schedule [0, 1]).contains (.mul 0)
#guard divDemoRun 47#64 5#64 4 == 9#64 && divDemoRun 47#64 5#64 5 == 2#64
#guard divDemoRun 47#64 0#64 4 == 0#64 && divDemoRun 47#64 0#64 5 == 0#64
#guard divDemoRun (BitVec.allOnes 64) 3#64 4 == 0x5555555555555555#64

/-- Words `hi`, `lo`, `d` and `SlabDivWide.rows 0 1 2 3`: the quotient is word 4, the remainder 5. -/
private def wdivDemo : Circuit :=
  ⟨{ numWords := 11, pubIoWords := [], andRows := SlabDivWide.rows 0 1 2 3, mulRows := [SlabDivWide.mulRow 2 3] }, []⟩

private def wdivDemoRun (hi lo d : BitVec 64) : Nat → BitVec 64 :=
  wdivDemo.run (fun _ => none) (wdivDemo.schedule [0, 1, 2]) fun i => [hi, lo, d].getD i 0#64

#guard wdivDemo.runOkFast (fun _ => none) [0, 1, 2] (wdivDemo.schedule [0, 1, 2])
-- `(2^64 * 6 + 5) / 7` and what is left; no quotient that is a word; a zero divisor
#guard wdivDemoRun 6#64 5#64 7#64 4 == BitVec.ofNat 64 ((2 ^ 64 * 6 + 5) / 7) && wdivDemoRun 6#64 5#64 7#64 5 == BitVec.ofNat 64 ((2 ^ 64 * 6 + 5) % 7)
#guard wdivDemoRun 7#64 5#64 7#64 4 == 0#64 && wdivDemoRun 0#64 5#64 0#64 5 == 0#64

/-! ## `SLRN` encoding -/

/-- The number of instance `r` of family `f` of block `k` among the block's instances. -/
def Circuit.flatInstance (c : Circuit) (k f r : Nat) : Nat :=
  match c.calls[k]? with
  | some b => ((b.families.take f).map (·.count)).sum + r
  | none => 0

/-- `SLRN` v1 (module docs). Each input is a word of the circuit and where its value comes from:
an index into the vector of input values the prover is given. -/
def encodeRun (c : Circuit) (inputs : List (Nat × Nat)) (ds : List Def) : ByteArray := Id.run do
  -- the first instance of each family, per block
  let firsts : Array (Array Nat) := (c.calls.map fun b =>
    (b.families.foldl (fun (a : Array Nat × Nat) f => (a.1.push a.2, a.2 + f.count)) (#[], 0)).1).toArray
  let muls := c.base.mulRows.toArray
  let mut a := pushU32LE (pushU32LE (ByteArray.mk #[0x53, 0x4C, 0x52, 0x4E]) 1) inputs.length
  for p in inputs do a := pushU32LE (pushU32LE a p.1) p.2
  a := pushU32LE a ds.length
  let u := fun (a : ByteArray) (xs : List Nat) => xs.foldl pushU32LE a
  for d in ds do
    a := match d with
      | .row dst idx => u a [0, dst, idx]
      | .carry dst idx => u a [2, dst, idx]
      | .call k f r => u a [1, k, ((firsts[k]?).bind (·[f]?)).getD 0 + r]
      | .brow dst k i j => u a [3, dst, k, i, j]
      | .bcarry dst k i j => u a [4, dst, k, i, j]
      | .mul idx =>
        match (muls[idx]?).bind mulOut with
        | some (lo, hi) => u a [5, lo, hi, idx]
        | none => u a [5, 0, 0, idx]
      | .div q r n d => u a [6, q, r, n, d]
      | .wdiv q r hi lo d => u a [14, q, r, hi, lo, d]
      | .mcarry dst m idx midx => u a [7, dst, m, idx, midx]
      | .bmcarry dst m k i j jm => u a [8, dst, m, k, i, j, jm]
      | .ladd dst idx => u a [9, dst, idx]
      | .bladd dst k i j => u a [10, dst, k, i, j]
      | .read dst idx => u a [11, dst, idx]
      | .sum dst idx => u a [12, dst, idx]
      | .bsum dst k i j => u a [13, dst, k, i, j]
  return a

/-- A carry row whose carry in is its own masked carries (`LatticePack.laneRows` on words
`0` (a term), `1` (the accumulator), `2` (`c`), `3` (`m`), `4` (the sum)), flat and as a
two-instance uniform block: both orders reach every word, and the run adds the lanes. -/
private def laneDemoRows (b : Nat) : List SlabAndRow :=
  let L := (sl1 (b + 3)).xor (SlabLin.const 0#64)
  [⟨SlabLin.word (b + 2), SlabLin.const 0x7FFF7FFF7FFF7FFF#64, SlabLin.word (b + 3)⟩,
   ⟨(SlabLin.word b).xor L, (SlabLin.word (b + 1)).xor L, (SlabLin.word (b + 2)).xor L⟩,
   SlabAndRow.eqLin (SlabLin.word (b + 4)) (((SlabLin.word b).xor (SlabLin.word (b + 1))).xor L)]

private def laneDemo : Circuit := ⟨{ numWords := 5, pubIoWords := [], andRows := laneDemoRows 0 }, []⟩

private def laneDemoBlock : Circuit :=
  ⟨{ numWords := 10, pubIoWords := [], andRows := [],
     blocks := [{ count := 2, idxBase := 0, refs := (List.range 5).map (.affine · 5),
                  templateAndRows := laneDemoRows 0 }] }, []⟩

#guard laneDemo.schedule [0, 1] == [.mcarry 2 3 1 0, .row 3 0, .row 4 2] &&
  laneDemo.runOkFast (fun _ => none) [0, 1] (laneDemo.schedule [0, 1]) &&
  laneDemo.runOk (fun _ => none) [0, 1] (laneDemo.schedule [0, 1]) &&
  laneDemoBlock.runOkFast (fun _ => none) [0, 1, 5, 6] (laneDemoBlock.schedule [0, 1, 5, 6])
#guard laneDemo.run (fun _ => none) (laneDemo.schedule [0, 1])
    (fun i => if i = 0 then 0x0001FFFF80007FFF#64 else if i = 1 then 0x0001000180010001#64 else 0#64) 4 ==
  0x0002000000018000#64

/-- The one-row lane adder (words `0` (the accumulator), `1` (a term), `2` (the sum)), adding and
subtracting the complement, flat and as a two-instance block: each order reaches every word, and
the run adds and subtracts the lanes. -/
private def laddDemo (sub : Bool) : Circuit :=
  ⟨{ numWords := 3, pubIoWords := [],
     andRows := [laddRow 0 1 (if sub then BitVec.allOnes 64 else 0#64) (if sub then lane16Ones else 0#64) 2] }, []⟩

private def laddDemoBlock : Circuit :=
  ⟨{ numWords := 6, pubIoWords := [], andRows := [],
     blocks := [{ count := 2, idxBase := 0, refs := (List.range 3).map (.affine · 3),
                  templateAndRows := [laddRow 0 1 0#64 0#64 2] }] }, []⟩

#guard (laddDemo false).schedule [0, 1] == [.ladd 2 0] &&
  (laddDemo false).runOkFast (fun _ => none) [0, 1] ((laddDemo false).schedule [0, 1]) &&
  (laddDemo true).runOkFast (fun _ => none) [0, 1] ((laddDemo true).schedule [0, 1]) &&
  laddDemoBlock.runOkFast (fun _ => none) [0, 1, 3, 4] (laddDemoBlock.schedule [0, 1, 3, 4])
#guard (laddDemo false).run (fun _ => none) ((laddDemo false).schedule [0, 1])
    (fun i => if i = 0 then 0x0001FFFF80007FFF#64 else if i = 1 then 0x0001000180010001#64 else 0#64) 2 ==
  0x0002000000018000#64
#guard (laddDemo true).run (fun _ => none) ((laddDemo true).schedule [0, 1])
    (fun i => if i = 0 then 0x0002000000018000#64 else if i = 1 then 0x0001000180010001#64 else 0#64) 2 ==
  0x0001FFFF80007FFF#64

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.Circuit.run_eq Dsig.Compiler.SlabCall.Circuit.run_eq_on
  Dsig.Compiler.SlabCall.Circuit.runOk_of_fast
