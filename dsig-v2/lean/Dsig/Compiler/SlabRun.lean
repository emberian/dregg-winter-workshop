import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabDiv
import Std.Data.HashSet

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
circuit; `divW_sound`);
a row of an instance of a uniform block determines `dst` or is its carry row, as a flat row does
(`UniformRowBlock.instAnd`: the template row read in that instance); or an instance of a call
block determines its output words (for a coprocessor that is a function: `FnOk`). A list of `Def`s in an order in which each reads
only the circuit's inputs and words defined before it (`stepsOk`) is run by `runSteps`.

`Circuit.run_eq`: for **every** satisfying witness `w` of the circuit, running the definitions
from `w`'s input words gives `w` on every word the definitions reach, which `Circuit.runOk` checks
is every word of the circuit. So a prover that knows the inputs runs the list and has the
witness, if there is one; the rows that define nothing are the circuit's checks on the inputs.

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
`SlabDiv.divW n d`).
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

def Step.dsts : Step → List Nat
  | .row dst _ => [dst]
  | .carry dst .. => [dst]
  | .mul lo hi _ => [lo, hi]
  | .call _ _ outs => outs

def Step.reads : Step → List Nat
  | .row dst r => rowReads dst r
  | .carry _ A B cin _ => linWords A ++ linWords B ++ linWords cin
  | .call _ ins _ => ins
  | .mul _ _ r => linWords r.lhs ++ linWords r.rhs

def Step.wf : Step → Bool
  | .row dst r => rowDefines dst r
  | .carry dst A B cin r => rowCarries dst A B cin r
  | .mul lo hi r => mulDefines lo hi r
  | .call .. => true

/-- What a step says of a witness. -/
def Step.Holds (w : Nat → BitVec 64) : Step → Prop
  | .row _ r => r.Sat w
  | .carry _ _ _ _ r => r.Sat w
  | .call run ins outs => outs.map w = run (ins.map w)
  | .mul _ _ r => r.Sat w

def Step.exec (w : Nat → BitVec 64) : Step → Nat → BitVec 64
  | .row dst r => upd w dst (rowVal dst r w)
  | .carry dst A B cin _ => upd w dst (carryWord (A.eval w) (B.eval w) ((cin.eval w).getLsbD 0))
  | .call run ins outs => updMany w outs (run (ins.map w))
  | .mul lo hi r => upd (upd w lo (mulLo r w)) hi (mulHi r w)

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

/-- What determines a word: row `idx` of the circuit's AND rows determines `dst`, row `idx` is
the carry row of `dst`, instance
`inst` of family `fam` of call block `block` determines its output words, multiplication row
`idx` determines its two result words, or a one-word division of `n` by `d` determines its
quotient `q` and remainder `r`. -/
inductive Def where
  | row (dst idx : Nat)
  | carry (dst idx : Nat)
  | call (block fam inst : Nat)
  | brow (dst block inst j : Nat)
  | bcarry (dst block inst j : Nat)
  | mul (idx : Nat)
  | div (q r n d : Nat)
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

def Circuit.step (c : Circuit) (fn : Fns) : Def → Option Step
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

def Circuit.steps (c : Circuit) (fn : Fns) : List Def → Option (List Step)
  | [] => some []
  | d :: ds =>
    match c.step fn d, Circuit.steps c fn ds with
    | some s, some ss => some (s :: ss)
    | _, _ => none

theorem Circuit.step_holds (c : Circuit) (fn : Fns) (hfn : FnOk c fn) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) (d : Def) (s : Step) (h : c.step fn d = some s) :
    s.Holds w := by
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
          exact hfn k b run hb hrun _ _ hrel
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

theorem Circuit.steps_hold (c : Circuit) (fn : Fns) (hfn : FnOk c fn) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : ∀ (ds : List Def) (ss : List Step),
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
      · exact c.step_holds fn hfn pubIo w hs d _ h1
      · exact Circuit.steps_hold c fn hfn pubIo w hs ds ss0 h2 s hm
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

/-- **Running a circuit's definitions gives its witness.** For every satisfying witness `w`,
the run from any `w0` that agrees with `w` on the inputs is `w` on every word of the circuit. -/
theorem Circuit.run_eq (c : Circuit) (fn : Fns) (hfn : FnOk c fn) (inputs : List Nat)
    (ds : List Def) (hok : c.runOk fn inputs ds = true) (pubIo : List (BitVec 64))
    (w w0 : Nat → BitVec 64) (hs : c.Sat pubIo w) (hw0 : ∀ i ∈ inputs, w0 i = w i) :
    ∀ k, k < c.base.numWords → c.run fn ds w0 k = w k := by
  unfold Circuit.runOk at hok
  unfold Circuit.run
  cases hss : c.steps fn ds with
  | none => simp [hss] at hok
  | some ss =>
    simp only [hss, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    intro k hk
    refine runSteps_eq w ss (insAll {} inputs) w0 hok.1 (c.steps_hold fn hfn pubIo w hs ds ss hss) ?_ k
      (hok.2 k hk)
    intro i hi
    rcases contains_insAll _ _ _ hi with h1 | h1
    · exact hw0 i h1
    · simp at h1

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

/-- The divisions of `c` (`SlabDiv.divW`) `divOk` accepts: quotient, remainder, dividend and divisor
words, found from each multiplication row whose operands are bare words and the row before it that
masks the dividend. -/
def Circuit.divisions (c : Circuit) : Array (Nat × Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for m in c.base.mulRows do
    match bareWord? m.lhs, bareWord? m.rhs with
    | some q, some d =>
      if 2 ≤ q then
        for r in c.base.andRows do
          if r.b == (SlabDiv.topMask (q - 2)).not && r.c == SlabLin.word (q - 1) then
            match bareWord? r.a with
            | some n => if divOk c.base q (q + 1) n d then out := out.push (q, q + 1, n, d)
            | none => pure ()
    | _, _ => pure ()
  return out

/-- An order of definitions from the words `inputs`: passes over the rows, the multiplication rows,
the divisions and the call instances, taking each row with one unknown word that it defines or
carries, each multiplication row and division whose operands are known, and each instance whose
inputs are known, until a pass adds nothing. Its output is checked by `Circuit.runOk`, not
trusted. -/
def Circuit.schedule (c : Circuit) (inputs : List Nat) : List Def := Id.run do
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
  let mut known : Array Bool := Array.replicate c.base.numWords false
  for i in inputs do
    known := known.set! i true
  let mut rowDone : Array Bool := Array.replicate rows.size false
  let mut instDone : Array Bool := Array.replicate insts.size false
  let muls := c.base.mulRows.toArray
  let divs := c.divisions
  let mut mulDone : Array Bool := Array.replicate muls.size false
  let mut divDone : Array Bool := Array.replicate divs.size false
  let mut defs : Array Def := #[]
  let mut progress := true
  let mut fuel := rows.size + insts.size + muls.size + divs.size + 1
  while progress && fuel > 0 do
    progress := false
    fuel := fuel - 1
    for idx in [0:rows.size] do
      if !rowDone[idx]! then
        let (r, src) := rows[idx]!
        match (rowWords r).filter fun i => !(known.getD i false) with
        | [] => rowDone := rowDone.set! idx true
        | dst :: rest =>
          if rest.all (· == dst) then
            if rowDefines dst r then
              defs := defs.push (match src with
                | none => .row dst idx
                | some (k, i, j) => .brow dst k i j)
              known := known.set! dst true
              rowDone := rowDone.set! idx true
              progress := true
            else if (carryStep dst r).wf then
              defs := defs.push (match src with
                | none => .carry dst idx
                | some (k, i, j) => .bcarry dst k i j)
              known := known.set! dst true
              rowDone := rowDone.set! idx true
              progress := true
    for idx in [0:muls.size] do
      if !mulDone[idx]! then
        let r := muls[idx]!
        match mulOut r with
        | some (lo, hi) =>
          if known.getD lo false && known.getD hi false then mulDone := mulDone.set! idx true
          else if mulDefines lo hi r &&
              (linWords r.lhs ++ linWords r.rhs).all (fun i => known.getD i false) then
            defs := defs.push (.mul idx)
            known := (known.set! lo true).set! hi true
            mulDone := mulDone.set! idx true
            progress := true
        | none => mulDone := mulDone.set! idx true
    for j in [0:divs.size] do
      if !divDone[j]! then
        let (q, r, n, d) := divs[j]!
        if known.getD n false && known.getD d false then
          if !(known.getD q false && known.getD r false) then
            defs := defs.push (.div q r n d)
            known := (known.set! q true).set! r true
            progress := true
          divDone := divDone.set! j true
    for j in [0:insts.size] do
      if !instDone[j]! then
        let (k, f, r, ins, outs) := insts[j]!
        if ins.all (fun i => known.getD i false) then
          defs := defs.push (.call k f r)
          for o in outs do
            known := known.set! o true
          instDone := instDone.set! j true
          progress := true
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

/-! ## `SLRN` encoding -/

/-- The number of instance `r` of family `f` of block `k` among the block's instances. -/
def Circuit.flatInstance (c : Circuit) (k f r : Nat) : Nat :=
  match c.calls[k]? with
  | some b => ((b.families.take f).map (·.count)).sum + r
  | none => 0

/-- `SLRN` v1 (module docs). Each input is a word of the circuit and where its value comes from:
an index into the vector of input values the prover is given. -/
def encodeRun (c : Circuit) (inputs : List (Nat × Nat)) (ds : List Def) : ByteArray :=
  let buf := pushU32LE (pushU32LE (ByteArray.mk #[0x53, 0x4C, 0x52, 0x4E]) 1) inputs.length
  let buf := inputs.foldl (fun a p => pushU32LE (pushU32LE a p.1) p.2) buf
  let buf := pushU32LE buf ds.length
  ds.foldl (fun a d => match d with
    | .row dst idx => pushU32LE (pushU32LE (pushU32LE a 0) dst) idx
    | .carry dst idx => pushU32LE (pushU32LE (pushU32LE a 2) dst) idx
    | .call k f r => pushU32LE (pushU32LE (pushU32LE a 1) k) (c.flatInstance k f r)
    | .brow dst k i j => pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE a 3) dst) k) i) j
    | .bcarry dst k i j => pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE a 4) dst) k) i) j
    | .mul idx =>
      match c.base.mulRows[idx]?.bind mulOut with
      | some (lo, hi) => pushU32LE (pushU32LE (pushU32LE (pushU32LE a 5) lo) hi) idx
      | none => pushU32LE (pushU32LE (pushU32LE (pushU32LE a 5) 0) 0) idx
    | .div q r n d => pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE a 6) q) r) n) d) buf

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.Circuit.run_eq
