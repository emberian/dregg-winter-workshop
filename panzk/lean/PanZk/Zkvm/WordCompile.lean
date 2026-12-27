import PanZk.Zkvm.BinaryCompile
import Dsig.Compiler.SlabCircuit
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.WordCompile` — direct 64-bit word constraint lowering & `WPRG` binary codec

Lowers any word region `r : Region a b` (`r.IsWord`, in particular `fragRegion L p`) directly
into a 64-bit word constraint system over 64-bit word `AND` rows and
`IntMul64Row`:

* Each `WordAndRow` enforces `(a.eval w &&& b.eval w) ^^^ c.eval w = 0#64` simultaneously across
  all 64 bits of committed 64-bit words, where `a, b, c` are `GF(2)`-linear combinations of
  shifted words (`ShiftOp`) plus a 64-bit constant (`WordLin`).
* Each `IntMul64Row` enforces `(lhs.eval w).toNat * (rhs.eval w).toNat = (lo.eval w).toNat +
  2^64 * (hi.eval w).toNat`.

Every bitwise operation (`and`, `or`, `xor`), constant shift (`shl`, `lsr`, `asr`), and 64-bit
wrapping addition/subtraction (`add`, `sub`) lowers to **1** `WordAndRow` (zero bit-blasting);
unsigned comparisons and equality (`ltu`, `notLower`, `eq`, `ne`) lower to **2** `WordAndRow`s
using a single full-word borrow/OR-prefix scan; `gamma` lowers to `1` `WordAndRow` plus one
per port whose branches leave different words, via `sar 63` mask expansion; and 64-bit multiplication (`mul`) lowers to **1** `IntMul64Row`.

Main verified theorems:
* `word_region_eval`: soundness of `compileWordRegion r` for every `r.IsWord`.
* `word_region_complete`: completeness (existence of a satisfying word trace for every input).
* `word_compile_sound`: end-to-end soundness from `compileWordCircuit L p` to `Crep.evaluate`.
* `decodeWordCircuitWprg_encode`: exact roundtrip of the deterministic little-endian `WPRG` v1
  CSR binary codec. -/

namespace PanZk.Zkvm.WordCompile

open PanZk.Pancake PanZk.Compile PanZk.Zkvm.BinaryCircuit
open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld Dsig.Category

set_option autoImplicit false

/-! ## 1. 64-Bit Word Constraint System -/

/-- Bit-level shift or rotation applied to a 64-bit word (or parallel 32-bit half-words),
supported in word linear forms. -/
inductive ShiftOp where
  | id
  | sll (s : UInt8)
  | srl (s : UInt8)
  | sar (s : UInt8)
  | rotr32 (s : UInt8)
  | rotr64 (s : UInt8)
  | sll32 (s : UInt8)
  | srl32 (s : UInt8)
  /-- One 32-bit lane (`srcHi`) rotated right by `rotr % 32`, shifted left by one within the lane
  when `sll1`, placed in lane `dstHi` with the other lane zero (`dsig_slab::word_ops::ShiftOp::LaneRot32`). -/
  | laneRot32 (srcHi dstHi : Bool) (rotr : UInt8) (sll1 : Bool)
  /-- Rotate right by `rot`, shift right arithmetically by `ash`, AND with the run `m`
  (`Dsig.Compiler.SlabCircuit.SlabShiftOp.rsm`, `dsig_slab::word_ops::ShiftOp::Rsm`). -/
  | rsm (rot ash : Fin 64) (m : Dsig.Compiler.SlabCircuit.MaskCode)
  deriving DecidableEq, Repr, Inhabited

/-- The low or high 32-bit lane of a 64-bit word. -/
def getLane32 (hi : Bool) (x : BitVec 64) : BitVec 32 :=
  if hi then BitVec.extractLsb' 32 32 x else BitVec.extractLsb' 0 32 x

/-- A 32-bit lane placed in the low or high half of a 64-bit word, the other half zero. -/
def putLane32 (hi : Bool) (lane : BitVec 32) : BitVec 64 :=
  if hi then lane ++ 0#32 else 0#32 ++ lane

/-- Evaluate a `ShiftOp` on a 64-bit word. -/
def ShiftOp.eval (op : ShiftOp) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .id => x
  | .sll s => if s.toNat ≥ 64 then 0#64 else x <<< s.toNat
  | .srl s => if s.toNat ≥ 64 then 0#64 else x >>> s.toNat
  | .sar s => x.sshiftRight (min s.toNat 63)
  | .rotr32 s =>
    let r := s.toNat % 32
    let lo := (BitVec.extractLsb' 0 32 x).rotateRight r
    let hi := (BitVec.extractLsb' 32 32 x).rotateRight r
    hi ++ lo
  | .rotr64 s => x.rotateRight (s.toNat % 64)
  | .sll32 s =>
    if s.toNat ≥ 32 then 0#64
    else
      let lo := (BitVec.extractLsb' 0 32 x) <<< s.toNat
      let hi := (BitVec.extractLsb' 32 32 x) <<< s.toNat
      hi ++ lo
  | .srl32 s =>
    if s.toNat ≥ 32 then 0#64
    else
      let lo := (BitVec.extractLsb' 0 32 x) >>> s.toNat
      let hi := (BitVec.extractLsb' 32 32 x) >>> s.toNat
      hi ++ lo
  | .laneRot32 srcHi dstHi rotr sll1 =>
    let lane0 := (getLane32 srcHi x).rotateRight (rotr.toNat % 32)
    let lane1 := if sll1 then lane0 <<< 1 else lane0
    putLane32 dstHi lane1
  | .rsm r a m => ((x.rotateRight r.val).sshiftRight a.val) &&& m.bits

/-- The low `n + 1` bits of `x` shifted right arithmetically by `s`: for `s + n < 64` the field of
`n + 1` bits of `x` from bit `s` on. The one family of `rsm` with two-byte tags. -/
def ShiftOp.field (s n : Fin 64) : ShiftOp := .rsm 0 s ⟨6, 0, n⟩

/-- The start and length (less one) of an `rsm` that is a `ShiftOp.field`. -/
def ShiftOp.field? : ShiftOp → Option (Fin 64 × Fin 64)
  | .rsm r a m => if r = 0 ∧ m.k = 6 ∧ m.start = 0 then some (a, m.lenm1) else none
  | _ => none

theorem ShiftOp.field?_eq {op : ShiftOp} {s n : Fin 64} (h : op.field? = some (s, n)) : op = .field s n := by
  cases op <;> simp only [ShiftOp.field?] at h <;> try cases h
  rename_i r a m
  split at h
  · rename_i hc
    obtain ⟨k, st, l⟩ := m
    obtain ⟨rfl, h2, h3⟩ := hc
    cases h; cases h2; cases h3; rfl
  · cases h

/-- The operations the two-byte tags carry: all but the `rsm` that are no `ShiftOp.field`, which only
the packed `u32` form (`ShiftOp.pack`) and `SLBC` carry. -/
def ShiftOp.InWprg : ShiftOp → Bool
  | .rsm r a m => (ShiftOp.field? (.rsm r a m)).isSome
  | _ => true

/-- `GF(2)`-linear combination of shifted 64-bit witness words plus a 64-bit constant. -/
structure WordLin where
  constWord : BitVec 64
  terms : List (Nat × ShiftOp)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `WordLin` over a word trace `w : Nat → BitVec 64` by XORing each shifted term
onto `constWord`. -/
def WordLin.eval (lin : WordLin) (w : Nat → BitVec 64) : BitVec 64 :=
  lin.terms.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) lin.constWord

/-- Zero linear form (`0#64`). -/
def WordLin.zero : WordLin := ⟨0#64, []⟩

/-- Constant linear form (`c`). -/
def WordLin.const (c : BitVec 64) : WordLin := ⟨c, []⟩

/-- Single unshifted word `w idx`. -/
def WordLin.word (idx : Nat) : WordLin := ⟨0#64, [(idx, .id)]⟩

/-- Single shifted word `op.eval (w idx)`. -/
def WordLin.shift (idx : Nat) (op : ShiftOp) : WordLin := ⟨0#64, [(idx, op)]⟩

/-- XOR of two linear forms. -/
def WordLin.xor (x y : WordLin) : WordLin :=
  ⟨x.constWord ^^^ y.constWord, x.terms ++ y.terms⟩

/-- One 64-bit bitwise AND constraint `(a.eval w &&& b.eval w) ^^^ c.eval w = 0#64`. -/
structure WordAndRow where
  a : WordLin
  b : WordLin
  c : WordLin
  deriving DecidableEq, Repr, Inhabited

/-- Satisfaction of a `WordAndRow` on word trace `w`. -/
def WordAndRow.Sat (row : WordAndRow) (w : Nat → BitVec 64) : Prop :=
  (row.a.eval w &&& row.b.eval w) ^^^ row.c.eval w = 0#64

/-- Linear-only equality constraint `lhs.eval w = rhs.eval w`, encoded as
`(0 &&& 0) ^^^ (lhs ^^^ rhs) = 0`. -/
def WordAndRow.eqLin (lhs rhs : WordLin) : WordAndRow :=
  ⟨WordLin.zero, WordLin.zero, lhs.xor rhs⟩

/-- One 64×64 -> 128-bit unsigned integer multiplication constraint. -/
structure IntMul64Row where
  lhs : WordLin
  rhs : WordLin
  lo : WordLin
  hi : WordLin
  deriving DecidableEq, Repr

/-- Satisfaction of an `IntMul64Row` on word trace `w`. -/
def IntMul64Row.Sat (row : IntMul64Row) (w : Nat → BitVec 64) : Prop :=
  (row.lhs.eval w).toNat * (row.rhs.eval w).toNat =
    (row.lo.eval w).toNat + 2 ^ 64 * (row.hi.eval w).toNat

/-- Direct 64-bit word circuit over `numWords` witness words.
Inputs occupy words `0 .. inputWords - 1`, outputs occupy `outputOffset .. outputOffset + outputWords - 1`. -/
structure WordCircuit where
  numWords : Nat
  inputWords : Nat
  outputOffset : Nat
  outputWords : Nat
  andRows : List WordAndRow
  mulRows : List IntMul64Row
  deriving DecidableEq, Repr

/-- Satisfaction of all word AND rows and integer multiplication rows of a `WordCircuit`. -/
def WordCircuit.Sat (c : WordCircuit) (w : Nat → BitVec 64) : Prop :=
  (∀ r ∈ c.andRows, r.Sat w) ∧ (∀ r ∈ c.mulRows, r.Sat w)

instance (row : WordAndRow) (w : Nat → BitVec 64) : Decidable (row.Sat w) :=
  inferInstanceAs (Decidable ((row.a.eval w &&& row.b.eval w) ^^^ row.c.eval w = 0#64))

instance (row : IntMul64Row) (w : Nat → BitVec 64) : Decidable (row.Sat w) :=
  inferInstanceAs (Decidable ((row.lhs.eval w).toNat * (row.rhs.eval w).toNat =
    (row.lo.eval w).toNat + 2 ^ 64 * (row.hi.eval w).toNat))

instance (c : WordCircuit) (w : Nat → BitVec 64) : Decidable (c.Sat w) :=
  inferInstanceAs (Decidable ((∀ r ∈ c.andRows, r.Sat w) ∧ (∀ r ∈ c.mulRows, r.Sat w)))

/-! ## 2. Basic Algebraic Lemmas on `WordLin` and `BitVec 64` -/

private theorem foldl_xor_acc (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × ShiftOp)) (acc : BitVec 64),
      ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc =
        acc ^^^ ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64
  | [], acc => by simp
  | t :: ts, acc => by
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [foldl_xor_acc w ts (acc ^^^ t.2.eval (w t.1)), foldl_xor_acc w ts (t.2.eval (w t.1)),
      BitVec.xor_assoc]

@[simp] theorem WordLin.eval_zero (w : Nat → BitVec 64) : WordLin.zero.eval w = 0#64 := rfl

@[simp] theorem WordLin.eval_const (c : BitVec 64) (w : Nat → BitVec 64) :
    (WordLin.const c).eval w = c := rfl

@[simp] theorem WordLin.eval_word (idx : Nat) (w : Nat → BitVec 64) :
    (WordLin.word idx).eval w = w idx := by
  simp [WordLin.word, WordLin.eval, ShiftOp.eval]

@[simp] theorem WordLin.eval_shift (idx : Nat) (op : ShiftOp) (w : Nat → BitVec 64) :
    (WordLin.shift idx op).eval w = op.eval (w idx) := by
  simp [WordLin.shift, WordLin.eval]

theorem WordLin.eval_xor (x y : WordLin) (w : Nat → BitVec 64) :
    (x.xor y).eval w = x.eval w ^^^ y.eval w := by
  simp only [WordLin.xor, WordLin.eval, List.foldl_append]
  rw [foldl_xor_acc w x.terms (x.constWord ^^^ y.constWord),
    foldl_xor_acc w x.terms x.constWord,
    foldl_xor_acc w y.terms (x.constWord ^^^ y.constWord ^^^ _),
    foldl_xor_acc w y.terms y.constWord]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.constWord.getLsbD i <;> cases y.constWord.getLsbD i <;>
    cases (x.terms.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64).getLsbD i <;>
    cases (y.terms.foldl (fun a t => a ^^^ t.2.eval (w t.1)) 0#64).getLsbD i <;> rfl

theorem bitvec_xor_eq_zero_iff (a b : BitVec 64) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi' := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi'
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hi' ⊢
  · intro h
    subst h
    exact BitVec.xor_self

theorem WordAndRow.sat_iff (row : WordAndRow) (w : Nat → BitVec 64) :
    row.Sat w ↔ (row.a.eval w &&& row.b.eval w) = row.c.eval w :=
  bitvec_xor_eq_zero_iff _ _

theorem WordAndRow.sat_eqLin_iff (lhs rhs : WordLin) (w : Nat → BitVec 64) :
    (WordAndRow.eqLin lhs rhs).Sat w ↔ lhs.eval w = rhs.eval w := by
  rw [WordAndRow.sat_iff]
  simp only [WordAndRow.eqLin, WordLin.eval_zero, BitVec.zero_and, WordLin.eval_xor]
  constructor
  · intro h; exact (bitvec_xor_eq_zero_iff _ _).mp h.symm
  · intro h; exact ((bitvec_xor_eq_zero_iff _ _).mpr h).symm

/-- Word indices referenced by a `WordLin` are all strictly below `n`, and every term's operation
has a two-byte `WPRG` tag (`ShiftOp.InWprg`). -/
def WordLin.Bounded (n : Nat) (lin : WordLin) : Prop :=
  ∀ t ∈ lin.terms, t.1 < n ∧ t.2.InWprg = true

def WordAndRow.Bounded (n : Nat) (row : WordAndRow) : Prop :=
  row.a.Bounded n ∧ row.b.Bounded n ∧ row.c.Bounded n

def IntMul64Row.Bounded (n : Nat) (row : IntMul64Row) : Prop :=
  row.lhs.Bounded n ∧ row.rhs.Bounded n ∧ row.lo.Bounded n ∧ row.hi.Bounded n

theorem WordLin.bounded_zero (n : Nat) : WordLin.zero.Bounded n := fun _ h => nomatch h

theorem WordLin.bounded_const (n : Nat) (c : BitVec 64) : (WordLin.const c).Bounded n :=
  fun _ h => nomatch h

theorem WordLin.bounded_word {n idx : Nat} (h : idx < n) : (WordLin.word idx).Bounded n := by
  intro t ht; simp [WordLin.word] at ht; subst ht; exact ⟨h, rfl⟩

theorem WordLin.bounded_shift {n idx : Nat} (op : ShiftOp) (h : idx < n)
    (hop : op.InWprg = true := by first | rfl | decide | assumption) :
    (WordLin.shift idx op).Bounded n := by
  intro t ht; simp [WordLin.shift] at ht; subst ht; exact ⟨h, hop⟩

theorem WordLin.bounded_xor {n : Nat} {x y : WordLin}
    (hx : x.Bounded n) (hy : y.Bounded n) : (x.xor y).Bounded n := by
  intro t ht
  simp only [WordLin.xor, List.mem_append] at ht
  rcases ht with ht | ht
  · exact hx t ht
  · exact hy t ht

theorem WordAndRow.bounded_eqLin {n : Nat} {lhs rhs : WordLin}
    (hl : lhs.Bounded n) (hr : rhs.Bounded n) : (WordAndRow.eqLin lhs rhs).Bounded n :=
  ⟨WordLin.bounded_zero n, WordLin.bounded_zero n, WordLin.bounded_xor hl hr⟩

theorem WordLin.bounded_mono {m n : Nat} (hmn : m ≤ n) {lin : WordLin} (hb : lin.Bounded m) :
    lin.Bounded n := fun t ht => ⟨Nat.lt_of_lt_of_le (hb t ht).1 hmn, (hb t ht).2⟩

theorem WordAndRow.bounded_mono {m n : Nat} (hmn : m ≤ n) {row : WordAndRow} (hb : row.Bounded m) :
    row.Bounded n :=
  ⟨WordLin.bounded_mono hmn hb.1, WordLin.bounded_mono hmn hb.2.1, WordLin.bounded_mono hmn hb.2.2⟩

theorem IntMul64Row.bounded_mono {m n : Nat} (hmn : m ≤ n) {row : IntMul64Row} (hb : row.Bounded m) :
    row.Bounded n :=
  ⟨WordLin.bounded_mono hmn hb.1, WordLin.bounded_mono hmn hb.2.1,
   WordLin.bounded_mono hmn hb.2.2.1, WordLin.bounded_mono hmn hb.2.2.2⟩

theorem WordLin.eval_congr {n : Nat} {lin : WordLin} (hb : lin.Bounded n)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    lin.eval w1 = lin.eval w2 := by
  unfold WordLin.eval
  suffices ∀ (ts : List (Nat × ShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, t.1 < n) →
      ts.foldl (fun a t => a ^^^ t.2.eval (w1 t.1)) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (w2 t.1)) acc from
    this lin.terms lin.constWord fun t ht => (hb t ht).1
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro acc hts
    simp only [List.foldl_cons]
    rw [heq t.1 (hts t List.mem_cons_self)]
    exact ih _ (fun u hu => hts u (List.mem_cons_of_mem t hu))

theorem WordAndRow.sat_congr {n : Nat} {row : WordAndRow} (hb : row.Bounded n)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    row.Sat w1 ↔ row.Sat w2 := by
  simp only [WordAndRow.Sat, WordLin.eval_congr hb.1 heq, WordLin.eval_congr hb.2.1 heq,
    WordLin.eval_congr hb.2.2 heq]

theorem IntMul64Row.sat_congr {n : Nat} {row : IntMul64Row} (hb : row.Bounded n)
    {w1 w2 : Nat → BitVec 64} (heq : ∀ k < n, w1 k = w2 k) :
    row.Sat w1 ↔ row.Sat w2 := by
  simp only [IntMul64Row.Sat, WordLin.eval_congr hb.1 heq, WordLin.eval_congr hb.2.1 heq,
    WordLin.eval_congr hb.2.2.1 heq, WordLin.eval_congr hb.2.2.2 heq]

/-! ### Canonical XOR of linear forms (equal terms cancel) -/

/-- Toggle membership of a `(wordIdx, ShiftOp)` pair in a `GF(2)` term list. -/
def toggleTerm (t : Nat × ShiftOp) : List (Nat × ShiftOp) → List (Nat × ShiftOp)
  | [] => [t]
  | u :: rest => if u = t then rest else u :: toggleTerm t rest

/-- `GF(2)` XOR of two `WordLin`s canceling identical `(wordIdx, ShiftOp)` pairs. -/
def WordLin.xorC (x y : WordLin) : WordLin :=
  ⟨x.constWord ^^^ y.constWord, y.terms.foldl (fun acc t => toggleTerm t acc) x.terms⟩

private def termsXorW (w : Nat → BitVec 64) (ts : List (Nat × ShiftOp)) : BitVec 64 :=
  ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64

private theorem foldl_xorW_acc (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × ShiftOp)) (acc : BitVec 64),
      ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc = acc ^^^ termsXorW w ts
  | [], acc => by simp [termsXorW]
  | t :: ts, acc => by
    simp only [List.foldl_cons, termsXorW]
    rw [foldl_xorW_acc w ts (acc ^^^ t.2.eval (w t.1)),
      foldl_xorW_acc w ts (0#64 ^^^ t.2.eval (w t.1)),
      BitVec.zero_xor, BitVec.xor_assoc]

private theorem wordLin_eval_eq (lin : WordLin) (w : Nat → BitVec 64) :
    lin.eval w = lin.constWord ^^^ termsXorW w lin.terms :=
  foldl_xorW_acc w lin.terms lin.constWord

private theorem termsXorW_cons (w : Nat → BitVec 64) (t : Nat × ShiftOp) (ts : List (Nat × ShiftOp)) :
    termsXorW w (t :: ts) = t.2.eval (w t.1) ^^^ termsXorW w ts := by
  unfold termsXorW
  rw [List.foldl_cons, BitVec.zero_xor, foldl_xorW_acc]
  rfl

private theorem xor_cancel_left (a b : BitVec 64) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_swap_left (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

private theorem xor_four (a b c d : BitVec 64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem termsXorW_toggleTerm (w : Nat → BitVec 64) (t : Nat × ShiftOp) :
    ∀ ts : List (Nat × ShiftOp),
      termsXorW w (toggleTerm t ts) = t.2.eval (w t.1) ^^^ termsXorW w ts
  | [] => by simp [toggleTerm, termsXorW]
  | u :: rest => by
    unfold toggleTerm
    by_cases h : u = t
    · subst h
      simp only [↓reduceIte, termsXorW_cons]
      exact (xor_cancel_left _ _).symm
    · simp only [h, ↓reduceIte, termsXorW_cons, termsXorW_toggleTerm w t rest]
      exact xor_swap_left _ _ _

private theorem termsXorW_foldl_toggle (w : Nat → BitVec 64) :
    ∀ (ys xs : List (Nat × ShiftOp)),
      termsXorW w (ys.foldl (fun acc t => toggleTerm t acc) xs) =
        termsXorW w xs ^^^ termsXorW w ys
  | [], xs => by simp [termsXorW]
  | y :: ys, xs => by
    simp only [List.foldl_cons, termsXorW_foldl_toggle w ys (toggleTerm y xs),
      termsXorW_toggleTerm w y xs, termsXorW_cons]
    rw [BitVec.xor_comm (y.2.eval (w y.1)) (termsXorW w xs), BitVec.xor_assoc]

theorem WordLin.eval_xorC (x y : WordLin) (w : Nat → BitVec 64) :
    (x.xorC y).eval w = x.eval w ^^^ y.eval w := by
  rw [wordLin_eval_eq (x.xorC y), wordLin_eval_eq x, wordLin_eval_eq y]
  simp only [WordLin.xorC, termsXorW_foldl_toggle]
  exact xor_four _ _ _ _

theorem mem_toggleTerm {t u : Nat × ShiftOp} :
    ∀ {ts : List (Nat × ShiftOp)}, u ∈ toggleTerm t ts → u = t ∨ u ∈ ts
  | [], hu => by simp [toggleTerm] at hu; exact Or.inl hu
  | a :: rest, hu => by
    unfold toggleTerm at hu
    split at hu
    · exact Or.inr (List.mem_cons_of_mem a hu)
    · rcases List.mem_cons.mp hu with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases mem_toggleTerm hrest with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hr)

theorem WordLin.bounded_xorC {n : Nat} {x y : WordLin} (hx : x.Bounded n) (hy : y.Bounded n) :
    (x.xorC y).Bounded n := by
  suffices ∀ (ys xs : List (Nat × ShiftOp)),
      (∀ t ∈ xs, t.1 < n ∧ t.2.InWprg = true) → (∀ t ∈ ys, t.1 < n ∧ t.2.InWprg = true) →
      ∀ t ∈ ys.foldl (fun acc u => toggleTerm u acc) xs, t.1 < n ∧ t.2.InWprg = true from
    this y.terms x.terms hx hy
  intro ys
  induction ys with
  | nil => intro xs hxs _ t ht; exact hxs t ht
  | cons hd tl ih =>
    intro xs hxs hys t ht
    refine ih (toggleTerm hd xs) ?_ (fun u hu => hys u (List.mem_cons_of_mem hd hu)) t ht
    intro u hu
    rcases mem_toggleTerm hu with rfl | hmem
    · exact hys u List.mem_cons_self
    · exact hxs u hmem

/-! ### `SlabCircuit` rows as word rows (the same wire tags) -/

section SlabRows

open Dsig.Compiler.SlabCircuit (SlabShiftOp SlabLin SlabAndRow)

/-- `Dsig.Compiler.SlabCircuit.SlabShiftOp` as the `ShiftOp` with the same wire tag. -/
def slabShiftToWord : SlabShiftOp → ShiftOp
  | .id => .id
  | .sll s => .sll s
  | .srl s => .srl s
  | .sar s => .sar s
  | .rotr32 s => .rotr32 s
  | .rotr64 s => .rotr64 s
  | .sll32 s => .sll32 s
  | .srl32 s => .srl32 s
  | .rsm r a m => .rsm r a m

theorem slabShiftToWord_eval (op : SlabShiftOp) (x : BitVec 64) :
    (slabShiftToWord op).eval x = op.eval x := by
  cases op <;> rfl

def slabLinToWord (lin : SlabLin) : WordLin :=
  ⟨lin.constWord, lin.terms.map fun t => (t.1, slabShiftToWord t.2)⟩

theorem slabLinToWord_eval (lin : SlabLin) (w : Nat → BitVec 64) :
    (slabLinToWord lin).eval w = lin.eval w := by
  unfold slabLinToWord WordLin.eval SlabLin.eval
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (ts.map fun t => (t.1, slabShiftToWord t.2)).foldl (fun a u => a ^^^ u.2.eval (w u.1)) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc from
    this lin.terms lin.constWord
  intro ts
  induction ts with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, slabShiftToWord_eval]
    exact ih _

def slabRowToWord (row : SlabAndRow) : WordAndRow :=
  ⟨slabLinToWord row.a, slabLinToWord row.b, slabLinToWord row.c⟩

theorem slabRowToWord_sat_iff (row : SlabAndRow) (w : Nat → BitVec 64) :
    (slabRowToWord row).Sat w ↔ row.Sat w := by
  simp only [WordAndRow.Sat, SlabAndRow.Sat, slabRowToWord, slabLinToWord_eval]

end SlabRows

/-! ### Renaming words

A circuit's words renamed by `ρ : Nat → Nat` (word `i` becomes word `ρ i`): the renamed circuit
holds at `w` exactly when the circuit holds at `w ∘ ρ`. This is how a circuit is hosted inside a
larger one (`ZKVM_CONVERGENCE.md` 3a, `SemVmRegionsEmit.SOp.block`). -/

def WordLin.rename (ρ : Nat → Nat) (l : WordLin) : WordLin :=
  ⟨l.constWord, l.terms.map fun t => (ρ t.1, t.2)⟩

def WordAndRow.rename (ρ : Nat → Nat) (r : WordAndRow) : WordAndRow :=
  ⟨r.a.rename ρ, r.b.rename ρ, r.c.rename ρ⟩

def IntMul64Row.rename (ρ : Nat → Nat) (r : IntMul64Row) : IntMul64Row :=
  ⟨r.lhs.rename ρ, r.rhs.rename ρ, r.lo.rename ρ, r.hi.rename ρ⟩

/-- The circuit with every word `i` of its rows renamed to `ρ i` (the header is kept). -/
def WordCircuit.rename (ρ : Nat → Nat) (c : WordCircuit) : WordCircuit :=
  { c with andRows := c.andRows.map (WordAndRow.rename ρ), mulRows := c.mulRows.map (IntMul64Row.rename ρ) }

theorem WordLin.eval_rename (ρ : Nat → Nat) (l : WordLin) (w : Nat → BitVec 64) :
    (l.rename ρ).eval w = l.eval (w ∘ ρ) := by
  simp only [WordLin.rename, WordLin.eval, List.foldl_map, Function.comp_apply]

theorem WordAndRow.sat_rename (ρ : Nat → Nat) (r : WordAndRow) (w : Nat → BitVec 64) :
    (r.rename ρ).Sat w ↔ r.Sat (w ∘ ρ) := by
  simp only [WordAndRow.Sat, WordAndRow.rename, WordLin.eval_rename]

theorem IntMul64Row.sat_rename (ρ : Nat → Nat) (r : IntMul64Row) (w : Nat → BitVec 64) :
    (r.rename ρ).Sat w ↔ r.Sat (w ∘ ρ) := by
  simp only [IntMul64Row.Sat, IntMul64Row.rename, WordLin.eval_rename]

/-- **Renaming.** `c.rename ρ` holds at `w` iff `c` holds at `w ∘ ρ`, AND rows and multiplication
rows alike. -/
theorem WordCircuit.sat_rename (ρ : Nat → Nat) (c : WordCircuit) (w : Nat → BitVec 64) :
    (c.rename ρ).Sat w ↔ c.Sat (w ∘ ρ) := by
  simp only [WordCircuit.Sat, WordCircuit.rename, List.forall_mem_map, WordAndRow.sat_rename,
    IntMul64Row.sat_rename]

/-! ## 3. Bit-Vector Gadget Correctness (64-Bit Add, Sub, Borrow/LTU, OR-Scan, ASR, Mux) -/

/-- Construct a `BitVec 64` from a bit predicate `f : Nat → Bool` on `0 .. 63`. -/
def bitVec64OfFn (f : Nat → Bool) : BitVec 64 :=
  BitVec.ofNat 64 (BitVec.ofBoolListLE ((List.range 64).map f)).toNat

theorem getLsbD_bitVec64OfFn (f : Nat → Bool) {i : Nat} (hi : i < 64) :
    (bitVec64OfFn f).getLsbD i = f i := by
  simp only [bitVec64OfFn, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp

private theorem getLsbD_ge_64 (x : BitVec 64) {i : Nat} (hi : 64 ≤ i) :
    x.getLsbD i = false := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x.toNat / 2 ^ i = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))
  simp [hdiv]

private theorem nat_mod_two_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n.testBit k).toNat := by
  have h1 : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have hdm1 := Nat.div_add_mod n (2 ^ k)
    have hdm2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hr1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hr2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : n = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2) := by
      have : 2 ^ k * (n / 2 ^ k) = (2 ^ k * 2) * (n / 2 ^ k / 2) + 2 ^ k * ((n / 2 ^ k) % 2) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, hdm2]
      omega
    have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
      have : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    calc
      n % (2 ^ k * 2) =
          ((n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2)) % (2 ^ k * 2) :=
        congrArg (· % (2 ^ k * 2)) hdecomp
      _ = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) % (2 ^ k * 2) := Nat.add_mul_mod_self_left _ _ _
      _ = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := Nat.mod_eq_of_lt hlt
  have h2 : (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; simp
  rw [Nat.pow_succ, h1, h2]

private theorem bitvec_toNat_mod_succ (x : BitVec 64) {k : Nat} (_ : k < 64) :
    x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + 2 ^ k * (x.getLsbD k).toNat := by
  rw [← BitVec.testBit_toNat]
  exact nat_mod_two_pow_succ x.toNat k

private theorem bitvec_toNat_mod_64 (x : BitVec 64) : x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt x.isLt

private theorem full_add_bit (xb yb cb : Bool) :
    xb.toNat + yb.toNat + cb.toNat =
      (xb ^^ yb ^^ cb).toNat + 2 * (((xb ^^ cb) && (yb ^^ cb)) ^^ cb).toNat := by
  cases xb <;> cases yb <;> cases cb <;> rfl

private theorem full_sub_bit (xb yb bb : Bool) :
    xb.toNat + 2 * (((xb ^^ yb) && (yb ^^ bb)) ^^ bb).toNat =
      yb.toNat + bb.toNat + (xb ^^ yb ^^ bb).toNat := by
  cases xb <;> cases yb <;> cases bb <;> rfl

private theorem bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> simp at h ⊢

private theorem bv_sub_of_add {a b c : BitVec 64} (h : c = a + b) : a = c - b := by
  apply BitVec.eq_of_toNat_eq
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at hto
  rw [BitVec.toNat_sub, hto]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hsum]
    have h1 : 2 ^ 64 - b.toNat + (a.toNat + b.toNat) = a.toNat + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      have hlt2 : a.toNat + b.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      have hde : a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      calc
        (a.toNat + b.toNat) % 2 ^ 64 = ((a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64) % 2 ^ 64 :=
          congrArg (· % 2 ^ 64) hde
        _ = (a.toNat + b.toNat - 2 ^ 64) % 2 ^ 64 := Nat.add_mod_right _ _
        _ = a.toNat + b.toNat - 2 ^ 64 := Nat.mod_eq_of_lt hlt2
    rw [hmod]
    have h1 : 2 ^ 64 - b.toNat + (a.toNat + b.toNat - 2 ^ 64) = a.toNat := by omega
    rw [h1, Nat.mod_eq_of_lt ha]

/-- Single-row 64-bit addition equation:
`(((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^ ((x ^^^ y ^^^ s) <<< 1) ^^^ (x ^^^ y ^^^ s) = 0#64`. -/
def Add64Eq (x y s : BitVec 64) : Prop :=
  let cin := x ^^^ y ^^^ s
  (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^ (cin <<< 1) ^^^ cin = 0#64

/-- Ripple-carry bit for honest addition witness construction. -/
private def addCarryBit (x y : BitVec 64) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let c := addCarryBit x y i
    ((x.getLsbD i ^^ c) && (y.getLsbD i ^^ c)) ^^ c

/-- Soundness of the 1-row 64-bit addition constraint: `Add64Eq x y s → s = x + y`. -/
theorem add64_sound {x y s : BitVec 64} (h : Add64Eq x y s) : s = x + y := by
  let cin := x ^^^ y ^^^ s
  have hbit : ∀ i, i < 64 →
      ((((y ^^^ s) <<< 1).getLsbD i && ((x ^^^ s) <<< 1).getLsbD i) ^^
        ((cin <<< 1).getLsbD i) ^^ cin.getLsbD i) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [cin, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    exact h0
  have hcin0 : cin.getLsbD 0 = false := by
    have h0 := hbit 0 (by decide)
    simpa [BitVec.getLsbD_shiftLeft] using h0
  have hcin_step : ∀ i, i < 63 →
      cin.getLsbD (i + 1) =
        (((x.getLsbD i ^^ cin.getLsbD i) && (y.getLsbD i ^^ cin.getLsbD i)) ^^ cin.getLsbD i) := by
    intro i hi
    have h1 := hbit (i + 1) (by omega)
    have hs1 : ((y ^^^ s) <<< 1).getLsbD (i + 1) = (x.getLsbD i ^^ cin.getLsbD i) := by
      simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
        BitVec.getLsbD_xor, cin]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl
    have hs2 : ((x ^^^ s) <<< 1).getLsbD (i + 1) = (y.getLsbD i ^^ cin.getLsbD i) := by
      simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
        BitVec.getLsbD_xor, cin]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl
    have hs3 : (cin <<< 1).getLsbD (i + 1) = cin.getLsbD i := by
      simp only [BitVec.getLsbD_shiftLeft, show i + 1 < 64 by omega, decide_true, Bool.true_and,
        show ¬ (i + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
    rw [hs1, hs2, hs3] at h1
    exact bool_eq_of_xor_false h1
  let cout : Nat → Bool := fun k =>
    if k = 0 then false
    else if k < 64 then cin.getLsbD k
    else ((x.getLsbD 63 ^^ cin.getLsbD 63) && (y.getLsbD 63 ^^ cin.getLsbD 63)) ^^ cin.getLsbD 63
  have hinv : ∀ k, k ≤ 64 →
      x.toNat % 2 ^ k + y.toNat % 2 ^ k = s.toNat % 2 ^ k + 2 ^ k * (cout k).toNat := by
    intro k
    induction k with
    | zero => intro _; simp [cout, Nat.mod_one]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hck : cout k = cin.getLsbD k := by
        cases k with
        | zero => simp only [cout, ↓reduceIte, hcin0]
        | succ m =>
          have hm : m + 1 < 64 := by omega
          simp [cout, hm]
      have hck1 : cout (k + 1) =
          (((x.getLsbD k ^^ cin.getLsbD k) && (y.getLsbD k ^^ cin.getLsbD k)) ^^ cin.getLsbD k) := by
        by_cases hlt : k + 1 < 64
        · simp only [cout, Nat.succ_ne_zero, ↓reduceIte, hlt]
          exact hcin_step k (by omega)
        · have hk63 : k = 63 := by omega
          subst hk63
          simp only [cout, show ¬ ((63 : Nat) + 1 = 0) by decide,
            show ¬ ((63 : Nat) + 1 < 64) by decide, ↓reduceIte]
      have hsbit : s.getLsbD k = (x.getLsbD k ^^ y.getLsbD k ^^ cin.getLsbD k) := by
        simp only [cin, BitVec.getLsbD_xor]
        cases x.getLsbD k <;> cases y.getLsbD k <;> cases s.getLsbD k <;> rfl
      rw [bitvec_toNat_mod_succ x (by omega), bitvec_toNat_mod_succ y (by omega),
        bitvec_toNat_mod_succ s (by omega), hck1, hsbit]
      rw [hck] at ihk
      have hscale := congrArg (2 ^ k * ·) (full_add_bit (x.getLsbD k) (y.getLsbD k) (cin.getLsbD k))
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hscale
      rw [Nat.pow_succ]
      omega
  have h64 := hinv 64 (Nat.le_refl 64)
  rw [bitvec_toNat_mod_64, bitvec_toNat_mod_64, bitvec_toNat_mod_64] at h64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h64, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]

/-- Completeness of the 1-row 64-bit addition constraint: `Add64Eq x y (x + y)`. -/
theorem add64_complete (x y : BitVec 64) : Add64Eq x y (x + y) := by
  let s' : BitVec 64 := bitVec64OfFn fun i =>
    x.getLsbD i ^^ y.getLsbD i ^^ addCarryBit x y i
  have hcin : ∀ i, i < 64 → (x ^^^ y ^^^ s').getLsbD i = addCarryBit x y i := by
    intro i hi
    simp only [BitVec.getLsbD_xor, s', getLsbD_bitVec64OfFn _ hi]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases addCarryBit x y i <;> rfl
  have hEq : Add64Eq x y s' := by
    unfold Add64Eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero =>
      have h0 : (x.getLsbD 0 ^^ y.getLsbD 0 ^^ s'.getLsbD 0) = false := by
        simpa [BitVec.getLsbD_xor, addCarryBit] using hcin 0 (by decide)
      simp only [BitVec.getLsbD_shiftLeft, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and,
        show (0 : Nat) < 1 by decide, Bool.not_true, Bool.false_and, Bool.false_xor, h0]
    | succ j =>
      have h1 : ((y ^^^ s') <<< 1).getLsbD (j + 1) = (x.getLsbD j ^^ addCarryBit x y j) := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
          BitVec.getLsbD_xor, s', getLsbD_bitVec64OfFn _ (show j < 64 by omega)]
        cases x.getLsbD j <;> cases y.getLsbD j <;> cases addCarryBit x y j <;> rfl
      have h2 : ((x ^^^ s') <<< 1).getLsbD (j + 1) = (y.getLsbD j ^^ addCarryBit x y j) := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
          BitVec.getLsbD_xor, s', getLsbD_bitVec64OfFn _ (show j < 64 by omega)]
        cases x.getLsbD j <;> cases y.getLsbD j <;> cases addCarryBit x y j <;> rfl
      have h3 : ((x ^^^ y ^^^ s') <<< 1).getLsbD (j + 1) = addCarryBit x y j := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
        exact hcin j (by omega)
      have h4 : (x.getLsbD (j + 1) ^^ y.getLsbD (j + 1) ^^ s'.getLsbD (j + 1)) = addCarryBit x y (j + 1) := by
        simpa [BitVec.getLsbD_xor] using hcin (j + 1) hi
      rw [h1, h2, h3, h4]
      simp only [addCarryBit]
      cases x.getLsbD j <;> cases y.getLsbD j <;> cases addCarryBit x y j <;> rfl
  have hs' : s' = x + y := add64_sound hEq
  rwa [← hs']

/-- Single-row 64-bit borrow-scan equation:
`((x ^^^ y) &&& (y ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64`. -/
def Borrow64Eq (x y c : BitVec 64) : Prop :=
  ((x ^^^ y) &&& (y ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64

/-- Ripple-borrow bit for honest borrow-scan witness construction. -/
private def borrowBit (x y : BitVec 64) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let b := borrowBit x y i
    ((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ b)) ^^ b

/-- Honest 64-bit borrow word whose bit `i` is the borrow out of bit `i` in `x - y`. -/
def borrowWord (x y : BitVec 64) : BitVec 64 :=
  bitVec64OfFn fun i => borrowBit x y (i + 1)

theorem borrow64_sound {x y c : BitVec 64} (h : Borrow64Eq x y c) :
    c.getLsbD 63 = decide (x.toNat < y.toNat) := by
  let d := x ^^^ y ^^^ (c <<< 1)
  have hbit : ∀ i, i < 64 →
      (((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^
        (c <<< 1).getLsbD i ^^ c.getLsbD i) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
    exact h0
  have hstep : ∀ i, i < 64 →
      c.getLsbD i =
        (((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^ (c <<< 1).getLsbD i) :=
    fun i hi => bool_eq_of_xor_false (hbit i hi)
  let bin : Nat → Bool := fun k => if k = 0 then false else c.getLsbD (k - 1)
  have hinv : ∀ k, k ≤ 64 →
      x.toNat % 2 ^ k + 2 ^ k * (bin k).toNat = y.toNat % 2 ^ k + d.toNat % 2 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [bin, Nat.mod_one]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hsh : (c <<< 1).getLsbD k = bin k := by
        cases k with
        | zero => simp [bin]
        | succ m =>
          simp only [bin, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            BitVec.getLsbD_shiftLeft, show m + 1 < 64 by omega, decide_true, Bool.true_and,
            show ¬ (m + 1 < 1) by omega, decide_false, Bool.not_false]
      have hbin1 : bin (k + 1) =
          (((x.getLsbD k ^^ y.getLsbD k) && (y.getLsbD k ^^ bin k)) ^^ bin k) := by
        simp only [bin, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hstep k (by omega), hsh]
      have hdbit : d.getLsbD k = (x.getLsbD k ^^ y.getLsbD k ^^ bin k) := by
        simp only [d, BitVec.getLsbD_xor, hsh]
      rw [bitvec_toNat_mod_succ x (by omega), bitvec_toNat_mod_succ y (by omega),
        bitvec_toNat_mod_succ d (by omega), hbin1, hdbit]
      have hscale := congrArg (2 ^ k * ·) (full_sub_bit (x.getLsbD k) (y.getLsbD k) (bin k))
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hscale
      rw [Nat.pow_succ]
      omega
  have h64 := hinv 64 (Nat.le_refl 64)
  rw [bitvec_toNat_mod_64, bitvec_toNat_mod_64, bitvec_toNat_mod_64] at h64
  simp only [bin, show (64 : Nat) ≠ 0 by decide, ↓reduceIte] at h64
  have hdlt := d.isLt
  have hxlt := x.isLt
  have hylt := y.isLt
  cases hc : c.getLsbD 63
  · rw [hc] at h64; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at h64
    by_cases hlt : x.toNat < y.toNat
    · omega
    · simp [hlt]
  · rw [hc] at h64; simp only [Bool.toNat_true, Nat.mul_one] at h64
    by_cases hlt : x.toNat < y.toNat
    · simp [hlt]
    · omega

theorem borrow64_complete (x y : BitVec 64) : Borrow64Eq x y (borrowWord x y) := by
  unfold Borrow64Eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  have hcur : (borrowWord x y).getLsbD i = borrowBit x y (i + 1) :=
    getLsbD_bitVec64OfFn _ hi
  have hprev : ((borrowWord x y) <<< 1).getLsbD i = borrowBit x y i := by
    cases i with
    | zero => simp [borrowBit]
    | succ j =>
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
        show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel]
      exact getLsbD_bitVec64OfFn _ (by omega)
  rw [hcur, hprev]
  simp only [borrowBit]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases borrowBit x y i <;> rfl

theorem srl63_eq_bit63 (c : BitVec 64) :
    c >>> 63 = if c.getLsbD 63 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  cases i with
  | zero =>
    cases hc : c.getLsbD 63 <;> simp
  | succ j =>
    have hdiv : 1 / 2 ^ (j + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide)
        (Nat.pow_le_pow_right (by decide) (show 1 ≤ j + 1 by omega)))
    have hge : c.getLsbD (63 + (j + 1)) = false := getLsbD_ge_64 c (by omega)
    cases hc : c.getLsbD 63 <;>
      simp [hge, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]

theorem borrow64_srl63 {x y c : BitVec 64} (h : Borrow64Eq x y c) :
    c >>> 63 = if x.toNat < y.toNat then 1#64 else 0#64 := by
  rw [srl63_eq_bit63, borrow64_sound h]
  by_cases hlt : x.toNat < y.toNat <;> simp [hlt]

private theorem uint8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  exact BitVec.toNat_ofNat n 8

theorem sar63_eq_mask (c : BitVec 64) :
    c.sshiftRight 63 = if c.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hnotge : ¬ (64 ≤ i) := by omega
  simp only [hnotge, decide_false, Bool.not_false, Bool.true_and]
  have hmsb : c.msb = c.getLsbD 63 := by
    rw [BitVec.msb_eq_getLsbD_last]
  by_cases hlt : 63 + i < 64
  · have hi0 : i = 0 := by omega
    subst hi0
    cases hc : c.getLsbD 63
    · simp
    · simp only [show (63 : Nat) + 0 < 64 by decide, ↓reduceIte]
      rw [BitVec.getLsbD_allOnes]; decide
  · simp only [hlt, ↓reduceIte, hmsb]
    cases hc : c.getLsbD 63
    · simp
    · simp only [↓reduceIte]
      rw [BitVec.getLsbD_allOnes]
      simp [hi]

theorem orScan_sound_bit63 {z c : BitVec 64}
    (h : (z &&& (z ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64) :
    c.getLsbD 63 = decide (z ≠ 0#64) := by
  have hb : Borrow64Eq 0#64 z c := by
    simpa [Borrow64Eq] using h
  have h1 := borrow64_sound hb
  have hiff : (0 < z.toNat) ↔ (z ≠ 0#64) := by
    constructor
    · intro hpos heq; subst heq; simp at hpos
    · intro hne
      by_cases hz : z.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hne
      · omega
  rw [h1]
  by_cases hne : z ≠ 0#64
  · have : 0 < z.toNat := hiff.mpr hne
    simp [hne, this]
  · have : ¬ (0 < z.toNat) := fun hp => hne (hiff.mp hp)
    simp [hne, this]

theorem orScan_srl63 {z c : BitVec 64}
    (h : (z &&& (z ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64) :
    c >>> 63 = if z ≠ 0#64 then 1#64 else 0#64 := by
  rw [srl63_eq_bit63, orScan_sound_bit63 h]
  by_cases hne : z ≠ 0#64 <;> simp [hne]

theorem orScan_sar63 {z c : BitVec 64}
    (h : (z &&& (z ^^^ (c <<< 1))) ^^^ (c <<< 1) ^^^ c = 0#64) :
    c.sshiftRight 63 = if z ≠ 0#64 then BitVec.allOnes 64 else 0#64 := by
  rw [sar63_eq_mask, orScan_sound_bit63 h]
  by_cases hne : z ≠ 0#64 <;> simp [hne]

theorem orScan_complete (z : BitVec 64) :
    (z &&& (z ^^^ ((borrowWord 0#64 z) <<< 1))) ^^^ ((borrowWord 0#64 z) <<< 1) ^^^ (borrowWord 0#64 z) = 0#64 := by
  simpa [Borrow64Eq] using borrow64_complete 0#64 z

private theorem sshiftRight_toNat_eq_evalBOp_asr (x : BitVec 64) (k : Nat) (y : Nat) :
    (x.sshiftRight (min k 63)).toNat = evalBOp (.asr k) x.toNat y := by
  have hmod : x.toNat % W64 = x.toNat := Nat.mod_eq_of_lt (by simpa [W64] using x.isLt)
  simp only [evalBOp, hmod]
  have hmsb : x.msb = decide (9223372036854775808 ≤ x.toNat) := by
    simpa using BitVec.msb_eq_decide (x := x)
  by_cases hlt : x.toNat < 9223372036854775808
  · simp only [hlt, ↓reduceIte]
    have hmsbf : x.msb = false := by rw [hmsb]; simp; omega
    have heq : x.sshiftRight (min k 63) = x >>> (min k 63) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight]
      have hnotge : ¬ (64 ≤ i) := by omega
      simp only [hnotge, decide_false, Bool.not_false, Bool.true_and]
      split
      · rfl
      · rename_i hge
        rw [hmsbf, getLsbD_ge_64 x (by omega)]
    rw [heq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    by_cases hk : k ≤ 63
    · rw [Nat.min_eq_left hk]
    · rw [Nat.min_eq_right (by omega)]
      have h1 : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : x.toNat / 2 ^ k = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show x.toNat < 2 ^ 63 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
  · simp only [hlt, ↓reduceIte]
    have hmsbt : x.msb = true := by rw [hmsb]; simp; omega
    let m := min k 63
    have htarget : BitVec.ofNat 64 (x.toNat / 2 ^ k + (W64 - 2 ^ (64 - k))) = x.sshiftRight m := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ofNat]
      have hnotge : ¬ (64 ≤ i) := by omega
      simp only [hi, decide_true, hnotge, decide_false, Bool.not_false, Bool.true_and]
      have hdiv_lt : x.toNat / 2 ^ k < 2 ^ (64 - k) := by
        by_cases hk64 : k < 64
        · have hpow : W64 = 2 ^ (64 - k) * 2 ^ k := by
            rw [← Nat.pow_add, show 64 - k + k = 64 by omega]; rfl
          have hlt64 : x.toNat < 2 ^ (64 - k) * 2 ^ k := by rw [← hpow]; exact x.isLt
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hlt64
        · have hdiv0 : x.toNat / 2 ^ k = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hdiv0]; exact Nat.two_pow_pos _
      have hshift_eq : (x.toNat / 2 ^ k + (W64 - 2 ^ (64 - k))).testBit i =
          if i < 64 - k then (x.toNat / 2 ^ k).testBit i else true := by
        have hdecomp : W64 - 2 ^ (64 - k) = 2 ^ (64 - k) * (2 ^ (min k 64) - 1) := by
          have hpow : W64 = 2 ^ (64 - k) * 2 ^ (min k 64) := by
            rw [← Nat.pow_add, show 64 - k + min k 64 = 64 by omega]; rfl
          rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [hdecomp, Nat.testBit_eq_decide_div_mod_eq]
        by_cases hik : i < 64 - k
        · simp only [hik, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          have hpowi : 2 ^ (64 - k) = 2 ^ i * 2 ^ (64 - k - i) := by
            rw [← Nat.pow_add, show i + (64 - k - i) = 64 - k by omega]
          have hpowi2 : 2 ^ (64 - k - i) = 2 * 2 ^ (64 - k - i - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          rw [hpowi, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
            hpowi2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
        · simp only [hik, ↓reduceIte]
          have hpowi : 2 ^ i = 2 ^ (64 - k) * 2 ^ (i - (64 - k)) := by
            rw [← Nat.pow_add, show 64 - k + (i - (64 - k)) = i by omega]
          have hdiv1 : (x.toNat / 2 ^ k + 2 ^ (64 - k) * (2 ^ (min k 64) - 1)) / 2 ^ i =
              (2 ^ (min k 64) - 1) / 2 ^ (i - (64 - k)) := by
            rw [hpowi, ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos (64 - k)),
              Nat.div_eq_of_lt hdiv_lt, Nat.zero_add]
          rw [hdiv1]
          have hones : ((2 ^ (min k 64) - 1) / 2 ^ (i - (64 - k))) % 2 = 1 := by
            let a := i - (64 - k)
            let b := min k 64 - a
            have hab : a + b = min k 64 := by omega
            have hb1 : 1 ≤ b := by omega
            have hpowm : 2 ^ (min k 64) = 2 ^ a * 2 ^ b := by rw [← Nat.pow_add, hab]
            have hpa : 1 ≤ 2 ^ a := Nat.two_pow_pos a
            have hpb : 1 ≤ 2 ^ b := Nat.two_pow_pos b
            have h1 : 2 ^ (min k 64) - 1 = (2 ^ a - 1) + 2 ^ a * (2 ^ b - 1) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpowm]
              have hle : 2 ^ a ≤ 2 ^ (min k 64) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hdivm : (2 ^ (min k 64) - 1) / 2 ^ a = 2 ^ b - 1 := by
              rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
                Nat.div_eq_of_lt (by omega), Nat.zero_add]
            change (2 ^ (min k 64) - 1) / 2 ^ a % 2 = 1
            rw [hdivm]
            have hpow2 : 2 ^ b = 2 * 2 ^ (b - 1) := by
              rw [← Nat.pow_succ']; congr 1; omega
            have hp := Nat.two_pow_pos (b - 1)
            omega
          simp [hones]
      rw [hshift_eq]
      by_cases hk : k ≤ 63
      · have hm_eq : m = k := Nat.min_eq_left hk
        rw [hm_eq]
        by_cases hlt' : k + i < 64
        · have hik : i < 64 - k := by omega
          simp only [hik, ↓reduceIte, hlt']
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq,
            Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        · have hik : ¬ (i < 64 - k) := by omega
          simp only [hik, ↓reduceIte, hlt', hmsbt]
      · have hm_eq : m = 63 := Nat.min_eq_right (by omega)
        have h64k : 64 - k = 0 := by omega
        simp only [h64k, Nat.not_lt_zero, ↓reduceIte, hm_eq]
        by_cases hlt' : 63 + i < 64
        · have hi0 : i = 0 := by omega
          subst hi0
          simp only [hlt', ↓reduceIte]
          have h63 : x.getLsbD 63 = true := by
            rw [← BitVec.msb_eq_getLsbD_last]; exact hmsbt
          exact h63.symm
        · simp only [hlt', ↓reduceIte, hmsbt]
    have hltW : x.toNat / 2 ^ k + (W64 - 2 ^ (64 - k)) < W64 := by
      have hdiv_lt : x.toNat / 2 ^ k < 2 ^ (64 - k) := by
        by_cases hk64 : k < 64
        · have hpow : W64 = 2 ^ (64 - k) * 2 ^ k := by
            rw [← Nat.pow_add, show 64 - k + k = 64 by omega]; rfl
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [← hpow]; exact x.isLt)
        · have : x.toNat / 2 ^ k = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [this]; exact Nat.two_pow_pos _
      have hle : 2 ^ (64 - k) ≤ W64 := by
        show 2 ^ (64 - k) ≤ 2 ^ 64
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [← htarget, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [W64] using hltW)

/-! ## 4. Direct 64-Bit Region Builder -/

/-- Builder state accumulating 64-bit `WordAndRow` and `IntMul64Row` constraints in O(1) per
emitted row (stored reversed and reversed once on finalization). -/
structure WBuild where
  nextWord : Nat
  revAndRows : List WordAndRow
  revMulRows : List IntMul64Row
  deriving Repr

def WBuild.Sat (st : WBuild) (w : Nat → BitVec 64) : Prop :=
  (∀ r ∈ st.revAndRows, r.Sat w) ∧ (∀ r ∈ st.revMulRows, r.Sat w)

def WBuild.Bounded (st : WBuild) : Prop :=
  (∀ r ∈ st.revAndRows, r.Bounded st.nextWord) ∧
    (∀ r ∈ st.revMulRows, r.Bounded st.nextWord)

/-- Monotonicity relation between two builder states: `st2` only allocates fresh words and adds
new constraints. -/
structure WStep (st1 st2 : WBuild) : Prop where
  le_next : st1.nextWord ≤ st2.nextWord
  sub_and : ∀ r ∈ st1.revAndRows, r ∈ st2.revAndRows
  sub_mul : ∀ r ∈ st1.revMulRows, r ∈ st2.revMulRows

theorem WStep.refl (st : WBuild) : WStep st st :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem WStep.trans {s1 s2 s3 : WBuild} (h12 : WStep s1 s2) (h23 : WStep s2 s3) : WStep s1 s3 :=
  ⟨Nat.le_trans h12.le_next h23.le_next,
   fun r hr => h23.sub_and r (h12.sub_and r hr),
   fun r hr => h23.sub_mul r (h12.sub_mul r hr)⟩

theorem WStep.sat {s1 s2 : WBuild} (h : WStep s1 s2) {w : Nat → BitVec 64} (hsat : s2.Sat w) :
    s1.Sat w :=
  ⟨fun r hr => hsat.1 r (h.sub_and r hr), fun r hr => hsat.2 r (h.sub_mul r hr)⟩

private def emitAnd (row : WordAndRow) (st : WBuild) : WBuild :=
  { st with revAndRows := row :: st.revAndRows }

private def emitMul (row : IntMul64Row) (st : WBuild) : WBuild :=
  { st with revMulRows := row :: st.revMulRows }

@[simp] private theorem emitAnd_nextWord (row : WordAndRow) (st : WBuild) :
    (emitAnd row st).nextWord = st.nextWord := rfl
@[simp] private theorem emitAnd_revAndRows (row : WordAndRow) (st : WBuild) :
    (emitAnd row st).revAndRows = row :: st.revAndRows := rfl
@[simp] private theorem emitAnd_revMulRows (row : WordAndRow) (st : WBuild) :
    (emitAnd row st).revMulRows = st.revMulRows := rfl

@[simp] private theorem emitMul_nextWord (row : IntMul64Row) (st : WBuild) :
    (emitMul row st).nextWord = st.nextWord := rfl
@[simp] private theorem emitMul_revAndRows (row : IntMul64Row) (st : WBuild) :
    (emitMul row st).revAndRows = st.revAndRows := rfl
@[simp] private theorem emitMul_revMulRows (row : IntMul64Row) (st : WBuild) :
    (emitMul row st).revMulRows = row :: st.revMulRows := rfl

/-- Update a word trace at a single fresh index `idx`. -/
private def setW (w : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = idx then v else w k

private theorem setW_self (w : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) :
    setW w idx v idx = v := by simp [setW]

private theorem setW_ne (w : Nat → BitVec 64) {idx k : Nat} (v : BitVec 64) (h : k ≠ idx) :
    setW w idx v k = w k := by simp [setW, h]

private theorem setW_lt (w : Nat → BitVec 64) {idx k : Nat} (v : BitVec 64) (h : k < idx) :
    setW w idx v k = w k := setW_ne w v (by omega)

/-- Emit a constant word `c`. -/
def emitConst (c : BitVec 64) (st : WBuild) : Nat × WBuild :=
  let out := st.nextWord
  let st1 := { st with nextWord := out + 1 }
  let row := WordAndRow.eqLin (WordLin.word out) (WordLin.const c)
  (out, emitAnd row st1)

/-- Emit one 64-bit `BOp` primitive on wire indices `x`, `y`. -/
def emitPrim (op : BOp) (x y : Nat) (st : WBuild) : Nat × WBuild :=
  match op with
  | .and =>
    let out := st.nextWord
    let st1 := { st with nextWord := out + 1 }
    let row : WordAndRow := ⟨WordLin.word x, WordLin.word y, WordLin.word out⟩
    (out, emitAnd row st1)
  | .xor =>
    let out := st.nextWord
    let st1 := { st with nextWord := out + 1 }
    let row := WordAndRow.eqLin (WordLin.word out) ((WordLin.word x).xor (WordLin.word y))
    (out, emitAnd row st1)
  | .or =>
    let out := st.nextWord
    let st1 := { st with nextWord := out + 1 }
    let row : WordAndRow :=
      ⟨WordLin.word x, WordLin.word y, ((WordLin.word x).xor (WordLin.word y)).xor (WordLin.word out)⟩
    (out, emitAnd row st1)
  | .shl k =>
    if k = 0 then (x, st)
    else if 64 ≤ k then emitConst 0#64 st
    else
      let out := st.nextWord
      let st1 := { st with nextWord := out + 1 }
      let row := WordAndRow.eqLin (WordLin.word out) (WordLin.shift x (.sll (UInt8.ofNat k)))
      (out, emitAnd row st1)
  | .lsr k =>
    if k = 0 then (x, st)
    else if 64 ≤ k then emitConst 0#64 st
    else
      let out := st.nextWord
      let st1 := { st with nextWord := out + 1 }
      let row := WordAndRow.eqLin (WordLin.word out) (WordLin.shift x (.srl (UInt8.ofNat k)))
      (out, emitAnd row st1)
  | .asr k =>
    if k = 0 then (x, st)
    else
      let out := st.nextWord
      let st1 := { st with nextWord := out + 1 }
      let row := WordAndRow.eqLin (WordLin.word out) (WordLin.shift x (.sar (UInt8.ofNat (min k 63))))
      (out, emitAnd row st1)
  | .add =>
    let out := st.nextWord
    let st1 := { st with nextWord := out + 1 }
    let aLin := (WordLin.shift y (.sll 1)).xor (WordLin.shift out (.sll 1))
    let bLin := (WordLin.shift x (.sll 1)).xor (WordLin.shift out (.sll 1))
    let cin := ((WordLin.word x).xor (WordLin.word y)).xor (WordLin.word out)
    let cinSll := ((WordLin.shift x (.sll 1)).xor (WordLin.shift y (.sll 1))).xor (WordLin.shift out (.sll 1))
    let row : WordAndRow := ⟨aLin, bLin, cinSll.xor cin⟩
    (out, emitAnd row st1)
  | .sub =>
    let out := st.nextWord
    let st1 := { st with nextWord := out + 1 }
    let aLin := (WordLin.shift y (.sll 1)).xor (WordLin.shift x (.sll 1))
    let bLin := (WordLin.shift out (.sll 1)).xor (WordLin.shift x (.sll 1))
    let cin := ((WordLin.word out).xor (WordLin.word y)).xor (WordLin.word x)
    let cinSll := ((WordLin.shift out (.sll 1)).xor (WordLin.shift y (.sll 1))).xor (WordLin.shift x (.sll 1))
    let row : WordAndRow := ⟨aLin, bLin, cinSll.xor cin⟩
    (out, emitAnd row st1)
  | .mul =>
    let lo := st.nextWord
    let hi := st.nextWord + 1
    let st1 := { st with nextWord := st.nextWord + 2 }
    let row : IntMul64Row := ⟨WordLin.word x, WordLin.word y, WordLin.word lo, WordLin.word hi⟩
    (lo, emitMul row st1)
  | .ltu =>
    let borrow := st.nextWord
    let out := st.nextWord + 1
    let st1 := { st with nextWord := st.nextWord + 2 }
    let row1 : WordAndRow :=
      ⟨(WordLin.word x).xor (WordLin.word y),
       (WordLin.word y).xor (WordLin.shift borrow (.sll 1)),
       (WordLin.shift borrow (.sll 1)).xor (WordLin.word borrow)⟩
    let row2 := WordAndRow.eqLin (WordLin.word out) (WordLin.shift borrow (.srl 63))
    (out, emitAnd row2 (emitAnd row1 st1))
  | .notLower =>
    let borrow := st.nextWord
    let out := st.nextWord + 1
    let st1 := { st with nextWord := st.nextWord + 2 }
    let row1 : WordAndRow :=
      ⟨(WordLin.word x).xor (WordLin.word y),
       (WordLin.word y).xor (WordLin.shift borrow (.sll 1)),
       (WordLin.shift borrow (.sll 1)).xor (WordLin.word borrow)⟩
    let row2 := WordAndRow.eqLin (WordLin.word out) ((WordLin.const 1#64).xor (WordLin.shift borrow (.srl 63)))
    (out, emitAnd row2 (emitAnd row1 st1))
  | .ne =>
    let scan := st.nextWord
    let out := st.nextWord + 1
    let st1 := { st with nextWord := st.nextWord + 2 }
    let diff := (WordLin.word x).xor (WordLin.word y)
    let row1 : WordAndRow :=
      ⟨diff, diff.xor (WordLin.shift scan (.sll 1)), (WordLin.shift scan (.sll 1)).xor (WordLin.word scan)⟩
    let row2 := WordAndRow.eqLin (WordLin.word out) (WordLin.shift scan (.srl 63))
    (out, emitAnd row2 (emitAnd row1 st1))
  | .eq =>
    let scan := st.nextWord
    let out := st.nextWord + 1
    let st1 := { st with nextWord := st.nextWord + 2 }
    let diff := (WordLin.word x).xor (WordLin.word y)
    let row1 : WordAndRow :=
      ⟨diff, diff.xor (WordLin.shift scan (.sll 1)), (WordLin.shift scan (.sll 1)).xor (WordLin.word scan)⟩
    let row2 := WordAndRow.eqLin (WordLin.word out) ((WordLin.const 1#64).xor (WordLin.shift scan (.srl 63)))
    (out, emitAnd row2 (emitAnd row1 st1))
  | .div | .rem => emitConst 0#64 st

/-- Emit a mux row selecting `outT[j]` vs `outE[j]` using `sar(63, scanWord)` for each pair whose
two words differ; a pair of one word is that word, with no row. -/
def emitMuxList (scanWord : Nat) : List (Nat × Nat) → WBuild → List Nat × WBuild
  | [], st => ([], st)
  | (tW, eW) :: rest, st =>
    if tW = eW then
      let (outs, st1) := emitMuxList scanWord rest st
      (tW :: outs, st1)
    else
    let out := st.nextWord
    let st1 := { st with nextWord := out + 1 }
    let row : WordAndRow :=
      ⟨WordLin.shift scanWord (.sar 63),
       (WordLin.word tW).xor (WordLin.word eW),
       (WordLin.word eW).xor (WordLin.word out)⟩
    let (outs, st2) := emitMuxList scanWord rest (emitAnd row st1)
    (out :: outs, st2)

/-- Emit a `gamma` branch multiplexer on condition word `cond` and branch output arrays
`outT`, `outE` of size `m`: 1 OR-scan row + one mux row for each port whose two branches leave
different words. A port both branches leave as the same word (one neither branch assigns) is
that word. -/
def emitGamma (m : Nat) (cond : Nat) (outT outE : Array Nat) (st : WBuild) : Array Nat × WBuild :=
  let scan := st.nextWord
  let st1 := { st with nextWord := scan + 1 }
  let scanRow : WordAndRow :=
    ⟨WordLin.word cond,
     (WordLin.word cond).xor (WordLin.shift scan (.sll 1)),
     (WordLin.shift scan (.sll 1)).xor (WordLin.word scan)⟩
  let pairs := (List.range m).map fun j => (outT.getD j 0, outE.getD j 0)
  let (outs, st2) := emitMuxList scan pairs (emitAnd scanRow st1)
  (outs.toArray, st2)

/-- Lower `theta n body` by iterating `lower` `n` times. -/
def lowerThetaAux (step : Array Nat → WBuild → Array Nat × WBuild) :
    Nat → Array Nat → WBuild → Array Nat × WBuild
  | 0, ins, st => (ins, st)
  | n + 1, ins, st =>
    let (mid, st1) := step ins st
    lowerThetaAux step n mid st1

/-- Direct 64-bit lowering of a `Region a b` from input word indices `ins` (array of size `a`). -/
def lowerWordRegionAux : {a b : Nat} → Region a b → Array Nat → WBuild → Array Nat × WBuild
  | _, _, .prim op, ins, st =>
    let (out, st1) := emitPrim op (ins.getD 0 0) (ins.getD 1 0) st
    (#[out], st1)
  | _, _, .const c, _, st =>
    let (out, st1) := emitConst (BitVec.ofNat 64 c) st
    (#[out], st1)
  | _, _, .wire f, ins, st =>
    (Array.ofFn (fun j => ins.getD (f j).val 0), st)
  | _, _, .seq f g, ins, st =>
    let (mid, st1) := lowerWordRegionAux f ins st
    lowerWordRegionAux g mid st1
  | _, _, .par (a := a) (b := b) (c := c) (d := d) f g, ins, st =>
    let insL := Array.ofFn (fun i : Fin a => ins.getD i.val 0)
    let insR := Array.ofFn (fun i : Fin c => ins.getD (a + i.val) 0)
    let (outL, st1) := lowerWordRegionAux f insL st
    let (outR, st2) := lowerWordRegionAux g insR st1
    let out := Array.ofFn (fun j : Fin (b + d) =>
      if j.val < b then outL.getD j.val 0 else outR.getD (j.val - b) 0)
    (out, st2)
  | _, _, .gamma (n := n) (m := m) t e, ins, st =>
    let base := Array.ofFn (fun i : Fin n => ins.getD i.val 0)
    let cond := ins.getD n 0
    let (outT, st1) := lowerWordRegionAux t base st
    let (outE, st2) := lowerWordRegionAux e base st1
    emitGamma m cond outT outE st2
  | _, _, .theta n body, ins, st =>
    lowerThetaAux (lowerWordRegionAux body) n ins st
  | _, b, .matVec _ _ _, _, st => (Array.replicate b 0, st)
  | _, b, .hadamard _, _, st => (Array.replicate b 0, st)
  | _, _, .lut _, _, st => (Array.replicate 1 0, st)
  | _, b, .optic _ _, _, st => (Array.replicate b 0, st)

/-- Copy `b` output wire indices to contiguous fresh words `[st.nextWord, st.nextWord + b)`. -/
def emitCopyOutputs (outs : Array Nat) : List Nat → WBuild → WBuild
  | [], st => st
  | j :: js, st =>
    let dst := st.nextWord
    let st1 := { st with nextWord := dst + 1 }
    let row := WordAndRow.eqLin (WordLin.word dst) (WordLin.word (outs.getD j 0))
    emitCopyOutputs outs js (emitAnd row st1)

/-- Compile any `Region a b` directly into a 64-bit `WordCircuit`. The fields read the lowering
through projections, so the circuit is a structure before anything is lowered: a proof that
compares two descriptions of one circuit's field never makes the kernel lower the region. -/
def compileWordRegion {a b : Nat} (r : Region a b) : WordCircuit :=
  let low := lowerWordRegionAux r (Array.ofFn (fun i : Fin a => i.val)) ⟨a, [], []⟩
  let st2 := emitCopyOutputs low.1 (List.range b) low.2
  { numWords := st2.nextWord
    inputWords := a
    outputOffset := low.2.nextWord
    outputWords := b
    andRows := st2.revAndRows.reverse
    mulRows := st2.revMulRows.reverse }

/-- Compile a fragment statement `p` under layout `L` directly into a 64-bit `WordCircuit`. -/
def compileWordCircuit (L : Layout) (p : FStmt) : WordCircuit :=
  compileWordRegion (fragRegion L p)

/-! ## 5. Soundness & Completeness Proofs for Direct 64-Bit Lowering -/

private theorem array_getD_ofFn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD, Array.size_ofFn, i.isLt]

private theorem list_getD_toArray {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  simp only [Array.getD, List.size_toArray, List.getD_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · simp [hi]
  · simp [hi]

private theorem emitConst_spec (c : BitVec 64) (st : WBuild) (hb : st.Bounded) :
    let (out, st1) := emitConst c st
    WStep st st1 ∧ out < st1.nextWord ∧ st1.Bounded ∧
      (∀ w, st1.Sat w → w out = c) ∧
      (∀ w, st.Sat w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st1.Sat w') := by
  refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
    by simp, ?_, ?_, ?_⟩
  · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp)) (WordLin.bounded_const _ c)
    · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
  · intro w hsat
    have hrow := hsat.1 _ List.mem_cons_self
    rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_const] at hrow
    exact hrow
  · intro w hsat
    refine ⟨setW w st.nextWord c, fun k hk => setW_lt w c hk, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_const, setW_self]
      · exact (WordAndRow.sat_congr (hb.1 r hr) (fun k hk => (setW_lt w c hk).symm)).mp (hsat.1 r hr)
    · intro r hr
      exact (IntMul64Row.sat_congr (hb.2 r hr) (fun k hk => (setW_lt w c hk).symm)).mp (hsat.2 r hr)

private theorem shiftLeft1_sll (v : BitVec 64) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl
private theorem shiftRight63_srl (v : BitVec 64) : (ShiftOp.srl 63).eval v = v >>> 63 := rfl
private theorem shiftRight63_sar (v : BitVec 64) : (ShiftOp.sar 63).eval v = v.sshiftRight 63 := rfl

private theorem sll1_xor_dist (a b : BitVec 64) : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 1 <;> simp [h1]

private theorem bv_or_of_and_xor {a b o : BitVec 64} (h : (a &&& b) = (a ^^^ b) ^^^ o) : o = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h0 := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at h0
  simp only [BitVec.getLsbD_or]
  generalize a.getLsbD i = av at h0 ⊢
  generalize b.getLsbD i = bv at h0 ⊢
  generalize o.getLsbD i = ov at h0 ⊢
  cases av <;> cases bv <;> cases ov <;> simp at h0 ⊢

private theorem bv_mux_of_and_xor {m t e o : BitVec 64} (h : (m &&& (t ^^^ e)) = (e ^^^ o)) :
    o = ((m &&& (t ^^^ e)) ^^^ e) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h0 := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at h0 ⊢
  generalize m.getLsbD i = mv at h0 ⊢
  generalize t.getLsbD i = tv at h0 ⊢
  generalize e.getLsbD i = ev at h0 ⊢
  generalize o.getLsbD i = ov at h0 ⊢
  cases mv <;> cases tv <;> cases ev <;> cases ov <;> simp at h0 ⊢

private theorem bv_mux_and_xor_complete (m t e : BitVec 64) :
    (m &&& (t ^^^ e)) = (e ^^^ ((m &&& (t ^^^ e)) ^^^ e)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases m.getLsbD i <;> cases t.getLsbD i <;> cases e.getLsbD i <;> rfl

/-- The multiplier allocates two consecutive words after the existing inputs.
All four indices are in the enlarged witness. -/
theorem IntMul64Row.fresh_bounded {n x y : Nat} (hx : x < n) (hy : y < n) :
    IntMul64Row.Bounded (n + 2)
      ⟨WordLin.word x, WordLin.word y, WordLin.word n, WordLin.word (n + 1)⟩ :=
  ⟨WordLin.bounded_word (by omega), WordLin.bounded_word (by omega),
    WordLin.bounded_word (by omega), WordLin.bounded_word (by omega)⟩

private theorem emitPrim_spec (op : BOp) (hop : op.IsWord) (x y : Nat) (st : WBuild)
    (hx : x < st.nextWord) (hy : y < st.nextWord) (hb : st.Bounded) :
    let (out, st1) := emitPrim op x y st
    WStep st st1 ∧ out < st1.nextWord ∧ st1.Bounded ∧
      (∀ w, st1.Sat w → (w out).toNat = evalBOp op (w x).toNat (w y).toNat) ∧
      (∀ w, st.Sat w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st1.Sat w') := by
  cases op with
  | div => exact hop.elim
  | rem => exact hop.elim
  | and =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨WordLin.bounded_word (by simp; omega), WordLin.bounded_word (by simp; omega),
          WordLin.bounded_word (by simp)⟩
      · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hrow := hsat.1 _ List.mem_cons_self
      rw [WordAndRow.sat_iff, WordLin.eval_word, WordLin.eval_word, WordLin.eval_word] at hrow
      rw [← hrow, BitVec.toNat_and]
      have hlt : (w x).toNat &&& (w y).toNat < W64 := by
        rw [← BitVec.toNat_and]; exact (w x &&& w y).isLt
      simp only [evalBOp, Nat.mod_eq_of_lt hlt]
    · intro w hsat
      refine ⟨setW w st.nextWord (w x &&& w y), fun k hk => setW_lt w _ hk, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_iff, WordLin.eval_word, WordLin.eval_word, WordLin.eval_word,
            setW_lt w _ hx, setW_lt w _ hy, setW_self]
        · exact (WordAndRow.sat_congr (hb.1 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.2 r hr)
  | xor =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
          (WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)))
      · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hrow := hsat.1 _ List.mem_cons_self
      rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_word] at hrow
      rw [hrow, BitVec.toNat_xor]
      have hlt : (w x).toNat ^^^ (w y).toNat < W64 := by
        rw [← BitVec.toNat_xor]; exact (w x ^^^ w y).isLt
      simp only [evalBOp, Nat.mod_eq_of_lt hlt]
    · intro w hsat
      refine ⟨setW w st.nextWord (w x ^^^ w y), fun k hk => setW_lt w _ hk, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_word,
            WordLin.eval_word, setW_self, setW_lt w _ hx, setW_lt w _ hy]
        · exact (WordAndRow.sat_congr (hb.1 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.2 r hr)
  | or =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨WordLin.bounded_word (by simp; omega), WordLin.bounded_word (by simp; omega),
          WordLin.bounded_xor
            (WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)))
            (WordLin.bounded_word (by simp))⟩
      · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hrow := hsat.1 _ List.mem_cons_self
      rw [WordAndRow.sat_iff, WordLin.eval_word, WordLin.eval_word, WordLin.eval_xor,
        WordLin.eval_xor, WordLin.eval_word, WordLin.eval_word, WordLin.eval_word] at hrow
      have hor : w st.nextWord = w x ||| w y := bv_or_of_and_xor hrow
      rw [hor, BitVec.toNat_or]
      have hlt : (w x).toNat ||| (w y).toNat < W64 := by
        rw [← BitVec.toNat_or]; exact (w x ||| w y).isLt
      simp only [evalBOp, Nat.mod_eq_of_lt hlt]
    · intro w hsat
      refine ⟨setW w st.nextWord (w x ||| w y), fun k hk => setW_lt w _ hk, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_iff, WordLin.eval_word, WordLin.eval_word, WordLin.eval_xor,
            WordLin.eval_xor, WordLin.eval_word, WordLin.eval_word, WordLin.eval_word,
            setW_lt w _ hx, setW_lt w _ hy, setW_self]
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or]
          cases (w x).getLsbD i <;> cases (w y).getLsbD i <;> rfl
        · exact (WordAndRow.sat_congr (hb.1 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.2 r hr)
  | shl k =>
    simp only [emitPrim]
    split
    · rename_i hk0
      subst hk0
      refine ⟨WStep.refl st, hx, hb, fun w _ => ?_, fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩⟩
      simp only [evalBOp, Nat.pow_zero, Nat.mul_one]
      exact (Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)).symm
    · split
      · rename_i _ hk64
        obtain ⟨hstep, hlt, hbd, hval, hcomp⟩ := emitConst_spec 0#64 st hb
        refine ⟨hstep, hlt, hbd, fun w hsat => ?_, hcomp⟩
        simp only [emitConst]
        rw [hval w hsat]
        simp only [BitVec.toNat_zero, evalBOp, W64]
        rw [show k = 64 + (k - 64) by omega, Nat.pow_add, Nat.mul_comm (2 ^ 64), ← Nat.mul_assoc,
          Nat.mul_mod_left]
      · rename_i hk0 hk64
        have hu8 : (UInt8.ofNat k).toNat = k := by
          rw [uint8_toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
          by simp, ?_, ?_, ?_⟩
        · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
          rcases List.mem_cons.mp hr with rfl | hr
          · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
              (WordLin.bounded_shift _ (by simp; omega))
          · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
        · intro w hsat
          have hrow := hsat.1 _ List.mem_cons_self
          rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift] at hrow
          rw [hrow]
          simp only [ShiftOp.eval, hu8, show ¬ (k ≥ 64) by omega, ↓reduceIte, BitVec.toNat_shiftLeft,
            evalBOp, W64, Nat.shiftLeft_eq]
        · intro w hsat
          refine ⟨setW w st.nextWord ((ShiftOp.sll (UInt8.ofNat k)).eval (w x)),
            fun m hm => setW_lt w _ hm, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift,
                setW_self, setW_lt w _ hx]
            · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.1 r hr)
          · intro r hr
            exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.2 r hr)
  | lsr k =>
    simp only [emitPrim]
    split
    · rename_i hk0
      subst hk0
      refine ⟨WStep.refl st, hx, hb, fun w _ => ?_, fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩⟩
      simp only [evalBOp, Nat.pow_zero, Nat.div_one]
      exact (Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)).symm
    · split
      · rename_i _ hk64
        obtain ⟨hstep, hlt, hbd, hval, hcomp⟩ := emitConst_spec 0#64 st hb
        refine ⟨hstep, hlt, hbd, fun w hsat => ?_, hcomp⟩
        simp only [emitConst]
        rw [hval w hsat]
        have hmod : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
        simp only [BitVec.toNat_zero, evalBOp, hmod]
        exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (w x).isLt
          (Nat.pow_le_pow_right (by decide) hk64))).symm
      · rename_i hk0 hk64
        have hu8 : (UInt8.ofNat k).toNat = k := by
          rw [uint8_toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
          by simp, ?_, ?_, ?_⟩
        · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
          rcases List.mem_cons.mp hr with rfl | hr
          · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
              (WordLin.bounded_shift _ (by simp; omega))
          · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
        · intro w hsat
          have hrow := hsat.1 _ List.mem_cons_self
          rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift] at hrow
          rw [hrow]
          have hmod : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
          simp only [ShiftOp.eval, hu8, show ¬ (k ≥ 64) by omega, ↓reduceIte, BitVec.toNat_ushiftRight,
            Nat.shiftRight_eq_div_pow, evalBOp, hmod]
        · intro w hsat
          refine ⟨setW w st.nextWord ((ShiftOp.srl (UInt8.ofNat k)).eval (w x)),
            fun m hm => setW_lt w _ hm, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift,
                setW_self, setW_lt w _ hx]
            · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.1 r hr)
          · intro r hr
            exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.2 r hr)
  | asr k =>
    simp only [emitPrim]
    split
    · rename_i hk0
      subst hk0
      refine ⟨WStep.refl st, hx, hb, fun w _ => ?_, fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩⟩
      have hmod : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
      simp only [evalBOp, hmod, Nat.pow_zero, Nat.div_one, Nat.sub_zero,
        show W64 - 2 ^ 64 = 0 by decide, Nat.add_zero]
      split <;> rfl
    · have hu8 : min (UInt8.ofNat (min k 63)).toNat 63 = min k 63 := by
        rw [uint8_toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
        by simp, ?_, ?_, ?_⟩
      · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
            (WordLin.bounded_shift _ (by simp; omega))
        · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
      · intro w hsat
        have hrow := hsat.1 _ List.mem_cons_self
        rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift] at hrow
        rw [hrow]
        simp only [ShiftOp.eval, hu8]
        exact sshiftRight_toNat_eq_evalBOp_asr (w x) k (w y).toNat
      · intro w hsat
        refine ⟨setW w st.nextWord ((ShiftOp.sar (UInt8.ofNat (min k 63))).eval (w x)),
          fun m hm => setW_lt w _ hm, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift,
              setW_self, setW_lt w _ hx]
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.1 r hr)
        · intro r hr
          exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.2 r hr)
  | add =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨WordLin.bounded_xor (WordLin.bounded_shift _ (by simp; omega)) (WordLin.bounded_shift _ (by simp)),
          WordLin.bounded_xor (WordLin.bounded_shift _ (by simp; omega)) (WordLin.bounded_shift _ (by simp)),
          WordLin.bounded_xor
            (WordLin.bounded_xor
              (WordLin.bounded_xor (WordLin.bounded_shift _ (by simp; omega)) (WordLin.bounded_shift _ (by simp; omega)))
              (WordLin.bounded_shift _ (by simp)))
            (WordLin.bounded_xor
              (WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)))
              (WordLin.bounded_word (by simp)))⟩
      · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hrow := hsat.1 _ List.mem_cons_self
      have hAdd : Add64Eq (w x) (w y) (w st.nextWord) := by
        unfold WordAndRow.Sat at hrow
        simp only [WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word, shiftLeft1_sll] at hrow
        unfold Add64Eq; dsimp only
        rw [sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, BitVec.xor_assoc]
        exact hrow
      have heq := add64_sound hAdd
      rw [heq, BitVec.toNat_add]
      rfl
    · intro w hsat
      let w' := setW w st.nextWord (w x + w y)
      refine ⟨w', fun m hm => setW_lt w _ hm, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · unfold WordAndRow.Sat
          simp only [WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word, shiftLeft1_sll,
            w', setW_lt w _ hx, setW_lt w _ hy, setW_self]
          have hAdd := add64_complete (w x) (w y)
          unfold Add64Eq at hAdd; dsimp only at hAdd
          rw [sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, BitVec.xor_assoc] at hAdd
          exact hAdd
        · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.2 r hr)
  | sub =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨WordLin.bounded_xor (WordLin.bounded_shift _ (by simp; omega)) (WordLin.bounded_shift _ (by simp; omega)),
          WordLin.bounded_xor (WordLin.bounded_shift _ (by simp)) (WordLin.bounded_shift _ (by simp; omega)),
          WordLin.bounded_xor
            (WordLin.bounded_xor
              (WordLin.bounded_xor (WordLin.bounded_shift _ (by simp)) (WordLin.bounded_shift _ (by simp; omega)))
              (WordLin.bounded_shift _ (by simp; omega)))
            (WordLin.bounded_xor
              (WordLin.bounded_xor (WordLin.bounded_word (by simp)) (WordLin.bounded_word (by simp; omega)))
              (WordLin.bounded_word (by simp; omega)))⟩
      · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hrow := hsat.1 _ List.mem_cons_self
      have hAdd : Add64Eq (w st.nextWord) (w y) (w x) := by
        unfold WordAndRow.Sat at hrow
        simp only [WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word, shiftLeft1_sll] at hrow
        unfold Add64Eq; dsimp only
        rw [sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, BitVec.xor_assoc]
        exact hrow
      have heq : w x = w st.nextWord + w y := add64_sound hAdd
      have hsub : w st.nextWord = w x - w y := bv_sub_of_add heq
      rw [hsub, BitVec.toNat_sub]
      simp only [evalBOp, W64, Nat.mod_eq_of_lt (w x).isLt, Nat.mod_eq_of_lt (w y).isLt]
      rw [Nat.add_comm]
    · intro w hsat
      let w' := setW w st.nextWord (w x - w y)
      refine ⟨w', fun m hm => setW_lt w _ hm, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · unfold WordAndRow.Sat
          simp only [WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word, shiftLeft1_sll,
            w', setW_lt w _ hx, setW_lt w _ hy, setW_self]
          have hAdd := add64_complete (w x - w y) (w y)
          rw [BitVec.sub_add_cancel] at hAdd
          unfold Add64Eq at hAdd; dsimp only at hAdd
          rw [sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, sll1_xor_dist, BitVec.xor_assoc] at hAdd
          exact hAdd
        · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.2 r hr)
  | mul =>
    refine ⟨⟨by simp, fun r hr => hr, fun r hr => List.mem_cons_of_mem _ hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => WordAndRow.bounded_mono (by simp) (hb.1 r hr), fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact IntMul64Row.fresh_bounded hx hy
      · exact IntMul64Row.bounded_mono (by simp) (hb.2 r hr)
    · intro w hsat
      have hrow := hsat.2 _ List.mem_cons_self
      unfold IntMul64Row.Sat at hrow
      simp only [WordLin.eval_word] at hrow
      simp only [evalBOp, W64]
      rw [hrow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (w st.nextWord).isLt]
    · intro w hsat
      let prod := (w x).toNat * (w y).toNat
      let loVal := BitVec.ofNat 64 (prod % 2 ^ 64)
      let hiVal := BitVec.ofNat 64 (prod / 2 ^ 64)
      let w' := setW (setW w st.nextWord loVal) (st.nextWord + 1) hiVal
      have hagree : ∀ m < st.nextWord, w' m = w m := fun m hm => by
        simp only [w', setW_lt _ _ (show m < st.nextWord + 1 by omega), setW_lt _ _ hm]
      refine ⟨w', hagree, ?_, ?_⟩
      · intro r hr
        exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · unfold IntMul64Row.Sat
          simp only [WordLin.eval_word, hagree x hx, hagree y hy]
          have hlo : w' st.nextWord = loVal := by
            simp [w', setW_ne _ _ (show st.nextWord ≠ st.nextWord + 1 by omega), setW_self]
          have hhi : w' (st.nextWord + 1) = hiVal := by simp [w', setW_self]
          rw [hlo, hhi]
          have hlo_lt : prod % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
          have hhi_lt : prod / 2 ^ 64 < 2 ^ 64 := by
            exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul'' (w x).isLt (w y).isLt)
          simp only [loVal, hiVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_lt, Nat.mod_eq_of_lt hhi_lt]
          have hdiv := Nat.div_add_mod prod (2 ^ 64)
          omega
        · exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.2 r hr)
  | ltu =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
          (WordLin.bounded_shift _ (by simp))
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)),
            WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_shift _ (by simp)),
            WordLin.bounded_xor (WordLin.bounded_shift _ (by simp)) (WordLin.bounded_word (by simp))⟩
        · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hr2 := hsat.1 _ List.mem_cons_self
      have hr1 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hB : Borrow64Eq (w x) (w y) (w st.nextWord) := by
        unfold WordAndRow.Sat at hr1
        simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll] at hr1
        unfold Borrow64Eq
        rw [BitVec.xor_assoc]
        exact hr1
      rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift, shiftRight63_srl] at hr2
      rw [hr2, borrow64_srl63 hB]
      have hxM : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
      have hyM : (w y).toNat % W64 = (w y).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w y).isLt)
      simp only [evalBOp, hxM, hyM]
      by_cases hlt : (w x).toNat < (w y).toNat <;> simp [hlt]
    · intro w hsat
      let bw := borrowWord (w x) (w y)
      let outVal := bw >>> 63
      let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) outVal
      have hagree : ∀ m < st.nextWord, w' m = w m := fun m hm => by
        simp only [w', setW_lt _ _ (show m < st.nextWord + 1 by omega), setW_lt _ _ hm]
      have hbw : w' st.nextWord = bw := by
        simp [w', setW_ne _ _ (show st.nextWord ≠ st.nextWord + 1 by omega), setW_self]
      have hout : w' (st.nextWord + 1) = outVal := by simp [w', setW_self]
      refine ⟨w', hagree, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift, shiftRight63_srl, hbw, hout]
        · rcases List.mem_cons.mp hr with rfl | hr
          · unfold WordAndRow.Sat
            simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll,
              hagree x hx, hagree y hy, hbw]
            have hB := borrow64_complete (w x) (w y)
            unfold Borrow64Eq at hB
            rw [BitVec.xor_assoc] at hB
            exact hB
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.2 r hr)
  | notLower =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
          (WordLin.bounded_xor (WordLin.bounded_const _ _) (WordLin.bounded_shift _ (by simp)))
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)),
            WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_shift _ (by simp)),
            WordLin.bounded_xor (WordLin.bounded_shift _ (by simp)) (WordLin.bounded_word (by simp))⟩
        · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hr2 := hsat.1 _ List.mem_cons_self
      have hr1 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hB : Borrow64Eq (w x) (w y) (w st.nextWord) := by
        unfold WordAndRow.Sat at hr1
        simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll] at hr1
        unfold Borrow64Eq
        rw [BitVec.xor_assoc]
        exact hr1
      rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const,
        WordLin.eval_shift, shiftRight63_srl] at hr2
      rw [hr2, borrow64_srl63 hB]
      have hxM : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
      have hyM : (w y).toNat % W64 = (w y).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w y).isLt)
      simp only [evalBOp, hxM, hyM]
      by_cases hlt : (w x).toNat < (w y).toNat
      · have hle : ¬ ((w y).toNat ≤ (w x).toNat) := by omega
        simp only [hlt, hle, ↓reduceIte]; decide
      · have hle : (w y).toNat ≤ (w x).toNat := by omega
        simp only [hlt, hle, ↓reduceIte]; decide
    · intro w hsat
      let bw := borrowWord (w x) (w y)
      let outVal := 1#64 ^^^ (bw >>> 63)
      let w' := setW (setW w st.nextWord bw) (st.nextWord + 1) outVal
      have hagree : ∀ m < st.nextWord, w' m = w m := fun m hm => by
        simp only [w', setW_lt _ _ (show m < st.nextWord + 1 by omega), setW_lt _ _ hm]
      have hbw : w' st.nextWord = bw := by
        simp [w', setW_ne _ _ (show st.nextWord ≠ st.nextWord + 1 by omega), setW_self]
      have hout : w' (st.nextWord + 1) = outVal := by simp [w', setW_self]
      refine ⟨w', hagree, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const,
            WordLin.eval_shift, shiftRight63_srl, hbw, hout]
        · rcases List.mem_cons.mp hr with rfl | hr
          · unfold WordAndRow.Sat
            simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll,
              hagree x hx, hagree y hy, hbw]
            have hB := borrow64_complete (w x) (w y)
            unfold Borrow64Eq at hB
            rw [BitVec.xor_assoc] at hB
            exact hB
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.2 r hr)
  | ne =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
          (WordLin.bounded_shift _ (by simp))
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)),
            WordLin.bounded_xor
              (WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)))
              (WordLin.bounded_shift _ (by simp)),
            WordLin.bounded_xor (WordLin.bounded_shift _ (by simp)) (WordLin.bounded_word (by simp))⟩
        · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hr2 := hsat.1 _ List.mem_cons_self
      have hr1 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hScan : ((w x ^^^ w y) &&& ((w x ^^^ w y) ^^^ ((w st.nextWord) <<< 1))) ^^^
          ((w st.nextWord) <<< 1) ^^^ (w st.nextWord) = 0#64 := by
        unfold WordAndRow.Sat at hr1
        simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll] at hr1
        rw [BitVec.xor_assoc]
        exact hr1
      rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift, shiftRight63_srl] at hr2
      rw [hr2, orScan_srl63 hScan]
      have hxM : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
      have hyM : (w y).toNat % W64 = (w y).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w y).isLt)
      simp only [evalBOp, hxM, hyM]
      by_cases heq : (w x).toNat = (w y).toNat
      · have hbv : w x = w y := BitVec.eq_of_toNat_eq heq
        simp only [hbv, BitVec.xor_self, ne_eq, not_true_eq_false, ↓reduceIte]; decide
      · have hne : w x ^^^ w y ≠ 0#64 := fun hz => heq (congrArg BitVec.toNat ((bitvec_xor_eq_zero_iff _ _).mp hz))
        simp only [heq, ne_eq, hne, not_false_eq_true, ↓reduceIte]; decide
    · intro w hsat
      let sw := borrowWord 0#64 (w x ^^^ w y)
      let outVal := sw >>> 63
      let w' := setW (setW w st.nextWord sw) (st.nextWord + 1) outVal
      have hagree : ∀ m < st.nextWord, w' m = w m := fun m hm => by
        simp only [w', setW_lt _ _ (show m < st.nextWord + 1 by omega), setW_lt _ _ hm]
      have hsw : w' st.nextWord = sw := by
        simp [w', setW_ne _ _ (show st.nextWord ≠ st.nextWord + 1 by omega), setW_self]
      have hout : w' (st.nextWord + 1) = outVal := by simp [w', setW_self]
      refine ⟨w', hagree, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_shift, shiftRight63_srl, hsw, hout]
        · rcases List.mem_cons.mp hr with rfl | hr
          · unfold WordAndRow.Sat
            simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll,
              hagree x hx, hagree y hy, hsw]
            have hS := orScan_complete (w x ^^^ w y)
            rw [BitVec.xor_assoc] at hS
            exact hS
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.2 r hr)
  | eq =>
    refine ⟨⟨by simp, fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), fun r hr => hr⟩,
      by simp, ?_, ?_, ?_⟩
    · refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (by simp) (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (by simp))
          (WordLin.bounded_xor (WordLin.bounded_const _ _) (WordLin.bounded_shift _ (by simp)))
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)),
            WordLin.bounded_xor
              (WordLin.bounded_xor (WordLin.bounded_word (by simp; omega)) (WordLin.bounded_word (by simp; omega)))
              (WordLin.bounded_shift _ (by simp)),
            WordLin.bounded_xor (WordLin.bounded_shift _ (by simp)) (WordLin.bounded_word (by simp))⟩
        · exact WordAndRow.bounded_mono (by simp) (hb.1 r hr)
    · intro w hsat
      have hr2 := hsat.1 _ List.mem_cons_self
      have hr1 := hsat.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hScan : ((w x ^^^ w y) &&& ((w x ^^^ w y) ^^^ ((w st.nextWord) <<< 1))) ^^^
          ((w st.nextWord) <<< 1) ^^^ (w st.nextWord) = 0#64 := by
        unfold WordAndRow.Sat at hr1
        simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll] at hr1
        rw [BitVec.xor_assoc]
        exact hr1
      rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const,
        WordLin.eval_shift, shiftRight63_srl] at hr2
      rw [hr2, orScan_srl63 hScan]
      have hxM : (w x).toNat % W64 = (w x).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w x).isLt)
      have hyM : (w y).toNat % W64 = (w y).toNat := Nat.mod_eq_of_lt (by simpa [W64] using (w y).isLt)
      simp only [evalBOp, hxM, hyM]
      by_cases heq : (w x).toNat = (w y).toNat
      · have hbv : w x = w y := BitVec.eq_of_toNat_eq heq
        simp only [hbv, BitVec.xor_self, ne_eq, not_true_eq_false, ↓reduceIte]; decide
      · have hne : w x ^^^ w y ≠ 0#64 := fun hz => heq (congrArg BitVec.toNat ((bitvec_xor_eq_zero_iff _ _).mp hz))
        simp only [heq, ne_eq, hne, not_false_eq_true, ↓reduceIte]; decide
    · intro w hsat
      let sw := borrowWord 0#64 (w x ^^^ w y)
      let outVal := 1#64 ^^^ (sw >>> 63)
      let w' := setW (setW w st.nextWord sw) (st.nextWord + 1) outVal
      have hagree : ∀ m < st.nextWord, w' m = w m := fun m hm => by
        simp only [w', setW_lt _ _ (show m < st.nextWord + 1 by omega), setW_lt _ _ hm]
      have hsw : w' st.nextWord = sw := by
        simp [w', setW_ne _ _ (show st.nextWord ≠ st.nextWord + 1 by omega), setW_self]
      have hout : w' (st.nextWord + 1) = outVal := by simp [w', setW_self]
      refine ⟨w', hagree, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const,
            WordLin.eval_shift, shiftRight63_srl, hsw, hout]
        · rcases List.mem_cons.mp hr with rfl | hr
          · unfold WordAndRow.Sat
            simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll,
              hagree x hx, hagree y hy, hsw]
            have hS := orScan_complete (w x ^^^ w y)
            rw [BitVec.xor_assoc] at hS
            exact hS
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.1 r hr)
      · intro r hr
        exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (hagree m hm).symm)).mp (hsat.2 r hr)

private theorem emitMuxList_spec (scan : Nat) :
    ∀ (pairs : List (Nat × Nat)) (st : WBuild),
      scan < st.nextWord →
      (∀ p ∈ pairs, p.1 < st.nextWord ∧ p.2 < st.nextWord) →
      st.Bounded →
      let (outs, st1) := emitMuxList scan pairs st
      WStep st st1 ∧ outs.length = pairs.length ∧
        (∀ o ∈ outs, o < st1.nextWord) ∧ st1.Bounded ∧
        (∀ (w : Nat → BitVec 64), st1.Sat w →
          ∀ (j : Nat) (hj : j < pairs.length),
            w (outs.getD j 0) =
              (((w scan).sshiftRight 63 &&& (w pairs[j].1 ^^^ w pairs[j].2)) ^^^ w pairs[j].2)) ∧
        (∀ w, st.Sat w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st1.Sat w')
  | [], st, _, _, hb => by
    simp only [emitMuxList]
    refine ⟨WStep.refl st, rfl, (fun _ h => by cases h), hb,
      (fun _ _ _ hj => by cases hj), (fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩)⟩
  | (tW, eW) :: rest, st, hscan, hpairs, hb => by
    have ht : tW < st.nextWord := (hpairs (tW, eW) List.mem_cons_self).1
    have he : eW < st.nextWord := (hpairs (tW, eW) List.mem_cons_self).2
    by_cases hte : tW = eW
    · subst hte
      obtain ⟨hstep2, hlen, houts, hb2, heval2, hcomp2⟩ :=
        emitMuxList_spec scan rest st hscan
          (fun p hp => hpairs p (List.mem_cons_of_mem _ hp)) hb
      simp only [emitMuxList, ↓reduceIte]
      refine ⟨hstep2, by simp [hlen], ?_, hb2, ?_, hcomp2⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact Nat.lt_of_lt_of_le ht hstep2.le_next
        · exact houts o ho
      · intro w hsat j hj
        cases j with
        | zero => simp
        | succ j' =>
          have := heval2 w hsat j' (by simpa using hj)
          simpa using this
    simp only [emitMuxList, hte, ↓reduceIte]
    let out := st.nextWord
    let st1 := emitAnd ⟨WordLin.shift scan (.sar 63),
      (WordLin.word tW).xor (WordLin.word eW),
      (WordLin.word eW).xor (WordLin.word out)⟩ { st with nextWord := out + 1 }
    have hstep1 : WStep st st1 :=
      ⟨by simp [st1, out], fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩
    have hb1 : st1.Bounded := by
      refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono hstep1.le_next (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨WordLin.bounded_shift _ (by simp [st1, out]; omega),
          WordLin.bounded_xor (WordLin.bounded_word (by simp [st1, out]; omega))
            (WordLin.bounded_word (by simp [st1, out]; omega)),
          WordLin.bounded_xor (WordLin.bounded_word (by simp [st1, out]; omega))
            (WordLin.bounded_word (by simp [st1, out]))⟩
      · exact WordAndRow.bounded_mono hstep1.le_next (hb.1 r hr)
    obtain ⟨hstep2, hlen, houts, hb2, heval2, hcomp2⟩ :=
      emitMuxList_spec scan rest st1 (Nat.lt_of_lt_of_le hscan hstep1.le_next)
        (fun p hp =>
          let h := hpairs p (List.mem_cons_of_mem _ hp)
          ⟨Nat.lt_of_lt_of_le h.1 hstep1.le_next, Nat.lt_of_lt_of_le h.2 hstep1.le_next⟩)
        hb1
    refine ⟨hstep1.trans hstep2, by simp [st1, out, hlen], ?_, hb2, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact Nat.lt_of_lt_of_le (by simp [st1, out]) hstep2.le_next
      · exact houts o ho
    · intro w hsat j hj
      cases j with
      | zero =>
        have hrow := (hstep2.sat hsat).1 _ List.mem_cons_self
        rw [WordAndRow.sat_iff] at hrow
        simp only [WordLin.eval_shift, WordLin.eval_xor, WordLin.eval_word, shiftRight63_sar] at hrow
        have hres := bv_mux_of_and_xor hrow
        simpa [emitMuxList, st1, out] using hres
      | succ j' =>
        have := heval2 w hsat j' (by simpa using hj)
        simpa [emitMuxList, st1, out] using this
    · intro w hsat
      let outVal := (((w scan).sshiftRight 63 &&& (w tW ^^^ w eW)) ^^^ w eW)
      let w1 := setW w out outVal
      have hsat1 : st1.Sat w1 := by
        refine ⟨fun r hr => ?_, fun r hr => ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · rw [WordAndRow.sat_iff]
            simp only [WordLin.eval_shift, WordLin.eval_xor, WordLin.eval_word, shiftRight63_sar]
            have h1 : w1 scan = w scan := setW_lt w outVal hscan
            have h2 : w1 tW = w tW := setW_lt w outVal ht
            have h3 : w1 eW = w eW := setW_lt w outVal he
            have h4 : w1 out = outVal := setW_self w out outVal
            rw [h1, h2, h3, h4]
            exact bv_mux_and_xor_complete ((w scan).sshiftRight 63) (w tW) (w eW)
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.1 r hr)
        · exact (IntMul64Row.sat_congr (hb.2 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.2 r hr)
      obtain ⟨w2, hagree2, hsat2⟩ := hcomp2 w1 hsat1
      refine ⟨w2, fun k hk => ?_, hsat2⟩
      rw [hagree2 k (Nat.lt_of_lt_of_le hk hstep1.le_next)]
      exact setW_lt w _ hk

private theorem emitGamma_spec (m : Nat) (cond : Nat) (outT outE : Array Nat) (st : WBuild)
    (hcond : cond < st.nextWord)
    (hT : ∀ j : Fin m, outT.getD j.val 0 < st.nextWord)
    (hE : ∀ j : Fin m, outE.getD j.val 0 < st.nextWord)
    (hb : st.Bounded) :
    let (outs, st1) := emitGamma m cond outT outE st
    WStep st st1 ∧ (∀ j : Fin m, outs.getD j.val 0 < st1.nextWord) ∧ st1.Bounded ∧
      (∀ w, st1.Sat w → ∀ j : Fin m,
        w (outs.getD j.val 0) = if w cond ≠ 0#64 then w (outT.getD j.val 0) else w (outE.getD j.val 0)) ∧
      (∀ w, st.Sat w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st1.Sat w') := by
  let scan := st.nextWord
  let st1 := emitAnd ⟨WordLin.word cond,
    (WordLin.word cond).xor (WordLin.shift scan (.sll 1)),
    (WordLin.shift scan (.sll 1)).xor (WordLin.word scan)⟩ { st with nextWord := scan + 1 }
  have hstep1 : WStep st st1 :=
    ⟨by simp [st1, scan], fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩
  have hb1 : st1.Bounded := by
    refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono hstep1.le_next (hb.2 r hr)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨WordLin.bounded_word (by simp [st1, scan]; omega),
        WordLin.bounded_xor (WordLin.bounded_word (by simp [st1, scan]; omega))
          (WordLin.bounded_shift _ (by simp [st1, scan])),
        WordLin.bounded_xor (WordLin.bounded_shift _ (by simp [st1, scan]))
          (WordLin.bounded_word (by simp [st1, scan]))⟩
    · exact WordAndRow.bounded_mono hstep1.le_next (hb.1 r hr)
  let pairs := (List.range m).map fun j => (outT.getD j 0, outE.getD j 0)
  have hpairs : ∀ p ∈ pairs, p.1 < st1.nextWord ∧ p.2 < st1.nextWord := by
    intro p hp
    simp only [pairs, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact ⟨Nat.lt_of_lt_of_le (hT ⟨j, hj⟩) hstep1.le_next, Nat.lt_of_lt_of_le (hE ⟨j, hj⟩) hstep1.le_next⟩
  obtain ⟨hstep2, hlen, houts, hb2, heval2, hcomp2⟩ :=
    emitMuxList_spec scan pairs st1 (by simp [st1, scan]) hpairs hb1
  refine ⟨hstep1.trans hstep2, ?_, hb2, ?_, ?_⟩
  · intro j
    rw [list_getD_toArray]
    have hj : j.val < (emitMuxList scan pairs st1).1.length := by
      rw [hlen]; simp [pairs, j.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact houts _ (List.getElem_mem hj)
  · intro w hsat j
    have hscanRow := (hstep2.sat hsat).1 _ List.mem_cons_self
    have hScan : (w cond &&& (w cond ^^^ ((w scan) <<< 1))) ^^^ ((w scan) <<< 1) ^^^ (w scan) = 0#64 := by
      unfold WordAndRow.Sat at hscanRow
      simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll] at hscanRow
      rw [BitVec.xor_assoc]
      exact hscanRow
    have hmask := orScan_sar63 hScan
    have hj : j.val < pairs.length := by simp [pairs, j.isLt]
    have hmux := heval2 w hsat j.val hj
    rw [list_getD_toArray, hmux, hmask]
    have hpj : pairs[j.val] = (outT.getD j.val 0, outE.getD j.val 0) := by
      simp [pairs]
    rw [hpj]
    by_cases hne : w cond ≠ 0#64
    · rw [ite_eq_left hne, ite_eq_left hne]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      rw [BitVec.getLsbD_allOnes]
      simp only [hi, decide_true, Bool.true_and]
      cases (w (outT.getD j.val 0)).getLsbD i <;> cases (w (outE.getD j.val 0)).getLsbD i <;> rfl
    · rw [ite_eq_right hne, ite_eq_right hne, BitVec.zero_and, BitVec.zero_xor]
  · intro w hsat
    let sw := borrowWord 0#64 (w cond)
    let w1 := setW w scan sw
    have hsat1 : st1.Sat w1 := by
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · unfold WordAndRow.Sat
          simp only [WordLin.eval_xor, WordLin.eval_word, WordLin.eval_shift, shiftLeft1_sll]
          have h1 : w1 cond = w cond := setW_lt w sw hcond
          have h2 : w1 scan = sw := setW_self w scan sw
          rw [h1, h2]
          have hS := orScan_complete (w cond)
          rw [BitVec.xor_assoc] at hS
          exact hS
        · exact (WordAndRow.sat_congr (hb.1 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.1 r hr)
      · exact (IntMul64Row.sat_congr (hb.2 r hr) (fun k hk => (setW_lt w _ hk).symm)).mp (hsat.2 r hr)
    obtain ⟨w2, hagree2, hsat2⟩ := hcomp2 w1 hsat1
    refine ⟨w2, fun k hk => ?_, hsat2⟩
    rw [hagree2 k (Nat.lt_of_lt_of_le hk hstep1.le_next)]
    exact setW_lt w _ hk

/-- Main inductive invariant for `lowerWordRegionAux`: proves monotonicity, boundedness,
soundness, AND completeness simultaneously by structural induction on `r : Region a b`. -/
theorem lowerWordRegionAux_spec :
    ∀ {a b : Nat} (r : Region a b) (_ : r.IsWord) (ins : Array Nat) (st : WBuild),
      (∀ i : Fin a, ins.getD i.val 0 < st.nextWord) →
      st.Bounded →
      let (outs, st1) := lowerWordRegionAux r ins st
      WStep st st1 ∧ (∀ j : Fin b, outs.getD j.val 0 < st1.nextWord) ∧ st1.Bounded ∧
        (∀ w, st1.Sat w → ∀ j : Fin b,
          (w (outs.getD j.val 0)).toNat = r.eval (fun i => (w (ins.getD i.val 0)).toNat) j) ∧
        (∀ w, st.Sat w → ∃ w', (∀ k < st.nextWord, w' k = w k) ∧ st1.Sat w')
  | _, _, .prim op, hr, ins, st, hins, hb => by
    obtain ⟨hstep, hout, hbd, heval, hcomp⟩ :=
      emitPrim_spec op hr (ins.getD 0 0) (ins.getD 1 0) st
        (hins ⟨0, by decide⟩) (hins ⟨1, by decide⟩) hb
    refine ⟨hstep, fun j => ?_, hbd, fun w hsat j => ?_, hcomp⟩
    · have hj : j.val = 0 := by omega
      simpa [lowerWordRegionAux, hj] using hout
    · have hj : j.val = 0 := by omega
      simpa [lowerWordRegionAux, Region.eval, hj] using heval w hsat
  | _, _, .const c, hr, _, st, _, hb => by
    obtain ⟨hstep, _, hbd, heval, hcomp⟩ := emitConst_spec (BitVec.ofNat 64 c) st hb
    refine ⟨hstep, fun j => ?_, hbd, fun w hsat j => ?_, hcomp⟩
    · simp
    · have hj : j.val = 0 := by omega
      have hclt : c < W64 := hr
      have hmod : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by simpa [W64] using hclt)
      have hv : w st.nextWord = BitVec.ofNat 64 c := heval w hsat
      have hval : (w st.nextWord).toNat = c := by rw [hv, BitVec.toNat_ofNat, hmod]
      simpa [lowerWordRegionAux, emitConst, Region.eval, hj] using hval
  | _, _, .wire f, _, ins, st, hins, hb => by
    simp only [lowerWordRegionAux]
    exact ⟨WStep.refl st,
      fun j => by rw [array_getD_ofFn]; exact hins (f j),
      hb,
      fun w _ j => by rw [array_getD_ofFn]; rfl,
      fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩⟩
  | _, _, .seq f g, hr, ins, st, hins, hb => by
    obtain ⟨hstep1, hmid, hb1, heval1, hcomp1⟩ := lowerWordRegionAux_spec f hr.1 ins st hins hb
    obtain ⟨hstep2, hout, hb2, heval2, hcomp2⟩ :=
      lowerWordRegionAux_spec g hr.2 (lowerWordRegionAux f ins st).1 (lowerWordRegionAux f ins st).2 hmid hb1
    refine ⟨hstep1.trans hstep2, hout, hb2, fun w hsat j => ?_, fun w hsat => ?_⟩
    · have h1 := heval1 w (hstep2.sat hsat)
      have h2 := heval2 w hsat j
      have hfun : (fun i => (w ((lowerWordRegionAux f ins st).1.getD i.val 0)).toNat) =
          f.eval (fun i => (w (ins.getD i.val 0)).toNat) := funext h1
      rw [hfun] at h2
      exact h2
    · obtain ⟨w1, ha1, hs1⟩ := hcomp1 w hsat
      obtain ⟨w2, ha2, hs2⟩ := hcomp2 w1 hs1
      exact ⟨w2, fun k hk => by rw [ha2 k (Nat.lt_of_lt_of_le hk hstep1.le_next), ha1 k hk], hs2⟩
  | _, _, .par (a := a) (b := b) (c := c) (d := d) f g, hr, ins, st, hins, hb => by
    let insL := Array.ofFn (fun i : Fin a => ins.getD i.val 0)
    let insR := Array.ofFn (fun i : Fin c => ins.getD (a + i.val) 0)
    have hL : ∀ i : Fin a, insL.getD i.val 0 < st.nextWord := fun i => by
      simp only [insL, array_getD_ofFn]; exact hins ⟨i.val, by omega⟩
    obtain ⟨hstep1, houtL, hb1, heval1, hcomp1⟩ := lowerWordRegionAux_spec f hr.1 insL st hL hb
    have hR : ∀ i : Fin c, insR.getD i.val 0 < (lowerWordRegionAux f insL st).2.nextWord := fun i => by
      simp only [insR, array_getD_ofFn]
      exact Nat.lt_of_lt_of_le (hins ⟨a + i.val, by omega⟩) hstep1.le_next
    obtain ⟨hstep2, houtR, hb2, heval2, hcomp2⟩ :=
      lowerWordRegionAux_spec g hr.2 insR (lowerWordRegionAux f insL st).2 hR hb1
    refine ⟨hstep1.trans hstep2, fun j => ?_, hb2, fun w hsat j => ?_, fun w hsat => ?_⟩
    · rw [array_getD_ofFn]
      split
      · rename_i hlt; exact Nat.lt_of_lt_of_le (houtL ⟨j.val, hlt⟩) hstep2.le_next
      · rename_i hge; exact houtR ⟨j.val - b, by omega⟩
    · simp only [Region.eval, appendVec]
      rw [array_getD_ofFn]
      split
      · rename_i hlt
        have h1 := heval1 w (hstep2.sat hsat) ⟨j.val, hlt⟩
        have hfun : (fun i : Fin a => (w (insL.getD i.val 0)).toNat) =
            fstVec (fun i : Fin (a + c) => (w (ins.getD i.val 0)).toNat) := by
          funext i; simp [insL, fstVec]
        rwa [hfun] at h1
      · rename_i hge
        have h2 := heval2 w hsat ⟨j.val - b, by omega⟩
        have hfun : (fun i : Fin c => (w (insR.getD i.val 0)).toNat) =
            sndVec (fun i : Fin (a + c) => (w (ins.getD i.val 0)).toNat) := by
          funext i; simp [insR, sndVec]
        rwa [hfun] at h2
    · obtain ⟨w1, ha1, hs1⟩ := hcomp1 w hsat
      obtain ⟨w2, ha2, hs2⟩ := hcomp2 w1 hs1
      exact ⟨w2, fun k hk => by rw [ha2 k (Nat.lt_of_lt_of_le hk hstep1.le_next), ha1 k hk], hs2⟩
  | _, _, .gamma (n := n) (m := m) t e, hr, ins, st, hins, hb => by
    let base := Array.ofFn (fun i : Fin n => ins.getD i.val 0)
    let cond := ins.getD n 0
    have hbase : ∀ i : Fin n, base.getD i.val 0 < st.nextWord := fun i => by
      simp only [base, array_getD_ofFn]; exact hins i.castSucc
    obtain ⟨hstep1, houtT, hb1, heval1, hcomp1⟩ := lowerWordRegionAux_spec t hr.1 base st hbase hb
    have hbase1 : ∀ i : Fin n, base.getD i.val 0 < (lowerWordRegionAux t base st).2.nextWord := fun i =>
      Nat.lt_of_lt_of_le (hbase i) hstep1.le_next
    obtain ⟨hstep2, houtE, hb2, heval2, hcomp2⟩ :=
      lowerWordRegionAux_spec e hr.2 base (lowerWordRegionAux t base st).2 hbase1 hb1
    have hcond2 : cond < (lowerWordRegionAux e base (lowerWordRegionAux t base st).2).2.nextWord :=
      Nat.lt_of_lt_of_le (hins (Fin.last n)) (Nat.le_trans hstep1.le_next hstep2.le_next)
    have houtT2 : ∀ j : Fin m, (lowerWordRegionAux t base st).1.getD j.val 0 <
        (lowerWordRegionAux e base (lowerWordRegionAux t base st).2).2.nextWord := fun j =>
      Nat.lt_of_lt_of_le (houtT j) hstep2.le_next
    obtain ⟨hstep3, houtG, hb3, heval3, hcomp3⟩ :=
      emitGamma_spec m cond (lowerWordRegionAux t base st).1
        (lowerWordRegionAux e base (lowerWordRegionAux t base st).2).1
        (lowerWordRegionAux e base (lowerWordRegionAux t base st).2).2
        hcond2 houtT2 houtE hb2
    refine ⟨(hstep1.trans hstep2).trans hstep3, houtG, hb3, fun w hsat j => ?_, fun w hsat => ?_⟩
    · have hg := heval3 w hsat j
      have h1 := heval1 w (hstep2.sat (hstep3.sat hsat)) j
      have h2 := heval2 w (hstep3.sat hsat) j
      have hfun : (fun i : Fin n => (w (base.getD i.val 0)).toNat) =
          (fun i : Fin n => (w (ins.getD i.castSucc.val 0)).toNat) := by
        funext i; simp [base]
      rw [hfun] at h1 h2
      simp only [Region.eval]
      rw [hg]
      have hiff : (w cond ≠ 0#64) ↔ ((w (ins.getD (Fin.last n).val 0)).toNat ≠ 0) := by
        simp only [cond, Fin.val_last]
        constructor
        · intro hne hz; exact hne (BitVec.eq_of_toNat_eq hz)
        · intro hne hz; exact hne (by rw [hz]; rfl)
      by_cases hne : w cond ≠ 0#64
      · rw [ite_eq_left hne, ite_eq_left (hiff.mp hne)]; exact h1
      · rw [ite_eq_right hne, ite_eq_right (fun hp => hne (hiff.mpr hp))]; exact h2
    · obtain ⟨w1, ha1, hs1⟩ := hcomp1 w hsat
      obtain ⟨w2, ha2, hs2⟩ := hcomp2 w1 hs1
      obtain ⟨w3, ha3, hs3⟩ := hcomp3 w2 hs2
      refine ⟨w3, fun k hk => ?_, hs3⟩
      rw [ha3 k (Nat.lt_of_lt_of_le hk (Nat.le_trans hstep1.le_next hstep2.le_next)),
        ha2 k (Nat.lt_of_lt_of_le hk hstep1.le_next), ha1 k hk]
  | _, _, .theta n body, hr, ins, st, hins, hb => by
    have hbody : body.IsWord := hr
    clear hr
    induction n generalizing ins st with
    | zero =>
      exact ⟨WStep.refl st, hins, hb, fun _ _ _ => rfl, fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩⟩
    | succ n ih =>
      obtain ⟨hstep1, hmid, hb1, heval1, hcomp1⟩ := lowerWordRegionAux_spec body hbody ins st hins hb
      obtain ⟨hstep2, hout, hb2, heval2, hcomp2⟩ :=
        ih (lowerWordRegionAux body ins st).1 (lowerWordRegionAux body ins st).2 hmid hb1
      refine ⟨hstep1.trans hstep2, hout, hb2, fun w hsat j => ?_, fun w hsat => ?_⟩
      · have h1 := heval1 w (hstep2.sat hsat)
        have h2 := heval2 w hsat j
        have hfun : (fun i => (w ((lowerWordRegionAux body ins st).1.getD i.val 0)).toNat) =
            body.eval (fun i => (w (ins.getD i.val 0)).toNat) := funext h1
        rw [hfun] at h2
        exact h2
      · obtain ⟨w1, ha1, hs1⟩ := hcomp1 w hsat
        obtain ⟨w2, ha2, hs2⟩ := hcomp2 w1 hs1
        exact ⟨w2, fun k hk => by rw [ha2 k (Nat.lt_of_lt_of_le hk hstep1.le_next), ha1 k hk], hs2⟩
  | _, _, .matVec _ _ _, hr, _, _, _, _ => hr.elim
  | _, _, .hadamard _, hr, _, _, _, _ => hr.elim
  | _, _, .lut _, hr, _, _, _, _ => hr.elim
  | _, _, .optic _ _, hr, _, _, _, _ => hr.elim

private theorem emitCopyOutputs_spec (outs : Array Nat) :
    ∀ (js : List Nat) (st : WBuild),
      (∀ j ∈ js, outs.getD j 0 < st.nextWord) →
      st.Bounded →
      let st1 := emitCopyOutputs outs js st
      WStep st st1 ∧ st1.nextWord = st.nextWord + js.length ∧ st1.Bounded ∧
        (∀ w, st1.Sat w → ∀ (k : Nat) (hk : k < js.length),
          w (st.nextWord + k) = w (outs.getD js[k] 0)) ∧
        (∀ w, st.Sat w → ∃ w', (∀ m < st.nextWord, w' m = w m) ∧ st1.Sat w')
  | [], st, _, hb => by
    simp only [emitCopyOutputs]
    refine ⟨WStep.refl st, rfl, hb, (fun _ _ _ hk => by cases hk),
      (fun w hsat => ⟨w, fun _ _ => rfl, hsat⟩)⟩
  | j :: js, st, hjs, hb => by
    have hj : outs.getD j 0 < st.nextWord := hjs j List.mem_cons_self
    let dst := st.nextWord
    let st1 := emitAnd (WordAndRow.eqLin (WordLin.word dst) (WordLin.word (outs.getD j 0)))
      { st with nextWord := dst + 1 }
    have hstep1 : WStep st st1 :=
      ⟨by simp only [st1, emitAnd_nextWord, dst]; omega, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => hr⟩
    have hb1 : st1.Bounded := by
      refine ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono hstep1.le_next (hb.2 r hr)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact WordAndRow.bounded_eqLin
          (WordLin.bounded_word (by simp only [st1, emitAnd_nextWord, dst]; omega))
          (WordLin.bounded_word (by simp only [st1, emitAnd_nextWord, dst]; omega))
      · exact WordAndRow.bounded_mono hstep1.le_next (hb.1 r hr)
    obtain ⟨hstep2, hlen2, hb2, heval2, hcomp2⟩ :=
      emitCopyOutputs_spec outs js st1
        (fun x hx => Nat.lt_of_lt_of_le (hjs x (List.mem_cons_of_mem j hx)) hstep1.le_next) hb1
    refine ⟨hstep1.trans hstep2, ?_, hb2, ?_, ?_⟩
    · simp only [emitCopyOutputs, st1, dst, hlen2, List.length_cons, emitAnd_nextWord]; omega
    · intro w hsat k hk
      cases k with
      | zero =>
        have hrow := (hstep2.sat hsat).1 _ List.mem_cons_self
        rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_word] at hrow
        simpa [dst] using hrow
      | succ k' =>
        have h2 := heval2 w hsat k' (by simpa using hk)
        have heq : st.nextWord + (k' + 1) = st1.nextWord + k' := by
          simp only [st1, emitAnd_nextWord, dst]; omega
        rw [heq]
        exact h2
    · intro w hsat
      let w1 := setW w dst (w (outs.getD j 0))
      have hsat1 : st1.Sat w1 := by
        refine ⟨fun r hr => ?_, fun r hr => ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · rw [WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_word]
            have h1 : w1 dst = w (outs.getD j 0) := setW_self w dst _
            have h2 : w1 (outs.getD j 0) = w (outs.getD j 0) := setW_lt w _ hj
            rw [h1, h2]
          · exact (WordAndRow.sat_congr (hb.1 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.1 r hr)
        · exact (IntMul64Row.sat_congr (hb.2 r hr) (fun m hm => (setW_lt w _ hm).symm)).mp (hsat.2 r hr)
      obtain ⟨w2, hagree2, hsat2⟩ := hcomp2 w1 hsat1
      refine ⟨w2, fun m hm => ?_, hsat2⟩
      rw [hagree2 m (Nat.lt_of_lt_of_le hm hstep1.le_next)]
      exact setW_lt w _ hm

/-- **Word-region soundness (`word_region_eval`).** Any 64-bit word trace `w` satisfying
`compileWordRegion r` computes `r.eval` from input words `0 .. a - 1` to output words
`outputOffset .. outputOffset + b - 1`. -/
theorem word_region_eval {a b : Nat} (r : Region a b) (hr : r.IsWord) (w : Nat → BitVec 64)
    (hsat : (compileWordRegion r).Sat w) :
    let ins : Fin a → Nat := fun i => (w i.val).toNat
    (∀ i, ins i < W64) ∧
      ∀ j : Fin b, (w ((compileWordRegion r).outputOffset + j.val)).toNat = r.eval ins j := by
  let initSt : WBuild := ⟨a, [], []⟩
  let insArr : Array Nat := Array.ofFn (fun i : Fin a => i.val)
  have hins : ∀ i : Fin a, insArr.getD i.val 0 < initSt.nextWord := fun i => by
    simp [insArr, initSt, i.isLt]
  have hb0 : initSt.Bounded := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨_, hout, hb1, heval1, _⟩ := lowerWordRegionAux_spec r hr insArr initSt hins hb0
  let res := lowerWordRegionAux r insArr initSt
  obtain ⟨hstep2, _, _, heval2, _⟩ :=
    emitCopyOutputs_spec res.1 (List.range b) res.2
      (fun j hj => hout ⟨j, List.mem_range.mp hj⟩) hb1
  have hsat2 : (emitCopyOutputs res.1 (List.range b) res.2).Sat w := by
    refine ⟨fun row hrow => hsat.1 row ?_, fun row hrow => hsat.2 row ?_⟩
    · exact List.mem_reverse.mpr hrow
    · exact List.mem_reverse.mpr hrow
  refine ⟨fun i => by simpa [W64] using (w i.val).isLt, fun j => ?_⟩
  have hcopy := heval2 w hsat2 j.val (by simp [j.isLt])
  simp only [List.getElem_range] at hcopy
  have hreg := heval1 w (hstep2.sat hsat2) j
  have hfun : (fun i : Fin a => (w (insArr.getD i.val 0)).toNat) = (fun i : Fin a => (w i.val).toNat) := by
    funext i; simp [insArr]
  rw [hfun] at hreg
  change (w (res.2.nextWord + j.val)).toNat = _
  rw [hcopy, hreg]

/-- **Word-region completeness (`word_region_complete`).** For any `r.IsWord` and any input
vector `ins : Fin a → BitVec 64`, there exists a satisfying 64-bit word trace `w` whose input
words match `ins` and whose output words match `r.eval`. -/
theorem word_region_complete {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (ins : Fin a → BitVec 64) :
    ∃ w : Nat → BitVec 64,
      (∀ i : Fin a, w i.val = ins i) ∧
      (compileWordRegion r).Sat w ∧
      ∀ j : Fin b, (w ((compileWordRegion r).outputOffset + j.val)).toNat =
        r.eval (fun i => (ins i).toNat) j := by
  let initSt : WBuild := ⟨a, [], []⟩
  let insArr : Array Nat := Array.ofFn (fun i : Fin a => i.val)
  have hins : ∀ i : Fin a, insArr.getD i.val 0 < initSt.nextWord := fun i => by
    simp [insArr, initSt, i.isLt]
  have hb0 : initSt.Bounded := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨hstep1, hout, hb1, _, hcomp1⟩ := lowerWordRegionAux_spec r hr insArr initSt hins hb0
  let res := lowerWordRegionAux r insArr initSt
  obtain ⟨_, _, _, _, hcomp2⟩ :=
    emitCopyOutputs_spec res.1 (List.range b) res.2
      (fun j hj => hout ⟨j, List.mem_range.mp hj⟩) hb1
  let w0 : Nat → BitVec 64 := fun k => if h : k < a then ins ⟨k, h⟩ else 0#64
  have hsat0 : initSt.Sat w0 := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨w1, hagree1, hsat1⟩ := hcomp1 w0 hsat0
  obtain ⟨w2, hagree2, hsat2⟩ := hcomp2 w1 hsat1
  have hsatC : (compileWordRegion r).Sat w2 := by
    refine ⟨fun row hrow => hsat2.1 row ?_, fun row hrow => hsat2.2 row ?_⟩
    · exact List.mem_reverse.mp hrow
    · exact List.mem_reverse.mp hrow
  have hinEq : ∀ i : Fin a, w2 i.val = ins i := fun i => by
    rw [hagree2 i.val (Nat.lt_of_lt_of_le i.isLt hstep1.le_next), hagree1 i.val i.isLt]
    simp [w0, i.isLt]
  obtain ⟨_, hOut⟩ := word_region_eval r hr w2 hsatC
  refine ⟨w2, hinEq, hsatC, fun j => ?_⟩
  have hfun : (fun i : Fin a => (w2 i.val).toNat) = (fun i : Fin a => (ins i).toNat) :=
    funext fun i => congrArg BitVec.toNat (hinEq i)
  rw [hOut j, hfun]

/-- **End-to-end soundness of direct 64-bit word compilation (`word_compile_sound`).**
Any satisfying 64-bit word trace `w` of `compileWordCircuit L p` with `hokIn = 1` and
`hokOut = 1` witnesses that `Crep.evaluate p.toCrep` runs from the decoded input state to the
decoded output state and ends normally. -/
theorem word_compile_sound (L : Layout) (amb : CrepState) (p : FStmt) (hwf : p.WF L)
    (hb : p.BoundsWord) (w : Nat → BitVec 64)
    (hsat : (compileWordCircuit L p).Sat w)
    (hokIn : w (okPort L).val = 1#64)
    (hokOut : w ((compileWordCircuit L p).outputOffset + (okPort L).val) = 1#64) :
    let ins := fun i : Fin (nPorts L) => (w i.val).toNat
    let outs := fun j : Fin (nPorts L) => (w ((compileWordCircuit L p).outputOffset + j.val)).toNat
    Crep.evaluate p.toCrep ((decodeState L ins).toCrep amb L.base) =
      .ok (none, (decodeState L outs).toCrep amb L.base) := by
  let ins : Fin (nPorts L) → Nat := fun i => (w i.val).toNat
  let outs : Fin (nPorts L) → Nat := fun j => (w ((compileWordCircuit L p).outputOffset + j.val)).toNat
  let sIn := decodeState L ins
  have hshaped := decodeState_shaped L ins
  obtain ⟨hlt, hOut⟩ := word_region_eval (fragRegion L p) (fragRegion_isWord L p hwf hb) w hsat
  have hokInNat : ins (okPort L) = 1 := by simp [ins, hokIn]
  have henc : encode L sIn = ins := encode_decodeState L ins hlt (Or.inr hokInNat)
  have heval := fragRegion_eval L p sIn hshaped hwf hb
  rw [henc] at heval
  have hwords : outs = encode L (mexec L p true sIn) := by
    funext j
    rw [← heval]
    exact hOut j
  have hok : (mexec L p true sIn).ok = true := by
    have h : outs (okPort L) = 1 := by simp [outs, hokOut]
    rw [hwords] at h
    simp only [encode, okPort] at h
    have h1 : ¬ (L.nvars + L.ncells + 1 < L.nvars) := by omega
    have h2 : ¬ (L.nvars + L.ncells + 1 < L.nvars + L.ncells) := by omega
    have h3 : ¬ (L.nvars + L.ncells + 1 = L.nvars + L.ncells) := by omega
    simp only [h1, h2, h3, ↓reduceIte] at h
    cases hk : (mexec L p true sIn).ok
    · simp [hk] at h
    · rfl
  have hsound := mexec_sound L amb p sIn hwf hshaped hok
  change Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, (decodeState L outs).toCrep amb L.base)
  rw [hwords]
  obtain ⟨hv, hm, hc⟩ := decodeState_encode L _ (mexec_shaped L p true sIn hshaped)
  simp only [MSt.toCrep] at hsound ⊢
  rw [hv, hm, hc]
  exact hsound

/-! ## 6. Deterministic Little-Endian Binary `WPRG` v1 CSR Codec -/

/-- `WPRG` v1 magic bytes (`"WPRG"`). -/
def wprgMagic : ByteArray := ByteArray.mk #[0x57, 0x50, 0x52, 0x47]

/-- `WPRG` binary format version. -/
def wprgVersion : Nat := 1

private def pushU32LE (ba : ByteArray) (v : Nat) : ByteArray :=
  ba.push (UInt8.ofNat (v % 256))
    |>.push (UInt8.ofNat ((v / 256) % 256))
    |>.push (UInt8.ofNat ((v / 65536) % 256))
    |>.push (UInt8.ofNat ((v / 16777216) % 256))

private def pushU64LE (ba : ByteArray) (v : BitVec 64) : ByteArray :=
  let n := v.toNat
  pushU32LE (pushU32LE ba (n % 4294967296)) (n / 4294967296)

private def readU32LE (ba : ByteArray) (pos : Nat) : Nat :=
  (ba.get! pos).toNat +
  256 * (ba.get! (pos + 1)).toNat +
  65536 * (ba.get! (pos + 2)).toNat +
  16777216 * (ba.get! (pos + 3)).toNat

private def readU64LE (ba : ByteArray) (pos : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (readU32LE ba pos + 4294967296 * readU32LE ba (pos + 4))

/-- Encode a `ShiftOp` as `(tag : UInt8, arg : UInt8)`. A lane rotation's three flags ride in
the tag (`8 + srcHi + 2 dstHi + 4 sll1`, tags `8 .. 15`) and its rotation is the argument. The field
`ShiftOp.field s n` is `(0x40 + n, s)`; no other `rsm` has two bytes (`ShiftOp.InWprg`). -/
def ShiftOp.encodeTag : ShiftOp → UInt8 × UInt8
  | .id => (0, 0)
  | .sll s => (1, s)
  | .srl s => (2, s)
  | .sar s => (3, s)
  | .rotr32 s => (4, s)
  | .rotr64 s => (5, s)
  | .sll32 s => (6, s)
  | .srl32 s => (7, s)
  | .laneRot32 srcHi dstHi rotr sll1 =>
    (8 + (if srcHi then 1 else 0) + (if dstHi then 2 else 0) + (if sll1 then 4 else 0), rotr)
  | .rsm _ a m => (UInt8.ofNat (64 + m.lenm1.val), UInt8.ofNat a.val)

/-- Decode a `ShiftOp` from `(tag, arg)`. -/
def ShiftOp.decodeTag (tag arg : UInt8) : Except String ShiftOp :=
  match tag.toNat with
  | 0 => if arg == 0 then .ok .id else .error "non-zero shift arg for ShiftOp.id"
  | 1 => .ok (.sll arg)
  | 2 => .ok (.srl arg)
  | 3 => .ok (.sar arg)
  | 4 => .ok (.rotr32 arg)
  | 5 => .ok (.rotr64 arg)
  | 6 => .ok (.sll32 arg)
  | 7 => .ok (.srl32 arg)
  | 8 => .ok (.laneRot32 false false arg false)
  | 9 => .ok (.laneRot32 true false arg false)
  | 10 => .ok (.laneRot32 false true arg false)
  | 11 => .ok (.laneRot32 true true arg false)
  | 12 => .ok (.laneRot32 false false arg true)
  | 13 => .ok (.laneRot32 true false arg true)
  | 14 => .ok (.laneRot32 false true arg true)
  | 15 => .ok (.laneRot32 true true arg true)
  | t =>
    if h : (64 ≤ t ∧ t < 128) ∧ arg.toNat < 64 then .ok (.field ⟨arg.toNat, h.2⟩ ⟨t - 64, by omega⟩)
    else .error s!"unknown ShiftOp tag {t}"

private theorem decodeTag_field (tag arg : UInt8) (s n : Fin 64) (ht : tag.toNat = 64 + n.val)
    (ha : arg.toNat = s.val) : ShiftOp.decodeTag tag arg = .ok (.field s n) := by
  have hs := s.isLt
  have hn := n.isLt
  unfold ShiftOp.decodeTag
  split
  all_goals first
    | (exfalso; omega)
    | (rw [dite_eq_left (by omega)]; congr 2 <;> apply Fin.ext <;> simp only [] <;> omega)

theorem ShiftOp.decodeTag_encodeTag (op : ShiftOp) (h : op.InWprg = true) :
    let (tag, arg) := op.encodeTag
    ShiftOp.decodeTag tag arg = .ok op := by
  cases op with
  | laneRot32 srcHi dstHi rotr sll1 => cases srcHi <;> cases dstHi <;> cases sll1 <;> rfl
  | rsm r a m =>
    obtain ⟨⟨s, n⟩, hf⟩ := Option.isSome_iff_exists.mp h
    rw [ShiftOp.field?_eq hf]
    have hs := s.isLt
    have hn := n.isLt
    exact decodeTag_field _ _ s n (by simp only [UInt8.toNat_ofNat']; omega) (by simp only [UInt8.toNat_ofNat']; omega)
  | _ => rfl

/-- Pack an `ShiftOp` into a canonical `UInt32` matching `dsig_slab::word_ops::ShiftOp::pack`. -/
def ShiftOp.pack : ShiftOp → UInt32
  | .id => (0 : UInt32)
  | .sll s => (1 : UInt32) ||| (s.toUInt32 <<< 8)
  | .srl s => (2 : UInt32) ||| (s.toUInt32 <<< 8)
  | .sar s => (3 : UInt32) ||| (s.toUInt32 <<< 8)
  | .rotr32 s => (4 : UInt32) ||| (s.toUInt32 <<< 8)
  | .rotr64 s => (5 : UInt32) ||| (s.toUInt32 <<< 8)
  | .sll32 s => (6 : UInt32) ||| (s.toUInt32 <<< 8)
  | .srl32 s => (7 : UInt32) ||| (s.toUInt32 <<< 8)
  | .laneRot32 srcHi dstHi rotr sll1 =>
    let flags : UInt32 :=
      (if srcHi then (1 : UInt32) else 0) |||
      (if dstHi then (2 : UInt32) else 0) |||
      (if sll1 then (4 : UInt32) else 0)
    (8 : UInt32) ||| (rotr.toUInt32 <<< 8) ||| (flags <<< 16)
  | .rsm r a m => UInt32.ofNat (Dsig.Compiler.SlabCircuit.SlabShiftOp.rsm r a m).pack

/-- Unpack a canonical `UInt32` matching `dsig_slab::word_ops::ShiftOp::unpack`. -/
def ShiftOp.unpack (bits : UInt32) : Option ShiftOp :=
  let tag := bits &&& (0xFF : UInt32)
  let arg := ((bits >>> 8) &&& (0xFF : UInt32)).toUInt8
  let hi := bits >>> 16
  if tag == 0 then
    if bits == 0 then some .id else none
  else if tag == 1 then
    if hi == 0 then some (.sll arg) else none
  else if tag == 2 then
    if hi == 0 then some (.srl arg) else none
  else if tag == 3 then
    if hi == 0 then some (.sar arg) else none
  else if tag == 4 then
    if hi == 0 then some (.rotr32 arg) else none
  else if tag == 5 then
    if hi == 0 then some (.rotr64 arg) else none
  else if tag == 6 then
    if hi == 0 then some (.sll32 arg) else none
  else if tag == 7 then
    if hi == 0 then some (.srl32 arg) else none
  else if tag == 8 then
    if hi < 8 then
      some (.laneRot32 ((hi &&& 1) != 0) ((hi &&& 2) != 0) arg ((hi &&& 4) != 0))
    else none
  else if bits.toNat % 256 ≥ 128 then
    match Dsig.Compiler.SlabCircuit.SlabShiftOp.unpack? bits.toNat with
    | some (.rsm r a m) => some (.rsm r a m)
    | _ => none
  else none

private theorem pack_unpack_tag_arg (tag : UInt32) (htag : tag.toNat < 256) (s : UInt8) :
    let bits : UInt32 := tag ||| (s.toUInt32 <<< 8)
    (bits &&& (0xFF : UInt32)) = tag ∧
    (((bits >>> 8) &&& (0xFF : UInt32)).toUInt8) = s ∧
    (bits >>> 16) = (0 : UInt32) := by
  have h1 : ∀ (a b : BitVec 32), a.toNat < 256 → b.toNat < 256 →
      ((a ||| (b <<< 8)) &&& 0xFF#32) = a ∧
      (((a ||| (b <<< 8)) >>> 8) &&& 0xFF#32) = b ∧
      ((a ||| (b <<< 8)) >>> 16) = 0#32 := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have : 0xFF / 2 ^ i % 2 = 1 := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [hi, this]
        simp [h8, hm]
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : 0xFF / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have ha0 : a.getLsbD i = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : a.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        simp [hm, ha0]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft]
      by_cases h8 : i < 8
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have : 0xFF / 2 ^ i % 2 = 1 := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [hi, this]
        have ha0 : a.getLsbD (8 + i) = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ (8 + i) := by
            have : 2 ^ 8 ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : a.toNat / 2 ^ (8 + i) = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have hlt32 : 8 + i < 32 := by omega
        have hge8 : ¬ (8 + i < 8) := by omega
        have hsub : 8 + i - 8 = i := by omega
        simp only [hm, ha0, hlt32, decide_true, Bool.true_and, hge8, decide_false, Bool.not_false,
          hsub, Bool.false_or, Bool.and_true]
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : 0xFF / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have hb0 : b.getLsbD i = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : b.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        simp [hm, hb0]
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_zero]
      have ha0 : a.getLsbD (16 + i) = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 256 ≤ 2 ^ (16 + i) := by
          have : 2 ^ 8 ≤ 2 ^ (16 + i) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have : a.toNat / 2 ^ (16 + i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      have hb0 : b.getLsbD (16 + i - 8) = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 256 ≤ 2 ^ (16 + i - 8) := by
          have : 2 ^ 8 ≤ 2 ^ (16 + i - 8) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have : b.toNat / 2 ^ (16 + i - 8) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      simp [ha0, hb0]
  have hs32 : s.toUInt32.toBitVec.toNat < 256 := by
    change s.toNat < 256; exact s.toBitVec.isLt
  obtain ⟨r1, r2, r3⟩ := h1 tag.toBitVec s.toUInt32.toBitVec htag hs32
  refine ⟨?_, ?_, ?_⟩
  · exact UInt32.eq_of_toBitVec_eq r1
  · apply UInt8.eq_of_toBitVec_eq
    have h2 : (((tag ||| s.toUInt32 <<< 8) >>> 8) &&& (0xFF : UInt32)) = s.toUInt32 :=
      UInt32.eq_of_toBitVec_eq r2
    rw [h2]
    apply BitVec.eq_of_toNat_eq
    change s.toNat % 256 = s.toNat
    exact Nat.mod_eq_of_lt s.toBitVec.isLt
  · exact UInt32.eq_of_toBitVec_eq r3

private theorem pack_unpack_laneRot32 (srcHi dstHi sll1 : Bool) (rotr : UInt8) :
    let flags : UInt32 :=
      (if srcHi then (1 : UInt32) else 0) |||
      (if dstHi then (2 : UInt32) else 0) |||
      (if sll1 then (4 : UInt32) else 0)
    let bits : UInt32 := (8 : UInt32) ||| (rotr.toUInt32 <<< 8) ||| (flags <<< 16)
    (bits &&& (0xFF : UInt32)) = (8 : UInt32) ∧
    (((bits >>> 8) &&& (0xFF : UInt32)).toUInt8) = rotr ∧
    (bits >>> 16) = flags := by
  have h1 : ∀ (b c : BitVec 32), b.toNat < 256 → c.toNat < 8 →
      ((8#32 ||| (b <<< 8) ||| (c <<< 16)) &&& 0xFF#32) = 8#32 ∧
      (((8#32 ||| (b <<< 8) ||| (c <<< 16)) >>> 8) &&& 0xFF#32) = b ∧
      ((8#32 ||| (b <<< 8) ||| (c <<< 16)) >>> 16) = c := by
    intro b c hb hc
    have hlt_bit : ∀ (x : BitVec 32) (k i : Nat), x.toNat < 2 ^ k → k ≤ i → x.getLsbD i = false := by
      intro x k i hx hki
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
      have : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    have hff_lo : ∀ i, i < 8 → (0xFF#32 : BitVec 32).getLsbD i = true := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hff_hi : ∀ i, 8 ≤ i → (0xFF#32 : BitVec 32).getLsbD i = false :=
      fun i hi => hlt_bit 0xFF#32 8 i (by decide) hi
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · simp [h8, show i < 16 by omega, hff_lo i h8]
      · simp [hff_hi i (by omega), hlt_bit 8#32 8 i (by decide) (by omega)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases h8 : i < 8
      · have h16 : 8 + i < 16 := by omega
        have h32 : 8 + i < 32 := by omega
        have hge8 : ¬ (8 + i < 8) := by omega
        have hsub : 8 + i - 8 = i := by omega
        have h8z : (8#32 : BitVec 32).getLsbD (8 + i) = false := hlt_bit 8#32 8 (8 + i) (by decide) (by omega)
        simp only [hff_lo i h8, h8z, h16, h32, decide_true, Bool.true_and, hge8, decide_false,
          Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or, Bool.or_false, Bool.and_true, hsub]
      · simp [hff_hi i (by omega), hlt_bit b 8 i hb (by omega)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have h8z := hlt_bit 8#32 8 (16 + i) (by decide) (by omega)
      have hbz := hlt_bit b 8 (16 + i - 8) hb (by omega)
      by_cases h16 : 16 + i < 32
      · have hng : ¬ (16 + i < 16) := by omega
        have hsub : 16 + i - 16 = i := by omega
        simp only [h8z, hbz, h16, decide_true, Bool.true_and, hng, decide_false, Bool.not_false,
          hsub, Bool.false_or, Bool.and_false]
      · have hcz := hlt_bit c 3 i hc (by omega)
        simp only [h8z, hbz, h16, decide_false, Bool.false_and, Bool.false_or, hcz]
  let flags : UInt32 :=
    (if srcHi then (1 : UInt32) else 0) |||
    (if dstHi then (2 : UInt32) else 0) |||
    (if sll1 then (4 : UInt32) else 0)
  have hflags_lt : flags.toBitVec.toNat < 8 := by
    cases srcHi <;> cases dstHi <;> cases sll1 <;> decide
  have hrotr_lt : rotr.toUInt32.toBitVec.toNat < 256 := by
    change rotr.toNat < 256; exact rotr.toBitVec.isLt
  obtain ⟨r1, r2, r3⟩ := h1 rotr.toUInt32.toBitVec flags.toBitVec hrotr_lt hflags_lt
  refine ⟨UInt32.eq_of_toBitVec_eq r1, ?_, UInt32.eq_of_toBitVec_eq r3⟩
  apply UInt8.eq_of_toBitVec_eq
  have h2 : ((((8 : UInt32) ||| rotr.toUInt32 <<< 8 ||| flags <<< 16) >>> 8) &&& (0xFF : UInt32)) = rotr.toUInt32 :=
    UInt32.eq_of_toBitVec_eq r2
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  change rotr.toNat % 256 = rotr.toNat
  exact Nat.mod_eq_of_lt rotr.toBitVec.isLt

/-- Exact roundtrip of `ShiftOp.pack` / `ShiftOp.unpack`. -/
theorem ShiftOp.unpack_pack (op : ShiftOp) : ShiftOp.unpack op.pack = some op := by
  cases op with
  | id => decide
  | sll s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 1 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | srl s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 2 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | sar s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 3 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | rotr32 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 4 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | rotr64 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 5 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | sll32 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 6 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | srl32 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 7 (by decide) s
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]; rfl
  | laneRot32 srcHi dstHi rotr sll1 =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_laneRot32 srcHi dstHi sll1 rotr
    simp only [ShiftOp.pack, ShiftOp.unpack, h1, h2, h3]
    cases srcHi <;> cases dstHi <;> cases sll1 <;> rfl
  | rsm r a m =>
    have hlt := Dsig.Compiler.SlabCircuit.SlabShiftOp.pack_rsm_lt r a m
    have hn : (UInt32.ofNat (Dsig.Compiler.SlabCircuit.SlabShiftOp.rsm r a m).pack).toNat =
        (Dsig.Compiler.SlabCircuit.SlabShiftOp.rsm r a m).pack := by
      simp only [UInt32.toNat_ofNat']; omega
    have htag := Dsig.Compiler.SlabCircuit.SlabShiftOp.pack_rsm_tag r a m
    have hand : ∀ x : UInt32, (x &&& 0xFF).toNat = x.toNat % 256 := fun x => by
      rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
    simp only [ShiftOp.pack, ShiftOp.unpack]
    have hne : ∀ t : UInt32, t.toNat < 128 →
        (UInt32.ofNat (Dsig.Compiler.SlabCircuit.SlabShiftOp.rsm r a m).pack &&& 255 == t) = false := by
      intro t ht
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg UInt32.toNat he
      rw [hand, hn] at this
      omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
      Bool.false_eq_true, ↓reduceIte, hn, if_pos htag, Dsig.Compiler.SlabCircuit.SlabShiftOp.unpack?_pack]

/-- Flatten all `WordLin` expressions of a `WordCircuit` in canonical CSR order:
`3 * andRows.length` (`a, b, c` per row) followed by `4 * mulRows.length` (`lhs, rhs, lo, hi`). -/
def WordCircuit.allLins (c : WordCircuit) : List WordLin :=
  (c.andRows.flatMap fun r => [r.a, r.b, r.c]) ++
    (c.mulRows.flatMap fun r => [r.lhs, r.rhs, r.lo, r.hi])

private def pushConsts : List WordLin → ByteArray → ByteArray
  | [], ba => ba
  | lin :: rest, ba => pushConsts rest (pushU64LE ba lin.constWord)

private def pushOffsets : List WordLin → Nat → ByteArray → ByteArray
  | [], cur, ba => pushU32LE ba cur
  | lin :: rest, cur, ba => pushOffsets rest (cur + lin.terms.length) (pushU32LE ba cur)

private def pushTerm (ba : ByteArray) (t : Nat × ShiftOp) : ByteArray :=
  let (tag, arg) := t.2.encodeTag
  (pushU32LE ba t.1).push tag |>.push arg

private def pushTermList : List (Nat × ShiftOp) → ByteArray → ByteArray
  | [], ba => ba
  | t :: ts, ba => pushTermList ts (pushTerm ba t)

private def pushTerms : List WordLin → ByteArray → ByteArray
  | [], ba => ba
  | lin :: rest, ba => pushTerms rest (pushTermList lin.terms ba)

private def totalTermCount : List WordLin → Nat
  | [] => 0
  | lin :: rest => lin.terms.length + totalTermCount rest

/-- Deterministic little-endian binary serialization (`WPRG` v1 CSR format):
* Header (32 bytes): `"WPRG"`, `u32 version = 1`, `numWords`, `inputWords`, `outputOffset`,
  `outputWords`, `numAndRows`, `numMulRows`.
* `u32 totalTerms` (4 bytes).
* `consts`: `L` little-endian `u64` constants (`L = 3 * numAndRows + 4 * numMulRows`).
* `termOffsets`: `L + 1` little-endian `u32` CSR offsets.
* `terms`: `totalTerms` packed 6-byte entries (`u32 wordIdx` + `u8 opTag` + `u8 shiftArg`). -/
def encodeWordCircuitWprg (c : WordCircuit) : ByteArray :=
  let lins := c.allLins
  let tot := totalTermCount lins
  let ba := wprgMagic
  let ba := pushU32LE ba wprgVersion
  let ba := pushU32LE ba c.numWords
  let ba := pushU32LE ba c.inputWords
  let ba := pushU32LE ba c.outputOffset
  let ba := pushU32LE ba c.outputWords
  let ba := pushU32LE ba c.andRows.length
  let ba := pushU32LE ba c.mulRows.length
  let ba := pushU32LE ba tot
  let ba := pushConsts lins ba
  let ba := pushOffsets lins 0 ba
  pushTerms lins ba

private def decodeTermsRange (ba : ByteArray) (termsBase : Nat) :
    Nat → Nat → Except String (List (Nat × ShiftOp))
  | _, 0 => .ok []
  | idx, count + 1 => do
    let pos := termsBase + 6 * idx
    let wIdx := readU32LE ba pos
    let tag := ba.get! (pos + 4)
    let arg := ba.get! (pos + 5)
    let op ← ShiftOp.decodeTag tag arg
    let rest ← decodeTermsRange ba termsBase (idx + 1) count
    .ok ((wIdx, op) :: rest)

private def decodeLinsAux (ba : ByteArray) (constsBase offsetsBase termsBase totalTerms : Nat) :
    Nat → Nat → Except String (List WordLin)
  | _, 0 => .ok []
  | k, rem + 1 => do
    let cWord := readU64LE ba (constsBase + 8 * k)
    let s0 := readU32LE ba (offsetsBase + 4 * k)
    let s1 := readU32LE ba (offsetsBase + 4 * (k + 1))
    if s1 < s0 || totalTerms < s1 then
      .error s!"invalid WPRG CSR offsets at linear form {k}: [{s0}, {s1}) with totalTerms={totalTerms}"
    let terms ← decodeTermsRange ba termsBase s0 (s1 - s0)
    let rest ← decodeLinsAux ba constsBase offsetsBase termsBase totalTerms (k + 1) rem
    .ok (⟨cWord, terms⟩ :: rest)

private def groupAndRows : Nat → List WordLin → Except String (List WordAndRow × List WordLin)
  | 0, lins => .ok ([], lins)
  | n + 1, a :: b :: c :: rest => do
    let (rows, rem) ← groupAndRows n rest
    .ok (⟨a, b, c⟩ :: rows, rem)
  | _, _ => .error "unexpected end of WPRG linear forms while decoding WordAndRows"

private def groupMulRows : Nat → List WordLin → Except String (List IntMul64Row × List WordLin)
  | 0, lins => .ok ([], lins)
  | n + 1, lhs :: rhs :: lo :: hi :: rest => do
    let (rows, rem) ← groupMulRows n rest
    .ok (⟨lhs, rhs, lo, hi⟩ :: rows, rem)
  | _, _ => .error "unexpected end of WPRG linear forms while decoding IntMul64Rows"

/-- Decode and validate a `WPRG` v1 binary payload into a `WordCircuit`. -/
def decodeWordCircuitWprg (ba : ByteArray) : Except String WordCircuit := do
  if ba.size < 36 then
    .error s!"WPRG buffer too short ({ba.size} bytes, need at least 36)"
  if ba.get! 0 != 0x57 || ba.get! 1 != 0x50 || ba.get! 2 != 0x52 || ba.get! 3 != 0x47 then
    .error "invalid WPRG magic bytes"
  let ver := readU32LE ba 4
  if ver != wprgVersion then
    .error s!"unsupported WPRG version {ver} (expected {wprgVersion})"
  let numWords := readU32LE ba 8
  let inputWords := readU32LE ba 12
  let outputOffset := readU32LE ba 16
  let outputWords := readU32LE ba 20
  let numAndRows := readU32LE ba 24
  let numMulRows := readU32LE ba 28
  let totalTerms := readU32LE ba 32
  let numLins := 3 * numAndRows + 4 * numMulRows
  let constsBase := 36
  let offsetsBase := constsBase + 8 * numLins
  let termsBase := offsetsBase + 4 * (numLins + 1)
  let expectedSize := termsBase + 6 * totalTerms
  if ba.size != expectedSize then
    .error s!"WPRG size mismatch: got {ba.size}, expected {expectedSize}"
  let off0 := readU32LE ba offsetsBase
  let offEnd := readU32LE ba (offsetsBase + 4 * numLins)
  if off0 != 0 || offEnd != totalTerms then
    .error s!"invalid WPRG CSR sentinel offsets: off0={off0}, offEnd={offEnd}, totalTerms={totalTerms}"
  let lins ← decodeLinsAux ba constsBase offsetsBase termsBase totalTerms 0 numLins
  let (andRows, rem1) ← groupAndRows numAndRows lins
  let (mulRows, rem2) ← groupMulRows numMulRows rem1
  if !rem2.isEmpty then
    .error "trailing WPRG linear forms"
  .ok { numWords, inputWords, outputOffset, outputWords, andRows, mulRows }

/-- Every term's operation has a two-byte `WPRG` tag (`ShiftOp.InWprg`). -/
def WordCircuit.InWprg (c : WordCircuit) : Prop :=
  ∀ lin ∈ c.allLins, ∀ t ∈ lin.terms, t.2.InWprg = true

instance (c : WordCircuit) : Decidable c.InWprg := by unfold WordCircuit.InWprg; infer_instance

/-- All `WPRG` v1 header counts, CSR offsets, and word indices fit in 32-bit unsigned integers,
and every term has a two-byte tag. -/
def WordCircuit.FitsU32 (c : WordCircuit) : Prop :=
  c.numWords < 2 ^ 32 ∧
  c.inputWords < 2 ^ 32 ∧
  c.outputOffset < 2 ^ 32 ∧
  c.outputWords < 2 ^ 32 ∧
  c.andRows.length < 2 ^ 32 ∧
  c.mulRows.length < 2 ^ 32 ∧
  totalTermCount c.allLins < 2 ^ 32 ∧
  (∀ lin ∈ c.allLins, ∀ t ∈ lin.terms, t.1 < 2 ^ 32) ∧
  c.InWprg


/-- The seven size counters of `FitsU32`: everything but its clause over every term. -/
def WordCircuit.CountersFit (c : WordCircuit) : Prop :=
  c.numWords < 2 ^ 32 ∧ c.inputWords < 2 ^ 32 ∧ c.outputOffset < 2 ^ 32 ∧ c.outputWords < 2 ^ 32 ∧
    c.andRows.length < 2 ^ 32 ∧ c.mulRows.length < 2 ^ 32 ∧ totalTermCount c.allLins < 2 ^ 32

instance (c : WordCircuit) : Decidable c.CountersFit := by
  unfold WordCircuit.CountersFit
  infer_instance

/-- A circuit whose word indices are below its word count fits once its counters do. -/
theorem WordCircuit.fitsU32_of_counters (c : WordCircuit) (h : c.CountersFit)
    (hb : ∀ lin ∈ c.allLins, lin.Bounded c.numWords) : c.FitsU32 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
    fun lin hl t ht => Nat.lt_trans (hb lin hl t ht).1 h.1, fun lin hl t ht => (hb lin hl t ht).2⟩

theorem emitCopyOutputs_bounded (outs : Array Nat) : ∀ (js : List Nat) (st : WBuild),
    (∀ j ∈ js, outs.getD j 0 < st.nextWord) → st.Bounded → (emitCopyOutputs outs js st).Bounded
  | [], _, _, hb => hb
  | j :: js, st, hjs, hb => by
    have hj := hjs j List.mem_cons_self
    show (emitCopyOutputs outs js ⟨st.nextWord + 1,
      WordAndRow.eqLin (WordLin.word st.nextWord) (WordLin.word (outs.getD j 0)) :: st.revAndRows,
      st.revMulRows⟩).Bounded
    refine emitCopyOutputs_bounded outs js _
      (fun j' hj' => Nat.lt_succ_of_lt (hjs j' (List.mem_cons_of_mem _ hj')))
      ⟨fun r hr => ?_, fun r hr => IntMul64Row.bounded_mono (Nat.le_succ _) (hb.2 r hr)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact WordAndRow.bounded_eqLin (WordLin.bounded_word (Nat.lt_succ_self _))
        (WordLin.bounded_word (Nat.lt_succ_of_lt hj))
    · exact WordAndRow.bounded_mono (Nat.le_succ _) (hb.1 r hr)

/-- Each emitted row refers only to the witness the compiler allocated. -/
theorem compileWordRegion_rows_bounded {a b : Nat} (r : Region a b) (hr : r.IsWord) :
    (∀ row ∈ (compileWordRegion r).andRows, row.Bounded (compileWordRegion r).numWords) ∧
    (∀ row ∈ (compileWordRegion r).mulRows, row.Bounded (compileWordRegion r).numWords) := by
  let initSt : WBuild := ⟨a, [], []⟩
  let insArr : Array Nat := Array.ofFn (fun i : Fin a => i.val)
  have hins : ∀ i : Fin a, insArr.getD i.val 0 < initSt.nextWord := fun i => by
    simp [insArr, initSt, i.isLt]
  have hb0 : initSt.Bounded := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨_, hout, hb1, _, _⟩ := lowerWordRegionAux_spec r hr insArr initSt hins hb0
  have hb2 := emitCopyOutputs_bounded (lowerWordRegionAux r insArr initSt).1 (List.range b)
    (lowerWordRegionAux r insArr initSt).2 (fun j hj => hout ⟨j, List.mem_range.mp hj⟩) hb1
  exact ⟨fun row hrow => hb2.1 row (List.mem_reverse.mp hrow),
    fun row hrow => hb2.2 row (List.mem_reverse.mp hrow)⟩

/-- Every word index in the circuit of a word region is below the circuit's word count. -/
theorem compileWordRegion_bounded {a b : Nat} (r : Region a b) (hr : r.IsWord) :
    ∀ lin ∈ (compileWordRegion r).allLins, lin.Bounded (compileWordRegion r).numWords := by
  obtain ⟨hand, hmul⟩ := compileWordRegion_rows_bounded r hr
  intro lin hlin
  simp only [WordCircuit.allLins, List.mem_append, List.mem_flatMap] at hlin
  rcases hlin with ⟨row, hrow, hl⟩ | ⟨row, hrow, hl⟩
  · have hbd := hand row hrow
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hbd.1
    · exact hbd.2.1
    · exact hbd.2.2
  · have hbd := hmul row hrow
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact hbd.1
    · exact hbd.2.1
    · exact hbd.2.2.1
    · exact hbd.2.2.2

/-- **The circuit of a word region fits the `WPRG` format once its seven counters do.** Decide
the counters as the one proposition `CountersFit`: the kernel then compiles the region once. -/
theorem compileWordRegion_fitsU32 {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (h : (compileWordRegion r).CountersFit) : (compileWordRegion r).FitsU32 :=
  (compileWordRegion r).fitsU32_of_counters h (compileWordRegion_bounded r hr)

/-! ### The counters of a compiled region, bounded by its syntax

Every row the lowering emits is built from a fixed handful of words and shifts (`WordLin.xor`
joins two fixed term lists; no row reads another row's terms), so each construct adds a bounded
number of words, rows and terms: a primitive at most 13 (`eq`: two words, two rows, nine
terms), a constant 3, a `gamma` of width `m` at most `7 * (m + 1)` (the scan row and one mux row
per port), a `theta` its body's weight per copy, and each output copy 4. `Region.wordCost` adds
these up over the region's syntax; `compileWordRegion_countersFit` bounds every counter of the
compiled circuit by `a + r.wordCost + 4 * b`, so `CountersFit` follows from one comparison of a
number read off the region, without compiling it. -/

/-- The terms of a list of `AND` rows. -/
def andTerms : List WordAndRow → Nat
  | [] => 0
  | r :: rs => r.a.terms.length + r.b.terms.length + r.c.terms.length + andTerms rs

/-- The terms of a list of multiplication rows. -/
def mulTerms : List IntMul64Row → Nat
  | [] => 0
  | r :: rs =>
    r.lhs.terms.length + r.rhs.terms.length + r.lo.terms.length + r.hi.terms.length + mulTerms rs

/-- Words, rows and terms of a builder state; every counter of the circuit it finishes is at
most this. -/
def WBuild.weight (st : WBuild) : Nat :=
  st.nextWord + st.revAndRows.length + st.revMulRows.length + andTerms st.revAndRows +
    mulTerms st.revMulRows

/-- Weight bound of a region's lowering, read off its syntax. -/
def _root_.Dsig.Compiler.PanCatenaWeld.Region.wordCost : {a b : Nat} → Region a b → Nat
  | _, _, .prim _ => 13
  | _, _, .const _ => 3
  | _, _, .wire _ => 0
  | _, _, .seq f g => f.wordCost + g.wordCost
  | _, _, .par f g => f.wordCost + g.wordCost
  | _, _, .gamma (m := m) t e => t.wordCost + e.wordCost + 7 * (m + 1)
  | _, _, .theta n body => n * body.wordCost
  | _, _, .matVec _ _ _ => 0
  | _, _, .hadamard _ => 0
  | _, _, .lut _ => 0
  | _, _, .optic _ _ => 0

private theorem weight_emitAnd (row : WordAndRow) (st : WBuild) :
    (emitAnd row st).weight =
      st.weight + 1 + row.a.terms.length + row.b.terms.length + row.c.terms.length := by
  simp only [WBuild.weight, emitAnd, List.length_cons, andTerms]
  omega

private theorem weight_emitMul (row : IntMul64Row) (st : WBuild) :
    (emitMul row st).weight = st.weight + 1 + row.lhs.terms.length + row.rhs.terms.length +
      row.lo.terms.length + row.hi.terms.length := by
  simp only [WBuild.weight, emitMul, List.length_cons, mulTerms]
  omega

private theorem weight_next (st : WBuild) (k : Nat) :
    ({ st with nextWord := st.nextWord + k } : WBuild).weight = st.weight + k := by
  simp only [WBuild.weight]
  omega

private theorem emitConst_weight (c : BitVec 64) (st : WBuild) :
    (emitConst c st).2.weight ≤ st.weight + 3 := by
  simp only [emitConst, weight_emitAnd, weight_next, WordAndRow.eqLin, WordLin.xor,
    WordLin.zero, WordLin.word, WordLin.const, List.length_nil, List.length_append,
    List.length_cons]
  omega

/-- The `.2` weight of an emitted row group, its term lengths computed. -/
macro "weight_rows" : tactic =>
  `(tactic| (simp only [weight_emitAnd, weight_emitMul, weight_next, WordAndRow.eqLin, WordLin.xor,
      WordLin.zero, WordLin.word, WordLin.shift, WordLin.const, List.length_nil, List.length_append,
      List.length_cons]; omega))

private theorem emitPrim_weight (op : BOp) (x y : Nat) (st : WBuild) :
    (emitPrim op x y st).2.weight ≤ st.weight + 13 := by
  cases op with
  | shl k | lsr k =>
    simp only [emitPrim]
    split
    · exact Nat.le_add_right _ _
    · split
      · exact Nat.le_trans (emitConst_weight _ _) (by omega)
      · weight_rows
  | asr k =>
    simp only [emitPrim]
    split
    · exact Nat.le_add_right _ _
    · weight_rows
  | div | rem => exact Nat.le_trans (emitConst_weight _ _) (by omega)
  | add | sub | mul | and | or | xor | ltu | notLower | eq | ne =>
    simp only [emitPrim]
    weight_rows

private theorem emitMuxList_weight (scan : Nat) :
    ∀ (pairs : List (Nat × Nat)) (st : WBuild),
      (emitMuxList scan pairs st).2.weight ≤ st.weight + 7 * pairs.length
  | [], st => by simp [emitMuxList]
  | (tW, eW) :: rest, st => by
    by_cases hte : tW = eW
    · simp only [emitMuxList, hte, ↓reduceIte, List.length_cons]
      have := emitMuxList_weight scan rest st
      omega
    · simp only [emitMuxList, hte, ↓reduceIte, List.length_cons]
      refine Nat.le_trans (emitMuxList_weight scan rest _) ?_
      simp only [weight_emitAnd, weight_next, WordLin.xor, WordLin.word, WordLin.shift,
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem emitGamma_weight (m cond : Nat) (outT outE : Array Nat) (st : WBuild) :
    (emitGamma m cond outT outE st).2.weight ≤ st.weight + 7 * (m + 1) := by
  simp only [emitGamma]
  refine Nat.le_trans (emitMuxList_weight _ _ _) ?_
  simp only [weight_emitAnd, weight_next, WordLin.xor, WordLin.word, WordLin.shift,
    List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

private theorem lowerThetaAux_weight (step : Array Nat → WBuild → Array Nat × WBuild) (c : Nat)
    (hstep : ∀ ins st, (step ins st).2.weight ≤ st.weight + c) :
    ∀ (n : Nat) (ins : Array Nat) (st : WBuild),
      (lowerThetaAux step n ins st).2.weight ≤ st.weight + n * c
  | 0, _, _ => by simp [lowerThetaAux]
  | n + 1, ins, st => by
    simp only [lowerThetaAux]
    have h1 := hstep ins st
    have h2 := lowerThetaAux_weight step c hstep n (step ins st).1 (step ins st).2
    rw [Nat.succ_mul]
    omega

/-- **The lowering of a region adds at most `r.wordCost` words, rows and terms**, from any
inputs and builder state. -/
theorem lowerWordRegionAux_weight :
    ∀ {a b : Nat} (r : Region a b) (ins : Array Nat) (st : WBuild),
      (lowerWordRegionAux r ins st).2.weight ≤ st.weight + r.wordCost
  | _, _, .prim op, ins, st => by
    simp only [lowerWordRegionAux, Region.wordCost]
    exact emitPrim_weight op _ _ st
  | _, _, .const c, _, st => by
    simp only [lowerWordRegionAux, Region.wordCost]
    exact emitConst_weight _ st
  | _, _, .wire _, _, st => by simp [lowerWordRegionAux, Region.wordCost]
  | _, _, .seq f g, ins, st => by
    simp only [lowerWordRegionAux, Region.wordCost]
    refine Nat.le_trans (lowerWordRegionAux_weight g _ _) ?_
    refine Nat.le_trans (Nat.add_le_add_right (lowerWordRegionAux_weight f _ _) _) ?_
    omega
  | _, _, .par f g, ins, st => by
    simp only [lowerWordRegionAux, Region.wordCost]
    refine Nat.le_trans (lowerWordRegionAux_weight g _ _) ?_
    refine Nat.le_trans (Nat.add_le_add_right (lowerWordRegionAux_weight f _ _) _) ?_
    omega
  | _, _, .gamma t e, ins, st => by
    simp only [lowerWordRegionAux, Region.wordCost]
    refine Nat.le_trans (emitGamma_weight _ _ _ _ _) ?_
    refine Nat.le_trans (Nat.add_le_add_right (lowerWordRegionAux_weight e _ _) _) ?_
    refine Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add_right (lowerWordRegionAux_weight t _ _) _) _) ?_
    omega
  | _, _, .theta n body, ins, st => by
    simp only [lowerWordRegionAux, Region.wordCost]
    exact lowerThetaAux_weight _ _ (fun ins st => lowerWordRegionAux_weight body ins st) n ins st
  | _, _, .matVec _ _ _, _, st => by simp [lowerWordRegionAux, Region.wordCost]
  | _, _, .hadamard _, _, st => by simp [lowerWordRegionAux, Region.wordCost]
  | _, _, .lut _, _, st => by simp [lowerWordRegionAux, Region.wordCost]
  | _, _, .optic _ _, _, st => by simp [lowerWordRegionAux, Region.wordCost]

private theorem emitCopyOutputs_weight (outs : Array Nat) :
    ∀ (js : List Nat) (st : WBuild), (emitCopyOutputs outs js st).weight = st.weight + 4 * js.length
  | [], st => by simp [emitCopyOutputs]
  | j :: js, st => by
    simp only [emitCopyOutputs, List.length_cons]
    rw [emitCopyOutputs_weight outs js, weight_emitAnd, weight_next]
    simp only [WordAndRow.eqLin, WordLin.xor, WordLin.zero, WordLin.word, List.length_append,
      List.length_cons, List.length_nil]
    omega

private theorem andTerms_append : ∀ (l₁ l₂ : List WordAndRow),
    andTerms (l₁ ++ l₂) = andTerms l₁ + andTerms l₂
  | [], _ => by simp [andTerms]
  | r :: rs, l₂ => by simp only [List.cons_append, andTerms, andTerms_append rs l₂]; omega

private theorem mulTerms_append : ∀ (l₁ l₂ : List IntMul64Row),
    mulTerms (l₁ ++ l₂) = mulTerms l₁ + mulTerms l₂
  | [], _ => by simp [mulTerms]
  | r :: rs, l₂ => by simp only [List.cons_append, mulTerms, mulTerms_append rs l₂]; omega

private theorem andTerms_reverse : ∀ l : List WordAndRow, andTerms l.reverse = andTerms l
  | [] => rfl
  | r :: rs => by
    rw [List.reverse_cons, andTerms_append, andTerms_reverse rs]
    simp only [andTerms]
    omega

private theorem mulTerms_reverse : ∀ l : List IntMul64Row, mulTerms l.reverse = mulTerms l
  | [] => rfl
  | r :: rs => by
    rw [List.reverse_cons, mulTerms_append, mulTerms_reverse rs]
    simp only [mulTerms]
    omega

private theorem totalTermCount_append : ∀ (l₁ l₂ : List WordLin),
    totalTermCount (l₁ ++ l₂) = totalTermCount l₁ + totalTermCount l₂
  | [], _ => by simp [totalTermCount]
  | x :: xs, l₂ => by
    simp only [List.cons_append, totalTermCount, totalTermCount_append xs l₂]
    omega

private theorem totalTermCount_and : ∀ rows : List WordAndRow,
    totalTermCount (rows.flatMap fun r => [r.a, r.b, r.c]) = andTerms rows
  | [] => rfl
  | r :: rs => by
    rw [List.flatMap_cons, totalTermCount_append, totalTermCount_and rs]
    simp only [totalTermCount, andTerms]
    omega

private theorem totalTermCount_mul : ∀ rows : List IntMul64Row,
    totalTermCount (rows.flatMap fun r => [r.lhs, r.rhs, r.lo, r.hi]) = mulTerms rows
  | [] => rfl
  | r :: rs => by
    rw [List.flatMap_cons, totalTermCount_append, totalTermCount_mul rs]
    simp only [totalTermCount, mulTerms]
    omega

/-- **Every counter of a compiled region is at most `a + r.wordCost + 4 * b`**, so the circuit's
counters fit 32 bits once that number does. -/
theorem compileWordRegion_countersFit {a b : Nat} (r : Region a b)
    (h : a + r.wordCost + 4 * b < 2 ^ 32) : (compileWordRegion r).CountersFit := by
  have h1 := lowerWordRegionAux_weight r (Array.ofFn fun i : Fin a => i.val) ⟨a, [], []⟩
  have hw0 : (⟨a, [], []⟩ : WBuild).weight = a := by simp [WBuild.weight, andTerms, mulTerms]
  rw [hw0] at h1
  simp only [compileWordRegion]
  generalize lowerWordRegionAux r (Array.ofFn fun i : Fin a => i.val) ⟨a, [], []⟩ = p at h1 ⊢
  have h2 := emitCopyOutputs_weight p.1 (List.range b) p.2
  rw [List.length_range] at h2
  generalize emitCopyOutputs p.1 (List.range b) p.2 = st2 at h2 ⊢
  generalize p.2 = st1 at h1 h2 ⊢
  unfold WordCircuit.CountersFit WordCircuit.allLins
  simp only [List.length_reverse, totalTermCount_append, totalTermCount_and, totalTermCount_mul,
    andTerms_reverse, mulTerms_reverse]
  unfold WBuild.weight at h1 h2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **A word region's circuit fits the `WPRG` format once `a + r.wordCost + 4 * b` fits 32
bits**: one number computed from the region's syntax, without compiling it. -/
theorem compileWordRegion_fitsU32_of_cost {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (h : a + r.wordCost + 4 * b < 2 ^ 32) : (compileWordRegion r).FitsU32 :=
  compileWordRegion_fitsU32 r hr (compileWordRegion_countersFit r h)

#assert_std_axioms compileWordRegion_countersFit
#assert_std_axioms compileWordRegion_fitsU32_of_cost

/-! ### Exact Binary Roundtrip Proof (`decodeWordCircuitWprg_encode`) -/

private theorem byteArray_get_push_lt (ba : ByteArray) (b : UInt8) {i : Nat} (hi : i < ba.size) :
    (ba.push b).get! i = ba.get! i := by
  have hi' : i < ba.data.size := hi
  have hi2 : i < (ba.push b).data.size := by rw [ByteArray.data_push, Array.size_push]; omega
  change (ba.push b).data[i]! = ba.data[i]!
  rw [getElem!_pos (c := (ba.push b).data) (i := i) hi2, getElem!_pos (c := ba.data) (i := i) hi']
  simp only [ByteArray.data_push, Array.getElem_push_lt hi']

private theorem byteArray_get_push_eq (ba : ByteArray) (b : UInt8) :
    (ba.push b).get! ba.size = b := by
  have hi : ba.size < (ba.push b).data.size := by
    rw [ByteArray.data_push, Array.size_push]; exact Nat.lt_succ_self _
  change (ba.push b).data[ba.size]! = b
  rw [getElem!_pos (c := (ba.push b).data) (i := ba.size) hi]
  simp only [ByteArray.data_push, ByteArray.size, Array.getElem_push_eq]

private theorem byteArray_size_pushU32LE (ba : ByteArray) (v : Nat) :
    (pushU32LE ba v).size = ba.size + 4 := by
  simp [pushU32LE, ByteArray.size_push, Nat.add_assoc]

private theorem byteArray_size_pushU64LE (ba : ByteArray) (v : BitVec 64) :
    (pushU64LE ba v).size = ba.size + 8 := by
  simp [pushU64LE, byteArray_size_pushU32LE, Nat.add_assoc]

private theorem byteArray_get_pushU32LE_lt (ba : ByteArray) (v : Nat) {i : Nat} (hi : i < ba.size) :
    (pushU32LE ba v).get! i = ba.get! i := by
  unfold pushU32LE
  rw [byteArray_get_push_lt _ _ (by simp [ByteArray.size_push]; omega),
    byteArray_get_push_lt _ _ (by simp [ByteArray.size_push]; omega),
    byteArray_get_push_lt _ _ (by simp [ByteArray.size_push]; omega),
    byteArray_get_push_lt _ _ hi]

private theorem byteArray_get_pushU64LE_lt (ba : ByteArray) (v : BitVec 64) {i : Nat} (hi : i < ba.size) :
    (pushU64LE ba v).get! i = ba.get! i := by
  unfold pushU64LE
  rw [byteArray_get_pushU32LE_lt _ _ (by rw [byteArray_size_pushU32LE]; omega),
    byteArray_get_pushU32LE_lt _ _ hi]

private theorem readU32LE_pushU32LE (ba : ByteArray) (v : Nat) (hv : v < 2 ^ 32) :
    readU32LE (pushU32LE ba v) ba.size = v := by
  unfold readU32LE pushU32LE
  have hs1 : (ba.push (UInt8.ofNat (v % 256))).size = ba.size + 1 := ByteArray.size_push
  have hs2 : ((ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).size = ba.size + 2 := by
    rw [ByteArray.size_push, hs1]
  have hs3 : (((ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
      (UInt8.ofNat ((v / 65536) % 256))).size = ba.size + 3 := by
    rw [ByteArray.size_push, hs2]
  rw [byteArray_get_push_lt _ _ (by rw [hs3]; omega),
    byteArray_get_push_lt _ _ (by rw [hs2]; omega),
    byteArray_get_push_lt _ _ (by rw [hs1]; omega),
    byteArray_get_push_eq]
  rw [byteArray_get_push_lt _ _ (by rw [hs3]; omega),
    byteArray_get_push_lt _ _ (by rw [hs2]; omega),
    ← hs1, byteArray_get_push_eq]
  rw [byteArray_get_push_lt _ _ (by rw [hs3]; omega),
    ← hs2, byteArray_get_push_eq]
  rw [← hs3, byteArray_get_push_eq]
  have h0 : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
    rw [uint8_toNat_ofNat, Nat.mod_mod]
  have h1 : (UInt8.ofNat ((v / 256) % 256)).toNat = (v / 256) % 256 := by
    rw [uint8_toNat_ofNat, Nat.mod_mod]
  have h2 : (UInt8.ofNat ((v / 65536) % 256)).toNat = (v / 65536) % 256 := by
    rw [uint8_toNat_ofNat, Nat.mod_mod]
  have h3 : (UInt8.ofNat ((v / 16777216) % 256)).toNat = (v / 16777216) % 256 := by
    rw [uint8_toNat_ofNat, Nat.mod_mod]
  rw [h0, h1, h2, h3]
  omega

private theorem readU32LE_congr {ba1 ba2 : ByteArray} {pos : Nat}
    (h : ∀ d < 4, ba1.get! (pos + d) = ba2.get! (pos + d)) :
    readU32LE ba1 pos = readU32LE ba2 pos := by
  unfold readU32LE
  have h0 : ba1.get! pos = ba2.get! pos := h 0 (by decide)
  have h1 : ba1.get! (pos + 1) = ba2.get! (pos + 1) := h 1 (by decide)
  have h2 : ba1.get! (pos + 2) = ba2.get! (pos + 2) := h 2 (by decide)
  have h3 : ba1.get! (pos + 3) = ba2.get! (pos + 3) := h 3 (by decide)
  rw [h0, h1, h2, h3]

private theorem readU64LE_congr {ba1 ba2 : ByteArray} {pos : Nat}
    (h : ∀ d < 8, ba1.get! (pos + d) = ba2.get! (pos + d)) :
    readU64LE ba1 pos = readU64LE ba2 pos := by
  unfold readU64LE
  have hlo : readU32LE ba1 pos = readU32LE ba2 pos :=
    readU32LE_congr (fun d hd => h d (by omega))
  have hhi : readU32LE ba1 (pos + 4) = readU32LE ba2 (pos + 4) :=
    readU32LE_congr (fun d hd => by
      have := h (4 + d) (by omega)
      rw [show pos + (4 + d) = pos + 4 + d by omega] at this
      exact this)
  rw [hlo, hhi]

private theorem readU64LE_pushU64LE (ba : ByteArray) (v : BitVec 64) :
    readU64LE (pushU64LE ba v) ba.size = v := by
  unfold readU64LE pushU64LE
  have hlo_lt : v.toNat % 4294967296 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi_lt : v.toNat / 4294967296 < 2 ^ 32 := by
    have := v.isLt; omega
  have hlo : readU32LE (pushU32LE (pushU32LE ba (v.toNat % 4294967296)) (v.toNat / 4294967296)) ba.size =
      v.toNat % 4294967296 := by
    rw [readU32LE_congr (ba2 := pushU32LE ba (v.toNat % 4294967296)) (fun d hd =>
      byteArray_get_pushU32LE_lt _ _ (by rw [byteArray_size_pushU32LE]; omega))]
    exact readU32LE_pushU32LE ba _ hlo_lt
  have hhi : readU32LE (pushU32LE (pushU32LE ba (v.toNat % 4294967296)) (v.toNat / 4294967296)) (ba.size + 4) =
      v.toNat / 4294967296 := by
    have hs : (pushU32LE ba (v.toNat % 4294967296)).size = ba.size + 4 := byteArray_size_pushU32LE _ _
    rw [← hs]
    exact readU32LE_pushU32LE _ _ hhi_lt
  rw [hlo, hhi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hdiv : v.toNat % 4294967296 + 4294967296 * (v.toNat / 4294967296) = v.toNat := by omega
  rw [hdiv, Nat.mod_eq_of_lt v.isLt]

private theorem pushConsts_props : ∀ (lins : List WordLin) (ba : ByteArray),
    (pushConsts lins ba).size = ba.size + 8 * lins.length ∧
    (∀ i < ba.size, (pushConsts lins ba).get! i = ba.get! i) ∧
    (∀ (k : Nat) (hk : k < lins.length),
      readU64LE (pushConsts lins ba) (ba.size + 8 * k) = lins[k].constWord)
  | [], ba => ⟨by simp [pushConsts], fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | lin :: rest, ba => by
    have ⟨hsz, hpre, hget⟩ := pushConsts_props rest (pushU64LE ba lin.constWord)
    have hs1 : (pushU64LE ba lin.constWord).size = ba.size + 8 := byteArray_size_pushU64LE _ _
    refine ⟨by simp only [pushConsts, hsz, hs1, List.length_cons]; omega,
      fun i hi => by
        simp only [pushConsts]
        rw [hpre i (by rw [hs1]; omega), byteArray_get_pushU64LE_lt ba _ hi],
      fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [pushConsts, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [readU64LE_congr (ba2 := pushU64LE ba lin.constWord)
        (fun d hd => hpre (ba.size + d) (by rw [hs1]; omega))]
      exact readU64LE_pushU64LE ba lin.constWord
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h := hget k' hk'
      rw [hs1] at h
      have hpos : ba.size + 8 * (k' + 1) = ba.size + 8 + 8 * k' := by omega
      simpa [pushConsts, hpos] using h

private def prefixTermSum : List WordLin → Nat → Nat
  | _, 0 => 0
  | [], _ => 0
  | lin :: rest, k + 1 => lin.terms.length + prefixTermSum rest k

private theorem prefixTermSum_end : ∀ (lins : List WordLin),
    prefixTermSum lins lins.length = totalTermCount lins
  | [] => rfl
  | lin :: rest => by
    simp only [List.length_cons, prefixTermSum, totalTermCount, prefixTermSum_end rest]

private theorem prefixTermSum_succ : ∀ (lins : List WordLin) (k : Nat) (hk : k < lins.length),
    prefixTermSum lins (k + 1) = prefixTermSum lins k + lins[k].terms.length
  | [], _, hk => nomatch hk
  | lin :: rest, 0, _ => by simp [prefixTermSum]
  | lin :: rest, k + 1, hk => by
    have := prefixTermSum_succ rest k (by simpa using hk)
    simp only [prefixTermSum, List.getElem_cons_succ, this]; omega

private theorem prefixTermSum_le_total : ∀ (lins : List WordLin) (k : Nat),
    k ≤ lins.length → prefixTermSum lins k ≤ totalTermCount lins
  | [], 0, _ => Nat.zero_le _
  | [], _ + 1, hk => by simp at hk
  | lin :: rest, 0, _ => Nat.zero_le _
  | lin :: rest, k + 1, hk => by
    have h := prefixTermSum_le_total rest k (by simpa using hk)
    simp only [prefixTermSum, totalTermCount]; omega

private theorem pushOffsets_props : ∀ (lins : List WordLin) (cur : Nat) (ba : ByteArray),
    cur + totalTermCount lins < 2 ^ 32 →
    (pushOffsets lins cur ba).size = ba.size + 4 * (lins.length + 1) ∧
    (∀ i < ba.size, (pushOffsets lins cur ba).get! i = ba.get! i) ∧
    (∀ (k : Nat), k ≤ lins.length →
      readU32LE (pushOffsets lins cur ba) (ba.size + 4 * k) = cur + prefixTermSum lins k)
  | [], cur, ba, hlt => by
    refine ⟨by simp [pushOffsets, byteArray_size_pushU32LE],
      fun i hi => byteArray_get_pushU32LE_lt ba cur hi,
      fun k hk => ?_⟩
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0
    simp only [pushOffsets, prefixTermSum, Nat.mul_zero, Nat.add_zero]
    exact readU32LE_pushU32LE ba cur (by simpa [totalTermCount] using hlt)
  | lin :: rest, cur, ba, hlt => by
    have hlt' : (cur + lin.terms.length) + totalTermCount rest < 2 ^ 32 := by
      simp only [totalTermCount] at hlt; omega
    have ⟨hsz, hpre, hget⟩ := pushOffsets_props rest (cur + lin.terms.length) (pushU32LE ba cur) hlt'
    have hs1 : (pushU32LE ba cur).size = ba.size + 4 := byteArray_size_pushU32LE _ _
    refine ⟨by simp only [pushOffsets, hsz, hs1, List.length_cons]; omega,
      fun i hi => by
        simp only [pushOffsets]
        rw [hpre i (by rw [hs1]; omega), byteArray_get_pushU32LE_lt ba cur hi],
      fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [pushOffsets, prefixTermSum, Nat.mul_zero, Nat.add_zero]
      rw [readU32LE_congr (ba2 := pushU32LE ba cur)
        (fun d hd => hpre (ba.size + d) (by rw [hs1]; omega))]
      exact readU32LE_pushU32LE ba cur (by omega)
    | succ k' =>
      have hk' : k' ≤ rest.length := by simpa using hk
      have h := hget k' hk'
      rw [hs1] at h
      have hpos : ba.size + 4 * (k' + 1) = ba.size + 4 + 4 * k' := by omega
      simp only [pushOffsets, prefixTermSum, hpos, h]
      omega

private theorem pushTerm_size (ba : ByteArray) (t : Nat × ShiftOp) :
    (pushTerm ba t).size = ba.size + 6 := by
  simp [pushTerm, ByteArray.size_push, byteArray_size_pushU32LE, Nat.add_assoc]

private theorem pushTerm_get_lt (ba : ByteArray) (t : Nat × ShiftOp) {i : Nat} (hi : i < ba.size) :
    (pushTerm ba t).get! i = ba.get! i := by
  unfold pushTerm
  rw [byteArray_get_push_lt _ _ (by simp [ByteArray.size_push, byteArray_size_pushU32LE]; omega),
    byteArray_get_push_lt _ _ (by rw [byteArray_size_pushU32LE]; omega),
    byteArray_get_pushU32LE_lt _ _ hi]

private theorem pushTerm_read (ba : ByteArray) (t : Nat × ShiftOp) (ht : t.1 < 2 ^ 32) :
    readU32LE (pushTerm ba t) ba.size = t.1 ∧
    (pushTerm ba t).get! (ba.size + 4) = t.2.encodeTag.1 ∧
    (pushTerm ba t).get! (ba.size + 5) = t.2.encodeTag.2 := by
  unfold pushTerm
  have hs4 : (pushU32LE ba t.1).size = ba.size + 4 := byteArray_size_pushU32LE _ _
  have hs5 : ((pushU32LE ba t.1).push t.2.encodeTag.1).size = ba.size + 5 := by
    rw [ByteArray.size_push, hs4]
  refine ⟨?_, ?_, ?_⟩
  · rw [readU32LE_congr (ba2 := pushU32LE ba t.1) (fun d hd => by
      rw [byteArray_get_push_lt _ _ (by rw [hs5]; omega),
        byteArray_get_push_lt _ _ (by rw [hs4]; omega)])]
    exact readU32LE_pushU32LE ba t.1 ht
  · rw [byteArray_get_push_lt _ _ (by rw [hs5]; omega), ← hs4, byteArray_get_push_eq]
  · rw [← hs5, byteArray_get_push_eq]

private theorem pushTermList_props : ∀ (ts : List (Nat × ShiftOp)) (ba : ByteArray),
    (∀ t ∈ ts, t.1 < 2 ^ 32) →
    (pushTermList ts ba).size = ba.size + 6 * ts.length ∧
    (∀ i < ba.size, (pushTermList ts ba).get! i = ba.get! i) ∧
    (∀ (j : Nat) (hj : j < ts.length),
      readU32LE (pushTermList ts ba) (ba.size + 6 * j) = ts[j].1 ∧
      (pushTermList ts ba).get! (ba.size + 6 * j + 4) = ts[j].2.encodeTag.1 ∧
      (pushTermList ts ba).get! (ba.size + 6 * j + 5) = ts[j].2.encodeTag.2)
  | [], ba, _ => ⟨by simp [pushTermList], fun _ _ => rfl, fun _ hj => nomatch hj⟩
  | t :: ts, ba, hts => by
    have ht : t.1 < 2 ^ 32 := hts t List.mem_cons_self
    have ⟨hsz, hpre, hget⟩ :=
      pushTermList_props ts (pushTerm ba t) (fun u hu => hts u (List.mem_cons_of_mem t hu))
    have hs1 := pushTerm_size ba t
    refine ⟨by simp only [pushTermList, hsz, hs1, List.length_cons]; omega,
      fun i hi => by
        simp only [pushTermList]
        rw [hpre i (by rw [hs1]; omega), pushTerm_get_lt ba t hi],
      fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [pushTermList, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      have ⟨h1, h2, h3⟩ := pushTerm_read ba t ht
      refine ⟨?_, ?_, ?_⟩
      · rw [readU32LE_congr (ba2 := pushTerm ba t) (fun d hd => hpre (ba.size + d) (by rw [hs1]; omega))]
        exact h1
      · rw [hpre (ba.size + 4) (by rw [hs1]; omega)]; exact h2
      · rw [hpre (ba.size + 5) (by rw [hs1]; omega)]; exact h3
    | succ j' =>
      have hj' : j' < ts.length := by simpa using hj
      have h := hget j' hj'
      rw [hs1] at h
      have hpos : ba.size + 6 * (j' + 1) = ba.size + 6 + 6 * j' := by omega
      simpa [pushTermList, hpos] using h

private theorem pushTerms_props : ∀ (lins : List WordLin) (ba : ByteArray),
    (∀ lin ∈ lins, ∀ t ∈ lin.terms, t.1 < 2 ^ 32) →
    (pushTerms lins ba).size = ba.size + 6 * totalTermCount lins ∧
    (∀ i < ba.size, (pushTerms lins ba).get! i = ba.get! i) ∧
    (∀ (k : Nat) (hk : k < lins.length) (j : Nat) (hj : j < lins[k].terms.length),
      let pos := ba.size + 6 * (prefixTermSum lins k + j)
      readU32LE (pushTerms lins ba) pos = lins[k].terms[j].1 ∧
      (pushTerms lins ba).get! (pos + 4) = lins[k].terms[j].2.encodeTag.1 ∧
      (pushTerms lins ba).get! (pos + 5) = lins[k].terms[j].2.encodeTag.2)
  | [], ba, _ => ⟨by simp [pushTerms, totalTermCount], fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | lin :: rest, ba, hlins => by
    have hlin : ∀ t ∈ lin.terms, t.1 < 2 ^ 32 := hlins lin List.mem_cons_self
    have ⟨hsz1, hpre1, hget1⟩ := pushTermList_props lin.terms ba hlin
    have ⟨hsz2, hpre2, hget2⟩ :=
      pushTerms_props rest (pushTermList lin.terms ba)
        (fun l hl => hlins l (List.mem_cons_of_mem lin hl))
    refine ⟨by simp only [pushTerms, totalTermCount, hsz2, hsz1]; omega,
      fun i hi => by
        simp only [pushTerms]
        rw [hpre2 i (by rw [hsz1]; omega), hpre1 i hi],
      fun k hk j hj => ?_⟩
    cases k with
    | zero =>
      simp only [pushTerms, prefixTermSum, Nat.zero_add, List.getElem_cons_zero] at hj ⊢
      have ⟨h1, h2, h3⟩ := hget1 j hj
      refine ⟨?_, ?_, ?_⟩
      · rw [readU32LE_congr (ba2 := pushTermList lin.terms ba)
          (fun d hd => hpre2 (ba.size + 6 * j + d) (by rw [hsz1]; omega))]
        exact h1
      · rw [hpre2 (ba.size + 6 * j + 4) (by rw [hsz1]; omega)]; exact h2
      · rw [hpre2 (ba.size + 6 * j + 5) (by rw [hsz1]; omega)]; exact h3
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h := hget2 k' hk' j hj
      rw [hsz1] at h
      have hpos : ba.size + 6 * (lin.terms.length + prefixTermSum rest k' + j) =
          ba.size + 6 * lin.terms.length + 6 * (prefixTermSum rest k' + j) := by omega
      simpa [pushTerms, prefixTermSum, hpos] using h

private theorem list_drop_eq_cons {α : Type} : ∀ (l : List α) {k : Nat} (hk : k < l.length),
    l.drop k = l[k] :: l.drop (k + 1)
  | [], _, hk => nomatch hk
  | _ :: _, 0, _ => rfl
  | _ :: tl, k + 1, hk => list_drop_eq_cons tl (by simpa using hk)

private theorem decodeTermsRange_eq (ba : ByteArray) (termsBase baseIdx : Nat) :
    ∀ (ts : List (Nat × ShiftOp)),
      (∀ (j : Nat) (hj : j < ts.length),
        let pos := termsBase + 6 * (baseIdx + j)
        readU32LE ba pos = ts[j].1 ∧
        ba.get! (pos + 4) = ts[j].2.encodeTag.1 ∧
        ba.get! (pos + 5) = ts[j].2.encodeTag.2) →
      (∀ t ∈ ts, t.2.InWprg = true) →
      decodeTermsRange ba termsBase baseIdx ts.length = .ok ts
  | [], _, _ => rfl
  | t :: ts, h, hw => by
    have ⟨h0, h1, h2⟩ := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0 h1 h2
    have htag := ShiftOp.decodeTag_encodeTag t.2 (hw t (List.mem_cons_self ..))
    have hrest := decodeTermsRange_eq ba termsBase (baseIdx + 1) ts (fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    simp only [List.length_cons, decodeTermsRange, h0, h1, h2]
    dsimp only at htag
    rw [htag]
    simp [bind, Except.bind, hrest]

private theorem decodeLinsAux_eq (ba : ByteArray) (constsBase offsetsBase termsBase : Nat)
    (lins : List WordLin) :
    ∀ (k rem : Nat) (hkr : k + rem = lins.length),
      (∀ (i : Nat) (hi : i < lins.length), readU64LE ba (constsBase + 8 * i) = lins[i].constWord) →
      (∀ (i : Nat), i ≤ lins.length → readU32LE ba (offsetsBase + 4 * i) = prefixTermSum lins i) →
      (∀ (i : Nat) (hi : i < lins.length) (j : Nat) (hj : j < lins[i].terms.length),
        let pos := termsBase + 6 * (prefixTermSum lins i + j)
        readU32LE ba pos = lins[i].terms[j].1 ∧
        ba.get! (pos + 4) = lins[i].terms[j].2.encodeTag.1 ∧
        ba.get! (pos + 5) = lins[i].terms[j].2.encodeTag.2) →
      (∀ lin ∈ lins, ∀ t ∈ lin.terms, t.2.InWprg = true) →
      decodeLinsAux ba constsBase offsetsBase termsBase (totalTermCount lins) k rem =
        .ok (lins.drop k)
  | k, 0, hkr, _, _, _, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | k, rem + 1, hkr, hc, ho, ht, hw => by
    have hk : k < lins.length := by omega
    have hs0 := ho k (by omega)
    have hs1 := ho (k + 1) (by omega)
    have hsucc := prefixTermSum_succ lins k hk
    have hle := prefixTermSum_le_total lins (k + 1) (by omega)
    have hterms := decodeTermsRange_eq ba termsBase (prefixTermSum lins k) lins[k].terms
      (fun j hj => ht k hk j hj) (hw _ (List.getElem_mem hk))
    have hih := decodeLinsAux_eq ba constsBase offsetsBase termsBase lins (k + 1) rem (by omega) hc ho ht hw
    simp only [decodeLinsAux, hc k hk, hs0, hs1, hsucc]
    have hcond : (prefixTermSum lins k + lins[k].terms.length < prefixTermSum lins k ||
        totalTermCount lins < prefixTermSum lins k + lins[k].terms.length) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hterms]
    simp only [bind, Except.bind, hih]
    congr 1
    exact (list_drop_eq_cons lins hk).symm

private theorem groupAndRows_flatMap (rows : List WordAndRow) (tail : List WordLin) :
    groupAndRows rows.length ((rows.flatMap fun r => [r.a, r.b, r.c]) ++ tail) = .ok (rows, tail) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      groupAndRows, ih, bind, Except.bind]

private theorem groupMulRows_flatMap (rows : List IntMul64Row) (tail : List WordLin) :
    groupMulRows rows.length ((rows.flatMap fun r => [r.lhs, r.rhs, r.lo, r.hi]) ++ tail) = .ok (rows, tail) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      groupMulRows, ih, bind, Except.bind]

private theorem allLins_length (c : WordCircuit) :
    c.allLins.length = 3 * c.andRows.length + 4 * c.mulRows.length := by
  have h3 : ∀ rs : List WordAndRow, (rs.flatMap fun r => [r.a, r.b, r.c]).length = 3 * rs.length := by
    intro rs; induction rs with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  have h4 : ∀ rs : List IntMul64Row, (rs.flatMap fun r => [r.lhs, r.rhs, r.lo, r.hi]).length = 4 * rs.length := by
    intro rs; induction rs with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  simp [WordCircuit.allLins, h3, h4]

/-- **Exact `WPRG` v1 binary roundtrip theorem (`decodeWordCircuitWprg_encode`).** -/
theorem decodeWordCircuitWprg_encode (c : WordCircuit) (hfit : c.FitsU32) :
    decodeWordCircuitWprg (encodeWordCircuitWprg c) = .ok c := by
  obtain ⟨hNW, hIW, hOO, hOW, hAR, hMR, hTT, hTerms, hWprg⟩ := hfit
  let lins := c.allLins
  let tot := totalTermCount lins
  let b0 := wprgMagic
  let b1 := pushU32LE b0 wprgVersion
  let b2 := pushU32LE b1 c.numWords
  let b3 := pushU32LE b2 c.inputWords
  let b4 := pushU32LE b3 c.outputOffset
  let b5 := pushU32LE b4 c.outputWords
  let b6 := pushU32LE b5 c.andRows.length
  let b7 := pushU32LE b6 c.mulRows.length
  let b8 := pushU32LE b7 tot
  let b9 := pushConsts lins b8
  let b10 := pushOffsets lins 0 b9
  let ba := pushTerms lins b10
  have hs0 : b0.size = 4 := rfl
  have hs1 : b1.size = 8 := by simp [b1, byteArray_size_pushU32LE, hs0]
  have hs2 : b2.size = 12 := by simp [b2, byteArray_size_pushU32LE, hs1]
  have hs3 : b3.size = 16 := by simp [b3, byteArray_size_pushU32LE, hs2]
  have hs4 : b4.size = 20 := by simp [b4, byteArray_size_pushU32LE, hs3]
  have hs5 : b5.size = 24 := by simp [b5, byteArray_size_pushU32LE, hs4]
  have hs6 : b6.size = 28 := by simp [b6, byteArray_size_pushU32LE, hs5]
  have hs7 : b7.size = 32 := by simp [b7, byteArray_size_pushU32LE, hs6]
  have hs8 : b8.size = 36 := by simp [b8, byteArray_size_pushU32LE, hs7]
  obtain ⟨hs9, hpre9, hget9⟩ := pushConsts_props lins b8
  obtain ⟨hs10, hpre10, hget10⟩ := pushOffsets_props lins 0 b9 (by simpa [tot] using hTT)
  obtain ⟨hsBa, hpreBa, hgetBa⟩ := pushTerms_props lins b10 hTerms
  have hpre_b8 : ∀ i < 36, ba.get! i = b8.get! i := fun i hi => by
    rw [hpreBa i (by rw [hs10, hs9, hs8]; omega),
      hpre10 i (by rw [hs9, hs8]; omega),
      hpre9 i (by rw [hs8]; omega)]
  have hpre_b7 : ∀ i < 32, ba.get! i = b7.get! i := fun i hi => by
    rw [hpre_b8 i (by omega), byteArray_get_pushU32LE_lt b7 _ (by rw [hs7]; omega)]
  have hpre_b6 : ∀ i < 28, ba.get! i = b6.get! i := fun i hi => by
    rw [hpre_b7 i (by omega), byteArray_get_pushU32LE_lt b6 _ (by rw [hs6]; omega)]
  have hpre_b5 : ∀ i < 24, ba.get! i = b5.get! i := fun i hi => by
    rw [hpre_b6 i (by omega), byteArray_get_pushU32LE_lt b5 _ (by rw [hs5]; omega)]
  have hpre_b4 : ∀ i < 20, ba.get! i = b4.get! i := fun i hi => by
    rw [hpre_b5 i (by omega), byteArray_get_pushU32LE_lt b4 _ (by rw [hs4]; omega)]
  have hpre_b3 : ∀ i < 16, ba.get! i = b3.get! i := fun i hi => by
    rw [hpre_b4 i (by omega), byteArray_get_pushU32LE_lt b3 _ (by rw [hs3]; omega)]
  have hpre_b2 : ∀ i < 12, ba.get! i = b2.get! i := fun i hi => by
    rw [hpre_b3 i (by omega), byteArray_get_pushU32LE_lt b2 _ (by rw [hs2]; omega)]
  have hpre_b1 : ∀ i < 8, ba.get! i = b1.get! i := fun i hi => by
    rw [hpre_b2 i (by omega), byteArray_get_pushU32LE_lt b1 _ (by rw [hs1]; omega)]
  have hpre_b0 : ∀ i < 4, ba.get! i = b0.get! i := fun i hi => by
    rw [hpre_b1 i (by omega), byteArray_get_pushU32LE_lt b0 _ (by rw [hs0]; omega)]
  have hmag0 : ba.get! 0 = 0x57 := by rw [hpre_b0 0 (by decide)]; rfl
  have hmag1 : ba.get! 1 = 0x50 := by rw [hpre_b0 1 (by decide)]; rfl
  have hmag2 : ba.get! 2 = 0x52 := by rw [hpre_b0 2 (by decide)]; rfl
  have hmag3 : ba.get! 3 = 0x47 := by rw [hpre_b0 3 (by decide)]; rfl
  have hrVer : readU32LE ba 4 = wprgVersion := by
    rw [readU32LE_congr (ba2 := b1) (fun d hd => hpre_b1 (4 + d) (by omega)), ← hs0]
    exact readU32LE_pushU32LE b0 wprgVersion (by decide)
  have hrNW : readU32LE ba 8 = c.numWords := by
    rw [readU32LE_congr (ba2 := b2) (fun d hd => hpre_b2 (8 + d) (by omega)), ← hs1]
    exact readU32LE_pushU32LE b1 c.numWords hNW
  have hrIW : readU32LE ba 12 = c.inputWords := by
    rw [readU32LE_congr (ba2 := b3) (fun d hd => hpre_b3 (12 + d) (by omega)), ← hs2]
    exact readU32LE_pushU32LE b2 c.inputWords hIW
  have hrOO : readU32LE ba 16 = c.outputOffset := by
    rw [readU32LE_congr (ba2 := b4) (fun d hd => hpre_b4 (16 + d) (by omega)), ← hs3]
    exact readU32LE_pushU32LE b3 c.outputOffset hOO
  have hrOW : readU32LE ba 20 = c.outputWords := by
    rw [readU32LE_congr (ba2 := b5) (fun d hd => hpre_b5 (20 + d) (by omega)), ← hs4]
    exact readU32LE_pushU32LE b4 c.outputWords hOW
  have hrAR : readU32LE ba 24 = c.andRows.length := by
    rw [readU32LE_congr (ba2 := b6) (fun d hd => hpre_b6 (24 + d) (by omega)), ← hs5]
    exact readU32LE_pushU32LE b5 c.andRows.length hAR
  have hrMR : readU32LE ba 28 = c.mulRows.length := by
    rw [readU32LE_congr (ba2 := b7) (fun d hd => hpre_b7 (28 + d) (by omega)), ← hs6]
    exact readU32LE_pushU32LE b6 c.mulRows.length hMR
  have hrTT : readU32LE ba 32 = tot := by
    rw [readU32LE_congr (ba2 := b8) (fun d hd => hpre_b8 (32 + d) (by omega)), ← hs7]
    exact readU32LE_pushU32LE b7 tot hTT
  have hlenL : 3 * c.andRows.length + 4 * c.mulRows.length = lins.length := (allLins_length c).symm
  have hConsts : ∀ (i : Nat) (hi : i < lins.length), readU64LE ba (36 + 8 * i) = lins[i].constWord := by
    intro i hi
    rw [readU64LE_congr (ba2 := b9) (fun d hd => by
      rw [hpreBa (36 + 8 * i + d) (by rw [hs10, hs9, hs8]; omega),
        hpre10 (36 + 8 * i + d) (by rw [hs9, hs8]; omega)])]
    rw [← hs8]; exact hget9 i hi
  have hOffsets : ∀ (i : Nat) (hi : i ≤ lins.length),
      readU32LE ba (36 + 8 * lins.length + 4 * i) = prefixTermSum lins i := by
    intro i hi
    have hb9sz : b9.size = 36 + 8 * lins.length := by rw [hs9, hs8]
    rw [readU32LE_congr (ba2 := b10) (fun d hd =>
      hpreBa (36 + 8 * lins.length + 4 * i + d) (by rw [hs10, hb9sz]; omega))]
    rw [← hb9sz]; simpa using hget10 i hi
  have hb10sz : b10.size = 36 + 8 * lins.length + 4 * (lins.length + 1) := by
    rw [hs10, hs9, hs8]
  have hDecodeLins := decodeLinsAux_eq ba 36 (36 + 8 * lins.length)
    (36 + 8 * lins.length + 4 * (lins.length + 1)) lins 0 lins.length (Nat.zero_add _)
    hConsts hOffsets (fun i hi j hj => by rw [← hb10sz]; exact hgetBa i hi j hj) hWprg
  have hOff0 : readU32LE ba (36 + 8 * lins.length) = 0 := by
    simpa [prefixTermSum] using hOffsets 0 (Nat.zero_le _)
  have hOffEnd : readU32LE ba (36 + 8 * lins.length + 4 * lins.length) = tot := by
    rw [hOffsets lins.length (Nat.le_refl _), prefixTermSum_end]
  change decodeWordCircuitWprg ba = .ok c
  unfold decodeWordCircuitWprg
  have hszEq : ba.size = 36 + 8 * lins.length + 4 * (lins.length + 1) + 6 * tot := by
    rw [hsBa, hb10sz]
  have hge36 : ¬ (36 + 8 * lins.length + 4 * (lins.length + 1) + 6 * tot < 36) := by omega
  simp only [hszEq, hge36, hmag0, hmag1, hmag2, hmag3, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte,
    hrVer, hrNW, hrIW, hrOO, hrOW, hrAR, hrMR, hrTT, hlenL, hOff0, hOffEnd]
  rw [hDecodeLins]
  have hgA := groupAndRows_flatMap c.andRows (c.mulRows.flatMap fun r => [r.lhs, r.rhs, r.lo, r.hi])
  have hgM := groupMulRows_flatMap c.mulRows []
  simp only [List.append_nil] at hgM
  have hAll : lins = c.andRows.flatMap (fun r => [r.a, r.b, r.c]) ++
      c.mulRows.flatMap (fun r => [r.lhs, r.rhs, r.lo, r.hi]) := rfl
  simp only [bind, Except.bind, List.drop_zero, hAll, hgA, hgM, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ## 7. Negative Teeth & Executable Checks -/

/-- A single `add` region on 64-bit words compiles to **1** `WordAndRow` (plus 1 output copy row)
versus 320+ bit gates in `regionGatesBit`. -/
def toothAddRegion : Region 2 1 := .prim .add

/-- Honest addition witness satisfies `compileWordRegion toothAddRegion`. -/
theorem tooth_add_honest :
    let c := compileWordRegion toothAddRegion
    c.andRows.length = 2 ∧ c.mulRows.length = 0 := by decide

/-- A forged addition output (`2 + 3 = 6`) is rejected by `WordCircuit.Sat`. -/
theorem tooth_add_forged_rejected (w : Nat → BitVec 64)
    (h0 : w 0 = 2#64) (h1 : w 1 = 3#64)
    (hbad : w ((compileWordRegion toothAddRegion).outputOffset) = 6#64) :
    ¬ (compileWordRegion toothAddRegion).Sat w := by
  intro hsat
  obtain ⟨_, hOut⟩ := word_region_eval toothAddRegion trivial w hsat
  have h := hOut ⟨0, by decide⟩
  rw [Nat.add_zero, hbad] at h
  simp only [toothAddRegion, Region.eval, evalBOp, h0, h1, W64] at h
  exact absurd h (by decide)

/-- Truncated `WPRG` bytes are rejected by `decodeWordCircuitWprg`. -/
theorem tooth_wprg_truncated_rejected :
    (decodeWordCircuitWprg (ByteArray.mk #[0x57, 0x50, 0x52, 0x47])).isOk = false := by
  decide

/-- Bad magic bytes are rejected by `decodeWordCircuitWprg`. -/
theorem tooth_wprg_bad_magic_rejected :
    let bad := ByteArray.mk (Array.replicate 36 0x00)
    (decodeWordCircuitWprg bad).isOk = false := by
  decide

/-- Concrete `WPRG` binary encode/decode roundtrip check on `compileWordRegion toothAddRegion`. -/
theorem tooth_wprg_roundtrip_add :
    decodeWordCircuitWprg (encodeWordCircuitWprg (compileWordRegion toothAddRegion)) =
      .ok (compileWordRegion toothAddRegion) := by
  apply decodeWordCircuitWprg_encode
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

end PanZk.Zkvm.WordCompile

#assert_std_axioms PanZk.Zkvm.WordCompile.WordCircuit.sat_rename
#assert_std_axioms PanZk.Zkvm.WordCompile.ShiftOp.decodeTag_encodeTag
#assert_std_axioms PanZk.Zkvm.WordCompile.ShiftOp.unpack_pack

#assert_std_axioms PanZk.Zkvm.WordCompile.word_region_eval

#assert_std_axioms PanZk.Zkvm.WordCompile.word_region_complete

#assert_std_axioms PanZk.Zkvm.WordCompile.word_compile_sound

#assert_std_axioms PanZk.Zkvm.WordCompile.decodeWordCircuitWprg_encode
