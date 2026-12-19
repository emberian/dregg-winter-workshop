import Dsig.Verifier.WiringSpec
import Dsig.Compiler.SlabKey
import Dsig.Sheetpan.Shift

/-! # `Dsig.Verifier.WordRowsSpec`: the word-row weight of a slab key as a sum over its entries

The word coprocessors of `dsig_slab::word_ops` (`WordAndCo`, `SimdWordAndCo`,
`RaggedSimdWordAndCo`) check rows `(A & B) ^ C = 0` over 64-bit words, each side a constant
XOR shifted words. Their verifier ends its inner sum-check at a point `ρ = (ρ_j, ρ_w)` (six
bit coordinates, then the word index) and needs two public values of the key at the outer
point `r = (r_j, r_i)` (six bit coordinates, then the row index), with side weights
`sides = [s₀, s₁, s₂]` (`[1, γ, γ²]` for the inner claim):

* the step weight `eval_step_weight_sides`: `Σ_s s_s · W_s(r, ρ)` with `W_s` the multilinear
  extension of side `s`'s 0/1 matrix, which has a one at (bit `dst`, row `i`; bit `src`,
  word `w`) for each term of side `s` of row `i` that reads word `w` under a shift taking bit
  `src` to bit `dst`;
* the constant offset `compute_const_sum_sides`: `Σ_s s_s · C_s(r)` with `C_s` the multilinear
  extension of the bits of side `s`'s constant word in each row.

This module states both as sums over a list of entries that is a function of the key.

* `WordSys`: the Rust `WordSystem`: a word count, flat rows (each side a constant and terms
  `(word, op)`, `op` the packed shift `ShiftOp::pack`), and uniform blocks (`count` instances
  of template rows whose term codes name `BlockRef`s). `SlabCircuit.wordSys` is the
  `WordSystem` `LoadedSlabCircuit` builds from a circuit: the non-empty blocks, the AND rows,
  then one projection row per mul-row and read operand that is not a bare word (`slot`).
* `WordSys.placed`: the row placement of `RowLayout::try_from_system`: the flat rows and each
  non-empty block an aligned sub-cube, largest first, consecutive from zero; instance `k`,
  template row `t` of a block at `base + t + 2^tv k`.
* `WordSys.entries` and `WordSys.consts`: the term entries `(row, side, word, op)` and the
  constant entries `(row, side, op, value)` (bits of `op` applied to `value`: a side's own
  constant with `op = 0`, and each `.index` term of a block instance with the instance's index
  `idxBase + k`). `Key.wordEntries` and `Key.wordConsts` are these of a key's circuit.
* `kernel op r_j ρ_j = Σ_{dst < 64, src = srcBit op dst} eq(r_j, dst) · eq(ρ_j, src)`
  (`shift_bilinear`), over `Dsig.Sheetpan.srcBit`, the one reading of a packed shift that the
  cycle's key weight (`PanZk.Zkvm.KeyWeight.shiftBilinear`) also uses.
* `weightOf es sides r ρ = Σ_{e ∈ es} s_{e.side} · eq(r_i, e.row) · eq(ρ_w, e.word) ·
  kernel e.op r_j ρ_j`, and `constOf cs sides r = Σ_{c ∈ cs} s_{c.side} · eq(r_i, c.row) ·
  opBits c.op c.value r_j`.

The theorems, in characteristic two, for every list of entries whose rows are below `2^m` and
words below `2^n`, at points of `6 + m` and `6 + n` coordinates:

* `weightOf_eq_mle2`: `weightOf es sides r ρ` is the multilinear extension, in `r` and then
  `ρ`, of the sparse matrix `matrix es sides` (at `(y, x)` the sum of `s_{e.side}` over the
  entries at row `y / 64`, word `x / 64` whose shift takes bit `x % 64` to bit `y % 64`);
* `weightOf_eq_mle`: at a fixed `r` it is the multilinear extension at `ρ` of the table
  `x ↦ mle (matrix · x) r`, the form the inner sum-check's final check reads
  (the analogue of `WiringSpec.weightAt_eq_mle`);
* `constOf_eq_mle`: `constOf cs sides r` is the multilinear extension at `r` of `column cs sides`;
* `WordSys.entries_bounds`, `WordSys.consts_bounds`: under the decidable `WordSys.ok` (what
  `WordSystem::validate` requires of word and code bounds), every entry's row is below
  `2 ^ S.rowVars` and word below `2 ^ S.wordVars`, so the three hold for `S.entries` and
  `S.consts` at the coprocessor's points (`WordSys.weight_eq_mle2`, `WordSys.constSum_eq_mle`).
-/

namespace Dsig.Verifier.WordRowsSpec

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow eqVec_eq_eqTab
  sumTo_comm_local sumTo_mul_right_local sumTo_unique)
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2 sumList sumList_map_congr)
open Dsig.Sheetpan (srcBit)

set_option autoImplicit false

/-! ## The statement -/

/-- One side of a word row (`WordLin` in CSR form): a 64-bit constant and terms `(word, op)`,
`op` a packed `ShiftOp`. In a block template the word is a code into the block's `refs`. -/
structure Side where
  const : Nat := 0
  terms : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- A row `(A & B) ^ C = 0`. -/
structure Row where
  a : Side := {}
  b : Side := {}
  c : Side := {}
  deriving DecidableEq, Repr, Inhabited

/-- Side `0` is `A`, `1` is `B`, anything else `C`. -/
def Row.side (R : Row) : Nat → Side
  | 0 => R.a
  | 1 => R.b
  | _ => R.c

/-- `UniformWordBlock`: `count` instances of the template `rows`. -/
structure Block where
  count : Nat
  idxBase : Nat
  refs : List BlockRef
  rows : List Row
  deriving DecidableEq, Repr, Inhabited

/-- `WordSystem`: flat rows and blocks over `wordCount` words. -/
structure WordSys where
  wordCount : Nat
  flat : List Row := []
  blocks : List Block := []
  deriving DecidableEq, Repr, Inhabited

/-! ## The linear rows split out (`WordSystem::split_linear`) -/

/-- A side with no terms and constant zero. -/
def Side.isZero (s : Side) : Bool := s.const == 0 && s.terms.isEmpty

/-- A row a product does not constrain: its `A` or `B` side is zero, so it says `C = 0`. -/
def Row.linear (R : Row) : Bool := Side.isZero R.a || Side.isZero R.b

/-- `WordSystem::split_linear`: the product rows (the flat rows that are not linear, and every
block) and the linear rows, each kept as its `C` side, both over the system's words and in its
order. -/
def WordSys.splitLin (S : WordSys) : WordSys × WordSys :=
  ({ S with flat := S.flat.filter fun R => !R.linear },
    ⟨S.wordCount, (S.flat.filter Row.linear).map fun R => ⟨{}, {}, R.c⟩, []⟩)

/-! ## A circuit's word system (`LoadedSlabCircuit`) -/

/-- `ShiftOp::pack` of a slab shift (`SlabShiftOp.pack`). -/
def packOp (op : SlabShiftOp) : Nat := op.pack

def sideOf (lin : SlabLin) : Side := ⟨lin.constWord.toNat, lin.terms.map fun t => (t.1, packOp t.2)⟩

def rowOf (r : SlabAndRow) : Row := ⟨sideOf r.a, sideOf r.b, sideOf r.c⟩

def blockOf (b : UniformRowBlock) : Block :=
  ⟨b.count, b.idxBase, b.refs, b.templateAndRows.map rowOf⟩

/-- `LoadedSlabCircuit::slot`: a bare word stays itself; any other linear form gets a new word
(the next index) and a row `0 & 0 = lin ^ word`. The state is the word count and the rows
added. -/
def slot (st : Nat × List Row) (lin : SlabLin) : Nat × List Row :=
  let fresh : Nat × List Row :=
    (st.1 + 1, st.2 ++ [⟨{}, {}, ⟨lin.constWord.toNat,
      lin.terms.map (fun t => (t.1, packOp t.2)) ++ [(st.1, 0)]⟩⟩])
  match lin.terms with
  | [(_, .id)] => if lin.constWord = 0#64 then st else fresh
  | _ => fresh

/-- The `WordSystem` of a circuit: the blocks with rows and instances, the AND rows, then the
projection rows of the mul rows' operands (`lhs`, `rhs`, `lo`, `hi`) and of every read's address
and values (`allShoutReads`), in that order. -/
def _root_.Dsig.Compiler.SlabCircuit.SlabCircuit.wordSys (c : SlabCircuit) : WordSys :=
  let lins := c.mulRows.flatMap (fun m => [m.lhs, m.rhs, m.lo, m.hi]) ++
    c.allShoutReads.flatMap (fun rd => rd.addr :: rd.vals)
  let st := lins.foldl slot (c.numWords, [])
  ⟨st.1, c.andRows.map rowOf ++ st.2,
    (c.blocks.filter fun b => b.count != 0 && !b.templateAndRows.isEmpty).map blockOf⟩

/-! ## The row placement (`RowLayout`) -/

inductive Kind where
  | flat
  | block (i : Nat)
  deriving DecidableEq, Repr

/-- An unplaced sub-cube: template (or flat row) variables `tv` low, instance variables `iv`
above them. -/
structure Item where
  kind : Kind
  tv : Nat
  iv : Nat
  deriving DecidableEq, Repr

def Item.vars (it : Item) : Nat := it.tv + it.iv

structure Placed where
  kind : Kind
  tv : Nat
  iv : Nat
  base : Nat
  deriving DecidableEq, Repr

def Placed.vars (P : Placed) : Nat := P.tv + P.iv

/-- The items of `RowLayout::try_from_system`: the flat rows if any, then each block with
instances and template rows, in order. -/
def WordSys.items (S : WordSys) : List Item :=
  (if S.flat.isEmpty then [] else [⟨.flat, ceilLog2 S.flat.length, 0⟩]) ++
  (List.range S.blocks.length).filterMap fun i => match S.blocks[i]? with
    | some B => if B.count = 0 ∨ B.rows = [] then none
      else some ⟨.block i, ceilLog2 B.rows.length, ceilLog2 B.count⟩
    | none => none

/-- Largest first; `mergeSort` is stable, as the Rust's `sort_by`. -/
def WordSys.plan (S : WordSys) : List Item := S.items.mergeSort fun a b => decide (b.vars ≤ a.vars)

def sizeSum : List Item → Nat
  | [] => 0
  | it :: rest => 2 ^ it.vars + sizeSum rest

def layoutFrom : Nat → List Item → List Placed
  | _, [] => []
  | c, it :: rest => ⟨it.kind, it.tv, it.iv, c⟩ :: layoutFrom (c + 2 ^ it.vars) rest

def WordSys.placed (S : WordSys) : List Placed := layoutFrom 0 S.plan

/-- `transparent_row_vars`: `ceil_log2` of the cursor. -/
def WordSys.rowVars (S : WordSys) : Nat := ceilLog2 (sizeSum S.plan)

/-- `transparent_word_vars`. -/
def WordSys.wordVars (S : WordSys) : Nat := ceilLog2 S.wordCount

/-! ## Entries -/

/-- Side `side` of the row at `row` reads word `word` under the packed shift `op`. -/
structure Entry where
  row : Nat
  side : Nat
  word : Nat
  op : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Side `side` of the row at `row` has the bits of `op` applied to the 64-bit word `value` in
its constant. -/
structure ConstEntry where
  row : Nat
  side : Nat
  op : Nat
  value : Nat
  deriving DecidableEq, Repr, Inhabited

def Row.entries (row : Nat) (R : Row) : List Entry :=
  (List.range 3).flatMap fun s => (R.side s).terms.map fun t => ⟨row, s, t.1, t.2⟩

def Side.consts (row s : Nat) (S : Side) : List ConstEntry :=
  if S.const = 0 then [] else [⟨row, s, 0, S.const⟩]

def Row.consts (row : Nat) (R : Row) : List ConstEntry :=
  (List.range 3).flatMap fun s => (R.side s).consts row s

/-- The entry of a template term in instance `k`: an `.affine off stride` code reads word
`off + k · stride`. -/
def Block.termEntries (B : Block) (k row s : Nat) (t : Nat × Nat) : List Entry :=
  match B.refs[t.1]? with
  | some (.affine off stride) => [⟨row, s, off + k * stride, t.2⟩]
  | _ => []

/-- The constant of a template term in instance `k`: an `.index` code is `idxBase + k`. -/
def Block.termConsts (B : Block) (k row s : Nat) (t : Nat × Nat) : List ConstEntry :=
  match B.refs[t.1]? with
  | some .index => [⟨row, s, t.2, B.idxBase + k⟩]
  | _ => []

def Block.rowEntries (B : Block) (k row : Nat) (R : Row) : List Entry :=
  (List.range 3).flatMap fun s => (R.side s).terms.flatMap (B.termEntries k row s)

def Block.rowConsts (B : Block) (k row : Nat) (R : Row) : List ConstEntry :=
  (List.range 3).flatMap fun s =>
    (R.side s).consts row s ++ (R.side s).terms.flatMap (B.termConsts k row s)

/-- The rows of a placed sub-cube, with their positions: flat row `i` at `base + i`, block
instance `k`, template row `t` at `base + (t + 2^tv k)`. -/
def WordSys.itemRows {α : Type} (S : WordSys) (flatRow : Nat → Row → List α)
    (blockRow : Block → Nat → Nat → Row → List α) (P : Placed) : List α :=
  match P.kind with
  | .flat => (List.range S.flat.length).flatMap fun i => flatRow (P.base + i) (S.flat.getD i {})
  | .block b =>
    let B := S.blocks.getD b default
    (List.range B.count).flatMap fun k => (List.range B.rows.length).flatMap fun t =>
      blockRow B k (P.base + (t + 2 ^ P.tv * k)) (B.rows.getD t {})

/-- Every term entry of the system, sub-cube by sub-cube in placement order. -/
def WordSys.entries (S : WordSys) : List Entry :=
  S.placed.flatMap (S.itemRows Row.entries Block.rowEntries)

/-- Every constant entry of the system. -/
def WordSys.consts (S : WordSys) : List ConstEntry :=
  S.placed.flatMap (S.itemRows Row.consts Block.rowConsts)

/-- The positions of the active rows, sub-cube by sub-cube in placement order: flat row `i` at
`base + i`, block instance `k`, template row `t` at `base + (t + 2^tv k)`. -/
def WordSys.rows (S : WordSys) : List Nat :=
  S.placed.flatMap (S.itemRows (fun p _ => [p]) (fun _ _ p _ => [p]))

/-- The term entries of a key: those of its circuit's word system. -/
def _root_.Dsig.Compiler.SlabKey.Key.wordEntries (k : Dsig.Compiler.SlabKey.Key) : List Entry :=
  k.base.wordSys.entries

def _root_.Dsig.Compiler.SlabKey.Key.wordConsts (k : Dsig.Compiler.SlabKey.Key) :
    List ConstEntry :=
  k.base.wordSys.consts

/-! ## Bounds a receiver checks -/

def Row.termsBelow (R : Row) (n : Nat) : Prop := ∀ s, s < 3 → ∀ t ∈ (R.side s).terms, t.1 < n

instance (R : Row) (n : Nat) : Decidable (R.termsBelow n) := by
  unfold Row.termsBelow; infer_instance

/-- An `.affine` ref reads words below `n` in every instance below `count`. -/
def refBelow (count n : Nat) : BlockRef → Prop
  | .affine off stride => off + (count - 1) * stride < n
  | .index => True

instance (count n : Nat) (ref : BlockRef) : Decidable (refBelow count n ref) := by
  cases ref <;> unfold refBelow <;> infer_instance

/-- What `WordSystem::validate` requires of indices: flat terms read words below `wordCount`,
template codes name refs, and the refs of a block with instances read words below
`wordCount`. -/
def WordSys.ok (S : WordSys) : Prop :=
  (∀ R ∈ S.flat, R.termsBelow S.wordCount) ∧
  ∀ B ∈ S.blocks, (∀ R ∈ B.rows, R.termsBelow B.refs.length) ∧
    (B.count = 0 ∨ ∀ ref ∈ B.refs, refBelow B.count S.wordCount ref)

instance (S : WordSys) : Decidable S.ok := by unfold WordSys.ok; infer_instance

/-! ## The weights -/

section Weights

variable {F : Type} [LawfulCommRing F]

/-- `shift_bilinear`: `Σ_{dst < 64} eq(r_j, dst) · eq(ρ_j, srcBit op dst)`. -/
def kernel (op : Nat) (rJ ρJ : List F) : F :=
  sumTo (fun dst => match srcBit op dst with
    | some s => mul (eqVec rJ dst) (eqVec ρJ s)
    | none => zero) 64

/-- `const_bit_sum` of the shifted word: `Σ_{dst < 64, bit srcBit op dst of value} eq(r_j, dst)`. -/
def opBits (op value : Nat) (rJ : List F) : F :=
  sumTo (fun dst => match srcBit op dst with
    | some s => if value.testBit s then eqVec rJ dst else zero
    | none => zero) 64

def sideW (sides : List F) (s : Nat) : F := sides.getD s zero

def Entry.weight (sides rJ rI ρJ ρW : List F) (e : Entry) : F :=
  mul (mul (sideW sides e.side) (eqVec rI e.row)) (mul (eqVec ρW e.word) (kernel e.op rJ ρJ))

def ConstEntry.weight (sides rJ rI : List F) (c : ConstEntry) : F :=
  mul (mul (sideW sides c.side) (eqVec rI c.row)) (opBits c.op c.value rJ)

/-- The step weight of a list of entries at `r = (r_j, r_i)`, `ρ = (ρ_j, ρ_w)` (six bit
coordinates first in each). -/
def weightOf (es : List Entry) (sides r ρ : List F) : F :=
  sumList (es.map (Entry.weight sides (r.take 6) (r.drop 6) (ρ.take 6) (ρ.drop 6)))

/-- The constant offset of a list of constant entries at `r`. -/
def constOf (cs : List ConstEntry) (sides r : List F) : F :=
  sumList (cs.map (ConstEntry.weight sides (r.take 6) (r.drop 6)))

/-- `eval_step_weight_sides` of a word system. -/
def WordSys.weight (S : WordSys) (sides r ρ : List F) : F := weightOf S.entries sides r ρ

/-- `compute_const_sum_sides` of a word system. -/
def WordSys.constSum (S : WordSys) (sides r : List F) : F := constOf S.consts sides r

/-! ### The sparse tables -/

/-- An entry's cell `(y, x)`: `s_side` where `y = 64 row + dst`, `x = 64 word + src` and the
shift takes bit `src` to bit `dst`. -/
def Entry.cell (sides : List F) (e : Entry) (y x : Nat) : F :=
  if y / 64 = e.row ∧ x / 64 = e.word ∧ srcBit e.op (y % 64) = some (x % 64) then sideW sides e.side
  else zero

/-- The sparse matrix of the entries, rows `y` over the outer point, columns `x` over the
inner point. -/
def matrix (es : List Entry) (sides : List F) (y x : Nat) : F :=
  sumList (es.map fun e => e.cell sides y x)

/-- A constant entry's cell `y = 64 row + dst`: `s_side` where bit `dst` of the shifted value
is set. -/
def ConstEntry.cell (sides : List F) (c : ConstEntry) (y : Nat) : F :=
  if y / 64 = c.row ∧ (match srcBit c.op (y % 64) with
      | some s => c.value.testBit s
      | none => false) = true then sideW sides c.side
  else zero

def column (cs : List ConstEntry) (sides : List F) (y : Nat) : F :=
  sumList (cs.map fun c => c.cell sides y)

end Weights

/-! ## Sums -/

section SumLemmas

variable {F : Type} [LawfulCommRing F]

theorem sumList_add {α : Type} (l : List α) (f g : α → F) :
    sumList (l.map fun a => add (f a) (g a)) = add (sumList (l.map f)) (sumList (l.map g)) := by
  induction l with
  | nil => exact (add_zero _).symm
  | cons a l ih =>
    simp only [List.map_cons, sumList, ih]
    exact add_add_add_comm _ _ _ _

theorem sumList_mul_left {α : Type} (c : F) (l : List α) (f : α → F) :
    sumList (l.map fun a => mul c (f a)) = mul c (sumList (l.map f)) := by
  induction l with
  | nil => exact (mul_zero c).symm
  | cons a l ih => simp only [List.map_cons, sumList, ih, left_distrib]

theorem sumTo_sumList {α : Type} (l : List α) (f : α → Nat → F) (n : Nat) :
    sumTo (fun i => sumList (l.map fun a => f a i)) n = sumList (l.map fun a => sumTo (f a) n) := by
  induction l with
  | nil => exact sumTo_eq_zero n fun _ _ => rfl
  | cons a l ih =>
    simp only [List.map_cons, sumList]
    rw [sumTo_add, ih]

theorem sumList_append (l₁ l₂ : List F) : sumList (l₁ ++ l₂) = add (sumList l₁) (sumList l₂) := by
  induction l₁ with
  | nil => exact (zero_add _).symm
  | cons a l ih => simp only [List.cons_append, sumList, ih, add_assoc]

theorem sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → F) :
    sumList ((l.flatMap g).map f) = sumList (l.map fun a => sumList ((g a).map f)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, sumList,
      sumList_append, ih]

theorem sumList_range (n : Nat) (f : Nat → F) : sumList ((List.range n).map f) = sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, sumList_append, ih]
    show _ = add (sumTo f n) (f n)
    simp only [List.map_cons, List.map_nil, sumList, add_zero]

end SumLemmas

/-! ## The tables are the entries' multilinear extensions -/

section Mle

variable {F : Type} [LawfulCommRing F]

/-- A packed shift's source bit is a bit of the word. -/
theorem srcBit_lt {op dst s : Nat} (hd : dst < 64) (h : srcBit op dst = some s) : s < 64 := by
  unfold srcBit at h
  generalize op % 256 = tag at h
  generalize op / 256 % 256 = a at h
  generalize op / 65536 = hi at h
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | tag
  rotate_right
  · simp only at h
    split at h
    · exact Dsig.Sheetpan.rsmSrc_lt h
    · cases h
  all_goals
    simp only [Nat.reduceAdd] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;>
    (try simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *) <;> omega

/-- **The receiver reads every term operation as it evaluates**: the source bit `srcBit` gives for a
linear-form term's packed operation is `SlabShiftOp.src`, the bit `SlabShiftOp.getLsbD_eval` says
the evaluation copies. -/
theorem srcBit_packOp (op : SlabShiftOp) (dst : Nat) (hd : dst < 64) :
    Dsig.Sheetpan.srcBit (packOp op) dst = op.src dst := by
  unfold packOp
  cases op with
  | rsm r a m =>
    have hk := m.k.isLt; have hst := m.start.isLt; have hl := m.lenm1.isLt
    have hr := r.isLt; have ha := a.isLt
    have e0 : (SlabShiftOp.rsm r a m).pack % 256 = 128 + m.k.val := by simp only [SlabShiftOp.pack]; omega
    have e1 : (SlabShiftOp.rsm r a m).pack / 1048576 % 64 = m.start.val := by
      simp only [SlabShiftOp.pack]; omega
    have e2 : (SlabShiftOp.rsm r a m).pack / 67108864 % 64 = m.lenm1.val := by
      simp only [SlabShiftOp.pack]; omega
    have e3 : (SlabShiftOp.rsm r a m).pack / 16384 % 64 = a.val := by simp only [SlabShiftOp.pack]; omega
    have e4 : (SlabShiftOp.rsm r a m).pack / 256 % 64 = r.val := by simp only [SlabShiftOp.pack]; omega
    have e5 : (SlabShiftOp.rsm r a m).pack < 4294967296 := by simp only [SlabShiftOp.pack]; omega
    rw [Dsig.Sheetpan.srcBit_rsmTag (by rw [e0]; omega), if_pos e5, e0]
    simp only [Dsig.Sheetpan.rsmSrc, e1, e2, e3, e4, show 128 + m.k.val - 128 = m.k.val by omega,
      SlabShiftOp.src, MaskCode.bit]
    split
    · next h => exact (if_pos (decide_eq_true h)).symm
    · next h => exact (if_neg (fun h' => h (of_decide_eq_true h'))).symm
  | id => simp [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, SlabShiftOp.src]
  | sll s =>
    have := s.toNat_lt
    have h1 : (1 + 256 * s.toNat) % 256 = 1 := by omega
    have h2 : (1 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (1 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega
  | srl s =>
    have := s.toNat_lt
    have h1 : (2 + 256 * s.toNat) % 256 = 2 := by omega
    have h2 : (2 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (2 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega
  | sar s =>
    have := s.toNat_lt
    have h1 : (3 + 256 * s.toNat) % 256 = 3 := by omega
    have h2 : (3 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (3 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega
  | rotr32 s =>
    have := s.toNat_lt
    have h1 : (4 + 256 * s.toNat) % 256 = 4 := by omega
    have h2 : (4 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (4 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega
  | rotr64 s =>
    have := s.toNat_lt
    have h1 : (5 + 256 * s.toNat) % 256 = 5 := by omega
    have h2 : (5 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (5 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega
  | sll32 s =>
    have := s.toNat_lt
    have h1 : (6 + 256 * s.toNat) % 256 = 6 := by omega
    have h2 : (6 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (6 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega
  | srl32 s =>
    have := s.toNat_lt
    have h1 : (7 + 256 * s.toNat) % 256 = 7 := by omega
    have h2 : (7 + 256 * s.toNat) / 256 % 256 = s.toNat := by omega
    have h3 : (7 + 256 * s.toNat) / 65536 = 0 := by omega
    simp only [Dsig.Sheetpan.srcBit, SlabShiftOp.pack, h1, h2, h3, SlabShiftOp.src]
    (repeat' split) <;> (try simp_all) <;> omega

/-- Split a point into its six bit coordinates and the rest. -/
theorem eqVec_split (z : List F) (lo hi : Nat) (hz : 6 ≤ z.length) (hlo : lo < 64) :
    eqVec z (lo + 64 * hi) = mul (eqVec (z.take 6) lo) (eqVec (z.drop 6) hi) := by
  have h6 : (z.take 6).length = 6 := by simp only [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop 6 z]
  rw [eqVec_append, h6]
  have h1 : eqVec (z.take 6) (lo + 64 * hi) = eqVec (z.take 6) lo := by
    have := eqVec_add_pow (z.take 6) lo hi; rw [h6] at this; exact this
  have h2 : (lo + 64 * hi) / 2 ^ 6 = hi := by
    show (lo + 64 * hi) / 64 = hi
    omega
  rw [h1, h2]

/-- `Σ_{b < 64} [srcBit op dst = some b] · eq(ρ_j, b)` is the kernel's summand. -/
theorem sum_src (op dst : Nat) (hd : dst < 64) (g : Nat → F) :
    sumTo (fun b => if srcBit op dst = some b then g b else zero) 64 =
      match srcBit op dst with
      | some s => g s
      | none => zero := by
  cases h : srcBit op dst with
  | none => exact sumTo_eq_zero _ fun b _ => by simp
  | some s =>
    rw [sumTo_unique _ 64 s (srcBit_lt hd h) (fun b _ hb => by
      simp only [Option.some.injEq]; rw [ite_eq_right (Ne.symm hb)])]
    simp

/-- One entry's part of the double sum is its weight. -/
theorem entry_sum (sides r ρ : List F) (m n : Nat) (hr : r.length = 6 + m)
    (hρ : ρ.length = 6 + n) (e : Entry) (hrow : e.row < 2 ^ m) (hword : e.word < 2 ^ n) :
    sumTo (fun y => mul (eqVec r y) (sumTo (fun x => mul (eqVec ρ x) (e.cell sides y x))
      (2 ^ (6 + n)))) (2 ^ (6 + m)) =
      e.weight sides (r.take 6) (r.drop 6) (ρ.take 6) (ρ.drop 6) := by
  have hpow : ∀ k, 2 ^ (6 + k) = 64 * 2 ^ k := fun k => by rw [Nat.pow_add]
  have hr6 : 6 ≤ r.length := by omega
  have hρ6 : 6 ≤ ρ.length := by omega
  -- the inner sum at a fixed row `y = j + 64 i`
  have hin : ∀ j, j < 64 → ∀ i,
      sumTo (fun x => mul (eqVec ρ x) (e.cell sides (j + 64 * i) x)) (2 ^ (6 + n)) =
        if i = e.row then mul (eqVec (ρ.drop 6) e.word) (match srcBit e.op j with
          | some s => mul (eqVec (ρ.take 6) s) (sideW sides e.side)
          | none => zero) else zero := by
    intro j hj i
    have hy : (j + 64 * i) / 64 = i := by omega
    have hym : (j + 64 * i) % 64 = j := by omega
    rw [hpow n, sumTo_mul_split (fun x => mul (eqVec ρ x) (e.cell sides (j + 64 * i) x)) 64]
    by_cases hi : i = e.row
    · rw [ite_eq_left hi]
      rw [sumTo_unique _ _ e.word hword (fun w _ hw => sumTo_eq_zero _ fun b hb => by
        rw [Entry.cell, ite_eq_right (fun h => hw (by have := h.2.1; omega)), mul_zero])]
      rw [sumTo_congr _ (fun b hb => by
        rw [eqVec_split ρ b e.word hρ6 hb, Entry.cell, hy, hym,
          show (b + 64 * e.word) / 64 = e.word by omega,
          show (b + 64 * e.word) % 64 = b by omega])]
      have : ∀ b, mul (mul (eqVec (ρ.take 6) b) (eqVec (ρ.drop 6) e.word))
          (if i = e.row ∧ e.word = e.word ∧ srcBit e.op j = some b then sideW sides e.side
            else zero) =
          mul (eqVec (ρ.drop 6) e.word)
            (if srcBit e.op j = some b then mul (eqVec (ρ.take 6) b) (sideW sides e.side)
              else zero) := by
        intro b
        by_cases hb : srcBit e.op j = some b
        · rw [ite_eq_left ⟨hi, rfl, hb⟩, ite_eq_left hb]; field_alg
        · rw [ite_eq_right (fun h => hb h.2.2), ite_eq_right hb, mul_zero, mul_zero]
      rw [sumTo_congr _ (fun b _ => this b), sumTo_mul_left, sum_src e.op j hj]
    · rw [ite_eq_right hi]
      exact sumTo_eq_zero _ fun w _ => sumTo_eq_zero _ fun b _ => by
        rw [Entry.cell, ite_eq_right (fun h => hi (by have := h.1; omega)), mul_zero]
  rw [hpow m, sumTo_mul_split _ 64, sumTo_comm_local]
  rw [sumTo_congr _ (fun j hj => sumTo_congr _ (fun i _ => by
    rw [hin j hj i, eqVec_split r j i hr6 hj]))]
  rw [sumTo_congr _ (fun j _ => sumTo_unique _ _ e.row hrow (fun i _ hi => by
    rw [ite_eq_right hi, mul_zero]))]
  rw [sumTo_congr _ (fun j _ => by rw [ite_eq_left rfl])]
  unfold Entry.weight kernel
  rw [← sumTo_mul_left, ← sumTo_mul_left]
  apply sumTo_congr
  intro j _
  cases srcBit e.op j with
  | none => simp only [mul_zero]
  | some s => dsimp only; field_alg

/-- The double sum of an entry list's matrix is its weight. -/
theorem matrix_sum (sides r ρ : List F) (m n : Nat) (hr : r.length = 6 + m)
    (hρ : ρ.length = 6 + n) (es : List Entry) (hrow : ∀ e ∈ es, e.row < 2 ^ m)
    (hword : ∀ e ∈ es, e.word < 2 ^ n) :
    sumTo (fun y => mul (eqVec r y) (sumTo (fun x => mul (eqVec ρ x) (matrix es sides y x))
      (2 ^ (6 + n)))) (2 ^ (6 + m)) = weightOf es sides r ρ := by
  unfold matrix weightOf
  rw [sumTo_congr _ (fun y _ => by
    rw [sumTo_congr _ (fun x _ => (sumList_mul_left _ es _).symm), sumTo_sumList,
      ← sumList_mul_left])]
  rw [sumTo_sumList]
  apply sumList_map_congr
  intro e he
  exact entry_sum sides r ρ m n hr hρ e (hrow e he) (hword e he)

/-- **The step weight is the multilinear extension of the entries' sparse matrix**, in `r` and
then `ρ`. Who discharges the hypotheses: `h2` is the field (`GF(2^k)`); `hr`, `hρ` are the
lengths of the outer and inner points the coprocessor draws; `hrow`, `hword` are
`WordSys.entries_bounds` for a system's entries, or the committer's check for a committed
list. -/
theorem weightOf_eq_mle2 (h2 : Char2 F) (es : List Entry) (sides r ρ : List F) (m n : Nat)
    (hr : r.length = 6 + m) (hρ : ρ.length = 6 + n) (hrow : ∀ e ∈ es, e.row < 2 ^ m)
    (hword : ∀ e ∈ es, e.word < 2 ^ n) :
    weightOf es sides r ρ = mle (fun y => mle (matrix es sides y) ρ) r := by
  rw [← matrix_sum sides r ρ m n hr hρ es hrow hword,
    ← sum_eq_mul_eq_mle r (fun y => mle (matrix es sides y) ρ), hr]
  apply sumTo_congr
  intro y _
  rw [eqVec_eq_eqTab h2, ← sum_eq_mul_eq_mle ρ (matrix es sides y), hρ]
  congr 1
  exact sumTo_congr _ fun x _ => by rw [eqVec_eq_eqTab h2]

/-- **At a fixed outer point the step weight is a multilinear extension at `ρ`**: of the table
`x ↦ mle (matrix · x) r`, the column of the matrix at `r`. This is the value the inner
sum-check's final check multiplies the segment's value by. Hypotheses as in
`weightOf_eq_mle2`. -/
theorem weightOf_eq_mle (h2 : Char2 F) (es : List Entry) (sides r ρ : List F) (m n : Nat)
    (hr : r.length = 6 + m) (hρ : ρ.length = 6 + n) (hrow : ∀ e ∈ es, e.row < 2 ^ m)
    (hword : ∀ e ∈ es, e.word < 2 ^ n) :
    weightOf es sides r ρ = mle (fun x => mle (fun y => matrix es sides y x) r) ρ := by
  rw [← matrix_sum sides r ρ m n hr hρ es hrow hword,
    ← sum_eq_mul_eq_mle ρ (fun x => mle (fun y => matrix es sides y x) r), hρ]
  rw [sumTo_congr _ (fun y _ => (sumTo_mul_left _ _ _).symm), sumTo_comm_local]
  apply sumTo_congr
  intro x _
  rw [← sum_eq_mul_eq_mle r (fun y => matrix es sides y x), hr, ← sumTo_mul_left]
  apply sumTo_congr
  intro y _
  rw [eqVec_eq_eqTab h2, eqVec_eq_eqTab h2]
  field_alg

/-- One constant entry's part of the sum is its weight. -/
theorem const_sum (sides r : List F) (m : Nat) (hr : r.length = 6 + m) (c : ConstEntry)
    (hrow : c.row < 2 ^ m) :
    sumTo (fun y => mul (eqVec r y) (c.cell sides y)) (2 ^ (6 + m)) =
      c.weight sides (r.take 6) (r.drop 6) := by
  have hr6 : 6 ≤ r.length := by omega
  rw [show 2 ^ (6 + m) = 64 * 2 ^ m by rw [Nat.pow_add], sumTo_mul_split _ 64, sumTo_comm_local]
  rw [sumTo_congr _ (fun j _ => sumTo_unique _ _ c.row hrow (fun i _ hi => by
    rw [ConstEntry.cell, ite_eq_right (fun h => hi (by have := h.1; omega)), mul_zero]))]
  unfold ConstEntry.weight opBits
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro j hj
  rw [eqVec_split r j c.row hr6 hj, ConstEntry.cell, show (j + 64 * c.row) / 64 = c.row by omega,
    show (j + 64 * c.row) % 64 = j by omega]
  cases srcBit c.op j with
  | none => simp only [Bool.false_eq_true, and_false, ↓reduceIte, mul_zero]
  | some s =>
    dsimp only
    by_cases hb : c.value.testBit s
    · simp only [hb, and_self, ↓reduceIte]; field_alg
    · simp only [hb, Bool.false_eq_true, and_false, ↓reduceIte, mul_zero]

/-- **The constant offset is the multilinear extension of the entries' bit column.** Who
discharges the hypotheses: as in `weightOf_eq_mle2` (`WordSys.consts_bounds` for `hrow`). -/
theorem constOf_eq_mle (h2 : Char2 F) (cs : List ConstEntry) (sides r : List F) (m : Nat)
    (hr : r.length = 6 + m) (hrow : ∀ c ∈ cs, c.row < 2 ^ m) :
    constOf cs sides r = mle (column cs sides) r := by
  rw [← sum_eq_mul_eq_mle r (column cs sides), hr]
  unfold column constOf
  rw [sumTo_congr _ (fun y _ => by rw [← eqVec_eq_eqTab h2, ← sumList_mul_left]), sumTo_sumList]
  exact sumList_map_congr _ _ _ (fun c hc => (const_sum sides r m hr c (hrow c hc)).symm)

end Mle

/-! ## The entries of a word system are in range -/

section Bounds

theorem layoutFrom_mem : ∀ (its : List Item) (c : Nat) (P : Placed), P ∈ layoutFrom c its →
    ∃ it ∈ its, P.kind = it.kind ∧ P.tv = it.tv ∧ P.iv = it.iv ∧ c ≤ P.base ∧
      P.base + 2 ^ P.vars ≤ c + sizeSum its
  | [], _, _, h => by simp [layoutFrom] at h
  | it :: rest, c, P, h => by
    simp only [layoutFrom, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨it, List.mem_cons.mpr (Or.inl rfl), rfl, rfl, rfl, Nat.le_refl _, ?_⟩
      show c + 2 ^ (it.tv + it.iv) ≤ c + (2 ^ (it.tv + it.iv) + sizeSum rest)
      omega
    · obtain ⟨it', hit', h1, h2, h3, h4, h5⟩ := layoutFrom_mem rest (c + 2 ^ it.vars) P h
      refine ⟨it', List.mem_cons.mpr (Or.inr hit'), h1, h2, h3,
        Nat.le_trans (Nat.le_add_right c _) h4, ?_⟩
      simp only [sizeSum]
      rw [← Nat.add_assoc]; exact h5

/-- What an item of the plan says about the system. -/
theorem items_facts (S : WordSys) (it : Item) (h : it ∈ S.items) :
    (it.kind = .flat ∧ it.tv = ceilLog2 S.flat.length ∧ it.iv = 0) ∨
      ∃ b B, it.kind = .block b ∧ S.blocks[b]? = some B ∧ it.tv = ceilLog2 B.rows.length ∧
        it.iv = ceilLog2 B.count := by
  unfold WordSys.items at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · simp at h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp h
    split at hb
    · next B hB =>
      split at hb
      · cases hb
      · cases hb
        exact Or.inr ⟨b, B, rfl, hB, rfl, rfl⟩
    · cases hb

theorem pos_lt (t k a b : Nat) (ht : t < 2 ^ a) (hk : k < 2 ^ b) : t + 2 ^ a * k < 2 ^ (a + b) := by
  have : 2 ^ a * k + 2 ^ a ≤ 2 ^ a * 2 ^ b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  rw [Nat.pow_add]; omega

/-- Every row an item yields lies in the row space, for any reading of the rows that keeps the
position it is given. -/
theorem itemRows_pos {α : Type} (S : WordSys) (flatRow : Nat → Row → List α)
    (blockRow : Block → Nat → Nat → Row → List α) (rowOf : α → Nat)
    (hf : ∀ p R a, a ∈ flatRow p R → rowOf a = p)
    (hb : ∀ B k p R a, a ∈ blockRow B k p R → rowOf a = p)
    (P : Placed) (hP : P ∈ S.placed) (a : α) (ha : a ∈ S.itemRows flatRow blockRow P) :
    rowOf a < 2 ^ S.rowVars := by
  obtain ⟨it, hit, hk, htv, hiv, _, hend⟩ := layoutFrom_mem S.plan 0 P hP
  have hsize : sizeSum S.plan ≤ 2 ^ S.rowVars := le_pow_ceilLog2 _
  have hit' : it ∈ S.items := (List.mergeSort_perm _ _).mem_iff.mp hit
  have hv : P.vars = P.tv + P.iv := rfl
  unfold WordSys.itemRows at ha
  rcases items_facts S it hit' with ⟨hkf, htf, hif⟩ | ⟨b, B, hkb, hB, htb, hib⟩
  · rw [hkf] at hk
    rw [hk] at ha
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    rw [hf _ _ a ha]
    have hi : i < 2 ^ P.tv := by
      rw [htv, htf]; exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) (le_pow_ceilLog2 _)
    have : 2 ^ P.tv ≤ 2 ^ P.vars := Nat.pow_le_pow_right (by decide) (by rw [hv]; omega)
    omega
  · rw [hkb] at hk
    rw [hk] at ha
    obtain ⟨k, hk', ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
    rw [hb _ _ _ _ a ha]
    have hg : S.blocks.getD b default = B := by
      rw [List.getD_eq_getElem?_getD, hB]; rfl
    rw [hg] at hk' ht
    have hpos := pos_lt t k P.tv P.iv
      (by rw [htv, htb]; exact Nat.lt_of_lt_of_le (List.mem_range.mp ht) (le_pow_ceilLog2 _))
      (by rw [hiv, hib]; exact Nat.lt_of_lt_of_le (List.mem_range.mp hk') (le_pow_ceilLog2 _))
    rw [← hv] at hpos
    omega

theorem row_entries_row (p : Nat) (R : Row) (e : Entry) (h : e ∈ R.entries p) : e.row = p := by
  simp only [Row.entries, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, _, _, rfl⟩ := h; rfl

theorem block_entries_row (B : Block) (k p : Nat) (R : Row) (e : Entry)
    (h : e ∈ B.rowEntries k p R) : e.row = p := by
  simp only [Block.rowEntries, List.mem_flatMap] at h
  obtain ⟨s, _, t, _, h⟩ := h
  unfold Block.termEntries at h
  split at h
  · rw [List.mem_singleton] at h; subst h; rfl
  · cases h

theorem row_consts_row (p : Nat) (R : Row) (c : ConstEntry) (h : c ∈ R.consts p) : c.row = p := by
  simp only [Row.consts, Side.consts, List.mem_flatMap] at h
  obtain ⟨s, _, h⟩ := h
  split at h
  · cases h
  · rw [List.mem_singleton] at h; subst h; rfl

theorem block_consts_row (B : Block) (k p : Nat) (R : Row) (c : ConstEntry)
    (h : c ∈ B.rowConsts k p R) : c.row = p := by
  simp only [Block.rowConsts, List.mem_flatMap, List.mem_append] at h
  obtain ⟨s, _, h | ⟨t, _, h⟩⟩ := h
  · unfold Side.consts at h
    split at h
    · cases h
    · rw [List.mem_singleton] at h; subst h; rfl
  · unfold Block.termConsts at h
    split at h
    · rw [List.mem_singleton] at h; subst h; rfl
    · cases h

/-- Every entry's word is a word of the system, under `ok`. -/
theorem entries_word (S : WordSys) (hok : S.ok) (e : Entry) (h : e ∈ S.entries) :
    e.word < S.wordCount := by
  obtain ⟨P, hP, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨it, hit, hk, _, _, _, _⟩ := layoutFrom_mem S.plan 0 P hP
  have hit' : it ∈ S.items := (List.mergeSort_perm _ _).mem_iff.mp hit
  unfold WordSys.itemRows at ha
  rcases items_facts S it hit' with ⟨hkf, _, _⟩ | ⟨b, B, hkb, hB, _, _⟩
  · rw [hkf] at hk
    rw [hk] at ha
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    simp only [Row.entries, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨s, hs, t, ht, rfl⟩ := ha
    have hR : S.flat.getD i {} ∈ S.flat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.mp hi)]
      exact List.getElem_mem _
    exact hok.1 _ hR s (List.mem_range.mp hs) t ht
  · rw [hkb] at hk
    rw [hk] at ha
    obtain ⟨k, hk', ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp ha
    have hg : S.blocks.getD b default = B := by
      rw [List.getD_eq_getElem?_getD, hB]; rfl
    rw [hg] at hk' ha
    simp only [Block.rowEntries, List.mem_flatMap] at ha
    obtain ⟨_, _, t, _, ha⟩ := ha
    unfold Block.termEntries at ha
    split at ha
    · next off stride href =>
      rw [List.mem_singleton] at ha
      subst ha
      have hk' := List.mem_range.mp hk'
      rcases (hok.2 B (List.mem_of_getElem? hB)).2 with h0 | hrefs
      · omega
      · have hb := hrefs _ (List.mem_of_getElem? href)
        simp only [refBelow] at hb
        have : k * stride ≤ (B.count - 1) * stride := Nat.mul_le_mul_right _ (by omega)
        show off + k * stride < S.wordCount
        omega
    · cases ha

/-- **The entries of a system that `ok` admits lie in its row and word spaces.** -/
theorem WordSys.entries_bounds (S : WordSys) (hok : S.ok) :
    ∀ e ∈ S.entries, e.row < 2 ^ S.rowVars ∧ e.word < 2 ^ S.wordVars := by
  intro e he
  refine ⟨?_, Nat.lt_of_lt_of_le (entries_word S hok e he) (le_pow_ceilLog2 _)⟩
  obtain ⟨P, hP, ha⟩ := List.mem_flatMap.mp he
  exact itemRows_pos S _ _ Entry.row row_entries_row block_entries_row P hP e ha

/-- **The constant entries of any system lie in its row space.** -/
theorem WordSys.consts_bounds (S : WordSys) : ∀ c ∈ S.consts, c.row < 2 ^ S.rowVars := by
  intro c hc
  obtain ⟨P, hP, ha⟩ := List.mem_flatMap.mp hc
  exact itemRows_pos S _ _ ConstEntry.row row_consts_row block_consts_row P hP c ha

end Bounds

/-! ## A word system's weights -/

section System

variable {F : Type} [LawfulCommRing F]

/-- **A system's step weight is the multilinear extension of its entries' matrix.** Who
discharges the hypotheses: `h2` the field; `hok` the receiver's check of the system
(`WordSystem::validate`); `hr`, `hρ` the lengths of the points the coprocessor draws
(`6 + transparent_row_vars`, `6 + transparent_word_vars`). -/
theorem WordSys.weight_eq_mle2 (h2 : Char2 F) (S : WordSys) (hok : S.ok) (sides r ρ : List F)
    (hr : r.length = 6 + S.rowVars) (hρ : ρ.length = 6 + S.wordVars) :
    S.weight sides r ρ = mle (fun y => mle (matrix S.entries sides y) ρ) r :=
  weightOf_eq_mle2 h2 _ sides r ρ _ _ hr hρ (fun e he => (S.entries_bounds hok e he).1)
    (fun e he => (S.entries_bounds hok e he).2)

/-- At a fixed outer point. Hypotheses as in `WordSys.weight_eq_mle2`. -/
theorem WordSys.weight_eq_mle (h2 : Char2 F) (S : WordSys) (hok : S.ok) (sides r ρ : List F)
    (hr : r.length = 6 + S.rowVars) (hρ : ρ.length = 6 + S.wordVars) :
    S.weight sides r ρ = mle (fun x => mle (fun y => matrix S.entries sides y x) r) ρ :=
  weightOf_eq_mle h2 _ sides r ρ _ _ hr hρ (fun e he => (S.entries_bounds hok e he).1)
    (fun e he => (S.entries_bounds hok e he).2)

/-- **A system's constant offset is the multilinear extension of its constants' bit column**,
for every system. Who discharges the hypotheses: `h2` the field; `hr` the outer point's
length. -/
theorem WordSys.constSum_eq_mle (h2 : Char2 F) (S : WordSys) (sides r : List F)
    (hr : r.length = 6 + S.rowVars) :
    S.constSum sides r = mle (column S.consts sides) r :=
  constOf_eq_mle h2 _ sides r _ hr S.consts_bounds

/-- The step weight of a key's word rows: `Σ` over `Key.wordEntries`. -/
def _root_.Dsig.Compiler.SlabKey.Key.wordWeight (k : Dsig.Compiler.SlabKey.Key)
    (sides r ρ : List F) : F :=
  weightOf k.wordEntries sides r ρ

/-- The constant offset of a key's word rows: `Σ` over `Key.wordConsts`. -/
def _root_.Dsig.Compiler.SlabKey.Key.wordConst (k : Dsig.Compiler.SlabKey.Key)
    (sides r : List F) : F :=
  constOf k.wordConsts sides r

end System

/-! ## Examples -/

/-- A flat row and a block of three instances of two template rows (an `.affine 4 2` code and an
`.index` code). The block takes eight positions and is placed first; instance `k`, template row
`t` sits at `t + 2 k`, the flat row at `8`. -/
private def tiny : WordSys where
  wordCount := 10
  flat := [⟨⟨5, [(1, 0)]⟩, {}, ⟨0, [(2, 257)]⟩⟩]
  blocks := [⟨3, 7, [.affine 4 2, .index],
    [⟨⟨0, [(0, 0)]⟩, ⟨1, [(1, 5)]⟩, {}⟩, ⟨{}, {}, ⟨0, [(0, 2)]⟩⟩]⟩]

#guard decide tiny.ok
#guard tiny.rowVars = 4 ∧ tiny.wordVars = 4
#guard tiny.entries.map (fun e => (e.row, e.side, e.word, e.op)) =
  [(0, 0, 4, 0), (1, 2, 4, 2), (2, 0, 6, 0), (3, 2, 6, 2), (4, 0, 8, 0), (5, 2, 8, 2), (8, 0, 1, 0),
    (8, 2, 2, 257)]
#guard tiny.rows = [0, 1, 2, 3, 4, 5, 8]
#guard tiny.consts.map (fun c => (c.row, c.side, c.op, c.value)) =
  [(0, 1, 0, 1), (0, 1, 5, 7), (2, 1, 0, 1), (2, 1, 5, 8), (4, 1, 0, 1), (4, 1, 5, 9), (8, 0, 0, 5)]

/-- A mul row whose `lo` operand is a shifted word: it gets a projection word `3` and the row
`0 & 0 = (w0 << 3) ^ w3`; its bare-word operands get none. -/
private def mulCircuit : SlabCircuit where
  numWords := 3
  pubIoWords := []
  andRows := []
  mulRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.shift 0 (.sll 3), SlabLin.word 2⟩]

#guard mulCircuit.wordSys == { wordCount := 4, flat := [⟨{}, {}, ⟨0, [(0, 1 + 3 * 256), (3, 0)]⟩⟩] }

end Dsig.Verifier.WordRowsSpec
