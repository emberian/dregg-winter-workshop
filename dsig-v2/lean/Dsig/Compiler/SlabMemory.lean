import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.ArxRows
import Dsig.Piop.MemBatch

/-!
# `Dsig.Compiler.SlabMemory` — read/write memory as words of a circuit: a multiset call and rows

A circuit that reads and writes a memory at addresses it computes publishes its accesses as words:
per access an enable word, the key, a time, the value read and the value written. This module
says when such words are consistent memory (`MemLayout.Holds`: `Dsig.Piop.MemCheck.Valid` on
them) and gives the construction that makes them so (`MemLayout.holds_of_sat`):

* one **multiset call** (`msetCo`, tag `"multiset"`, proved by `dsig_slab::channel::ChannelCo`'s
  grand product): the enabled tuples its emit ports carry are, as a multiset, those its receive
  ports carry (`MsetSat`). It is one instance whose input ports are every port's enable word and
  tuple words in order (`msetBlock`; a `Family` of count one), so the circuit form's passes carry
  it unchanged;
* the order rows (`orderRows`), one of two forms per access. Alone (`acc`): two words of the
  checker, `src` and `gap`, and two AND rows (`gtRows src gap time`): `time + ~src = gap + 2^64`,
  that is `src + gap + 1 = time` with no wraparound, so `src < time`. In pairs (`pairs`), for
  times below `2 ^ 32`: the two accesses' times are the halves of one publisher word `t`, their
  `src` words the halves of one checker word `x`, and `pairRows t x c` (a carry row with the
  half-local shift `sll32 1` and a row asking each half's carry out to be one) gives `src < time`
  in each half (`pairRows_sound`, `pairRows_complete`). That is one word and one row per access.

A tuple field is a whole word or one 32-bit half of it (`Sel`), so a pair's times and `src`
words are fields of shared words; `dsig_slab::channel::ChannelPort` reads a field of fewer bits
the same way.

**Spans as batches** (`MemLayout.spans`, `fresh`; `MemBatch`). A span writes `n` cells at one
time; its tokens are BATCH PORTS of the same call (`MsetBatch`; the Rust memory is port Twist, `MemTwist`):
`n` rows, every one enabled, whose fields are a public key `base + (i <<< sl)`, a broadcast word
(the time, the earlier writer's time) or a run's words at an offset (the written words, the words
read), so no tuple is committed per cell. A span over cells written at one earlier time
(`SpanPorts`) emits `(key, wr, time)` and receives `(key, rd, src)` per row; a span over fresh
cells (`fresh`) only emits, its reads of zero at time `0` cancelling the cells' initial tokens
(`MemBatch.balanced_fresh`), so the fresh cells join the initial memory (`allInit`). One
`gtRows src gap time` per span orders all its rows.

The tokens are those of `MemCheck`: an initial entry emits `(key, value)` (its time word is
absent, so zero), an access emits `(key, wr, time)` and receives `(key, rd, src)`, a final entry
receives `(key, value, time)` with its own time word. Tuples are compared padded with zero
words to the width `kw + vw + 1` (`pad`), as `ChannelCo` compresses them.

**Who owns which words.** The publisher (a template instance, a lane, a state circuit) holds every
port word: for an access its enable, key, time, read and written words (a read-only access may
name its read words as its written words) and the two checker words `src` and `gap`, which the
witness generator fills (`MemCheck.srcOf`); for a final entry its time word (`MemCheck.lastOf`).
Access times are any words above zero, distinct per key (`2 * position + 1` in the EVM block,
`activation << 16 | position` in sBPF lanes).

`holds_of_sat` is unconditional on the words; `Holds` itself is the implication from distinct
initial keys, which the publisher of the initial entries discharges (a state circuit opening
each key once, a lane whose image words sit at distinct static keys).
-/

namespace Dsig.Compiler.SlabMemory

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabGadgets
open Dsig.Piop.MemCheck

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## The multiset call -/

/-- A list of words padded with zero words to width `W`. -/
def pad (W : Nat) (l : List Word) : List Word := l ++ List.replicate (W - l.length) 0#64

/-- The tuple an `(enable, words)` pair carries: its words padded to `W` when bit 0 of the
enable word is set, none otherwise. -/
def tupleOf (W : Nat) (p : Word × List Word) : Option (List Word) :=
  if p.1.getLsbD 0 then some (pad W p.2) else none

/-- Which bits of a word a tuple field carries: all 64, or one 32-bit half (`lo` bits `0 .. 31`,
`hi` bits `32 .. 63`), zero-extended. -/
inductive Sel where
  | full
  | lo
  | hi
  deriving DecidableEq, Repr

/-- The field's value. -/
def Sel.ap : Sel → Word → Word
  | .full, x => x
  | .lo, x => (ArxRows.lane32 false x).setWidth 64
  | .hi, x => (ArxRows.lane32 true x).setWidth 64

@[simp] theorem Sel.ap_full (x : Word) : Sel.full.ap x = x := rfl

def Sel.code : Sel → UInt8
  | .full => 0
  | .lo => 1
  | .hi => 2

/-- Fields that take every bit of their words. -/
def fulls (l : List Nat) : List (Nat × Sel) := l.map (·, Sel.full)

/-- A port of a multiset call: an enable word and its tuple's fields, each a word and the bits of
it the field takes. -/
structure MsetPort where
  en : Nat
  words : List (Nat × Sel)
  deriving DecidableEq, Repr

/-- The port's enable word and field values. -/
def MsetPort.val (w : Nat → Word) (p : MsetPort) : Word × List Word :=
  (w p.en, p.words.map fun f => f.2.ap (w f.1))

/-- The port's enable word and the whole words its fields sit in. -/
def MsetPort.raw (w : Nat → Word) (p : MsetPort) : Word × List Word := (w p.en, p.words.map fun f => w f.1)

/-- The port's field selectors. -/
def MsetPort.shape (p : MsetPort) : List Sel := p.words.map (·.2)

/-! ### Batch ports: rows whose fields are public keys, a broadcast word or a run's words -/

/-- A field of a batch port: at row `i` the public word
`base + (i <<< sl)` (mod `2 ^ 64`), the word `ix` on every row, or the word `start + i`. -/
inductive BField where
  | key (base : Word) (sl : Nat)
  | word (ix : Nat)
  | run (start : Nat)
  deriving DecidableEq, Repr

/-- Row `i`'s value of a field. -/
def BField.val (w : Nat → Word) (i : Nat) : BField → Word
  | .key base sl => base + BitVec.ofNat 64 (i <<< sl)
  | .word ix => w ix
  | .run start => w (start + i)

/-- What the coprocessor's parameters hold of a field: a key's base and shift, or its kind. -/
inductive BKind where
  | key (base : Word) (sl : Nat)
  | word
  | run
  deriving DecidableEq, Repr

def BField.kind : BField → BKind
  | .key base sl => .key base sl
  | .word _ => .word
  | .run _ => .run

/-- The input words of a field of an `n`-row batch: none for a key, the broadcast word, or the
run's `n` words. -/
def BField.ins (n : Nat) : BField → List Nat
  | .key _ _ => []
  | .word ix => [ix]
  | .run start => (List.range n).map (start + ·)

def BKind.len (n : Nat) : BKind → Nat
  | .key _ _ => 0
  | .word => 1
  | .run => n

/-- Row `i`'s value of a field of this kind, from the field's input words. -/
def BKind.row (i : Nat) : BKind → List Word → Word
  | .key base sl, _ => base + BitVec.ofNat 64 (i <<< sl)
  | .word, c => c.headD 0#64
  | .run, c => c.getD i 0#64

theorem BField.ins_length (n : Nat) : ∀ f : BField, (f.ins n).length = f.kind.len n
  | .key _ _ => rfl
  | .word _ => rfl
  | .run _ => by simp [BField.ins, BField.kind, BKind.len]

theorem BField.row_ins (w : Nat → Word) {n i : Nat} (hi : i < n) :
    ∀ f : BField, f.kind.row i ((f.ins n).map w) = f.val w i
  | .key _ _ => rfl
  | .word _ => rfl
  | .run s => by simp [BField.kind, BKind.row, BField.ins, BField.val, hi]

/-- A batch's input words split into its fields' input words. -/
def chunk (n : Nat) : List BKind → List Word → List (List Word) × List Word
  | [], l => ([], l)
  | k :: ks, l => ((l.take (k.len n)) :: (chunk n ks (l.drop (k.len n))).1, (chunk n ks (l.drop (k.len n))).2)

/-- A batch port's shape: its row count and its fields' kinds. -/
structure BShape where
  n : Nat
  kinds : List BKind
  deriving DecidableEq, Repr

/-- The rows of a batch of this shape read from input words, and the words left. -/
def BShape.rowsOf (s : BShape) (l : List Word) : List (List Word) × List Word :=
  ((List.range s.n).map fun i => List.zipWith (BKind.row i) s.kinds (chunk s.n s.kinds l).1,
    (chunk s.n s.kinds l).2)

def batchRows : List BShape → List Word → List (List Word) × List Word
  | [], l => ([], l)
  | s :: ss, l => ((s.rowsOf l).1 ++ (batchRows ss (s.rowsOf l).2).1, (batchRows ss (s.rowsOf l).2).2)

/-- A **batch port**: `n` rows, every one enabled, row `i`'s tuple the fields' values at `i`. -/
structure MsetBatch where
  n : Nat
  fields : List BField
  deriving DecidableEq, Repr

def MsetBatch.shape (b : MsetBatch) : BShape := ⟨b.n, b.fields.map BField.kind⟩

/-- The batch's input words: its fields' in order. -/
def MsetBatch.flat (b : MsetBatch) : List Nat := b.fields.flatMap (BField.ins b.n)

/-- The batch's tuples. -/
def MsetBatch.rows (w : Nat → Word) (b : MsetBatch) : List (List Word) :=
  (List.range b.n).map fun i => b.fields.map (BField.val w i)

theorem chunk_flat (n : Nat) (w : Nat → Word) : ∀ (fs : List BField) (rest : List Word),
    chunk n (fs.map BField.kind) ((fs.flatMap (BField.ins n)).map w ++ rest) =
      (fs.map fun f => (f.ins n).map w, rest)
  | [], rest => rfl
  | f :: fs, rest => by
    have hl : ((f.ins n).map w).length = f.kind.len n := by simp [BField.ins_length]
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.append_assoc, chunk, ← hl,
      List.drop_left, List.take_left, chunk_flat n w fs rest]

theorem zipWith_map_map {α β γ δ : Type} (g : β → γ → δ) (a : α → β) (b : α → γ) :
    ∀ l : List α, List.zipWith g (l.map a) (l.map b) = l.map fun x => g (a x) (b x)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_map g a b l]

theorem MsetBatch.rowsOf_flat (w : Nat → Word) (b : MsetBatch) (rest : List Word) :
    b.shape.rowsOf (b.flat.map w ++ rest) = (b.rows w, rest) := by
  simp only [BShape.rowsOf, MsetBatch.shape, MsetBatch.flat, chunk_flat, zipWith_map_map, MsetBatch.rows]
  refine Prod.ext (List.map_congr_left fun i hi => List.map_congr_left fun f _ => ?_) rfl
  exact BField.row_ins w (List.mem_range.1 hi) f

theorem batchRows_flat (w : Nat → Word) : ∀ (bs : List MsetBatch) (rest : List Word),
    batchRows (bs.map MsetBatch.shape) ((bs.flatMap MsetBatch.flat).map w ++ rest) =
      (bs.flatMap (·.rows w), rest)
  | [], rest => rfl
  | b :: bs, rest => by
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.append_assoc, batchRows,
      b.rowsOf_flat, batchRows_flat w bs rest]

/-- **The multiset relation on a circuit's words**: the enabled tuples of the emit ports and the
emit batches' rows are, padded, a permutation of those of the receive ports and batches. -/
def MsetSat (W : Nat) (emit recv : List MsetPort) (be br : List MsetBatch) (w : Nat → Word) : Prop :=
  List.Perm ((emit.map (·.val w)).filterMap (tupleOf W) ++ (be.flatMap (·.rows w)).map (pad W))
    ((recv.map (·.val w)).filterMap (tupleOf W) ++ (br.flatMap (·.rows w)).map (pad W))

/-- Split a flat list of words into `(enable, words)` pairs of the given tuple lengths. -/
def split : List Nat → List Word → List (Word × List Word) × List Word
  | [], l => ([], l)
  | n :: ns, l =>
    let e := l.headD 0#64
    let rest := l.drop 1
    let (ps, tail) := split ns (rest.drop n)
    ((e, rest.take n) :: ps, tail)

/-- Each port's fields read from its whole words by its selectors. -/
def applySels : List (List Sel) → List (Word × List Word) → List (Word × List Word)
  | s :: ss, p :: ps => (p.1, List.zipWith Sel.ap s p.2) :: applySels ss ps
  | _, _ => []

theorem zipWith_sels (w : Nat → Word) : ∀ l : List (Nat × Sel),
    List.zipWith Sel.ap (l.map (·.2)) (l.map fun f => w f.1) = l.map fun f => f.2.ap (w f.1)
  | [] => rfl
  | f :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_sels w l]

theorem applySels_raw (w : Nat → Word) : ∀ ps : List MsetPort,
    applySels (ps.map (·.shape)) (ps.map (·.raw w)) = ps.map (·.val w)
  | [] => rfl
  | p :: ps => by
    have ih := applySels_raw w ps
    simp only [List.map_cons, applySels, MsetPort.raw, MsetPort.shape, MsetPort.val, zipWith_sels] at ih ⊢
    rw [ih]

/-- The flat port words of a list of ports: each enable word, then the words of its fields. -/
def flatWords (ps : List MsetPort) : List Nat := ps.flatMap fun p => p.en :: p.words.map (·.1)

theorem split_flat (w : Nat → Word) : ∀ (ps : List MsetPort) (rest : List Word),
    split (ps.map (·.words.length)) ((flatWords ps).map w ++ rest) = (ps.map (·.raw w), rest)
  | [], rest => rfl
  | p :: ps, rest => by
    have ih := split_flat w ps rest
    simp only [flatWords, List.flatMap_cons, List.map_append, List.map_cons, List.cons_append,
      List.append_assoc] at ih ⊢
    simp only [split, List.headD_cons, List.drop_one, List.tail_cons]
    rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
      ih, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    simp [MsetPort.raw]

/-- Little-endian `u32` bytes. -/
def u32le (n : Nat) : List UInt8 :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

/-- A port's shape as bytes: its field count, then each field's selector. -/
def shapeBytes (s : List Sel) : List UInt8 := u32le s.length ++ s.map Sel.code

/-- Little-endian `u64` bytes of a word. -/
def u64le (x : Word) : List UInt8 := (List.range 8).map fun j => (x.toNat >>> (8 * j)).toUInt8

def BKind.bytes : BKind → List UInt8
  | .key base sl => 0 :: u64le base ++ [sl.toUInt8]
  | .word => [1]
  | .run => [2]

/-- A batch shape as bytes: rows, field count, each field's kind (a key with its base and shift). -/
def BShape.bytes (s : BShape) : List UInt8 := u32le s.n ++ u32le s.kinds.length ++ s.kinds.flatMap BKind.bytes

/-- A batch shape's input word count. -/
def BShape.ins (s : BShape) : Nat := (s.kinds.map (BKind.len s.n)).sum

/-- **The multiset coprocessor.** Parameters: the width `W`, the emit ports' shapes (field
count and selectors), the receive ports' shapes, the emit batches' shapes, the receive batches'
shapes. One instance's input words are `flatWords emit ++ flatWords recv` and then each batch's
`flat` words; it has no outputs. -/
def msetCo (W : Nat) (emitSh recvSh : List (List Sel)) (bEmit bRecv : List BShape) : Coprocessor where
  tag := "multiset"
  params := u32le W ++ u32le emitSh.length ++ emitSh.flatMap shapeBytes ++ u32le recvSh.length ++
    recvSh.flatMap shapeBytes ++ u32le bEmit.length ++ bEmit.flatMap BShape.bytes ++
    u32le bRecv.length ++ bRecv.flatMap BShape.bytes
  ins := (emitSh.map (·.length + 1)).sum + (recvSh.map (·.length + 1)).sum +
    (bEmit.map BShape.ins).sum + (bRecv.map BShape.ins).sum
  outs := 0
  Rel := fun ins _ =>
    let e := split (emitSh.map (·.length)) ins
    let r := split (recvSh.map (·.length)) e.2
    let be := batchRows bEmit r.2
    List.Perm ((applySels emitSh e.1).filterMap (tupleOf W) ++ be.1.map (pad W))
      ((applySels recvSh r.1).filterMap (tupleOf W) ++ (batchRows bRecv be.2).1.map (pad W))

/-- A multiset call as a call block: one instance on the ports' and batches' words. -/
def msetBlock (W : Nat) (emit recv : List MsetPort) (be br : List MsetBatch) : CallBlock :=
  ⟨msetCo W (emit.map (·.shape)) (recv.map (·.shape)) (be.map (·.shape)) (br.map (·.shape)),
    [Family.one (flatWords emit ++ flatWords recv ++ be.flatMap (·.flat) ++ br.flatMap (·.flat)) []]⟩

theorem shape_lengths (ps : List MsetPort) : (ps.map (·.shape)).map (·.length) = ps.map (·.words.length) := by
  simp [MsetPort.shape, Function.comp_def]

/-- **The call block means the multiset relation.** -/
theorem msetBlock_sat (W : Nat) (emit recv : List MsetPort) (be br : List MsetBatch) (w : Nat → Word) :
    (msetBlock W emit recv be br).Sat w ↔ MsetSat W emit recv be br w := by
  unfold CallBlock.Sat msetBlock
  simp only [List.mem_singleton, forall_eq]
  have key : (msetCo W (emit.map (·.shape)) (recv.map (·.shape)) (be.map (·.shape)) (br.map (·.shape))).Rel
      ((flatWords emit ++ flatWords recv ++ be.flatMap (·.flat) ++ br.flatMap (·.flat)).map w) [] ↔
        MsetSat W emit recv be br w := by
    simp only [msetCo, List.map_append, List.append_assoc]
    rw [shape_lengths, split_flat w emit, shape_lengths, split_flat w recv, batchRows_flat w be,
      ← List.append_nil ((br.flatMap (·.flat)).map w), batchRows_flat w br, applySels_raw, applySels_raw]
    rfl
  constructor
  · intro h
    have := h 0 (by simp [Family.one])
    rw [Family.one_inWords, Family.one_outWords] at this
    exact key.1 this
  · intro h r hr
    have hr0 : r = 0 := by simpa [Family.one] using hr
    subst hr0
    rw [Family.one_inWords, Family.one_outWords]
    exact key.2 h

/-! ## `a < b`: the order rows of an access (`src < time`) and of sorted keys -/

/-- The carry out of bit `63` is one. -/
def topOneEq (x y s : BitVec 64) : Prop :=
  ((y >>> 63 ^^^ s >>> 63) &&& (x >>> 63 ^^^ s >>> 63)) ^^^
    (((x >>> 63 ^^^ y >>> 63) ^^^ s >>> 63) ^^^ 1#64) = 0#64

theorem add_overflow_sound {x y s : BitVec 64} (h1 : carryEq x y s) (h2 : topOneEq x y s) :
    x.toNat + y.toNat = s.toNat + 2 ^ 64 := by
  have hs := carryEq_sum h1
  have hc63 := carryEq_carry h1 63 (by decide)
  have hc64 : BitVec.carry (63 + 1) x y false = true := by
    unfold topOneEq at h2
    have hb := congrArg (fun v => v.getLsbD 0) h2
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero] at hb
    rw [BitVec.carry_succ, ← hc63]
    revert hb
    cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases s.getLsbD 63 <;> decide
  have hge : x.toNat + y.toNat ≥ 2 ^ 64 := by
    have hn : (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) := of_decide_eq_true hc64
    have hx := x.isLt
    have hy := y.isLt
    simp only [Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hn
    exact hn
  have hx := x.isLt
  have hy := y.isLt
  rw [hs, BitVec.toNat_add]
  have : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  omega

theorem add_overflow_complete {x y s : BitVec 64} (h : x.toNat + y.toNat = s.toNat + 2 ^ 64) :
    carryEq x y s ∧ topOneEq x y s := by
  have hs : s = x + y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have := s.isLt
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt this]
  subst hs
  have hc64 : BitVec.carry (63 + 1) x y false = true := by
    show decide (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) = true
    apply decide_eq_true
    have hx := x.isLt
    have hy := y.isLt
    simp only [Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    omega
  constructor
  · unfold carryEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero]
      rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero]
      cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
    | succ i =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi,
        BitVec.getLsbD_zero]
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add (by omega : i < 64), BitVec.carry_succ]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;>
        cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> rfl
  · unfold topOneEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero]
      rw [BitVec.carry_succ] at hc64
      rw [BitVec.getLsbD_add (by decide)]
      revert hc64
      cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> decide
    | succ i =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, BitVec.getLsbD_zero]
      simp [BitVec.getLsbD_one]

theorem not_shl1 (x : BitVec 64) : (~~~x) <<< 1 = ~~~(x <<< 1) ^^^ 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero => simp
  | succ i => simp [hi]
theorem not_shr63 (x : BitVec 64) : (~~~x) >>> 63 = (x >>> 63) ^^^ 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero => simp
  | succ i =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not]
    simp [BitVec.getLsbD_one]
    exact ⟨by omega, BitVec.getLsbD_of_ge _ _ (by omega)⟩

/-- Carry-chain row of `w b + ~~~(w a) = w d + 2 ^ 64`. -/
def gtCarryRow (a d b : Nat) : SlabAndRow :=
  ⟨(((sl1 a).not).xor (SlabLin.const 1#64)).xor (sl1 d), (sl1 b).xor (sl1 d),
    (((sl1 b).xor (((sl1 a).not).xor (SlabLin.const 1#64))).xor (sl1 d)).xor
      (((SlabLin.word b).xor (SlabLin.word a).not).xor (SlabLin.word d))⟩

/-- Carry-out-one row of the same sum. -/
def gtTopRow (a d b : Nat) : SlabAndRow :=
  ⟨((sr63 a).xor (SlabLin.const 1#64)).xor (sr63 d), (sr63 b).xor (sr63 d),
    (((sr63 b).xor ((sr63 a).xor (SlabLin.const 1#64))).xor (sr63 d)).xor (SlabLin.const 1#64)⟩

/-- **Two rows for `w a < w b`**, with `w d = w b - w a - 1`. -/
def gtRows (a d b : Nat) : List SlabAndRow := [gtCarryRow a d b, gtTopRow a d b]

theorem gtCarryRow_sat_iff (w : Nat → Word) (a d b : Nat) :
    (gtCarryRow a d b).Sat w ↔ carryEq (w b) (~~~(w a)) (w d) := by
  simp only [SlabAndRow.Sat, gtCarryRow, eval_xor, eval_not, eval_word, eval_sl1, eval_const, carryEq,
    not_shl1]

theorem gtTopRow_sat_iff (w : Nat → Word) (a d b : Nat) :
    (gtTopRow a d b).Sat w ↔ topOneEq (w b) (~~~(w a)) (w d) := by
  simp only [SlabAndRow.Sat, gtTopRow, eval_xor, eval_sr63, eval_const, topOneEq, not_shr63]

theorem gtRows_sound {w : Nat → Word} {a d b : Nat} (h : ∀ r ∈ gtRows a d b, r.Sat w) :
    (w a).toNat < (w b).toNat := by
  have hc := (gtCarryRow_sat_iff w a d b).1 (h _ (by simp [gtRows]))
  have ht := (gtTopRow_sat_iff w a d b).1 (h _ (by simp [gtRows]))
  have := add_overflow_sound hc ht
  rw [BitVec.toNat_not] at this
  have := (w a).isLt
  omega

theorem gtRows_complete {w : Nat → Word} {a d b : Nat}
    (h : (w a).toNat + (w d).toNat + 1 = (w b).toNat) : ∀ r ∈ gtRows a d b, r.Sat w := by
  have ha := (w a).isLt
  obtain ⟨hc, ht⟩ := add_overflow_complete (x := w b) (y := ~~~(w a)) (s := w d)
    (by rw [BitVec.toNat_not]; omega)
  intro r hr
  simp only [gtRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (gtCarryRow_sat_iff w a d b).2 hc
  · exact (gtTopRow_sat_iff w a d b).2 ht

/-- Consecutive key words strictly increasing: `gtRows ks[i] ds[i] ks[i+1]`. -/
def sortedRows : List Nat → List Nat → List SlabAndRow
  | k :: k' :: ks, d :: ds => gtRows k d k' ++ sortedRows (k' :: ks) ds
  | _, _ => []

/-- **Sorted rows make the key words strictly increasing**, given a gap word per neighbour pair. -/
theorem sorted_of_rows (w : Nat → Word) : ∀ (ks ds : List Nat), ks.length ≤ ds.length + 1 →
    (∀ r ∈ sortedRows ks ds, r.Sat w) → (ks.map fun k => (w k).toNat).Pairwise (· < ·)
  | [], _, _, _ => List.Pairwise.nil
  | [k], _, _, _ => List.pairwise_singleton _ _
  | k :: k' :: ks, [], hl, _ => by simp at hl
  | k :: k' :: ks, d :: ds, hl, h => by
    have h1 : (w k).toNat < (w k').toNat :=
      gtRows_sound fun r hr => h r (List.mem_append.2 (.inl hr))
    have ih := sorted_of_rows w (k' :: ks) ds (by simp at hl ⊢; omega)
      fun r hr => h r (List.mem_append.2 (.inr hr))
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact Nat.lt_trans h1 ((List.pairwise_cons.1 (by simpa using ih)).1 x hx)

/-- A field of a key word: `(w k >>> sh) &&& mask = c`. -/
def fieldRow (k : Nat) (sh : UInt8) (mask c : Word) : SlabAndRow :=
  ⟨SlabLin.shift k (.srl sh), SlabLin.const mask, SlabLin.const c⟩

theorem fieldRow_sat_iff (w : Nat → Word) (k : Nat) (sh : UInt8) (hs : sh.toNat < 64) (mask c : Word) :
    (fieldRow k sh mask c).Sat w ↔ (w k >>> sh.toNat) &&& mask = c := by
  simp only [SlabAndRow.Sat, fieldRow, eval_shift, eval_srl _ _ hs, eval_const]
  constructor
  · intro h; rw [← BitVec.xor_eq_zero_iff]; exact h
  · intro h; rw [h, BitVec.xor_self]

/-! ## Two order checks in two rows: 32-bit halves

Times below `2 ^ 32` let two accesses share their checker words: the word `x` holds both `src`
words (one per 32-bit half) and `c` the carry word of both comparisons. One carry row adds
`t + ~x` in each half separately (`sll32 1`: no carry crosses bit 32) and one row asks the carry
out of each half to be one, which is `x < t` in each half. Per access that is one checker word
and one row, where `gtRows` takes two of each. -/

open ArxRows in
/-- The carry row and the top row of two 32-bit comparisons `x < t`, one per half, with carry
word `c`. -/
def pairRows (t x c : Nat) : List SlabAndRow :=
  [⟨(SlabLin.word t).xor (carryLin lanes32 c), (SlabLin.word x).not.xor (carryLin lanes32 c),
      (SlabLin.word c).xor (carryLin lanes32 c)⟩,
   ⟨SlabLin.zero, SlabLin.zero,
      (SlabLin.shift c (lanes32.shOp (.shr 31))).xor (SlabLin.const (lanes32.pack 1#32))⟩]

theorem lane32_not (ℓ : Bool) (x : Word) : ArxRows.lane32 ℓ (~~~x) = ~~~(ArxRows.lane32 ℓ x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ArxRows.lane32_bit _ _ _ hi, BitVec.getLsbD_not, BitVec.getLsbD_not, ArxRows.lane32_bit _ _ _ hi]
  cases ℓ <;> simp [hi, show i < 64 by omega, show 32 + i < 64 by omega]

theorem lane_not_eval (ℓ : Bool) (w : Nat → Word) (x : SlabLin) :
    ArxRows.lanes32.lane ℓ (x.not.eval w) = ~~~(ArxRows.lanes32.lane ℓ (x.eval w)) := by
  rw [eval_not]
  exact lane32_not ℓ _

/-- **The pair rows give `x < t` in each half.** -/
theorem pairRows_sound {w : Nat → Word} {t x c : Nat} (h : ∀ r ∈ pairRows t x c, r.Sat w) (ℓ : Bool) :
    (ArxRows.lane32 ℓ (w x)).toNat < (ArxRows.lane32 ℓ (w t)).toNat := by
  have h1 := ArxRows.rowL_of_sat ArxRows.lanes32 ℓ w _ (h _ (List.mem_cons_self ..))
  rw [ArxRows.addRow_iff] at h1
  rw [eval_word, lane_not_eval, eval_word] at h1
  have h2 := ArxRows.rowL_of_sat ArxRows.lanes32 ℓ w _
    (h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  rw [ArxRows.rowL_eq_iff, ArxRows.lane_shift_eval _ _ _ _ _ (by decide), eval_const,
    ArxRows.Lanes.lane_pack] at h2
  have hb := Arx.carryOk_bits h1 31 (by decide)
  have htop : (ArxRows.lanes32.lane ℓ (w c)).getLsbD 31 = true := by
    have := congrArg (fun v => BitVec.getLsbD v 0) h2
    simpa [Arx.Sh.eval] using this
  rw [htop] at hb
  have hc : (ArxRows.lane32 ℓ (w t)).toNat % 2 ^ 32 + (~~~(ArxRows.lane32 ℓ (w x))).toNat % 2 ^ 32 +
      false.toNat ≥ 2 ^ 32 := of_decide_eq_true hb.symm
  rw [BitVec.toNat_not] at hc
  have := (ArxRows.lane32 ℓ (w x)).isLt
  have := (ArxRows.lane32 ℓ (w t)).isLt
  simp only [Bool.toNat_false, Nat.add_zero] at hc
  rw [Nat.mod_eq_of_lt (by assumption), Nat.mod_eq_of_lt (by omega)] at hc
  change (ArxRows.lane32 ℓ (w x)).toNat < (ArxRows.lane32 ℓ (w t)).toNat
  omega

/-- The honest carry word of a pair: per half, the carries of `t + ~x`. -/
def pairCarry (tw xw : Word) : Word :=
  ArxRows.lanes32.join fun ℓ => Arx.carries (ArxRows.lane32 ℓ tw) (~~~(ArxRows.lane32 ℓ xw))

/-- **The pair rows are complete**: with `x < t` in each half and the honest carry word, both
rows hold. -/
theorem pairRows_complete {w : Nat → Word} {t x c : Nat}
    (hlt : ∀ ℓ, (ArxRows.lane32 ℓ (w x)).toNat < (ArxRows.lane32 ℓ (w t)).toNat)
    (hc : w c = pairCarry (w t) (w x)) : ∀ r ∈ pairRows t x c, r.Sat w := by
  have hl : ∀ ℓ, ArxRows.lanes32.lane ℓ (w c) =
      Arx.carries (ArxRows.lane32 ℓ (w t)) (~~~(ArxRows.lane32 ℓ (w x))) := fun ℓ => by
    rw [hc]; unfold pairCarry; rw [ArxRows.lanes32.lane_join ℓ]
  intro r hr
  simp only [pairRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ArxRows.sat_of_rowL ArxRows.lanes32 w _ fun ℓ => ?_
    rw [ArxRows.addRow_iff, eval_word, lane_not_eval, eval_word, hl]
    exact Arx.carries_ok _ _
  · refine ArxRows.sat_of_rowL ArxRows.lanes32 w _ fun ℓ => ?_
    rw [ArxRows.rowL_eq_iff, ArxRows.lane_shift_eval _ _ _ _ _ (by decide), eval_const,
      ArxRows.Lanes.lane_pack, hl]
    have hx := (ArxRows.lane32 ℓ (w x)).isLt
    have ht := hlt ℓ
    have hcar : BitVec.carry 32 (ArxRows.lane32 ℓ (w t)) (~~~(ArxRows.lane32 ℓ (w x))) false = true := by
      apply decide_eq_true
      rw [BitVec.toNat_not]
      have := (ArxRows.lane32 ℓ (w t)).isLt
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
      simp only [Bool.toNat_false, Nat.add_zero]
      omega
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Arx.Sh.eval, BitVec.getLsbD_ushiftRight]
    cases i with
    | zero => rw [Arx.carries_bit _ _ 31 (by decide)]; simp [hcar]
    | succ i =>
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [BitVec.getLsbD_one]

/-! ## A memory in a circuit's words -/

/-- An initial entry's words. -/
structure EntryPorts where
  en : Nat
  key : List Nat
  val : List Nat
  deriving DecidableEq, Repr

/-- An access's words: the publisher's (`en`, `key`, `time`, `rd`, `wr`) and the checker's
(`src`, `gap`), ordered by `gtRows src gap time`. -/
structure AccPorts where
  en : Nat
  key : List Nat
  time : Nat
  rd : List Nat
  wr : List Nat
  src : Nat
  gap : Nat
  deriving DecidableEq, Repr

/-- The publisher's words of an access other than its time. -/
structure AccCore where
  en : Nat
  key : List Nat
  rd : List Nat
  wr : List Nat
  deriving DecidableEq, Repr

/-- **Two accesses ordered by `pairRows t x c`**: `a`'s time is bits `0 .. 31` of the word `t`
and its `src` bits `0 .. 31` of `x`, `b`'s the bits `32 .. 63`; `c` is the checker's carry word.
`t` is the publisher's word of the two times (both below `2 ^ 32`); `x` and `c` are the
checker's. -/
structure PairPorts where
  a : AccCore
  b : AccCore
  t : Nat
  x : Nat
  c : Nat
  deriving DecidableEq, Repr

/-- A final entry's words, with the time of the write it holds (a checker word). -/
structure FinPorts where
  en : Nat
  key : List Nat
  val : List Nat
  time : Nat
  deriving DecidableEq, Repr

/-- **A span's write side**: `n` accesses at one time, row `i` of key fields `key` and written
fields `wr` (batch fields: a public key `base + 8 i`, a broadcast word, a run's words), at the
publisher's time word `time`, ordered by `gtRows src gap time` on the words `src` and `gap`. -/
structure SpanW where
  n : Nat
  key : List BField
  time : Nat
  wr : List BField
  src : Nat
  gap : Nat
  deriving DecidableEq, Repr

/-- **A span over cells written at one earlier time**: its write side, and row `i`'s read fields
`rd`, written at the time in the word `src` (the earlier span's own time word, or a checker word).
Its order check is the write side's, one per span. -/
structure SpanPorts where
  span : SpanW
  rd : List BField
  deriving DecidableEq, Repr

/-- A memory of `kw`-word keys and `vw`-word values in a circuit's words: accesses ordered one
by one (`acc`), accesses ordered two at a time (`pairs`), spans over cells written at one earlier
time (`spans`), and spans over fresh cells (`fresh`: cells first written by the span, which read
zero at time `0`; neither their initial tokens nor their reads are in the call, `MemBatch.
balanced_fresh`). -/
structure MemLayout where
  kw : Nat
  vw : Nat
  init : List EntryPorts
  acc : List AccPorts
  pairs : List PairPorts
  fin : List FinPorts
  spans : List SpanPorts := []
  fresh : List SpanW := []
  deriving DecidableEq, Repr

/-- A span's emitted batch: row `i` is `key ++ wr ++ [time]`. -/
def SpanW.emit (s : SpanW) : MsetBatch := ⟨s.n, s.key ++ s.wr ++ [.word s.time]⟩

/-- A span's received batch: row `i` is `key ++ rd ++ [src]`. -/
def SpanPorts.recv (p : SpanPorts) : MsetBatch := ⟨p.span.n, p.span.key ++ p.rd ++ [.word p.span.src]⟩

/-- A span's accesses as a `MemBatch.Batch`: row `i` of key `key` at `i`, written `wr` at `i`,
at the time word's value, reading `rd i` written at `src`. -/
def SpanW.batch (w : Nat → Word) (s : SpanW) (src : Nat) (rd : Nat → List Word) :
    Dsig.Piop.MemBatch.Batch (List Word) (List Word) :=
  ⟨s.n, fun i => s.key.map (BField.val w i), (w s.time).toNat, fun _ => src, rd,
    fun i => s.wr.map (BField.val w i)⟩

/-- A span over earlier cells as a batch: it read its `rd` fields written at the word `src`. -/
def SpanPorts.batch (w : Nat → Word) (p : SpanPorts) : Dsig.Piop.MemBatch.Batch (List Word) (List Word) :=
  p.span.batch w (w p.span.src).toNat fun i => p.rd.map (BField.val w i)

/-- An access as fields: its words, and its time and `src` fields. -/
structure AccF where
  core : AccCore
  time : Nat × Sel
  src : Nat × Sel

def AccPorts.toF (a : AccPorts) : AccF := ⟨⟨a.en, a.key, a.rd, a.wr⟩, (a.time, .full), (a.src, .full)⟩

def PairPorts.accs (p : PairPorts) : List AccF :=
  [⟨p.a, (p.t, .lo), (p.x, .lo)⟩, ⟨p.b, (p.t, .hi), (p.x, .hi)⟩]

/-- A field's value. -/
def fval (w : Nat → Word) (f : Nat × Sel) : Word := f.2.ap (w f.1)

theorem fulls_val (w : Nat → Word) (l : List Nat) : (fulls l).map (fun f => f.2.ap (w f.1)) = l.map w := by
  simp [fulls, Function.comp_def]

theorem sel_half_toNat (ℓ : Bool) (x : Word) :
    ((ArxRows.lane32 ℓ x).setWidth 64).toNat = (ArxRows.lane32 ℓ x).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := (ArxRows.lane32 ℓ x).isLt
  omega

namespace MemLayout

variable (L : MemLayout)

/-- Every access as fields. -/
def accs : List AccF := L.acc.map AccPorts.toF ++ L.pairs.flatMap PairPorts.accs

/-- Every span's write side. -/
def writes : List SpanW := L.spans.map (·.span) ++ L.fresh

/-- Every key, value and time list has the layout's widths. -/
def WF : Prop :=
  (∀ e ∈ L.init, e.key.length = L.kw ∧ e.val.length = L.vw) ∧
  (∀ a ∈ L.accs, a.core.key.length = L.kw ∧ a.core.rd.length = L.vw ∧ a.core.wr.length = L.vw) ∧
  (∀ f ∈ L.fin, f.key.length = L.kw ∧ f.val.length = L.vw) ∧
  (∀ s ∈ L.writes, s.key.length = L.kw ∧ s.wr.length = L.vw) ∧
  (∀ p ∈ L.spans, p.rd.length = L.vw)

/-- The tuple width. -/
def width : Nat := L.kw + L.vw + 1

def emitPorts : List MsetPort :=
  L.init.map (fun e => ⟨e.en, fulls (e.key ++ e.val)⟩) ++
    L.accs.map (fun a => ⟨a.core.en, fulls (a.core.key ++ a.core.wr) ++ [a.time]⟩)

def recvPorts : List MsetPort :=
  L.accs.map (fun a => ⟨a.core.en, fulls (a.core.key ++ a.core.rd) ++ [a.src]⟩) ++
    L.fin.map (fun f => ⟨f.en, fulls (f.key ++ f.val ++ [f.time])⟩)

def emitBatches : List MsetBatch := L.writes.map SpanW.emit

def recvBatches : List MsetBatch := L.spans.map SpanPorts.recv

/-- The multiset call of the memory. -/
def call : CallBlock := msetBlock L.width L.emitPorts L.recvPorts L.emitBatches L.recvBatches

/-- The order rows: two per access ordered alone, two per pair, two per span. -/
def orderRows : List SlabAndRow :=
  L.acc.flatMap (fun a => gtRows a.src a.gap a.time) ++ L.pairs.flatMap (fun p => pairRows p.t p.x p.c) ++
    L.writes.flatMap fun s => gtRows s.src s.gap s.time

def on (w : Nat → Word) (en : Nat) : Bool := (w en).getLsbD 0

/-- The enabled initial entries, as values. -/
def initEntries (w : Nat → Word) : List (List Word × List Word) :=
  (L.init.filter fun e => on w e.en).map fun e => (e.key.map w, e.val.map w)

/-- The enabled accesses, as values. -/
def records (w : Nat → Word) : List (Access (List Word) (List Word)) :=
  (L.accs.filter fun a => on w a.core.en).map fun a =>
    ⟨a.core.key.map w, (fval w a.time).toNat, (fval w a.src).toNat, a.core.rd.map w, a.core.wr.map w⟩

/-- The enabled final entries with their time words. -/
def finTokens (w : Nat → Word) : List (List Word × List Word × Nat) :=
  (L.fin.filter fun f => on w f.en).map fun f => (f.key.map w, f.val.map w, (w f.time).toNat)

/-- The value of a fresh cell: `vw` zero words. -/
def zeroVal : List Word := List.replicate L.vw 0#64

/-- A span over fresh cells as a batch: it read zero written at time `0`. -/
def freshBatch (w : Nat → Word) (s : SpanW) : Dsig.Piop.MemBatch.Batch (List Word) (List Word) :=
  s.batch w 0 fun _ => L.zeroVal

/-- The initial memory: the enabled initial entries, then the fresh spans' cells at zero. -/
def freshCells (w : Nat → Word) : List (List Word × List Word) :=
  (L.fresh.map (L.freshBatch w)).flatMap fun b => b.cells L.zeroVal b.n

def allInit (w : Nat → Word) : List (List Word × List Word) := L.initEntries w ++ L.freshCells w

/-- Every access: the enabled scalar accesses, the spans' over earlier cells, the fresh spans'. -/
def allRecords (w : Nat → Word) : List (Access (List Word) (List Word)) :=
  L.records w ++ (L.spans.map (·.batch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses ++
    (L.fresh.map (L.freshBatch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses

/-- **The words are consistent memory**: for distinct initial keys (the enabled initial entries'
and the fresh spans' cells'), every enabled read returns the latest earlier write of its key or
its initial value, and the enabled final entries hold the last values (`MemCheck.Valid`). -/
def Holds (w : Nat → Word) : Prop :=
  ((L.allInit w).map (·.1)).Nodup →
    Valid (L.allInit w) (L.allRecords w) (finVals (L.finTokens w))

/-! ### Tokens as tuples -/

/-- A token as the tuple of words a port carries. -/
def enc (t : List Word × List Word × Nat) : List Word := t.1 ++ t.2.1 ++ [BitVec.ofNat 64 t.2.2]

/-- A tuple read back as a token. -/
def dec (t : List Word) : List Word × List Word × Nat :=
  (t.take L.kw, (t.drop L.kw).take L.vw, ((t.drop (L.kw + L.vw)).headD 0#64).toNat)

/-- A token of the layout's widths and a time below `2 ^ 64`. -/
def Fits (t : List Word × List Word × Nat) : Prop :=
  t.1.length = L.kw ∧ t.2.1.length = L.vw ∧ t.2.2 < 2 ^ 64

theorem dec_enc {t : List Word × List Word × Nat} (h : L.Fits t) : L.dec (enc t) = t := by
  obtain ⟨k, v, n⟩ := t
  obtain ⟨hk, hv, hn⟩ := h
  simp only at hk hv hn
  simp only [dec, enc, List.append_assoc]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [← hk]
  · simp [← hk, ← hv]
  · simp only
    rw [← hk, ← hv, ← List.length_append, ← List.append_assoc, List.drop_left]
    simp [Nat.mod_eq_of_lt hn]

/-- A permutation of the tuples of fitting tokens is a permutation of the tokens. -/
theorem perm_of_enc {A B : List (List Word × List Word × Nat)} (hA : ∀ t ∈ A, L.Fits t)
    (hB : ∀ t ∈ B, L.Fits t) (h : List.Perm (A.map enc) (B.map enc)) : List.Perm A B := by
  have := h.map L.dec
  rw [List.map_map, List.map_map] at this
  have eA : A.map (L.dec ∘ enc) = A :=
    (List.map_congr_left (g := id) fun t ht => L.dec_enc (hA t ht)).trans (List.map_id A)
  have eB : B.map (L.dec ∘ enc) = B :=
    (List.map_congr_left (g := id) fun t ht => L.dec_enc (hB t ht)).trans (List.map_id B)
  rwa [eA, eB] at this

theorem pad_enc_two {W : Nat} (k v : List Word) (hW : k.length + v.length + 1 = W) :
    pad W (k ++ v) = k ++ v ++ [0#64] := by
  simp only [pad, List.length_append]
  rw [show W - (k.length + v.length) = 1 by omega]
  rfl

theorem pad_full {W : Nat} (l : List Word) (hW : l.length = W) : pad W l = l := by
  simp [pad, hW]

theorem filterMap_ports {α : Type} (W : Nat) (w : Nat → Word) (ps : List α) (en : α → Nat)
    (words : α → List (Nat × Sel)) (tok : α → List Word × List Word × Nat) (enc : _ → List Word)
    (h : ∀ p ∈ ps, pad W ((words p).map fun f => f.2.ap (w f.1)) = enc (tok p)) :
    (ps.map fun p => (⟨en p, words p⟩ : MsetPort).val w).filterMap (tupleOf W) =
      ((ps.filter fun p => (w (en p)).getLsbD 0).map tok).map enc := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.filterMap_cons, MsetPort.val, tupleOf, List.filter_cons]
    by_cases hp : (w (en p)).getLsbD 0 = true
    · simp only [hp, ↓reduceIte, List.map_cons]
      rw [h p (List.mem_cons_self ..)]
      simp only [MsetPort.val] at ih
      rw [ih]
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      simp only [MsetPort.val] at ih
      exact ih

theorem ofNat_toNat (x : Word) : BitVec.ofNat 64 x.toNat = x := by simp

/-- **The emitted tuples** are the initial tokens and the accesses' written tokens. -/
theorem emit_tuples (hwf : L.WF) (w : Nat → Word) :
    (L.emitPorts.map (·.val w)).filterMap (tupleOf L.width) =
      ((L.initEntries w).map (fun (e : List Word × List Word) => (e.1, e.2, 0)) ++
        (L.records w).map (fun (a : Access (List Word) (List Word)) => (a.key, a.wr, a.time))).map
        enc := by
  simp only [emitPorts, List.map_append, List.filterMap_append, initEntries, records, List.map_map]
  congr 1
  · refine (filterMap_ports L.width w L.init (·.en) (fun e => fulls (e.key ++ e.val))
      (fun e => (e.key.map w, e.val.map w, 0)) enc fun e he => ?_).trans (by simp [Function.comp_def, on])
    obtain ⟨hk, hv⟩ := hwf.1 e he
    rw [fulls_val, List.map_append, pad_enc_two _ _ (by simp [hk, hv, width])]
    simp [enc]
  · refine (filterMap_ports L.width w L.accs (·.core.en) (fun a => fulls (a.core.key ++ a.core.wr) ++ [a.time])
      (fun a => (a.core.key.map w, a.core.wr.map w, (fval w a.time).toNat)) enc fun a ha => ?_).trans
      (by simp [Function.comp_def, on])
    obtain ⟨hk, _, hw⟩ := hwf.2.1 a ha
    rw [List.map_append, fulls_val, pad_full _ (by simp [hk, hw, width, Nat.add_assoc])]
    simp [enc, fval]

/-- **The received tuples** are the accesses' read tokens and the final tokens. -/
theorem recv_tuples (hwf : L.WF) (w : Nat → Word) :
    (L.recvPorts.map (·.val w)).filterMap (tupleOf L.width) =
      ((L.records w).map (fun (a : Access (List Word) (List Word)) => (a.key, a.rd, a.src)) ++
        L.finTokens w).map enc := by
  simp only [recvPorts, List.map_append, List.filterMap_append, finTokens, records, List.map_map]
  congr 1
  · refine (filterMap_ports L.width w L.accs (·.core.en) (fun a => fulls (a.core.key ++ a.core.rd) ++ [a.src])
      (fun a => (a.core.key.map w, a.core.rd.map w, (fval w a.src).toNat)) enc fun a ha => ?_).trans
      (by simp [Function.comp_def, on])
    obtain ⟨hk, hr, _⟩ := hwf.2.1 a ha
    rw [List.map_append, fulls_val, pad_full _ (by simp [hk, hr, width, Nat.add_assoc])]
    simp [enc, fval]
  · refine (filterMap_ports L.width w L.fin (·.en) (fun f => fulls (f.key ++ f.val ++ [f.time]))
      (fun f => (f.key.map w, f.val.map w, (w f.time).toNat)) enc fun f hf => ?_).trans
      (by simp [Function.comp_def, on])
    obtain ⟨hk, hv⟩ := hwf.2.2.1 f hf
    rw [fulls_val, pad_full _ (by simp [hk, hv, width, Nat.add_assoc])]
    simp [enc]

/-- Every access's order rows give `src < time` on its fields. -/
theorem ordered_of_rows (w : Nat → Word) (hrows : ∀ r ∈ L.orderRows, r.Sat w) :
    ∀ a ∈ L.accs, (fval w a.src).toNat < (fval w a.time).toNat := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact gtRows_sound fun r hr =>
      hrows r (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨a0, ha0, hr⟩)))))
  · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.1 ha
    have hpr : ∀ r ∈ pairRows p.t p.x p.c, r.Sat w := fun r hr =>
      hrows r (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨p, hp, hr⟩)))))
    simp only [PairPorts.accs, List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl
    · simp only [fval, Sel.ap, sel_half_toNat]; exact pairRows_sound hpr false
    · simp only [fval, Sel.ap, sel_half_toNat]; exact pairRows_sound hpr true

/-- Every span's order rows give `src < time` on its words. -/
theorem span_ordered (w : Nat → Word) (hrows : ∀ r ∈ L.orderRows, r.Sat w) :
    ∀ s ∈ L.writes, (w s.src).toNat < (w s.time).toNat := fun s hs =>
  gtRows_sound fun r hr => hrows r (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨s, hs, hr⟩)))

theorem batch_acc_eq {K V : Type} (b : Dsig.Piop.MemBatch.Batch K V) : ∀ n,
    b.acc n = (List.range n).map fun i => (⟨b.key i, b.time, b.src i, b.rd i, b.wr i⟩ : Access K V)
  | 0 => rfl
  | n + 1 => by rw [Dsig.Piop.MemBatch.Batch.acc, batch_acc_eq b n, List.range_succ, List.map_append]; rfl

/-- A span's emitted rows are its accesses' written tokens. -/
theorem span_emit_rows (w : Nat → Word) (s : SpanW) (hs : s.key.length = L.kw ∧ s.wr.length = L.vw)
    (src : Nat) (rd : Nat → List Word) :
    (s.emit.rows w).map (pad L.width) =
      ((s.batch w src rd).accesses.map fun a => (a.key, a.wr, a.time)).map enc := by
  simp only [MsetBatch.rows, SpanW.emit, Dsig.Piop.MemBatch.Batch.accesses, SpanW.batch, batch_acc_eq,
    List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil, BField.val]
  rw [pad_full _ (by simp [hs.1, hs.2, width, Nat.add_assoc])]
  simp [enc]

/-- A span's received rows are its accesses' read tokens. -/
theorem span_recv_rows (w : Nat → Word) (p : SpanPorts) (hk : p.span.key.length = L.kw)
    (hr : p.rd.length = L.vw) :
    (p.recv.rows w).map (pad L.width) = ((p.batch w).accesses.map fun a => (a.key, a.rd, a.src)).map enc := by
  simp only [MsetBatch.rows, SpanPorts.recv, SpanPorts.batch, Dsig.Piop.MemBatch.Batch.accesses, SpanW.batch,
    batch_acc_eq, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil, BField.val]
  rw [pad_full _ (by simp [hk, hr, width, Nat.add_assoc])]
  simp [enc]

theorem rows_flat {ι : Type} (w : Nat → Word) (W : Nat) (bs : List ι) (eb : ι → MsetBatch)
    (ba : ι → Dsig.Piop.MemBatch.Batch (List Word) (List Word))
    (tok : Access (List Word) (List Word) → List Word × List Word × Nat)
    (h : ∀ x ∈ bs, ((eb x).rows w).map (pad W) = ((ba x).accesses.map tok).map enc) :
    ((bs.map eb).flatMap (·.rows w)).map (pad W) =
      (((bs.map ba).flatMap Dsig.Piop.MemBatch.Batch.accesses).map tok).map enc := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append]
    rw [h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A span's tokens have the layout's widths. -/
theorem fits_batch (w : Nat → Word) (s : SpanW) (hs : s.key.length = L.kw ∧ s.wr.length = L.vw)
    (src : Nat) (rd : Nat → List Word) (hsrc : src < 2 ^ 64) (hrd : ∀ i, (rd i).length = L.vw) :
    ∀ a ∈ (s.batch w src rd).accesses, L.Fits (a.key, a.wr, a.time) ∧ L.Fits (a.key, a.rd, a.src) := by
  intro a ha
  rw [Dsig.Piop.MemBatch.Batch.accesses, batch_acc_eq] at ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
  exact ⟨⟨by simp [SpanW.batch, hs.1], by simp [SpanW.batch, hs.2], (w s.time).isLt⟩,
    ⟨by simp [SpanW.batch, hs.1], hrd i, hsrc⟩⟩

/-- **The memory construction is sound.** For a layout of the stated widths, a witness that
satisfies the multiset call and the order rows makes the words consistent memory: the scalar
accesses, the pairs and the spans together (`MemBatch.balanced_fresh` for the fresh spans,
`MemCheck.valid_of_checks`). -/
theorem holds_of_sat (hwf : L.WF) (w : Nat → Word) (hcall : L.call.Sat w)
    (hrows : ∀ r ∈ L.orderRows, r.Sat w) : L.Holds w := by
  intro hinit
  have hws := hwf.2.2.2.1
  have hrd := hwf.2.2.2.2
  have hm : MsetSat L.width L.emitPorts L.recvPorts L.emitBatches L.recvBatches w :=
    (msetBlock_sat _ _ _ _ _ w).1 hcall
  unfold MsetSat at hm
  rw [L.emit_tuples hwf w, L.recv_tuples hwf w] at hm
  have hS : ∀ p ∈ L.spans, p.span ∈ L.writes := fun p hp => List.mem_append.2 (.inl (List.mem_map.2 ⟨p, hp, rfl⟩))
  have hF : ∀ s ∈ L.fresh, s ∈ L.writes := fun s hs => List.mem_append.2 (.inr hs)
  have he : (L.emitBatches.flatMap (·.rows w)).map (pad L.width) =
      (((L.spans.map (·.batch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses ++
        (L.fresh.map (L.freshBatch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses).map
          fun a => (a.key, a.wr, a.time)).map enc := by
    rw [emitBatches, writes, List.map_append, List.flatMap_append, List.map_append, List.map_map,
      List.map_append, List.map_append,
      rows_flat w L.width L.spans (SpanW.emit ∘ (·.span)) (·.batch w) _ fun p hp =>
        L.span_emit_rows w p.span (hws _ (hS p hp)) _ _,
      rows_flat w L.width L.fresh SpanW.emit (L.freshBatch w) _ fun s hs => L.span_emit_rows w s (hws _ (hF s hs)) _ _]
  have hr : (L.recvBatches.flatMap (·.rows w)).map (pad L.width) =
      (((L.spans.map (·.batch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses).map
          fun a => (a.key, a.rd, a.src)).map enc := by
    rw [recvBatches]
    exact rows_flat w L.width L.spans _ (·.batch w) _ fun p hp =>
      L.span_recv_rows w p (hws _ (hS p hp)).1 (hrd p hp)
  rw [he, hr, ← List.map_append, ← List.map_append] at hm
  have hfit : ∀ b ∈ L.spans.map (·.batch w) ++ L.fresh.map (L.freshBatch w), ∀ a ∈ b.accesses,
      L.Fits (a.key, a.wr, a.time) ∧ L.Fits (a.key, a.rd, a.src) := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      exact L.fits_batch w p.span (hws _ (hS p hp)) _ _ (w p.span.src).isLt fun i => by simp [hrd p hp]
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      exact L.fits_batch w s (hws _ (hF s hs)) _ _ (Nat.two_pow_pos 64) fun _ => by simp [zeroVal]
  have hfitA : ∀ a ∈ (L.spans.map (·.batch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses ++
      (L.fresh.map (L.freshBatch w)).flatMap Dsig.Piop.MemBatch.Batch.accesses,
      L.Fits (a.key, a.wr, a.time) ∧ L.Fits (a.key, a.rd, a.src) := by
    intro a ha
    rw [← List.flatMap_append] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact hfit b hb a hab
  have h2 := L.perm_of_enc ?_ ?_ hm
  rotate_left
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        obtain ⟨hk, hv⟩ := hwf.1 e0 (List.mem_filter.1 he0).1
        exact ⟨by simp [hk], by simp [hv], Nat.two_pow_pos 64⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
        obtain ⟨hk, _, hw⟩ := hwf.2.1 a0 (List.mem_filter.1 ha0).1
        exact ⟨by simp [hk], by simp [hw], (fval w a0.time).isLt⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact (hfitA a ha).1
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
        obtain ⟨hk, hr, _⟩ := hwf.2.1 a0 (List.mem_filter.1 ha0).1
        exact ⟨by simp [hk], by simp [hr], (fval w a0.src).isLt⟩
      · obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 ht
        obtain ⟨hk, hv⟩ := hwf.2.2.1 f0 (List.mem_filter.1 hf0).1
        exact ⟨by simp [hk], by simp [hv], (w f0.time).isLt⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact (hfitA a (List.mem_append.2 (.inl ha))).2
  have hbal : Balanced (L.allInit w) (L.allRecords w) (L.finTokens w) := by
    refine Dsig.Piop.MemBatch.balanced_fresh L.zeroVal (fun b hb i _ => ?_) ?_
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 hb
      exact ⟨rfl, rfl⟩
    · simp only [List.map_append, List.append_assoc] at h2 ⊢
      exact h2.trans (List.Perm.append_left _ List.perm_append_comm)
  have hord : Ordered (L.allRecords w) := by
    intro a ha
    simp only [allRecords, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact L.ordered_of_rows w hrows a0 (List.mem_filter.1 ha0).1
    · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      rw [Dsig.Piop.MemBatch.Batch.accesses, batch_acc_eq] at hab
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hab
      exact L.span_ordered w hrows p.span (hS p hp)
    · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      rw [Dsig.Piop.MemBatch.Batch.accesses, batch_acc_eq] at hab
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hab
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (L.span_ordered w hrows s (hF s hs))
  exact (valid_of_checks hinit hbal hord).1

/-! ### Initial cells the table supplies itself -/

/-- A memory cell the table puts in the initial memory itself (a zero-initialised stack or heap
cell, which no publisher holds): its enable word and its one key word. -/
structure ZeroPort where
  en : Nat
  key : Nat
  deriving DecidableEq, Repr

/-- Its initial entry: key `[key]`, value `vw` copies of the word `z` (a word the circuit fixes
to zero). -/
def zeroEntry (vw z : Nat) (p : ZeroPort) : EntryPorts := ⟨p.en, [p.key], List.replicate vw z⟩

/-- **Consistent memory with table-supplied initial cells, without hypotheses on the table.**
`L.init` is the publishers' entries `pub` followed by the table's cells `zp`, whose key words are
distinct (`zero_nodup_of_sorted` from flat `sortedRows`, or `zero_nodup_of_lane_rows` from one
lane per cell) and carry the field `c` (`fieldRow`). Who discharges the rest: the publishers, that
their enabled keys are distinct and none is one word with field `c` (a stack or heap address is
not an input-region address); the layout, that the fresh spans' cells are distinct and none is an
initial entry's key (`hfresh`: their keys are public intervals, checked disjoint and without
wraparound where the layout is built, and outside the publishers' and the zero cells' key fields). -/
theorem valid_of_sat_zero (hwf : L.WF) (w : Nat → Word) (hcall : L.call.Sat w)
    (hrows : ∀ r ∈ L.orderRows, r.Sat w) (pub : List EntryPorts) (z : Nat) (zp : List ZeroPort)
    (sh : UInt8) (hs : sh.toNat < 64) (mask c : Word)
    (hinit : L.init = pub ++ zp.map (zeroEntry L.vw z))
    (hz : (zp.map fun p => w p.key).Nodup)
    (hfield : ∀ p ∈ zp, (fieldRow p.key sh mask c).Sat w)
    (hpub : ((pub.filter fun e => on w e.en).map fun e => e.key.map w).Nodup)
    (hdisj : ∀ e ∈ pub, on w e.en = true → ∀ x, e.key.map w = [x] → (x >>> sh.toNat) &&& mask ≠ c)
    (hfresh : ((L.freshCells w).map (·.1)).Nodup ∧
      ∀ a ∈ (L.initEntries w).map (·.1), ∀ b ∈ (L.freshCells w).map (·.1), a ≠ b) :
    Valid (L.allInit w) (L.allRecords w) (finVals (L.finTokens w)) := by
  apply L.holds_of_sat hwf w hcall hrows
  rw [allInit, List.map_append]
  refine List.nodup_append.2 ⟨?_, hfresh.1, hfresh.2⟩
  unfold initEntries
  rw [hinit, List.filter_append, List.map_append, List.map_append, List.map_map, List.map_map]
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · simpa [Function.comp_def] using hpub
  · rw [List.filter_map, List.map_map]
    simp only [Function.comp_def, zeroEntry, List.map_cons, List.map_nil]
    rw [show (fun x : ZeroPort => [w x.key]) = (fun y => [y]) ∘ (fun p : ZeroPort => w p.key) from rfl,
      ← List.map_map]
    exact (hz.sublist (List.filter_sublist.map _)).map _ fun a b h he => h (List.cons.inj he).1
  · intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    rw [List.filter_map, List.map_map] at hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    have hpz := (List.mem_filter.1 hp).1
    simp only [Function.comp_apply, zeroEntry, List.map_cons, List.map_nil] at hab
    have hf := (fieldRow_sat_iff w p.key sh hs mask c).1 (hfield p hpz)
    have he' := List.mem_filter.1 he
    exact hdisj e he'.1 he'.2 _ hab hf

/-- **Flat sorted rows make the cells' keys distinct**: `sortedRows` over their key words in list
order, one gap word per neighbour pair. -/
theorem zero_nodup_of_sorted (w : Nat → Word) (zp : List ZeroPort) (ds : List Nat)
    (hlen : zp.length ≤ ds.length + 1) (hsort : ∀ r ∈ sortedRows (zp.map (·.key)) ds, r.Sat w) :
    (zp.map fun p => w p.key).Nodup := by
  have hsorted := sorted_of_rows w (zp.map (·.key)) ds (by simpa using hlen) hsort
  rw [List.pairwise_map, List.pairwise_map] at hsorted
  rw [List.Nodup, List.pairwise_map]
  refine hsorted.imp fun {a b} h he => ?_
  rw [he] at h
  exact Nat.lt_irrefl _ h

/-- Cells one per lane: lane `i` holds its enable word `en i` and key word `key i`. -/
def zeroLanes (n : Nat) (en key : Nat → Nat) : List ZeroPort := (List.range n).map fun i => ⟨en i, key i⟩

/-- Each lane's order rows: the next lane's key word, copied into the lane as `next i`, is below
the lane's own (`gtRows (next i) (gap i) (key i)`). -/
def zeroLaneRows (n : Nat) (key next gap : Nat → Nat) : List SlabAndRow :=
  (List.range n).flatMap fun i => gtRows (next i) (gap i) (key i)

/-- **Lane rows and the adjacent link make the cells' keys distinct** (strictly decreasing by
lane). Who discharges: `hrows` the lanes' word system (the same two AND rows in every lane, one
SIMD word-AND proof); `hlink` the adjacent link (`dsig_slab::adjacent_link`, `StaticTarget::Shift
1`: lane `i`'s `next` word is lane `i + 1`'s key word, zeros past the last lane, so the last
lane's key is above zero). -/
theorem zero_nodup_of_lane_rows (w : Nat → Word) (n : Nat) (en key next gap : Nat → Nat)
    (hrows : ∀ r ∈ zeroLaneRows n key next gap, r.Sat w)
    (hlink : ∀ i, i + 1 < n → w (next i) = w (key (i + 1))) :
    ((zeroLanes n en key).map fun p => w p.key).Nodup := by
  have step : ∀ i, i + 1 < n → (w (key (i + 1))).toNat < (w (key i)).toNat := fun i hi => by
    rw [← hlink i hi]
    exact gtRows_sound fun r hr => hrows r (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), hr⟩)
  have lt : ∀ i d, i + d + 1 < n → (w (key (i + d + 1))).toNat < (w (key i)).toNat := by
    intro i d
    induction d with
    | zero => exact step i
    | succ d ih => intro h; exact Nat.lt_trans (step (i + d + 1) h) (ih (by omega))
  simp only [zeroLanes, List.map_map, List.Nodup, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab he => ?_
  have := lt a (b - a - 1) (by simp only [List.mem_range] at hb; omega)
  rw [show a + (b - a - 1) + 1 = b by omega] at this
  simp only [Function.comp_apply] at he
  rw [he] at this
  exact Nat.lt_irrefl _ this

end MemLayout

#assert_std_axioms msetBlock_sat gtRows_sound gtRows_complete pairRows_sound pairRows_complete
  MemLayout.holds_of_sat MemLayout.valid_of_sat_zero

end Dsig.Compiler.SlabMemory
