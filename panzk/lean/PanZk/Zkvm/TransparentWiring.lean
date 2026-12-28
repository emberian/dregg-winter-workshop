import PanZk.Zkvm.TransparentFlow
import PanZk.Zkvm.TransparentWiringStride

/-! # The wiring coprocessor's transparent verifier

`dsig_slab::wiring::Wiring::verify_in` (`verify_bound` without a recipe) in the
transparent mode, as a `TransparentVm.VM` program. SemVM's transparent verifier
(`SemVmProgram::verify_transparent`) runs it as the run `wiring`, on the
`Wiring` that `SemVmProgram::build_plain_wiring` builds from the statement.

**What it checks.** The table satisfies the copy and constant constraints of
the nine compact lists: a constraint `i` (a bit, a word, a bit run, a strided
block) gets the weight `e_i = eq(r, i)` in a constraint index space where each
list is placed as an aligned block (`place_compact_blocks`), so that
`Σ_x W(x) m(x) = Σ_{constant bits c_i = 1} e_i` (`target`) holds of a table `m`
that satisfies them. The prover sends each touched block of the layout's cover
its share `s_B` of the sum; the program checks `target + Σ_B s_B = 0`, then per
touched block a degree-2 sum-check of `W m` over the block, ending at
`claim + m~(ρ_B) W~(ρ_B) = 0` with `W~` computed here from the lists
(`eval_weight_at_rho`).

**Where the statement enters.** The lists are the receiver's: `build_plain_wiring`
pins the entry record's words to the statement (`pin_entry_statement`: `en`,
`entry_region`, `arg0`, `arg1`, `fuel_limit`, `ret0`, `fuel_out`, `outcome`,
`pre_root`, `settled_root`, a state entry's arguments and outputs) and adds the
row-0 anchors (`pin_active_row0_anchors`) as `fixed_words`. Those values are
parameters of this program: the header absorbs them as constants
(`bind_explicit`), and `target` and `W~` are computed from them. A book emitted
for one statement thus checks the child's table against that statement.

**What it exports.** One table claim per touched block, in cover order: the
block point `ρ_B` followed by the bits of the block's offset (`block_table_point`),
and the value `m~` the prover sent there.

**A child of any statement.** With `Wiring.free` the values of some `fixed_words` are the child's and not the
program's: the header absorbs them unchecked, and whoever runs the program compares them with the statement's words
(`SolanaSquaredFold`). `target` is not linear in such a word's field value but in its bits, so the prover gives the bits
in the exports stream; the program checks that each is `0` or `1` and that they are the absorbed words (`freeBits`).

**What it takes as given.** Nothing but those bits, which it checks: every weight is computed in the program.
Regular word copies use the compiled wiring receiver's carry automaton. Other
strided descriptors use the direct sum over their bits. -/

namespace PanZk.Zkvm.TransparentWiring

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks (Seg prod dot eqTable eqFactors eqIndexFactors ceilLog2 lift Parse nat flag many)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The shape -/

/-- `wiring::StridedCopy`: bit `src + k srcStride + b` equals bit `dst + k dstStride + b`
for `k < count`, `b < width`. -/
structure StridedCopy where
  src : Nat
  srcStride : Nat
  dst : Nat
  dstStride : Nat
  count : Nat
  width : Nat

/-- `wiring::StridedZero`: bit `start + k stride + b` is zero for `k < count`, `b < width`. -/
structure StridedZero where
  start : Nat
  stride : Nat
  count : Nat
  width : Nat

/-- `wiring::FixedWordSlice`: word `start / 64 + k strideWords` holds `values[k]`. -/
structure WordSlice where
  start : Nat
  strideWords : Nat
  values : List Nat

/-- `wiring::Wiring` with the layout facts its verifier reads: `bitVars` is
`Layout::bit_vars`, `segs` each segment's `(offset, vars)`. -/
structure Wiring where
  bitVars : Nat
  segs : List (Nat × Nat)
  equal : List (Nat × Nat) := []
  fixed : List (Nat × Bool) := []
  wordCopies : List (Nat × Nat) := []
  fixedWords : List (Nat × Nat) := []
  /-- `(p, q, len)`. -/
  subwordCopies : List (Nat × Nat × Nat) := []
  /-- `(p, value, len)`, the value unmasked. -/
  subwordFixed : List (Nat × Nat × Nat) := []
  stridedCopies : List StridedCopy := []
  stridedZeros : List StridedZero := []
  slices : List WordSlice := []
  /-- Places among `fixedWords` whose values are the child's, and the exports word their bits start at. -/
  free : List Nat := []
  bitsAt : Nat := 0

/-- `Wiring::is_legacy_flat`: only `equal` and `fixed` are populated. -/
def Wiring.legacyFlat (W : Wiring) : Bool :=
  W.wordCopies.isEmpty && W.fixedWords.isEmpty && W.subwordCopies.isEmpty && W.subwordFixed.isEmpty
    && W.stridedCopies.isEmpty && W.stridedZeros.isEmpty && W.slices.isEmpty

/-- `mask_u64_bits`. -/
def mask (len : Nat) : Nat := if len ≥ 64 then 2 ^ 64 - 1 else 2 ^ len - 1

/-- The number of trailing zero bits of `n > 0`. -/
def trailingZeros (n : Nat) : Nat := go 64 n
where
  go : Nat → Nat → Nat
    | 0, _ => 0
    | fuel + 1, n => if n % 2 == 1 then 0 else go fuel (n / 2) + 1

/-- `wiring::cover`: the table cut into aligned blocks `(offset, vars)` in
offset order, every segment and the largest aligned blocks filling the gaps. -/
def Wiring.cover (W : Wiring) : List (Nat × Nat) :=
  let size := 2 ^ W.bitVars
  let segs := W.segs.mergeSort fun a b => a.1 ≤ b.1
  go size ((segs.length + 1) * (2 * W.bitVars + 2)) 0 segs
where
  go (size : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, _, _ => []
    | fuel + 1, pos, segs =>
      if size ≤ pos then [] else
      match segs with
      | (off, v) :: rest =>
        if off == pos then (off, v) :: go size fuel (pos + 2 ^ v) rest
        else
          let len := min (if pos = 0 then size else 2 ^ trailingZeros pos) (2 ^ Nat.log2 (off - pos))
          (pos, Nat.log2 len) :: go size fuel (pos + len) segs
      | [] =>
        let len := min (if pos = 0 then size else 2 ^ trailingZeros pos) (2 ^ Nat.log2 (size - pos))
        (pos, Nat.log2 len) :: go size fuel (pos + len) []

/-- Whether the run `[start, start + len)` meets the block `(o, v)` (`mark_range`). -/
def meetsRange (blk : Nat × Nat) (start len : Nat) : Bool :=
  len != 0 && blk.1 < start + len && start < blk.1 + 2 ^ blk.2

/-- `mark_progression` for one block: whether one of the runs
`[start + k stride, start + k stride + width)`, `k < count`, meets it. -/
def meetsProgression (blk : Nat × Nat) (start stride count width : Nat) : Bool :=
  if count == 0 || width == 0 then false
  else if count == 1 || stride == 0 then meetsRange blk start width
  else
    let (o, e) := (blk.1, blk.1 + 2 ^ blk.2)
    if e ≤ start then false
    else
      let kHi := min ((e - 1 - start) / stride) (count - 1)
      let kLo := if o < start + width then 0 else (o - start - width) / stride + 1
      kLo ≤ kHi

/-- `Wiring::touched_blocks`: whether a constraint names a position of the block. -/
def Wiring.touches (W : Wiring) (blk : Nat × Nat) : Bool :=
  W.equal.any (fun (p, q) => meetsRange blk p 1 || meetsRange blk q 1)
    || W.fixed.any (fun (p, _) => meetsRange blk p 1)
    || W.wordCopies.any (fun (wp, wq) => meetsRange blk (wp * 64) 64 || meetsRange blk (wq * 64) 64)
    || W.fixedWords.any (fun (wp, _) => meetsRange blk (wp * 64) 64)
    || W.subwordCopies.any (fun (p, q, len) => meetsRange blk p len || meetsRange blk q len)
    || W.subwordFixed.any (fun (p, _, len) => meetsRange blk p len)
    || W.stridedCopies.any (fun s => meetsProgression blk s.src s.srcStride s.count s.width
        || meetsProgression blk s.dst s.dstStride s.count s.width)
    || W.stridedZeros.any (fun s => meetsProgression blk s.start s.stride s.count s.width)
    || W.slices.any (fun s => meetsProgression blk s.start (s.strideWords * 64) s.values.length 64)

/-- The touched blocks of the cover, in cover order. -/
def Wiring.blocks (W : Wiring) : List (Nat × Nat) := W.cover.filter W.touches

/-- What `Wiring::validate_bounds` requires of the lists, what the header's
encoding requires of its numbers (`u64` words, byte lengths, `fixed` bits), and
that the segments cut a table of `2^bitVars` bits into aligned, disjoint
blocks, so that `cover` partitions it. -/
def Wiring.ok (W : Wiring) : Bool :=
  let size := 2 ^ W.bitVars
  let words := 2 ^ (W.bitVars - 6)
  let u64 := fun (x : Nat) => x < 2 ^ 64
  let segs := W.segs.mergeSort fun a b => a.1 ≤ b.1
  let segsOk := (segs.zip (segs.drop 1)).all (fun (a, b) => a.1 + 2 ^ a.2 ≤ b.1)
    && segs.all (fun (o, v) => o % 2 ^ v == 0 && o + 2 ^ v ≤ size)
  let cov := W.cover
  let progOk := fun (start stride count width : Nat) =>
    count == 0 || width == 0 || ((count - 1) * stride + start + width ≤ size && u64 start && u64 stride && u64 count && u64 width)
  6 ≤ W.bitVars && W.bitVars ≤ 62 && segsOk
    && (cov.map (fun b => 2 ^ b.2)).sum == size
    && W.equal.all (fun (p, q) => p < size && q < size)
    && W.fixed.all (fun (p, _) => p < size)
    && W.wordCopies.all (fun (wp, wq) => wp < words && wq < words)
    && W.fixedWords.all (fun (wp, v) => wp < words && u64 v)
    && W.subwordCopies.all (fun (p, q, len) => 1 ≤ len && len ≤ 64 && p + len ≤ size && q + len ≤ size)
    && W.subwordFixed.all (fun (p, v, len) => 1 ≤ len && len ≤ 64 && p + len ≤ size && u64 v)
    && W.stridedCopies.all (fun s => progOk s.src s.srcStride s.count s.width && progOk s.dst s.dstStride s.count s.width)
    && W.stridedZeros.all (fun s => progOk s.start s.stride s.count s.width)
    && W.slices.all (fun s => s.start % 64 == 0 && u64 s.strideWords
        && (s.values.isEmpty || (s.values.length - 1) * s.strideWords + s.start / 64 < words) && s.values.all u64)

/-! ## Reading a shape from `runs.txt` -/

/-- The parameters of a `wiring` run, in the order `Wiring::transparent_shape`
writes them:

```text
bit_vars segments (offset vars)..
equal fixed word_copies fixed_words subword_copies subword_fixed strided_copies strided_zeros slices
(p q).. (p bit).. (wp wq).. (wp value).. (p q len).. (p value len)..
(src src_stride dst dst_stride count width).. (start stride count width)..
(start_bit stride_words count value..)..
```
-/
def wiring : Parse Wiring := do
  let bitVars ← nat
  let segs ← many (← nat) do pure (← nat, ← nat)
  let ns ← many 9 nat
  let n := fun i => ns.getD i 0
  let equal ← many (n 0) do pure (← nat, ← nat)
  let fixed ← many (n 1) do pure (← nat, ← flag)
  let wordCopies ← many (n 2) do pure (← nat, ← nat)
  let fixedWords ← many (n 3) do pure (← nat, ← nat)
  let subwordCopies ← many (n 4) do pure (← nat, ← nat, ← nat)
  let subwordFixed ← many (n 5) do pure (← nat, ← nat, ← nat)
  let stridedCopies ← many (n 6) do
    pure { src := ← nat, srcStride := ← nat, dst := ← nat, dstStride := ← nat, count := ← nat, width := ← nat : StridedCopy }
  let stridedZeros ← many (n 7) do
    pure { start := ← nat, stride := ← nat, count := ← nat, width := ← nat : StridedZero }
  let slices ← many (n 8) do
    let start ← nat
    let strideWords ← nat
    let values ← many (← nat) nat
    pure { start, strideWords, values : WordSlice }
  pure { bitVars, segs, equal, fixed, wordCopies, fixedWords, subwordCopies, subwordFixed, stridedCopies,
         stridedZeros, slices }

/-- The shape's words, then, for a child of any statement, the exports word of the free words' bits and the places of
those words among `fixedWords`, each once. `words` is the number of words of a field value of the proof. -/
def parse (words : Nat) (ps : List Nat) : Option Wiring :=
  match wiring.run ps with
  | some (W, []) => if W.ok then some W else none
  | some (W, bitsAt :: free) =>
    -- The free words lie on whole words of the header, in whole windows of a field value.
    if W.ok && !W.legacyFlat && W.equal.isEmpty && W.fixed.isEmpty && free.all (· < W.fixedWords.length) &&
        decide free.Nodup && words ≤ 2 * W.fixedWords.length then some { W with free, bitsAt } else none
  | _ => none

/-! ## The header -/

/-- `x.to_le_bytes()` of a `u64`. -/
def le8 (x : Nat) : List Nat := (List.range 8).map fun i => x / 256 ^ i % 256

/-- Bytes as little-endian words, zero-padded. -/
def leWords (bytes : List Nat) : List Nat :=
  (List.range ((bytes.length + 7) / 8)).map fun i =>
    ((bytes.drop (8 * i)).take 8).zipIdx.foldl (fun acc (b, j) => acc + b * 256 ^ j) 0

/-- `BinTranscript::absorb_header`: one word holding the byte length, then the
bytes as little-endian words. The words at the places `free` names are absorbed unchecked. -/
def absorbHeader (bytes : List Nat) (free : Nat → Bool := fun _ => false) : VM F Unit := do
  absorbConst (BitVec.ofNat 64 bytes.length)
  for (w, i) in (leWords bytes).zipIdx do
    if free i then
      let _ ← absorbFree 1
    else
      absorbConst (BitVec.ofNat 64 w)

/-- The legacy header of `Wiring::weights_in` (only `equal` and `fixed`). -/
def Wiring.legacyBytes (W : Wiring) : List Nat :=
  le8 W.equal.length ++ le8 W.fixed.length ++ W.equal.flatMap (fun (p, q) => le8 p ++ le8 q)
    ++ W.fixed.flatMap fun (p, c) => le8 p ++ [if c then 1 else 0]

/-- `Wiring::bind_explicit`'s byte string. -/
def Wiring.compactBytes (W : Wiring) : List Nat :=
  ([W.equal.length, W.fixed.length, W.wordCopies.length, W.fixedWords.length, W.subwordCopies.length,
      W.subwordFixed.length, W.stridedCopies.length, W.stridedZeros.length, W.slices.length].flatMap le8)
    ++ W.equal.flatMap (fun (p, q) => le8 p ++ le8 q)
    ++ W.fixed.flatMap (fun (p, c) => le8 p ++ [if c then 1 else 0])
    ++ W.wordCopies.flatMap (fun (wp, wq) => le8 wp ++ le8 wq)
    ++ W.fixedWords.flatMap (fun (wp, v) => le8 wp ++ le8 v)
    ++ W.subwordCopies.flatMap (fun (p, q, len) => le8 p ++ le8 q ++ [len])
    ++ W.subwordFixed.flatMap (fun (p, v, len) => le8 p ++ le8 (v &&& mask len) ++ [len])
    ++ W.stridedCopies.flatMap (fun s => [s.src, s.srcStride, s.dst, s.dstStride, s.count, s.width].flatMap le8)
    ++ W.stridedZeros.flatMap (fun s => [s.start, s.stride, s.count, s.width].flatMap le8)
    ++ W.slices.flatMap fun s => le8 s.start ++ le8 s.strideWords ++ le8 s.values.length ++ s.values.flatMap le8

/-- The place of the value of fixed word `k` among the header's words, in a shape without bit constraints. -/
def Wiring.valuePlace (W : Wiring) (k : Nat) : Nat := 9 + 2 * W.wordCopies.length + 2 * k + 1

/-- The bits of the free words, each with its place among `fixedWords`: given, `0` or `1`, and the words of the header
that starts at absorbed word `at_`. A field value read at `n = F.words` words of the header is `Σ_l w_l Y^l`, which its
`64 n` bits determine; the windows of `n` words cover every word of the list of fixed words. -/
def freeBits (W : Wiring) (at_ : Nat) : VM F (List (Nat × List V)) := do
  let bits ← W.free.zipIdx.mapM fun (k, j) => do
    let bs ← (List.range 64).mapM fun b => do
      let v ← value (.input 2 (W.bitsAt + exportWords F * (64 * j + b)))
      assertZero (← add v (← mul v v))
      return v
    return (k, bs)
  let words := leWords W.compactBytes
  let first := W.valuePlace 0 - 1
  let last := first + 2 * W.fixedWords.length
  let n := F.words
  let places := (List.range ((last - first + (n - 1)) / n)).map fun i => min (first + n * i) (last - n)
  unless W.free.isEmpty do
    for p in places do
      let owner := fun (i : Nat) => bits.find? fun (k, _) => W.valuePlace k == i
      let fixed : F.E := (List.range n).foldl
        (fun acc l => if (owner (p + l)).isSome then acc else acc + F.limb l (words.getD (p + l) 0)) 0
      let terms := (List.range n).flatMap fun l => match owner (p + l) with
        | some (_, bs) => bs.zipIdx.map fun (v, b) => (v, F.limb l (2 ^ b))
        | none => []
      -- The word before the header's words is its length.
      assertZero (← lin fixed ((← value (.input 0 (at_ + 1 + p)), 1) :: terms))
  return bits

/-! ## The constraint index space -/

/-- `wiring::BlockKind`, in its order. -/
inductive Kind where
  | legacyEqual
  | legacyFixed
  | wordCopies
  | fixedWords
  | subwordCopies
  | subwordFixed
  | stridedCopy (i : Nat)
  | stridedZero (i : Nat)
  | slice (i : Nat)

/-- A placed block: its kind, its bit variables (low) and all its variables,
its base in the index space. -/
structure Placed where
  kind : Kind
  bVars : Nat
  vars : Nat
  base : Nat

/-- `Wiring::place_compact_blocks`: one block per non-empty list (per strided
descriptor or slice), `b_vars` bit variables low and `ceil_log2(count)`
instance variables above, placed largest first (ties in kind order) at
consecutive aligned bases; and the variables `μ` of the whole space. -/
def Wiring.place (W : Wiring) : List Placed × Nat :=
  let item := fun (k : Kind) (bv count : Nat) => (k, bv, bv + ceilLog2 count)
  let items : List (Kind × Nat × Nat) :=
    (if W.equal.isEmpty then [] else [item .legacyEqual 0 W.equal.length])
    ++ (if W.fixed.isEmpty then [] else [item .legacyFixed 0 W.fixed.length])
    ++ (if W.wordCopies.isEmpty then [] else [item .wordCopies 6 W.wordCopies.length])
    ++ (if W.fixedWords.isEmpty then [] else [item .fixedWords 6 W.fixedWords.length])
    ++ (if W.subwordCopies.isEmpty then [] else [item .subwordCopies 6 W.subwordCopies.length])
    ++ (if W.subwordFixed.isEmpty then [] else [item .subwordFixed 6 W.subwordFixed.length])
    ++ (W.stridedCopies.zipIdx.filterMap fun (s, i) =>
          if s.count > 0 && s.width > 0 then some (item (.stridedCopy i) (ceilLog2 s.width) s.count) else none)
    ++ (W.stridedZeros.zipIdx.filterMap fun (s, i) =>
          if s.count > 0 && s.width > 0 then some (item (.stridedZero i) (ceilLog2 s.width) s.count) else none)
    ++ (W.slices.zipIdx.filterMap fun (s, i) =>
          if s.values.isEmpty then none else some (item (.slice i) 6 s.values.length))
  let sorted := items.mergeSort fun a b => b.2.2 ≤ a.2.2
  let (cursor, placed) := sorted.foldl (fun (acc : Nat × List Placed) (k, bv, v) =>
    (acc.1 + 2 ^ v, acc.2 ++ [{ kind := k, bVars := bv, vars := v, base := acc.1 }])) (0, [])
  (placed, ceilLog2 (max cursor 1))

/-- Use the carry evaluator only for repeated, aligned words. This selects a
lowering after validation and does not change the transcript or block placement. -/
def StridedCopy.regular (mu : Nat) (s : StridedCopy) : Bool :=
  s.width == 64 && 1 < s.count && ceilLog2 s.count + 6 ≤ mu && mu ≤ 64 &&
    s.src % 64 == 0 && s.dst % 64 == 0 &&
    s.srcStride % 64 == 0 && s.dstStride % 64 == 0 &&
    s.src < 2 ^ 64 && s.dst < 2 ^ 64 && s.srcStride < 2 ^ 64 && s.dstStride < 2 ^ 64

def StridedCopy.tree (mu n : Nat) (s : StridedCopy) : Dsig.Compiler.Trace.Tree :=
  let k := ceilLog2 s.count
  Dsig.Compiler.Trace.mkAdd (Stride.side mu k n s.src s.srcStride s.count)
    (Stride.side mu k n s.dst s.dstStride s.count)

/-- One output per descriptor in the original list order. -/
def copyWeights (r rho : List V) (ss : List StridedCopy) : VM F (List V) :=
  Stride.compile (r ++ rho) (ss.map (StridedCopy.tree r.length rho.length))

/-- `WiringChallenges`: the drawn point `r`, per placed block its
`hi_scale = eq(r_≥vars, base >> vars)` and the table `e_k = eq(r_k, k)` of its
instance coordinates `r_k = r[b_vars..vars]` (`EqWeights`, omitted for the carry evaluator), and in the legacy
mode the table `e` of `r` (no blocks). -/
structure Challenges where
  r : List V
  e : List V := []
  blocks : List (Placed × V × List V)
  /-- The bits of the words the statement decides. -/
  free : List (Nat × List V) := []

/-- `Wiring::weights_in` without a recipe: the header, then `μ` draws. -/
def weights (W : Wiring) : VM F Challenges := do
  if W.legacyFlat then
    absorbHeader W.legacyBytes
    let r ← challenges (ceilLog2 (max (W.equal.length + W.fixed.length) 1))
    return { r, e := ← eqTable r, blocks := [] }
  let (placed, mu) := W.place
  let at_ := (← get).cur.apos
  absorbHeader W.compactBytes fun i => W.free.any fun k => W.valuePlace k == i
  let r ← challenges mu
  let fast := W.stridedCopies.all (StridedCopy.regular r.length)
  let blocks ← placed.mapM fun b => do
    let hi ← prod (← eqIndexFactors (r.drop b.vars) (b.base >>> b.vars))
    if let .stridedCopy _ := b.kind then
      if fast then return (b, hi, [])
    return (b, hi, ← eqTable ((r.drop b.bVars).take (b.vars - b.bVars)))
  return { r, blocks, free := ← freeBits W at_ }

/-! ## The target and the weight -/

/-- `target_words_xor`: `Σ_b eq(r_<6, b) Σ_{k : bit b of c_k} e_k`. -/
def wordsTarget (eqR6 : List V) (ek : List V) (cs : List Nat) : VM F V := do
  let accs ← (List.range 64).mapM fun b =>
    sum ((cs.zipIdx.filter fun (c, _) => c.testBit b).map fun (_, k) => ek.getD k 0)
  dot eqR6 accs

/-- `Wiring::target`: `Σ_{constants c_i = 1} e_i`. -/
def target (W : Wiring) (ch : Challenges) : VM F V := do
  if W.legacyFlat then
    let (e, base) := (ch.e, W.equal.length)
    return ← sum ((W.fixed.zipIdx.filter (·.1.2)).map fun (_, k) => e.getD (base + k) 0)
  let eqR6 ← eqTable (ch.r.take 6)
  let mut terms := []
  for (b, hi, ek) in ch.blocks do
    -- The kinds without constants contribute nothing.
    let contrib : Option V ← match b.kind with
      | .legacyFixed => some <$> sum ((W.fixed.zipIdx.filter (·.1.2)).map fun (_, k) => ek.getD k 0)
      | .fixedWords => do
        -- A free word counts by its bits, the others by the constants they are.
        let fixed ← wordsTarget eqR6 ek (W.fixedWords.zipIdx.map fun ((_, c), k) => if W.free.contains k then 0 else c)
        let free ← ch.free.mapM fun (k, bs) => do mul (ek.getD k 0) (← dot eqR6 bs)
        if free.isEmpty then pure (some fixed) else some <$> sum (fixed :: free)
      | .subwordFixed => some <$> wordsTarget eqR6 ek (W.subwordFixed.map fun (_, v, len) => v &&& mask len)
      | .slice i => some <$> wordsTarget eqR6 ek ((W.slices.getD i { start := 0, strideWords := 0, values := [] }).values)
      | _ => pure none
    if let some c := contrib then terms := terms ++ [← mul hi c]
  sum terms

/-- `eq(ρ, pos)` for bit positions, from the two half tables of `ρ`
(`EqWeights`): one product per position. -/
structure Halves where
  h : Nat := 0
  lo : List V := []
  hi : List V := []
  deriving Inhabited

def halves (rho : List V) : VM F Halves := do
  let h := rho.length / 2
  return { h, lo := ← eqTable (rho.take h), hi := ← eqTable (rho.drop h) }

def Halves.at (t : Halves) (pos : Nat) : VM F V := mul (t.lo.getD (pos % 2 ^ t.h) 0) (t.hi.getD (pos / 2 ^ t.h) 0)

/-- `eval_bit_run_dp` for a run of `len` bits from bit `off < 64` of a word:
`dp_c = Σ_{b < len, (off + b) >> 6 = c} eq(r_<6, b) eq(ρ_<6, (off + b) & 63)`,
from the `eq` tables of `r_<6` and `ρ_<6`. -/
def bitRun (eqR6 eqRho6 : List V) (off len : Nat) : VM F (V × V) := do
  let term := fun (b : Nat) => mul (eqR6.getD b 0) (eqRho6.getD ((off + b) % 64) 0)
  let lo ← sum (← ((List.range len).filter fun b => off + b < 64).mapM term)
  let hi ← sum (← ((List.range len).filter fun b => 64 ≤ off + b).mapM term)
  return (lo, hi)

/-- The word indices `W~` reads at `ρ_≥6`: every word a word, subword or slice
constraint names, and the next word of a run that crosses into it. -/
def Wiring.usedWords (W : Wiring) : List Nat :=
  let run := fun (p len : Nat) => if p % 64 + len > 64 then [p / 64, p / 64 + 1] else [p / 64]
  let copies : List Nat := W.wordCopies.flatMap fun (wp, wq) => [wp, wq]
  let fixed : List Nat := W.fixedWords.map (·.1)
  let runs : List Nat := W.subwordCopies.flatMap (fun (p, q, len) => run p len ++ run q len)
    ++ W.subwordFixed.flatMap (fun (p, _, len) => run p len)
  let slices : List Nat := W.slices.flatMap fun (s : WordSlice) =>
    (List.range s.values.length).map fun k => s.start / 64 + k * s.strideWords
  (copies ++ fixed ++ runs ++ slices).eraseDups

/-- `eval_strided_side`: `Σ_{k < count} Σ_{b < width} eq(r_k, k) eq(r_b, b)
eq(ρ, start + k stride + b)` with `r_b = r_<bv` (`bv = ceil_log2(width)`) and
`ek` the block's table of `eq(r_k, k)`, as the direct sum over the bits. -/
def side (r ek : List V) (t : Halves) (count width start stride : Nat) : VM F V := do
  let eb ← eqTable (r.take (ceilLog2 width))
  let rows ← (List.range count).mapM fun k => do
    let inner ← sum (← (List.range width).mapM fun b => do mul (eb.getD b 0) (← t.at (start + k * stride + b)))
    mul (ek.getD k 0) inner
  sum rows

/-- `Wiring::eval_weight_at_rho` (and `eval_weight_at_rho_legacy`): `W~(ρ)`,
per placed block its `hi_scale` times the block's closed form:
`Σ_i e_i (eq(ρ, p_i) + eq(ρ, q_i))` for a copy list, `Σ_i e_i eq(ρ, p_i)` for a
constant list, with `e_i = eq(r_k, i)` and, for word kinds,
`eq(r_<6, ρ_<6) eq(ρ_≥6, word)` or the bit run's `eval_bit_run_dp` split. -/
def weightAt (W : Wiring) (ch : Challenges) (rho : List V) : VM F V := do
  if W.legacyFlat then
    let e := ch.e
    let t ← halves rho
    let mut terms := []
    for ((p, q), i) in W.equal.zipIdx do
      terms := terms ++ [← mul (e.getD i 0) (← add (← t.at p) (← t.at q))]
    for ((p, _), k) in W.fixed.zipIdx do
      terms := terms ++ [← mul (e.getD (W.equal.length + k) 0) (← t.at p)]
    return ← sum terms
  let r := ch.r
  let fast := if W.stridedCopies.isEmpty then false else W.stridedCopies.all (StridedCopy.regular r.length)
  let copied ← if fast then copyWeights r rho W.stridedCopies else pure []
  let needBits := !W.equal.isEmpty || !W.fixed.isEmpty || (if fast then false else !W.stridedCopies.isEmpty) || !W.stridedZeros.isEmpty
  let needWords := !W.wordCopies.isEmpty || !W.fixedWords.isEmpty || !W.slices.isEmpty
  let needRuns := !W.subwordCopies.isEmpty || !W.subwordFixed.isEmpty
  let bits ← if needBits then halves rho else pure default
  let words ← if needWords || needRuns then TransparentFlow.wordEqs (rho.drop 6) W.usedWords else pure []
  let atWord := fun (w : Nat) => (words.lookup w).getD 0
  let eqR6Rho6 ← if needWords then prod (← eqFactors (r.take 6) (rho.take 6)) else pure 0
  let (eqR6, eqRho6) ← if needRuns then do pure (← eqTable (r.take 6), ← eqTable (rho.take 6)) else pure ([], [])
  -- `eval_bit_run_dp` once per distinct `(offset, length)`, as `dp_cache`.
  let copyKeys : List (Nat × Nat) := W.subwordCopies.flatMap fun (p, q, len) => [(p % 64, len), (q % 64, len)]
  let fixedKeys : List (Nat × Nat) := W.subwordFixed.map fun (p, _, len) => (p % 64, len)
  let runKeys := (copyKeys ++ fixedKeys).eraseDups
  let dps ← runKeys.mapM fun (off, len) => do return ((off, len), ← bitRun eqR6 eqRho6 off len)
  let atRun := fun (p len : Nat) => do
    let (d0, d1) := (dps.lookup (p % 64, len)).getD (0, 0)
    if p % 64 + len > 64 then add (← mul d0 (atWord (p / 64))) (← mul d1 (atWord (p / 64 + 1)))
    else mul d0 (atWord (p / 64))
  let mut terms := []
  for (b, hi, ek) in ch.blocks do
    let e := fun (k : Nat) => ek.getD k 0
    let contrib ← match b.kind with
      | .legacyEqual => do
        sum (← W.equal.zipIdx.mapM fun ((p, q), k) => do mul (e k) (← add (← bits.at p) (← bits.at q)))
      | .legacyFixed => do sum (← W.fixed.zipIdx.mapM fun ((p, _), k) => do mul (e k) (← bits.at p))
      | .wordCopies => do
        mul eqR6Rho6 (← sum (← W.wordCopies.zipIdx.mapM fun ((wp, wq), k) => do
          mul (e k) (← add (atWord wp) (atWord wq))))
      | .fixedWords => do mul eqR6Rho6 (← dot (W.fixedWords.zipIdx.map fun (_, k) => e k) (W.fixedWords.map fun (wp, _) => atWord wp))
      | .subwordCopies => do
        sum (← W.subwordCopies.zipIdx.mapM fun ((p, q, len), k) => do mul (e k) (← add (← atRun p len) (← atRun q len)))
      | .subwordFixed => do sum (← W.subwordFixed.zipIdx.mapM fun ((p, _, len), k) => do mul (e k) (← atRun p len))
      | .stridedCopy i =>
        if fast then pure (copied.getD i 0)
        else do
          let s := W.stridedCopies.getD i { src := 0, srcStride := 0, dst := 0, dstStride := 0, count := 0, width := 0 }
          add (← side r ek bits s.count s.width s.src s.srcStride) (← side r ek bits s.count s.width s.dst s.dstStride)
      | .stridedZero i => do
        let s := W.stridedZeros.getD i { start := 0, stride := 0, count := 0, width := 0 }
        side r ek bits s.count s.width s.start s.stride
      | .slice i => do
        let s := W.slices.getD i { start := 0, strideWords := 0, values := [] }
        mul eqR6Rho6 (← dot ((List.range s.values.length).map e)
          ((List.range s.values.length).map fun k => atWord (s.start / 64 + k * s.strideWords)))
    terms := terms ++ [← mul hi contrib]
  sum terms

/-! ## The verifier -/

/-- `Wiring::verify_in` (`verify_bound` without a recipe) in the transparent
mode for the shape `W`, after the run's counter word: the header and the
weights' draws, every touched block's share in one receive, the check
`target + Σ_B s_B = 0`, then per touched block in cover order the degree-2
sum-check (`verify_quad_rounds`), the value `m~` at its end and the check
`claim + m~ W~ = 0` at the block's table point. It ends by exporting the table
claims. -/
def verify (W : Wiring) : VM F Unit := do
  let ch ← weights W
  let blocks := W.blocks
  let sums ← recv blocks.length
  assertZero (← sum ((← target W ch) :: sums))
  let mut claims := []
  for ((off, vars), s) in blocks.zip sums do
    let (point, claim) ← verifyQuadRounds s vars
    let value ← recv1
    let full ← lift W.bitVars { vars, sel := off >>> vars } point
    assertZero (← add claim (← mul value (← weightAt W ch full)))
    claims := claims ++ [(full, value)]
  for (pt, value) in claims do
    «export» (pt ++ [value])

/-- The `wiring` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM F Unit) := (parse F.words ps).map verify

-- A 2^8-bit table with one segment of 2^6 bits at 64: the cover is the
-- segment, and aligned blocks around it.
#guard ({ bitVars := 8, segs := [(64, 6)] : Wiring }.cover)
  == [(0, 6), (64, 6), (128, 7)]

end PanZk.Zkvm.TransparentWiring
