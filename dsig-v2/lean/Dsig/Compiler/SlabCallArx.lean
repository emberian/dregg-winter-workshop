import Dsig.Compiler.SlabArx
import Dsig.Compiler.SlabCall

/-!
# `Dsig.Compiler.SlabCallArx` — an add-rotate-xor block is a call block

`SlabArx.ArxBlock` (a program and, per instance, the words of its inputs and outputs) is the
call of one declared coprocessor: `arxCo width prog`, whose relation is "the low `width` bits of
the output words are `prog.eval` of the low `width` bits of the input words", with the program's
`ARXP` bytes as its parameters. `ofSlabArx c` is a `SlabArxCircuit` as a `SlabCall.Circuit`, and
`ofSlabArx_sat` says the two have the same satisfying witnesses, so every theorem about a
`SlabArxCircuit` (`SlabArx.sha256_sound`, the bank step's, ...) is a theorem about its
`SlabCall.encode` bytes, which `dsig_slab::slab_circuit` loads under the tag `arx`.

`ofArxBlock` writes the instances as strided families (`group`): consecutive instances whose port
words advance by the same stride on every port are one family, so `n` regular compressions cost
one family's bytes, not `n`. `group_expand` says the families list exactly the instances, in
order, so the call block means the same thing (`sat_iff_expand`) and the instance order the
prover and `SlabCallDefer.CallBlock.ports` see is unchanged.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabArx

set_option autoImplicit false

/-- A batched add-rotate-xor program as a declared coprocessor. -/
def arxCo (width : Nat) (prog : Arx.Prog width) : Coprocessor where
  tag := "arx"
  params := (Arx.encode prog).data.toList
  ins := prog.inputs
  outs := prog.outputs.length
  Rel := fun i o => o.map (·.setWidth width) = prog.eval (i.map (·.setWidth width))

/-! ## Strided families from an instance list -/

/-- The instances a family stands for, in order. -/
def Family.expand (f : Family) : List (List Nat × List Nat) :=
  (List.range f.count).map fun r => (f.inWords r, f.outWords r)

def expandAll (fs : List Family) : List (List Nat × List Nat) := fs.flatMap Family.expand

/-- A call block is satisfied exactly when every instance its families stand for is in the
relation. -/
theorem sat_iff_expand (co : Coprocessor) (fs : List Family) (w : Nat → BitVec 64) :
    CallBlock.Sat ⟨co, fs⟩ w ↔ ∀ p ∈ expandAll fs, co.Rel (p.1.map w) (p.2.map w) := by
  unfold CallBlock.Sat expandAll Family.expand
  constructor
  · intro h p hp
    obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact h f hf r (List.mem_range.1 hr)
  · intro h f hf r hr
    exact h _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩)

/-- Per-port strides from `a` to `b`, when every port advances. -/
def portStrides (a b : List Nat) : Option (List Nat) :=
  if a.length = b.length ∧ (List.zip a b).all (fun p => decide (p.1 ≤ p.2)) then
    some ((List.zip a b).map fun p => p.2 - p.1)
  else none

/-- How many leading instances of `rest` continue the progression from `x` with strides `si`,
`so` (instance `k` of `rest` is step `k + 1`). -/
def runLength (x : List Nat × List Nat) (si so : List Nat) :
    Nat → List (List Nat × List Nat) → Nat
  | _, [] => 0
  | k, y :: ys =>
    if y = ((List.zip x.1 si).map fun p => p.1 + (k + 1) * p.2,
        (List.zip x.2 so).map fun p => p.1 + (k + 1) * p.2) then 1 + runLength x si so (k + 1) ys
    else 0

/-- Greedy runs of a progression; `fuel` bounds the recursion. -/
def groupRuns : Nat → List (List Nat × List Nat) → List Family
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: rest =>
    match rest with
    | [] => [Family.one x.1 x.2]
    | y :: _ =>
      match portStrides x.1 y.1, portStrides x.2 y.2 with
      | some si, some so =>
        let n := runLength x si so 0 rest
        ⟨n + 1, List.zip x.1 si, List.zip x.2 so⟩ :: groupRuns fuel (rest.drop n)
      | _, _ => Family.one x.1 x.2 :: groupRuns fuel rest

/-! What runs of `runLength` and `groupRuns` are loops: a circuit has as many families as it has
irregular instances, and a call a family would need a stack in proportion. -/

def runLengthLoop (x : List Nat × List Nat) (si so : List Nat) : Nat → Nat → List (List Nat × List Nat) → Nat
  | n, _, [] => n
  | n, k, y :: ys =>
    if y = ((List.zip x.1 si).map fun p => p.1 + (k + 1) * p.2,
        (List.zip x.2 so).map fun p => p.1 + (k + 1) * p.2) then runLengthLoop x si so (n + 1) (k + 1) ys
    else n

theorem runLengthLoop_eq (x : List Nat × List Nat) (si so : List Nat) : ∀ (ys : List (List Nat × List Nat)) (n k : Nat),
    runLengthLoop x si so n k ys = n + runLength x si so k ys
  | [], _, _ => rfl
  | y :: ys, n, k => by
    simp only [runLengthLoop, runLength]
    split
    · rw [runLengthLoop_eq x si so ys]; omega
    · rfl

def runLengthRun (x : List Nat × List Nat) (si so : List Nat) (k : Nat) (ys : List (List Nat × List Nat)) : Nat :=
  runLengthLoop x si so 0 k ys

@[csimp] theorem runLength_eq_run : @runLength = @runLengthRun := by
  funext x si so k ys
  rw [runLengthRun, runLengthLoop_eq, Nat.zero_add]

/-- `groupRuns` after the families of `out`, the latest first. -/
def groupRunsLoop : List Family → Nat → List (List Nat × List Nat) → List Family
  | out, 0, _ => out.reverse
  | out, _ + 1, [] => out.reverse
  | out, fuel + 1, x :: rest =>
    match rest with
    | [] => (Family.one x.1 x.2 :: out).reverse
    | y :: _ =>
      match portStrides x.1 y.1, portStrides x.2 y.2 with
      | some si, some so =>
        let n := runLength x si so 0 rest
        groupRunsLoop (⟨n + 1, List.zip x.1 si, List.zip x.2 so⟩ :: out) fuel (rest.drop n)
      | _, _ => groupRunsLoop (Family.one x.1 x.2 :: out) fuel rest

theorem groupRunsLoop_eq : ∀ (fuel : Nat) (xs : List (List Nat × List Nat)) (out : List Family),
    groupRunsLoop out fuel xs = out.reverse ++ groupRuns fuel xs
  | 0, _, _ => by simp [groupRunsLoop, groupRuns]
  | _ + 1, [], _ => by simp [groupRunsLoop, groupRuns]
  | _ + 1, [x], _ => by simp [groupRunsLoop, groupRuns]
  | fuel + 1, x :: y :: rest, out => by
    rw [groupRunsLoop, groupRuns]
    cases portStrides x.1 y.1 <;> cases portStrides x.2 y.2 <;> simp [groupRunsLoop_eq fuel]

def groupRunsRun (fuel : Nat) (xs : List (List Nat × List Nat)) : List Family := groupRunsLoop [] fuel xs

@[csimp] theorem groupRuns_eq_run : @groupRuns = @groupRunsRun := by
  funext fuel xs
  simp [groupRunsRun, groupRunsLoop_eq]

/-- **The instances as strided families**, checked: the greedy runs when they expand to exactly
the instance list, one family per instance otherwise. -/
def group (xs : List (List Nat × List Nat)) : List Family :=
  if expandAll (groupRuns xs.length xs) = xs then groupRuns xs.length xs
  else xs.map fun x => Family.one x.1 x.2

theorem expand_one (ins outs : List Nat) : (Family.one ins outs).expand = [(ins, outs)] := by
  simp [Family.expand, Family.one, Family.inWords, Family.outWords, portWord, Function.comp_def]

/-- **The families stand for exactly the instances, in order.** -/
theorem group_expand (xs : List (List Nat × List Nat)) : expandAll (group xs) = xs := by
  unfold group
  split
  · assumption
  · simp only [expandAll, List.flatMap_map, expand_one]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp

def ofArxBlock (b : ArxBlock) : CallBlock :=
  ⟨arxCo b.width b.prog, group b.instances⟩

def ofSlabArx (c : SlabArxCircuit) : Circuit := ⟨c.base, c.arx.map ofArxBlock⟩

theorem ofArxBlock_sat (b : ArxBlock) (w : Nat → BitVec 64) : (ofArxBlock b).Sat w ↔ b.Sat w := by
  unfold ofArxBlock ArxBlock.Sat
  rw [sat_iff_expand, group_expand]
  have e : ∀ l : List Nat, (l.map w).map (·.setWidth b.width) = l.map (low b.width w) := fun l => by
    simp [low, List.map_map, Function.comp_def]
  constructor
  · intro h x hx
    have := h x hx
    show x.2.map (low b.width w) = b.prog.eval (x.1.map (low b.width w))
    rw [← e, ← e]
    exact this
  · intro h x hx
    show (x.2.map w).map (·.setWidth b.width) = b.prog.eval ((x.1.map w).map (·.setWidth b.width))
    rw [e, e]
    exact h x hx

/-- **A slab circuit with arx blocks and its call form have the same satisfying witnesses.** -/
theorem ofSlabArx_sat (c : SlabArxCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (ofSlabArx c).Sat pubIo w ↔ c.Sat pubIo w := by
  unfold Circuit.Sat SlabArxCircuit.Sat ofSlabArx
  constructor
  · rintro ⟨hb, hc⟩
    exact ⟨hb, fun b hb' => (ofArxBlock_sat b w).1 (hc _ (List.mem_map.2 ⟨b, hb', rfl⟩))⟩
  · rintro ⟨hb, hc⟩
    refine ⟨hb, fun b hb' => ?_⟩
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb'
    exact (ofArxBlock_sat b0 w).2 (hc b0 hb0)

/-! ## Packed calls: two 32-bit values a word

`arxCoPacked prog` is the call of a 32-bit program whose ports hold two values a word: port `k`
holds value `2 k` in bits `0 .. 31` and value `2 k + 1` in bits `32 .. 63`, and every bit of a
port word is a value bit, so a port word is pinned whole. A program with an even number of inputs
and of outputs has `inputs / 2` and `outputs / 2` ports. A BLAKE3 compression is then 14 input
words (chaining value 4, message 8, the 64-bit counter, block length and flags) and 8 output
words; its message words are the 64-bit little-endian words of the bytes, and a root output word
holds four 16-bit lanes. `dsig_slab::slab_circuit` loads it under the tag `arx2` and wires port
`k` to the slot's values `2 k`, `2 k + 1` with 64-bit copies.

`packed_eval` is what a consumer uses: the output words' values are the program's evaluation at
the input words' values, so every theorem about `prog.eval` (`Blake3Arx`, `Sha256Arx`) applies to
the values `unpackList` reads off the port words. -/

/-- The word holding `lo` in bits `0 .. 31` and `hi` in bits `32 .. 63`. -/
def pack2 (lo hi : BitVec 32) : BitVec 64 := hi ++ lo

/-- Values two a word (a final odd value with a zero high half). -/
def packList : List (BitVec 32) → List (BitVec 64)
  | a :: b :: rest => pack2 a b :: packList rest
  | [a] => [pack2 a 0]
  | [] => []

/-- The two values every word holds, low half first. -/
def unpackList (ws : List (BitVec 64)) : List (BitVec 32) :=
  ws.flatMap fun (x : BitVec 64) => [x.setWidth 32, (x >>> 32).setWidth 32]

theorem pack2_lo (lo hi : BitVec 32) : (pack2 lo hi).setWidth 32 = lo := by
  unfold pack2; bv_decide

theorem pack2_hi (lo hi : BitVec 32) : ((pack2 lo hi) >>> 32).setWidth 32 = hi := by
  unfold pack2; bv_decide

theorem pack2_unpack (x : BitVec 64) : pack2 (x.setWidth 32) ((x >>> 32).setWidth 32) = x := by
  unfold pack2; bv_decide

/-- Unpacking a packed list of even length returns it. -/
theorem unpack_packList : ∀ vs : List (BitVec 32), vs.length % 2 = 0 → unpackList (packList vs) = vs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have ih := unpack_packList rest (by simp at h; omega)
    simp only [packList, unpackList, List.flatMap_cons] at ih ⊢
    rw [pack2_lo, pack2_hi, ih]
    rfl

/-- Every word list is the packing of its values. -/
theorem packList_unpack : ∀ ws : List (BitVec 64), packList (unpackList ws) = ws
  | [] => rfl
  | x :: ws => by
    have ih := packList_unpack ws
    simp only [unpackList, List.flatMap_cons] at ih ⊢
    simp only [List.cons_append, List.nil_append, packList, pack2_unpack]
    rw [ih]

/-- A 32-bit program whose ports hold two values a word (`inputs` and `outputs.length` even). -/
def arxCoPacked (prog : Arx.Prog 32) : Coprocessor where
  tag := "arx2"
  params := (Arx.encode prog).data.toList
  ins := prog.inputs / 2
  outs := prog.outputs.length / 2
  Rel := fun i o => o = packList (prog.eval (unpackList i))

/-- **The output words' values are the program at the input words' values** (an even number of
outputs; `arxCoPacked` is declared only for such programs). -/
theorem packed_eval (prog : Arx.Prog 32) (hout : prog.outputs.length % 2 = 0) (i o : List (BitVec 64)) :
    (arxCoPacked prog).Rel i o ↔ unpackList o = prog.eval (unpackList i) := by
  show o = packList _ ↔ _
  constructor
  · rintro rfl
    exact unpack_packList _ (by simpa [Arx.Prog.eval] using hout)
  · intro h
    rw [← h, packList_unpack]

/-- A packed block: the instances (port words) written as strided families. -/
def ofPackedBlock (prog : Arx.Prog 32) (instances : List (List Nat × List Nat)) : CallBlock :=
  ⟨arxCoPacked prog, group instances⟩

theorem ofPackedBlock_sat (prog : Arx.Prog 32) (hout : prog.outputs.length % 2 = 0)
    (instances : List (List Nat × List Nat)) (w : Nat → BitVec 64) :
    (ofPackedBlock prog instances).Sat w ↔
      ∀ x ∈ instances, unpackList (x.2.map w) = prog.eval (unpackList (x.1.map w)) := by
  unfold ofPackedBlock
  rw [sat_iff_expand, group_expand]
  exact forall₂_congr fun x _ => packed_eval prog hout _ _

/-- One SHA-256 compression as a packed call: words `0 .. 11` hold `H ++ M` two values a word,
words `12 .. 15` the compression two values a word, which are the public words. `arx-emit` writes
it as `sha256_one_block_packed.slcl`. -/
def sha256OneBlockPacked : Circuit where
  base := { numWords := 16, pubIoWords := (List.range 4).map (12 + ·), andRows := [] }
  calls := [ofPackedBlock Dsig.Curves.Sha256Arx.prog [(List.range 12, (List.range 4).map (12 + ·))]]

/-- **A satisfying witness of `sha256OneBlockPacked` has public words packing
`sha256Compress H M`**, for the `H`, `M` its words `0 .. 11` pack. -/
theorem sha256OneBlockPacked_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : sha256OneBlockPacked.Sat pubIo w) (H : Vector UInt32 8) (M : Vector UInt32 16)
    (hin : unpackList ((List.range 12).map w) = H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec) :
    unpackList pubIo = (Dsig.Emit.RealCrypto.sha256Compress H M).toList.map UInt32.toBitVec := by
  obtain ⟨⟨hlen, hpub, _⟩, hcalls⟩ := h
  have hb := (ofPackedBlock_sat _ (by decide) _ w).1 (hcalls _ (List.mem_singleton_self _)) _
    (List.mem_singleton_self _)
  have hio : pubIo = ((List.range 4).map (12 + ·)).map w := by
    simp only [sha256OneBlockPacked, List.length_map, List.length_range] at hlen
    apply List.ext_getElem (by simp [hlen])
    intro k h1 h2
    have := hpub k h1 (by simpa [sha256OneBlockPacked] using h2)
    simp only [sha256OneBlockPacked, List.getElem_map, List.getElem_range] at this ⊢
    exact this.symm
  rw [hio, hb, hin, Dsig.Curves.Sha256Arx.prog_eval]

/-- Two SHA-256 compressions of one program in one circuit, an `arx` block and an `arx2` block:
words `0 .. 23` and `24 .. 31` as in `SlabArx.sha256OneBlock`, words `32 .. 43` and `44 .. 47`
as in `sha256OneBlockPacked`; the public words are both blocks' outputs. `dsig_slab` proves the
two blocks' instances with one `ArxCo` (blocks of one program share it). `arx-emit` writes it as
`sha256_mixed_pair.slcl`. -/
def sha256MixedPair : Circuit where
  base := { numWords := 48, pubIoWords := (List.range 8).map (24 + ·) ++ (List.range 4).map (44 + ·),
            andRows := [] }
  calls := [⟨arxCo 32 Dsig.Curves.Sha256Arx.prog, [Family.one (List.range 24) ((List.range 8).map (24 + ·))]⟩,
    ofPackedBlock Dsig.Curves.Sha256Arx.prog [((List.range 12).map (32 + ·), (List.range 4).map (44 + ·))]]

/-- **Both blocks of `sha256MixedPair` compute SHA-256**: the low halves of words `24 .. 31` are
the program at the low halves of words `0 .. 23`, and words `44 .. 47` pack the program at the
values words `32 .. 43` pack. -/
theorem sha256MixedPair_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : sha256MixedPair.Sat pubIo w) :
    ((List.range 8).map (24 + ·)).map (fun i => (w i).setWidth 32) =
        Dsig.Curves.Sha256Arx.prog.eval ((List.range 24).map fun i => (w i).setWidth 32) ∧
      unpackList (((List.range 4).map (44 + ·)).map w) =
        Dsig.Curves.Sha256Arx.prog.eval (unpackList (((List.range 12).map (32 + ·)).map w)) := by
  obtain ⟨_, hcalls⟩ := h
  have ha := hcalls _ (List.mem_cons_self ..) _ (List.mem_singleton_self _) 0 (by decide)
  have hp := (ofPackedBlock_sat Dsig.Curves.Sha256Arx.prog (by decide)
    [((List.range 12).map (32 + ·), (List.range 4).map (44 + ·))] w).1
    (hcalls _ (by simp [sha256MixedPair])) _ (List.mem_singleton_self _)
  refine ⟨?_, hp⟩
  simpa [arxCo, Family.one, Family.inWords, Family.outWords, portWord, List.map_map,
    Function.comp_def] using ha

end Dsig.Compiler.SlabCall
