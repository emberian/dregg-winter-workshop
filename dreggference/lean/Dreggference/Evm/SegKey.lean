-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PathKey
import Dreggference.Evm.SegSound
import Dreggference.Evm.NodeMemo

/-!
# A segment template's circuit as a function of the code

`segKey feats code start` is the circuit of the basic block of `code` at `start`, lifted once
from the symbolic segment entry at the depth the block reaches (`segDepth`) (`Seg.segLift` on the code's own instruction table,
`exec` mode: no execution read) and lowered as a path (`specOf`, `lowerPath`). Where the block
reaches its cut, the lowered tree is the template's tree before the cut followed by `cutLeaf`,
which returns the words the segment publishes (`segOuts`: the computed stack words, then the
computed words of its memory records); where the block ends the frame, it is the lifted tree.
Where the block has no template (the lift stops at an operand that must be a literal and is an
entry word, or the walk or the ending does not go through), the key is `noKey`, which no witness
satisfies.

`segKey_sound` holds for every code and start, and its statement serves every frame state at the
block with at least `segDepth` stack words (and room below the 1024-word limit for the block); its proof takes the lift, the
walk and the plan apart as values of the computed `segPlan`, so the kernel evaluates no code: a
receiver that holds the code recomputes `segKey` with the compiled function.

**The key is the code and the start pc.** The template is lifted at the depth the block reaches;
a deeper entry gives the same tree with the deeper words untouched below the stack
(`seg_cut_deep`, `seg_ends_deep`), and every frame state with that many words is an entry
(`entry_match`). The entry memory and its size are the environment's snapshot (`Mem.entry`,
`Size.entry`), so the memory size is not in the key: expansion is charged on the size term.
Where the block reaches its cut, the path's ending returns exactly `cutData` (checked by the plan),
so the published words are the path's storage writes followed by `segOuts` (`segPlan_outs_cut`),
and every word of the stack at the cut is its route's word (`route_eval`).
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## The memory a template writes

A template publishes its memory accesses in the form of the frame's read/write table, each at its
own time in program order. Its reads are records (`Plan.mems`): a read of its entry memory, or of
that memory after some of its writes where the read's form is undecided against a write (the plan
makes such a read a record of the memory up to that write, `Mem.planWords`), so the table, not the
circuit, resolves what the forms do not decide. Its writes are records too: for each write, oldest
first (`memWrites`), and each aligned word the write covers (`winDs`), the word's address
(`addrWord`) and its word after the write (`recWord` of the memory with that write: the written
bytes where they cover the word, else merged in the circuit with the word beneath, `memWordW`).
Literal and handed-in record words are routed, not published (`segOuts` publishes the computed
ones, `pubWords`).

Each write's records are checked in its stage (`PathSpec.ostg`, `segStg`): the pass that reads only
the records of memories at most as many writes over the entry as the write is (`Loads.upTo`), so
the write's words are right whenever the reads before it are (`segKey_staged`). That is the order
the table's times give: a segment's operations are its reads of the memory with `k` writes, then
its write `k + 1`, for `k = 0, 1, ...` (`Seg.instSteps`).

The circuit checks every write base that is not zero to be below `2^128` with its offset in the
template's shape (`MemShape.off`; `memBases`, three rows each, in the stage of the first write at that
base: `PathSpec.bases`, `baseStg`), and a write's records are at the aligned words its bytes cover from
the base less its offset (`wBase`, `wDs`), so the record addresses are aligned and exactly cover the
written words; a template
whose cut memory is not over its entry memory, whose literal record displacements are not below
`2^127`, or that reads a memory that is not one of its cut memory's prefixes, has no key (`cutOk`,
`recsOk`); a template that ends the frame reads only its entry memory (`snapOk`). -/

/-- The memory a memory's writes are over. -/
def memRoot : Mem → Mem
  | .write h _ _ _ => memRoot h
  | h => h

/-- The displacements from its base of the aligned words a write of `d` at displacement `o` covers
(none for an empty write). -/
def winDs (o : Nat) (d : Data) : List Nat :=
  if d.size = 0 then [] else (List.range (winCount (o % 32) d.size)).map fun k => 32 * (o / 32) + 32 * k

/-- The base a write's records are at: the aligned word of its base, the base less its offset in
the template's shape (`alignB`, `MemShape.off`). -/
def wBase (sp : MemShape) (c : Expr) : Expr := alignB c (sp.off c)

/-- The displacements of a write's records from `wBase`: the aligned words its bytes cover from
the base's offset plus its own displacement. -/
def wDs (sp : MemShape) (c : Expr) (o : Nat) (d : Data) : List Nat := winDs (sp.off c + o) d

/-- The writes of a memory over its root, oldest first, each with the memory it is over. -/
def memWrites : Mem → List (Mem × Expr × Nat × Data)
  | .write h c o d => memWrites h ++ [(h, c, o, d)]
  | _ => []

/-- The memory a write of `memWrites` makes. -/
def wMem (w : Mem × Expr × Nat × Data) : Mem := .write w.1 w.2.1 w.2.2.1 w.2.2.2

/-- The memories of a memory's prefixes: its root, then after each write, oldest first. -/
def memPrefixes : Mem → List Mem
  | .write h c o d => memPrefixes h ++ [.write h c o d]
  | .zero => [.zero]
  | .entry b => [.entry b]
  | .copy h c s o l => [.copy h c s o l]

/-- The address word of the aligned word of form `(c, o)`. -/
def addrWord (c : Expr) (o : Nat) : Expr :=
  match c with
  | .lit 0 => .lit o
  | c => if o = 0 then c else .op2 .add c (.lit o)

/-- The word of form `(c, D)` of a memory, read off its writes where their forms decide it: the
newest write at the base `c` that overlaps it covers it (its 32 bytes there), else none. -/
def readOff : Mem → Expr → Nat → Option Expr
  | .write h' c' o' d', c, D =>
    if c'.beqP c then
      if D + 32 ≤ o' ∨ o' + d'.size ≤ D then readOff h' c D
      else if o' ≤ D ∧ D + 32 ≤ o' + d'.size then some (wordOf (d'.slice (D - o') 32))
      else none
    else none
  | _, _, _ => none

/-- The word of form `(c, D)` of the memory `h`. -/
def recWord (h : Mem) (c : Expr) (D : Nat) : Expr :=
  (readOff h c D).getD (.word (.mem h c D 32 .nil))

/-- One write's records: for each aligned word it covers, its address word and its word after the
write. -/
def writeRecs (sp : MemShape) (w : Mem × Expr × Nat × Data) : List (Expr × Expr) :=
  (wDs sp w.2.1 w.2.2.1 w.2.2.2).map fun D =>
    (addrWord (wBase sp w.2.1) D, recWord (wMem w) (wBase sp w.2.1) D)

/-- **The memory write records of a cut**: each write's records, oldest write first. -/
def memRecs (sp : MemShape) (h : Mem) : List (Expr × Expr) := (memWrites h).flatMap (writeRecs sp)

/-- The record words in order: each record's address, then its word. -/
def memFlat (sp : MemShape) (h : Mem) : List Expr := (memRecs sp h).flatMap fun r => [r.1, r.2]

/-- The record words with the stage of their write (the number of writes before it). -/
def memFlatS (sp : MemShape) (h : Mem) : List (Expr × Nat) :=
  (memWrites h).flatMap fun w => (writeRecs sp w).flatMap fun r => [(r.1, w.1.depth), (r.2, w.1.depth)]

/-- The least stage of `e` in `l`. -/
def minStage (l : List (Expr × Nat)) (e : Expr) : Nat :=
  match l.filter (·.1.beqP e) with
  | [] => 0
  | x :: xs => xs.foldl (fun m y => min m y.2) x.2

def isZeroBase : Expr → Bool
  | .lit 0 => true
  | _ => false

/-- The bases of a memory's nonempty writes that are not zero, each once. -/
def memBases : Mem → List Expr
  | .write h c _ d =>
    let l := memBases h
    if d.size = 0 ∨ isZeroBase c = true ∨ l.any (·.beqP c) = true then l else l ++ [c]
  | _ => []

/-- The bases of the nonempty writes that are not zero, with the stage of their write. -/
def memBasesS (h : Mem) : List (Expr × Nat) :=
  (memWrites h).filterMap fun w =>
    if w.2.2.2.size = 0 ∨ isZeroBase w.2.1 = true then none else some (w.2.1, w.1.depth)

/-- The stage of each base of `memBases`: its first write's. -/
def baseStg (h : Mem) : List Nat := (memBases h).map (minStage (memBasesS h))

/-- A cut memory the frame's table can take: over the entry memory, its literal displacements below
`2^127`. -/
def cutOk (sp : MemShape) (h : Mem) : Bool :=
  decide (memRoot h = .entry 0) && (memWrites h).all fun w => (wDs sp w.2.1 w.2.2.1 w.2.2.2).all fun D => D + 32 < 2 ^ 127

/-- Every memory record, and every range request, is a read of one of the cut memory's prefixes. -/
def recsOk (P : PathSpec) (h : Mem) : Bool :=
  (P.plan.mems.all fun x => match (memPrefixes h)[x.1.depth]? with
    | some h' => h'.beqP x.1
    | none => false) &&
  (P.plan.reqs.all fun x => match (memPrefixes h)[x.1.depth]? with
    | some h' => h'.beqP x.1
    | none => false)

/-- The memory records and range requests read the template's own entry memory. -/
def snapOk (P : PathSpec) : Bool := P.plan.mems.all (·.1.beqP (.entry 0)) && P.plan.reqs.all (·.1.beqP (.entry 0))

/-- **The words a template publishes at its cut**: the computed stack words (`pubWords`), then the
computed words of its memory records. -/
def segOuts (sp : MemShape) (σ : SymState) (depth : Nat) : List Expr :=
  pubWords 0 depth σ.stack ++ pubWords 0 depth (memFlat sp σ.mem)

/-- The stage of each output of a template that reaches its cut with `nw` storage writes: the
storage writes and stack words in the last pass, each memory record word in the stage of its first
write. -/
def segStg (sp : MemShape) (σ : SymState) (depth nw : Nat) : List (Option Nat) :=
  List.replicate (2 * nw + (pubWords 0 depth σ.stack).length) none ++
    (pubWords 0 depth (memFlat sp σ.mem)).map fun e => some (minStage (memFlatS sp σ.mem) e)

/-- `segStg`, compiled: the staged record words (`memFlatS`) computed once, not once per output
word (a cut memory with a write of `n` words otherwise costs `n` times its records). -/
def segStgC (sp : MemShape) (σ : SymState) (depth nw : Nat) : List (Option Nat) :=
  let fl := memFlatS sp σ.mem
  List.replicate (2 * nw + (pubWords 0 depth σ.stack).length) none ++
    (pubWords 0 depth (memFlat sp σ.mem)).map fun e => some (minStage fl e)

@[csimp] theorem segStg_eq_segStgC : @segStg = @segStgC := rfl

/-- The leaf a template ends with at its cut: it returns the published words (so that the path
lowering outputs them). -/
def cutLeaf (sp : MemShape) (σ : SymState) (depth : Nat) : Tree :=
  let out := segOuts sp σ depth
  .ret (out.foldr (fun e d => Data.cons e d) Data.nil) (32 * out.length)

/-- What a segment key is built from: the lowered tree, the cut where the block reaches one
(`none` where the block ends the frame), the tree's conditions, its branch-free path, the path's
circuit spec and its ending's data. -/
structure SegPlan where
  /-- The depth the template is lifted at (`segDepth`). -/
  depth : Nat
  tree : Tree
  cut : Option Stuck
  conds : List (Expr × Bool)
  /-- The cut memory's write bases (`memBases`; none where the block ends the frame), which the
  circuit checks to be multiples of 32 below `2^128` (`PathSpec.bases`). -/
  mbases : List Expr
  path : Tree
  spec : PathSpec
  data : Data

/-- The data a template returns at its cut (`cutLeaf`). -/
def cutData (sp : MemShape) (σ : SymState) (depth : Nat) : Data := (segOuts sp σ depth).foldr (fun e d => Data.cons e d) Data.nil

/-- The spec of a template's path that reaches its cut `st`: records at writes, staged records. -/
def cutSpec (sp : MemShape) (cs : List (Expr × Bool)) (t' : Tree) (st : Stuck) (depth : Nat) : PathSpec :=
  specOf cs t' (memBases st.state.mem) true (segStg sp st.state depth t'.allWrites.length) (baseStg st.state.mem) sp

/-- The sides a template's path takes at its branches: past a branch one of whose sides is an
exceptional halt that no gas avoids (`.invalid`: `RETURNDATACOPY` past the end of the return data,
`rdCopy`, `rdCopyR`), the other side; the path stops at any other branch (`Tree.walk` then has no
path). The condition of each branch taken is a condition of the template's circuit (`CondsCover`),
so an instance whose run halts there has no witness. -/
def _root_.Dreggference.Evm.Sym.Tree.lanes : Tree → List Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k
  | .extcopy _ _ _ k | .call _ _ _ _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k
  | .callR _ _ _ _ _ k | .guard _ _ k => k.lanes
  | .branch _ .invalid z => false :: z.lanes
  | .branch _ nz .invalid => true :: nz.lanes
  | _ => []

/-- Walk a tree along its lanes (`Tree.lanes`), require an ending and plan it; at a cut, require
that the path ends with the cut's data. -/
def planTree (sp : MemShape) (depth : Nat) (t : Tree) (c : Option Stuck) : Option SegPlan :=
  match t.walk t.lanes with
  | none => none
  | some (cs, t') =>
    match t'.ends with
    | none => none
    | some (_, d, _) =>
      match c with
      | none => if snapOk (specOf cs t' [] false [] [] sp) then some ⟨depth, t, c, cs, [], t', specOf cs t' [] false [] [] sp, d⟩ else none
      | some st =>
        if d = cutData sp st.state depth ∧ cutOk sp st.state.mem = true ∧
            recsOk (cutSpec sp cs t' st depth) st.state.mem = true then
          some ⟨depth, t, c, cs, memBases st.state.mem, t', cutSpec sp cs t' st depth, d⟩
        else none

/-- Lift the block of `code` at `start` from the segment entry and plan it; `none` where the
block has no template. -/
def segPlan (feats : List Feature) (code : ByteArray) (start : Nat) (sp : MemShape) : Option SegPlan :=
  let depth := segDepth (codeTable code).getOp start
  match segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start depth with
  | .ok t => planTree sp depth t none
  | .error st => if st.why = .fuel then planTree sp depth (st.pre (cutLeaf sp st.state depth)) (some st) else none

theorem planTree_spec {sp : MemShape} {depth : Nat} {t : Tree} {c : Option Stuck} {p : SegPlan}
    (h : planTree sp depth t c = some p) :
    p.depth = depth ∧ p.tree = t ∧ p.cut = c ∧ t.walk t.lanes = some (p.conds, p.path) ∧
      (CondsCover p.spec p.conds ∧ p.spec.bases = p.mbases ∧ p.spec.outs = outsOf p.path) ∧
      (∃ o n, p.path.ends = some (o, p.data, n)) ∧
      (c = none → p.mbases = [] ∧ snapOk p.spec = true) ∧
      ∀ st, c = some st → p.data = cutData p.spec.shape st.state depth ∧ p.mbases = memBases st.state.mem ∧
        p.spec = cutSpec p.spec.shape p.conds p.path st depth ∧ cutOk p.spec.shape st.state.mem = true ∧
        recsOk p.spec st.state.mem = true := by
  unfold planTree at h
  split at h
  · cases h
  · rename_i cs t' hw
    split at h
    · cases h
    · rename_i o d n he
      split at h
      · split at h
        · rename_i hs
          cases h
          exact ⟨rfl, rfl, rfl, hw, ⟨specOf_cover cs t' [] false [] [] sp, rfl, rfl⟩, ⟨o, n, he⟩, (fun _ => ⟨rfl, hs⟩),
            (fun st h => by cases h)⟩
        · cases h
      · split at h
        · rename_i st hd
          cases h
          exact ⟨rfl, rfl, rfl, hw, ⟨specOf_cover cs t' _ _ _ _ _, rfl, rfl⟩,
            ⟨o, n, he⟩, (fun h => by cases h), (fun st' h => by cases h; exact ⟨hd.1, rfl, rfl, hd.2.1, hd.2.2⟩)⟩
        · cases h

/-- A plan's spec carries the shape it was planned with. -/
theorem planTree_shape {sp : MemShape} {depth : Nat} {t : Tree} {c : Option Stuck} {p : SegPlan}
    (h : planTree sp depth t c = some p) : p.spec.shape = sp := by
  unfold planTree at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · split at h
        · cases h; rfl
        · cases h

theorem segPlan_spec {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {p : SegPlan} (h : segPlan feats code start sp = some p) :
    p.depth = segDepth (codeTable code).getOp start ∧
    p.tree.walk p.tree.lanes = some (p.conds, p.path) ∧
    (CondsCover p.spec p.conds ∧ p.spec.bases = p.mbases ∧ p.spec.outs = outsOf p.path) ∧
    (∃ o n, p.path.ends = some (o, p.data, n)) ∧ True ∧
    match p.cut with
    | none => segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start p.depth = .ok p.tree ∧
        p.mbases = [] ∧ snapOk p.spec = true
    | some st => segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start p.depth = .error st ∧
        st.why = .fuel ∧ p.tree = st.pre (cutLeaf p.spec.shape st.state p.depth) ∧ p.data = cutData p.spec.shape st.state p.depth ∧
        (p.mbases = memBases st.state.mem ∧ p.spec = cutSpec p.spec.shape p.conds p.path st p.depth) ∧
        (cutOk p.spec.shape st.state.mem = true ∧ recsOk p.spec st.state.mem = true) := by
  unfold segPlan at h
  dsimp only at h
  split at h
  · rename_i t ht
    obtain ⟨h0, h1, h2, h3, h4, h5, hn, -⟩ := planTree_spec h
    refine ⟨h0, h3 ▸ h1 ▸ rfl, h4, h5, trivial, ?_⟩
    rw [h2, h0]; exact ⟨h1 ▸ ht, hn rfl⟩
  · rename_i st ht
    split at h
    · rename_i hf
      obtain ⟨h0, h1, h2, h3, h4, h5, -, h6⟩ := planTree_spec h
      refine ⟨h0, h1 ▸ h3, h4, h5, trivial, ?_⟩
      obtain ⟨hd, hm, hsp, hok, hr⟩ := h6 st rfl
      have h1' : p.tree = st.pre (cutLeaf p.spec.shape st.state (segDepth (codeTable code).getOp start)) := by rw [planTree_shape h]; exact h1
      rw [h2, h0]; exact ⟨ht, hf, h1', hd, ⟨hm, hsp⟩, ⟨hok, hr⟩⟩
    · cases h

theorem segPlan_shape {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {p : SegPlan} (h : segPlan feats code start sp = some p) : p.spec.shape = sp := by
  unfold segPlan at h
  dsimp only at h
  split at h
  · exact planTree_shape h
  · split at h
    · exact planTree_shape h
    · cases h

/-- **The circuit of a segment template**: the key of the plan's path circuit (`keyOf`: Keccak-f
permutations as `keccak-f1600` calls, then linear elimination), or `noKey`. A function of the code
and the start pc. -/
def segKey (feats : List Feature) (code : ByteArray) (start : Nat) (sp : MemShape) : Dsig.Compiler.SlabCall.Circuit :=
  match segPlan feats code start sp with
  | some p => keyOf (SlabM.build (lowerPath p.spec))
  | none => ⟨noKey, []⟩

/-- **The path circuit of a segment template**: `lowerPath` of its plan's spec (`noKey` where the
block has no template). Its key `segKey` is this circuit with its Keccak-f permutations as calls,
eliminated; a witness of the key gives one of the path circuit (`segPath_of_key`), and so does a
witness of a stack of its instances (`SegStack.stack_sat`). The segment theorems start from it. -/
def segPath (feats : List Feature) (code : ByteArray) (start : Nat) (sp : MemShape) : SlabCircuit :=
  match segPlan feats code start sp with
  | some p => SlabM.build (lowerPath p.spec)
  | none => noKey

/-- A witness of a template's key gives a witness of its path circuit on the same public words. -/
theorem segPath_of_key {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (segKey feats code start sp).Sat pubIo w) :
    ∃ w', (segPath feats code start sp).Sat pubIo w' := by
  unfold segKey at hsat
  unfold segPath
  cases hp : segPlan feats code start sp with
  | none =>
    rw [hp] at hsat
    exact absurd ((Dsig.Compiler.SlabCall.Circuit.sat_base _ _ _).1 hsat) (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    exact keyOf_carries _ pubIo _ (fun w h => ⟨w, h⟩) w hsat

/-- **A segment template's circuit, against Jaune's run, for every code and start.** If a witness
satisfies the template's path circuit `segPath feats code start sp` with public words `pubIo`, the key was built from a plan `p`
(the receiver recomputes it with `segPlan`), lifted at `p.depth = segDepth` of the code's table,
and for every environment whose call runs `code` at a fork with the extensions `feats` and whose
words are `pubIo` (`KeyHyp`):
* the published outputs are the plan's outputs (`p.spec.outs`: the path's storage writes, then
  the words of its ending's data) read in that environment;
* the lowered tree runs as the planned branch-free path;
* where the block reaches its cut `st` (a fuel stop), the lowered tree is the template's tree
  before the cut followed by `cutLeaf` and the path returns exactly `cutData` (so the outputs end
  with `segOuts p.spec.shape st.state p.depth`: the computed stack words, then the computed words of the memory
  records), the cut memory's write bases are multiples of 32 below `2^128` (`memBases`); and for every
  `k` with `p.depth + k + blockLen ≤ 1024`, the template tree followed by any tree that describes
  the run from the cut state with the `k` deeper entry words below its stack describes the run
  from every frame state that is the entry with `p.depth + k` words (`Cont`);
* where the block ends the frame, the planned path describes the run from every entry with
  `p.depth + k` words.

Who discharges the hypotheses: `hsat` is the proof's verification (of the key, through
`segPath_of_key`, or of a stack of the template's instances, through `SegStack.stack_sat`); `env.ctx.code = code` and the
features that the frame runs the code the receiver keyed at the block's fork; `KeyHyp` what the
receiver checks of the published words: the atoms are the handed-in words (links to the
producing segments, read through the producer's route map: `link_drop`), the entry memory
words (the read/write table), call data and context words and the words observing instructions
returned, the call data records (the frame's call data), its `defs` by `Env.withDefs`
(`defsHold_withDefs`); the room `p.depth + k + blockLen ≤ 1024` by the frame's stack depth at the
block; the continuation by the next stage's statement (`SegChain.chain_cont`). A frame state with
`p.depth + k` stack words is the segment entry in the environment built from it (`entry_match`). -/
theorem segKey_sound {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (segPath feats code start sp).Sat pubIo w) :
    ∃ p, segPlan feats code start sp = some p ∧ p.depth = segDepth (codeTable code).getOp start ∧
      ∀ env : Env, env.ctx.code = code → (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo env →
        (∀ j e, p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval env).toNat) ∧
        (∀ e0, p.tree.run env e0 = p.path.run env e0) ∧
        match p.cut with
        | some st => p.tree = st.pre (cutLeaf p.spec.shape st.state p.depth) ∧ p.data = cutData p.spec.shape st.state p.depth ∧
            (∀ c ∈ memBases st.state.mem, (c.eval env).toNat % 32 = p.spec.shape.off c ∧ (c.eval env).toNat < 2 ^ 128) ∧
            ∀ k, p.depth + k + blockLen (codeTable code).getOp start ≤ 1024 → ∀ kt,
              Cont env (st.state.extend (extAtoms 0 p.depth k)) kt →
              Cont env (segEntry start (p.depth + k)) (st.pre kt)
        | none => ∀ k, p.depth + k + blockLen (codeTable code).getOp start ≤ 1024 →
            Cont env (segEntry start (p.depth + k)) p.path := by
  unfold segPath at hsat
  cases hp : segPlan feats code start sp with
  | none =>
    rw [hp] at hsat
    exact absurd hsat (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    obtain ⟨hd, hw, ⟨hcs, hbs, -⟩, -, -, hcut⟩ := segPlan_spec hp
    refine ⟨p, rfl, hd, ?_⟩
    intro env hcode hf hyp
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w p.spec) hsat
    generalize ((lowerPath p.spec).run SlabSt.empty).1 = pub at hpub hP
    have hvals : pubIo = pub.words.map (·.val w) := hpub
    subst hvals
    obtain ⟨hrun, hconc⟩ := path_run_concl hw p.spec hcs pub.words pub.len_eq hP env hyp.defs
      hyp.atoms hyp.reads hyp.cds hyp.mems hyp.reqs
    have hc : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
      hcode ▸ codeTable_reads env.ctx.code
    have hcfg : (keyCfg feats code).Holds env.ctx := hcode ▸ keyCfg_holds hf
    refine ⟨fun j e hj => ?_, hrun, ?_⟩
    · rw [← linsVal_chunk w pub.words]
      exact hconc.outs e _ (mkIns_of_get hj)
    · cases hpc : p.cut with
      | some st =>
        rw [hpc] at hcut
        obtain ⟨hl, hfuel, ht, hdata, ⟨hm, -⟩, -⟩ := hcut
        have hb : p.spec.bases = memBases st.state.mem := by rw [hbs, hm]
        exact ⟨ht, hdata, fun c hc => hconc.bases c (hb ▸ hc),
          fun k hroom kt hk => seg_cut_deep hcfg hc hl hfuel hroom kt hk⟩
      | none =>
        rw [hpc] at hcut
        intro k hroom s hs
        have hag := seg_ends_deep hcfg hc hcut.1 hroom s hs
        rwa [hrun] at hag

/-- `KeyHyp` but for the memory records and range requests: the definitions, atoms, storage reads
and call data records. -/
structure KeyRest (P : PathSpec) (pubIo : List (BitVec 64)) (env : Env) : Prop where
  defs : DefsHold env P.defs
  atoms : ∀ j e, P.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat
  reads : ∀ j, j < P.nl →
    (env.store (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j)
  cds : CdsHold P pubIo env

theorem KeyRest.hyp {P : PathSpec} {pubIo : List (BitVec 64)} {env : Env} (r : KeyRest P pubIo env)
    (m : MemsHold P pubIo env) (q : ReqsHold P pubIo env) : KeyHyp P pubIo env :=
  ⟨r.defs, r.atoms, r.reads, r.cds, m, q⟩

/-- **A segment template's staged checks.** If a witness satisfies the template's path circuit `segPath feats code start sp` with
public words `pubIo`, the key was built from the plan `p`, and for every environment whose call runs
`code` at a fork with the extensions `feats`, whose words pass the receiver's checks but for the
memory records (`KeyRest`), and every `T`: if the memory records of memories at most `T` writes over
the entry are right (`MemsHoldTo`), then every published output of stage at most `T` (the records of
the writes after which at most `T` writes come before, `segStg`) is its expression's value, and every
base of stage at most `T` is a multiple of 32 below `2^128`.

Who discharges the hypotheses: `hsat` the proof's verification (of the key through
`segPath_of_key`, or of a stack of instances through `SegStack.stack_sat`); the code and features as for
`segKey_sound`; `KeyRest` the receiver's links, call data and storage checks; `MemsHoldTo` the
frame's read/write table for the accesses before the stage's write (`Seg.chain_mems`). -/
theorem segKey_staged {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (segPath feats code start sp).Sat pubIo w) :
    ∃ p, segPlan feats code start sp = some p ∧
      ∀ env : Env, KeyRest p.spec pubIo env → ∀ T, MemsHoldTo p.spec pubIo env T →
        ReqsHoldTo p.spec pubIo env T →
        (∀ (j s : Nat) (e : Expr), p.spec.ostg[j]?.join = some s → s ≤ T → p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval env).toNat) ∧
        (∀ (j s : Nat) (c : Expr), p.spec.bstg[j]? = some s → s ≤ T → p.spec.bases[j]? = some c →
          (c.eval env).toNat % 32 = p.spec.shape.off c ∧ (c.eval env).toNat < 2 ^ 128) := by
  unfold segPath at hsat
  cases hp : segPlan feats code start sp with
  | none =>
    rw [hp] at hsat
    exact absurd hsat (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    refine ⟨p, rfl, ?_⟩
    intro env hr T hm hq
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_staged w p.spec) hsat
    generalize ((lowerPath p.spec).run SlabSt.empty).1 = pub at hpub hP
    have hvals : pubIo = pub.words.map (·.val w) := hpub
    subst hvals
    have hc := path_staged p.spec pub.words pub.len_eq hP env T hr.defs hr.atoms hr.reads hr.cds hm hq
    refine ⟨fun j s e hj hs he => ?_, hc.bases⟩
    rw [← linsVal_chunk w pub.words]
    exact hc.outs j s e hj hs he

theorem cutData_toList (sp : MemShape) (σ : SymState) (depth : Nat) : (cutData sp σ depth).toList = segOuts sp σ depth := by
  unfold cutData
  induction segOuts sp σ depth with
  | nil => rfl
  | cons e l ih => simp [Data.toList, ih]

/-- The plan's outputs are the path's storage writes (key, then value) and the words of its
ending's data. -/
theorem segPlan_outs {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {p : SegPlan} (h : segPlan feats code start sp = some p) :
    p.spec.outs = outsOf p.path :=
  (segPlan_spec h).2.2.1.2.2

/-- **At a cut, the published words end with `segOuts`**: the path's storage writes (key, then
value), then the computed stack words (`pubWords`) and the computed memory record words. So `pubWords`' word `i`
is output `2 * (number of writes) + i`, which `segKey_sound` gives as a published word. -/
theorem segPlan_outs_cut {feats : List Feature} {code : ByteArray} {start : Nat} {sp : MemShape}
    {p : SegPlan} {st : Stuck} (h : segPlan feats code start sp = some p) (hc : p.cut = some st) :
    p.spec.outs = (p.path.allWrites.flatMap fun (k, v) => [k, v]) ++ segOuts p.spec.shape st.state p.depth := by
  obtain ⟨-, -, -, ⟨o, n, he⟩, -, hcut⟩ := segPlan_spec h
  rw [hc] at hcut
  rw [segPlan_outs h]
  unfold outsOf
  rw [he, hcut.2.2.2.1]
  simp [cutData_toList]

/-! ## A template's shape words

The shape of an instance is the template's variant for the offsets of its computed memory bases in
their aligned words. It names a few words of the template (`shapeWords`) with their offsets in the
instance's run; the offset of every base is then decided from the bases' form (`lowFive`), and the
circuit checks each base against it (`checkBaseW`). Two instances share a key when their templates
and the offsets of the named words agree. The theorems hold for every shape; this choice only
decides which variant an instance is proved against. -/

/-- A computed memory base added to the bases found (`acc.1`), unless it is a literal or there. -/
def addBase (b : Expr) (acc : List Expr × List Expr) : List Expr × List Expr :=
  match b with
  | .lit _ => acc
  | _ => if acc.1.any (·.beqP b) then acc else (acc.1 ++ [b], acc.2)

mutual
/-- The computed memory bases in an expression graph, each once (`acc.1`), with the nodes visited
(`acc.2`, pointer equality first). -/
partial def exprBases (e : Expr) (acc : List Expr × List Expr) : List Expr × List Expr :=
  if acc.2.any (·.beqP e) then acc else
  let acc := (acc.1, e :: acc.2)
  match e with
  | .arg b _ => exprBases b acc
  | .op1 _ a => exprBases a acc
  | .op2 _ a b => exprBases b (exprBases a acc)
  | .op3 _ a b c => exprBases c (exprBases b (exprBases a acc))
  | .keccak d | .word d => dataBases d acc
  | .load h k => storeBases h (exprBases k acc)
  | .keccakR h x l => memBasesIn h (exprBases l (exprBases x acc))
  | _ => acc
partial def dataBases : Data → List Expr × List Expr → List Expr × List Expr
  | .nil, acc => acc
  | .cons x xs, acc | .part x _ _ xs, acc => dataBases xs (exprBases x acc)
  | .cd b _ _ xs, acc => dataBases xs (exprBases b acc)
  | .lit _ xs, acc | .rd _ _ _ xs, acc | .zeros _ xs, acc => dataBases xs acc
  | .mem h b _ _ xs, acc => dataBases xs (memBasesIn h (addBase b (exprBases b acc)))
partial def storeBases : Store → List Expr × List Expr → List Expr × List Expr
  | .init, acc => acc
  | .write h k v, acc => storeBases h (exprBases v (exprBases k acc))
partial def memBasesIn : Mem → List Expr × List Expr → List Expr × List Expr
  | .write h c _ d, acc => memBasesIn h (dataBases d (addBase c (exprBases c acc)))
  | .copy h c _ o l, acc => memBasesIn h (exprBases l (exprBases o (exprBases c acc)))
  | _, acc => acc
end

/-- The words to name so that `lowFiveF f` decides `e`: none where it decides it already; through a
sum, difference, product or conjunction, its operands' (a conjunction or product with an operand of
residue zero needs none); through a left shift by a literal, the shifted word's; else `e` itself. -/
def needWords : Nat → Expr → List Expr
  | 0, e => if (lowFiveF 0 [] e).isSome then [] else [e]
  | f + 1, e =>
    if (lowFiveF (f + 1) [] e).isSome then [] else
    match e with
    | .op2 .add a b | .op2 .sub a b | .op2 .mul a b | .op2 .and a b => needWords f a ++ needWords f b
    | .op2 .shl (.lit _) b => needWords f b
    | _ => [e]

/-- The computed memory bases of a planned path: the checked bases themselves (`PathSpec.bases`,
the cut memory's write bases, which no read of the path need reach), and the bases inside its
outputs, conditions, definitions, record writes and checked bases (the reads' bases and those of
the writes of the memories they read). -/
def specBases (P : PathSpec) : List Expr :=
  let roots := P.outs ++ P.conds.map (·.1) ++ P.defs.map (·.2) ++ P.fins ++ P.bases
  (P.bases.foldl (fun acc b => addBase b acc) (roots.foldl (fun acc e => exprBases e acc) ([], []))).1

/-- The computed memory bases of a template tree's path (planned with the empty shape) and the
words its shape names for them (`needWords` of each, each once); none where the tree has no walk. -/
def shapeWordsOf (depth : Nat) (t : Tree) (c : Option Stuck) : List Expr × List Expr :=
  match t.walk t.lanes with
  | none => ([], [])
  | some (cs, t') =>
    let P := match c with
      | none => specOf cs t'
      | some st => cutSpec [] cs t' st depth
    let bs := specBases P
    (bs, bs.foldl (fun ws b => (needWords 12 b).foldl (fun ws e => addP ws e) ws) [])

/-- **The words a template's shape names**, for the block of `code` at `start` (`shapeWordsOf`). -/
def shapeWords (feats : List Feature) (code : ByteArray) (start : Nat) : List Expr :=
  let depth := segDepth (codeTable code).getOp start
  match segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start depth with
  | .ok t => (shapeWordsOf depth t none).2
  | .error st => if st.why = .fuel then (shapeWordsOf depth (st.pre (cutLeaf [] st.state depth)) (some st)).2 else []

/-! ### The values of several words, each node read once

`Expr.eval` reads an expression as a tree, and a memory byte through every write over it: a write
base that is itself a word of the memory beneath (`mload(0x40)` after symbolic writes) is evaluated
again for every byte read through its write, so the cost of a word is exponential in how deep its
bases nest. `evals` is the list of values; what runs (`evalsC`) keeps the value of each expression
node, the bytes of each byte string and its size, for the one call (`Dreggference.Evm.NodeMemo`). -/

/-- The tables of one `evalsC` call: expression values, byte strings, their sizes. -/
structure EvalMemo (env : Env) where
  e : AddrTable (Expr.eval env) := {}
  d : AddrTable (fun d => (Data.bytes env d).toArray) := {}
  n : AddrTable Data.size := {}

/-- `Data.size`, each byte string once. -/
def sizeM (env : Env) (d : Data) : Calc (EvalMemo env) d.size :=
  memo Data.size (·.n) (fun t f => { t with n := f t.n }) d (.pure d.size)

private theorem append_pieces (acc : Array UInt8) (l m : List UInt8) :
    acc ++ l ++ m.toArray = acc ++ (l ++ m).toArray := by
  apply Array.toList_inj.mp; simp

mutual
/-- `Expr.eval`, each node once. -/
def evalM (env : Env) (e : Expr) : Calc (EvalMemo env) (e.eval env) :=
  memo (Expr.eval env) (·.e) (fun t f => { t with e := f t.e }) e <|
    match e with
    | .lit n => .pure n.toU256 (by rw [Expr.eval])
    | .arg b off => (evalM env b).map (fun x => Bytes.toU256 (env.ctx.calldata.sliceD (x.toNat + off) 32 0))
        (by rw [Expr.eval])
    | .env x => .pure (x.read env.ctx) (by rw [Expr.eval])
    | .obs i => .pure (env.obs i) (by rw [Expr.eval])
    | .op1 o a => (evalM env a).map (o.fn env.ctx) (by rw [Expr.eval])
    | .op2 o a b => (evalM env a).map2 o.fn (evalM env b) (by rw [Expr.eval])
    | .op3 o a b c => (evalM env a).map3 o.fn (evalM env b) (evalM env c) (by rw [Expr.eval])
    | .keccak ws => (bytesM env ws).map (fun x => Bytes.keccak x.toList) (by rw [Expr.eval])
    | .load h x => (evalM env x).bind fun x hx => (loadM env h x).map id (by rw [Expr.eval, hx]; rfl)
    | .word d => (bytesM env d).map (fun x => Bytes.toU256 x.toList) (by rw [Expr.eval])
    | .rdsize j => .pure (env.rd j).length.toU256 (by rw [Expr.eval])
    | .keccakR h x l => (evalM env x).bind fun x hx => (evalM env l).bind fun l hl =>
        (Calc.pushFrom _ (fun j => byteM env h j) l.toNat x.toNat (Array.mkEmpty l.toNat)).map
          (fun x => Bytes.keccak x.toList) (by rw [Expr.eval, hx, hl]; simp [List.range'_eq_map_range, Function.comp_def])
/-- `Data.bytes` of a byte string, once per string. -/
def bytesM (env : Env) (d : Data) : Calc (EvalMemo env) (d.bytes env).toArray :=
  memo (fun d => (Data.bytes env d).toArray) (·.d) (fun t f => { t with d := f t.d }) d <|
    (bytesGo env d #[]).map id (by simp)
/-- The bytes of the pieces of `d` after `acc`. -/
def bytesGo (env : Env) : (d : Data) → (acc : Array UInt8) → Calc (EvalMemo env) (acc ++ (d.bytes env).toArray)
  | .nil, acc => .pure acc (by simp [Data.bytes])
  | .cons w ws, acc => (evalM env w).bind fun x hx =>
      (bytesGo env ws (acc ++ x.toBytes)).map id (by rw [Data.bytes, ← append_pieces, ← hx]; rfl)
  | .part x s l ws, acc => (evalM env x).bind fun x hx =>
      (bytesGo env ws (acc ++ x.toBytes.sliceD s l 0)).map id (by rw [Data.bytes, ← append_pieces, ← hx]; rfl)
  | .cd b o l ws, acc => (evalM env b).bind fun x hx =>
      (bytesGo env ws (acc ++ env.ctx.calldata.sliceD (x.toNat + o) l 0)).map id (by rw [Data.bytes, ← append_pieces, ← hx]; rfl)
  | .lit bs ws, acc => (bytesGo env ws (acc ++ bs)).map id (by rw [Data.bytes, ← append_pieces]; rfl)
  | .rd j o l ws, acc => (bytesGo env ws (acc ++ (env.rd j).sliceD o l 0)).map id (by rw [Data.bytes, ← append_pieces]; rfl)
  | .zeros l ws, acc => (bytesGo env ws (acc ++ List.replicate l (0 : UInt8))).map id (by rw [Data.bytes, ← append_pieces]; rfl)
  | .mem h c o l ws, acc => (evalM env c).bind fun x hx =>
      (Calc.pushFrom _ (fun j => byteM env h j) l (x.toNat + o) acc).bind fun acc' ha =>
      (bytesGo env ws acc').map id
        (by simp [Data.bytes, ha, hx, List.range'_eq_map_range, Function.comp_def])
/-- `Store.eval` at the key `x`. -/
def loadM (env : Env) : (h : Store) → (x : U256) → Calc (EvalMemo env) (h.eval env x)
  | .init, x => .pure (env.store x) (by rw [Store.eval])
  | .write h k v, x => (evalM env k).bind fun y hy =>
      if hx : x = y then (evalM env v).map id (by simp [Store.eval, hx, hy])
      else (loadM env h x).map id (by simp [Store.eval, ← hy, hx])
/-- `Mem.byte`. -/
def byteM (env : Env) : (h : Mem) → (j : Nat) → Calc (EvalMemo env) (h.byte env j)
  | .zero, _ => .pure 0 (by rw [Mem.byte])
  | .entry b, j => .pure (env.mem b j) (by rw [Mem.byte])
  | .write h c o d, j => (evalM env c).bind fun x hx => (sizeM env d).bind fun n hn =>
      if hj : x.toNat + o ≤ j ∧ j < x.toNat + o + n then
        (bytesM env d).map (fun bs => bs.getD (j - (x.toNat + o)) 0)
          (by rw [Mem.byte, Data.length_bytes, ← hx, ← hn, ite_eq_left hj]; simp [Array.getD_eq_getD_getElem?])
      else (byteM env h j).map id (by rw [Mem.byte, Data.length_bytes, ← hx, ← hn, ite_eq_right hj]; rfl)
  | .copy h c s o l, j => (evalM env c).bind fun x hx => (evalM env l).bind fun n hn =>
      if hj : x.toNat ≤ j ∧ j < x.toNat + s.count env n.toNat then
        (evalM env o).bind fun y hy =>
          match s with
          | .mem => (byteM env h (y.toNat + (j - x.toNat))).map id
              (by rw [Mem.byte, ← hx, ← hn, ← hy, ite_eq_left hj]; rfl)
          | .cd => .pure (env.ctx.calldata.getD (y.toNat + (j - x.toNat)) 0)
              (by rw [Mem.byte, ← hx, ← hn, ← hy, ite_eq_left hj]; rfl)
          | .code => .pure (env.ctx.code.byteD (y.toNat + (j - x.toNat)))
              (by rw [Mem.byte, ← hx, ← hn, ← hy, ite_eq_left hj]; rfl)
          | .rd i => .pure ((env.rd i).getD (y.toNat + (j - x.toNat)) 0)
              (by rw [Mem.byte, ← hx, ← hn, ← hy, ite_eq_left hj]; rfl)
          | .out i => .pure ((env.rd i).getD (y.toNat + (j - x.toNat)) 0)
              (by rw [Mem.byte, ← hx, ← hn, ← hy, ite_eq_left hj]; rfl)
      else (byteM env h j).map id (by rw [Mem.byte, ← hx, ← hn, ite_eq_right hj]; rfl)
end

/-- The values of `es`, over one memo. -/
def evalsM (env : Env) : (es : List Expr) → Calc (EvalMemo env) (es.map (·.eval env))
  | [] => .pure []
  | e :: es => (evalM env e).map2 List.cons (evalsM env es)

/-- **The values of the words `es`** in `env`. -/
def evals (env : Env) (es : List Expr) : List U256 := es.map (·.eval env)

/-- `evals`, as it is compiled. -/
def evalsC (env : Env) (es : List Expr) : List U256 := (evalsM env es).run {}

@[csimp] theorem evals_eq_evalsC : @evals = @evalsC := by
  funext env es; exact (Calc.run_eq _ _).symm

/- Words read through three writes whose bases are words of the memory beneath (the first write is
at byte 0x40, so the later bases read it), a Keccak-256 of a range across them, a storage word
through a write: the compiled `evals` gives `Expr.eval`'s values. -/
#guard
  let env : Env := { ctx := default, store := fun k => k + 7, obs := fun i => (64 + 4 * i).toU256,
                     mem := fun _ j => (j % 251).toUInt8 }
  let fp (h : Mem) : Expr := .word (.mem h (.lit 0x40) 0 32 .nil)
  let h1 : Mem := .write (.entry 0) (.obs 0) 0 (.cons (.obs 1) .nil)
  let h2 : Mem := .write h1 (.op2 .add (fp h1) (.lit 4)) 0 (.cons (.op2 .add (.obs 2) (fp h1)) .nil)
  let h3 : Mem := .write h2 (fp h2) 3 (.part (.obs 3) 1 20 (.lit [1, 2, 3] .nil))
  let es : List Expr := [fp h3, .word (.mem h3 (.obs 0) 2 32 .nil), .keccak (.mem h3 (fp h2) 0 40 .nil),
    .load (.write .init (.obs 1) (fp h3)) (.obs 1), .op2 .add (fp h3) (fp h3)]
  evals env es == es.map (·.eval env) && (fp h1).eval env == (.obs 1 : Expr).eval env

/-- An instance's shape: the template's shape words with their offsets in the instance's
environment. -/
def shapeIn (ws : List Expr) (env : Env) : MemShape := ws.map fun e => (e, (e.eval env).toNat % 32)

/-- `shapeIn`, compiled: the words' values by `evals`. -/
def shapeInC (ws : List Expr) (env : Env) : MemShape :=
  (ws.zip (evals env ws)).map fun p => (p.1, p.2.toNat % 32)

@[csimp] theorem shapeIn_eq_shapeInC : @shapeIn = @shapeInC := by
  funext ws env
  unfold shapeIn shapeInC evals
  induction ws with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/- `MSTORE` at the handed-in word, then a `JUMPDEST`: the block's only computed base is the write's,
which no read reaches, and its shape names that word. -/
#guard (shapeWords [] ⟨#[0x52, 0x5b, 0x00]⟩ 0).length == 1 &&
  (shapeWords [] ⟨#[0x52, 0x5b, 0x00]⟩ 0).any (·.beqP (.obs 0))

end Dreggference.Evm.Seg
