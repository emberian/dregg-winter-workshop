-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PathKey
import Dreggference.Evm.SegSound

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

/-! ## The memory a template leaves at its cut

At its cut a template publishes its memory writes in the form of the frame's read/write table: one
record per aligned word it wrote (`memRecs`), the word's address (`addrWord`) and its word at the cut
(`recWord`). Words are told apart by form, a base expression (`.lit 0` for base zero) and a
displacement; a word whose form recurs is one record. The word at the cut is read off the writes
where their forms decide it (`readOff`: the newest write at the same base that covers the whole word
gives that word, a literal or handed-in word or a computed one; one disjoint from it is passed over),
else it is the memory's word (`Expr.word` of a `Data.mem` read), which the circuit computes from the
entry words it reads and the bytes written (`memWordW`). Literal and handed-in record words are routed,
not published (`segOuts` publishes the computed ones, `pubWords`).

The circuit checks every write base that is not zero to be a multiple of 32 below `2^128`
(`memConds`, two conditions per base), so the record addresses are aligned and exactly cover the
written words; a template whose cut memory is not over its entry memory, whose literal record
displacements are not below `2^127`, or that reads an entry snapshot other than its own, has no key
(`memOk`). -/

/-- The memory a memory's writes are over. -/
def memRoot : Mem → Mem
  | .write h _ _ _ => memRoot h
  | h => h

/-- The displacements from its base of the aligned words a write of `d` at displacement `o` covers
(none for an empty write). -/
def winDs (o : Nat) (d : Data) : List Nat :=
  if d.size = 0 then [] else (List.range (winCount (o % 32) d.size)).map fun k => 32 * (o / 32) + 32 * k

/-- `l` with the forms `(c, D)` for `D` in `ds` appended, each unless it is there. -/
def addForms (c : Expr) (l : List (Expr × Nat)) (ds : List Nat) : List (Expr × Nat) :=
  ds.foldl (fun l D => if l.any (fun f => f.1.beqP c && f.2 == D) then l else l ++ [(c, D)]) l

/-- The aligned words the writes of a memory cover, oldest write first, each once by form (base
expression, displacement). -/
def memForms : Mem → List (Expr × Nat)
  | .write h c o d => addForms c (memForms h) (winDs o d)
  | _ => []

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

/-- The word of form `(c, D)` of the memory `h` at the cut. -/
def recWord (h : Mem) (c : Expr) (D : Nat) : Expr :=
  (readOff h c D).getD (.word (.mem h c D 32 .nil))

/-- **The memory records at a cut**: for each aligned word written, its address word and its word. -/
def memRecs (h : Mem) : List (Expr × Expr) :=
  (memForms h).map fun f => (addrWord f.1 f.2, recWord h f.1 f.2)

/-- The record words in order: each record's address, then its word. -/
def memFlat (h : Mem) : List Expr := (memRecs h).flatMap fun r => [r.1, r.2]

def isZeroBase : Expr → Bool
  | .lit 0 => true
  | _ => false

/-- The bases of a memory's nonempty writes that are not zero, each once. -/
def memBases : Mem → List Expr
  | .write h c _ d =>
    let l := memBases h
    if d.size = 0 ∨ isZeroBase c = true ∨ l.any (·.beqP c) = true then l else l ++ [c]
  | _ => []

/-- **The conditions on the write bases**: each is a multiple of 32 (`31 AND c` is zero) below
`2^128`. -/
def memConds (h : Mem) : List (Expr × Bool) :=
  (memBases h).flatMap fun c => [(.op2 .and (.lit 31) c, false), (.op2 .lt c (.lit (2 ^ 128)), true)]

/-- A cut memory the frame's table can take: over the entry memory, its literal displacements below
`2^127`. -/
def cutOk (h : Mem) : Bool :=
  decide (memRoot h = .entry 0) && (memForms h).all fun f => f.2 + 32 < 2 ^ 127

/-- The entry memory records read the template's own snapshot. -/
def snapOk (P : PathSpec) : Bool := P.plan.mems.all (·.1 == 0)

/-- **The words a template publishes at its cut**: the computed stack words (`pubWords`), then the
computed words of its memory records. -/
def segOuts (σ : SymState) (depth : Nat) : List Expr :=
  pubWords 0 depth σ.stack ++ pubWords 0 depth (memFlat σ.mem)

/-- The leaf a template ends with at its cut: it returns the published words (so that the path
lowering outputs them). -/
def cutLeaf (σ : SymState) (depth : Nat) : Tree :=
  let out := segOuts σ depth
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
  /-- The conditions on the cut memory's write bases (`memConds`; none where the block ends the
  frame), checked beside `conds`. -/
  mconds : List (Expr × Bool)
  path : Tree
  spec : PathSpec
  data : Data

/-- The data a template returns at its cut (`cutLeaf`). -/
def cutData (σ : SymState) (depth : Nat) : Data := (segOuts σ depth).foldr (fun e d => Data.cons e d) Data.nil

/-- Walk a branch-free tree, require an ending and plan it; at a cut, require that the path ends
with the cut's data. -/
def planTree (depth : Nat) (t : Tree) (c : Option Stuck) : Option SegPlan :=
  match t.walk [] with
  | none => none
  | some (cs, t') =>
    match t'.ends with
    | none => none
    | some (_, d, _) =>
      match c with
      | none => if snapOk (specOf cs t') then some ⟨depth, t, c, cs, [], t', specOf cs t', d⟩ else none
      | some st =>
        if d = cutData st.state depth ∧ cutOk st.state.mem = true ∧
            snapOk (specOf (cs ++ memConds st.state.mem) t') = true then
          some ⟨depth, t, c, cs, memConds st.state.mem, t', specOf (cs ++ memConds st.state.mem) t', d⟩
        else none

/-- Lift the block of `code` at `start` from the segment entry and plan it; `none` where the
block has no template. -/
def segPlan (feats : List Feature) (code : ByteArray) (start : Nat) : Option SegPlan :=
  let depth := segDepth (codeTable code).getOp start
  match segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start depth with
  | .ok t => planTree depth t none
  | .error st => if st.why = .fuel then planTree depth (st.pre (cutLeaf st.state depth)) (some st) else none

theorem planTree_spec {depth : Nat} {t : Tree} {c : Option Stuck} {p : SegPlan}
    (h : planTree depth t c = some p) :
    p.depth = depth ∧ p.tree = t ∧ p.cut = c ∧ t.walk [] = some (p.conds, p.path) ∧
      p.spec = specOf (p.conds ++ p.mconds) p.path ∧ (∃ o n, p.path.ends = some (o, p.data, n)) ∧
      snapOk p.spec = true ∧ (c = none → p.mconds = []) ∧
      ∀ st, c = some st → p.data = cutData st.state depth ∧ p.mconds = memConds st.state.mem ∧
        cutOk st.state.mem = true := by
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
          exact ⟨rfl, rfl, rfl, hw, by simp, ⟨o, n, he⟩, hs, (fun _ => rfl), (fun st h => by cases h)⟩
        · cases h
      · split at h
        · rename_i st hd
          cases h
          exact ⟨rfl, rfl, rfl, hw, rfl, ⟨o, n, he⟩, hd.2.2, (fun h => by cases h),
            (fun st' h => by cases h; exact ⟨hd.1, rfl, hd.2.1⟩)⟩
        · cases h

theorem segPlan_spec {feats : List Feature} {code : ByteArray} {start : Nat}
    {p : SegPlan} (h : segPlan feats code start = some p) :
    p.depth = segDepth (codeTable code).getOp start ∧
    p.tree.walk [] = some (p.conds, p.path) ∧ p.spec = specOf (p.conds ++ p.mconds) p.path ∧
    (∃ o n, p.path.ends = some (o, p.data, n)) ∧ snapOk p.spec = true ∧
    match p.cut with
    | none => segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start p.depth = .ok p.tree ∧
        p.mconds = []
    | some st => segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start p.depth = .error st ∧
        st.why = .fuel ∧ p.tree = st.pre (cutLeaf st.state p.depth) ∧ p.data = cutData st.state p.depth ∧
        p.mconds = memConds st.state.mem ∧ cutOk st.state.mem = true := by
  unfold segPlan at h
  dsimp only at h
  split at h
  · rename_i t ht
    obtain ⟨h0, h1, h2, h3, h4, h5, hs, hn, -⟩ := planTree_spec h
    refine ⟨h0, h3 ▸ h1 ▸ rfl, h4, h5, hs, ?_⟩
    rw [h2, h0]; exact ⟨h1 ▸ ht, hn rfl⟩
  · rename_i st ht
    split at h
    · rename_i hf
      obtain ⟨h0, h1, h2, h3, h4, h5, hs, -, h6⟩ := planTree_spec h
      refine ⟨h0, h1 ▸ h3, h4, h5, hs, ?_⟩
      obtain ⟨hd, hm, hok⟩ := h6 st rfl
      rw [h2, h0]; exact ⟨ht, hf, h1, hd, hm, hok⟩
    · cases h

/-- **The circuit of a segment template**: the key of the plan's path circuit (`keyOf`: Keccak-f
permutations as `keccak-f1600` calls, then linear elimination), or `noKey`. A function of the code
and the start pc. -/
def segKey (feats : List Feature) (code : ByteArray) (start : Nat) : Dsig.Compiler.SlabCall.Circuit :=
  match segPlan feats code start with
  | some p => keyOf (SlabM.build (lowerPath p.spec))
  | none => ⟨noKey, []⟩

/-- **A segment template's circuit, against Jaune's run, for every code and start.** If a witness
satisfies `segKey feats code start` with public words `pubIo`, the key was built from a plan `p`
(the receiver recomputes it with `segPlan`), lifted at `p.depth = segDepth` of the code's table,
and for every environment whose call runs `code` at a fork with the extensions `feats` and whose
words are `pubIo` (`KeyHyp`):
* the published outputs are the plan's outputs (`p.spec.outs`: the path's storage writes, then
  the words of its ending's data) read in that environment;
* the lowered tree runs as the planned branch-free path;
* where the block reaches its cut `st` (a fuel stop), the lowered tree is the template's tree
  before the cut followed by `cutLeaf` and the path returns exactly `cutData` (so the outputs end
  with `segOuts st.state p.depth`: the computed stack words, then the computed words of the memory
  records), the cut memory's write bases are multiples of 32 below `2^128` (`memConds`); and for every
  `k` with `p.depth + k + blockLen ≤ 1024`, the template tree followed by any tree that describes
  the run from the cut state with the `k` deeper entry words below its stack describes the run
  from every frame state that is the entry with `p.depth + k` words (`Cont`);
* where the block ends the frame, the planned path describes the run from every entry with
  `p.depth + k` words.

Who discharges the hypotheses: `hsat` is the proof's verification; `env.ctx.code = code` and the
features that the frame runs the code the receiver keyed at the block's fork; `KeyHyp` what the
receiver checks of the published words: the atoms are the handed-in words (links to the
producing segments, read through the producer's route map: `link_drop`), the entry memory
words (the read/write table), call data and context words and the words observing instructions
returned, the call data records (the frame's call data), its `defs` by `Env.withDefs`
(`defsHold_withDefs`); the room `p.depth + k + blockLen ≤ 1024` by the frame's stack depth at the
block; the continuation by the next stage's statement (`SegChain.chain_cont`). A frame state with
`p.depth + k` stack words is the segment entry in the environment built from it (`entry_match`). -/
theorem segKey_sound {feats : List Feature} {code : ByteArray} {start : Nat}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (segKey feats code start).Sat pubIo w) :
    ∃ p, segPlan feats code start = some p ∧ p.depth = segDepth (codeTable code).getOp start ∧
      ∀ env : Env, env.ctx.code = code → (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo env →
        (∀ j e, p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval env).toNat) ∧
        (∀ e0, p.tree.run env e0 = p.path.run env e0) ∧
        match p.cut with
        | some st => p.tree = st.pre (cutLeaf st.state p.depth) ∧ p.data = cutData st.state p.depth ∧
            CondsHold env (memConds st.state.mem) ∧
            ∀ k, p.depth + k + blockLen (codeTable code).getOp start ≤ 1024 → ∀ kt,
              Cont env (st.state.extend (extAtoms 0 p.depth k)) kt →
              Cont env (segEntry start (p.depth + k)) (st.pre kt)
        | none => ∀ k, p.depth + k + blockLen (codeTable code).getOp start ≤ 1024 →
            Cont env (segEntry start (p.depth + k)) p.path := by
  unfold segKey at hsat
  cases hp : segPlan feats code start with
  | none =>
    rw [hp] at hsat
    exact absurd ((Dsig.Compiler.SlabCall.Circuit.sat_base _ _ _).1 hsat) (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    obtain ⟨hd, hw, hspec, -, -, hcut⟩ := segPlan_spec hp
    refine ⟨p, rfl, hd, ?_⟩
    refine keyOf_carries _ pubIo _ (fun w hsat => ?_) w hsat
    intro env hcode hf hyp
    have hcov : CondsCover p.spec (p.conds ++ p.mconds) := hspec ▸ specOf_cover (p.conds ++ p.mconds) p.path
    have hcs : CondsCover p.spec p.conds := fun env hc hdf c hm => hcov env hc hdf c (List.mem_append_left _ hm)
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w p.spec) hsat
    generalize ((lowerPath p.spec).run SlabSt.empty).1 = pub at hpub hP
    have hvals : pubIo = pub.words.map (·.val w) := hpub
    subst hvals
    obtain ⟨hrun, hconc⟩ := path_run_concl hw p.spec hcs pub.words pub.len_eq hP env hyp.defs
      hyp.atoms hyp.reads hyp.cds hyp.mems
    have hc : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
      hcode ▸ codeTable_reads env.ctx.code
    have hcfg : (keyCfg feats code).Holds env.ctx := hcode ▸ keyCfg_holds hf
    refine ⟨fun j e hj => ?_, hrun, ?_⟩
    · rw [← linsVal_chunk w pub.words]
      exact hconc.outs e _ (mkIns_of_get hj)
    · cases hpc : p.cut with
      | some st =>
        rw [hpc] at hcut
        obtain ⟨hl, hfuel, ht, hdata, hm, -⟩ := hcut
        exact ⟨ht, hdata, fun c hc => hcov env hconc.conds hyp.defs c (List.mem_append_right _ (hm ▸ hc)),
          fun k hroom kt hk => seg_cut_deep hcfg hc hl hfuel hroom kt hk⟩
      | none =>
        rw [hpc] at hcut
        intro k hroom s hs
        have hag := seg_ends_deep hcfg hc hcut.1 hroom s hs
        rwa [hrun] at hag

theorem cutData_toList (σ : SymState) (depth : Nat) : (cutData σ depth).toList = segOuts σ depth := by
  unfold cutData
  induction segOuts σ depth with
  | nil => rfl
  | cons e l ih => simp [Data.toList, ih]

/-- The plan's outputs are the path's storage writes (key, then value) and the words of its
ending's data. -/
theorem segPlan_outs {feats : List Feature} {code : ByteArray} {start : Nat}
    {p : SegPlan} (h : segPlan feats code start = some p) :
    p.spec.outs = outsOf p.path := by
  rw [(segPlan_spec h).2.2.1]; rfl

/-- **At a cut, the published words end with `segOuts`**: the path's storage writes (key, then
value), then the computed stack words (`pubWords`) and the computed memory record words. So `pubWords`' word `i`
is output `2 * (number of writes) + i`, which `segKey_sound` gives as a published word. -/
theorem segPlan_outs_cut {feats : List Feature} {code : ByteArray} {start : Nat}
    {p : SegPlan} {st : Stuck} (h : segPlan feats code start = some p) (hc : p.cut = some st) :
    p.spec.outs = (p.path.allWrites.flatMap fun (k, v) => [k, v]) ++ segOuts st.state p.depth := by
  obtain ⟨-, -, -, ⟨o, n, he⟩, -, hcut⟩ := segPlan_spec h
  rw [hc] at hcut
  rw [segPlan_outs h]
  unfold outsOf
  rw [he, hcut.2.2.2.1]
  simp [cutData_toList]

end Dreggference.Evm.Seg
