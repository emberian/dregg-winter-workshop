-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.PathKey
import Dreggference.Evm.SegSound

/-!
# A segment template's circuit as a function of the code

`segKey feats code start depth msize` is the circuit of the basic block of `code` at `start`,
lifted once from the symbolic segment entry (`Seg.segLift` on the code's own instruction table,
`exec` mode: no execution read) and lowered as a path (`specOf`, `lowerPath`). Where the block
reaches its cut, the lowered tree is the template's tree before the cut followed by `cutLeaf`,
which returns the words the segment publishes (`segOuts`: the handed-out stack words, then the
memory word at each written address); where the block ends the frame, it is the lifted tree.
Where the block has no template (the lift stops at an operand that must be a literal and is an
entry word, or the walk or the ending does not go through), the key is `noKey`, which no witness
satisfies.

`segKey_sound` holds for every code, start, depth and memory size; its proof takes the lift, the
walk and the plan apart as values of the computed `segPlan`, so the kernel evaluates no code: a
receiver that holds the code recomputes `segKey` with the compiled function.

**What is in the key besides the code and the start.** `depth`: the segment entry describes the
whole stack (`Match.stack`), so a template is stated for frame states whose stack has exactly
`depth` words; the tree does not depend on `depth` past the words the block reaches (`handedOut`
publishes only words above the untouched entry atoms), but no lemma here says so, so `depth`
stays an argument. `msize`: the lifter's memory model is a byte layout from a concrete size: the
entry memory is `msize / 32` atom words, memory expansion gas (`expCost σ.msize ..`) is computed
from the size, and a read past it is zero rather than an atom. Removing it needs memory at
computed addresses with a symbolic size (the read/write table), a change to `SymState.mem`,
`Match.mem`, `Tree.run` and the expansion charges.
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-- What a segment key is built from: the lowered tree, the cut where the block reaches one
(`none` where the block ends the frame), the tree's conditions, its branch-free path, the path's
circuit spec and its ending's data. -/
structure SegPlan where
  tree : Tree
  cut : Option Stuck
  conds : List (Expr × Bool)
  path : Tree
  spec : PathSpec
  data : Data

/-- Walk a branch-free tree, require an ending and plan it. -/
def planTree (t : Tree) (c : Option Stuck) : Option SegPlan :=
  match t.walk [] with
  | none => none
  | some (cs, t') =>
    match t'.ends with
    | none => none
    | some (_, d, _) => some ⟨t, c, cs, t', specOf cs t', d⟩

/-- Lift the block of `code` at `start` from the segment entry and plan it; `none` where the
block has no template. -/
def segPlan (feats : List Feature) (code : ByteArray) (start depth msize : Nat) : Option SegPlan :=
  match segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start depth msize with
  | .ok t => planTree t none
  | .error st => if st.why = .fuel then planTree (st.pre (cutLeaf st.state depth msize)) (some st) else none

theorem planTree_spec {t : Tree} {c : Option Stuck} {p : SegPlan} (h : planTree t c = some p) :
    p.tree = t ∧ p.cut = c ∧ t.walk [] = some (p.conds, p.path) ∧ p.spec = specOf p.conds p.path := by
  unfold planTree at h
  split at h
  · cases h
  · rename_i cs t' hw
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl, hw, rfl⟩

theorem segPlan_spec {feats : List Feature} {code : ByteArray} {start depth msize : Nat}
    {p : SegPlan} (h : segPlan feats code start depth msize = some p) :
    p.tree.walk [] = some (p.conds, p.path) ∧ p.spec = specOf p.conds p.path ∧
    match p.cut with
    | none => segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start depth msize = .ok p.tree
    | some st => segLift (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk start depth msize = .error st ∧
        p.tree = st.pre (cutLeaf st.state depth msize) := by
  unfold segPlan at h
  split at h
  · rename_i t ht
    obtain ⟨h1, h2, h3, h4⟩ := planTree_spec h
    refine ⟨h3 ▸ h1 ▸ rfl, h4, ?_⟩
    rw [h2]; exact h1 ▸ ht
  · rename_i st ht
    split at h
    · obtain ⟨h1, h2, h3, h4⟩ := planTree_spec h
      refine ⟨h1 ▸ h3, h4, ?_⟩
      rw [h2]; exact ⟨ht, h1⟩
    · cases h

/-- **The circuit of a segment template**: the path circuit of the plan, or `noKey`. -/
def segKey (feats : List Feature) (code : ByteArray) (start depth msize : Nat) : SlabCircuit :=
  match segPlan feats code start depth msize with
  | some p => SlabM.build (lowerPath p.spec)
  | none => noKey

/-- **A segment template's circuit, against Jaune's run, for every code, start, depth and memory
size.** If a witness satisfies `segKey feats code start depth msize` with public words `pubIo`, the
key was built from a plan `p` (the receiver recomputes it with `segPlan`), and for every
environment whose call runs `code` at a fork with the extensions `feats` and whose words are
`pubIo` (`KeyHyp`):
* the published outputs are the plan's outputs (`p.spec.outs`: the path's storage writes, then
  the words of its ending's data) read in that environment;
* the lowered tree runs as the planned branch-free path;
* where the block reaches its cut `st`, the lowered tree is the template's tree before the cut
  followed by `cutLeaf` (whose returned words are `segOuts st.state`: the handed-out stack words
  and the written memory words), and that template tree followed by any tree that describes the
  run from the cut describes the run from every frame state that is the segment entry (`Cont`);
* where the block ends the frame, the planned path describes the run from every such state.

Who discharges the hypotheses: `hsat` is the proof's verification; `env.ctx.code = code` and the
features that the frame runs the code the receiver keyed at the block's fork; `KeyHyp` what the
receiver checks of the published words: the atoms are the handed-in words (links to the
producing segments), the entry memory words (the read/write table), call data and context words
and the words observing instructions returned, the call data records (the frame's call data), its `defs` by `Env.withDefs`
(`defsHold_withDefs`); the continuation `k` by the next stage's statement (`Chain`). A frame
state is the segment entry when its stack is the `depth` handed-in words and its memory the
`msize / 32` table words (`link_match`, `entry_link`). -/
theorem segKey_sound {feats : List Feature} {code : ByteArray} {start depth msize : Nat}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (segKey feats code start depth msize).Sat pubIo w) :
    ∃ p, segPlan feats code start depth msize = some p ∧
      ∀ env : Env, env.ctx.code = code → (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo env →
        (∀ j e, p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval env).toNat) ∧
        (∀ e0, p.tree.run env e0 = p.path.run env e0) ∧
        match p.cut with
        | some st => p.tree = st.pre (cutLeaf st.state depth msize) ∧
            ∀ k, Cont env st.state k → Cont env (segEntry start depth msize) (st.pre k)
        | none => Cont env (segEntry start depth msize) p.path := by
  unfold segKey at hsat
  cases hp : segPlan feats code start depth msize with
  | none => rw [hp] at hsat; exact absurd hsat (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    refine ⟨p, rfl, ?_⟩
    intro env hcode hf hyp
    obtain ⟨hw, hspec, hcut⟩ := segPlan_spec hp
    have hcs : CondsCover p.spec p.conds := hspec ▸ specOf_cover p.conds p.path
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w p.spec) hsat
    generalize ((lowerPath p.spec).run SlabSt.empty).1 = pub at hpub hP
    have hvals : pubIo = pub.words.map (·.val w) := hpub
    subst hvals
    obtain ⟨hrun, hconc⟩ := path_run_concl hw p.spec hcs pub.words pub.len_eq hP env hyp.defs
      hyp.atoms hyp.reads hyp.cds
    have hc : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
      hcode ▸ codeTable_reads env.ctx.code
    have hcfg : (keyCfg feats code).Holds env.ctx := hcode ▸ keyCfg_holds hf
    refine ⟨fun j e hj => ?_, hrun, ?_⟩
    · rw [← linsVal_chunk w pub.words]
      exact hconc.outs e _ (mkIns_of_get hj)
    · cases hpc : p.cut with
      | some st =>
        rw [hpc] at hcut
        exact ⟨hcut.2, fun k hk => seg_cut hcfg hc hcut.1 k hk⟩
      | none =>
        rw [hpc] at hcut
        intro s hs
        have hag := seg_ends hcfg hc hcut s hs
        rwa [hrun] at hag

/-- The plan's outputs are the path's storage writes (key, then value) and the words of its
ending's data. -/
theorem segPlan_outs {feats : List Feature} {code : ByteArray} {start depth msize : Nat}
    {p : SegPlan} (h : segPlan feats code start depth msize = some p) :
    p.spec.outs = outsOf p.path := by
  rw [(segPlan_spec h).2.1]; rfl

end Dreggference.Evm.Seg
