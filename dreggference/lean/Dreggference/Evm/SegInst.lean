-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SegKey
import Dreggference.Evm.SymRename

/-!
# One template, every instance

The instance of a segment template at atom base `b` (`segEntryAt b`) is the template's entry
shifted by `b` (`segEntry_rename`), so its lift is the template's lift shifted (`Sym.lift_rename`,
`segLiftAt_rename`). `segKey_inst`: a witness of `segKey feats code start` whose public words the
receiver checks against an instance's environment read at base `b` (`KeyHyp` under
`env.comap (b + ·)`) gives, in the frame's environment `env`, the instance's outputs (the
template's outputs shifted), its lift (the template's lift shifted), and the instance's
statement against Jaune's run for every deeper entry (`seg_cut_deep`, `seg_ends_deep` at base `b`).
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-- **An instance entry is the template entry shifted.** -/
theorem segEntry_rename (b pc depth : Nat) : (segEntry pc depth).rename (b + ·) = segEntryAt b pc depth := by
  simp [segEntry, segEntryAt, SymState.rename, stackAtoms, Expr.rename, Mem.rename, Size.rename,
    Store.rename]

/-- **An instance's lift is the template's lift shifted.** -/
theorem segLiftAt_rename (cfg : Cfg) (getOp : Nat → Option Jaune.Op) (jumpOk : Nat → Bool) (b start depth : Nat) :
    RnR b (segLift cfg getOp jumpOk start depth) (segLiftAt cfg getOp jumpOk b start depth) := by
  have := lift_rename b cfg getOp jumpOk (blockLen getOp start) (segEntry start depth)
  rwa [segEntry_rename] at this

/-- **A template's key serves every instance.** If a witness satisfies `segKey feats code start`
with public words `pubIo`, then for the plan `p` it was built from and for every atom base `b` and
every environment `env` of a frame that runs `code` at a fork with `feats`, where the receiver
checks the published words against the instance's environment read at base `b`
(`KeyHyp p.spec pubIo (env.comap (b + ·))`):
* the published outputs are the plan's outputs shifted by `b`, read in `env`;
* where the block reaches its cut `st`, the instance's lift stops at `st` shifted (`st'`, whose
  tree before the cut maps shifted continuations to the template's tree shifted), and for every
  `k` with room, the instance's tree before the cut followed by any tree that describes the run
  from its cut state with `k` deeper words describes the run from the instance entry
  `segEntryAt b start (p.depth + k)`;
* where the block ends the frame, the template's tree shifted describes the run from every such
  instance entry.

Who discharges the hypotheses: `hsat` is the proof's verification; the code and the features as
for `segKey_sound`; `KeyHyp` under `env.comap (b + ·)` is the receiver's check of the instance's
published words: its handed-in words `env.obs (b + j)` (the links), its entry memory snapshot
`env.mem b` (the read/write table), the words its own observing instructions returned
`env.obs (b + ownBase + i)`; the room by the frame's stack depth at the block. -/
theorem segKey_inst {feats : List Feature} {code : ByteArray} {start : Nat}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (segKey feats code start).Sat pubIo w) :
    ∃ p, segPlan feats code start = some p ∧ p.depth = segDepth (codeTable code).getOp start ∧
      ∀ (b : Nat) (env : Env), env.ctx.code = code →
        (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo (env.comap (b + ·)) →
        (∀ j e, p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = ((e.rename (b + ·)).eval env).toNat) ∧
        match p.cut with
        | some st => ∃ st', segLiftAt (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk
              b start p.depth = .error st' ∧ st'.state = st.state.rename (b + ·) ∧
            (∀ kt, st'.pre (kt.rename (b + ·)) = (st.pre kt).rename (b + ·)) ∧
            ∀ k, p.depth + k + blockLen (codeTable code).getOp start ≤ 1024 → ∀ kt,
              Cont env (st'.state.extend (extAtoms b p.depth k)) kt →
              Cont env (segEntryAt b start (p.depth + k)) (st'.pre kt)
        | none => ∀ k, p.depth + k + blockLen (codeTable code).getOp start ≤ 1024 →
            Cont env (segEntryAt b start (p.depth + k)) (p.tree.rename (b + ·)) := by
  obtain ⟨p, hp, hd, hall⟩ := segKey_sound hsat
  refine ⟨p, hp, hd, fun b env hcode hf hyp => ?_⟩
  have hcode' : (env.comap (b + ·)).ctx.code = code := hcode
  obtain ⟨hout, -, -⟩ := hall (env.comap (b + ·)) hcode' hf hyp
  have hc : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
    hcode ▸ codeTable_reads env.ctx.code
  have hcfg : (keyCfg feats code).Holds env.ctx := hcode ▸ keyCfg_holds hf
  refine ⟨fun j e hj => by rw [hout j e hj, Expr.eval_rename], ?_⟩
  obtain ⟨-, -, -, -, hcut⟩ := segPlan_spec hp
  have hr := segLiftAt_rename (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk b start p.depth
  cases hpc : p.cut with
  | some st =>
    rw [hpc] at hcut
    obtain ⟨hl, hfuel, -, -⟩ := hcut
    rw [hl] at hr
    obtain ⟨st', hst', hf', -, hs', hpre⟩ := hr hfuel
    exact ⟨st', hst', hs', hpre, fun k hroom kt hk => seg_cut_deep hcfg hc hst' hf' hroom kt hk⟩
  | none =>
    rw [hpc] at hcut
    rw [hcut] at hr
    intro k hroom
    exact seg_ends_deep hcfg hc hr hroom

end Dreggference.Evm.Seg
