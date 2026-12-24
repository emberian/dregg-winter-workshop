-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegKey
import Dreggference.Evm.SymRename

/-!
# One template, every instance

The instance of a segment template at atom base `b` (`segEntryAt b`) is the template's entry
shifted by `b` (`segEntry_rename`), so its lift is the template's lift shifted (`Sym.lift_rename`,
`segLiftAt_rename`). `segKey_inst`: a witness of `segKey feats code start ex sp` whose public words the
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
theorem segLiftAt_rename (cfg : Cfg) (getOp : Nat → Option Jaune.Op) (jumpOk : Nat → Bool) (b start depth : Nat)
    (x : Span) : RnR b (segLift cfg getOp jumpOk start depth x) (segLiftAt cfg getOp jumpOk b start depth x) := by
  have := Span.lift_rename b cfg getOp jumpOk x (segEntry start depth)
  rwa [segEntry_rename] at this

/-- **A template's key serves every instance.** If a witness satisfies the template's path circuit `segPath feats code start ex sp`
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

Who discharges the hypotheses: `hsat` is the proof's verification (of the key, through
`segPath_of_key`, or of a stack of the template's instances, through `SegStack.stack_sat`); the code and the features as
for `segKey_sound`; `KeyHyp` under `env.comap (b + ·)` is the receiver's check of the instance's
published words: its handed-in words `env.obs (b + j)` (the links), its entry memory snapshot
`env.mem b` (the read/write table), the words its own observing instructions returned
`env.obs (b + ownBase + i)`; the room by the frame's stack depth at the block. -/
theorem segKey_inst {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Extent} {sp : MemShape}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (segPath feats code start ex sp).Sat pubIo w) :
    ∃ p, segPlan feats code start ex sp = some p ∧ p.depth = ex.depth ∧
      ∀ (b : Nat) (env : Env), env.ctx.code = code →
        (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo (env.comap (b + ·)) →
        (∀ j e, p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = ((e.rename (b + ·)).eval env).toNat) ∧
        match p.cut with
        | some st => ∃ st', segLiftAt (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk
              b start p.depth ex.span = .error st' ∧ st'.state = st.state.rename (b + ·) ∧
            (∀ kt, st'.pre (kt.rename (b + ·)) = (st.pre kt).rename (b + ·)) ∧
            ∀ k, p.depth + k + ex.span.size ≤ 1024 → ∀ kt,
              Cont env (st'.state.extend (extAtoms b p.depth k)) kt →
              Cont env (segEntryAt b start (p.depth + k)) (st'.pre kt)
        | none => segLiftAt (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk
              b start p.depth ex.span = .ok (p.tree.rename (b + ·)) ∧
            ∀ k, p.depth + k + ex.span.size ≤ 1024 →
              Cont env (segEntryAt b start (p.depth + k)) (p.tree.rename (b + ·)) := by
  obtain ⟨p, hp, hd, hall⟩ := segKey_sound hsat
  refine ⟨p, hp, hd, fun b env hcode hf hyp => ?_⟩
  have hcode' : (env.comap (b + ·)).ctx.code = code := hcode
  obtain ⟨hout, -, -⟩ := hall (env.comap (b + ·)) hcode' hf hyp
  have hc : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
    hcode ▸ codeTable_reads env.ctx.code
  have hcfg : (keyCfg feats code).Holds env.ctx := hcode ▸ keyCfg_holds hf
  refine ⟨fun j e hj => by rw [hout j e hj, Expr.eval_rename], ?_⟩
  obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
  have hr := segLiftAt_rename (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk b start p.depth ex.span
  cases hpc : p.cut with
  | some st =>
    rw [hpc] at hcut
    obtain ⟨hl, hfuel, -, -, -, -⟩ := hcut
    rw [hl] at hr
    obtain ⟨st', hst', hf', -, hs', hpre⟩ := hr hfuel
    exact ⟨st', hst', hs', hpre, fun k hroom kt hk => seg_cut_deep hcfg hc hst' hf' hroom kt hk⟩
  | none =>
    rw [hpc] at hcut
    rw [hcut.1] at hr
    exact ⟨hr, fun k hroom => seg_ends_deep hcfg hc hr hroom⟩

/-! ## The route map of an instance is the template's -/

theorem beq_shift (b : Nat) (x a : Expr) : (x.rename (b + ·) == a.rename (b + ·)) = (x == a) := by
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, beq_iff_eq]
  exact Expr.rename_shift_eq_iff

theorem eraseDups_map_shift (b : Nat) : ∀ l : List Expr,
    (l.map (·.rename (b + ·))).eraseDups = l.eraseDups.map (·.rename (b + ·))
  | [] => rfl
  | a :: as => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map]
    have hp : ((fun x => !x == a.rename (b + ·)) ∘ fun x : Expr => x.rename (b + ·)) = fun x => !x == a := by
      funext x; simp only [Function.comp, beq_shift]
    rw [hp, eraseDups_map_shift b (as.filter fun x => !x == a)]
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun x => !x == a) as
  omega

theorem idxOf_map_shift (b : Nat) (e : Expr) : ∀ l : List Expr,
    (l.map (·.rename (b + ·))).idxOf (e.rename (b + ·)) = l.idxOf e
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.idxOf_cons, idxOf_map_shift b e as, beq_shift]

theorem entrySlot_rename (b depth : Nat) (e : Expr) :
    entrySlot b depth (e.rename (b + ·)) = entrySlot 0 depth e := by
  cases e <;> simp [entrySlot, Expr.rename]

theorem computed_rename (b depth : Nat) (e : Expr) :
    computed b depth (e.rename (b + ·)) = computed 0 depth e := by
  cases e with
  | obs i =>
    simp only [computed, Expr.rename, entrySlot]
    by_cases h : i < depth <;> simp [h]
  | _ => simp [computed, Expr.rename, entrySlot]

/-- **The published words of an instance are the template's, shifted.** -/
theorem pubWords_rename (b depth : Nat) (stack : List Expr) :
    pubWords b depth (stack.map (·.rename (b + ·))) = (pubWords 0 depth stack).map (·.rename (b + ·)) := by
  unfold pubWords
  rw [List.filter_map]
  have : (computed b depth ∘ fun x : Expr => x.rename (b + ·)) = computed 0 depth := by
    funext e; exact computed_rename b depth e
  rw [this, eraseDups_map_shift]

theorem routeOf_nonlit {c depth : Nat} {pubs : List Expr} {e : Expr} (h : ∀ n, e ≠ .lit n) :
    routeOf c depth pubs e = match entrySlot c depth e with
      | some i => .slot i
      | none => .pub (pubs.idxOf e) := by
  unfold routeOf
  split
  · rename_i n; exact absurd rfl (h n)
  · rfl

/-- **An instance's route map is the template's.** At a cut of the instance at base `b` (the
template's cut state shifted, `segKey_inst`), the route of every position is the template's route:
a function of the code. -/
theorem routeAt_rename (b depth : Nat) (σ : SymState) (j : Nat) :
    routeAt b depth (σ.rename (b + ·)) j = routeAt 0 depth σ j := by
  unfold routeAt
  simp only [SymState.rename, List.getElem?_map, List.length_map]
  cases σ.stack[j]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    rw [pubWords_rename]
    by_cases hl : ∃ n, e = .lit n
    · obtain ⟨n, rfl⟩ := hl; rfl
    · have hl' : ∀ n, e ≠ .lit n := fun n h => hl ⟨n, h⟩
      have hr : ∀ n, e.rename (b + ·) ≠ .lit n := fun n h => hl' n (Expr.rename_eq_lit.1 h)
      rw [routeOf_nonlit hr, routeOf_nonlit hl', entrySlot_rename, idxOf_map_shift]

end Dreggference.Evm.Seg
