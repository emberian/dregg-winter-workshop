-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinkChecks
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmRootBound` — an entry that opens `pre_root`, and what a book reads through it

The `arenaHashPtr` entry of `SemVmRegionsEmit` takes `post_root` from the hash record at `ret0` and
uses `pre_root` only when the run reverts, so a run from an arena of the prover's choosing settles
under any `pre_root` (`unbound_entry_ignores_pre_root`). The entry here reads `pre_root` as well.

1. **The entry (`rootBoundEntryCircuit`, `rootBoundArenaPorts`).** The rows of
   `entryCircuit .arenaHashPtr`, one row naming the second cell `arg0 ^ 1`, and two more pair ports,
   enabled by `en` whatever the outcome: cells `arg0` and `arg0 ^ 1` hold the four words of
   `pre_root`. The root call's record is that of every eight-word entry, so a book needs no carried
   input to run under it: its `arg0` is the pointer to its committed input (`rootBound_reads`).
2. **Programs over a hash DAG (`DagProg`, `Runs`, `evalDag`).** A program that opens digests (gets
   the block a digest is the hash of) and hashes blocks. `Runs` is a run whose openings were the
   prover's choice, each checked by a sponge instance, with the list of blocks it hashed;
   `evalDag H S` is the evaluation that looks each digest up in a store `S`. Two runs of one
   program agree, or two of their blocks collide (`runs_agree`); a run is the evaluation on the
   store of its own blocks, or two of them collide (`runs_extract`).
3. **What an accepted proof means (`arenaHashPtr_root_bound_transition_sound`, and
   `root_bound_trace_sound` from the links of a trace).** For a book whose root region's contract is
   a run of `P` from the record at `arg0` to the record at `ret0` (`RunsDag`): the settled root is
   `P`'s result on the hash DAG under `pre_root` (`RootTransition`), or the blocks the trace hashed
   contain a collision; and an evaluation of `P` on any hash-linked store ends in the same root, or
   a collision lies among the trace's blocks and that evaluation's.

`Broken H Q` names two blocks of the list `Q`. A bare "`H` has a collision" is true of every sponge
and would say nothing.

`PanZk.Zkvm.SemVmDagTally` is a book under this entry. -/

namespace PanZk.Zkvm.SemVmRootBound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState (hashRec)
open PanZk.Zkvm.SemVmLinks

set_option autoImplicit false

/-! ## 1. The entry -/

/-- The second cell of `pre_root`'s record, `arg0 ^ 1`: the first word past the `arenaHashPtr`
entry's layout, which this entry keeps. -/
def rbWIn1 (obl : Bool) : Nat := entryNumWords .arenaHashPtr obl

/-- The row this entry adds. -/
def rootBoundRows (obl : Bool) : List WordAndRow :=
  [WordAndRow.eqLin (WordLin.word (rbWIn1 obl)) ((WordLin.word entryWArg0).xorC (WordLin.const 1#64))]

/-- The entry that opens `pre_root` at `arg0`. -/
def rootBoundEntryCircuit (obl : Bool) : WordCircuit :=
  { numWords := entryNumWords .arenaHashPtr obl + 1
    inputWords := 0
    outputOffset := 0
    outputWords := 0
    andRows := (entryCircuit .arenaHashPtr obl).andRows ++ rootBoundRows obl
    mulRows := [] }

/-- The two ports that read `pre_root`'s record. `en` is `!0` in every entry, so they are checked
on a reverted run too. -/
def preRootPorts (obl : Bool) : List Port :=
  [⟨entryWEn, some entryWArg0, [entryWPreRoot 0, entryWPreRoot 1]⟩,
   ⟨entryWEn, some (rbWIn1 obl), [entryWPreRoot 2, entryWPreRoot 3]⟩]

/-- The entry's arena ports: `pre_root`'s record, then `post_root`'s (read on status `0`). -/
def rootBoundArenaPorts (obl : Bool) : List Port := preRootPorts obl ++ entryArenaPorts .arenaHashPtr obl

theorem rootBound_base_sat {obl : Bool} {w : Nat → BitVec 64} (h : (rootBoundEntryCircuit obl).Sat w) :
    (entryCircuit .arenaHashPtr obl).Sat w :=
  ⟨fun r hr => h.1 r (List.mem_append_left _ hr), fun r hr => by simp [entryCircuit] at hr⟩

/-- The ports read `heap`: the arena link at the entry. -/
def PortsRead (ps : List Port) (heap : Heap) (w : Nat → BitVec 64) : Prop :=
  ∀ p ∈ ps, (w p.en).getLsbD 0 = true →
    ∃ a, p.addr = some a ∧ p.vals.map w = [(heap (w a)).1, (heap (w a)).2]

/-- **The post-root ports give the settled root**: on status `0` the record at `ret0`. -/
theorem post_reads {obl : Bool} {w : Nat → BitVec 64} (hsat : (entryCircuit .arenaHashPtr obl).Sat w)
    {heap : Heap} (hArena : PortsRead (entryArenaPorts .arenaHashPtr obl) heap w)
    (hz : w entryWStatus = 0#64) : entrySettledRoots.map w = hashRec heap (w entryWRet0) := by
  obtain ⟨_, hok, hsettle, hroot, _⟩ := entryCircuit_sound .arenaHashPtr obl w hsat
  simp only at hroot
  have hen : (w (entryWIsOkBit obl)).getLsbD 0 = true := by rw [hok]; simp [hz]
  obtain ⟨a0, ha0, hv0⟩ := hArena ⟨entryWIsOkBit obl, some entryWRet0, [entryWPostRoot 0, entryWPostRoot 1]⟩
    (by simp [entryArenaPorts]) hen
  obtain ⟨a1, ha1, hv1⟩ := hArena ⟨entryWIsOkBit obl, some (entryWRet1 obl), [entryWPostRoot 2, entryWPostRoot 3]⟩
    (by simp [entryArenaPorts]) hen
  simp only [Option.some.injEq] at ha0 ha1
  subst ha0 ha1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv0 hv1
  have s0 := hsettle 0 (by decide)
  have s1 := hsettle 1 (by decide)
  have s2 := hsettle 2 (by decide)
  have s3 := hsettle 3 (by decide)
  simp only [hz, ↓reduceIte] at s0 s1 s2 s3
  simp only [entrySettledRoots, hashRec, List.range, List.range.loop, List.map_cons, List.map_nil,
    s0, s1, s2, s3, hv0.1, hv0.2, hv1.1, hv1.2, hroot]

/-- **What the entry's rows and ports give.** `pre_root` is the hash record at `arg0`, whatever the
outcome; on status `0` the settled root is the record at `ret0`; on any other it is `pre_root`; the
status is valid; the oblivious mode's fuel is within its envelope. -/
theorem rootBound_reads (obl : Bool) (w : Nat → BitVec 64) (hsat : (rootBoundEntryCircuit obl).Sat w)
    (hwe : w entryWEn = BitVec.allOnes 64) (heap : Heap)
    (hArena : PortsRead (rootBoundArenaPorts obl) heap w) :
    entryPreRoots.map w = hashRec heap (w entryWArg0) ∧
    (w entryWStatus = 0#64 → entrySettledRoots.map w = hashRec heap (w entryWRet0)) ∧
    (w entryWStatus ≠ 0#64 → entrySettledRoots.map w = entryPreRoots.map w) ∧
    (w entryWStatus).toNat < 3 ∧
    (obl = true →
      (w entryWFuelOut).toNat ≤ (w entryWFuelIn).toNat ∧
      (w entryWFuelIn).toNat - (w entryWFuelOut).toNat ≤ (w entryWFuelEnv).toNat) := by
  have hbase := rootBound_base_sat hsat
  obtain ⟨hlt3, _, hsettle, _, hobl⟩ := entryCircuit_sound .arenaHashPtr obl w hbase
  refine ⟨?_, post_reads hbase fun p hp => hArena p (List.mem_append_right _ hp), fun hnz => ?_, hlt3, hobl⟩
  · have hen : (w entryWEn).getLsbD 0 = true := by rw [hwe]; decide
    have hin1 : w (rbWIn1 obl) = w entryWArg0 ^^^ 1#64 := by
      have e := (WordAndRow.sat_eqLin_iff _ _ w).mp (hsat.1 _ (List.mem_append_right _ (List.mem_cons_self (l := []))))
      simpa [WordLin.eval_xorC] using e
    obtain ⟨a0, ha0, hv0⟩ := hArena ⟨entryWEn, some entryWArg0, [entryWPreRoot 0, entryWPreRoot 1]⟩
      (by simp [rootBoundArenaPorts, preRootPorts]) hen
    obtain ⟨a1, ha1, hv1⟩ := hArena ⟨entryWEn, some (rbWIn1 obl), [entryWPreRoot 2, entryWPreRoot 3]⟩
      (by simp [rootBoundArenaPorts, preRootPorts]) hen
    simp only [Option.some.injEq] at ha0 ha1
    subst ha0 ha1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv0 hv1
    simp only [entryPreRoots, hashRec, List.range, List.range.loop, List.map_cons, List.map_nil,
      hv0.1, hv0.2, hv1.1, hv1.2, hin1]
  · have s0 := hsettle 0 (by decide)
    have s1 := hsettle 1 (by decide)
    have s2 := hsettle 2 (by decide)
    have s3 := hsettle 3 (by decide)
    simp only [hnz, ↓reduceIte] at s0 s1 s2 s3
    simp only [entrySettledRoots, entryPreRoots, List.range, List.range.loop, List.map_cons, List.map_nil,
      s0, s1, s2, s3]

/-! ## 2. The two entries on one run -/

/-- `w` with the words of `pre_root` replaced. -/
def withPre (w : Nat → BitVec 64) (pre : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun i => if 8 ≤ i ∧ i < 12 then pre (i - 8) else w i

theorem withPre_other (w pre : Nat → BitVec 64) {i : Nat} (h : i < 8 ∨ 12 ≤ i) : withPre w pre i = w i := by
  unfold withPre
  rw [ite_eq_right (by omega)]

theorem withPre_pre (w pre : Nat → BitVec 64) {j : Nat} (h : j < 4) : withPre w pre (entryWPreRoot j) = pre j := by
  unfold withPre entryWPreRoot
  rw [ite_eq_left (by omega), show 8 + j - 8 = j by omega]

/-- **Without the `pre_root` ports, `pre_root` is free.** Every completed run accepted by the
`arenaHashPtr` entry over a heap is accepted over the same heap, with the same root call and the
same settled root, under any four words in the place of `pre_root`: that entry's statement is not
about a transition. -/
theorem unbound_entry_ignores_pre_root (obl : Bool) (w : Nat → BitVec 64) (heap : Heap)
    (hsat : (entryCircuit .arenaHashPtr obl).Sat w)
    (hArena : PortsRead (entryArenaPorts .arenaHashPtr obl) heap w)
    (hz : w entryWStatus = 0#64) (pre : Nat → BitVec 64) :
    (entryCircuit .arenaHashPtr obl).Sat (withPre w pre) ∧
    PortsRead (entryArenaPorts .arenaHashPtr obl) heap (withPre w pre) ∧
    entryRecord.map (withPre w pre) = entryRecord.map w ∧
    entrySettledRoots.map (withPre w pre) = entrySettledRoots.map w ∧
    ∀ j, j < 4 → withPre w pre (entryWPreRoot j) = pre j := by
  have hoth : ∀ {i : Nat}, (i < 8 ∨ 12 ≤ i) → withPre w pre i = w i := fun h => withPre_other w pre h
  have hscan : withPre w pre (entryWNzScan obl) = w (entryWNzScan obl) :=
    hoth (Or.inr (by cases obl <;> decide))
  have hst : withPre w pre entryWStatus = w entryWStatus := hoth (Or.inl (by decide))
  have hNz : Borrow64Eq 0#64 (w entryWStatus) (w (entryWNzScan obl)) := by
    have h := borrowRow_sat (hsat.1 (borrowRow WordLin.zero (WordLin.word entryWStatus) (entryWNzScan obl))
      (by simp [entryCircuit, entryStatusRows]))
    simpa only [WordLin.eval_zero, WordLin.eval_word] using h
  obtain ⟨_, _, hsettle, _, _⟩ := entryCircuit_sound .arenaHashPtr obl w hsat
  refine ⟨⟨fun r hr => ?_, fun r hr => by simp [entryCircuit] at hr⟩, ?_, ?_, ?_, fun j hj => withPre_pre w pre hj⟩
  · have hr0 := hsat.1 r hr
    simp only [entryCircuit, List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · simp only [entryStatusRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simpa only [WordAndRow.Sat, borrowRow, WordAndRow.eqLin, WordLin.eval_xorC, WordLin.eval_xor,
          WordLin.eval_word, WordLin.eval_shift, WordLin.eval_zero, WordLin.eval_const, hst, hscan,
          show withPre w pre (entryWLt3Scan obl) = w (entryWLt3Scan obl) from hoth (Or.inr (by cases obl <;> decide)),
          show withPre w pre (entryWIsOkBit obl) = w (entryWIsOkBit obl) from hoth (Or.inr (by cases obl <;> decide))]
          using hr0
    · simp only [entryRootRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      simpa only [WordAndRow.Sat, WordAndRow.eqLin, WordLin.eval_xorC, WordLin.eval_xor,
        WordLin.eval_word, WordLin.eval_zero, WordLin.eval_const,
        show withPre w pre entryWRet0 = w entryWRet0 from hoth (Or.inl (by decide)),
        show withPre w pre (entryWRet1 obl) = w (entryWRet1 obl) from hoth (Or.inr (by cases obl <;> decide))]
        using hr0
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      have hj4 : j < 4 := List.mem_range.mp hj
      rw [muxRow_sat_iff]
      simp only [WordLin.eval_notC, WordLin.eval_shift, eval_sar63, WordLin.eval_word, hscan, nz_mask hNz, hz,
        ↓reduceIte]
      rw [show withPre w pre (entryWSettledRoot j) = w (entryWSettledRoot j) from
          hoth (Or.inr (by unfold entryWSettledRoot; omega)),
        show withPre w pre (entryWPostRoot j) = w (entryWPostRoot j) from
          hoth (Or.inr (by unfold entryWPostRoot; omega)), hsettle j hj4, ite_eq_left hz,
        show (~~~(0#64 : BitVec 64)) = BitVec.allOnes 64 by decide, BitVec.allOnes_and, BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero]
    · cases obl with
      | false => simp at hr
      | true =>
        simp only [↓reduceIte, entryOblRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          simpa only [WordAndRow.Sat, borrowRow, WordAndRow.eqLin, WordLin.eval_xorC, WordLin.eval_xor,
            WordLin.eval_word, WordLin.eval_shift, WordLin.eval_zero, WordLin.eval_const,
            show withPre w pre entryWFuelIn = w entryWFuelIn from hoth (Or.inl (by decide)),
            show withPre w pre entryWFuelOut = w entryWFuelOut from hoth (Or.inl (by decide)),
            show withPre w pre entryWFuelEnv = w entryWFuelEnv from hoth (Or.inr (by decide)),
            show withPre w pre (entryWSpentScan .arenaHashPtr) = w (entryWSpentScan .arenaHashPtr) from hoth (Or.inr (by decide)),
            show withPre w pre (entryWEnvScan .arenaHashPtr) = w (entryWEnvScan .arenaHashPtr) from hoth (Or.inr (by decide))]
            using hr0
  · intro p hp hen
    simp only [entryArenaPorts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [show withPre w pre p.en = w p.en from
      hoth (Or.inr (by rcases hp with rfl | rfl <;> cases obl <;> decide))] at hen
    obtain ⟨a, ha, hv⟩ := hArena p (by simpa [entryArenaPorts] using hp) hen
    refine ⟨a, ha, ?_⟩
    have haw : withPre w pre a = w a := hoth (by
      rcases hp with rfl | rfl <;> simp only [Option.some.injEq] at ha <;> subst ha
      · exact Or.inl (by decide)
      · exact Or.inr (by cases obl <;> decide))
    rw [haw, ← hv]
    exact List.map_congr_left fun i hi => hoth (Or.inr (by
      rcases hp with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
        rcases hi with rfl | rfl <;> decide))
  · exact List.map_congr_left fun i hi => hoth (Or.inl (by
      simp only [entryRecord, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  · exact List.map_congr_left fun i hi => hoth (Or.inr (by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      unfold entryWSettledRoot; omega))

/-- **Negative tooth: the free `pre_root` is refused.** If the record at `arg0` is not the claimed
`pre_root`, no assignment satisfies this entry over that heap, on any outcome. With
`unbound_entry_ignores_pre_root`, the two ports are what separates the entries. -/
theorem tooth_root_bound_refuses_foreign_pre_root (obl : Bool) (w : Nat → BitVec 64) (heap : Heap)
    (hwe : w entryWEn = BitVec.allOnes 64) (hne : entryPreRoots.map w ≠ hashRec heap (w entryWArg0)) :
    ¬ ((rootBoundEntryCircuit obl).Sat w ∧ PortsRead (rootBoundArenaPorts obl) heap w) :=
  fun ⟨hsat, hports⟩ => hne (rootBound_reads obl w hsat hwe heap hports).1

/-! ## 3. Programs over a hash DAG -/

/-- Eight words: the input of a one-block sponge. -/
abbrev Block := List (BitVec 64)
/-- Four words: its output. -/
abbrev Dig := List (BitVec 64)

/-- A program that opens digests and hashes blocks. `fail` is a refusal (a region's trap). -/
inductive DagProg (α : Type) where
  | ret (a : α)
  | fail
  | opn (d : Dig) (k : Block → DagProg α)
  | mk (b : Block) (k : Dig → DagProg α)

/-- Sequencing. -/
def DagProg.bind {α β : Type} : DagProg α → (α → DagProg β) → DagProg β
  | .ret a, f => f a
  | .fail, _ => .fail
  | .opn d k, f => .opn d fun b => (k b).bind f
  | .mk b k, f => .mk b fun d => (k d).bind f

/-- A run over sponge instances: an opened digest is answered by any block the sponge maps to it.
The list holds every block the run hashed, in order. -/
inductive Runs (sponge : SpongeRel) {α : Type} : DagProg α → List Block → α → Prop where
  | ret (a : α) : Runs sponge (.ret a) [] a
  | opn {d : Dig} {k : Block → DagProg α} {b : Block} {Q : List Block} {a : α} :
      b.length = 8 → d.length = 4 → sponge (b ++ d) → Runs sponge (k b) Q a → Runs sponge (.opn d k) (b :: Q) a
  | mk {b : Block} {k : Dig → DagProg α} {d : Dig} {Q : List Block} {a : α} :
      b.length = 8 → d.length = 4 → sponge (b ++ d) → Runs sponge (k d) Q a → Runs sponge (.mk b k) (b :: Q) a

theorem Runs.bind {sponge : SpongeRel} {α β : Type} {P : DagProg α} {f : α → DagProg β} {Q Q' : List Block}
    {a : α} {c : β} (h : Runs sponge P Q a) (hf : Runs sponge (f a) Q' c) :
    Runs sponge (P.bind f) (Q ++ Q') c := by
  induction h with
  | ret a => exact hf
  | opn hb hd hs _ ih => exact .opn hb hd hs (ih hf)
  | mk hb hd hs _ ih => exact .mk hb hd hs (ih hf)

/-- The sponge relation has at most one four-word output for eight input words: `H` of them. -/
def SpongeFn (sponge : SpongeRel) (H : Block → Dig) : Prop :=
  ∀ b d : List (BitVec 64), b.length = 8 → d.length = 4 → sponge (b ++ d) → d = H b

/-- Two different blocks of `Q` with one digest. -/
def Broken (H : Block → Dig) (Q : List Block) : Prop :=
  ∃ x ∈ Q, ∃ y ∈ Q, x.length = 8 ∧ y.length = 8 ∧ x ≠ y ∧ H x = H y

theorem Broken.mono {H : Block → Dig} {Q Q' : List Block} (h : Broken H Q) (hs : ∀ b ∈ Q, b ∈ Q') : Broken H Q' :=
  let ⟨x, hx, y, hy, r⟩ := h
  ⟨x, hs x hx, y, hs y hy, r⟩

/-- Every block of a run is one the sponge was asked. -/
theorem Runs.asked {sponge : SpongeRel} {H : Block → Dig} (hH : SpongeFn sponge H) {α : Type} {P : DagProg α}
    {Q : List Block} {a : α} (h : Runs sponge P Q a) : ∀ b ∈ Q, b.length = 8 ∧ sponge (b ++ H b) := by
  induction h with
  | ret a => intro b hb; cases hb
  | opn hb hd hs _ ih | mk hb hd hs _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb, hH _ _ hb hd hs ▸ hs⟩
    · exact ih x hx

/-- **Two runs of one program agree, or two of their blocks collide.** -/
theorem runs_agree {sponge sponge' : SpongeRel} {H : Block → Dig} (hH : SpongeFn sponge H)
    (hH' : SpongeFn sponge' H) {α : Type} {P : DagProg α} {Q Q' : List Block} {a a' : α}
    (h : Runs sponge P Q a) (h' : Runs sponge' P Q' a') : (a = a' ∧ Q = Q') ∨ Broken H (Q ++ Q') := by
  induction h generalizing Q' a' with
  | ret a => cases h'; exact Or.inl ⟨rfl, rfl⟩
  | @opn d k b Q a hb hd hs _ ih =>
    cases h' with
    | @opn _ _ b' Q' _ hb' _ hs' hk' =>
      by_cases he : b = b'
      · subst he
        rcases ih hk' with ⟨rfl, rfl⟩ | hc
        · exact Or.inl ⟨rfl, rfl⟩
        · refine Or.inr (hc.mono fun x hx => ?_)
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      · exact Or.inr ⟨b, List.mem_append_left _ List.mem_cons_self, b',
          List.mem_append_right _ List.mem_cons_self, hb, hb', he, (hH _ _ hb hd hs).symm.trans (hH' _ _ hb' hd hs')⟩
  | @mk b k d Q a hb hd hs _ ih =>
    cases h' with
    | @mk _ _ d' Q' _ _ hd' hs' hk' =>
      have he : d = d' := (hH _ _ hb hd hs).trans (hH' _ _ hb hd' hs').symm
      subst he
      rcases ih hk' with ⟨rfl, rfl⟩ | hc
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr (hc.mono fun x hx => ?_)
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)

/-- A hash-linked store: the block it holds for a digest hashes to that digest. With a root, it is
the hash DAG under that root. -/
def HashLinked (H : Block → Dig) (S : Dig → Option Block) : Prop :=
  ∀ d b, S d = some b → b.length = 8 ∧ H b = d

/-- **The evaluation of a program on a store**: a function of the store, with the blocks it
hashed. It has no value where the store lacks a digest the program opens. -/
def evalDag (H : Block → Dig) (S : Dig → Option Block) {α : Type} : DagProg α → Option (α × List Block)
  | .ret a => some (a, [])
  | .fail => none
  | .opn d k =>
    match S d with
    | none => none
    | some b => (evalDag H S (k b)).map fun r => (r.1, b :: r.2)
  | .mk b k => if b.length = 8 then (evalDag H S (k (H b))).map fun r => (r.1, b :: r.2) else none

/-- The sponge of the function `H`. -/
def spongeOf (H : Block → Dig) : SpongeRel := fun io => ∃ b, b.length = 8 ∧ io = b ++ H b

theorem spongeOf_fn (H : Block → Dig) : SpongeFn (spongeOf H) H := by
  rintro b d hb _ ⟨b', hb', he⟩
  obtain ⟨rfl, rfl⟩ := List.append_inj he (hb.trans hb'.symm)
  rfl

/-- An evaluation on a hash-linked store is a run. -/
theorem evalDag_runs {H : Block → Dig} (hlen : ∀ b, b.length = 8 → (H b).length = 4) {S : Dig → Option Block}
    (hS : HashLinked H S) {α : Type} (P : DagProg α) :
    ∀ (a : α) (Q : List Block), evalDag H S P = some (a, Q) → Runs (spongeOf H) P Q a := by
  induction P with
  | ret a =>
    intro a' Q h
    simp only [evalDag, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .ret a
  | fail => intro a Q h; simp [evalDag] at h
  | opn d k ih =>
    intro a Q h
    rw [evalDag] at h
    split at h
    · cases h
    · rename_i b hb
      obtain ⟨hl, rfl⟩ := hS d b hb
      obtain ⟨⟨a', Q'⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .opn hl (hlen b hl) ⟨b, hl, rfl⟩ (ih b _ _ hr)
  | mk b k ih =>
    intro a Q h
    rw [evalDag] at h
    split at h
    · rename_i hl
      obtain ⟨⟨a', Q'⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .mk hl (hlen b hl) ⟨b, hl, rfl⟩ (ih (H b) _ _ hr)
    · cases h

/-- The store a list of blocks makes: a digest is answered by the first block that hashes to it. -/
def storeOf (H : Block → Dig) (Q : List Block) : Dig → Option Block :=
  fun d => Q.find? fun b => decide (b.length = 8 ∧ H b = d)

theorem storeOf_linked (H : Block → Dig) (Q : List Block) : HashLinked H (storeOf H Q) := by
  intro d b h
  simpa using List.find?_some h

/-- **Extraction**: a run is the evaluation of its program on the store of the blocks it hashed, or
two of those blocks collide. -/
theorem runs_extract {sponge : SpongeRel} {H : Block → Dig} (hH : SpongeFn sponge H) {α : Type} {P : DagProg α}
    {Q : List Block} {a : α} (h : Runs sponge P Q a) :
    ∀ Q₀ : List Block, (∀ b ∈ Q, b ∈ Q₀) → evalDag H (storeOf H Q₀) P = some (a, Q) ∨ Broken H Q₀ := by
  induction h with
  | ret a => intro _ _; exact Or.inl rfl
  | @opn d k b Q a hb hd hs _ ih =>
    intro Q₀ hsub
    have hbQ : b ∈ Q₀ := hsub b List.mem_cons_self
    have hd' : H b = d := (hH _ _ hb hd hs).symm
    rcases ih Q₀ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) with ih | hc
    · cases hf : storeOf H Q₀ d with
      | none =>
        have := List.find?_eq_none.mp hf b hbQ
        simp [hb, hd'] at this
      | some b' =>
        obtain ⟨hb', hd''⟩ := storeOf_linked H Q₀ d b' hf
        by_cases he : b' = b
        · subst he
          exact Or.inl (by simp only [evalDag, hf, ih, Option.map_some])
        · exact Or.inr ⟨b', List.mem_of_find?_eq_some hf, b, hbQ, hb', hb, he, hd''.trans hd'.symm⟩
    · exact Or.inr hc
  | @mk b k d Q a hb hd hs _ ih =>
    intro Q₀ hsub
    have hd' : d = H b := hH _ _ hb hd hs
    subst hd'
    rcases ih Q₀ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) with ih | hc
    · exact Or.inl (by simp only [evalDag, hb, ↓reduceIte, ih, Option.map_some])
    · exact Or.inr hc

/-! ## 4. What an accepted run means -/

/-- A book program: from the committed root and the public word `arg1` to the next root. -/
abbrev BookProg := Dig → BitVec 64 → DagProg Dig

/-- The contract of a root region that reads its input through the root: its run is one of `P`,
from the hash record at `arg0` to the hash record at the return pointer. -/
def RunsDag (sponge : SpongeRel) (P : BookProg) (mem : Heap) (a0 a1 ret : BitVec 64) : Prop :=
  ∃ Q, Runs sponge (P (hashRec mem a0) a1) Q (hashRec mem ret)

/-- **A transition of committed state.** There is a list `Q` of blocks the trace's sponge was asked,
such that `post` is the value of `P` from `pre` on the hash DAG those blocks form, or two of them
collide; and every evaluation of `P` from `pre` on a hash-linked store ends in `post`, or a
collision lies among `Q` and the blocks of that evaluation. -/
def RootTransition (sponge : SpongeRel) (H : Block → Dig) (P : BookProg) (pre : Dig) (arg : BitVec 64)
    (post : Dig) : Prop :=
  ∃ Q : List Block, (∀ b ∈ Q, b.length = 8 ∧ sponge (b ++ H b)) ∧
    (evalDag H (storeOf H Q) (P pre arg) = some (post, Q) ∨ Broken H Q) ∧
    ∀ S, HashLinked H S → ∀ post' Q', evalDag H S (P pre arg) = some (post', Q') →
      post = post' ∨ Broken H (Q ++ Q')

theorem runsDag_transition {sponge : SpongeRel} {H : Block → Dig} (hH : SpongeFn sponge H)
    (hlen : ∀ b, b.length = 8 → (H b).length = 4) {P : BookProg} {pre : Dig} {arg : BitVec 64} {Q : List Block}
    {post : Dig} (h : Runs sponge (P pre arg) Q post) : RootTransition sponge H P pre arg post :=
  ⟨Q, h.asked hH, runs_extract hH h Q fun _ hb => hb, fun _ hS _ _ he =>
    (runs_agree hH (spongeOf_fn H) h (evalDag_runs hlen hS _ _ _ he)).imp And.left id⟩

/-- **An accepted run under this entry is a transition from `pre_root`.** The entry's rows hold and
its ports read the heap; the root call's record is in the book's semantics over that heap and the
sponge (`SemVmRefine.entry_sound`, `SemVmLinks.links_entry_sound`); every region meets its contract,
and the root region's is `RunsDag` of `P`. On status `0` the settled root is a `RootTransition` of
`P` from `pre_root` on `arg1`; on any other status it is `pre_root`. -/
theorem arenaHashPtr_root_bound_transition_sound (book : SemBook) (entryId : Nat) (obl : Bool)
    (hwf : checkBookAnchors book entryId = true)
    (sponge : SpongeRel) (H : Block → Dig) (hH : SpongeFn sponge H)
    (hlen : ∀ b, b.length = 8 → (H b).length = 4) (P : BookProg)
    (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge Contracts src)
    (hEntry : ∀ mem a0 a1 ret, Contracts entryId mem a0 a1 [] ret → RunsDag sponge P mem a0 a1 ret)
    (heap : Heap) (we : Nat → BitVec 64)
    (hSat : (rootBoundEntryCircuit obl).Sat we) (hwe : we entryWEn = BitVec.allOnes 64)
    (hArena : PortsRead (rootBoundArenaPorts obl) heap we)
    (hSem : BookSem book heap sponge (recOfVals (entryRecord.map we)))
    (hReg : we entryWRegion = BitVec.ofNat 64 entryId) :
    (we entryWStatus = 0#64 →
      RootTransition sponge H P (entryPreRoots.map we) (we entryWArg1) (entrySettledRoots.map we)) ∧
    (we entryWStatus ≠ 0#64 → entrySettledRoots.map we = entryPreRoots.map we) := by
  obtain ⟨hpre, hok, hbad, _⟩ := rootBound_reads obl we hSat hwe heap hArena
  refine ⟨fun hz => ?_, hbad⟩
  have hc := prove_sembook_sound book entryId hwf sponge Contracts hRegions heap _ hSem
    (by simpa [recOfVals, entryRecord] using hReg) (by simpa [recOfVals, entryRecord] using hz)
  have hr : RunsDag sponge P heap (we entryWArg0) (we entryWArg1) (we entryWRet0) :=
    hEntry _ _ _ _ (by simpa [recOfVals, entryRecord] using hc)
  obtain ⟨Q, hQ⟩ := hr
  rw [hpre, hok hz]
  exact runsDag_transition hH hlen hQ

/-! ## 5. From the links of a trace -/

/-- The regions' part of a trace under this entry: its arena pointers after the entry's. -/
def regionTrace (T : Trace) : Trace :=
  { T with rootMode := .retWord, stateAbi := none, arenaPtr := fun k => T.arenaPtr (k + 1) }

/-- The arena link under this entry (`sem_vm.rs`, `build_link(LinkKind::Arena)`): the entry with its
four ports, then every region with arena ports. -/
def rootBoundArenaLink (T : Trace) : Link :=
  ⟨⟨[T.entry], rootBoundArenaPorts T.obl⟩ :: arenaHosts (regionTrace T), 3, arenaEntry T.arena,
    fun k p u => (T.arenaPtr k p u).toNat⟩

/-- Every link of a trace under this entry holds. -/
structure RootBoundLinksOk (T : Trace) (b : SemBook) : Prop where
  exec : ∀ W, (execLink T W).Ok
  arena : (rootBoundArenaLink T).Ok
  hash : (hashLink T).Ok
  adj : ∀ t ∈ T.tabs, (adjLink t).Ok
  static : ∀ t ∈ T.tabs, ∀ key, (staticLink b T.tabs t key).Ok
  table : ∀ t ∈ T.tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects → (tableLink t tp).Ok
  aligned : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → AlignedOk T t p

/-- The four entry ports each contribute an address and two data words.
Every other host is the corresponding host of the shifted region trace. -/
theorem rootBoundArenaLink_wf (T : Trace) : (rootBoundArenaLink T).WF := by
  have wf := arenaLink_wf (regionTrace T)
  refine ⟨fun H hH hn p hp => ?_, wf.2⟩
  rcases List.mem_cons.mp hH with rfl | hr
  · change p ∈ rootBoundArenaPorts T.obl at hp
    simp only [rootBoundArenaPorts, preRootPorts, entryArenaPorts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  · exact wf.1 H hr hn p hp

/-- Run the same link checks with the root-bound arena host in position
zero. In particular the pre-root reads share the regions' arena. -/
theorem rootBoundLinks_of_checks {R : Type} [Dsig.Piop.LawfulIntegralDomain R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (T : Trace) (b : SemBook) (hwf : LinksWF b)
    (hSrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
    (good : ¬ ∃ c ∈ (regionTrace T).checksWithArena (R := R) b (rootBoundArenaLink T), c.Small S) :
    RootBoundLinksOk T b := by
  have tail : (rootBoundArenaLink T).Ok → (arenaLink (regionTrace T)).Ok :=
    fun h k hk p hp u hu hen => h (k + 1) (Nat.succ_lt_succ hk) p hp u hu hen
  obtain ⟨arena, links⟩ := (links_with_arena_or_small S hS b hwf (regionTrace T)
    (rootBoundArenaLink T) (rootBoundArenaLink_wf T) tail hSrc).resolve_right good
  exact ⟨links.exec, arena, links.hash, links.adj, links.static, links.table, links.aligned⟩

theorem regionTrace_linksOk {T : Trace} {b : SemBook} (h : RootBoundLinksOk T b) : (regionTrace T).LinksOk b where
  exec := h.exec
  arena := fun k hk p hp u hu hen => h.arena (k + 1) (Nat.succ_lt_succ hk) p hp u hu hen
  hash := h.hash
  adj := h.adj
  static := h.static
  table := h.table
  aligned := h.aligned

theorem rootBound_link_reads {T : Trace} (h : (rootBoundArenaLink T).Ok) :
    PortsRead (rootBoundArenaPorts T.obl) (heapOf T.arena) T.entry := by
  intro p hp hen
  obtain ⟨j, hj⟩ := h.mem (List.mem_cons_self (l := arenaHosts (regionTrace T))) hp (w := T.entry) List.mem_cons_self hen
  simp only [rootBoundArenaPorts, preRootPorts, entryArenaPorts, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, arena_port_reads _ j _ _ _ _ _ hj⟩

/-- A one-block Keccak-p sponge relation is its function's. -/
theorem spongeFn_real {sponge : SpongeRel} {rounds : Nat} {dom : UInt8}
    (h : ∀ io, sponge io → SpongeReal rounds dom io ∨ PermReal rounds io) :
    SpongeFn sponge (spongeOutOf rounds dom) := fun b d hb hd hs =>
  spongeReal_append hb (spongeReal_of_length (h _ hs) (by rw [List.length_append, hb, hd]; decide))

/-- **`arenaHashPtr_root_bound_transition_sound` from a trace.** The regions' rows and the entry's
hold, every link of the trace holds, the wiring pins `en` and copies the root record, and the
sponge tables hold Keccak-p instances (`hReal`, `SemVmLinks.spongeRel_real`). The blocks of the
transition are instances of the trace's own sponge tables, and `H` is the Keccak-p sponge. -/
theorem root_bound_trace_sound (book : SemBook) (entryId : Nat) (T : Trace)
    (hwf : checkBookAnchors book entryId = true) (rounds : Nat) (dom : UInt8) (P : BookProg)
    (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book T.spongeRel Contracts src)
    (hEntry : ∀ mem a0 a1 ret, Contracts entryId mem a0 a1 [] ret → RunsDag T.spongeRel P mem a0 a1 ret)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hEntrySat : (rootBoundEntryCircuit T.obl).Sat T.entry)
    (hOk : RootBoundLinksOk T book)
    (hReal : ∀ io, T.spongeRel io → SpongeReal rounds dom io ∨ PermReal rounds io)
    (hwe : T.entry entryWEn = BitVec.allOnes 64) (hcopy : T.RootCopy entryRecord)
    (hReg : T.entry entryWRegion = BitVec.ofNat 64 entryId) :
    (T.entry entryWStatus = 0#64 →
      RootTransition T.spongeRel (spongeOutOf rounds dom) P (entryPreRoots.map T.entry) (T.entry entryWArg1)
        (entrySettledRoots.map T.entry)) ∧
    (T.entry entryWStatus ≠ 0#64 → entrySettledRoots.map T.entry = entryPreRoots.map T.entry) := by
  have hCosts : checkBookCosts book = true := by
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.1
  have hsem : BookSem book (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)) :=
    links_entry_sound book (checkBookCosts_sound hCosts) (regionTrace T) hSat (regionTrace_linksOk hOk) hwe hcopy
  exact arenaHashPtr_root_bound_transition_sound book entryId T.obl hwf T.spongeRel (spongeOutOf rounds dom)
    (spongeFn_real hReal) (fun b _ => by simp [spongeOutOf]) P Contracts hRegions hEntry (heapOf T.arena) T.entry
    hEntrySat hwe (rootBound_link_reads hOk.arena) hsem hReg

/-! ## 6. Artifacts -/

private def pushU32 (ba : ByteArray) (v : Nat) : ByteArray :=
  (((ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
    (UInt8.ofNat ((v / 65536) % 256))).push (UInt8.ofNat ((v / 16777216) % 256))

private def pushBytes (ba : ByteArray) (bs : ByteArray) : ByteArray := (pushU32 ba bs.size) ++ bs

private def pushPort (ba : ByteArray) (p : Port) : ByteArray :=
  let ba := pushU32 ba p.en
  let ba := match p.addr with
    | none => ba.push 0
    | some a => pushU32 (ba.push 1) a
  p.vals.foldl pushU32 (pushU32 ba p.vals.length)

private def pushPorts (ba : ByteArray) (ps : List Port) : ByteArray :=
  ps.foldl pushPort (pushU32 ba ps.length)

/-- An entry of this kind with its layout (`SVE3`): `SVE1`'s fields after its root-mode byte (the
root mode is `arenaHashPtr`), with the four arena ports. -/
def encodeRootBoundEntry (obl : Bool) : ByteArray :=
  let ba := pushU32 (ByteArray.mk #[0x53, 0x56, 0x45, 0x33]) 1 -- "SVE3"
  let ba := ba.push (if obl then 1 else 0)
  let ba := pushBytes ba (encodeWordCircuitWprg (rootBoundEntryCircuit obl))
  let ba := (entryRecord ++ entryPreRoots ++ entryPostRoots ++ entrySettledRoots).foldl pushU32 ba
  let ba := match entryFuelEnv obl with
    | none => ba.push 0
    | some e => pushU32 (ba.push 1) e
  pushPorts (pushPorts ba entryExecPorts) (rootBoundArenaPorts obl)

/-- A root-bound book (`SVR1`): the book's `SVB7` bytes, then its plain and oblivious entries, each
length-prefixed. The program's digest is of all of them, so a statement names the entry. -/
def encodeRootBoundBook (book : SemBook) : ByteArray :=
  let ba := pushU32 (ByteArray.mk #[0x53, 0x56, 0x52, 0x31]) 1 -- "SVR1"
  pushBytes (pushBytes (pushBytes ba (encodeSemBook book)) (encodeRootBoundEntry false)) (encodeRootBoundEntry true)

end PanZk.Zkvm.SemVmRootBound

#assert_std_axioms
  PanZk.Zkvm.SemVmRootBound.rootBound_reads
  PanZk.Zkvm.SemVmRootBound.unbound_entry_ignores_pre_root
  PanZk.Zkvm.SemVmRootBound.tooth_root_bound_refuses_foreign_pre_root
  PanZk.Zkvm.SemVmRootBound.runs_agree
  PanZk.Zkvm.SemVmRootBound.runs_extract
  PanZk.Zkvm.SemVmRootBound.arenaHashPtr_root_bound_transition_sound
  PanZk.Zkvm.SemVmRootBound.root_bound_trace_sound
