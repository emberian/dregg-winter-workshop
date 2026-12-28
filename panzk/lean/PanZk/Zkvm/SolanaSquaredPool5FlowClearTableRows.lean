-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearPlain

/-! Check the seven active outer lanes of the two-order proof.
The verifier's two entry rows run here too. Their actual calls into
the remaining verifier regions are the boundary of this projection. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.HiddenLayoutWf (chunkWidths)
open PanZk.Zkvm.HiddenPointer (PLay)
open Dsig.Piop.PointerLink (entryVarsOf)

set_option autoImplicit false

abbrev Row := Nat → Word
abbrev Valid (mem : Heap) := BookSem spendBook mem (realSponge 12 0x1f)

/-- An actual word lane, including the ordered subcalls. -/
structure Node where
  result : SRec
  calls : List SRec

def Node.runs (mem : Heap) (n : Node) :=
  SemVmRefine.Runs spendBook mem (realSponge 12 0x1f) n.result n.calls

theorem Node.close {mem : Heap} {n : Node} (ok : n.runs mem)
    (children : ∀ c ∈ n.calls, Valid mem c) : Valid mem n.result :=
  .mk _ _ ok children

def arenaRead (mem : Heap) (w : Row) (p : Port) :=
  match p.addr with
  | none => false
  | some a => decide (p.vals.map w = [(mem (w a)).1, (mem (w a)).2])

def arenaOK (mem : Heap) (w : Row) (ps : List Port) :=
  ps.all fun p => !(w p.en).getLsbD 0 || arenaRead mem w p

theorem arena_reads {mem : Heap} {w : Row} {ps : List Port} (ok : arenaOK mem w ps = true) :
    ∀ p ∈ ps, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(mem (w a)).1, (mem (w a)).2] := by
  intro p hp enabled
  have h := List.all_eq_true.mp ok p hp
  cases ha : p.addr with
  | none => simp only [enabled, Bool.not_true, Bool.false_or, arenaRead, ha] at h; cases h
  | some a => exact ⟨a, rfl, by simpa only [enabled, Bool.not_true, Bool.false_or, arenaRead, ha, decide_eq_true_eq] using h⟩

def tableOK (w : Row) : PanZk.Zkvm.SemVmRegionsEmit.Effect → Bool
  | .tread tp =>
    let j := (w tp.key).toNat
    !(w tp.en).getLsbD 0 || decide (j < tp.tbl.length ∧ tp.vals.map w = tp.tbl.getD j [])
  | _ => true

def hashesOK (w : Row) (ps : List Port) :=
  ps.all fun p => !(w p.en).getLsbD 0 ||
    (TraceHashes.sponge (p.vals.map w) || TraceHashes.permutation (p.vals.map w))

/-- These particular rows are word-only, which we also check. No
assumption about the field rows in the other verifier regions. -/
def runRow (mem : Heap) (c : CompiledSemRegion) (w : Row) : Option Node :=
  if c.bx.isEmpty && decide (c.blockSlots = 0) &&
      decide (w wEn = BitVec.allOnes 64) && decide (c.circuit.Sat w) &&
      arenaOK mem w c.arenaPorts && hashesOK w c.hashPorts && c.effects.all (tableOK w) then
    some ⟨recOfVals (c.record.map w), laneCalls c w⟩
  else none

theorem runRow_sound {mem : Heap} {src : SemSrc} {w : Row} {n : Node}
    (member : src ∈ spendBook.srcs)
    (ok : runRow mem (compile src) w = some n) : n.runs mem := by
  unfold runRow at ok
  obtain ⟨guards, result⟩ := guards_passed ok
  cases Option.some.inj result
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at guards
  obtain ⟨⟨⟨⟨⟨⟨bx, slots⟩, en⟩, sat⟩, arena⟩, hashes⟩, tabs⟩ := guards
  have field : (compile src).FieldSat w := by
    constructor
    · intro r hr; rw [bx] at hr; cases hr
    · intro j hj; rw [slots] at hj; omega
  obtain ⟨low, high⟩ := compatibility.costs _ member
  refine lane_runs spendBook src member low high w sat field en mem _
    (arena_reads arena) ?_ ?_
  · intro p hp enabled
    have h := List.all_eq_true.mp hashes p hp
    simp only [enabled, Bool.not_true, Bool.false_or, Bool.or_eq_true, TraceHashes.sponge_iff,
      TraceHashes.permutation_iff] at h
    exact h
  · intro tp ht enabled
    have h := List.all_eq_true.mp tabs _ ht
    simp only [tableOK, enabled, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    exact ⟨_, h.1, by simp, h.2⟩

structure Pair (α : Type) where
  a : α
  b : α

def Pair.get {α : Type} (p : Pair α) (i : Nat) := if i = 0 then p.a else p.b

def runPair (mem : Heap) (src : SemSrc) (rows : Pair Row) : Option (Pair Node) := do
  let c := compile src
  let a ← runRow mem c rows.a
  let b ← runRow mem c rows.b
  return ⟨a,b⟩

theorem pair_runs {mem : Heap} {src : SemSrc} {w : Pair Row} {nodes : Pair Node}
    (member : src ∈ spendBook.srcs)
    (ok : runPair mem src w = some nodes) :
    nodes.a.runs mem ∧ nodes.b.runs mem := by
  unfold runPair at ok
  obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, hb, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj ok
  exact ⟨runRow_sound member ha, runRow_sound member hb⟩

/-- The root plus two walks, two charged spends and two verifier entries. -/
structure Tree where
  root : Node
  walk : Pair Node
  spend : Pair Node
  machine : Pair Node

structure Rows where
  root : Row
  walk : Pair Row
  spend : Pair Row
  machine : Pair Row

def rowsRun (mem : Heap) (r : Rows) : Option Tree := do
  let head ← runRow mem (compile ordersRegion) r.root
  let walk ← runPair mem walkRegion r.walk
  let spend ← runPair mem spendRegion r.spend
  let machine ← runPair mem TransparentMachine.entrySrc r.machine
  return ⟨head, walk, spend, machine⟩

structure Ran (mem : Heap) (t : Tree) : Prop where
  root : t.root.runs mem
  walk : t.walk.a.runs mem ∧ t.walk.b.runs mem
  spend : t.spend.a.runs mem ∧ t.spend.b.runs mem
  machine : t.machine.a.runs mem ∧ t.machine.b.runs mem

theorem rows_ran {mem : Heap} {r : Rows} {t : Tree} (ok : rowsRun mem r = some t) :
    Ran mem t := by
  unfold rowsRun at ok
  obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, hb, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, hc, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d, hd, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj ok
  have ho : ordersRegion ∈ spendBook.srcs :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw : walkRegion ∈ spendBook.srcs :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hs : spendRegion ∈ spendBook.srcs := List.mem_append_right _ List.mem_cons_self
  have hm : TransparentMachine.entrySrc ∈ spendBook.srcs := List.mem_cons_self
  exact ⟨runRow_sound ho ha, pair_runs hw hb, pair_runs hs hc, pair_runs hm hd⟩

/-- The hashes in the spend statements cannot substitute for linking
the complete records, including their return locations and fuel. -/
def connected (t : Tree) : Bool :=
  decide (t.root.calls = [t.walk.a.result] ∧
    t.walk.a.calls = [t.spend.a.result, t.walk.b.result] ∧
    t.walk.b.calls = [t.spend.b.result] ∧
    t.spend.a.calls = [t.machine.a.result] ∧
    t.spend.b.calls = [t.machine.b.result] ∧
    t.machine.a.calls.map SRec.region = [1,2,4,3,8] ∧
    t.machine.b.calls.map SRec.region = [1,2,4,3,8])

def Tree.remaining (t : Tree) := t.machine.a.calls ++ t.machine.b.calls

/-- Only the exact calls from the two verifier entries remain.
Each caller, including the two entry lanes, was re-executed. -/
theorem Ran.close {mem : Heap} {t : Tree} (run : Ran mem t)
    (edges : connected t = true) (rest : ∀ c ∈ t.remaining, Valid mem c) :
    Valid mem t.root.result := by
  obtain ⟨root, first, last, left, right, _⟩ := of_decide_eq_true edges
  have a := Node.close run.machine.1 fun c h => rest c (List.mem_append_left _ h)
  have b := Node.close run.machine.2 fun c h => rest c (List.mem_append_right _ h)
  have s := Node.close run.spend.1 (by rw [left]; simpa using a)
  have u := Node.close run.spend.2 (by rw [right]; simpa using b)
  have v := Node.close run.walk.2 (by rw [last]; simpa using u)
  have w := Node.close run.walk.1 (by rw [first]; simpa using And.intro s v)
  exact Node.close run.root (by rw [root]; simpa using w)

#assert_std_axioms runRow_sound pair_runs rows_ran Ran.close

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable
