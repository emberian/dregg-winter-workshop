-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgilePorts
import PanZk.Zkvm.GigacircuitShardRegions
import PanZk.ZkLean.ShardedReceiver

/-!
# Region 17 controls

Place an export and then an import of that very key in one shard, starting
with an empty export table prefix. Run the three activations (including the
terminal one) and check every reply against the final heap and sponge.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.PortChecks

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (isComp_scoped)
open PanZk.Zkvm.GigacircuitSparseRam (RunTree cellsHeap execRegion checkRun checkRun_sound realHash realSpongeB)
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.HolographicEnv.Shards (propSchema checkPorts)
open PanZk.ZkLean.HolographicEnv.Shards.Control (H)

set_option autoImplicit false
set_option maxRecDepth 8192

private abbrev Hash := List Word → Nat → List Word
private abbrev Cells := List (Word × Word)

private def asBlock (hash : Hash) : Sponge64 := fun (a,b,c,d,e,f,g,h) =>
  let r := hash [a,b,c,d,e,f,g,h] 4
  (r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, r.getD 3 0#64)

/-- Pointers 8 and 16 have the eight cells of `put_dag`, with a nonzero
payload and salt. Cells 24 and 25 hold their pointers. The single export
record starts at 26. The caller's state starts at 6. -/
private def arena (hash : Hash) : Cells :=
  let c := drglinkBusCommit48 (asBlock hash) propSchema (1#64,2#64,3#64,4#64) (5#64,6#64,7#64,8#64)
  let port := fun (d : Word) => [(d,propSchema), (c.w4,c.w5), (1#64,2#64), (3#64,4#64),
    (5#64,6#64), (7#64,8#64), (0#64,0#64), (0#64,0#64)]
  [(0#64,0#64), (0#64,0#64), (1#64,2#64), (3#64,4#64),
   (2#64,26#64), (0#64,0#64), (24#64,0#64), (0#64,4#64)] ++
  port 0#64 ++ port 3#64 ++
  [(0#64,8#64), (0#64,16#64), (propSchema,c.w4), (c.w5,0#64),
    (c.lo.1,c.lo.2.1), (c.lo.2.2.1,c.lo.2.2.2)]

private def run (hash : Hash) (cells : Cells) (n : Word := 2#64) : RunTree × Cells :=
  execRegion agileBook hash 3 cells 17#64 (n <<< 32) 6#64 3#64 []

private def success (hash : Hash) (sp : List Word → Bool) : Bool :=
  let (t, cs) := run hash (arena hash)
  let mem := cellsHeap cs
  checkRun agileBook mem sp 3 t &&
    decide (t.record = ⟨17#64, 2#64 <<< 32, 6#64, 3#64, 44#64, 0#64, 0#64, []⟩) &&
    (recAt mem (recAt mem 44#64).d).c == 1#64 &&
    !checkPorts [] (agilePorts (asBlock hash) mem 24#64 2#64)

#guard success realHash realSpongeB

private def bump (i : Nat) (second : Bool) (cs : Cells) : Cells :=
  let (a,b) := cs.getD i (0#64,0#64)
  cs.set i (if second then (a,b + 1#64) else (a + 1#64,b))

private def refused (cs : Cells) : Bool :=
  let (t, after) := run realHash cs
  checkRun agileBook (cellsHeap after) realSpongeB 3 t && t.record.status == 2#64

private def input := arena realHash

#guard refused (bump 2 false input)          -- export payload differs from the goal
#guard refused (input.set 16 (5#64,propSchema))  -- slot 2, still importing
#guard refused (bump 26 false input)         -- table schema
#guard refused (bump 26 true input)          -- table c4
#guard refused (bump 27 false input)         -- table c5
#guard refused (bump 28 false input)         -- table c0
#guard refused (bump 28 true input)          -- table c1
#guard refused (bump 29 false input)         -- table c2
#guard refused (bump 29 true input)          -- table c3

-- The table and both headers agree, but the recomputed high words differ.
#guard refused (bump 9 false (bump 17 false (bump 26 true input)))
#guard refused (bump 9 true (bump 17 true (bump 27 false input)))

-- Row 1 matches too. Its index equals the count, so the import must trap.
#guard refused (bump 22 false input ++ input.drop 26)

/- A nonzero full count can take the terminal path immediately. -/
#guard
  let (t, cs) := run realHash input 0x100000000#64
  checkRun agileBook (cellsHeap cs) realSpongeB 3 t &&
    decide (t.record = ⟨17#64, 0#64, 6#64, 3#64, 6#64, 2#64, 0#64, []⟩)

/-! The kernel proof uses the small sponge of `Shards.Control`. The guards
above use the book's real compression. -/

private def answer : Hash
  | [a,b,c,d,e,f,g,h], 4 =>
    let r := H (a,b,c,d,e,f,g,h)
    [r.1,r.2.1,r.2.2.1,r.2.2.2]
  | _, _ => []

private def valid : List Word → Bool
  | [a,b,c,d,e,f,g,h,i,j,k,l] => decide ((i,j,k,l) = H (a,b,c,d,e,f,g,h))
  | _ => false

private theorem valid_sound (io : List Word) (h : valid io = true) : SemSponge H io := by
  unfold valid at h
  split at h
  · have eq := of_decide_eq_true h
    exact eq
  · contradiction

private def sample := run answer (arena answer)
private def mem := cellsHeap sample.2

set_option maxHeartbeats 1500000 in
private theorem checked :
    checkRun agileBook mem valid 3 sample.1 = true ∧
    sample.1.record = ⟨17#64, 2#64 <<< 32, 6#64, 3#64, 44#64, 0#64, 0#64, []⟩ ∧
    recAt mem 0#64 = Dg.zero ∧ recAt mem 4#64 = ⟨2#64,26#64,0#64,0#64⟩ ∧
    recAt mem 6#64 = ⟨24#64,0#64,0#64,4#64⟩ ∧
    recAt mem 44#64 = ⟨24#64,38#64,40#64,42#64⟩ ∧ (recAt mem 42#64).c = 1#64 ∧
    checkPorts [] (agilePorts H mem 24#64 2#64) = false := by decide +kernel

/-- A successful run can meet the entire local contract while the
receiver rejects the very list whose fold the caller sees. -/
theorem local_only :
    ∃ (heap : Heap) (qs : List Block64),
      BookSem agileBook heap (ScopedSemSponge H (· ∈ qs))
        ⟨17#64, 2#64 <<< 32, 6#64, 3#64, 44#64, 0#64, 0#64, []⟩ ∧
      PortsChecked H (· ∈ qs) heap 2#64 26#64 0#64 24#64 2#64
        (recAt heap 38#64) (recAt heap 40#64).a (recAt heap 40#64).b 1#64 ∧
      checkPorts [] (agilePorts H heap 24#64 2#64) = false := by
  obtain ⟨ok, result, hz, hm, hst, out, cnt, refusedLink⟩ := checked
  have runOk := checkRun_sound agileBook mem valid (SemSponge H) valid_sound 3 sample.1 ok
  rw [result] at runOk
  obtain ⟨qs, _, book⟩ := bookSem_extract_spongeQueries runOk
  have ports := busPort_run (isComp_scoped H (· ∈ qs)) hz hm hst book
  simp only [out, cnt] at ports
  exact ⟨mem, qs, book, ports, refusedLink⟩

#assert_std_axioms local_only

end PanZk.Zkvm.SolanaSquared.Agile.PortChecks
