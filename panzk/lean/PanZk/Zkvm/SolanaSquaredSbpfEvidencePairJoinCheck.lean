-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairJoinBody

/-! Replay both branches of the region-47 data guard.
The first key is writable. Each invocation stamps its original byte length
and increments the data byte. The second key is the executable program. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.JoinCheck

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

-- Message at 14, program key at 12, key tables at 20, 40 and 60.
-- The data child returns its counters at 80. The corresponding account
-- buffers start at 100, 200 and 300, with the second key 16 cells later.
private def heap : Heap := fun p =>
  match p.toNat with
  | 0 => (4#64,0#64)
  | 1 => (0#64,8#64)
  | 2 | 6 | 10 => (14#64,0#64)
  | 3 => (60#64,0#64)
  | 7 => (20#64,0#64)
  | 11 => (40#64,0#64)
  | 12 | 13 => (42#64,42#64)
  | 14 => (0#64,0x02010001#64)
  | 20 => (100#64,0#64)
  | 40 => (200#64,0#64)
  | 60 => (300#64,0#64)
  | 24 => (116#64,0#64)
  | 44 => (216#64,0#64)
  | 64 => (316#64,0#64)
  | 81 => (1#64,0#64)
  | 100 | 200 => (0x101ff#64,0x1000101ff#64)
  | 300 => (0x101ff#64,0x101ff#64)
  | 111 => (5#64,6#64)
  | 211 => (6#64,7#64)
  | 311 => (5#64,7#64)
  | i =>
    let j := i % 100
    let w := if i < 100 then 0#64 else if j = 9 ∨ j = 25 then 1000000#64
      else if j = 10 then 1#64
      else if j = 16 then 0x10000ff#64
      else if (5 ≤ j ∧ j ≤ 8) ∨ (17 ≤ j ∧ j ≤ 20) then 42#64
      else 0#64
    (w,w)

private def readLog (ps : List Nat) : List (Query × Reply) :=
  ps.map fun i => (.read (w64 i),[(heap (w64 i)).1,(heap (w64 i)).2])

private def headerLog (i : Nat) : List (Query × Reply) :=
  let tripleAt := fun j => [100+16*i+j,200+16*i+j,300+16*i+j]
  let t := 4*i
  readLog ([20+t,40+t,60+t,21+t,61+t,41+t,61+t] ++ tripleAt 0 ++
    fixed.flatMap tripleAt ++ [12,13,61+t] ++ tripleAt 9)

private def dataLog : List (Query × Reply) :=
  readLog [111,211,311] ++ [(.alloc [heap 80#64,heap 81#64],[80#64])]

private def dataCarry := [100#64,200#64,300#64,BitVec.allOnes 64,BitVec.allOnes 64,BitVec.allOnes 64,0#64]
private def nextCarry := [20#64,40#64,60#64,12#64,0#64,0#64,0#64,1#64]
private def firstLog : List (Query × Reply) :=
  headerLog 0 ++ [(.call 48#64 0#64 1#64 2#64 dataCarry,[80#64,1#64,0#64])] ++
    readLog [80,81] ++ [(.call 47#64 1#64 2#64 1#64 nextCarry,[1#64,0#64,0#64])]

private def entry (a b net fi fo : Word) : SRec :=
  ⟨47#64,0#64,2#64,fi,net,fo,0#64,[20#64,40#64,60#64,12#64,0#64,0#64-a,0#64-b,0#64]⟩

private def dataRow : SRec := ⟨48#64,0#64,1#64,2#64,80#64,1#64,0#64,dataCarry⟩
private def lastRow : SRec := ⟨47#64,1#64,2#64,1#64,1#64,0#64,0#64,nextCarry⟩

/-- Check the entire outcome, including the addresses read and the records
of the children. Checking the return word alone would accept stale replies.
Every read comes from heap, and the allocation at 80 uses its two cells. -/
private def replay (r : SRec) (log : List (Query × Reply)) (children : List SRec) : Bool :=
  match book.srcs.find? (fun s => w64 s.regionId == r.region) with
  | none => false
  | some src =>
    let o := evalSrc src r.arg0 r.arg1 r.fuelIn r.carry (log.map Prod.snd)
    decide (r.carry.length = src.ncarry ∧ o = ⟨r.ret,r.fuelOut,r.status,log⟩ ∧
      o.log.filterMap callRec = children)

#guard replay dataRow dataLog []
#guard replay lastRow (headerLog 1) []
#guard replay (entry 2#64 2#64 1#64 3#64 0#64) firstLog [dataRow,lastRow]
#guard !replay (entry 2#64 1#64 1#64 3#64 0#64) firstLog [dataRow,lastRow]

/-- Even allowing arbitrary replies, fuel and sponge, the only possible
counts on this heap include both physical stamps and only one net write. -/
theorem forcedCounts {sponge : SpongeRel} {a b net fi fo : Word}
    (run : BookSem book heap sponge (entry a b net fi fo)) :
    a = 2#64 ∧ b = 2#64 ∧ net = 1#64 := by
  have checks := joinChecks_of_call (mem := heap) (sponge := sponge) (p := 0#64) (program := 12#64)
    (ca := a) (cb := b) (cn := net) (fi := fi) (fo := fo) run
  have counts := checks.accounting (by decide +kernel) rfl rfl
  rw [counts.first,counts.second,counts.net]
  decide +kernel

#assert_std_axioms forcedCounts

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.JoinCheck
