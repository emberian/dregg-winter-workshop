-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmField192
import PanZk.Zkvm.TransparentMachineIs

/-! # A proof over `GF(2^192)` that the verifier accepted

The verifier checks proofs over `GF(2^192)`, so a proof of its own run that it can check is one over `GF(2^192)`.
`machineBook_over192`: its regions mean there what they mean over `GF(2^320)`. `machine_trace_sound`: what the committed
trace of such a proof says of the child. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmField192 (over192 over192_of_rowless rowless FieldSat192 links_sound192)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

theorem gates_over192 : over192 (compile gatesSrc) = true := by kernel_decide

/-- Each region but `gatesSrc` multiplies no field values. -/
theorem others_rowless : ([entrySrc, digestSrc, replaySrc, treesSrc, segsSrc, loadsSrc, wordsSrc, columnsSrc].all
    fun s => s.ops.all rowless) = true := by kernel_decide

/-- **Each region of the verifier means over `GF(2^192)` what it means over `GF(2^320)`.** -/
theorem machineBook_over192 : ∀ src ∈ machineBook.srcs, over192 (compile src) = true := by
  have h := List.all_eq_true.mp others_rowless
  intro src hs
  by_cases hg : src = gatesSrc
  · exact hg ▸ gates_over192
  · refine over192_of_rowless (h src ?_)
    simp only [machineBook, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    grind

theorem machineBook_costs : ∀ src ∈ machineBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  have h : (machineBook.srcs.all fun s => decide (1 ≤ s.cost) && decide (s.cost < 2 ^ 64)) = true := by kernel_decide
  intro src hs
  simpa using List.all_eq_true.mp h src hs

/-- **What an accepted proof over `GF(2^192)` of a run of the verifier says.** `T` is the proof's committed trace: its lanes
satisfy their circuits and, over `GF(2^192)`, their field rows; its links hold; its sponge records and permutations are
`Keccak-p`'s. The statement is a run of region `0` on `(0, main)` with status `0`, and `D` is the descriptor of a child `c`
whose name the out record has. Then the run read other words of that name, which are given, or the block holds a proof's
streams, whose statement is the out record's. -/
theorem machine_trace_sound (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ machineBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ FieldSat192 (compile l.1) l.2)
    (hOk : T.LinksOk machineBook) (dom : UInt8) (hSponge : ∀ io, T.spongeRel io → realSponge 12 dom io)
    (hen : T.entry entryWEn = BitVec.allOnes 64) (hcopy : T.RootCopy entryRecord)
    (main : Nat) (hmain : main < 274877906944) (h2 : 2 ∣ main)
    (hreg : T.entry entryWRegion = 0#64) (ha0 : T.entry entryWArg0 = 0#64) (ha1 : T.entry entryWArg1 = BitVec.ofNat 64 main)
    (hst : T.entry entryWStatus = 0#64)
    (D : List (BitVec 64)) (c : Child) (hD : describes D c = true)
    (hname : ∀ i < 4, word (heapOf T.arena) (2 * (main + (T.entry entryWRet0).toNat) + i) = (nameOf 12 D).getD i 0#64) :
    (readBy (heapOf T.arena) main ≠ D ∧ nameOf 12 (readBy (heapOf T.arena) main) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j i, c.stated[j]? = some i →
        word (heapOf T.arena) (2 * (main + (T.entry entryWRet0).toNat) + 4 + j) = S 0 i := by
  have hb := bookSem_mono machineBook _ hSponge _
    ((links_sound192 machineBook machineBook_over192 machineBook_costs T hSat hOk).2 hen hcopy)
  exact machine_sound machineBook machineBook_is (heapOf T.arena) dom main hmain h2 (recOfVals (entryRecord.map T.entry))
    ⟨hb, hreg, ha0, ha1, rfl, hst⟩ D c hD hname

#assert_std_axioms machineBook_over192 machine_trace_sound

end PanZk.Zkvm.TransparentMachine
