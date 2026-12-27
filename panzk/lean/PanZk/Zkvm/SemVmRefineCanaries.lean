-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GuestRoutes
import PanZk.Zkvm.SemVmRefine
import Dsig.Tactics.KernelDecide

/-! # `PanZk.Zkvm.SemVmRefineCanaries` — runs that meet `SemVmRefine`'s hypotheses, and teeth on them

`SemVmRefine` states what a satisfying assignment of a compiled region means and what an accepted
trace means (`compile_refines`, `book_sound`, `book_sound_ports`). This module holds the concrete
runs: small books, the executor's words for a run of each, and the theorems that those words meet
every hypothesis (so the hypotheses are satisfiable together) and that a changed word fails one
(so each hypothesis is load-bearing). Its declarations are in the namespace
`PanZk.Zkvm.SemVmRefine`.

A fact about a compiled fixture is the kernel's evaluation of a closed term over the fixture's few
words, asked for with `kernel_decide` (`Dsig.Tactics.KernelDecide`) and never with
`decide +kernel`: when a run's words stop matching the compiler, `decide +kernel` re-evaluates the
instance in the elaborator to explain the failure, for minutes and gigabytes, where `kernel_decide`
reports the kernel's refusal. A fact about the 512 bits of a slot is read off the slot's words
(`evalSlot_laneSlots`, `tailZero_laneSlots`), never decided bit by bit: deciding
`∀ t : Fin 512, 320 ≤ t.val → …` for four slots took 600 MB.
-/

namespace PanZk.Zkvm.SemVmRefine

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open Dsig.BinField (BinExt320)
open PanZk.Zkvm.BinExtRecursion (BinExtLin BinExtRow BinExtTerm evalLin evalLinTerms evalSlot TailZero frob
  canonicalSlot tailZero_canonicalSlot)
open ESt

set_option autoImplicit false

/-! ## A two-lane call, and a read of the heap -/

/-- Region 1: returns `arg0`. -/
def idSrc : SemSrc := SP.region 1 "id" 1 SP.arg0

/-- Region 0: calls region 1 on `(arg0, arg1)` and returns its answer. -/
def callerSrc : SemSrc := SP.region 0 "caller" 1 do
  let one ← SP.const 1#64
  SP.call one one 0 1

/-- Region 0: reads cell `arg0` and returns its first word. -/
def rdSrc : SemSrc := SP.region 0 "rd" 1 do
  let one ← SP.const 1#64
  let (f, _) ← SP.consRead one 0
  return f

def tinyBook : SemBook := ⟨"tiny", .keccak256, .retWord, [callerSrc, idSrc]⟩
def rdBook : SemBook := ⟨"rd", .keccak256, .retWord, [rdSrc]⟩

def wOf (l : List (BitVec 64)) : Nat → BitVec 64 := fun i => l.getD i 0#64

/-- The `id` lane on `(7, 0)` with fuel `4`: returns `7` with fuel `3`. -/
def wId : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 7#64, 0#64, 4#64, 1#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, 7#64]

/-- The `caller` lane on `(7, 0)` with fuel `5`: calls `id` with fuel `4`, which returns `(7, 3, 0)`. -/
def wCaller : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 7#64, 0#64, 5#64, 0#64, 0#64, BitVec.allOnes 64, 1#64, 4#64, 7#64, 3#64, 0#64, 0#64,
    0#64, 3#64, 7#64]

/-- The `rd` lane on cell `42` with fuel `3`, its read answered `(999, 0)`. -/
def wRd : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 42#64, 0#64, 3#64, 0#64, 0#64, BitVec.allOnes 64, 999#64, 0#64, 0#64, 2#64, 999#64]

theorem tiny_lanes_sat :
    (compile callerSrc).circuit.Sat wCaller ∧ (compile idSrc).circuit.Sat wId ∧ (compile rdSrc).circuit.Sat wRd := by
  simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
  kernel_decide

/-- **`compile_refines` pins the outputs.** The `id` lane with `ret0 = 6` (its `arg0` is `7`) satisfies
no row set of its circuit. -/
theorem tooth_refines_rejects_wrong_ret :
    ¬ (compile idSrc).circuit.Sat
      (wOf [BitVec.allOnes 64, 7#64, 0#64, 4#64, 1#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, 6#64]) := by
  simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
  kernel_decide

/-- The `caller` lane's record. -/
theorem caller_record : recOfVals ((compile callerSrc).record.map wCaller) = ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ := by
  kernel_decide

/-- **`book_sound`'s hypotheses hold for a two-lane trace.** `caller` calls `id` with fuel `4`;
both lanes satisfy their circuits, the call port reads the `id` lane's record, and there are no
arena or hash ports. The caller's record `(0, 7, 0, 5, 7, 3, 0)` is in the book's semantics. -/
theorem tooth_book_sound_satisfiable :
    BookSem tinyBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ := by
  obtain ⟨hc, hi, _⟩ := tiny_lanes_sat
  have h := book_sound tinyBook (by decide) (fun _ => (0#64, 0#64)) (fun _ => True)
    [(callerSrc, wCaller), (idSrc, wId)]
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [tinyBook], hc, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩
      · exact ⟨by simp [tinyBook], hi, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> kernel_decide)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> kernel_decide)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> kernel_decide)
    (hTable_none _ (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> kernel_decide))
    (callerSrc, wCaller) List.mem_cons_self rfl
  rw [caller_record] at h
  exact h

/-- The real call to `id` starts exactly one chain. A second copy of
its lane has no incoming call to account for the extra execution. -/
theorem tiny_call_accounting :
    BookSem tinyBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ ∧
    GuestRoutes.runCount [(callerSrc, wCaller), (idSrc, wId)] 0 ≤ 1 ∧
    GuestRoutes.chainCount [(callerSrc, wCaller), (idSrc, wId)] 1 ≤ 1 ∧
    GuestRoutes.checkCalls tinyBook [(callerSrc, wCaller), (idSrc, wId), (idSrc, wId)] = false := by
  have pass : GuestRoutes.checkCalls tinyBook [(callerSrc, wCaller), (idSrc, wId)] = true := by
    simp only [GuestRoutes.checkCalls, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by kernel_decide, ?_⟩, ?_⟩, by kernel_decide⟩, by kernel_decide⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_eq_true, List.contains_iff_mem]
      exact ⟨⟨List.mem_cons_self, by kernel_decide⟩,
        ⟨List.mem_cons_of_mem _ List.mem_cons_self, by kernel_decide⟩, True.intro⟩
    · apply beq_iff_eq.mpr
      apply congrArg (fun ids : List Nat => ids.mergeSort (fun a b => decide (a ≤ b)))
      kernel_decide
  have h := GuestRoutes.checked_binding_bound (owner := 0) (target := 1) pass (by kernel_decide)
  refine ⟨tooth_book_sound_satisfiable, h.1, h.2, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [GuestRoutes.checkCalls, Bool.and_eq_true, beq_iff_eq] at bad
  have len := congrArg List.length bad.1.1.2
  rw [List.length_mergeSort, List.length_mergeSort] at len
  revert len
  kernel_decide

/-- **`book_sound_ports`' hypotheses hold for a two-lane trace** (`tooth_book_sound_satisfiable` with
the lanes in tables: the lookup call is certified by the lookup, and there is no adjacent or aligned
port, so `AdjFact` and `AlignedFact` hold). -/
theorem tooth_book_sound_ports_satisfiable :
    BookSem tinyBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ := by
  obtain ⟨hc, hi, _⟩ := tiny_lanes_sat
  have hadj : (compile callerSrc).adjPorts = [] ∧ (compile idSrc).adjPorts = [] := by kernel_decide
  have hal : (compile callerSrc).alignedPorts = [] ∧ (compile idSrc).alignedPorts = [] := by kernel_decide
  have hsp : (compile callerSrc).staticPorts = [] ∧ (compile idSrc).staticPorts = [] := by kernel_decide
  have hmem : ∀ l, l ∈ tableLanes [(callerSrc, [wCaller]), (idSrc, [wId])] → l = (callerSrc, wCaller) ∨ l = (idSrc, wId) := by
    intro l hl; simpa [tableLanes] using hl
  have h := book_sound_ports tinyBook (by decide) (fun _ => (0#64, 0#64)) (fun _ => True)
    [(callerSrc, [wCaller]), (idSrc, [wId])] (fun _ _ _ => [])
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl
      · exact ⟨by simp [tinyBook], hc, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩
      · exact ⟨by simp [tinyBook], hi, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl <;> kernel_decide)
    (by
      intro t ht i hi p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hadj.1] at hp; exact absurd hp (by simp)
      · rw [hadj.2] at hp; exact absurd hp (by simp))
    ⟨fun t ht i hi lp hlp => by
      have hm := mem_staticPorts.mpr (Or.inl ⟨lp, hlp, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hsp.1] at hm; exact absurd hm (by simp)
      · rw [hsp.2] at hm; exact absurd hm (by simp),
     fun t ht i hi cp target hcp ha hr => by
      have hm := mem_staticPorts.mpr (Or.inr ⟨cp, target, hcp, ha, hr, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hsp.1] at hm; exact absurd hm (by simp)
      · rw [hsp.2] at hm; exact absurd hm (by simp)⟩
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl <;> kernel_decide)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl <;> kernel_decide)
    ⟨fun t ht i hi p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hal.1] at hp; exact absurd hp (by simp)
      · rw [hal.2] at hp; exact absurd hp (by simp),
     fun t ht p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hal.1] at hp; exact absurd hp (by simp)
      · rw [hal.2] at hp; exact absurd hp (by simp),
     fun t ht i hi p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hal.1] at hp; exact absurd hp (by simp)
      · rw [hal.2] at hp; exact absurd hp (by simp)⟩
    (tableFact_none _ (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> kernel_decide))
    (callerSrc, wCaller) (by simp [tableLanes]) rfl
  rw [caller_record] at h
  exact h

/-! The executor's run of `staticReadsBook` on `(n, s₀) = (2, 5)` with fuel `100`: the start lane,
two rows of the state chain and two rows of the reader. Row `0` of the reader reads row `1` of the
chain (a shift, enabled) and row `0` (a broadcast); row `1` reads row `0` (its shift is disabled);
the start's two `SP.callRow0` calls anchor row `0` of region `1` (`(0, 2, 5)`) AND row `0` of
region `2` (`(0, 2, 0)`). -/

def wSr0 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 2#64, 5#64, 100#64, 0#64, 3#64, BitVec.allOnes 64, 18446744073709551614#64,
    BitVec.allOnes 64, 1#64, 99#64, 5#64, 97#64, 0#64, 0#64, BitVec.allOnes 64, 2#64, 10680138878943919125#64,
    95#64, 0#64, 0#64, 0#64, 95#64, 10680138878943919125#64]

def wSt0 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 0#64, 2#64, 99#64, 1#64, 0#64, BitVec.allOnes 64, 5#64, 1#64, 18446744073709551614#64,
    11400714819323198485#64, BitVec.allOnes 64, 10680138878943919125#64, 98#64, 10680138878943919125#64, 97#64,
    0#64, 0#64, 0#64, 97#64, 5#64]

def wSt1 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 2#64, 98#64, 1#64, 1#64, BitVec.allOnes 64, 10680138878943919125#64, 2#64, 0#64,
    11400714819323198486#64, 0#64, 13051175851967965422#64, 97#64, 0#64, 97#64, 0#64, 0#64, 0#64, 97#64,
    10680138878943919125#64]

def wSd0 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 0#64, 2#64, 97#64, 2#64, 0#64, BitVec.allOnes 64, 0#64, 1#64, 18446744073709551614#64,
    BitVec.allOnes 64, 1#64, 96#64, 1#64, 2#64, 98#64, 10680138878943919125#64, 97#64, 0#64,
    10680138878943919125#64, BitVec.allOnes 64, 0#64, 2#64, 99#64, 5#64, 97#64, 0#64, 5#64, BitVec.allOnes 64,
    0#64, 0#64, 0#64, BitVec.allOnes 64, BitVec.allOnes 64, 10680138878943919165#64, 10680138878943919125#64,
    95#64, 0#64, 0#64, 10680138878943919125#64, 0#64, 95#64, 10680138878943919125#64]

def wSd1 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 2#64, 96#64, 2#64, 31#64, BitVec.allOnes 64, 10680138878943919165#64, 2#64,
    0#64, 0#64, 1#64, 95#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 2#64, 99#64, 5#64, 97#64,
    0#64, 5#64, 18446744073709551584#64, 18446744073709551614#64, 0#64, 0#64, BitVec.allOnes 64, 0#64,
    10680138878943919125#64, 0#64, 95#64, 0#64, 0#64, 10680138878943919125#64, 0#64, 95#64,
    10680138878943919125#64]

/-- The run's tables, one per region. -/
def staticReadsTabs : List (SemSrc × List (Nat → BitVec 64)) :=
  [(staticReadsStart, [wSr0]), (staticReadsTbl, [wSt0, wSt1]), (staticReadsRd, [wSd0, wSd1])]

theorem staticReads_start_record :
    recOfVals ((compile staticReadsStart).record.map wSr0) =
      ⟨0#64, 2#64, 5#64, 100#64, 10680138878943919125#64, 95#64, 0#64, []⟩ := by
  kernel_decide

/-- The run's static reads: two enabled at row `0` of the reader, one at row `1`. -/
theorem staticReads_reads_enabled :
    (((compile staticReadsRd).effects.filterMap Effect.asLook).map fun lp =>
      ((wSd0 lp.en).getLsbD 0, (wSd1 lp.en).getLsbD 0)) = [(true, false), (true, true)] := by
  kernel_decide

/-- Both start calls are row-0 anchored (`SP.callRow0`), pinning both producer row `0` (region 1)
and reader row `0` (region 2) with zero unanchored `ExecLookup` calls. -/
theorem staticReads_start_row0_calls :
    (((compile staticReadsStart).effects.filterMap Effect.asCallRow0).map Prod.snd) = [1, 2] ∧
    (compile staticReadsStart).lookupExecPorts = [] := by
  kernel_decide

/-- **Tooth: row-0 calls refuse displaced lanes at row `0` of EITHER producer OR reader.**
Swapping producer rows `[wSt1, wSt0]` OR swapping reader rows `[wSd1, wSd0]` fails `CallRow0Ok`
(and therefore `StaticFact`), closing both producer-head and reader-origin displacement. -/
theorem tooth_keyed_read_other_lane :
    (¬ ∀ ct ∈ (compile staticReadsStart).effects.filterMap Effect.asCallRow0,
        CallRow0Ok [(staticReadsStart, [wSr0]), (staticReadsTbl, [wSt1, wSt0]), (staticReadsRd, [wSd0, wSd1])]
          wSr0 ct) ∧
    (¬ ∀ ct ∈ (compile staticReadsStart).effects.filterMap Effect.asCallRow0,
        CallRow0Ok [(staticReadsStart, [wSr0]), (staticReadsTbl, [wSt0, wSt1]), (staticReadsRd, [wSd1, wSd0])]
          wSr0 ct) := by
  unfold CallRow0Ok; kernel_decide

/-- `staticReadsBook` reads region 1 by position, has region 2 as a cross-region shift reader,
both regions are single-port chains (`peeksChains = true`), and region 2's row-0 origin is anchored
(`originAnchored = true`). -/
theorem staticReads_peeked :
    peeked staticReadsBook = [1, 1] ∧ shiftReaders staticReadsBook = [2] ∧
    peeksChains staticReadsBook = true ∧ originAnchored staticReadsBook = true := by
  kernel_decide

theorem tooth_unanchored_shift_reader_refused :
    peeksChains unanchoredStaticReadsBook = true ∧ originAnchored unanchoredStaticReadsBook = false := by
  kernel_decide

/-- **The run's tables meet the single-chain check on BOTH producer and reader**, and row `1` of
both chains is the adjacent callee of row `0`. -/
theorem staticReads_one_chain :
    ChainFact staticReadsBook staticReadsTabs ∧ ChainTo (staticReadsTbl, [wSt0, wSt1]) 1 ∧
      ChainTo (staticReadsRd, [wSd0, wSd1]) 1 := by
  have hcT : ChainAt (staticReadsTbl, [wSt0, wSt1]) := by unfold ChainAt; kernel_decide
  have hcD : ChainAt (staticReadsRd, [wSd0, wSd1]) := by unfold ChainAt; kernel_decide
  refine ⟨fun t ht hp => ?_, ?_, ?_⟩
  · simp only [staticReadsTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact absurd hp (by kernel_decide)
    · exact hcT
    · exact hcD
  · exact (chain_position_is_key [(staticReadsTbl, [wSt0, wSt1])] _ List.mem_cons_self (by kernel_decide)
      (by kernel_decide)
      (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          (simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; kernel_decide))
      (by unfold AdjFact; kernel_decide) hcT 1 (by decide) (by kernel_decide)).1
  · exact (chain_position_is_key [(staticReadsRd, [wSd0, wSd1])] _ List.mem_cons_self (by kernel_decide)
      (by kernel_decide)
      (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          (simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; kernel_decide))
      (by unfold AdjFact; kernel_decide) hcD 1 (by decide) (by kernel_decide)).1

/-- The state chain's table with the run's chain laid out twice: the second forgery's shape. -/
def twoChains : SemSrc × List (Nat → BitVec 64) := (staticReadsTbl, [wSt0, wSt1, wSt0, wSt1])

/-- **Tooth: a second chain in the table.** Every enabled adjacent port of the doubled table holds
its next row's record, so the shift check accepts it (`AdjFact`); the single-chain check does not
(`ChainAt` fails at row `2`, enabled after a row that calls nothing), and without it the
conclusion is false: row `2` is enabled and is not reached from row `0`. -/
theorem tooth_second_chain :
    AdjFact [twoChains] ∧ ¬ ChainAt twoChains ∧ (twoChains.2[2] wEn).getLsbD 0 = true ∧ ¬ ChainTo twoChains 2 := by
  refine ⟨by unfold AdjFact twoChains; kernel_decide, by unfold ChainAt twoChains; kernel_decide,
    by kernel_decide, ?_⟩
  rintro ⟨_, _, p, hp, hen, _⟩
  exact absurd (⟨p, hp, hen⟩ : ∃ p ∈ (compile staticReadsTbl).adjPorts, (wSt1 p.en).getLsbD 0 = true)
    (by kernel_decide)

/-- A start that reads row `0` of region `1` by position and returns its `ret0`. -/
def peekStartSrc : SemSrc := SP.region 0 "peek_start" 1 do
    let one ← SP.const 1#64
    let r ← SP.peek one 1 (.row 0) 0
    pure (r.getD 3 0)

/-- **Tooth: a read by position of a region that is no chain.** A book whose start reads region `1`
by position, where region `1` (`idSrc`) calls nothing, is not one `sem_vm` loads. -/
theorem tooth_peek_no_chain :
    peeked ⟨"peek_no_chain", .turboShake12, .retWord, [peekStartSrc, idSrc]⟩ = [1] ∧
      peeksChains ⟨"peek_no_chain", .turboShake12, .retWord, [peekStartSrc, idSrc]⟩ = false := by
  kernel_decide

/-- **`book_sound_ports` on a run with static reads enabled.** The executor's run of
`staticReadsBook` meets every hypothesis, `StaticFact` included with three enabled reads (a shift
across regions and two broadcasts), so the start lane's record, returning
`s₁ ^ (s₀ << 3) ^ (s₀ << 3) = s₁`, is in the book's semantics. -/
theorem tooth_static_reads_satisfiable :
    BookSem staticReadsBook (fun _ => (0#64, 0#64)) (fun _ => True)
      ⟨0#64, 2#64, 5#64, 100#64, 10680138878943919125#64, 95#64, 0#64, []⟩ := by
  have hmem : ∀ l, l ∈ tableLanes staticReadsTabs → l = (staticReadsStart, wSr0) ∨ l = (staticReadsTbl, wSt0) ∨
      l = (staticReadsTbl, wSt1) ∨ l = (staticReadsRd, wSd0) ∨ l = (staticReadsRd, wSd1) := by
    intro l hl; simpa [tableLanes, staticReadsTabs] using hl
  have hal : (compile staticReadsStart).alignedPorts = [] ∧ (compile staticReadsTbl).alignedPorts = [] ∧
      (compile staticReadsRd).alignedPorts = [] := by kernel_decide
  have hal' : ∀ t ∈ staticReadsTabs, (compile t.1).alignedPorts = [] := by
    intro t ht
    simp only [staticReadsTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hal.1
    · exact hal.2.1
    · exact hal.2.2
  have h := book_sound_ports staticReadsBook (by kernel_decide) (fun _ => (0#64, 0#64)) (fun _ => True)
    staticReadsTabs (fun _ _ _ => [])
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [staticReadsBook], by
          simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; kernel_decide,
          fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;> kernel_decide)
    (by unfold AdjFact staticReadsTabs; kernel_decide)
    (staticFact_of_lookOk _ ⟨by unfold LookOk staticReadsTabs; kernel_decide,
      by unfold CallRow0Ok staticReadsTabs; kernel_decide⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;> kernel_decide)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;> kernel_decide)
    ⟨fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp)⟩
    (tableFact_none _ (by
      intro t ht
      simp only [staticReadsTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> kernel_decide))
    (staticReadsStart, wSr0) (by simp [tableLanes, staticReadsTabs]) (by kernel_decide)
  rw [staticReads_start_record] at h
  exact h

theorem rdSrc_eq : rdSrc = ⟨0, "rd", 1, [.const 1#64, .consRead 2 0], 3, 0, 0⟩ := by decide

theorem rd_record : recOfVals ((compile rdSrc).record.map wRd) = ⟨0#64, 42#64, 0#64, 3#64, 999#64, 2#64, 0#64, []⟩ := by
  kernel_decide

/-- **The heap hypothesis is load-bearing.** The `rd` lane answers its read of cell `42` with
`(999, 0)` and satisfies its circuit; it has no exec or hash port. If the heap holds `(999, 0)` at
cell `42` its record (returning `999`) is in the semantics; if the heap holds `(0, 0)` there (the
arena hypothesis fails) it is not: every run reads `0`. -/
theorem tooth_heap_load_bearing :
    BookSem rdBook (fun _ => (999#64, 0#64)) (fun _ => True) ⟨0#64, 42#64, 0#64, 3#64, 999#64, 2#64, 0#64, []⟩ ∧
    ¬ BookSem rdBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 42#64, 0#64, 3#64, 999#64, 2#64, 0#64, []⟩ := by
  obtain ⟨_, _, hr⟩ := tiny_lanes_sat
  refine ⟨?_, fun h => ?_⟩
  · have h := book_sound rdBook (by decide) (fun _ => (999#64, 0#64)) (fun _ => True) [(rdSrc, wRd)]
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact ⟨by simp [rdBook], hr, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩)
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; kernel_decide)
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; kernel_decide)
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; kernel_decide)
      (hTable_none _ (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; kernel_decide))
      (rdSrc, wRd) List.mem_cons_self rfl
    rw [rd_record] at h
    exact h
  · cases h with
    | mk r calls hrun _ =>
      obtain ⟨src, hsrc, _, _, rs, hret, _, _, _, hok⟩ := hrun
      simp only [rdBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
      subst hsrc
      simp only at hret hok
      rw [rdSrc_eq] at hret hok
      have hlog : (evalSrc ⟨0, "rd", 1, [.const 1#64, .consRead 2 0], 3, 0, 0⟩ 42#64 0#64 3#64 [] rs).log =
          [(.read 42#64, rs.headD [])] := by
        simp [evalSrc, einit, estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply]
      have h0 := hok _ (by rw [hlog]; exact List.mem_cons_self)
      simp only [ReplyOk] at h0
      simp [evalSrc, einit, estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply] at hret
      cases rs with
      | nil => simp at h0
      | cons r rs' =>
        simp only [List.headD_cons] at h0
        subst h0
        simp at hret

/-! ### A public table read: `TableFact` is satisfiable, and its reply is the table's row -/

/-- A public table of three rows of two words. -/
def tblRows : List (List (BitVec 64)) := [[10#64, 11#64], [20#64, 21#64], [30#64, 31#64]]

/-- Region 0: reads the row its key `1` names (checked at row `1` of the table, a broadcast) and
returns the xor of its words, `20 ^ 21 = 1`. -/
def tblSrc : SemSrc := SP.region 0 "table_read" 1 do
  let one ← SP.const 1#64
  let v ← SP.tread one one tblRows (.row 1) 2
  SP.xor (v.getD 0 0) (v.getD 1 0)

def tblBook : SemBook := ⟨"table_read", .turboShake12, .retWord, [tblSrc]⟩

theorem tblSrc_eq : tblSrc = ⟨0, "table_read", 1, [.const 1#64, .tread 2 2 tblRows (.row 1) 2, .xor 3 4], 5, 0, 0⟩ := by
  decide

/-- The executor's run of `tblBook` on `(0, 0)` with fuel `100` (`jit.eval_1_vec`'s words): the
key `1` at word `7`, the row `(20, 21)` at words `8, 9`. -/
def wTbl : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 0#64, 0#64, 100#64, 0#64, 3#64, BitVec.allOnes 64, 1#64, 20#64, 21#64, 0#64, 99#64, 1#64]

/-- **`book_sound_ports` on a run with a public table read enabled.** The executor's run of
`tblBook` meets every hypothesis, `TableFact` included (the read holds `tableRec tblRows 1`), so
its record, returning `20 ^ 21 = 1`, is in the book's semantics. -/
theorem tooth_table_read_satisfiable :
    BookSem tblBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 0#64, 0#64, 100#64, 1#64, 99#64, 0#64, []⟩ := by
  have hmem : ∀ l, l ∈ tableLanes [(tblSrc, [wTbl])] → l = (tblSrc, wTbl) := by
    intro l hl; simpa [tableLanes] using hl
  have hal : (compile tblSrc).alignedPorts = [] := by kernel_decide
  have hal' : ∀ t ∈ [(tblSrc, [wTbl])], (compile t.1).alignedPorts = [] := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; exact hal
  have h := book_sound_ports tblBook (by kernel_decide) (fun _ => (0#64, 0#64)) (fun _ => True)
    [(tblSrc, [wTbl])] (fun _ _ _ => [])
    (by
      intro l hl
      rcases hmem l hl with rfl
      exact ⟨by simp [tblBook], by
          simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; kernel_decide,
          fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl; kernel_decide)
    (by unfold AdjFact; kernel_decide)
    (staticFact_of_lookOk _ ⟨by unfold LookOk; kernel_decide, by unfold CallRow0Ok; kernel_decide⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl; kernel_decide)
    (by
      intro l hl
      rcases hmem l hl with rfl; kernel_decide)
    ⟨fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp)⟩
    (tableFact_of_ok _ (by unfold TreadOk; kernel_decide))
    (tblSrc, wTbl) (by simp [tableLanes]) (by kernel_decide)
  have hr : recOfVals ((compile tblSrc).record.map wTbl) = ⟨0#64, 0#64, 0#64, 100#64, 1#64, 99#64, 0#64, []⟩ := by
    kernel_decide
  rw [hr] at h
  exact h

/-- **Tooth: the reply of a table read is the table's row.** No run of `tblBook` returns anything
but `20 ^ 21 = 1`: whatever its replies, the read's must be the row its key `1` names
(`ReplyOk`). -/
theorem tooth_table_reply_pinned (r : BitVec 64) (hr : r ≠ 1#64) :
    ¬ BookSem tblBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 0#64, 0#64, 100#64, r, 99#64, 0#64, []⟩ := by
  intro h
  cases h with
  | mk rec calls hrun _ =>
    obtain ⟨src, hsrc, _, _, rs, hret, _, _, _, hok⟩ := hrun
    simp only [tblBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
    subst hsrc
    simp only at hret hok
    rw [tblSrc_eq] at hret hok
    have hnorm : normTbl 2 tblRows = tblRows := by decide
    have hlog : (evalSrc ⟨0, "table_read", 1, [.const 1#64, .tread 2 2 tblRows (.row 1) 2, .xor 3 4], 5, 0, 0⟩
        0#64 0#64 100#64 [] rs).log = [(.table tblRows 1#64, rs.headD [])] := by
      simp [evalSrc, einit, estepX, estep, hnorm, treadOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply]
    have h0 := hok _ (by rw [hlog]; exact List.mem_cons_self)
    simp only [ReplyOk] at h0
    obtain ⟨j, hj, hk, hrep⟩ := h0
    have hj1 : j = 1 := by
      have := congrArg BitVec.toNat hk
      simp [tblRows] at hj
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    subst hj1
    simp [evalSrc, einit, estepX, estep, hnorm, treadOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply] at hret
    cases rs with
    | nil => simp [tblRows] at hrep
    | cons x rs' =>
      simp only [List.headD_cons] at hrep
      subst hrep
      exact hr (by simpa [tblRows] using hret.symm)

/-! ### Field values: satisfiable, and the field rows and the tail check are load-bearing -/

/-- Region 0: the product of the field elements whose low limbs are `arg0` and `arg1`; returns the
product's low limb. -/
def fmulSrc : SemSrc := SP.region 0 "fmul" 1 do
  let a ← SP.arg0
  let b ← SP.arg1
  let z ← SP.const 0#64
  let x ← SP.extFromWords [a, z, z, z, z]
  let y ← SP.extFromWords [b, z, z, z, z]
  let p ← SP.extMul x y
  let ws ← SP.extToWords p
  return ws.getD 0 0

/-- The `fmul` lane on `(2, 3)` (`X` and `X + 1`) with fuel `4`, its product slot's low limb
`prod`, its fifth word (the first tail word) `tail`, and `ret0 = ret`. -/
def fmulW (ret prod tail : BitVec 64) : Nat → BitVec 64 :=
  wOf ([BitVec.allOnes 64, 2#64, 3#64, 4#64, 0#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, ret] ++
    List.replicate 22 0#64 ++ (2#64 :: List.replicate 7 0#64) ++ (3#64 :: List.replicate 7 0#64) ++
    [prod, 0#64, 0#64, 0#64, 0#64, tail, 0#64, 0#64] ++ List.replicate 8 0#64)

theorem fmul_layout : (compile fmulSrc).src.slotBase = 32 ∧ (compile fmulSrc).blockSlots = 4 ∧
    (compile fmulSrc).bx = [⟨ELin.slot 0, ELin.slot 1, ELin.add (ELin.const 0) (ELin.slot 2)⟩] := by
  kernel_decide

theorem fmul_words_sat (p t : BitVec 64) (hp : p = 6#64 ∨ p = 7#64) (ht : t = 0#64 ∨ t = 1#64) :
    (compile fmulSrc).circuit.Sat (fmulW p p t) := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;>
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    kernel_decide

/-- The values of the `fmul` lane's slots: `X`, `X + 1` and the product slot's low limb. -/
theorem fmul_slots (p t : BitVec 64) :
    evalSlot (laneSlots (fmulW p p t) 32 0) = BinExt320.ofWords 2 0 0 0 0 ∧
    evalSlot (laneSlots (fmulW p p t) 32 1) = BinExt320.ofWords 3 0 0 0 0 ∧
    evalSlot (laneSlots (fmulW p p t) 32 2) = BinExt320.ofWords p.toNat 0 0 0 0 :=
  ⟨evalSlot_laneSlots _ _ _, evalSlot_laneSlots _ _ _, evalSlot_laneSlots _ _ _⟩

theorem fmul_rows (p t : BitVec 64) :
    BxSat (compile fmulSrc).bx (laneSlots (fmulW p p t) (compile fmulSrc).src.slotBase) ↔
      BinExt320.ofWords 2 0 0 0 0 * BinExt320.ofWords 3 0 0 0 0 + BinExt320.ofWords p.toNat 0 0 0 0 = 0 := by
  obtain ⟨hb, _, hx⟩ := fmul_layout
  obtain ⟨e0, e1, e2⟩ := fmul_slots p t
  have h0 : (0 : BinExt320) + BinExt320.ofWords p.toNat 0 0 0 0 = BinExt320.ofWords p.toNat 0 0 0 0 := by grind
  rw [hx, hb]
  simp only [BxSat, List.mem_singleton, forall_eq, eval_slot, eval_add, eval_const, e0, e1, e2, h0]

/-- **The field system is satisfiable**: the `fmul` lane with product `6 = X (X + 1)` satisfies its
circuit and its field system, and `compile_refines` gives `6`. -/
theorem tooth_field_satisfiable :
    (compile fmulSrc).circuit.Sat (fmulW 6#64 6#64 0#64) ∧ (compile fmulSrc).FieldSat (fmulW 6#64 6#64 0#64) ∧
    (evalSrc fmulSrc 2#64 3#64 4#64 [] []).ret = 6#64 := by
  obtain ⟨hb, hk, _⟩ := fmul_layout
  refine ⟨fmul_words_sat _ _ (Or.inl rfl) (Or.inl rfl), ⟨?_, ?_⟩, by kernel_decide⟩
  · rw [← hb] at *; exact (fmul_rows 6#64 0#64).mpr (by kernel_decide)
  · rw [hk, hb]
    simp only [tailZero_laneSlots]
    kernel_decide

/-- **The field rows are load-bearing.** A lane claiming `X (X + 1) = 7` satisfies its word circuit
(the product is an oracle to the word rows) and fails its field system; without the field system
`compile_refines` would be false: the evaluator returns `6`, the lane `7`. -/
theorem tooth_field_rows_load_bearing :
    (compile fmulSrc).circuit.Sat (fmulW 7#64 7#64 0#64) ∧ ¬ (compile fmulSrc).FieldSat (fmulW 7#64 7#64 0#64) ∧
    (evalSrc fmulSrc 2#64 3#64 4#64 [] []).ret ≠ fmulW 7#64 7#64 0#64 (compile fmulSrc).ret0Word := by
  refine ⟨fmul_words_sat _ _ (Or.inr rfl) (Or.inl rfl), fun h => ?_, by kernel_decide⟩
  have := (fmul_rows 7#64 0#64).mp h.1
  revert this; kernel_decide

/-- **The tail check is load-bearing** (`BinExtRecursion.tail_unconstrained_without_pad_check` in a
lane). With the product slot's first tail word set, the lane satisfies its word circuit and every
field row, yet fails its field system, and that slot is not the canonical encoding of its value:
without the tail check a slot's bits are not a function of the field element. -/
theorem tooth_field_tail_load_bearing :
    (compile fmulSrc).circuit.Sat (fmulW 6#64 6#64 1#64) ∧
    BxSat (compile fmulSrc).bx (laneSlots (fmulW 6#64 6#64 1#64) (compile fmulSrc).src.slotBase) ∧
    ¬ (compile fmulSrc).FieldSat (fmulW 6#64 6#64 1#64) ∧
    laneSlots (fmulW 6#64 6#64 1#64) 32 2 ≠ canonicalSlot (evalSlot (laneSlots (fmulW 6#64 6#64 1#64) 32 2)) := by
  obtain ⟨hb, hk, _⟩ := fmul_layout
  have hne : ¬ TailZero (laneSlots (fmulW 6#64 6#64 1#64) 32 2) := by
    rw [tailZero_laneSlots]
    kernel_decide
  refine ⟨fmul_words_sat _ _ (Or.inl rfl) (Or.inr rfl), (fmul_rows 6#64 1#64).mpr (by kernel_decide), fun h => ?_, ?_⟩
  · exact hne (by have := h.2 2 (by rw [hk]; decide); rwa [hb] at this)
  · intro h
    exact hne (h ▸ tailZero_canonicalSlot _)

/-! ### Field values: a product by a constant is a coefficient, not a field row -/

/-- Region 0: `X · a` for the field element whose low limb is `arg0`, as a coefficient of a
linear form (`SP.extScale`); returns its low limb. -/
def fscaleSrc : SemSrc := SP.region 0 "fscale" 1 do
  let a ← SP.arg0
  let z ← SP.const 0#64
  let x ← SP.extFromWords [a, z, z, z, z]
  let y ← SP.extScale (BinExt320.ofWords 2 0 0 0 0) x
  let ws ← SP.extToWords y
  return ws.getD 0 0

/-- The `fscale` lane on `arg0 = 3` (`X + 1`) with fuel `4`, its output slot's low limb `out` and
`ret0 = ret`. -/
def fscaleW (ret out : BitVec 64) : Nat → BitVec 64 :=
  wOf ([BitVec.allOnes 64, 3#64, 0#64, 4#64, 0#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, ret] ++
    List.replicate 6 0#64 ++ (3#64 :: List.replicate 7 0#64) ++ (out :: List.replicate 7 0#64))

/-- The product by `X` is one term of the output's row, with coefficient `X`: the region's one field
row is the output's (`0 · 0 + (X · s₀ + s₁) = 0`), and no row multiplies. -/
theorem fscale_layout : (compile fscaleSrc).src.slotBase = 16 ∧ (compile fscaleSrc).blockSlots = 2 ∧
    (compile fscaleSrc).bx = [⟨ELin.const 0, ELin.const 0,
      ⟨0, [⟨0, 0, BinExt320.ofWords 2 0 0 0 0⟩, ⟨1, 0, 1⟩]⟩⟩] := by
  kernel_decide

theorem fscale_words_sat (o : BitVec 64) (ho : o = 6#64 ∨ o = 3#64) :
    (compile fscaleSrc).circuit.Sat (fscaleW o o) := by
  rcases ho with rfl | rfl <;>
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    kernel_decide

/-- The values of the `fscale` lane's slots: `X + 1` and the output slot's low limb. -/
theorem fscale_slots (o : BitVec 64) :
    evalSlot (laneSlots (fscaleW o o) 16 0) = BinExt320.ofWords 3 0 0 0 0 ∧
    evalSlot (laneSlots (fscaleW o o) 16 1) = BinExt320.ofWords o.toNat 0 0 0 0 :=
  ⟨evalSlot_laneSlots _ _ _, evalSlot_laneSlots _ _ _⟩

theorem fscale_rows (o : BitVec 64) :
    BxSat (compile fscaleSrc).bx (laneSlots (fscaleW o o) (compile fscaleSrc).src.slotBase) ↔
      BinExt320.ofWords 2 0 0 0 0 * BinExt320.ofWords 3 0 0 0 0 + BinExt320.ofWords o.toNat 0 0 0 0 = 0 := by
  obtain ⟨hb, _, hx⟩ := fscale_layout
  have hf : ∀ x : BinExt320, frob 0 x = x := fun _ => rfl
  have e : ∀ S : Nat → Fin 512 → Bool, evalLin S ⟨0, [⟨0, 0, BinExt320.ofWords 2 0 0 0 0⟩, ⟨1, 0, 1⟩]⟩ =
      BinExt320.ofWords 2 0 0 0 0 * evalSlot (S 0) + evalSlot (S 1) := by
    intro S
    simp only [evalLin, evalLinTerms, hf]
    grind
  have h0 : ∀ a b : BinExt320, (0 : BinExt320) * 0 + (a + b) = a + b := by intro a b; grind
  obtain ⟨e0, e1⟩ := fscale_slots o
  rw [hx, hb]
  simp only [BxSat, List.mem_singleton, forall_eq, eval_const, e, e0, e1, h0]

/-- **A coefficient is satisfiable**: the `fscale` lane with output `6 = X (X + 1)` satisfies its
circuit and its field system, and `compile_refines` gives `6`. -/
theorem tooth_coef_satisfiable :
    (compile fscaleSrc).circuit.Sat (fscaleW 6#64 6#64) ∧ (compile fscaleSrc).FieldSat (fscaleW 6#64 6#64) ∧
    (evalSrc fscaleSrc 3#64 0#64 4#64 [] []).ret = 6#64 := by
  obtain ⟨hb, hk, _⟩ := fscale_layout
  refine ⟨fscale_words_sat _ (Or.inl rfl), ⟨?_, ?_⟩, by kernel_decide⟩
  · rw [← hb] at *; exact (fscale_rows 6#64).mpr (by kernel_decide)
  · rw [hk, hb]
    simp only [tailZero_laneSlots]
    kernel_decide

/-- **The coefficient is load-bearing.** A lane whose output is its input (`3`, the coefficient
dropped) satisfies its word circuit and fails its field system; the evaluator returns `6`. -/
theorem tooth_coef_load_bearing :
    (compile fscaleSrc).circuit.Sat (fscaleW 3#64 3#64) ∧ ¬ (compile fscaleSrc).FieldSat (fscaleW 3#64 3#64) ∧
    (evalSrc fscaleSrc 3#64 0#64 4#64 [] []).ret ≠ fscaleW 3#64 3#64 (compile fscaleSrc).ret0Word := by
  refine ⟨fscale_words_sat _ (Or.inr rfl), fun h => ?_, by kernel_decide⟩
  have := (fscale_rows 3#64).mp h.1
  revert this; kernel_decide

end PanZk.Zkvm.SemVmRefine

#assert_std_axioms PanZk.Zkvm.SemVmRefine.tiny_lanes_sat
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_refines_rejects_wrong_ret
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_book_sound_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_book_sound_ports_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_static_reads_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.staticReads_start_row0_calls
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_keyed_read_other_lane
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_unanchored_shift_reader_refused
#assert_std_axioms PanZk.Zkvm.SemVmRefine.staticReads_one_chain
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_second_chain
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_peek_no_chain
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_heap_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_table_read_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_table_reply_pinned
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_field_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_field_rows_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_field_tail_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_coef_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_coef_load_bearing
