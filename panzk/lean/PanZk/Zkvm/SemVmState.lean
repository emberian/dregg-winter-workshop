import PanZk.Zkvm.SemBookWP
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmState` — a turn is a proven transition between two committed states

The entry circuits of `SemVmRegionsEmit` (`entryCircuit .retWord`, `.arenaHashPtr`) give a book
two argument words and one return word, and never hand it `pre_root`: the statement's pre-state
root reaches only the revert mux, so a proof says nothing about the state it started from. This
module adds the entry a state machine needs, and the theory of what its proofs mean.

1. **The state entry (`stateEntryCircuit abi obl`, `StateAbi`).** Its root call's record is the
   eight words of any call followed by carried inputs: the four words of the statement's
   `pre_root`, then `abi.nargs` public argument words. The root region therefore *receives* the
   pre-state root and a request of declared width. Its return word names a cons cell
   `(root_ptr, outs)`: `root_ptr` is a hash record holding the post-state root and `outs` a cons
   list whose first `abi.nouts` words are the public outputs (a return of declared width). The
   rows are those of `entryCircuit .arenaHashPtr obl` (status range, the revert mux, the oblivious
   fuel envelope) and, for each output word, a row holding it to zero when the status is not `0`.
2. **What the entry's checks give (`stateEntry_reads`).** At a satisfying assignment whose arena
   ports read one heap: on status `0` the settled root is the hash record the return cell names
   and output `j` is word `j` of the list it names; on any other status the settled root is the
   pre-state root and every output is zero.
3. **With a book's contracts (`state_entry_contract`).** `book_sound` for the wide root record and
   `SemBookWP.prove_sembook_sound`: the root region's contract holds of
   `(arg0, arg1, pre_root ++ args, ret0)`.
4. **Turns (`TurnSys`, `Turn`, `TurnsFrom`, `turns_sound`).** A state type with a commitment
   relation and a total step. An accepted turn says: some state opens the pre-state root, and
   from *every* state that opens it the step's successor opens the post-state root and its output
   is the public output, unless two different states open one root (`Clash`). Turns whose roots
   meet compose: a chain of them from a root is the fold of the step from any state that opens
   it, or a clash.
5. **The contract a state book proves (`CellTurn`, `cellTurn_gives_turn`).** For a state of eight
   words committed by one sponge block: the book opened some cells against `pre_root`, the
   post-state root is the sponge of the stepped cells, and the outputs are the step's. That gives
   `Turn` for the sponge commitment, a clash being two different blocks with one digest.

`PanZk.Zkvm.SemVmTabTurn` instantiates all of it with the Bushel tab escrow step. -/

namespace PanZk.Zkvm.SemVmState

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

/-! ## 1. The state entry -/

/-- The public interface of a state book's root region beyond `arg0, arg1`: `nargs` further
argument words (carried after the four `pre_root` words) and `nouts` output words (the head of the
list the return cell names). -/
structure StateAbi where
  nargs : Nat
  nouts : Nat
  deriving DecidableEq, Repr

/-- The first word past the `arenaHashPtr` entry's layout, which the state entry keeps. -/
def sBase (obl : Bool) : Nat := entryNumWords .arenaHashPtr obl

/-- Public argument word `i`. -/
def sArg (obl : Bool) (i : Nat) : Nat := sBase obl + i

/-- The pointer to the post-state root's hash record (first word of the return cell). -/
def sRootPtr (abi : StateAbi) (obl : Bool) : Nat := sBase obl + abi.nargs

/-- Its second cell, `root_ptr ^ 1`. -/
def sRootPtr1 (abi : StateAbi) (obl : Bool) : Nat := sBase obl + abi.nargs + 1

/-- The pointer to cons cell `j` of the output list (`j = 0`: second word of the return cell). -/
def sSpine (abi : StateAbi) (obl : Bool) (j : Nat) : Nat := sBase obl + abi.nargs + 2 + 2 * j

/-- Public output word `j`. -/
def sOut (abi : StateAbi) (obl : Bool) (j : Nat) : Nat := sBase obl + abi.nargs + 3 + 2 * j

def stateEntryNumWords (abi : StateAbi) (obl : Bool) : Nat := sBase obl + abi.nargs + 3 + 2 * abi.nouts

/-- The mask of `status = 0`: all ones when the run is `Ok`, zero otherwise. -/
def sOkMask (obl : Bool) : WordLin := (WordLin.shift (entryWNzScan obl) (.sar 63)).notC

/-- The rows the state entry adds: the root record's second cell, and each output held to zero
when the status is not `0`. -/
def stateEntryRows (abi : StateAbi) (obl : Bool) : List WordAndRow :=
  WordAndRow.eqLin (WordLin.word (sRootPtr1 abi obl))
      ((WordLin.word (sRootPtr abi obl)).xorC (WordLin.const 1#64)) ::
    (List.range abi.nouts).map fun j => pinRow (sOkMask obl) (sOut abi obl j) WordLin.zero

/-- The state entry: the rows of `entryCircuit .arenaHashPtr obl` and `stateEntryRows`. -/
def stateEntryCircuit (abi : StateAbi) (obl : Bool) : WordCircuit :=
  { numWords := stateEntryNumWords abi obl
    inputWords := 0
    outputOffset := 0
    outputWords := 0
    andRows := (entryCircuit .arenaHashPtr obl).andRows ++ stateEntryRows abi obl
    mulRows := [] }

/-- The public argument words. -/
def stateEntryArgs (abi : StateAbi) (obl : Bool) : List Nat := (List.range abi.nargs).map (sArg obl)

/-- The public output words. -/
def stateEntryOuts (abi : StateAbi) (obl : Bool) : List Nat := (List.range abi.nouts).map (sOut abi obl)

/-- The root call's record: the eight words of a call, then the carried inputs `pre_root` and the
public arguments. -/
def stateEntryRecord (abi : StateAbi) (obl : Bool) : List Nat :=
  entryRecord ++ entryPreRoots ++ stateEntryArgs abi obl

def stateEntryExecPorts (abi : StateAbi) (obl : Bool) : List Port :=
  [⟨entryWEn, none, stateEntryRecord abi obl⟩]

/-- The arena ports, all enabled exactly when the status is `0`: the return cell
`(root_ptr, outs)`, the two cells of the post-state root's hash record, and one cons cell
`(out_j, next)` per output word. -/
def stateEntryArenaPorts (abi : StateAbi) (obl : Bool) : List Port :=
  [⟨entryWIsOkBit obl, some entryWRet0, [sRootPtr abi obl, sSpine abi obl 0]⟩,
   ⟨entryWIsOkBit obl, some (sRootPtr abi obl), [entryWPostRoot 0, entryWPostRoot 1]⟩,
   ⟨entryWIsOkBit obl, some (sRootPtr1 abi obl), [entryWPostRoot 2, entryWPostRoot 3]⟩] ++
  (List.range abi.nouts).map fun j =>
    ⟨entryWIsOkBit obl, some (sSpine abi obl j), [sOut abi obl j, sSpine abi obl (j + 1)]⟩

/-- The four words of the hash record at `p`: cells `p` and `p ^ 1`. -/
def hashRec (heap : Heap) (p : BitVec 64) : List (BitVec 64) :=
  [(heap p).1, (heap p).2, (heap (p ^^^ 1#64)).1, (heap (p ^^^ 1#64)).2]

/-- The pointer to cons cell `j` of the list at `p`. -/
def spinePtr (heap : Heap) (p : BitVec 64) : Nat → BitVec 64
  | 0 => p
  | j + 1 => (heap (spinePtr heap p j)).2

/-- Word `j` of the cons list at `p`. -/
def spineWord (heap : Heap) (p : BitVec 64) (j : Nat) : BitVec 64 := (heap (spinePtr heap p j)).1

theorem stateEntry_base_sat (abi : StateAbi) (obl : Bool) (w : Nat → BitVec 64)
    (hsat : (stateEntryCircuit abi obl).Sat w) : (entryCircuit .arenaHashPtr obl).Sat w :=
  ⟨fun r hr => hsat.1 r (List.mem_append_left _ hr), fun r hr => by simp [entryCircuit] at hr⟩

/-- The status mask's value. -/
theorem sOkMask_eval (abi : StateAbi) (obl : Bool) (w : Nat → BitVec 64)
    (hsat : (stateEntryCircuit abi obl).Sat w) :
    (sOkMask obl).eval w = if w entryWStatus = 0#64 then BitVec.allOnes 64 else 0#64 := by
  have hrow : (borrowRow WordLin.zero (WordLin.word entryWStatus) (entryWNzScan obl)).Sat w :=
    hsat.1 _ (List.mem_append_left _ (by simp [entryCircuit, entryStatusRows]))
  have hNz := borrowRow_sat hrow
  simp only [WordLin.eval_zero, WordLin.eval_word] at hNz
  simp only [sOkMask, WordLin.eval_notC, WordLin.eval_shift, eval_sar63, nz_mask hNz]
  by_cases hz : w entryWStatus = 0#64
  · simp only [hz, ↓reduceIte]; decide
  · simp only [hz, ↓reduceIte]; decide

/-- **What the state entry's rows and arena ports give.** At a satisfying assignment whose arena
ports read the heap `heap` (the arena link; `hArena`):
* the status is a valid outcome;
* on status `0`: the settled root is the hash record named by the first word of the return cell,
  and output `j` is word `j` of the list named by its second word;
* on any other status: the settled root is `pre_root` and every output is zero;
* in the oblivious mode, the fuel spent is within the public envelope. -/
theorem stateEntry_reads (abi : StateAbi) (obl : Bool) (w : Nat → BitVec 64)
    (hsat : (stateEntryCircuit abi obl).Sat w) (heap : Heap)
    (hArena : ∀ p ∈ stateEntryArenaPorts abi obl, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(heap (w a)).1, (heap (w a)).2]) :
    (w entryWStatus).toNat < 3 ∧
    (w entryWStatus = 0#64 →
      entrySettledRoots.map w = hashRec heap (heap (w entryWRet0)).1 ∧
      ∀ j, j < abi.nouts → w (sOut abi obl j) = spineWord heap (heap (w entryWRet0)).2 j) ∧
    (w entryWStatus ≠ 0#64 →
      entrySettledRoots.map w = entryPreRoots.map w ∧
      ∀ j, j < abi.nouts → w (sOut abi obl j) = 0#64) ∧
    (obl = true →
      (w entryWFuelOut).toNat ≤ (w entryWFuelIn).toNat ∧
      (w entryWFuelIn).toNat - (w entryWFuelOut).toNat ≤ (w entryWFuelEnv).toNat) := by
  obtain ⟨hlt3, hok, hsettle, _, hobl⟩ :=
    entryCircuit_sound .arenaHashPtr obl w (stateEntry_base_sat abi obl w hsat)
  have hmask := sOkMask_eval abi obl w hsat
  refine ⟨hlt3, fun hz => ?_, fun hnz => ?_, hobl⟩
  · have hen : (w (entryWIsOkBit obl)).getLsbD 0 = true := by rw [hok]; simp [hz]
    have hroot1 : w (sRootPtr1 abi obl) = w (sRootPtr abi obl) ^^^ 1#64 := by
      have hr := hsat.1 _ (List.mem_append_right _ (List.mem_cons_self (l := _)))
      have e := (WordAndRow.sat_eqLin_iff _ _ w).mp hr
      simpa [WordLin.eval_xorC] using e
    obtain ⟨a0, ha0, hv0⟩ := hArena ⟨entryWIsOkBit obl, some entryWRet0, [sRootPtr abi obl, sSpine abi obl 0]⟩
      (by simp [stateEntryArenaPorts]) hen
    obtain ⟨a1, ha1, hv1⟩ := hArena ⟨entryWIsOkBit obl, some (sRootPtr abi obl), [entryWPostRoot 0, entryWPostRoot 1]⟩
      (by simp [stateEntryArenaPorts]) hen
    obtain ⟨a2, ha2, hv2⟩ := hArena ⟨entryWIsOkBit obl, some (sRootPtr1 abi obl), [entryWPostRoot 2, entryWPostRoot 3]⟩
      (by simp [stateEntryArenaPorts]) hen
    simp only [Option.some.injEq] at ha0 ha1 ha2
    subst ha0 ha1 ha2
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv0 hv1 hv2
    have hspine : ∀ j, j ≤ abi.nouts →
        w (sSpine abi obl j) = spinePtr heap (heap (w entryWRet0)).2 j := by
      intro j
      induction j with
      | zero => intro _; exact hv0.2
      | succ k ih =>
        intro hk
        obtain ⟨a, ha, hv⟩ := hArena
          ⟨entryWIsOkBit obl, some (sSpine abi obl k), [sOut abi obl k, sSpine abi obl (k + 1)]⟩
          (by
            simp only [stateEntryArenaPorts, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨k, by omega, rfl⟩) hen
        simp only [Option.some.injEq] at ha
        subst ha
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
        rw [hv.2, ih (by omega)]
        rfl
    refine ⟨?_, fun j hj => ?_⟩
    · have s0 := hsettle 0 (by decide)
      have s1 := hsettle 1 (by decide)
      have s2 := hsettle 2 (by decide)
      have s3 := hsettle 3 (by decide)
      simp only [hz, ↓reduceIte] at s0 s1 s2 s3
      simp only [entrySettledRoots, hashRec, List.range, List.range.loop, List.map_cons, List.map_nil,
        s0, s1, s2, s3, hv1.1, hv1.2, hv2.1, hv2.2, hv0.1, hroot1]
    · obtain ⟨a, ha, hv⟩ := hArena
        ⟨entryWIsOkBit obl, some (sSpine abi obl j), [sOut abi obl j, sSpine abi obl (j + 1)]⟩
        (by
          simp only [stateEntryArenaPorts, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨j, hj, rfl⟩) hen
      simp only [Option.some.injEq] at ha
      subst ha
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
      rw [hv.1, hspine j (by omega)]
      rfl
  · refine ⟨?_, fun j hj => ?_⟩
    · have s0 := hsettle 0 (by decide)
      have s1 := hsettle 1 (by decide)
      have s2 := hsettle 2 (by decide)
      have s3 := hsettle 3 (by decide)
      simp only [hnz, ↓reduceIte] at s0 s1 s2 s3
      simp only [entrySettledRoots, entryPreRoots, List.range, List.range.loop, List.map_cons, List.map_nil,
        s0, s1, s2, s3]
    · have hr : (pinRow (sOkMask obl) (sOut abi obl j) WordLin.zero).Sat w :=
        hsat.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
      exact pinRow_sat0 hr (by rw [hmask]; simp [hnz])

/-- The record the state entry's exec port holds. -/
theorem stateEntry_record (abi : StateAbi) (obl : Bool) (w : Nat → BitVec 64) :
    recOfVals ((stateEntryRecord abi obl).map w) =
      ⟨w entryWRegion, w entryWArg0, w entryWArg1, w entryWFuelIn, w entryWRet0, w entryWFuelOut,
        w entryWStatus, entryPreRoots.map w ++ (stateEntryArgs abi obl).map w⟩ := by
  simp [recOfVals, stateEntryRecord, entryRecord, entryPreRoots]

/-- **The state entry returns the book's semantics on the wide record.** `entry_sound` for a root
call whose record carries `pre_root` and the public arguments. Hypotheses: `hSat` is what the
region and field coprocessors prove; `hExec`, `hArena`, `hHash`, `hTable` are `book_sound`'s link
facts (the pointer, shift, static, aligned and table links; `PanZk.Zkvm.SemVmLinks` when present);
`hRoot` is the wiring's root copy, which holds the record words to those of lane 0 of the entry
region (`SemVmLinks.copy_gives_root`). -/
theorem stateEntry_sound (b : SemBook) (abi : StateAbi) (obl : Bool)
    (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (heap : Heap) (sponge : SpongeRel)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64) (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord abi obl).map we = (compile m.1).record.map m.2) :
    BookSem b heap sponge
      ⟨we entryWRegion, we entryWArg0, we entryWArg1, we entryWFuelIn, we entryWRet0, we entryWFuelOut,
        we entryWStatus, entryPreRoots.map we ++ (stateEntryArgs abi obl).map we⟩ := by
  obtain ⟨m, hm, hv⟩ := hRoot
  have h0 := congrArg (fun l => l.head?) hv
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, hwe] at h0
  rw [← stateEntry_record, hv]
  exact book_sound b hcost heap sponge lanes hSat hExec hArena hHash hTable m hm h0.symm

/-- **The root region's contract at a state entry.** With every region meeting its contract
(`hRegions`, proved per book by `SemBookWP`'s calculus), an accepted state entry on status `0`
gives the root region's contract on `(arg0, arg1, pre_root ++ args, ret0)`, the settled root as
the hash record the return cell names, and the outputs as the list it names; on any other status
the settled root is `pre_root` and the outputs are zero. `hEntryArena` is the arena link at the
entry's ports; the other hypotheses are `stateEntry_sound`'s. -/
theorem state_entry_contract (book : SemBook) (abi : StateAbi) (entryId : Nat) (obl : Bool)
    (hwf : checkBookAnchors book entryId = true)
    (sponge : SpongeRel) (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge Contracts src)
    (mem : Heap)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit abi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord abi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts abi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = BitVec.ofNat 64 entryId) :
    (we entryWStatus = 0#64 →
      Contracts entryId mem (we entryWArg0) (we entryWArg1)
        (entryPreRoots.map we ++ (stateEntryArgs abi obl).map we) (we entryWRet0) ∧
      entrySettledRoots.map we = hashRec mem (mem (we entryWRet0)).1 ∧
      ∀ j, j < abi.nouts → we (sOut abi obl j) = spineWord mem (mem (we entryWRet0)).2 j) ∧
    (we entryWStatus ≠ 0#64 →
      entrySettledRoots.map we = entryPreRoots.map we ∧
      ∀ j, j < abi.nouts → we (sOut abi obl j) = 0#64) := by
  have hCosts : checkBookCosts book = true := by
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.1
  have hsem := stateEntry_sound book abi obl (checkBookCosts_sound hCosts) mem sponge lanes
    hSat hExec hArena hHash hTable we hwe hRoot
  obtain ⟨_, hOk, hBad, _⟩ := stateEntry_reads abi obl we hEntrySat mem hEntryArena
  refine ⟨fun hz => ⟨?_, hOk hz⟩, hBad⟩
  exact prove_sembook_sound book entryId hwf sponge Contracts hRegions mem _ hsem hEntryReg hz

/-! ## 2. Turns -/

/-- A state machine with committed states: `commits s root` says the four words `root` are a
commitment of `s`; `step` is total (a refused request is a step that leaves the state and says
why in its output); `Clash` says two different states have one commitment. -/
structure TurnSys (S A O : Type) where
  commits : S → List (BitVec 64) → Prop
  step : S → A → S × O
  Clash : Prop
  /-- A root with two different openings is a clash. -/
  clash_of : ∀ s t root, commits s root → commits t root → s ≠ t → Clash

variable {S A O : Type}

/-- **An accepted turn** from `pre` to `post` on request `a` with output `o`: some state opens
`pre`, and from every state that opens `pre` the step's successor opens `post` and its output is
`o`, unless there is a clash. -/
def Turn (T : TurnSys S A O) (pre : List (BitVec 64)) (a : A) (post : List (BitVec 64)) (o : O) : Prop :=
  (∃ s, T.commits s pre) ∧
  ∀ s, T.commits s pre → (T.commits (T.step s a).1 post ∧ (T.step s a).2 = o) ∨ T.Clash

/-- The fold of the step over requests, with the outputs. -/
def runTurns (T : TurnSys S A O) : S → List A → S × List O
  | s, [] => (s, [])
  | s, a :: as => ((runTurns T (T.step s a).1 as).1, (T.step s a).2 :: (runTurns T (T.step s a).1 as).2)

/-- Accepted turns whose roots meet: each one's post-state root is the next one's pre-state root. -/
inductive TurnsFrom (T : TurnSys S A O) : List (BitVec 64) → List (A × O) → List (BitVec 64) → Prop
  | nil (root : List (BitVec 64)) : TurnsFrom T root [] root
  | cons {pre mid post : List (BitVec 64)} {a : A} {o : O} {rest : List (A × O)} :
      Turn T pre a mid o → TurnsFrom T mid rest post → TurnsFrom T pre ((a, o) :: rest) post

/-- **A chain of turns is one transition.** From every state that opens the first pre-state root,
the fold of the step over the requests ends in a state that opens the last post-state root, with
exactly the public outputs, unless there is a clash. -/
theorem turns_sound (T : TurnSys S A O) {pre post : List (BitVec 64)} {xs : List (A × O)}
    (h : TurnsFrom T pre xs post) :
    ∀ s, T.commits s pre →
      (T.commits (runTurns T s (xs.map Prod.fst)).1 post ∧
        (runTurns T s (xs.map Prod.fst)).2 = xs.map Prod.snd) ∨ T.Clash := by
  induction h with
  | nil root => intro s hs; exact Or.inl ⟨hs, rfl⟩
  | cons hturn _ ih =>
    intro s hs
    rcases hturn.2 s hs with ⟨hmid, ho⟩ | hc
    · rcases ih _ hmid with ⟨hpost, houts⟩ | hc
      · exact Or.inl ⟨hpost, by simp [runTurns, ho, houts]⟩
      · exact Or.inr hc
    · exact Or.inr hc

/-- Two turns whose roots meet are one turn of the two requests' fold. -/
theorem Turn.comp (T : TurnSys S A O) {pre mid post : List (BitVec 64)} {a b : A} {o p : O}
    (h1 : Turn T pre a mid o) (h2 : Turn T mid b post p) :
    ∀ s, T.commits s pre →
      (T.commits (T.step (T.step s a).1 b).1 post ∧ (T.step s a).2 = o ∧ (T.step (T.step s a).1 b).2 = p) ∨
        T.Clash := by
  intro s hs
  rcases h1.2 s hs with ⟨hmid, ho⟩ | hc
  · rcases h2.2 _ hmid with ⟨hpost, hp⟩ | hc
    · exact Or.inl ⟨hpost, ho, hp⟩
    · exact Or.inr hc
  · exact Or.inr hc

/-! ## 3. States of eight words under one sponge block -/

/-- Two different eight-word blocks with one sponge output. -/
def BlockClash (sponge : SpongeRel) : Prop :=
  ∃ a b r : List (BitVec 64), a.length = 8 ∧ b.length = 8 ∧ a ≠ b ∧ sponge (a ++ r) ∧ sponge (b ++ r)

/-- The turn system of a state of eight words (`enc`, injective) committed by one sponge block,
stepped by a word-level step `stepW args cells = (cells', outs)` that `step` agrees with
(`CellStep`). -/
structure CellStep (S A : Type) where
  enc : S → List (BitVec 64)
  enc_len : ∀ s, (enc s).length = 8
  enc_inj : ∀ s t, enc s = enc t → s = t
  args : A → List (BitVec 64)
  stepW : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) × List (BitVec 64)
  step : S → A → S × List (BitVec 64)
  step_enc : ∀ s a, stepW (args a) (enc s) = (enc (step s a).1, (step s a).2)

/-- The turn system of a `CellStep` under `sponge`. -/
def CellStep.sys (C : CellStep S A) (sponge : SpongeRel) : TurnSys S A (List (BitVec 64)) where
  commits s root := sponge (C.enc s ++ root)
  step := C.step
  Clash := BlockClash sponge
  clash_of s t root hs ht hne :=
    ⟨C.enc s, C.enc t, root, C.enc_len s, C.enc_len t, fun h => hne (C.enc_inj s t h), hs, ht⟩

/-- **What a state book's root region proves, at the level of words** (the contract its
`RegionSatisfiesContract` is stated with): it opened eight cells against `pre`, `post` is the
sponge of the stepped cells, and `outs` are the step's outputs. -/
def CellTurn (sponge : SpongeRel)
    (stepW : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) × List (BitVec 64))
    (pre args post outs : List (BitVec 64)) : Prop :=
  ∃ cells : List (BitVec 64), cells.length = 8 ∧ sponge (cells ++ pre) ∧
    sponge ((stepW args cells).1 ++ post) ∧ outs = (stepW args cells).2

/-- **A word-level cell turn is a turn of the state machine.** If the cells the book opened are
the encoding of some state (`hdec`: every eight words are; discharged per state type), then from
every state that opens `pre` the successor opens `post` with output `outs`, or two blocks clash. -/
theorem cellTurn_gives_turn (C : CellStep S A) (sponge : SpongeRel) (a : A)
    (hdec : ∀ cells : List (BitVec 64), cells.length = 8 → ∃ s, C.enc s = cells)
    {pre post outs : List (BitVec 64)}
    (h : CellTurn sponge C.stepW pre (C.args a) post outs) :
    Turn (C.sys sponge) pre a post outs := by
  obtain ⟨cells, hlen, hpre, hpost, houts⟩ := h
  obtain ⟨s0, hs0⟩ := hdec cells hlen
  refine ⟨⟨s0, by simpa [CellStep.sys, hs0] using hpre⟩, fun s hs => ?_⟩
  by_cases heq : C.enc s = cells
  · left
    rw [← heq, C.step_enc] at hpost houts
    exact ⟨hpost, houts.symm⟩
  · right
    exact ⟨C.enc s, cells, pre, C.enc_len s, hlen, heq, hs, hpre⟩

/-! ## 4. Artifacts

A state book is emitted with its own entries, so the program's digest (of all the bytes) binds
the widths of the public arguments and outputs and the fact that `pre_root` is carried into the
book. Rust loads the entries (`SemVmProgram::from_lean_state_book_bytes`) and derives none. -/

private def pushU32 (ba : ByteArray) (v : Nat) : ByteArray :=
  (((ba.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
    (UInt8.ofNat ((v / 65536) % 256))).push (UInt8.ofNat ((v / 16777216) % 256))

private def pushBytes (ba : ByteArray) (bs : ByteArray) : ByteArray :=
  (pushU32 ba bs.size) ++ bs

private def pushU32List (ba : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 (pushU32 ba xs.length)

private def pushU32s (ba : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 ba

private def pushPort (ba : ByteArray) (p : Port) : ByteArray :=
  let ba := pushU32 ba p.en
  let ba := match p.addr with
    | none => ba.push 0
    | some a => pushU32 (ba.push 1) a
  pushU32List ba p.vals

private def pushPorts (ba : ByteArray) (ps : List Port) : ByteArray :=
  ps.foldl pushPort (pushU32 ba ps.length)

/-- A state entry with its layout (`SVE2`): the oblivious byte, its `WPRG` v1 bytes, the record
words, `pre_root`, `post_root`, `settled_root`, the optional `fuel_env` word (flag byte, then the
word), the argument words (counted), the root pointer word, the `nouts + 1` spine pointer words
(counted), the output words (counted), and its exec and arena ports (in `SVE1`'s port encoding). -/
def encodeStateEntry (abi : StateAbi) (obl : Bool) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x45, 0x32] -- "SVE2"
  let ba := pushU32 magic 1
  let ba := ba.push (if obl then 1 else 0)
  let ba := pushBytes ba (encodeWordCircuitWprg (stateEntryCircuit abi obl))
  let ba := pushU32s ba (entryRecord ++ entryPreRoots ++ entryPostRoots ++ entrySettledRoots)
  let ba := match entryFuelEnv obl with
    | none => ba.push 0
    | some e => pushU32 (ba.push 1) e
  let ba := pushU32List ba (stateEntryArgs abi obl)
  let ba := pushU32 ba (sRootPtr abi obl)
  let ba := pushU32List ba ((List.range (abi.nouts + 1)).map (sSpine abi obl))
  let ba := pushU32List ba (stateEntryOuts abi obl)
  pushPorts (pushPorts ba (stateEntryExecPorts abi obl)) (stateEntryArenaPorts abi obl)

/-- A state book (`SVS1`): the book's `SVB7` bytes, then its plain and oblivious state entries,
each length-prefixed. -/
def encodeStateBook (book : SemBook) (abi : StateAbi) : ByteArray :=
  let magic : ByteArray := ByteArray.mk #[0x53, 0x56, 0x53, 0x31] -- "SVS1"
  let ba := pushU32 magic 1
  let ba := pushBytes ba (encodeSemBook book)
  let ba := pushBytes ba (encodeStateEntry abi false)
  pushBytes ba (encodeStateEntry abi true)

end PanZk.Zkvm.SemVmState

#assert_std_axioms
  PanZk.Zkvm.SemVmState.stateEntry_reads
  PanZk.Zkvm.SemVmState.stateEntry_sound
  PanZk.Zkvm.SemVmState.state_entry_contract
  PanZk.Zkvm.SemVmState.turns_sound
  PanZk.Zkvm.SemVmState.Turn.comp
  PanZk.Zkvm.SemVmState.cellTurn_gives_turn
