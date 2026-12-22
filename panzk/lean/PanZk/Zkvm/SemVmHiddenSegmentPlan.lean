-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenPack

/-! Segment names and widths of the hiding layout (sem_vm.rs, zk_layout_cut).
All selectors are computed before reading the witness. Region IDs name active
tables, port indices name companions, and each execution width has its own
family of pointer segments. -/

namespace PanZk.Zkvm.HiddenTiled

open SemVmLinks SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine
open HiddenLayoutWf HiddenPlacement HiddenBookSound HiddenHonestTable HiddenPack

set_option autoImplicit false

inductive Key where
  | entry | region (id : Nat) | arena | entryPtr | arenaPtr (id : Nat)
  | sponge | hashPtr (id : Nat) | execPtr (width id : Nat) | companion (id port : Nat)
  deriving DecidableEq, Repr

abbrev Layout := Specs Key
abbrev Active := SemSrc × Nat

def view (t : Tab) : Active := (t.1, lg t.2.length)

/-- No lanes, witness words or selectors in the planning input. -/
structure Plan where
  tabs : List Active
  entryWords : Nat
  entryPorts : List Port
  spongeLg : Nat

def planOf (T : Trace) : Plan := ⟨T.tabs.map view, T.entryWords, T.entryPorts, T.spongeLg⟩

def plan (b : SemBook) (sh : Shape) : Plan :=
  ⟨(b.srcs.zip sh.lvs).filterMap fun p => p.2.map (p.1, ·),
   match sh.stateAbi with
   | none => (entryCircuit b.rootMode sh.obl).numWords
   | some a => SemVmState.stateEntryNumWords a sh.obl,
   match sh.stateAbi with
   | none => entryArenaPorts b.rootMode sh.obl
   | some a => SemVmState.stateEntryArenaPorts a sh.obl,
   sh.spongeLg⟩

theorem plan_read (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) :
    planOf (readTrace G b sh W) = plan b sh := by
  have e : (readTabs G W b.srcs sh.lvs).map view = (plan b sh).tabs := by
    simp only [readTabs, List.map_filterMap, Option.map_map, plan, Function.comp_def, view, readTab,
      List.length_map, List.length_range, lg_pow]
  exact congrArg (fun ts => Plan.mk ts (plan b sh).entryWords (plan b sh).entryPorts sh.spongeLg) e

theorem plan_ids (b : SemBook) (sh : Shape) (hb : BookOk b) :
    ((plan b sh).tabs.map fun t => t.1.regionId).Nodup := by
  have sub : ∀ (ss : List SemSrc) (ls : List (Option Nat)),
      (((ss.zip ls).filterMap fun p => p.2.map (p.1, ·)).map fun t => t.1.regionId).Sublist
        (ss.map (·.regionId)) := by
    intro ss
    induction ss with
    | nil => simp
    | cons s ss ih =>
      intro ls
      cases ls with
      | nil => simp
      | cons v vs =>
        cases v
        · exact (ih vs).cons _
        · exact (ih vs).cons_cons _
  exact (sub b.srcs sh.lvs).nodup hb.ids

def regs (ts : List Active) : Layout :=
  ts.map fun t => (.region t.1.regionId, wordVars (compile t.1) + t.2)

def ptrs (ts : List Active) (key : Nat → Key) (ports : CompiledSemRegion → List Port) : Layout :=
  (ts.filter fun t => !(ports (compile t.1)).isEmpty).map fun t =>
    (key t.1.regionId, lg (ports (compile t.1)).length + t.2)

def aptrs (P : Plan) : Layout :=
  (if P.entryPorts.isEmpty then [] else [(Key.entryPtr, lg P.entryPorts.length)]) ++
    ptrs P.tabs .arenaPtr (·.arenaPorts)

def hptrs (P : Plan) : Layout := ptrs P.tabs .hashPtr (·.lookupHashPorts)

def execPortsAt (w : Nat) (r : CompiledSemRegion) := r.lookupExecPorts.filter fun p => p.vals.length = w

def activeWidths (ts : List Active) : List Nat :=
  (ts.flatMap fun t => (compile t.1).lookupExecPorts.map fun p => p.vals.length).eraseDups.filter fun w =>
    !(ts.filter fun t => (compile t.1).record.length = w).isEmpty

def eptrs (ts : List Active) : Layout :=
  (activeWidths ts).flatMap fun w => ptrs ts (.execPtr w) (execPortsAt w)

def companions (ts : List Active) (stride : Nat) : Layout :=
  ts.flatMap fun t => ((compile t.1).alignedPorts.zipIdx.filter fun p => decide (¬ isPerm p.1)).map
    fun p => (.companion t.1.regionId p.2, stride + t.2)

/-- In the traversal order of honest segments. The arena has at least one
pair cell. A zero input is rounded up to one word variable. -/
def requests (P : Plan) (logK stride : Nat) : Layout :=
  regs P.tabs ++
  ((if (aptrs P).isEmpty then [] else
    (.entry, lg P.entryWords) :: (.arena, 1 + (logK - 1)) :: aptrs P) ++
  ((if (hptrs P).isEmpty then [] else (.sponge, stride + P.spongeLg) :: hptrs P) ++
  (companions P.tabs stride ++ eptrs P.tabs)))

/-- Rust always allocates the entry. validate_shape also permits an arena
or sponge without hosts. Those reservations affect offsets even though
the honest writer has no linked contents to write there. Zero arena log
denotes None (every valid allocated arena has log at least two). -/
def reserve (P : Plan) (logK stride : Nat) (hasSponge : Bool) : Layout :=
  (if (aptrs P).isEmpty then
    (Key.entry, lg P.entryWords) :: (if logK = 0 then [] else [(Key.arena, logK)])
   else []) ++
  (if (hptrs P).isEmpty then
    (if hasSponge then [(Key.sponge, stride + P.spongeLg)] else [])
   else [])

def Key.rank : Key → Nat
  | .entry => 0 | .region _ => 1 | .arena => 2 | .entryPtr => 3 | .arenaPtr _ => 4
  | .sponge => 5 | .hashPtr _ => 6 | .execPtr .. => 7 | .companion .. => 8

def before (p q : Key × Nat) : Bool :=
  match p.1, q.1 with
  | .execPtr a _, .execPtr b _ => decide (a ≤ b)
  | a, b => decide (a.rank ≤ b.rank)

/-- Restore zk_layout_cut order before the stable size sort. -/
def ordered (P : Plan) (logK stride : Nat) (hasSponge : Bool) : Layout :=
  (reserve P logK stride hasSponge ++ requests P logK stride).mergeSort before

theorem erase_unique (l : List Nat) : l.eraseDups.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun h => ?_, erase_unique _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at this
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem ptrs_unique {ts : List Active} (ids : (ts.map fun t => t.1.regionId).Nodup)
    (key : Nat → Key) (inj : ∀ a b, key a = key b → a = b) (ports : CompiledSemRegion → List Port) :
    Distinct (ptrs ts key ports) := by
  apply List.pairwise_map.mpr
  exact ((List.pairwise_map.mp ids).filter _).imp fun h he => h (inj _ _ he)

theorem eptrs_unique {ts : List Active} (ids : (ts.map fun t => t.1.regionId).Nodup) :
    Distinct (eptrs ts) := by
  have hw : (activeWidths ts).Nodup := (erase_unique _).filter _
  apply List.pairwise_flatMap.mpr
  refine ⟨fun w _ => ptrs_unique ids _ (fun _ _ h => (Key.execPtr.inj h).2) _, hw.imp ?_⟩
  intro a b ne p hp q hq e
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
  exact ne (Key.execPtr.inj e).1

theorem companions_unique {ts : List Active} (ids : (ts.map fun t => t.1.regionId).Nodup) (stride : Nat) :
    Distinct (companions ts stride) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun t _ => ?_, (List.pairwise_map.mp ids).imp ?_⟩
  · have h : (((compile t.1).alignedPorts.zipIdx).map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    apply List.pairwise_map.mpr
    exact ((List.pairwise_map.mp h).filter _).imp fun ne e => ne (Key.companion.inj e).2
  · intro a b ne p hp q hq e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact ne (Key.companion.inj e).1

/-- Segments in different families have different keys. -/
theorem concat {a b : Layout} (ha : Distinct a) (hb : Distinct b)
    (sep : ∀ x ∈ a, ∀ y ∈ b, x.1 ≠ y.1) : Distinct (a ++ b) :=
  List.pairwise_append.mpr ⟨ha, hb, sep⟩

local macro "separate_keys" : tactic => `(tactic|
  (try simp only [regs, hptrs, companions, eptrs, ptrs, List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
   all_goals simp))

theorem requested_unique (P : Plan) (logK stride : Nat) (hasSponge : Bool) (ids : (P.tabs.map fun t => t.1.regionId).Nodup) :
    Distinct (reserve P logK stride hasSponge ++ requests P logK stride) := by
  have reg : Distinct (regs P.tabs) := List.pairwise_map.mpr
    ((List.pairwise_map.mp ids).imp fun ne e => ne (Key.region.inj e))
  have ap : Distinct (aptrs P) := by
    unfold aptrs
    refine concat ?_ (ptrs_unique ids _ (fun _ _ h => Key.arenaPtr.inj h) _) ?_
    · split <;> simp [Distinct]
    · split <;> separate_keys
  have hp : Distinct (hptrs P) := ptrs_unique ids _ (fun _ _ h => Key.hashPtr.inj h) _
  have suffix := concat (companions_unique ids stride) (eptrs_unique ids) (by separate_keys)
  have tail : Distinct ((if (hptrs P).isEmpty then [] else (Key.sponge, stride + P.spongeLg) :: hptrs P) ++
      (companions P.tabs stride ++ eptrs P.tabs)) := by
    refine concat ?_ suffix ?_
    · split
      · exact List.Pairwise.nil
      · refine List.pairwise_cons.mpr ⟨?_, hp⟩
        separate_keys
    · split <;> separate_keys
  unfold reserve requests
  refine concat ?_ (concat reg (concat ?_ tail ?_) ?_) ?_
  · repeat' split
    all_goals simp [Distinct]
  · split
    · exact List.Pairwise.nil
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, ap⟩⟩
      all_goals unfold aptrs; split <;> separate_keys
  · split
    · simp
    · split <;> unfold aptrs <;> split <;> separate_keys
  · split
    · split <;> separate_keys
    · split <;> unfold aptrs <;> split <;> separate_keys
  · rw [List.forall_mem_append]
    constructor
    · split
      · split <;> split <;> separate_keys
      · simp
    · split
      · split
        · split
          · separate_keys
          · unfold aptrs; split <;> separate_keys
        · simp
      · simp

/-- An unreferenced 256-word arena still precedes the single-word
entry. A reserved 512-word sponge slot moves that entry again. -/
theorem idle_reservations :
    let p : Plan := ⟨[], 1, [], 0⟩
    let a := ordered p 8 9 false
    let b := ordered p 8 9 true
    nv (widths a []) = 15 ∧ selector a [] .entry = 256 ∧
      nv (widths b []) = 16 ∧ selector b [] .entry = 768 := by
  let p : Plan := ⟨[], 1, [], 0⟩
  let l : Layout := [(.entry, 0), (.arena, 8)]
  let t : Layout := [(.sponge, 9)]
  have a : ordered p 8 9 false = l := by
    change l.mergeSort before = l
    simp [l, before, Key.rank]
  have b : ordered p 8 9 true = l ++ t := by
    change (l ++ t).mergeSort before = _
    rw [List.mergeSort_append l t (by decide) (by decide)]
    simp [l, t, before, Key.rank]
  change nv (widths (ordered p 8 9 false) []) = 15 ∧ selector (ordered p 8 9 false) [] .entry = 256 ∧
    nv (widths (ordered p 8 9 true) []) = 16 ∧ selector (ordered p 8 9 true) [] .entry = 768
  rw [a, b]
  unfold l t
  kernel_decide

#assert_std_axioms plan_read plan_ids erase_unique ptrs_unique eptrs_unique companions_unique concat requested_unique idle_reservations

end PanZk.Zkvm.HiddenTiled
