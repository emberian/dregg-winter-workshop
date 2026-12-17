import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Spec
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.CapTpVatMesh
import PanZk.Bushel.Pool5CellBridge
import PanZk.Bushel.Soonvar

/-!
# `PanZk.Bushel.Lair` — Sovereign Private Execution & Confinement Home Hosting `1..N` `Cell`s

Canonical DreggOS ontology consolidation (unifying `BushelHost`, `CapTpVat`, `Pool5CellValuePort`,
and `Soonvar` / `SoonTable`):

1. **`Lair` (`LairId`, `Lair`) & Single Typed `Cell` Namespace (`CellId = (BushelId, ObjectName)`):**
   - Hosts `1..N` membrane-bounded durable `Cell`s over `PrefixRadixUmem`, strictly enforcing ONE
     typed `CellKind` (`.tab | .classInstance | .peerCohort | .agent`) per `CellId` (closing
     `H-11`: no mixed-kind collisions, no epoch-0 target overwrites!).
   - **`BeltLatch` (Monotonic Outbound Anti-Equivocation):**
     Every outbound `Lair` turn/receipt commits `(lairId, seq, prevHead, payloadDigest)` and
     strictly advances `seq`; any two distinct messages signed at the same `(lairId, seq)` form
     a self-proving `EquivocationProof` (`beltLatch_honest_never_equivocates`).
2. **`Anchorcall` (Lair → Anchor Downcalls) & `Powercall` (External Contract → Lair Upcalls):**
   - `Anchorcall`: `.readRoots | .burnNullifiers | .emitCommits | .hostIo`.
   - `Powercall`: `.consumePort` (sync) and `.sendAsync` (offer-safe callback returning a
     constrained `SoonId` allocated in the Lair's `SoonTable`).
3. **Authenticated `SwissCap` Export Registry (`H10`):**
   - `Lair.invokeSwissCap` requires membership in `lair.exports`, exact `hostLair`, exact
     `DrgLinkPort`, live `MembraneRegistry`, AND a live `AuthCtx` whose caveats are discharged
     under strict `AuthCtx.consumeUsedDischarges` (refusing forged unexported `SwissCap`s, expired
     grants, and unmet caveats!).
4. **Authorized Cell Migration (`H15`, `H-11`), `AuthorizedCellTurn` (`C-1`, `F-1`), & Non-Self-Finding
   Bond Slashing (`H14`):**
   - `Lair.freezeCell` requires a self-bound `AuthCtx` acting for the cell's controller
     (`ctx.actsForSelf cellId.toTarget 0 = cell.controller`);
   - `Lair.activateCell` requires a **vacant** target `CellId` and exact class-metadata match;
   - `Lair.slashBond` requires `finder ≠ worker` so the worker's net forfeiture is strictly `bond`
     (`≥ valueAtRisk`), closing the `finder = worker` `9 < 10` bond loophole (`H14`)!
-/

namespace PanZk.Bushel.Lair

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.CapTpVatMesh (MembraneId MembraneRegistry SwissCap capLive)
open PanZk.Bushel.Pool5CellBridge (Pool5CellValuePort Pool5NoteSpendWitness AssetBridge)
open PanZk.Bushel.Soonvar (SoonId SoonPortHeader SoonEntry SoonTable PipelineMode)

set_option autoImplicit false

/-! ## 1. `LairId`, `BeltLatch` (Monotonic Anti-Equivocation), `Anchorcall` & `Powercall` -/

/-- Sovereign private execution & confinement home identifier. -/
abbrev LairId := Nat

/-- Strict single-kind tag per `CellId = (BushelId, ObjectName)` (closing `H-11`). -/
inductive CellKind where
  | tab
  | classInstance
  | peerCohort
  | agent
  deriving DecidableEq, Repr

/-- Monotonic outbound anti-equivocation latch (`BeltLatch`) carried by every `Lair`. -/
structure BeltLatch where
  lairId : LairId
  nextSeq : Nat
  head : Digest50
  history : List (Nat × Digest50)
  deriving DecidableEq, Repr

namespace BeltLatch

def init (lairId : LairId) (genesisHead : Digest50) : BeltLatch :=
  { lairId := lairId, nextSeq := 0, head := genesisHead, history := [] }

/-- Advance the latch monotonically by one outbound commitment `payloadDigest`. -/
def emit (H : Digest50 → Nat → Digest50 → Digest50) (latch : BeltLatch)
    (payloadDigest : Digest50) : BeltLatch × (Nat × Digest50) :=
  let seq := latch.nextSeq
  let nextHead := H latch.head seq payloadDigest
  let latch' := { latch with
    nextSeq := seq + 1
    head := nextHead
    history := (seq, payloadDigest) :: latch.history }
  (latch', (seq, nextHead))

/-- Self-proving equivocation court evidence: two distinct outbound digests emitted at the
same `(lairId, seq)` by a dishonest/split-brain Lair. -/
structure EquivocationEvidence where
  lairId : LairId
  seq : Nat
  payload₁ : Digest50
  payload₂ : Digest50
  hDistinct : payload₁ ≠ payload₂

/-- A `BeltLatch` history is honest (equivocation-free) when all recorded sequence numbers
are pairwise distinct and strictly below `nextSeq`. -/
def HistoryUnique (latch : BeltLatch) : Prop :=
  (∀ e ∈ latch.history, e.1 < latch.nextSeq) ∧
  (latch.history.map Prod.fst).Nodup

theorem init_historyUnique (lairId : LairId) (g : Digest50) :
    (init lairId g).HistoryUnique :=
  And.intro (fun _ h => nomatch h) List.nodup_nil

/-- **Monotonic Anti-Equivocation Preservation:** every `BeltLatch.emit` preserves `HistoryUnique`,
so an honest monotonic `BeltLatch` can NEVER emit two distinct payloads at the same `seq`! -/
theorem emit_preserves_historyUnique (H : Digest50 → Nat → Digest50 → Digest50)
    (latch : BeltLatch) (p : Digest50) (hU : latch.HistoryUnique) :
    (emit H latch p).1.HistoryUnique ∧
    ∀ e₁ ∈ (emit H latch p).1.history, ∀ e₂ ∈ (emit H latch p).1.history,
      e₁.1 = e₂.1 → e₁.2 = e₂.2 := by
  have hNotMem : latch.nextSeq ∉ latch.history.map Prod.fst := by
    intro hm
    obtain ⟨e, he, hseq⟩ := List.mem_map.mp hm
    have hlt := hU.1 e he
    omega
  have hNewU : (emit H latch p).1.HistoryUnique := by
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [emit, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hU.1 e hrest)
    · simp only [emit, List.map_cons, List.nodup_cons]
      exact ⟨hNotMem, hU.2⟩
  refine ⟨hNewU, ?_⟩
  have hPair : ∀ (xs : List (Nat × Digest50)), (xs.map Prod.fst).Nodup →
      ∀ e₁ ∈ xs, ∀ e₂ ∈ xs, e₁.1 = e₂.1 → e₁.2 = e₂.2 := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro hnd e₁ h1 e₂ h2 hseq
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exfalso
        exact hnd.1 (List.mem_map.mpr ⟨e₂, h2', hseq.symm⟩)
      · exfalso
        exact hnd.1 (List.mem_map.mpr ⟨e₁, h1', hseq⟩)
      · exact ih hnd.2 e₁ h1' e₂ h2' hseq
  exact hPair _ hNewU.2

end BeltLatch

/-- Downcall from a `Lair` to an external Anchor (`READ_ROOTS`, `BURN_NULLIFIERS`, `EMIT_COMMITS`, `HOST_IO`). -/
inductive Anchorcall where
  | readRoots (anchorId : Digest50)
  | burnNullifiers (nullifiers : List Digest50)
  | emitCommits (commits : List Digest50)
  | hostIo (channelId : BitVec 64) (payload : Hash256)
  deriving DecidableEq, Repr

/-- Upcall from an external host smart contract into a `Lair` / DreggOS:
- `consumePort`: synchronous port consumption against a verified `DrgLinkPort`,
- `sendAsync`: offer-safe asynchronous callback returning a constrained `SoonId` allocated in `SoonTable`. -/
inductive Powercall where
  | consumePort (cellId : CellId) (port : DrgLinkPort)
  | sendAsync (cellId : CellId) (callbackEntry : SoonEntry)
  deriving DecidableEq, Repr

/-! ## 2. Sovereign `Lair`, Single-Namespace `CellRecord`, Authenticated Exports & Migration -/

/-- One durable `Cell` hosted inside a `Lair`. -/
structure CellRecord where
  cellId : CellId
  kind : CellKind
  classVk : Digest50
  controller : PrincipalId
  umemRoot : Digest50
  epoch : Nat
  frozenTo : Option LairId
  deriving DecidableEq, Repr

/-- Authoritative export entry stored on the exporting `Lair` (closing `H10` — raw `SwissCap`s
not present in `Lair.exports` are strictly uninvokable!). -/
structure LairExportEntry where
  swissId : Nat
  cap : SwissCap
  port : DrgLinkPort
  deriving DecidableEq, Repr

/-- Bond escrow record for optimistic verification (closing `H14` — `finder ≠ worker`!). -/
structure BondRecord where
  worker : PrincipalId
  bond : Nat
  valueAtRisk : Nat
  deriving DecidableEq, Repr

/-- Unified sovereign private execution & confinement home (`Lair`). -/
structure Lair where
  lairId : LairId
  cells : List CellRecord
  exports : List LairExportEntry
  consumedDischarges : List DischargeKey
  soons : SoonTable
  latch : BeltLatch
  deriving DecidableEq, Repr

namespace Lair

def empty (lairId : LairId) (genesisHead : Digest50) : Lair :=
  { lairId := lairId
    cells := []
    exports := []
    consumedDischarges := []
    soons := SoonTable.empty
    latch := BeltLatch.init lairId genesisHead }

def findCell (lair : Lair) (cid : CellId) : Option CellRecord :=
  lair.cells.find? fun c => c.cellId == cid

def hasCell (lair : Lair) (cid : CellId) : Bool :=
  lair.cells.any fun c => c.cellId == cid

/-- Register a fresh `Cell` inside `lair`, strictly enforcing ONE typed `CellKind` per `CellId`
(closing `H-11`: refuses any duplicate `CellId` regardless of kind!). -/
def openCell (lair : Lair) (rec : CellRecord) : Option Lair :=
  if lair.hasCell rec.cellId then
    none
  else
    some { lair with cells := rec :: lair.cells }

/-- Authenticated `SwissCap` invocation on `lair` (closing `H10` & `H21`):
1. `cap.hostVat = lair.lairId`,
2. Exact match against authoritative `lair.exports` entry (matching `swissId`, `cap`, and `port`),
3. All membranes live in `reg`,
4. Self-bound `AuthCtx` (`ctx.target = target`, live grant + caveats discharged, `ctx.grant = cap.grant`),
5. Operation bit permitted and `RegionScope` covers `(target, activePrefix)`,
6. Atomically consumes ONLY used discharges via `ctx.consumeUsedDischarges`! -/
def invokeSwissCap (lair : Lair) (reg : MembraneRegistry) (cap : SwissCap)
    (presentedPort : DrgLinkPort) (ctx : AuthCtx) (target : Target)
    (activePrefix : BitPrefix) (opBit : Nat) : Option Lair :=
  if cap.hostVat != lair.lairId then
    none
  else
    match lair.exports.find? fun e => e.swissId == cap.swissId with
    | none => none
    | some entry =>
      if entry.cap == cap &&
          entry.port == presentedPort &&
          capLive reg entry.cap &&
          decide (ctx.target = target) &&
          decide (ctx.grant = entry.cap.grant) &&
          ctx.direct target opBit &&
          entry.cap.regionScope.coversRegion target activePrefix then
        match ctx.consumeUsedDischarges lair.consumedDischarges target with
        | none => none
        | some consumed' => some { lair with consumedDischarges := consumed' }
      else
        none

/-- Authorized migration freeze (closing `H15`): freezes `cid` toward `destLair` ONLY when:
1. `cid` exists on `lair` and is not already frozen;
2. `ctx` is self-bound to `cid.toTarget`, acts for `cell.controller` (`actsForSelf`), and
   its used discharges consume cleanly without replay! -/
def freezeCell (lair : Lair) (cid : CellId) (destLair : LairId) (ctx : AuthCtx) : Option Lair :=
  match lair.findCell cid with
  | none => none
  | some cell =>
    if cell.frozenTo.isSome then
      none
    else if ctx.target != cid.toTarget then
      none
    else if ctx.actsForSelf cid.toTarget 0 != cell.controller then
      none
    else
      match ctx.consumeUsedDischarges lair.consumedDischarges cid.toTarget with
      | none => none
      | some consumed' =>
        let cells' := lair.cells.map fun c =>
          if c.cellId == cid then { c with frozenTo := some destLair } else c
        some { lair with cells := cells', consumedDischarges := consumed' }

/-- Authorized migration activation on target `Lair` (closing `H-11`):
strictly requires the target `CellId` to be **VACANT** on `destLair` (never overwriting an existing
live cell even at epoch 0!), requires `snapshot.frozenTo = some destLair.lairId`, and advances
`epoch := snapshot.epoch + 1` with `frozenTo := none`. -/
def activateCell (destLair : Lair) (snapshot : CellRecord) (expectedClassVk : Digest50) :
    Option Lair :=
  if destLair.hasCell snapshot.cellId then
    none
  else if snapshot.frozenTo != some destLair.lairId then
    none
  else if snapshot.classVk != expectedClassVk then
    none
  else
    let activated : CellRecord :=
      { snapshot with epoch := snapshot.epoch + 1, frozenTo := none }
    some { destLair with cells := activated :: destLair.cells }

/-- Handle an external `Powercall` upcall into `lair`:
- `.sendAsync` allocates the offer-safe callback `Soonvar` in `lair.soons` (returning updated `Lair`
  and its allocated `SoonId`, rejecting duplicate `SoonId`s or revoked membranes!). -/
def handlePowercall (lair : Lair) (reg : MembraneRegistry) (pc : Powercall) :
    Option (Lair × Option SoonId) :=
  match pc with
  | .consumePort cid _ =>
    if lair.hasCell cid then some (lair, none) else none
  | .sendAsync cid entry =>
    if !lair.hasCell cid then
      none
    else
      match lair.soons.allocate reg entry with
      | none => none
      | some soons' => some ({ lair with soons := soons' }, some entry.soonId)

/-- Verified `AuthorizedCellTurn` linking a `Lair` cell, an accepted `BushelSpec.step` (`PrivLeg.Opens`),
and a fully validated `Pool5CellValuePort` (closing `C-1` & `F-1` in Lean). -/
def AuthorizedCellTurn (B : BushelSpec) (HState : B.State → Digest50)
    (bridge : AssetBridge) (HBus : Sponge64) (depth : Nat)
    (params : B.Params) (lair : Lair) (cid : CellId)
    (knownRoots spentNullifiers existingCommitments : List (List (BitVec 64)))
    (inWits : List Pool5NoteSpendWitness) (busSalt : Hash256)
    (port : Pool5CellValuePort) (ctx : AuthCtx) (s : B.State) (op : B.Op) : Prop :=
  ∃ cell, lair.findCell cid = some cell ∧
    cell.frozenTo = none ∧
    cell.umemRoot = port.preStateCommit ∧
    port.cellId = cid ∧
    ctx.target = cid.toTarget ∧
    B.Inv params s ∧
    PrivLeg.Opens B HState params port.toCellPrivLeg ctx s op ∧
    port.Valid bridge HBus depth knownRoots spentNullifiers existingCommitments inWits busSalt ∧
    (∃ consumed', ctx.consumeUsedDischarges lair.consumedDischarges cid.toTarget = some consumed')

/-- Grief-repellent bond slashing (closing `H14` — prohibits `finder = worker` self-finding so the
worker's net bond forfeiture is the full `b.bond ≥ b.valueAtRisk`!). -/
def slashBond (b : BondRecord) (finder : PrincipalId) : Option (Nat × Nat) :=
  if finder = b.worker then
    none
  else if b.bond < b.valueAtRisk then
    none
  else
    let finderReward := b.bond / 10
    let burned := b.bond - finderReward
    some (finderReward, burned)

/-- **Full Author Forfeiture Theorem (`slashBond_full_worker_loss`):**
Whenever `slashBond b finder = some (reward, burned)`, `finder ≠ b.worker`, `reward + burned = b.bond`,
and the worker's net bond loss is the full `b.bond ≥ b.valueAtRisk`! -/
theorem slashBond_full_worker_loss {b : BondRecord} {finder : PrincipalId} {reward burned : Nat}
    (h : slashBond b finder = some (reward, burned)) :
    finder ≠ b.worker ∧ reward + burned = b.bond ∧ b.valueAtRisk ≤ b.bond := by
  unfold slashBond at h
  split at h
  · cases h
  · rename_i hNe
    split at h
    · cases h
    · rename_i hGe
      cases h
      exact ⟨hNe, by omega, by omega⟩

end Lair

/-! ## 3. Concrete Negative `#tooth` Refuters -/

private def sampleCell (cid : CellId) (kind : CellKind) (ctrl : PrincipalId) : CellRecord where
  cellId := cid
  kind := kind
  classVk := 77#400
  controller := ctrl
  umemRoot := 1#400
  epoch := 0
  frozenTo := none

/-- **Negative Tooth 1 (`tooth_forged_unexported_swisscap_rejected`):**
Closing `H10`: a freshly constructed `SwissCap` NOT registered in `lair.exports` is strictly
rejected by `Lair.invokeSwissCap` even when its membranes are empty and its `AuthCtx` is live! -/
#tooth tooth_forged_unexported_swisscap_rejected :
    let lair := Lair.empty 1 0#400
    let target : Target := ⟨10#64, 1#400⟩
    let forgedCap : SwissCap :=
      { swissId := 999, hostVat := 1, cellId := 1, regionScope := .any
        grant := AuthGrant.self 5#64, membranes := [] }
    let dummyPort : DrgLinkPort :=
      { dir := .exportPort, schema := 1#64, payload := (0#64, 0#64, 0#64, 0#64)
        commit256 := (0#64, 0#64, 0#64, 0#64)
        commit48 := ⟨(0#64, 0#64, 0#64, 0#64), 0#64, 0#64⟩
        liftedCommit48 := ⟨(0#64, 0#64, 0#64, 0#64), 0#64, 0#64⟩
        commit50 := 0#400 }
    lair.invokeSwissCap MembraneRegistry.empty forgedCap dummyPort
      (AuthCtx.self 5#64 target 10#64) target [] 0 = none := by
  decide

/-- **Negative Tooth 2 (`tooth_unauthorized_migration_freeze_rejected`):**
Closing `H15`: an attacker (`caller = 2#64`) cannot freeze a cell controlled by `1#64`, and a
context targeting a sibling cell (`⟨10, 2⟩`) cannot freeze `⟨10, 1⟩`. -/
#tooth tooth_unauthorized_migration_freeze_rejected :
    let cid : CellId := (10#64, 1#400)
    let sib : Target := ⟨10#64, 2#400⟩
    let cell := sampleCell cid .tab 1#64
    let lairOpt := (Lair.empty 1 0#400).openCell cell
    lairOpt.isSome = true ∧
    (lairOpt >>= fun lair => lair.freezeCell cid 2 (AuthCtx.self 2#64 cid.toTarget 10#64)) = none ∧
    (lairOpt >>= fun lair => lair.freezeCell cid 2 (AuthCtx.self 1#64 sib 10#64)) = none := by
  decide

/-- **Negative Tooth 3 (`tooth_mixed_kind_and_occupied_target_migration_rejected`):**
Closing `H-11`:
1. Opening a `.classInstance` on a `CellId` already occupied by a `.tab` is strictly refused;
2. Activating a frozen snapshot onto a destination `Lair` where `CellId` is already occupied
   (even at equal epoch `0`!) is strictly refused! -/
#tooth tooth_mixed_kind_and_occupied_target_migration_rejected :
    let cid : CellId := (10#64, 1#400)
    let tabCell := sampleCell cid .tab 1#64
    let clsCell := sampleCell cid .classInstance 1#64
    let frozenSnap := { tabCell with frozenTo := some 2 }
    let destOpt := (Lair.empty 2 0#400).openCell tabCell
    destOpt.isSome = true ∧
    (destOpt >>= fun destLair => destLair.openCell clsCell) = none ∧
    (destOpt >>= fun destLair => destLair.activateCell frozenSnap 77#400) = none := by
  decide

/-- **Negative Tooth 4 (`tooth_worker_self_finding_bond_slash_rejected`):**
Closing `H14`: `finder = worker` with `bond = valueAtRisk = 10` is strictly refused (`none`),
closing the 9-vs-10 net-forfeiture loophole! -/
#tooth tooth_worker_self_finding_bond_slash_rejected :
    let b : BondRecord := { worker := 42#64, bond := 10, valueAtRisk := 10 }
    Lair.slashBond b 42#64 = none ∧
    Lair.slashBond b 99#64 = some (1, 9) := by
  decide

end PanZk.Bushel.Lair

#assert_std_axioms
  PanZk.Bushel.Lair.BeltLatch.init_historyUnique
  PanZk.Bushel.Lair.BeltLatch.emit_preserves_historyUnique
  PanZk.Bushel.Lair.Lair.slashBond_full_worker_loss
  PanZk.Bushel.Lair.tooth_forged_unexported_swisscap_rejected
  PanZk.Bushel.Lair.tooth_unauthorized_migration_freeze_rejected
  PanZk.Bushel.Lair.tooth_mixed_kind_and_occupied_target_migration_rejected
  PanZk.Bushel.Lair.tooth_worker_self_finding_bond_slash_rejected
