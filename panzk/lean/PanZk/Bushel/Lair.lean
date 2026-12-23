import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Spec
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.CapTpVatMesh
import PanZk.Bushel.Pool5CellBridge
import PanZk.Bushel.Soonvar

/-!
# `PanZk.Bushel.Lair` — a private host of cells

A `Lair` hosts cells, keeps a latch on what it has signed, and exports capabilities.

* **Cells.** `CellId = (BushelId, ObjectName)`, and each identifier has one `CellKind`
  (`.tab | .classInstance | .peerCohort | .agent`), so two kinds cannot share a name.
* **`BeltLatch`.** An outgoing turn or receipt commits `(lairId, seq, prevHead, payloadDigest)` and advances `seq`.
  Two different messages signed at one `(lairId, seq)` are `EquivocationEvidence`; the messages a latch emits have one
  payload per `seq` (`HistoryUnique`, `emit_preserves_historyUnique`).
* **Calls.** `Anchorcall` goes down to the anchor (`.readRoots | .burnNullifiers | .emitCommits | .hostIo`).
  `Powercall` comes up from a contract. `.consumePort` opens an import port with its salt; the lair records the
  commitment and refuses it a second time (`consumePort_spec`, `consumePort_no_replay`). `.sendAsync` allocates a
  `SoonId` in the lair's `SoonTable`.
* **Exports.** `Lair.invokeSwissCap` requires the capability in `lair.exports`, with the same host and
  `DrgLinkPort`, live membranes, and an `AuthCtx` whose caveats are discharged (`AuthCtx.consumeUsedDischarges`).
* **Migration.** `Lair.freezeCell` needs an `AuthCtx` acting for the cell's controller; `Lair.activateCell` needs
  a vacant identifier and matching class metadata.
* **Bonds.** `Lair.slashBond` requires `finder ≠ worker`: otherwise a worker would collect the finder's
  reward out of its own bond (`slashBond_full_worker_loss`).
-/

namespace PanZk.Bushel.Lair

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.CapTpVatMesh (MembraneId MembraneRegistry SwissCap capLive)
open PanZk.Bushel.Pool5CellBridge (Pool5CellValuePort Pool5NoteSpendWitness AssetBridge)
open PanZk.Bushel.Soonvar (SoonId SoonPortHeader SoonEntry SoonTable PipelineMode)

set_option autoImplicit false

/-! ## 1. `LairId`, `BeltLatch`, `Anchorcall` and `Powercall` -/

/-- Sovereign private execution & confinement home identifier. -/
abbrev LairId := Nat

/-- Strict single-kind tag per `CellId = (BushelId, ObjectName)`. -/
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

/-- Monotonic Anti-Equivocation Preservation: every `BeltLatch.emit` preserves `HistoryUnique`,
so an honest monotonic `BeltLatch` can never emit two distinct payloads at the same `seq`. -/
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
- `consumePort`: consume an import port, given with the salt that opens its commitment,
- `sendAsync`: offer-safe asynchronous callback returning a constrained `SoonId` allocated in `SoonTable`. -/
inductive Powercall where
  | consumePort (cellId : CellId) (port : DrgLinkPort) (salt : Hash256)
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

/-- An export recorded by the exporting `Lair`. A `SwissCap` that is not in `Lair.exports` cannot be invoked. -/
structure LairExportEntry where
  swissId : Nat
  cap : SwissCap
  port : DrgLinkPort
  deriving DecidableEq, Repr

/-- Bond escrow record for optimistic verification. -/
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
  /-- The 48-byte commitments of the ports consumed so far. -/
  consumedPorts : List Digest48
  soons : SoonTable
  latch : BeltLatch
  deriving DecidableEq, Repr

namespace Lair

def empty (lairId : LairId) (genesisHead : Digest50) : Lair :=
  { lairId := lairId
    cells := []
    exports := []
    consumedDischarges := []
    consumedPorts := []
    soons := SoonTable.empty
    latch := BeltLatch.init lairId genesisHead }

def findCell (lair : Lair) (cid : CellId) : Option CellRecord :=
  lair.cells.find? fun c => c.cellId == cid

def hasCell (lair : Lair) (cid : CellId) : Bool :=
  lair.cells.any fun c => c.cellId == cid

/-- Register a fresh `Cell` inside `lair`. A `CellId` in use is refused whatever its kind, so each has one
`CellKind`. -/
def openCell (lair : Lair) (rec : CellRecord) : Option Lair :=
  if lair.hasCell rec.cellId then
    none
  else
    some { lair with cells := rec :: lair.cells }

/-- Authenticated `SwissCap` invocation on `lair`:
1. `cap.hostVat = lair.lairId`,
2. Exact match against authoritative `lair.exports` entry (matching `swissId`, `cap`, and `port`),
3. All membranes live in `reg`,
4. Self-bound `AuthCtx` (`ctx.target = target`, live grant + caveats discharged, `ctx.grant = cap.grant`),
5. Operation bit permitted and `RegionScope` covers `(target, activePrefix)`,
6. Atomically consumes only used discharges via `ctx.consumeUsedDischarges`. -/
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

/-- Authorized migration freeze: freezes `cid` toward `destLair` only when:
1. `cid` exists on `lair` and is not already frozen;
2. `ctx` is self-bound to `cid.toTarget`, acts for `cell.controller` (`actsForSelf`), and
   its used discharges consume cleanly without replay. -/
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

/-- Authorized migration activation on target `Lair`:
strictly requires the target `CellId` to be **VACANT** on `destLair` (never overwriting an existing
live cell even at epoch 0), requires `snapshot.frozenTo = some destLair.lairId`, and advances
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

/-- Consume `port` for cell `cid`. The cell must be here and not frozen; the port must be an import, be the port
that `(schema, payload, salt)` commits to under `H` with a nonzero salt, and not have been consumed before. -/
def consumePort (H : Sponge64) (lair : Lair) (cid : CellId) (port : DrgLinkPort)
    (salt : Hash256) : Option Lair :=
  match lair.findCell cid with
  | none => none
  | some cell =>
    if cell.frozenTo.isNone &&
        salt != (0#64, 0#64, 0#64, 0#64) &&
        port == DrgLinkPort.mkCanonical H .importHyp port.schema port.payload salt &&
        !lair.consumedPorts.contains port.commit48 then
      some { lair with consumedPorts := port.commit48 :: lair.consumedPorts }
    else
      none

/-- Handle an external `Powercall` upcall into `lair`:
- `.consumePort` consumes the port (`Lair.consumePort`);
- `.sendAsync` allocates the offer-safe callback `Soonvar` in `lair.soons` (returning updated `Lair`
  and its allocated `SoonId`, rejecting duplicate `SoonId`s or revoked membranes). -/
def handlePowercall (H : Sponge64) (lair : Lair) (reg : MembraneRegistry) (pc : Powercall) :
    Option (Lair × Option SoonId) :=
  match pc with
  | .consumePort cid port salt => (lair.consumePort H cid port salt).map fun lair' => (lair', none)
  | .sendAsync cid entry =>
    if !lair.hasCell cid then
      none
    else
      match lair.soons.allocate reg entry with
      | none => none
      | some soons' => some ({ lair with soons := soons' }, some entry.soonId)

/-- What an accepted consumption establishes: the cell is here and live, the port is the import that
`(schema, payload, salt)` commits to, its commitment is new, and the lair changes only by recording it. -/
theorem consumePort_spec {H : Sponge64} {lair lair' : Lair} {cid : CellId} {port : DrgLinkPort}
    {salt : Hash256} (h : lair.consumePort H cid port salt = some lair') :
    (∃ cell, lair.findCell cid = some cell ∧ cell.frozenTo = none) ∧
    port.dir = .importHyp ∧
    salt ≠ (0#64, 0#64, 0#64, 0#64) ∧
    port.commit48 = drglinkBusCommit48 H port.schema port.payload salt ∧
    port.commit50 = digest48ToDigest50 port.commit48 ∧
    port.commit48 ∉ lair.consumedPorts ∧
    lair' = { lair with consumedPorts := port.commit48 :: lair.consumedPorts } := by
  unfold consumePort at h
  split at h
  · cases h
  · rename_i cell hcell
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq, beq_iff_eq,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
      obtain ⟨⟨⟨hfr, hsalt⟩, hport⟩, hnew⟩ := hc
      refine ⟨⟨cell, hcell, hfr⟩, ?_, hsalt, ?_, ?_, hnew, rfl⟩
      · exact congrArg DrgLinkPort.dir hport
      · exact congrArg DrgLinkPort.commit48 hport
      · have h50 := congrArg DrgLinkPort.commit50 hport
        have h48 := congrArg DrgLinkPort.commit48 hport
        simp only [DrgLinkPort.mkCanonical] at h50 h48
        rw [h50, h48]
    · cases h

/-- A recorded commitment is never forgotten by a powercall. -/
theorem handlePowercall_keeps_consumedPorts {H : Sponge64} {lair lair' : Lair}
    {reg : MembraneRegistry} {pc : Powercall} {out : Option SoonId}
    (h : lair.handlePowercall H reg pc = some (lair', out)) :
    ∀ c ∈ lair.consumedPorts, c ∈ lair'.consumedPorts := by
  intro c hc
  cases pc with
  | consumePort cid port salt =>
    simp only [handlePowercall, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, he⟩ := h
    cases he
    rw [(consumePort_spec hl).2.2.2.2.2.2]
    exact List.mem_cons_of_mem _ hc
  | sendAsync cid entry =>
    simp only [handlePowercall] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact hc

/-- **A port is consumed once.** After `port` is consumed, any port with its commitment is refused in that lair, for
every cell and salt; a port with the same `(schema, payload, salt)` has that commitment. -/
theorem consumePort_no_replay {H : Sponge64} {lair lair' : Lair} {cid cid₂ : CellId}
    {port port₂ : DrgLinkPort} {salt salt₂ : Hash256}
    (h : lair.consumePort H cid port salt = some lair') (hsame : port₂.commit48 = port.commit48) :
    lair'.consumePort H cid₂ port₂ salt₂ = none := by
  cases h₂ : lair'.consumePort H cid₂ port₂ salt₂ with
  | none => rfl
  | some l =>
    have hnew := (consumePort_spec h₂).2.2.2.2.2.1
    rw [(consumePort_spec h).2.2.2.2.2.2, hsame] at hnew
    exact absurd List.mem_cons_self hnew

/-- A turn of a cell of this lair: the cell is here and live, `BushelSpec.step` accepts the operation
(`PrivLeg.Opens`), and the `Pool5CellValuePort` that carries its value is valid. -/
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

/-- Slash a bond. A worker may not be the finder of its own fault, so it loses the whole
`b.bond ≥ b.valueAtRisk`. -/
def slashBond (b : BondRecord) (finder : PrincipalId) : Option (Nat × Nat) :=
  if finder = b.worker then
    none
  else if b.bond < b.valueAtRisk then
    none
  else
    let finderReward := b.bond / 10
    let burned := b.bond - finderReward
    some (finderReward, burned)

/-- Whenever `slashBond b finder = some (reward, burned)`, `finder ≠ b.worker`, `reward + burned = b.bond`,
and the worker's net bond loss is the full `b.bond ≥ b.valueAtRisk`. -/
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

/-! ## 3. Inputs that are refused -/

private def sampleCell (cid : CellId) (kind : CellKind) (ctrl : PrincipalId) : CellRecord where
  cellId := cid
  kind := kind
  classVk := 77#400
  controller := ctrl
  umemRoot := 1#400
  epoch := 0
  frozenTo := none

/-- A `SwissCap` that is not in `lair.exports` is refused by `Lair.invokeSwissCap` even when its membranes are empty and its `AuthCtx` is live. -/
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

/-- A caller `2#64` cannot freeze a cell controlled by `1#64`, and a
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

/-- An occupied `CellId` is not reused:
1. Opening a `.classInstance` on a `CellId` already occupied by a `.tab` is refused;
2. Activating a frozen snapshot onto a destination `Lair` where `CellId` is already occupied
   (even at equal epoch `0`) is refused. -/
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

/-- An export port is not consumable, whatever its commitment says. -/
#tooth tooth_export_port_not_consumable :
    ∀ (H : Sponge64) (lair : Lair) (cid : CellId) (schema : BitVec 64) (payload salt : Hash256),
      lair.consumePort H cid (DrgLinkPort.mkCanonical H .exportPort schema payload salt) salt = none := by
  intro H lair cid schema payload salt
  cases h : lair.consumePort H cid (DrgLinkPort.mkCanonical H .exportPort schema payload salt) salt with
  | none => rfl
  | some l => exact absurd (Lair.consumePort_spec h).2.1 (by simp [DrgLinkPort.mkCanonical])

/-- A live cell consumes an import port once and is refused the second time. -/
#tooth tooth_port_consumed_twice_rejected :
    let H : Sponge64 := fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1)
    let cid : CellId := (10#64, 1#400)
    let salt : Hash256 := (1#64, 0#64, 0#64, 0#64)
    let port := DrgLinkPort.mkCanonical H .importHyp 7#64 (2#64, 3#64, 4#64, 5#64) salt
    let once := (Lair.empty 1 0#400).openCell (sampleCell cid .tab 1#64) >>= fun lair =>
      lair.consumePort H cid port salt
    once.isSome = true ∧ (once >>= fun lair => lair.consumePort H cid port salt) = none := by
  decide

/-- A worker that is also the finder is refused; another finder takes the reward and the rest is burned. -/
#tooth tooth_worker_self_finding_bond_slash_rejected :
    let b : BondRecord := { worker := 42#64, bond := 10, valueAtRisk := 10 }
    Lair.slashBond b 42#64 = none ∧
    Lair.slashBond b 99#64 = some (1, 9) := by
  decide

end PanZk.Bushel.Lair

#assert_std_axioms
  PanZk.Bushel.Lair.BeltLatch.init_historyUnique
  PanZk.Bushel.Lair.BeltLatch.emit_preserves_historyUnique
  PanZk.Bushel.Lair.Lair.consumePort_spec
  PanZk.Bushel.Lair.Lair.handlePowercall_keeps_consumedPorts
  PanZk.Bushel.Lair.Lair.consumePort_no_replay
  PanZk.Bushel.Lair.Lair.slashBond_full_worker_loss
  PanZk.Bushel.Lair.tooth_forged_unexported_swisscap_rejected
  PanZk.Bushel.Lair.tooth_unauthorized_migration_freeze_rejected
  PanZk.Bushel.Lair.tooth_mixed_kind_and_occupied_target_migration_rejected
  PanZk.Bushel.Lair.tooth_export_port_not_consumable
  PanZk.Bushel.Lair.tooth_port_consumed_twice_rejected
  PanZk.Bushel.Lair.tooth_worker_self_finding_bond_slash_rejected
