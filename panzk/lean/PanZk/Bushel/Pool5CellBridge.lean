import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Spec
import PanZk.Bushel.PrefixUmem
import PanZk.Pool.Pool5SpendSlabEmit

/-! # `PanZk.Bushel.Pool5CellBridge` — value between pool notes and cells

A cell and the shielded pool exchange value through a port: notes go in, notes come out, and the cell's balance
changes by the difference.

* **Notes (`Pool5Note`).** Committed by `PanZk.Pool.Pool5Spend.note5Commit`, a 135-byte preimage in one block
  (`Pool5Note.preimageBytes_eq_135`). A value-port note has `appTag = [0, 0, 0, 0]`. `AssetBridge` maps asset
  identifiers to pool assets injectively.
* **The port.** `drglinkBusCommit48` is the salted commitment of `panzk_zkvm::drglink_bus_commit48`. Two openings of
  one commitment agree, or two of the four blocks hashed collide (`drglinkBusCommit48_binding_or_collision`).
* **Conservation (`Pool5CellValuePort.PortConserves`).** For every asset,
  `sum(notes_in) + cell_delta = sum(notes_out)`, where `cell_delta = bal_before - bal_after` is what the cell releases,
  the sign convention of `MixedJoint.Commits`; an unmapped asset passes through unchanged.
  `pool5_cell_port_delta_conservation`: the port conserves, pool supply plus cell balance is constant, the joint
  commits and keeps `B.Inv`. `pool5_cell_port_seq_zero_inflation`: the same over any sequence of turns.
* **Refused.** One unit too much change, an asset swapped without a cell delta, a note with an `appTag`, a
  mint of an unmapped asset; a wrong port payload gives a collision (the `tooth_pool5_cell_*` theorems). -/

namespace PanZk.Bushel.Pool5CellBridge

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Pool.PoolSpend (TraceCollision QuadStep StepWF pathIdx pathRoot)
open PanZk.Pool.Pool5Spend
  (note5Tag nf5Tag pkPrf5 ownerRoot5 note5Words note5Commit note5Nullifier
   pool5Note_msg_bytes pool5Nullifier_msg_bytes pool5_distinct_note_openings_collision
   QuadMemberAt pool5Root)

set_option autoImplicit false

/-! ## 1. Canonical `DRGLINK/BUS/v1` Sponge Reuse (`PanZk.Bushel`) & Collision-or-Binding -/

/-- Explicit concrete collision of `H : Sponge64` restricted to a finite query list `qs`. -/
def SpongeCollisionIn (H : Sponge64) (qs : List Block64) : Prop :=
  ∃ b₁ ∈ qs, ∃ b₂ ∈ qs, b₁ ≠ b₂ ∧ H b₁ = H b₂

/-- Canonical `DRGLINK/BUS/v1` schema ID for `Pool5CellValuePort` (`"P5CELL\x00\x01"`). -/
def schemaPool5CellPortV1 : BitVec 64 := 0x503543454C4C0001#64

/-- Domain tag for `canonicalPortPayload` (`"P5CPAY01"` LE). -/
def domPool5CellPayload : BitVec 64 := 0x3130594150433550#64

/-- 48-Byte `DRGLINK/BUS/v1` Full Binding or Concrete Sponge Collision:
Delegates directly to canonical `PanZk.Bushel.drglinkBusCommit48_or_collision`:
two witnesses sharing a 48-byte `commit48` either carry identical `(schema, payload, salt)`
OR exhibit an explicit collision among their queried sponge blocks. Zero hash-injectivity axioms. -/
theorem drglinkBusCommit48_binding_or_collision (H : Sponge64)
    (schema₁ schema₂ : BitVec 64) (p₁ s₁ p₂ s₂ : Hash256)
    (hEq : drglinkBusCommit48 H schema₁ p₁ s₁ = drglinkBusCommit48 H schema₂ p₂ s₂) :
    (schema₁ = schema₂ ∧ p₁ = p₂ ∧ s₁ = s₂) ∨
      SpongeCollisionIn H
        (drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂) := by
  rcases PanZk.Bushel.drglinkBusCommit48_or_collision H
    schema₁ schema₂ p₁ s₁ p₂ s₂ hEq with hCol | hSame
  · rcases hCol with ⟨b₁, b₂, hb₁, hb₂, hne, hHeq⟩
    refine Or.inr ⟨b₁, List.mem_append.mpr hb₁, b₂, List.mem_append.mpr hb₂, hne, hHeq⟩
  · exact Or.inl hSame

/-! ## 2. Exact `135 B` `DRGPOOL5` Notes & Injective `AssetBridge` -/

/-- Exact `135-Byte` single-block `DRGPOOL5` multi-asset shielded note (`DrgPool5Note`),
matching `dreggference_wire::pool5::DrgPool5Note` and `PanZk.Pool.Pool5Spend.note5Commit`. -/
structure Pool5Note where
  assetId : List (BitVec 64)
  amount : BitVec 64
  ownerRoot : List (BitVec 64)
  appTag : List (BitVec 64)
  salt : List (BitVec 64)
  deriving DecidableEq, Repr

namespace Pool5Note

/-- Standard all-zero `app_tag` (`APP_TAG_STANDARD = [0; 4]`). -/
def standardAppTag : List (BitVec 64) := List.replicate 4 0#64

/-- Word-length well-formedness (`assetId = 32 B`, `ownerRoot = 32 B`, `appTag = 32 B`, `salt = 24 B`). -/
def WF (n : Pool5Note) : Prop :=
  n.assetId.length = 4 ∧ n.ownerRoot.length = 4 ∧ n.appTag.length = 4 ∧ n.salt.length = 3

/-- Executable well-formedness check. -/
def wfB (n : Pool5Note) : Bool :=
  (n.assetId.length == 4) && (n.ownerRoot.length == 4) &&
  (n.appTag.length == 4) && (n.salt.length == 3)

theorem wfB_iff (n : Pool5Note) : n.wfB = true ↔ n.WF := by
  simp [wfB, WF, Bool.and_eq_true, and_assoc]

/-- Whether this note is a standard shielded value note (`appTag = [0, 0, 0, 0]`). -/
def isStandard (n : Pool5Note) : Bool :=
  decide (n.appTag = standardAppTag)

/-- Single-permutation `256`-bit `TurboSHAKE256` (`"DRGPN5\x01"`) commitment. -/
def commitment (n : Pool5Note) : List (BitVec 64) :=
  note5Commit n.assetId n.amount n.ownerRoot n.appTag n.salt

/-- Every well-formed `Pool5Note` has a preimage of exactly `135` bytes (`1` rate block). -/
theorem preimageBytes_eq_135 (n : Pool5Note) (hwf : n.WF) :
    note5Tag.length + 8 * (note5Words n.assetId n.amount n.ownerRoot n.appTag n.salt).length = 135 :=
  pool5Note_msg_bytes n.assetId n.ownerRoot n.appTag n.salt n.amount hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2

/-- Note-Commitment Binding: two distinct well-formed `Pool5Note`s with the same `DRGPN5`
commitment exhibit an explicit single-block `TurboSHAKE256` `TraceCollision`. -/
theorem distinct_openings_collision (n₁ n₂ : Pool5Note)
    (hwf₁ : n₁.WF) (hwf₂ : n₂.WF)
    (hCm : n₁.commitment = n₂.commitment) (hne : n₁ ≠ n₂) :
    TraceCollision
      [(note5Tag, note5Words n₁.assetId n₁.amount n₁.ownerRoot n₁.appTag n₁.salt),
       (note5Tag, note5Words n₂.assetId n₂.amount n₂.ownerRoot n₂.appTag n₂.salt)] := by
  apply pool5_distinct_note_openings_collision
    n₁.assetId n₁.ownerRoot n₁.appTag n₁.salt
    n₂.assetId n₂.ownerRoot n₂.appTag n₂.salt
    n₁.amount n₂.amount
    hwf₁.1 hwf₁.2.1 hwf₁.2.2.1 hwf₁.2.2.2
    hwf₂.1 hwf₂.2.1 hwf₂.2.2.1 hwf₂.2.2.2
    hCm
  intro hTuple
  apply hne
  cases n₁; cases n₂
  simp only [Prod.mk.injEq] at hTuple
  rcases hTuple with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

end Pool5Note

/-- Injective bridge mapping every `Bushel` `AssetId` (`BitVec 64`) to its canonical 32-byte
(`4`-word) `DRGPOOL5` `asset_id`. Injectivity forbids cross-asset aliasing. -/
structure AssetBridge where
  toPool5 : AssetId → List (BitVec 64)
  len_ok : ∀ a, (toPool5 a).length = 4
  inj : ∀ a₁ a₂, toPool5 a₁ = toPool5 a₂ → a₁ = a₂

/-- Canonical zero-extended `AssetBridge` embedding `a : AssetId` as `[a, domainTag, 0, 0]`
(used in concrete proofs and teeth; production hosts may use registered SPL mint bijections or
collision-resistant `TurboSHAKE256("DRGPOOL5/BASSET/v1" || pool_scope || a)`). -/
def canonicalWordAssetBridge (domainTag : BitVec 64) : AssetBridge where
  toPool5 := fun a => [a, domainTag, 0#64, 0#64]
  len_ok := fun _ => rfl
  inj := fun a₁ a₂ h => by
    simp only [List.cons.injEq] at h
    exact h.1

/-- Exact natural-number sum (zero 64-bit wraparound) of `n.amount.toNat` over all notes in `ns`
carrying 32-byte asset identifier `aid`. -/
def rawAssetSum (ns : List Pool5Note) (aid : List (BitVec 64)) : Nat :=
  match ns with
  | [] => 0
  | n :: rest => (if n.assetId = aid then n.amount.toNat else 0) + rawAssetSum rest aid

@[simp] theorem rawAssetSum_nil (aid : List (BitVec 64)) : rawAssetSum [] aid = 0 := rfl

@[simp] theorem rawAssetSum_cons (n : Pool5Note) (rest : List Pool5Note) (aid : List (BitVec 64)) :
    rawAssetSum (n :: rest) aid =
      (if n.assetId = aid then n.amount.toNat else 0) + rawAssetSum rest aid := rfl

theorem rawAssetSum_append (xs ys : List Pool5Note) (aid : List (BitVec 64)) :
    rawAssetSum (xs ++ ys) aid = rawAssetSum xs aid + rawAssetSum ys aid := by
  induction xs with
  | nil => simp
  | cons n rest ih =>
    simp only [List.cons_append, rawAssetSum_cons, ih]
    omega

theorem rawAssetSum_eq_zero_of_not_mem (ns : List Pool5Note) (aid : List (BitVec 64))
    (h : ∀ n ∈ ns, n.assetId ≠ aid) : rawAssetSum ns aid = 0 := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    have hn : n.assetId ≠ aid := h n List.mem_cons_self
    simp only [rawAssetSum_cons, hn, ↓reduceIte, Nat.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- `notesIn` sum for Bushel `AssetId` `a` under `bridge`. -/
abbrev assetNotesSum (bridge : AssetBridge) (ns : List Pool5Note) (a : AssetId) : Nat :=
  rawAssetSum ns (bridge.toPool5 a)

/-! ## 3. `Pool5CellValuePort`: Unified `DRGPOOL5` ↔ `Bushel`/`Cell` `DeltaVec` Conservation Port -/

/-- A unified value-conservation port bridging a stateful `Bushel` / `Cell` transition (`Umem` root
`preStateCommit → postStateCommit` emitting `cellDeltas : DeltaVec`) with real `135 B` `DRGPOOL5`
shielded notes (`notesIn` consumed via `inNullifiers`, `notesOut` minted as `DRGPN5` commitments),
bound over a salted `48`-byte `DRGLINK/BUS/v1` port commitment (`busCommit48`). -/
structure Pool5CellValuePort where
  cellId : CellId
  preStateCommit : Digest50
  postStateCommit : Digest50
  poolRoot : List (BitVec 64)
  poolScope : List (BitVec 64)
  cellDeltas : DeltaVec
  notesIn : List Pool5Note
  notesOut : List Pool5Note
  inNullifiers : List (List (BitVec 64))
  busSchema : BitVec 64
  busCommit48 : Digest48
  deriving DecidableEq

/-- Authenticated spend witness for one consumed `135 B` `DRGPOOL5` note entering a
`Pool5CellValuePort` (mirroring Rust `Pool5NoteSpendInput`). -/
structure Pool5NoteSpendWitness where
  note : Pool5Note
  leafIdx : Nat
  skSpend : List (BitVec 64)
  guardianPolicyRoot : List (BitVec 64)
  deriving DecidableEq, Repr

/-- Authentication of a single consumed `DRGPOOL5` note spend witness against `(depth, poolRoot,
poolScope, spentNullifiers)` and claimed nullifier `nf`. -/
def Pool5NoteSpendWitness.ValidSpend (depth : Nat) (poolRoot poolScope : List (BitVec 64))
    (spentNullifiers : List (List (BitVec 64)))
    (w : Pool5NoteSpendWitness) (nf : List (BitVec 64)) : Prop :=
  w.note.WF ∧
  w.note.isStandard = true ∧
  w.skSpend.length = 4 ∧
  w.guardianPolicyRoot.length = 4 ∧
  ownerRoot5 (pkPrf5 w.skSpend) w.guardianPolicyRoot = w.note.ownerRoot ∧
  w.note.commitment ≠ List.replicate 4 0#64 ∧
  QuadMemberAt depth poolRoot w.note.commitment w.leafIdx ∧
  nf = note5Nullifier w.skSpend w.note.commitment (BitVec.ofNat 64 w.leafIdx) poolScope ∧
  nf.length = 4 ∧
  nf ≠ List.replicate 4 0#64 ∧
  nf ∉ spentNullifiers

/-- Recompute the owner, the note path and exact index, and the scoped
nullifier. The path is supplied as data, not as a membership proof. -/
def Pool5NoteSpendWitness.checkSpend (depth : Nat) (root scope : List (BitVec 64))
    (spent : List (List (BitVec 64))) (w : Pool5NoteSpendWitness) (nf : List (BitVec 64))
    (ps : List QuadStep) : Bool :=
  w.note.wfB && decide (w.note.isStandard = true ∧ w.skSpend.length = 4 ∧
    w.guardianPolicyRoot.length = 4 ∧
    ownerRoot5 (pkPrf5 w.skSpend) w.guardianPolicyRoot = w.note.ownerRoot ∧
    w.note.commitment ≠ List.replicate 4 0#64 ∧
    (ps.length = depth ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps w.note.commitment = root ∧
      pathIdx ps 0 = w.leafIdx) ∧
    nf = note5Nullifier w.skSpend w.note.commitment (BitVec.ofNat 64 w.leafIdx) scope ∧
    nf.length = 4 ∧ nf ≠ List.replicate 4 0#64 ∧ nf ∉ spent)

theorem Pool5NoteSpendWitness.checked {depth : Nat} {root scope nf : List (BitVec 64)}
    {spent : List (List (BitVec 64))} {w : Pool5NoteSpendWitness} {ps : List QuadStep}
    (ok : w.checkSpend depth root scope spent nf ps = true) :
    w.ValidSpend depth root scope spent nf := by
  simp only [checkSpend, Bool.and_eq_true, Pool5Note.wfB_iff, decide_eq_true_eq] at ok
  obtain ⟨wf, std, sk, guard, owner, nz, path, rest⟩ := ok
  exact ⟨wf, std, sk, guard, owner, nz, ⟨ps, path⟩, rest⟩

namespace Pool5CellValuePort

/-- Per-Asset Conservation Predicate (`sum(notes_in) + cell_delta = sum(notes_out)`):
1. For every `Bushel` `AssetId` `a`:
   `(sum(notes_in, a) : Int) + DeltaVec.net cellDeltas a = (sum(notes_out, a) : Int)` (over exact
   integers `Int` — zero 64-bit wraparound inflation).
2. For every 32-byte `DRGPOOL5` asset `aid` outside the image of `bridge.toPool5`:
   `rawAssetSum notesIn aid = rawAssetSum notesOut aid` (no unmapped shadow-asset minting). -/
def PortConserves (bridge : AssetBridge) (p : Pool5CellValuePort) : Prop :=
  (∀ a : AssetId,
    (assetNotesSum bridge p.notesIn a : Int) + DeltaVec.net p.cellDeltas a =
      (assetNotesSum bridge p.notesOut a : Int)) ∧
  (∀ aid : List (BitVec 64), (∀ a : AssetId, bridge.toPool5 a ≠ aid) →
    rawAssetSum p.notesIn aid = rawAssetSum p.notesOut aid)

/-- Extract four 64-bit words from a 32-byte word list (zero-padded if short). -/
def listToHash256 (ws : List (BitVec 64)) : Hash256 :=
  (ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64)

/-- Split a 50-byte `Digest50` (`BitVec 400`) into 7 little-endian 64-bit words. -/
def digest50To7Words (d : Digest50) : List (BitVec 64) :=
  (List.range 7).map fun k => BitVec.ofNat 64 (d.toNat / (2 ^ (64 * k)))

/-- Sponge-absorb a finite list of 64-bit words 4 words at a time into `acc : Hash256`. -/
def absorbWords (H : Sponge64) (acc : Hash256) : List (BitVec 64) → Hash256
  | [] => acc
  | [w0] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, 0#64, 0#64, 1#64)
  | [w0, w1] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, w1, 0#64, 2#64)
  | [w0, w1, w2] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, w1, w2, 3#64)
  | w0 :: w1 :: w2 :: w3 :: rest =>
    absorbWords H (H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, w1, w2, w3)) rest

/-- The words of every public field of a `Pool5CellValuePort`: the cell, the three lengths, the two state
commitments, `poolRoot`, `poolScope`, `cellDeltas`, `inNullifiers` and the output commitments. -/
def canonicalPayloadWords (p : Pool5CellValuePort) : List (BitVec 64) :=
  let hdr : List (BitVec 64) :=
    [domPool5CellPayload, p.cellId.1] ++ digest50To7Words p.cellId.2 ++
    [ BitVec.ofNat 64 p.cellDeltas.length
    , BitVec.ofNat 64 p.inNullifiers.length
    , BitVec.ofNat 64 p.notesOut.length ]
  let deltasFlat := p.cellDeltas.flatMap fun d => [d.asset, d.delta]
  let nfsFlat := p.inNullifiers.flatten
  let outCmsFlat := (p.notesOut.map Pool5Note.commitment).flatten
  hdr ++ digest50To7Words p.preStateCommit ++ digest50To7Words p.postStateCommit ++
    p.poolRoot ++ p.poolScope ++ deltasFlat ++ nfsFlat ++ outCmsFlat

/-- 256-bit payload of a `Pool5CellValuePort`: `canonicalPayloadWords` folded four at a time through the
one-block sponge `H`. `compute_port_payload_words` in `pool5_cell_port.rs` hashes a byte string under
`DRGPOOL5/CELLPORT/PAYLOAD/v1`, with a summary of each asset's flow in place of `cellDeltas`, so its payload is a
different value. -/
def canonicalPayload (H : Sponge64) (p : Pool5CellValuePort) : Hash256 :=
  absorbWords H (domPool5CellPayload, schemaPool5CellPortV1, 0#64, 0#64) p.canonicalPayloadWords

/-- Canonical `DrgLinkPort` projection of a `Pool5CellValuePort` (`256b / 384b / 400b`). -/
def toDrgLinkPort (H : Sponge64) (salt : Hash256)
    (p : Pool5CellValuePort) : DrgLinkPort :=
  DrgLinkPort.mkCanonical H .exportPort p.busSchema (p.canonicalPayload H) salt

/-- Validity of a `Pool5CellValuePort`:
- Exact per-asset conservation (`PortConserves`),
- `p.poolRoot ∈ knownRoots` and `p.poolRoot.length = 4`, `p.poolScope.length = 4`,
- Authenticated per-input `Pool5NoteSpendWitness` matching `p.notesIn` and `p.inNullifiers`
  (ownership, `QuadMemberAt`, `note5Nullifier`, global `spentNullifiers` freshness, local `Nodup`),
- Every output note well-formed (`135 B`), standard, nonzero commitment, pairwise distinct (`Nodup`),
  and fresh against `existingCommitments` (blocking duplicate-commitment double-nullifier mints),
- Nonzero `salt ≠ (0, 0, 0, 0)`, `p.busSchema = schemaPool5CellPortV1`, and
  `busCommit48 = drglinkBusCommit48 H p.busSchema (p.canonicalPayload H) salt`. -/
def Valid (bridge : AssetBridge) (H : Sponge64) (depth : Nat)
    (knownRoots spentNullifiers existingCommitments : List (List (BitVec 64)))
    (inWits : List Pool5NoteSpendWitness) (salt : Hash256)
    (p : Pool5CellValuePort) : Prop :=
  p.PortConserves bridge ∧
  p.poolRoot ∈ knownRoots ∧
  p.poolRoot.length = 4 ∧
  p.poolScope.length = 4 ∧
  inWits.map (·.note) = p.notesIn ∧
  p.inNullifiers.length = inWits.length ∧
  p.inNullifiers.Nodup ∧
  (∀ wn ∈ inWits.zip p.inNullifiers,
    wn.1.ValidSpend depth p.poolRoot p.poolScope spentNullifiers wn.2) ∧
  (∀ n ∈ p.notesOut,
    n.WF ∧ n.isStandard = true ∧
    n.commitment ≠ List.replicate 4 0#64 ∧
    n.commitment ∉ existingCommitments) ∧
  (p.notesOut.map Pool5Note.commitment).Nodup ∧
  salt ≠ (0#64, 0#64, 0#64, 0#64) ∧
  p.busSchema = schemaPool5CellPortV1 ∧
  p.busCommit48 = drglinkBusCommit48 H p.busSchema (p.canonicalPayload H) salt

/-- Executable conservation checker given a finite list `registered` of `AssetId`s covering every
asset appearing in `cellDeltas`, `notesIn`, and `notesOut`. -/
def conservesForListB (bridge : AssetBridge) (registered : List AssetId)
    (p : Pool5CellValuePort) : Bool :=
  let allDeltasRegistered := p.cellDeltas.all fun d => registered.contains d.asset
  let allInRegistered := p.notesIn.all fun n => registered.any fun a => bridge.toPool5 a == n.assetId
  let allOutRegistered := p.notesOut.all fun n => registered.any fun a => bridge.toPool5 a == n.assetId
  let eachAssetConserves := registered.all fun a =>
    ((assetNotesSum bridge p.notesIn a : Int) + DeltaVec.net p.cellDeltas a ==
      (assetNotesSum bridge p.notesOut a : Int))
  allDeltasRegistered && allInRegistered && allOutRegistered && eachAssetConserves

/-- Soundness of the executable conservation checker `conservesForListB`: whenever it returns
`true`, the universal `PortConserves bridge p` property holds for every `AssetId` and every
32-byte `DRGPOOL5` `asset_id`. -/
theorem conservesForListB_sound (bridge : AssetBridge) (registered : List AssetId)
    (p : Pool5CellValuePort) (h : p.conservesForListB bridge registered = true) :
    p.PortConserves bridge := by
  unfold conservesForListB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.any_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨hDelReg, hInReg⟩, hOutReg⟩, hEach⟩
  constructor
  · intro a
    by_cases hMem : a ∈ registered
    · exact hEach a hMem
    · have hDelZero : DeltaVec.net p.cellDeltas a = 0 := by
        apply DeltaVec.net_eq_zero_of_not_mem
        intro d hd hEq
        exact hMem (hEq ▸ hDelReg d hd)
      have hInZero : assetNotesSum bridge p.notesIn a = 0 := by
        apply rawAssetSum_eq_zero_of_not_mem
        intro n hn hEq
        obtain ⟨a', ha', hMap⟩ := hInReg n hn
        have : a' = a := bridge.inj a' a (hMap.trans hEq)
        exact hMem (this ▸ ha')
      have hOutZero : assetNotesSum bridge p.notesOut a = 0 := by
        apply rawAssetSum_eq_zero_of_not_mem
        intro n hn hEq
        obtain ⟨a', ha', hMap⟩ := hOutReg n hn
        have : a' = a := bridge.inj a' a (hMap.trans hEq)
        exact hMem (this ▸ ha')
      simp [hDelZero, hInZero, hOutZero]
  · intro aid hUnmapped
    have hInZero : rawAssetSum p.notesIn aid = 0 := by
      apply rawAssetSum_eq_zero_of_not_mem
      intro n hn hEq
      obtain ⟨a', _, hMap⟩ := hInReg n hn
      exact hUnmapped a' (hMap.trans hEq)
    have hOutZero : rawAssetSum p.notesOut aid = 0 := by
      apply rawAssetSum_eq_zero_of_not_mem
      intro n hn hEq
      obtain ⟨a', _, hMap⟩ := hOutReg n hn
      exact hUnmapped a' (hMap.trans hEq)
    rw [hInZero, hOutZero]

/-- Replay a port against the current ledger tables. Look up a path at the
witness index and check it against that index. Check lengths before zipping. -/
def checkPort (bridge : AssetBridge) (registered : List AssetId) (H : Sponge64) (depth : Nat)
    (roots spent made : List (List (BitVec 64))) (wits : List Pool5NoteSpendWitness)
    (path : Nat → List QuadStep) (salt : Hash256) (p : Pool5CellValuePort) : Bool :=
  p.conservesForListB bridge registered &&
    decide (p.poolRoot ∈ roots ∧ p.poolRoot.length = 4 ∧ p.poolScope.length = 4 ∧
      wits.map (·.note) = p.notesIn ∧ p.inNullifiers.length = wits.length ∧ p.inNullifiers.Nodup) &&
    ((wits.zip p.inNullifiers).all fun e =>
      e.1.checkSpend depth p.poolRoot p.poolScope spent e.2 (path e.1.leafIdx)) &&
    (p.notesOut.all fun n => n.wfB && decide (n.isStandard = true ∧
      n.commitment ≠ List.replicate 4 0#64 ∧ n.commitment ∉ made)) &&
    decide ((p.notesOut.map Pool5Note.commitment).Nodup ∧ salt ≠ (0#64, 0#64, 0#64, 0#64) ∧
      p.busSchema = schemaPool5CellPortV1 ∧
      p.busCommit48 = drglinkBusCommit48 H p.busSchema (p.canonicalPayload H) salt)

theorem checkPort_sound {bridge : AssetBridge} {registered : List AssetId} {H : Sponge64}
    {depth : Nat} {roots spent made : List (List (BitVec 64))} {wits : List Pool5NoteSpendWitness}
    {path : Nat → List QuadStep} {salt : Hash256} {p : Pool5CellValuePort}
    (ok : p.checkPort bridge registered H depth roots spent made wits path salt = true) :
    p.Valid bridge H depth roots spent made wits salt := by
  simp only [checkPort, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Pool5Note.wfB_iff] at ok
  obtain ⟨⟨⟨⟨balance, ⟨known, width, scope, notes, len, unique⟩⟩, ins⟩, outs⟩, bus⟩ := ok
  exact ⟨conservesForListB_sound _ _ _ balance, known, width, scope, notes, len, unique,
    fun e he => Pool5NoteSpendWitness.checked (ins e he), outs, bus⟩

end Pool5CellValuePort

/-! ## 4. Global Zero-Inflation Value Model (`DRGPOOL5` Supply + `Cell` `Umem` Vault) -/

/-- Total shielded supply held in the `DRGPOOL5` pool per `Bushel` `AssetId`. -/
abbrev Pool5Supply := AssetId → Nat

/-- Updated `DRGPOOL5` shielded pool supply after consuming `port.notesIn` and minting
`port.notesOut` (valid when `assetNotesSum bridge port.notesIn a ≤ supply a` for every `a`). -/
def nextPool5Supply (bridge : AssetBridge) (supply : Pool5Supply)
    (port : Pool5CellValuePort) : Pool5Supply :=
  fun a => supply a - assetNotesSum bridge port.notesIn a + assetNotesSum bridge port.notesOut a

/-- A `BushelSpec`'s internal `Umem` asset balance function `cellBal` accounts faithfully for
`DeltaVec` whenever every accepted transition changes `cellBal` by `-DeltaVec.net ds a`
(absorbing value when `delta < 0`, disbursing value when `delta > 0`). -/
def CellBalanceAccounting (B : BushelSpec) (cellBal : B.State → AssetId → Nat) : Prop :=
  ∀ (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (s' : B.State) (ds : DeltaVec),
    B.step c p s o = .accepted (s', ds) →
    ∀ a : AssetId, (cellBal s' a : Int) = (cellBal s a : Int) - DeltaVec.net ds a

/-- The `PrivLeg` representation of the cell half of a `Pool5CellValuePort`. -/
def Pool5CellValuePort.toCellPrivLeg (port : Pool5CellValuePort) : PrivLeg where
  before := port.preStateCommit
  after := port.postStateCommit
  deltas := port.cellDeltas

/-- The `PrivLeg` representation of the `DRGPOOL5` shielded-note half of a `Pool5CellValuePort`,
carrying balancing `poolDeltas` (`∀ a, DeltaVec.net poolDeltas a = sumIn(a) - sumOut(a)`). -/
def Pool5CellValuePort.toPoolPrivLeg (poolBefore poolAfter : Digest50)
    (poolDeltas : DeltaVec) : PrivLeg where
  before := poolBefore
  after := poolAfter
  deltas := poolDeltas

/-- A `DeltaVec` `poolDeltas` faithfully encodes the `DRGPOOL5` port net flow
`sum(notes_in, a) - sum(notes_out, a)` for every `AssetId` `a`. -/
def EncodesPoolPortFlow (bridge : AssetBridge) (port : Pool5CellValuePort)
    (poolDeltas : DeltaVec) : Prop :=
  ∀ a : AssetId,
    DeltaVec.net poolDeltas a =
      (assetNotesSum bridge port.notesIn a : Int) - (assetNotesSum bridge port.notesOut a : Int)

/-- The pool is the opposite side of the port. Reuse the finite support
check with the input and output note lists exchanged. No signed word is
negated, even at INT64_MIN. -/
def checkPoolFlow (bridge : AssetBridge) (registered : List AssetId)
    (port : Pool5CellValuePort) (ds : DeltaVec) : Bool :=
  Pool5CellValuePort.conservesForListB bridge registered
    { port with notesIn := port.notesOut, notesOut := port.notesIn, cellDeltas := ds }

theorem checked_pool_flow {bridge : AssetBridge} {registered : List AssetId}
    {port : Pool5CellValuePort} {ds : DeltaVec}
    (ok : checkPoolFlow bridge registered port ds = true) :
    EncodesPoolPortFlow bridge port ds := by
  intro a
  unfold checkPoolFlow at ok
  have eq := (Pool5CellValuePort.conservesForListB_sound _ _ _ ok).1 a
  change (assetNotesSum bridge port.notesOut a : Int) + DeltaVec.net ds a =
    (assetNotesSum bridge port.notesIn a : Int) at eq
  omega

/-- Port Balance Equivalence:
Whenever `poolDeltas` encodes `sum(notes_in) - sum(notes_out)` per asset, the `MixedJoint` delta
vector `port.cellDeltas ++ poolDeltas` is `Balanced` if and only if
`∀ a, (sum(notes_in, a) : Int) + DeltaVec.net port.cellDeltas a = (sum(notes_out, a) : Int)`. -/
theorem pool5_port_balanced_iff_conserves (bridge : AssetBridge) (port : Pool5CellValuePort)
    (poolDeltas : DeltaVec) (hEnc : EncodesPoolPortFlow bridge port poolDeltas) :
    Balanced (port.cellDeltas ++ poolDeltas) ↔
      ∀ a : AssetId,
        (assetNotesSum bridge port.notesIn a : Int) + DeltaVec.net port.cellDeltas a =
          (assetNotesSum bridge port.notesOut a : Int) := by
  unfold Balanced
  constructor
  · intro hBal a
    have h0 := hBal a
    rw [DeltaVec.net_append, hEnc a] at h0
    omega
  · intro hCons a
    rw [DeltaVec.net_append, hEnc a]
    have h1 := hCons a
    omega

/-- Helper: every note in `notesIn` of a `Valid` port is well-formed (`WF`). -/
theorem Pool5CellValuePort.valid_notesIn_wf {bridge : AssetBridge} {H : Sponge64} {depth : Nat}
    {knownRoots spentNullifiers existingCommitments : List (List (BitVec 64))}
    {inWits : List Pool5NoteSpendWitness} {salt : Hash256} {p : Pool5CellValuePort}
    (hValid : p.Valid bridge H depth knownRoots spentNullifiers existingCommitments inWits salt)
    {n : Pool5Note} (hn : n ∈ p.notesIn) : n.WF ∧ n.isStandard = true := by
  rcases hValid with ⟨_, _, _, _, hMap, hLen, _, hWits, _, _, _, _, _⟩
  rw [← hMap] at hn
  obtain ⟨w, hwMem, rfl⟩ := List.mem_map.mp hn
  have hPair : ∃ nf, (w, nf) ∈ inWits.zip p.inNullifiers := by
    have hIdx : ∀ (xs : List Pool5NoteSpendWitness) (ys : List (List (BitVec 64))),
        ys.length = xs.length → w ∈ xs → ∃ nf, (w, nf) ∈ xs.zip ys := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro ys hl hm
        cases ys with
        | nil => cases hl
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ⟨y, List.mem_cons_self⟩
          · obtain ⟨nf, hnf⟩ := ih ys hl hrest
            exact ⟨nf, List.mem_cons_of_mem _ hnf⟩
    exact hIdx inWits p.inNullifiers hLen hwMem
  obtain ⟨nf, hmem⟩ := hPair
  have hvs := hWits (w, nf) hmem
  exact ⟨hvs.1, hvs.2.1⟩

/-- Main Conservation Theorem:
For any stateful `BushelSpec` `B` with state commitment `HState`, faithful `Umem` balance
accounting `CellBalanceAccounting B cellBal`, injective `AssetBridge` `bridge`, and fully
authenticated `DRGLINK/BUS/v1`-linked `Pool5CellValuePort` `port` (checking `knownRoots`,
`QuadMemberAt`, `note5Nullifier`, global `spentNullifiers` freshness, output commitment
uniqueness, nonzero salt, and canonical `canonicalPayload`) whose cell leg opens an accepted
self-bound transition `B.step c params s op = .accepted (s', port.cellDeltas)`:
1. **Exact Per-Asset Port Equation:**
   `∀ a, (sum(notes_in, a) : Int) + DeltaVec.net port.cellDeltas a = (sum(notes_out, a) : Int)`
   and zero unmapped-asset inflation;
2. **Exact Zero-Inflation Global Value Invariance:**
   `∀ a, nextPool5Supply bridge poolSupply port a + cellBal s' a = poolSupply a + cellBal s a`;
3. **Invariant Preservation, `ValidJoint` & Ledger Conservation:**
   `B.Inv params s'`, AND for any `poolDeltas` encoding the `DRGPOOL5` port flow together with
   a valid `PrivLegOpening` for the pool leg, the 2-leg `MixedJoint` `[cellLeg, poolLeg]`
   satisfies both `MixedJoint.ValidJoint j` AND `MixedJoint.Commits j` and conserves every asset;
4. **Exact `135 B` Preimage Length:**
   every input and output `DrgPool5Note` has exact `135 B` single-block preimage length. -/
theorem pool5_cell_port_delta_conservation
    (B : BushelSpec) (HState : B.State → Digest50)
    (cellBal : B.State → AssetId → Nat)
    (hAcct : CellBalanceAccounting B cellBal)
    (bridge : AssetBridge) (HBus : Sponge64) (depth : Nat)
    (knownRoots spentNullifiers existingCommitments : List (List (BitVec 64)))
    (inWits : List Pool5NoteSpendWitness) (busSalt : Hash256)
    (params : B.Params) (c : AuthCtx) (s : B.State) (op : B.Op)
    (hInv : B.Inv params s)
    (port : Pool5CellValuePort)
    (hSelf : c.target = port.cellId.toTarget)
    (hValid : port.Valid bridge HBus depth knownRoots spentNullifiers existingCommitments inWits busSalt)
    (hOpen : PrivLeg.Opens B HState params port.toCellPrivLeg c s op)
    (poolSupply : Pool5Supply)
    (hSolvent : ∀ a, assetNotesSum bridge port.notesIn a ≤ poolSupply a) :
    ∃ s' : B.State,
      B.step c params s op = .accepted (s', port.cellDeltas) ∧
      HState s' = port.postStateCommit ∧
      B.Inv params s' ∧
      port.PortConserves bridge ∧
      (∀ a : AssetId,
        nextPool5Supply bridge poolSupply port a + cellBal s' a = poolSupply a + cellBal s a) ∧
      (∀ (cellOwner poolOwner : Nat) (vkCell vkPool poolBefore poolAfter : Digest50)
          (poolDeltas : DeltaVec),
        EncodesPoolPortFlow bridge port poolDeltas →
        let poolLeg := Pool5CellValuePort.toPoolPrivLeg poolBefore poolAfter poolDeltas
        let j : MixedJoint :=
          [ { owner := cellOwner, vk := vkCell, body := .priv port.toCellPrivLeg },
            { owner := poolOwner, vk := vkPool, body := .priv poolLeg } ]
        MixedJoint.Commits j ∧
        (Nonempty (PrivLegOpening poolLeg) → MixedJoint.ValidJoint j) ∧
        ∀ (n : Nat), cellOwner < n → poolOwner < n → ∀ (h : Holdings) (a : AssetId),
          ∃ es, MixedJoint.entries? j = some es ∧ total (settle h es) a n = total h a n) ∧
      (∀ n ∈ port.notesIn ++ port.notesOut,
        note5Tag.length + 8 * (note5Words n.assetId n.amount n.ownerRoot n.appTag n.salt).length = 135) := by
  obtain ⟨s', hStep, hPost, hInv'⟩ := privLeg_inv B HState params port.toCellPrivLeg c s op hOpen hInv
  have hCons : port.PortConserves bridge := hValid.1
  have hOutWf := hValid.2.2.2.2.2.2.2.2.1
  refine ⟨s', hStep, hPost, hInv', hCons, ?_, ?_, ?_⟩
  · intro a
    have hPortA :
        (assetNotesSum bridge port.notesIn a : Int) + DeltaVec.net port.cellDeltas a =
          (assetNotesSum bridge port.notesOut a : Int) := hCons.1 a
    have hCellA :
        (cellBal s' a : Int) = (cellBal s a : Int) - DeltaVec.net port.cellDeltas a :=
      hAcct c params s op s' port.cellDeltas hStep a
    have hSolvA : assetNotesSum bridge port.notesIn a ≤ poolSupply a := hSolvent a
    unfold nextPool5Supply
    omega
  · intro cellOwner poolOwner vkCell vkPool poolBefore poolAfter poolDeltas hEnc
    let poolLeg := Pool5CellValuePort.toPoolPrivLeg poolBefore poolAfter poolDeltas
    let j : MixedJoint :=
      [ { owner := cellOwner, vk := vkCell, body := .priv port.toCellPrivLeg },
        { owner := poolOwner, vk := vkPool, body := .priv poolLeg } ]
    have hBal : Balanced (port.cellDeltas ++ poolDeltas) :=
      (pool5_port_balanced_iff_conserves bridge port poolDeltas hEnc).mpr hCons.1
    have hDeltas : MixedJoint.deltas? j = some (port.cellDeltas ++ poolDeltas) := by
      simp [j, poolLeg, MixedJoint.deltas?, LegBody.deltas?, Pool5CellValuePort.toCellPrivLeg,
        Pool5CellValuePort.toPoolPrivLeg]
    have hComm : MixedJoint.Commits j := ⟨port.cellDeltas ++ poolDeltas, hDeltas, hBal⟩
    have hCellOpening : Nonempty (PrivLegOpening port.toCellPrivLeg) :=
      ⟨{ B := B, H := HState, params := params, selfTarget := port.cellId.toTarget, ctx := c,
         state := s, op := op, hSelf := hSelf, hInv := hInv, hOpens := hOpen }⟩
    refine ⟨hComm, fun hPoolOpen => ⟨hComm, fun l hl => ?_⟩, fun n hCO hPO h a => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hCellOpening
      · exact hPoolOpen
    · apply MixedJoint.commit_conserves j n _ hComm h a
      intro l hl
      simp only [j, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hCO
      · exact hPO
  · intro n hn
    rcases List.mem_append.mp hn with hIn | hOut
    · exact Pool5Note.preimageBytes_eq_135 n (Pool5CellValuePort.valid_notesIn_wf hValid hIn).1
    · exact Pool5Note.preimageBytes_eq_135 n (hOutWf n hOut).1

/-- Full threaded ledger state for multi-turn `DRGPOOL5` ↔ `Bushel`/`Cell` execution traces
(carries `cellId`, `cellState`, `poolSupply`, `knownRoots`, `spentNullifiers`,
and `existingCommitments` across every turn). -/
structure Pool5LedgerState (B : BushelSpec) where
  cellId : CellId
  cellState : B.State
  poolSupply : Pool5Supply
  knownRoots : List (List (BitVec 64))
  spentNullifiers : List (List (BitVec 64))
  existingCommitments : List (List (BitVec 64))

/-- One verified turn in a multi-turn unified `DRGPOOL5` ↔ `Bushel`/`Cell` execution trace:
- Binds `port.cellId = stBefore.cellId` and self-bound `c.target = stBefore.cellId`;
- Checks full `port.Valid` against `stBefore.{knownRoots, spentNullifiers, existingCommitments}`;
- Atomically inserts `port.inNullifiers` into `spentNullifiers`, minted note commitments into
  `existingCommitments`, and `newPoolRoot` into `knownRoots`. -/
def Pool5CellTurn (B : BushelSpec) (HState : B.State → Digest50)
    (bridge : AssetBridge) (HBus : Sponge64) (depth : Nat) (params : B.Params)
    (stBefore stAfter : Pool5LedgerState B) : Prop :=
  ∃ (c : AuthCtx) (op : B.Op) (inWits : List Pool5NoteSpendWitness) (busSalt : Hash256)
    (port : Pool5CellValuePort) (newPoolRoot : List (BitVec 64)),
    port.cellId = stBefore.cellId ∧
    c.target = stBefore.cellId.toTarget ∧
    port.Valid bridge HBus depth stBefore.knownRoots stBefore.spentNullifiers
      stBefore.existingCommitments inWits busSalt ∧
    B.step c params stBefore.cellState op = .accepted (stAfter.cellState, port.cellDeltas) ∧
    HState stBefore.cellState = port.preStateCommit ∧
    HState stAfter.cellState = port.postStateCommit ∧
    (∀ a, assetNotesSum bridge port.notesIn a ≤ stBefore.poolSupply a) ∧
    stAfter.cellId = stBefore.cellId ∧
    stAfter.poolSupply = nextPool5Supply bridge stBefore.poolSupply port ∧
    stAfter.knownRoots = newPoolRoot :: stBefore.knownRoots ∧
    stAfter.spentNullifiers = port.inNullifiers ++ stBefore.spentNullifiers ∧
    stAfter.existingCommitments = (port.notesOut.map Pool5Note.commitment) ++ stBefore.existingCommitments

/-- Multi-turn reflexive-transitive closure of verified `Pool5CellTurn` transitions
threading `spentNullifiers`, `knownRoots`, `existingCommitments`, `cellState`, and `poolSupply`. -/
inductive Pool5CellTrace (B : BushelSpec) (HState : B.State → Digest50)
    (bridge : AssetBridge) (HBus : Sponge64) (depth : Nat) (params : B.Params) :
    Pool5LedgerState B → Pool5LedgerState B → Prop where
  | refl (st : Pool5LedgerState B) :
      Pool5CellTrace B HState bridge HBus depth params st st
  | step {st₀ st₁ st₂ : Pool5LedgerState B} :
      Pool5CellTurn B HState bridge HBus depth params st₀ st₁ →
      Pool5CellTrace B HState bridge HBus depth params st₁ st₂ →
      Pool5CellTrace B HState bridge HBus depth params st₀ st₂

/-- Inductive Multi-Turn Zero-Inflation & Monotonic Nullifier-Set Theorem:
Across any finite sequence of verified `Pool5CellTurn` transitions:
1. `B.Inv params stₙ.cellState` holds;
2. `∀ a, stₙ.poolSupply a + cellBal stₙ.cellState a = st₀.poolSupply a + cellBal st₀.cellState a`;
3. `spentNullifiers` and `existingCommitments` grow monotonically (no spent nullifier is ever cleared). -/
theorem pool5_cell_port_seq_zero_inflation
    (B : BushelSpec) (HState : B.State → Digest50)
    (cellBal : B.State → AssetId → Nat)
    (hAcct : CellBalanceAccounting B cellBal)
    (bridge : AssetBridge) (HBus : Sponge64) (depth : Nat)
    (params : B.Params)
    {st₀ stₙ : Pool5LedgerState B}
    (hInv₀ : B.Inv params st₀.cellState)
    (hTrace : Pool5CellTrace B HState bridge HBus depth params st₀ stₙ) :
    B.Inv params stₙ.cellState ∧
    (∀ a : AssetId, stₙ.poolSupply a + cellBal stₙ.cellState a =
      st₀.poolSupply a + cellBal st₀.cellState a) ∧
    (∀ nf ∈ st₀.spentNullifiers, nf ∈ stₙ.spentNullifiers) ∧
    (∀ cm ∈ st₀.existingCommitments, cm ∈ stₙ.existingCommitments) := by
  induction hTrace with
  | refl st =>
    exact ⟨hInv₀, fun _ => rfl, fun _ h => h, fun _ h => h⟩
  | @step st₀ st₁ st₂ hTurn _ ih =>
    obtain ⟨c, op, inWits, busSalt, port, newRoot, _, _, hValid, hStep, _, _, hSolvent,
      _, hSupply, _, hSpent, hCms⟩ := hTurn
    have hInv₁ : B.Inv params st₁.cellState :=
      B.inv_step c params st₀.cellState op st₁.cellState port.cellDeltas hInv₀ hStep
    have hCons₁ : ∀ a, st₁.poolSupply a + cellBal st₁.cellState a =
        st₀.poolSupply a + cellBal st₀.cellState a := by
      intro a
      rw [hSupply]
      have hPortA := hValid.1.1 a
      have hCellA := hAcct c params st₀.cellState op st₁.cellState port.cellDeltas hStep a
      have hSolvA := hSolvent a
      unfold nextPool5Supply
      omega
    obtain ⟨hInv₂, hCons₂, hMonoNf, hMonoCm⟩ := ih hInv₁
    refine ⟨hInv₂, fun a => (hCons₂ a).trans (hCons₁ a), ?_, ?_⟩
    · intro nf hnf
      apply hMonoNf
      rw [hSpent]
      exact List.mem_append_right _ hnf
    · intro cm hcm
      apply hMonoCm
      rw [hCms]
      exact List.mem_append_right _ hcm

/-- Spatial Blind-Frame Preservation Across Shielded Value Turns:
Updating an active `Umem` leaf at `pActive` (e.g. an escrow/treasury cell's balance page) while
blinding any spatially disjoint `pFrame` (`pActive.Disjoint pFrame`) leaves the `Digest50` root
identical to the unblinded tree before AND after the `Pool5CellValuePort` step. -/
theorem pool5_cell_port_blind_frame_root_invariant
    (H : UmemHash) (t t' tActive' : UmemTree) (pActive pFrame : BitPrefix)
    (hFrame : Frameable t pActive pFrame)
    (hStep : t.setAt pActive tActive' = some t') :
    ∃ tBlind tBlind' : UmemTree,
      t.blindAt H pFrame = some tBlind ∧
      tBlind.root H = t.root H ∧
      tBlind.getAt pActive = t.getAt pActive ∧
      tBlind.setAt pActive tActive' = some tBlind' ∧
      t'.blindAt H pFrame = some tBlind' ∧
      tBlind'.root H = t'.root H :=
  blindFrame_root_invariant H t t' tActive' pActive pFrame hFrame hStep

/-! ## 5. Negative Falsifiability `#tooth` Refuters -/

private def dummyDigest50 : Digest50 := 0#400
private def dummyDigest48 : Digest48 := ⟨(0#64, 0#64, 0#64, 0#64), 0#64, 0#64⟩
private def testBridge : AssetBridge := canonicalWordAssetBridge 0xA55E0001#64

private def mkTestNote (aid : List (BitVec 64)) (amt : BitVec 64)
    (appTag : List (BitVec 64) := Pool5Note.standardAppTag) : Pool5Note where
  assetId := aid
  amount := amt
  ownerRoot := [1#64, 2#64, 3#64, 4#64]
  appTag := appTag
  salt := [5#64, 6#64, 7#64]

/-- A cell receiving a `1,000` shielded `DRGPOOL5` note, absorbing `600` into its `Umem` balance
(`cell_delta = -600`), and attempting to mint `401` change (`+1` atomic unit inflation) is
strictly refused by both `PortConserves` and the executable checker `conservesForListB`. -/
#tooth tooth_pool5_cell_inflation_rejected :
    let asset : AssetId := 1#64
    let aid := testBridge.toPool5 asset
    let port : Pool5CellValuePort := {
      cellId := (10#64, ObjectName.index 1#64)
      preStateCommit := dummyDigest50
      postStateCommit := dummyDigest50
      poolRoot := [0#64, 0#64, 0#64, 0#64]
      poolScope := [1#64, 0#64, 0#64, 0#64]
      cellDeltas := [⟨asset, (-600#64)⟩]
      notesIn := [mkTestNote aid 1000#64]
      notesOut := [mkTestNote aid 401#64]
      inNullifiers := [[9#64, 0#64, 0#64, 0#64]]
      busSchema := schemaPool5CellPortV1
      busCommit48 := dummyDigest48
    }
    ¬ port.PortConserves testBridge ∧
      port.conservesForListB testBridge [asset] = false := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h.1 1#64
    simp [assetNotesSum, rawAssetSum, testBridge, canonicalWordAssetBridge, mkTestNote,
      DeltaVec.net] at h1
  · decide

/-- Consuming a `1,000` shielded note of `Asset 1` and minting a `1,000` shielded note of `Asset 2`
with zero cell deltas (`cellDeltas = []`) is refused. -/
#tooth tooth_pool5_cell_cross_asset_laundering_rejected :
    let a1 : AssetId := 1#64
    let a2 : AssetId := 2#64
    let port : Pool5CellValuePort := {
      cellId := (10#64, ObjectName.index 1#64)
      preStateCommit := dummyDigest50
      postStateCommit := dummyDigest50
      poolRoot := [0#64, 0#64, 0#64, 0#64]
      poolScope := [1#64, 0#64, 0#64, 0#64]
      cellDeltas := []
      notesIn := [mkTestNote (testBridge.toPool5 a1) 1000#64]
      notesOut := [mkTestNote (testBridge.toPool5 a2) 1000#64]
      inNullifiers := [[9#64, 0#64, 0#64, 0#64]]
      busSchema := schemaPool5CellPortV1
      busCommit48 := dummyDigest48
    }
    ¬ port.PortConserves testBridge ∧
      port.conservesForListB testBridge [a1, a2] = false := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h.1 1#64
    simp [assetNotesSum, rawAssetSum, testBridge, canonicalWordAssetBridge, mkTestNote,
      DeltaVec.net] at h1
  · decide

/-- A typed `DRGPOOL5` note (`appTag ≠ [0, 0, 0, 0]`, e.g. a `ShieldedCoReceipt` or `PayWord` note)
cannot pass `Pool5Note.isStandard` to bypass its typed circuit through a standard value port. -/
#tooth tooth_pool5_cell_nonstandard_appTag_rejected :
    let typedNote := mkTestNote (testBridge.toPool5 1#64) 500#64 [1#64, 0#64, 0#64, 0#64]
    typedNote.isStandard = false := by
  decide

/-- Minting a `500` note on an unmapped 32-byte `assetId` (outside `testBridge.toPool5`'s image) with
empty `cellDeltas` is strictly rejected by `PortConserves` and `conservesForListB`. -/
#tooth tooth_pool5_cell_unmapped_shadow_mint_rejected :
    let shadowAid : List (BitVec 64) := [1#64, 0xDEAD0000#64, 0#64, 0#64]
    let port : Pool5CellValuePort := {
      cellId := (10#64, ObjectName.index 1#64)
      preStateCommit := dummyDigest50
      postStateCommit := dummyDigest50
      poolRoot := [0#64, 0#64, 0#64, 0#64]
      poolScope := [1#64, 0#64, 0#64, 0#64]
      cellDeltas := []
      notesIn := []
      notesOut := [mkTestNote shadowAid 500#64]
      inNullifiers := []
      busSchema := schemaPool5CellPortV1
      busCommit48 := dummyDigest48
    }
    ¬ port.PortConserves testBridge ∧
      port.conservesForListB testBridge [1#64] = false := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have hUnmapped : ∀ a : AssetId, testBridge.toPool5 a ≠ [1#64, 0xDEAD0000#64, 0#64, 0#64] := by
      intro a hEq
      simp [testBridge, canonicalWordAssetBridge] at hEq
    have h2 := h.2 [1#64, 0xDEAD0000#64, 0#64, 0#64] hUnmapped
    simp [rawAssetSum, mkTestNote] at h2
  · decide

/-- If a forged `Pool5CellValuePort` payload `p₂ ≠ p₁` claims the identical 48-byte `DRGLINK/BUS/v1`
commitment `commit48`, it constructively exhibits a concrete `Sponge64` collision. -/
#tooth tooth_pool5_cell_wrong_bus48_payload_collision :
    ∀ (H : Sponge64) (schema₁ schema₂ : BitVec 64) (p₁ s₁ p₂ s₂ : Hash256),
      p₁ ≠ p₂ →
      drglinkBusCommit48 H schema₁ p₁ s₁ = drglinkBusCommit48 H schema₂ p₂ s₂ →
      SpongeCollisionIn H
        (drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂) := by
  intro H sc₁ sc₂ p₁ s₁ p₂ s₂ hne hEq
  rcases drglinkBusCommit48_binding_or_collision H sc₁ sc₂ p₁ s₁ p₂ s₂ hEq with ⟨_, hp, _⟩ | hColl
  · exact absurd hp hne
  · exact hColl

/-- A `Pool5CellValuePort` citing an unknown `poolRoot` OR a zero `busSalt` is strictly rejected by
`Valid` even when its arithmetic balances. -/
#tooth tooth_pool5_unknown_root_and_zero_salt_rejected :
    ∀ (bridge : AssetBridge) (H : Sponge64) (depth : Nat)
      (knownRoots spent existing : List (List (BitVec 64)))
      (inWits : List Pool5NoteSpendWitness) (salt : Hash256) (p : Pool5CellValuePort),
      (p.poolRoot ∉ knownRoots → ¬ p.Valid bridge H depth knownRoots spent existing inWits salt) ∧
      ¬ p.Valid bridge H depth knownRoots spent existing inWits (0#64, 0#64, 0#64, 0#64) := by
  intro bridge H depth knownRoots spent existing inWits salt p
  exact ⟨fun hNotMem hV => hNotMem hV.2.1, fun hV => hV.2.2.2.2.2.2.2.2.2.2.1 rfl⟩

/-- A `Pool5CellValuePort` whose claimed nullifier `nf` either does not equal `note5Nullifier` of its
witness OR already appears in `spentNullifiers` is refused by `Valid`. -/
#tooth tooth_pool5_wrong_nullifier_or_replayed_nullifier_rejected :
    ∀ (bridge : AssetBridge) (H : Sponge64) (depth : Nat)
      (knownRoots spent existing : List (List (BitVec 64)))
      (w : Pool5NoteSpendWitness) (restW : List Pool5NoteSpendWitness)
      (nf : List (BitVec 64)) (restNf : List (List (BitVec 64)))
      (salt : Hash256) (p : Pool5CellValuePort),
      p.inNullifiers = nf :: restNf →
      (nf ≠ note5Nullifier w.skSpend w.note.commitment (BitVec.ofNat 64 w.leafIdx) p.poolScope ∨
       nf ∈ spent) →
      ¬ p.Valid bridge H depth knownRoots spent existing (w :: restW) salt := by
  intro bridge H depth knownRoots spent existing w restW nf restNf salt p hNfs hBad hV
  have hWits := hV.2.2.2.2.2.2.2.1
  rw [hNfs] at hWits
  have hHead := hWits (w, nf) List.mem_cons_self
  rcases hHead with ⟨_, _, _, _, _, _, _, hNfEq, _, _, hNotSpent⟩
  rcases hBad with hNe | hMem
  · exact hNe hNfEq
  · exact hNotSpent hMem

/-- Attempting to mint an output note whose `DRGPN5` commitment already exists in `existingCommitments`
(or duplicating the same commitment twice in `notesOut`) is strictly rejected by `Valid`. -/
#tooth tooth_pool5_duplicate_commitment_rejected :
    ∀ (bridge : AssetBridge) (H : Sponge64) (depth : Nat)
      (knownRoots spent existing : List (List (BitVec 64)))
      (inWits : List Pool5NoteSpendWitness) (salt : Hash256)
      (p : Pool5CellValuePort) (n : Pool5Note),
      n ∈ p.notesOut → n.commitment ∈ existing →
      ¬ p.Valid bridge H depth knownRoots spent existing inWits salt := by
  intro bridge H depth knownRoots spent existing inWits salt p n hn hEx hV
  exact (hV.2.2.2.2.2.2.2.2.1 n hn).2.2.2 hEx

end PanZk.Bushel.Pool5CellBridge

#assert_std_axioms
  PanZk.Bushel.Pool5CellBridge.drglinkBusCommit48_binding_or_collision
  PanZk.Bushel.Pool5CellBridge.Pool5Note.wfB_iff
  PanZk.Bushel.Pool5CellBridge.Pool5Note.preimageBytes_eq_135
  PanZk.Bushel.Pool5CellBridge.Pool5Note.distinct_openings_collision
  PanZk.Bushel.Pool5CellBridge.rawAssetSum_append
  PanZk.Bushel.Pool5CellBridge.rawAssetSum_eq_zero_of_not_mem
  PanZk.Bushel.Pool5CellBridge.Pool5CellValuePort.conservesForListB_sound
  PanZk.Bushel.Pool5CellBridge.Pool5CellValuePort.valid_notesIn_wf
  PanZk.Bushel.Pool5CellBridge.pool5_port_balanced_iff_conserves
  PanZk.Bushel.Pool5CellBridge.pool5_cell_port_delta_conservation
  PanZk.Bushel.Pool5CellBridge.pool5_cell_port_seq_zero_inflation
  PanZk.Bushel.Pool5CellBridge.pool5_cell_port_blind_frame_root_invariant
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_inflation_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_cross_asset_laundering_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_nonstandard_appTag_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_unmapped_shadow_mint_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_wrong_bus48_payload_collision
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_unknown_root_and_zero_salt_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_wrong_nullifier_or_replayed_nullifier_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_duplicate_commitment_rejected
