import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Spec
import PanZk.Bushel.PrefixUmem
import PanZk.Authmesh.Pool5SpendSlabEmit

/-! # `PanZk.Bushel.Pool5CellBridge` — Unified `DRGPOOL5` Shielded Notes & `Bushel`/`Cell` `DeltaVec` Conservation Ports

Bridges the two parallel value worlds — `135 B` single-block `DRGPOOL5` (`DRGPN5`) shielded notes
and stateful `Bushel` / `Cell` (`Umem` + `DeltaVec`) conservation ports — across `48`-byte salted
`DRGLINK/BUS/v1` commitments:

1. **Exact `135 B` `DRGPOOL5` Notes (`Pool5Note`) & Injective `AssetBridge`:**
   - Every consumed or minted note commits via `PanZk.Authmesh.Pool5Spend.note5Commit` (`"DRGPN5\x01"`,
     exact `135 B` single `Keccak-p[1600,12]` block, `Pool5Note.preimageBytes_eq_135`), with standard
     value-port notes enforcing `appTag = [0, 0, 0, 0]` (`Pool5Note.isStandard`).
   - `AssetBridge` maps each `Bushel` `AssetId` injectively to its 32-byte `DRGPOOL5` `asset_id`
     (`4` 64-bit words), preventing cross-asset aliasing (`tooth_pool5_cell_cross_asset_laundering_rejected`).
2. **48-Byte `DRGLINK/BUS/v1` Cross-World Port Binding (`drglinkBusCommit48`):**
   - Exact 3-call `TurboShake12` commitment matching `panzk_zkvm::drglink_bus_commit48` bit-for-bit
     with `domDrgLinkA = 0x2F4B4E494C475244#64`, `domDrgLinkB = 0x000031762F535542#64`, and
     `schemaPool5CellPortV1 = 0x503543454C4C0001#64`.
   - `drglinkBusCommit48_binding_or_collision`: zero hash-injectivity axioms — two witnesses sharing
     a 48-byte `commit48` either carry the exact same `(schema, payload, salt)` or exhibit an explicit
     concrete `Sponge64` collision among the 6 queried blocks.
3. **`Pool5CellValuePort` Conservation & Zero-Inflation Theorems:**
   - Sign convention aligned with `MixedJoint.Commits`: `cell_delta = bal_before - bal_after` is the
     net flow released by the cell onto its conservation port (`< 0` when the cell absorbs value from
     shielded notes into its `Umem` state; `> 0` when the cell disburses value into shielded notes).
   - **Per-Asset Conservation Law (`Pool5CellValuePort.PortConserves`):**
     `(sum(notes_in, a) : Int) + DeltaVec.net cellDeltas a = (sum(notes_out, a) : Int)` for every
     `AssetId` `a`, and `sum(notes_in, aid) = sum(notes_out, aid)` for every unmapped `aid`.
   - **`pool5_cell_port_delta_conservation`:** proves simultaneously:
     1. Exact per-asset port conservation (`sum(notes_in) + cell_delta = sum(notes_out)`),
     2. Exact zero-inflation global value invariance (`poolSupply' a + cellBal s' a = poolSupply a + cellBal s a`),
     3. `Bushel` `MixedJoint.Commits` + invariant preservation `B.Inv p s'` + ledger `settle_conserves`,
     4. Multi-turn inductive zero-inflation across arbitrary sequences of receive/mutate/payout turns
        (`pool5_cell_port_seq_zero_inflation`).
4. **Negative `#tooth` Refuters:**
   - `tooth_pool5_cell_inflation_rejected`: `+1` change inflation strictly refused.
   - `tooth_pool5_cell_cross_asset_laundering_rejected`: cross-asset swap without balancing cell delta strictly refused.
   - `tooth_pool5_cell_nonstandard_appTag_rejected`: non-zero `appTag` note strictly refused.
   - `tooth_pool5_cell_unmapped_shadow_mint_rejected`: minting on an unmapped 32-byte `assetId` strictly refused.
   - `tooth_pool5_cell_wrong_bus48_payload_collision`: mismatched `DRGLINK/BUS/v1` payload yields a concrete `Sponge64` collision. -/

namespace PanZk.Bushel.Pool5CellBridge

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Authmesh.PoolSpend (TraceCollision)
open PanZk.Authmesh.Pool5Spend
  (note5Tag nf5Tag pkPrf5 ownerRoot5 note5Words note5Commit note5Nullifier
   pool5Note_msg_bytes pool5Nullifier_msg_bytes pool5_distinct_note_openings_collision
   QuadMemberAt pool5Root)

set_option autoImplicit false

/-! ## 1. 48-Byte `DRGLINK/BUS/v1` Sponge & Collision-or-Binding -/

/-- 256-bit (4-word) digest/payload/salt matching `panzk_zkvm::[u64; 4]`. -/
abbrev Hash256 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- 512-bit (8-word) single-block `TurboShake12` input matching `panzk_zkvm::ts12`. -/
abbrev Block64 :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- 384-bit (`48`-byte) `DRGLINK/BUS/v1` digest matching `dsig_binfield::BinDigest`. -/
structure Digest48 where
  lo : Hash256
  w4 : BitVec 64
  w5 : BitVec 64
  deriving DecidableEq, Repr

/-- Abstract 64-byte -> 32-byte sponge (`TurboShake12` in Rust `panzk_zkvm::ts12`). -/
abbrev Sponge64 := Block64 → Hash256

/-- Explicit concrete collision of `H : Sponge64` restricted to a finite query list `qs`. -/
def SpongeCollisionIn (H : Sponge64) (qs : List Block64) : Prop :=
  ∃ b₁ ∈ qs, ∃ b₂ ∈ qs, b₁ ≠ b₂ ∧ H b₁ = H b₂

/-- Canonical `DRGLINK/BUS/v1` first domain word (`"DRGLINK/"` LE). -/
def domDrgLinkA : BitVec 64 := 0x2F4B4E494C475244#64

/-- Canonical `DRGLINK/BUS/v1` second domain word (`"BUS/v1\0\0"` LE). -/
def domDrgLinkB : BitVec 64 := 0x000031762F535542#64

/-- Canonical `DRGLINK/BUS/v1` schema ID for `Pool5CellValuePort` (`"P5CELL\x00\x01"`). -/
def schemaPool5CellPortV1 : BitVec 64 := 0x503543454C4C0001#64

/-- Exact 48-byte (`Digest48`) salted `DRGLINK/BUS/v1` commitment matching
`panzk_zkvm::drglink_bus_commit48` word-for-word. -/
def drglinkBusCommit48 (H : Sponge64) (schema : BitVec 64)
    (payload salt : Hash256) : Digest48 :=
  let sh := H (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let lo := H (sh.1, sh.2.1, sh.2.2.1, sh.2.2.2, payload.1, payload.2.1, payload.2.2.1, payload.2.2.2)
  let hi := H (domDrgLinkA ^^^ 1#64, schema,
    payload.1 ^^^ salt.1, payload.2.1 ^^^ salt.2.1,
    payload.2.2.1 ^^^ salt.2.2.1, payload.2.2.2 ^^^ salt.2.2.2,
    lo.1, lo.2.1)
  { lo := lo, w4 := hi.1, w5 := hi.2.1 }

/-- All 3 `Block64` queries evaluated by `drglinkBusCommit48`. -/
def drglinkBusCommit48Blocks (H : Sponge64) (schema : BitVec 64)
    (payload salt : Hash256) : List Block64 :=
  let b1 : Block64 :=
    (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let sh := H b1
  let b2 : Block64 :=
    (sh.1, sh.2.1, sh.2.2.1, sh.2.2.2, payload.1, payload.2.1, payload.2.2.1, payload.2.2.2)
  let lo := H b2
  let b3 : Block64 :=
    (domDrgLinkA ^^^ 1#64, schema,
      payload.1 ^^^ salt.1, payload.2.1 ^^^ salt.2.1,
      payload.2.2.1 ^^^ salt.2.2.1, payload.2.2.2 ^^^ salt.2.2.2,
      lo.1, lo.2.1)
  [b1, b2, b3]

/-- **48-Byte `DRGLINK/BUS/v1` Full Binding or Concrete Sponge Collision:**
If two bus-port witnesses produce the identical 48-byte `commit48`, then either their
`(schema, payload, salt)` tuples are identical bit-for-bit, OR the 6 queried sponge blocks
contain an explicit collision of `H`. Zero hash-injectivity axioms! -/
theorem drglinkBusCommit48_binding_or_collision (H : Sponge64)
    (schema₁ schema₂ : BitVec 64) (p₁ s₁ p₂ s₂ : Hash256)
    (hEq : drglinkBusCommit48 H schema₁ p₁ s₁ = drglinkBusCommit48 H schema₂ p₂ s₂) :
    (schema₁ = schema₂ ∧ p₁ = p₂ ∧ s₁ = s₂) ∨
      SpongeCollisionIn H
        (drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂) := by
  let b1₁ : Block64 :=
    (domDrgLinkA, domDrgLinkB, schema₁, s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2, 6#64)
  let b1₂ : Block64 :=
    (domDrgLinkA, domDrgLinkB, schema₂, s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, 6#64)
  let sh₁ := H b1₁
  let sh₂ := H b1₂
  let b2₁ : Block64 :=
    (sh₁.1, sh₁.2.1, sh₁.2.2.1, sh₁.2.2.2, p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2)
  let b2₂ : Block64 :=
    (sh₂.1, sh₂.2.1, sh₂.2.2.1, sh₂.2.2.2, p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2)
  have hLoEq : H b2₁ = H b2₂ := congrArg Digest48.lo hEq
  have hb1₁Mem : b1₁ ∈ drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂ := by
    simp [drglinkBusCommit48Blocks, b1₁]
  have hb1₂Mem : b1₂ ∈ drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂ := by
    simp [drglinkBusCommit48Blocks, b1₂]
  have hb2₁Mem : b2₁ ∈ drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂ := by
    simp [drglinkBusCommit48Blocks, b2₁, sh₁, b1₁]
  have hb2₂Mem : b2₂ ∈ drglinkBusCommit48Blocks H schema₁ p₁ s₁ ++ drglinkBusCommit48Blocks H schema₂ p₂ s₂ := by
    simp [drglinkBusCommit48Blocks, b2₂, sh₂, b1₂]
  by_cases hB2 : b2₁ = b2₂
  · have hShEq : sh₁ = sh₂ := by
      rcases sh₁ with ⟨a0, a1, a2, a3⟩
      rcases sh₂ with ⟨c0, c1, c2, c3⟩
      simp only [b2₁, b2₂, Prod.mk.injEq] at hB2
      exact Prod.ext hB2.1 (Prod.ext hB2.2.1 (Prod.ext hB2.2.2.1 hB2.2.2.2.1))
    have hPEq : p₁ = p₂ := by
      rcases p₁ with ⟨x0, x1, x2, x3⟩
      rcases p₂ with ⟨y0, y1, y2, y3⟩
      simp only [b2₁, b2₂, Prod.mk.injEq] at hB2
      exact Prod.ext hB2.2.2.2.2.1
        (Prod.ext hB2.2.2.2.2.2.1
          (Prod.ext hB2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2))
    by_cases hB1 : b1₁ = b1₂
    · have hScEq : schema₁ = schema₂ := by
        simp only [b1₁, b1₂, Prod.mk.injEq] at hB1
        exact hB1.2.2.1
      have hSEq : s₁ = s₂ := by
        rcases s₁ with ⟨x0, x1, x2, x3⟩
        rcases s₂ with ⟨y0, y1, y2, y3⟩
        simp only [b1₁, b1₂, Prod.mk.injEq] at hB1
        exact Prod.ext hB1.2.2.2.1
          (Prod.ext hB1.2.2.2.2.1
            (Prod.ext hB1.2.2.2.2.2.1 hB1.2.2.2.2.2.2.1))
      exact Or.inl ⟨hScEq, hPEq, hSEq⟩
    · exact Or.inr ⟨b1₁, hb1₁Mem, b1₂, hb1₂Mem, hB1, hShEq⟩
  · exact Or.inr ⟨b2₁, hb2₁Mem, b2₂, hb2₂Mem, hB2, hLoEq⟩

/-! ## 2. Exact `135 B` `DRGPOOL5` Notes & Injective `AssetBridge` -/

/-- Exact `135-Byte` single-block `DRGPOOL5` multi-asset shielded note (`DrgPool5Note`),
matching `dreggference_wire::pool5::DrgPool5Note` and `PanZk.Authmesh.Pool5Spend.note5Commit`. -/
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

/-- Every well-formed `Pool5Note` has a preimage of **exactly `135` bytes** (`1` rate block). -/
theorem preimageBytes_eq_135 (n : Pool5Note) (hwf : n.WF) :
    note5Tag.length + 8 * (note5Words n.assetId n.amount n.ownerRoot n.appTag n.salt).length = 135 :=
  pool5Note_msg_bytes n.assetId n.ownerRoot n.appTag n.salt n.amount hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2

/-- **Note-Commitment Binding:** two distinct well-formed `Pool5Note`s with the same `DRGPN5`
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

namespace Pool5CellValuePort

/-- **Per-Asset Conservation Predicate (`sum(notes_in) + cell_delta = sum(notes_out)`):**
1. For every `Bushel` `AssetId` `a`:
   `(sum(notes_in, a) : Int) + DeltaVec.net cellDeltas a = (sum(notes_out, a) : Int)` (over exact
   integers `Int` — zero 64-bit wraparound inflation!).
2. For every 32-byte `DRGPOOL5` asset `aid` outside the image of `bridge.toPool5`:
   `rawAssetSum notesIn aid = rawAssetSum notesOut aid` (no unmapped shadow-asset minting!). -/
def PortConserves (bridge : AssetBridge) (p : Pool5CellValuePort) : Prop :=
  (∀ a : AssetId,
    (assetNotesSum bridge p.notesIn a : Int) + DeltaVec.net p.cellDeltas a =
      (assetNotesSum bridge p.notesOut a : Int)) ∧
  (∀ aid : List (BitVec 64), (∀ a : AssetId, bridge.toPool5 a ≠ aid) →
    rawAssetSum p.notesIn aid = rawAssetSum p.notesOut aid)

/-- Full structural & cryptographic validity of a `Pool5CellValuePort`:
- Exact per-asset conservation (`PortConserves`),
- Every input and output note is well-formed (`135 B` preimage) and standard (`appTag = [0; 4]`),
- One distinct non-zero 32-byte nullifier per consumed input note (`inNullifiers.Nodup`),
- `busSchema = schemaPool5CellPortV1` and `busCommit48 = drglinkBusCommit48 H busSchema payload salt`. -/
def Valid (bridge : AssetBridge) (H : Sponge64)
    (payloadOf : Pool5CellValuePort → Hash256) (salt : Hash256)
    (p : Pool5CellValuePort) : Prop :=
  p.PortConserves bridge ∧
  (∀ n ∈ p.notesIn, n.WF ∧ n.isStandard = true) ∧
  (∀ n ∈ p.notesOut, n.WF ∧ n.isStandard = true) ∧
  p.inNullifiers.length = p.notesIn.length ∧
  p.inNullifiers.Nodup ∧
  (∀ nf ∈ p.inNullifiers, nf.length = 4 ∧ nf ≠ List.replicate 4 0#64) ∧
  p.busSchema = schemaPool5CellPortV1 ∧
  p.busCommit48 = drglinkBusCommit48 H p.busSchema (payloadOf p) salt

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
`true`, the universal `PortConserves bridge p` property holds for EVERY `AssetId` and EVERY
32-byte `DRGPOOL5` `asset_id`! -/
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

/-- **Port Balance Equivalence (`pool5_port_balanced_iff_conserves`):**
Whenever `poolDeltas` encodes `sum(notes_in) - sum(notes_out)` per asset, the `MixedJoint` delta
vector `port.cellDeltas ++ poolDeltas` is `Balanced` **if and only if**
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

/-- **Main Conservation Theorem (`pool5_cell_port_delta_conservation`):**
For any stateful `BushelSpec` `B` with state commitment `HState`, faithful `Umem` balance
accounting `CellBalanceAccounting B cellBal`, injective `AssetBridge` `bridge`, and valid
`DRGLINK/BUS/v1`-linked `Pool5CellValuePort` `port` whose cell leg opens an accepted transition
`B.step c params s op = .accepted (s', port.cellDeltas)` from an invariant-holding state `s`
against shielded pool supply `poolSupply` covering `notesIn`:
1. **Exact Per-Asset Port Equation:**
   `∀ a, (sum(notes_in, a) : Int) + DeltaVec.net port.cellDeltas a = (sum(notes_out, a) : Int)`
   and zero unmapped-asset inflation;
2. **Exact Zero-Inflation Global Value Invariance:**
   `∀ a, nextPool5Supply bridge poolSupply port a + cellBal s' a = poolSupply a + cellBal s a`;
3. **Invariant Preservation & `MixedJoint` Ledger Conservation:**
   `B.Inv params s'`, AND for any `poolDeltas` encoding the `DRGPOOL5` port flow, the 2-leg
   `MixedJoint` `[cellLeg, poolLeg]` commits (`MixedJoint.Commits`) and conserves every asset
   across all ledger holdings (`total (settle h es) a n = total h a n`);
4. **Exact `135 B` Preimage Length:**
   every input and output `DrgPool5Note` has exact `135 B` single-block preimage length. -/
theorem pool5_cell_port_delta_conservation
    (B : BushelSpec) (HState : B.State → Digest50)
    (cellBal : B.State → AssetId → Nat)
    (hAcct : CellBalanceAccounting B cellBal)
    (bridge : AssetBridge) (HBus : Sponge64)
    (payloadOf : Pool5CellValuePort → Hash256) (busSalt : Hash256)
    (params : B.Params) (c : AuthCtx) (s : B.State) (op : B.Op)
    (hInv : B.Inv params s)
    (port : Pool5CellValuePort)
    (hValid : port.Valid bridge HBus payloadOf busSalt)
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
        let j : MixedJoint :=
          [ { owner := cellOwner, vk := vkCell, body := .priv port.toCellPrivLeg },
            { owner := poolOwner, vk := vkPool,
              body := .priv (Pool5CellValuePort.toPoolPrivLeg poolBefore poolAfter poolDeltas) } ]
        MixedJoint.Commits j ∧
        ∀ (n : Nat), cellOwner < n → poolOwner < n → ∀ (h : Holdings) (a : AssetId),
          ∃ es, MixedJoint.entries? j = some es ∧ total (settle h es) a n = total h a n) ∧
      (∀ n ∈ port.notesIn ++ port.notesOut,
        note5Tag.length + 8 * (note5Words n.assetId n.amount n.ownerRoot n.appTag n.salt).length = 135) := by
  obtain ⟨s', hStep, hPost, hInv'⟩ := privLeg_inv B HState params port.toCellPrivLeg c s op hOpen hInv
  rcases hValid with ⟨hCons, hInWf, hOutWf, _, _, _, _, _⟩
  refine ⟨s', hStep, hPost, hInv', hCons, ?_, ?_, ?_⟩
  · -- Exact global zero-inflation value conservation over `Nat`:
    intro a
    have hPortA :
        (assetNotesSum bridge port.notesIn a : Int) + DeltaVec.net port.cellDeltas a =
          (assetNotesSum bridge port.notesOut a : Int) := hCons.1 a
    have hCellA :
        (cellBal s' a : Int) = (cellBal s a : Int) - DeltaVec.net port.cellDeltas a :=
      hAcct c params s op s' port.cellDeltas hStep a
    have hSolvA : assetNotesSum bridge port.notesIn a ≤ poolSupply a := hSolvent a
    unfold nextPool5Supply
    omega
  · -- `MixedJoint` commitment and ledger settlement conservation:
    intro cellOwner poolOwner vkCell vkPool poolBefore poolAfter poolDeltas hEnc
    let j : MixedJoint :=
      [ { owner := cellOwner, vk := vkCell, body := .priv port.toCellPrivLeg },
        { owner := poolOwner, vk := vkPool,
          body := .priv (Pool5CellValuePort.toPoolPrivLeg poolBefore poolAfter poolDeltas) } ]
    have hBal : Balanced (port.cellDeltas ++ poolDeltas) :=
      (pool5_port_balanced_iff_conserves bridge port poolDeltas hEnc).mpr hCons.1
    have hDeltas : MixedJoint.deltas? j = some (port.cellDeltas ++ poolDeltas) := by
      simp [j, MixedJoint.deltas?, LegBody.deltas?, Pool5CellValuePort.toCellPrivLeg,
        Pool5CellValuePort.toPoolPrivLeg]
    have hComm : MixedJoint.Commits j := ⟨port.cellDeltas ++ poolDeltas, hDeltas, hBal⟩
    refine ⟨hComm, fun n hCO hPO h a => ?_⟩
    apply MixedJoint.commit_conserves j n _ hComm h a
    intro l hl
    simp only [j, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hCO
    · exact hPO
  · -- Every consumed and minted `DrgPool5Note` fits in exactly `135 B`:
    intro n hn
    rcases List.mem_append.mp hn with hIn | hOut
    · exact Pool5Note.preimageBytes_eq_135 n (hInWf n hIn).1
    · exact Pool5Note.preimageBytes_eq_135 n (hOutWf n hOut).1

/-- One verified turn in a multi-turn unified `DRGPOOL5` ↔ `Bushel`/`Cell` execution trace. -/
def Pool5CellTurn (B : BushelSpec) (HState : B.State → Digest50)
    (bridge : AssetBridge) (HBus : Sponge64)
    (payloadOf : Pool5CellValuePort → Hash256) (params : B.Params)
    (sBefore sAfter : B.State) (supplyBefore supplyAfter : Pool5Supply) : Prop :=
  ∃ (c : AuthCtx) (op : B.Op) (busSalt : Hash256) (port : Pool5CellValuePort),
    port.Valid bridge HBus payloadOf busSalt ∧
    B.step c params sBefore op = .accepted (sAfter, port.cellDeltas) ∧
    HState sBefore = port.preStateCommit ∧
    HState sAfter = port.postStateCommit ∧
    (∀ a, assetNotesSum bridge port.notesIn a ≤ supplyBefore a) ∧
    supplyAfter = nextPool5Supply bridge supplyBefore port

/-- Multi-turn reflexive-transitive closure of verified `Pool5CellTurn` transitions
(e.g., shielded deposit into `Umem` -> stateful cell mutation -> shielded payout + change). -/
inductive Pool5CellTrace (B : BushelSpec) (HState : B.State → Digest50)
    (bridge : AssetBridge) (HBus : Sponge64)
    (payloadOf : Pool5CellValuePort → Hash256) (params : B.Params) :
    B.State → Pool5Supply → B.State → Pool5Supply → Prop where
  | refl (s : B.State) (sup : Pool5Supply) :
      Pool5CellTrace B HState bridge HBus payloadOf params s sup s sup
  | step {s₀ s₁ s₂ : B.State} {sup₀ sup₁ sup₂ : Pool5Supply} :
      Pool5CellTurn B HState bridge HBus payloadOf params s₀ s₁ sup₀ sup₁ →
      Pool5CellTrace B HState bridge HBus payloadOf params s₁ sup₁ s₂ sup₂ →
      Pool5CellTrace B HState bridge HBus payloadOf params s₀ sup₀ s₂ sup₂

/-- **Inductive Multi-Turn Zero-Inflation Theorem (`pool5_cell_port_seq_zero_inflation`):**
Across ANY finite sequence of verified `Pool5CellValuePort` transitions, the cell invariant holds
at the final state AND total value (`poolSupply a + cellBal s a`) is strictly invariant for every
asset `a : AssetId` — zero inflation across deposits, `Umem` mutations, payouts, and change notes! -/
theorem pool5_cell_port_seq_zero_inflation
    (B : BushelSpec) (HState : B.State → Digest50)
    (cellBal : B.State → AssetId → Nat)
    (hAcct : CellBalanceAccounting B cellBal)
    (bridge : AssetBridge) (HBus : Sponge64)
    (payloadOf : Pool5CellValuePort → Hash256)
    (params : B.Params)
    {s₀ sₙ : B.State} {sup₀ supₙ : Pool5Supply}
    (hInv₀ : B.Inv params s₀)
    (hTrace : Pool5CellTrace B HState bridge HBus payloadOf params s₀ sup₀ sₙ supₙ) :
    B.Inv params sₙ ∧ ∀ a : AssetId, supₙ a + cellBal sₙ a = sup₀ a + cellBal s₀ a := by
  induction hTrace with
  | refl s sup =>
    exact ⟨hInv₀, fun _ => rfl⟩
  | @step s₀ s₁ s₂ sup₀ sup₁ sup₂ hTurn _ ih =>
    obtain ⟨c, op, busSalt, port, hValid, hStep, _, _, hSolvent, hSupply⟩ := hTurn
    have hInv₁ : B.Inv params s₁ :=
      B.inv_step c params s₀ op s₁ port.cellDeltas hInv₀ hStep
    have hCons₁ : ∀ a, sup₁ a + cellBal s₁ a = sup₀ a + cellBal s₀ a := by
      intro a
      rw [hSupply]
      have hPortA := hValid.1.1 a
      have hCellA := hAcct c params s₀ op s₁ port.cellDeltas hStep a
      have hSolvA := hSolvent a
      unfold nextPool5Supply
      omega
    obtain ⟨hInv₂, hCons₂⟩ := ih hInv₁
    exact ⟨hInv₂, fun a => (hCons₂ a).trans (hCons₁ a)⟩

/-- **Spatial Blind-Frame Preservation Across Shielded Value Turns:**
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

/-- **Negative Tooth 1 (`tooth_pool5_cell_inflation_rejected`):**
A cell receiving a `1,000` shielded `DRGPOOL5` note, absorbing `600` into its `Umem` balance
(`cell_delta = -600`), and attempting to mint `401` change (`+1` atomic unit inflation!) is
strictly refused by BOTH `PortConserves` and the executable checker `conservesForListB`. -/
#tooth tooth_pool5_cell_inflation_rejected :
    let asset : AssetId := 1#64
    let aid := testBridge.toPool5 asset
    let port : Pool5CellValuePort := {
      cellId := (10#64, 1#64)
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

/-- **Negative Tooth 2 (`tooth_pool5_cell_cross_asset_laundering_rejected`):**
Consuming a `1,000` shielded note of `Asset 1` and minting a `1,000` shielded note of `Asset 2`
with zero cell deltas (`cellDeltas = []`) is strictly rejected — assets can never cross-credit. -/
#tooth tooth_pool5_cell_cross_asset_laundering_rejected :
    let a1 : AssetId := 1#64
    let a2 : AssetId := 2#64
    let port : Pool5CellValuePort := {
      cellId := (10#64, 1#64)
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

/-- **Negative Tooth 3 (`tooth_pool5_cell_nonstandard_appTag_rejected`):**
A typed `DRGPOOL5` note (`appTag ≠ [0, 0, 0, 0]`, e.g. a `ShieldedCoReceipt` or `PayWord` note)
cannot pass `Pool5Note.isStandard` to bypass its typed circuit through a standard value port. -/
#tooth tooth_pool5_cell_nonstandard_appTag_rejected :
    let typedNote := mkTestNote (testBridge.toPool5 1#64) 500#64 [1#64, 0#64, 0#64, 0#64]
    typedNote.isStandard = false := by
  decide

/-- **Negative Tooth 4 (`tooth_pool5_cell_unmapped_shadow_mint_rejected`):**
Minting a `500` note on an unmapped 32-byte `assetId` (outside `testBridge.toPool5`'s image) with
empty `cellDeltas` is strictly rejected by `PortConserves` and `conservesForListB`. -/
#tooth tooth_pool5_cell_unmapped_shadow_mint_rejected :
    let shadowAid : List (BitVec 64) := [1#64, 0xDEAD0000#64, 0#64, 0#64]
    let port : Pool5CellValuePort := {
      cellId := (10#64, 1#64)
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

/-- **Negative Tooth 5 (`tooth_pool5_cell_wrong_bus48_payload_collision`):**
If a forged `Pool5CellValuePort` payload `p₂ ≠ p₁` claims the identical 48-byte `DRGLINK/BUS/v1`
commitment `commit48`, it constructively exhibits a concrete `Sponge64` collision! -/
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

end PanZk.Bushel.Pool5CellBridge

#assert_std_axioms
  PanZk.Bushel.Pool5CellBridge.drglinkBusCommit48_binding_or_collision
  PanZk.Bushel.Pool5CellBridge.Pool5Note.wfB_iff
  PanZk.Bushel.Pool5CellBridge.Pool5Note.preimageBytes_eq_135
  PanZk.Bushel.Pool5CellBridge.Pool5Note.distinct_openings_collision
  PanZk.Bushel.Pool5CellBridge.rawAssetSum_append
  PanZk.Bushel.Pool5CellBridge.rawAssetSum_eq_zero_of_not_mem
  PanZk.Bushel.Pool5CellBridge.Pool5CellValuePort.conservesForListB_sound
  PanZk.Bushel.Pool5CellBridge.pool5_port_balanced_iff_conserves
  PanZk.Bushel.Pool5CellBridge.pool5_cell_port_delta_conservation
  PanZk.Bushel.Pool5CellBridge.pool5_cell_port_seq_zero_inflation
  PanZk.Bushel.Pool5CellBridge.pool5_cell_port_blind_frame_root_invariant
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_inflation_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_cross_asset_laundering_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_nonstandard_appTag_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_unmapped_shadow_mint_rejected
  PanZk.Bushel.Pool5CellBridge.tooth_pool5_cell_wrong_bus48_payload_collision
