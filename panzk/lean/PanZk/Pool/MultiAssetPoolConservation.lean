-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.NoteLedger
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Pool.FrozenEscape
import PanZk.Pool.GlobalNullifiers
import PanZk.Bushel.Spec
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Unified Multi-Asset Shielded Pool (MASP) Port Conservation & Stateless Validator Bridge

Lifts the `DRGPOOL5` shielded account model from a single pinned non-native asset (`[native, tok]`)
to a **Unified Multi-Asset Shielded Pool (MASP)** holding SOL (`0`), bridged SPL / Token-2022
assets (`L1_CLASS = 0x351D`), bridged ERC-20 assets (`ERC20_CLASS = 0x4552`), and `DRGRIGHT/v1`
sub-assets (`bit 63 = 1`) inside **one shared commitment tree & `GlobalNullifiers` anonymity set**,
with full 4-word (`32`-byte) conservation, real `SwapClear` + `Pool5Spend` composition, real
proof-backed frozen escapes (`pool5SpendCircuit` and `FrozenEscape.noteCircuit`), and an
$O(1)$-RAM stateless `GlobalNullifiers.VState` validator.

## Main Theorems

* **Domain-separated external asset classes (`externalAsset_injective`):**
  The encoding of the 4 asset classes (`Native = 0`, `BridgedSolana` top-16 `0x351D`,
  `BridgedErc20` top-16 `0x4552`, `DrgRight` bit-63 `1`) into `AssetId` is injective. That two
  mints or two ERC-20 contracts get different 48-bit identifiers is not stated here.
* **Full 4-word (`32`-byte) canonical boundary (`noteAsset_injective`, `assetOfNote_noteAsset`):**
  Every MASP conservation theorem quantifies over ALL 4-word `w : List Word` (both canonical
  `noteAsset a` and noncanonical `w`); `masp_every_asset_solvent_and_noncanonical_zero` keeps the
  port and the live total of every noncanonical `w` at zero from a start where the port is zero,
  and `tooth_noncanonical_note_exit_refused` refuses its exit by canonical `Op::Pay`/`Op::Exit`.
* **Multi-asset `Op::Shield` (`shield_is_masp_act`):** arbitrary mix of canonical assets in one tx
  balances its `DeltaVec` across ALL 4-word `w`.
* **Private `Op::Renew` (`transfer_is_masp_act`) & multi-asset `Op::Pay`/`Op::Exit` (`pay_is_masp_act`):**
  consumed directly from `(pool5SpendCircuit d).Sat`, proving exact `DeltaVec` conservation and
  cross-asset isolation (`∀ b ≠ asset, act.moved (noteAsset b) = 0`).
* **Real composed arbitrary-pair MASP swap (`masp_swap_is_act`):** consumes REAL per-intent
  `(pool5SpendCircuit d).Sat` AND REAL `(clearCircuit n).Sat` on `maspPair a b` for **any distinct
  `a ≠ b : AssetId`** (not restricted to `native`), producing a verified `MaspLeg` (`Act` +
  `DeltaVec`) with `Act.Even` over ALL 4-word `w` and zero rest outside `{noteAsset a, noteAsset b}`.
* **Full-width multi-asset port conservation (`masp_multi_asset_port_conservation`,
  `masp_every_asset_solvent_and_noncanonical_zero`):** over any finite trace of mixed MASP legs, either a `Break`
  occurred or EVERY 4-word asset `w` satisfies exact port-surplus conservation (and every canonical
  `AssetId` remains 100% solvent with zero cross-asset inflation).
* **Proof-backed frozen-vault multi-asset escape (`frozen_masp_escape_conserves_from_proofs`):**
  consumes REAL `(pool5SpendCircuit d).Sat` (`NoteOut::open_masp` / `DRGRIGHT` burn) AND REAL
  `(FrozenEscape.noteCircuit d).Sat` (`EscapeBridged` `escape_token_note`) — NO assumed value or
  asset equalities — proving per-asset conservation across ALL 4-word `w`.
* **Stateless $O(1)$-RAM validator (`masp_stateless_batch_sound`, `masp_stateless_batch_complete`):**
  `GlobalNullifiers.stepBatch_sound_or_collision` with the distinctness of the history, and
  `stepBatch_complete`, as they are; the statements name no asset.
* **Non-vacuity refusal teeth (`#tooth`):**
  - `tooth_dummy_a_real_b_spend_refused` (real input `assetB` + dummy cannot exit `assetA`);
  - `tooth_noncanonical_note_exit_refused` (noncanonical note cannot satisfy canonical `payWords`);
  - `tooth_frozen_cross_asset_replay_refused` (nullifier spent on `assetA` frozen exit cannot replay on `assetB`);
  - `tooth_masp_unbalanced_shield_refused` & `tooth_masp_double_spend_refused`.
-/

namespace PanZk.Pool.MultiAssetPoolConservation

open PanZk.Bushel (AssetId AssetDelta DeltaVec)
open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend
  (pool5SpendCircuit pool5SpendCircuit_sat_implies_valid ValidInput5 ValidOutput5
   note5Tag pk5Tag own5Tag pkPrf5 ownerRoot5)
open PanZk.Pool.PoolSpend (emptyLeaf hash32Lo)
open PanZk.Pool.SwapClear
  (Intent Pair Rate Border Slot Lot LotOk BackOk ClearOk Each gave got publics
   clearCircuit clearCircuit_sound termsTag none4)
open PanZk.Pool.FrozenEscape (noteCircuit notePublics noteCircuit_sound)
open PanZk.Pool.GlobalNullifiers
  (VState GState InsertWitness Inv FreeHash freeHash_no_collision
   genesisState genesisG stepBatch stepBatch_sound_or_collision stepBatch_complete)
open PanZk.Zkvm.SortedGapNft (GapLeaf MerkleCollision)

set_option autoImplicit false

/-! ## 1. Pairwise-Disjoint External Asset Classes & Canonical 4-Word Embedding -/

/-- Class prefix for bridged Solana SPL / Token-2022 assets (`step::encoding::L1_CLASS`). -/
def l1Class : BitVec 16 := 0x351D#16

/-- Class prefix for bridged EVM / ERC-20 assets (`shielded_note::ERC20_CLASS`). -/
def erc20Class : BitVec 16 := 0x4552#16

/-- The four externally distinct asset classes supported in a Unified MASP. -/
inductive ExternalAsset where
  | native
  | bridgedSolana (id48 : BitVec 48)
  | bridgedErc20 (id48 : BitVec 48)
  | drgRight (id63 : BitVec 63)
  deriving DecidableEq, Repr

/-- Encode an external asset into its domain-separated 64-bit `AssetId`:
- `native` → `0`
- `bridgedSolana lo` → `0x351D * 2^48 + lo` (`(L1_CLASS << 48) | lo`, top 16 bits = `0x351D`)
- `bridgedErc20 lo` → `0x4552 * 2^48 + lo` (`(ERC20_CLASS << 48) | lo`, top 16 bits = `0x4552`)
- `drgRight lo` → `2^63 + lo` (`(1 << 63) | lo`, bit 63 = `1`). -/
def ExternalAsset.encode : ExternalAsset → AssetId
  | .native => 0#64
  | .bridgedSolana lo => BitVec.ofNat 64 (0x351D * 2 ^ 48 + lo.toNat)
  | .bridgedErc20 lo => BitVec.ofNat 64 (0x4552 * 2 ^ 48 + lo.toNat)
  | .drgRight lo => BitVec.ofNat 64 (2 ^ 63 + lo.toNat)

private theorem externalAsset_encode_toNat : ∀ e : ExternalAsset,
    e.encode.toNat = match e with
      | .native => 0
      | .bridgedSolana lo => 0x351D * 2 ^ 48 + lo.toNat
      | .bridgedErc20 lo => 0x4552 * 2 ^ 48 + lo.toNat
      | .drgRight lo => 2 ^ 63 + lo.toNat
  | .native => rfl
  | .bridgedSolana lo => by
    have hlt := lo.isLt
    simp only [ExternalAsset.encode, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  | .bridgedErc20 lo => by
    have hlt := lo.isLt
    simp only [ExternalAsset.encode, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  | .drgRight lo => by
    have hlt := lo.isLt
    simp only [ExternalAsset.encode, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- **Unconditional domain separation across all four external asset classes.**
Native SOL (`0`), bridged SPL/Token-2022 (`0x351D`), bridged ERC-20 (`0x4552`), and `DRGRIGHT/v1`
(`bit 63 = 1`) occupy pairwise disjoint regions of `AssetId`, and encoding is injective on every class. -/
theorem externalAsset_injective {e₁ e₂ : ExternalAsset} (h : e₁.encode = e₂.encode) : e₁ = e₂ := by
  have hnat := congrArg BitVec.toNat h
  cases e₁ with
  | native =>
    cases e₂ with
    | native => rfl
    | bridgedSolana lo =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo.isLt; omega
    | bridgedErc20 lo =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo.isLt; omega
    | drgRight lo =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo.isLt; omega
  | bridgedSolana lo₁ =>
    have h1 := lo₁.isLt
    cases e₂ with
    | native =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; omega
    | bridgedSolana lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have h2 := lo₂.isLt
      exact congrArg ExternalAsset.bridgedSolana (BitVec.eq_of_toNat_eq (by omega))
    | bridgedErc20 lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo₂.isLt; omega
    | drgRight lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo₂.isLt; omega
  | bridgedErc20 lo₁ =>
    have h1 := lo₁.isLt
    cases e₂ with
    | native =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; omega
    | bridgedSolana lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo₂.isLt; omega
    | bridgedErc20 lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have h2 := lo₂.isLt
      exact congrArg ExternalAsset.bridgedErc20 (BitVec.eq_of_toNat_eq (by omega))
    | drgRight lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo₂.isLt; omega
  | drgRight lo₁ =>
    have h1 := lo₁.isLt
    cases e₂ with
    | native =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; omega
    | bridgedSolana lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo₂.isLt; omega
    | bridgedErc20 lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have := lo₂.isLt; omega
    | drgRight lo₂ =>
      rw [externalAsset_encode_toNat, externalAsset_encode_toNat] at hnat
      dsimp only at hnat; have h2 := lo₂.isLt
      exact congrArg ExternalAsset.drgRight (BitVec.eq_of_toNat_eq (by omega))

/-- Canonical 4-word (`32`-byte) note asset identifier for any ledger `AssetId`. -/
def noteAsset (a : AssetId) : List Word := [a, 0#64, 0#64, 0#64]

@[simp] theorem noteAsset_length (a : AssetId) : (noteAsset a).length = 4 := rfl

/-- Injective: distinct ledger assets never alias inside `DRGPOOL5` notes. -/
theorem noteAsset_injective {a b : AssetId} (h : noteAsset a = noteAsset b) : a = b :=
  (List.cons.inj h).1

/-- Composed injectivity from `ExternalAsset` directly into 4-word `DRGPOOL5` note `asset_id`. -/
theorem externalAsset_noteAsset_injective {e₁ e₂ : ExternalAsset}
    (h : noteAsset e₁.encode = noteAsset e₂.encode) : e₁ = e₂ :=
  externalAsset_injective (noteAsset_injective h)

/-- Partial inverse decoding a canonical 4-word note asset back to its `AssetId`. -/
def assetOfNote : List Word → Option AssetId
  | [a, 0#64, 0#64, 0#64] => some a
  | _ => none

@[simp] theorem assetOfNote_noteAsset (a : AssetId) : assetOfNote (noteAsset a) = some a := rfl

theorem noteAsset_of_assetOfNote {w : List Word} {a : AssetId} (h : assetOfNote w = some a) :
    w = noteAsset a := by
  cases w with
  | nil => simp [assetOfNote] at h
  | cons w0 r0 =>
    cases r0 with
    | nil => simp [assetOfNote] at h
    | cons w1 r1 =>
      cases r1 with
      | nil => simp [assetOfNote] at h
      | cons w2 r2 =>
        cases r2 with
        | nil => simp [assetOfNote] at h
        | cons w3 r3 =>
          cases r3 with
          | cons _ _ => simp [assetOfNote] at h
          | nil =>
            by_cases h1 : w1 = 0#64
            · subst h1
              by_cases h2 : w2 = 0#64
              · subst h2
                by_cases h3 : w3 = 0#64
                · subst h3
                  simp only [assetOfNote, Option.some.injEq] at h
                  subst h; rfl
                · simp [assetOfNote, h3] at h
              · simp [assetOfNote, h2] at h
            · simp [assetOfNote, h1] at h

/-- Lift a `DeltaVec` over `AssetId` to a full 4-word note-asset movement function.
Every noncanonical 4-word asset has zero delta movement. -/
def deltaLift (dv : DeltaVec) (w : List Word) : Int :=
  match assetOfNote w with
  | some a => DeltaVec.net dv a
  | none => 0

@[simp] theorem deltaLift_noteAsset (dv : DeltaVec) (a : AssetId) :
    deltaLift dv (noteAsset a) = DeltaVec.net dv a := rfl

theorem deltaLift_noncanonical (dv : DeltaVec) {w : List Word} (h : assetOfNote w = none) :
    deltaLift dv w = 0 := by
  simp [deltaLift, h]

@[simp] theorem deltaLift_nil (w : List Word) : deltaLift [] w = 0 := by
  unfold deltaLift
  cases assetOfNote w <;> rfl

/-- Arbitrary distinct asset pair for a unified MASP swap (NOT restricted to `native`). -/
def maspPair (a b : AssetId) : Pair := ⟨noteAsset a, noteAsset b⟩

theorem maspPair_ne {a b : AssetId} (h : a ≠ b) : (maspPair a b).a ≠ (maspPair a b).b :=
  fun e => h (noteAsset_injective e)

theorem toInt_ofInt_lt {x : Int} (h : x.natAbs < 2 ^ 63) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  omega

theorem toInt_of_lt_half {x : Word} (h : x.toNat < 2 ^ 63) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [show 2 * x.toNat < 2 ^ 64 by omega, ↓reduceIte]

/-! ## 2. Multi-Asset `Op::Shield` -/

/-- A note has a canonical 4-word `AssetId` and fits within signed `i64` range (`< 2^63`). -/
def CanonicalNote (n : Note) : Prop :=
  (∃ a : AssetId, n.asset = noteAsset a) ∧ n.amount.toNat < 2 ^ 63

/-- Per-asset `DeltaVec` emitted by shielding an arbitrary multi-asset batch of canonical notes. -/
def shieldDeltas : List Note → DeltaVec
  | [] => []
  | n :: ns =>
    match assetOfNote n.asset with
    | some a => ⟨a, n.amount⟩ :: shieldDeltas ns
    | none => shieldDeltas ns

theorem shieldDeltas_net (ns : List Note) (hc : ∀ n ∈ ns, CanonicalNote n) (a : AssetId) :
    DeltaVec.net (shieldDeltas ns) a = (total (noteAsset a) ns : Int) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hn := hc n List.mem_cons_self
    have hrest := ih (fun m hm => hc m (List.mem_cons_of_mem _ hm))
    obtain ⟨⟨b, hb⟩, hlt⟩ := hn
    simp only [shieldDeltas, hb, assetOfNote_noteAsset, DeltaVec.net_cons, total, hrest]
    rw [toInt_of_lt_half hlt]
    by_cases hba : b = a
    · subst hba; simp
    · have hne : noteAsset b ≠ noteAsset a := fun e => hba (noteAsset_injective e)
      simp [hba, hne]

theorem total_noncanonical (ns : List Note) (hc : ∀ n ∈ ns, CanonicalNote n) {w : List Word}
    (hnone : assetOfNote w = none) : total w ns = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have ⟨⟨b, hb⟩, _⟩ := hc n List.mem_cons_self
    have hne : n.asset ≠ w := by
      intro e
      rw [← e, hb, assetOfNote_noteAsset] at hnone
      cases hnone
    simp [total, hne, ih (fun m hm => hc m (List.mem_cons_of_mem _ hm))]

def shieldAct {d : Nat} {scope : List Word} (ns : List Note) : Act d scope where
  ins := []
  outs := ns
  moved := deltaLift (shieldDeltas ns)
  rest := fun _ => 0

/-- **Multi-asset `Op::Shield` conserves EVERY 4-word asset `w` (canonical and noncanonical).** -/
theorem shield_is_masp_act {d : Nat} {scope : List Word} {Q : Asked} (ns : List Note)
    (hc : ∀ n ∈ ns, CanonicalNote n) (hq : ∀ n ∈ ns, n.Shaped ∧ Q note5Tag n.block) :
    (shieldAct (d := d) (scope := scope) ns).Even ∧
    (shieldAct (d := d) (scope := scope) ns).Hashed Q := by
  refine ⟨fun w => ?_, ⟨fun _ hx => absurd hx List.not_mem_nil, hq⟩⟩
  simp only [shieldAct, taken]
  cases h : assetOfNote w with
  | some a =>
    obtain rfl := noteAsset_of_assetOfNote h
    rw [deltaLift_noteAsset, shieldDeltas_net ns hc a]
    omega
  | none =>
    rw [deltaLift_noncanonical _ h, total_noncanonical ns hc h]
    omega

/-- The note checks of the MASP branch of `shielded_amm::Op::Shield`.
Rust has fixed-width fields and checks the running sum per decoded asset.
Amounts are unsigned, so testing the final sum against `step::LIMIT` also
bounds every prefix. The enclosing ledger checks the transaction opening. -/
def checkShieldNotes (ns : List Note) : Bool :=
  ns.all fun n =>
    (assetOfNote n.asset).isSome && decide (n.amount.toNat < 2 ^ 62) &&
    decide (n.owner.length = 4) && decide (n.tag = none4) && decide (n.salt.length = 3) &&
    decide (total n.asset ns < 2 ^ 62)

theorem checked_shield_note {ns : List Note} (ok : checkShieldNotes ns = true)
    {n : Note} (mem : n ∈ ns) :
    CanonicalNote n ∧ n.Shaped ∧ n.tag = none4 ∧ total n.asset ns < 2 ^ 62 := by
  have h := List.all_eq_true.mp ok n mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨a, ha⟩, amt⟩, owner⟩, tag⟩, salt⟩, sum⟩ := h
  have e := noteAsset_of_assetOfNote ha
  exact ⟨⟨⟨a, e⟩, by omega⟩, ⟨by rw [e]; rfl, owner, by rw [tag]; rfl, salt⟩, tag, sum⟩

/-- A checked batch balances at every asset. The query set here consists
of exactly the commitment blocks of the notes being added. -/
theorem checked_shield_is_masp_act {d : Nat} {scope : List Word} {ns : List Note}
    (ok : checkShieldNotes ns = true) :
    (shieldAct (d := d) (scope := scope) ns).Even ∧
    (shieldAct (d := d) (scope := scope) ns).Hashed
      (fun tag block => tag = note5Tag ∧ block ∈ ns.map Note.block) :=
  shield_is_masp_act ns (fun _ hn => (checked_shield_note ok hn).1)
    (fun _ hn => ⟨(checked_shield_note ok hn).2.1, rfl, List.mem_map_of_mem hn⟩)

/-- A batch can overflow its asset's limit even though each amount fits. -/
#tooth tooth_shield_asset_sum_refused : ∀ a : AssetId,
    let n : Note := ⟨noteAsset a, BitVec.ofNat 64 (2^61), none4, none4, [0,0,0]⟩
    checkShieldNotes [n] = true ∧ checkShieldNotes [n,n] = false := by
  intro a
  simp [checkShieldNotes, total, none4]

/-! ## 3. Multi-Asset Private Transfer (`Op::Renew`) & Public Debit (`Op::Pay` / `Op::Exit`) -/

/-- Public statement shape of a `DRGPOOL5` spend. -/
structure SpendStmt where
  anchor : List Word
  nf₀ : List Word
  nf₁ : List Word
  out₀ : List Word
  out₁ : List Word
  out₂ : List Word
  untilSlot : Nat := 0

structure SpendStmt.Shaped (x : SpendStmt) : Prop where
  anchor : x.anchor.length = 4
  nf₀ : x.nf₀.length = 4
  nf₁ : x.nf₁.length = 4
  out₀ : x.out₀.length = 4
  out₁ : x.out₁.length = 4
  out₂ : x.out₂.length = 4

/-- Public words for a private `Op::Renew` or swap intent spend (`pubAsset = 0`, `pubOut = 0`). -/
def transferWords (scope binding : List Word) (x : SpendStmt) : List Word :=
  x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂ ++ none4 ++ [0#64] ++ binding

/-- Public words for an `Op::Pay` / `Op::Exit` / frozen exit debiting `out` units of `asset`. -/
def payWords (scope binding : List Word) (x : SpendStmt) (asset : AssetId) (out : Word) :
    List Word :=
  x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂ ++
    noteAsset asset ++ [out] ++ binding

/-- Opening extracted from a satisfied `pool5SpendCircuit` trace. -/
structure SpendOpened (d : Nat) (scope : List Word) where
  txAsset : List Word
  in₀ : Input d scope
  in₁ : Input d scope
  out₀ : Note
  out₁ : Note
  out₂ : Note

structure SpendOpened.Of {d : Nat} {scope : List Word} (x : SpendStmt) (pubOut : Word)
    (o : SpendOpened d scope) : Prop where
  anchors : o.in₀.anchor = x.anchor ∧ o.in₁.anchor = x.anchor
  nfs : o.in₀.nf = x.nf₀ ∧ o.in₁.nf = x.nf₁
  distinctNf : x.nf₀ ≠ x.nf₁
  cms : o.out₀.cm = x.out₀ ∧ o.out₁.cm = x.out₁ ∧ o.out₂.cm = x.out₂
  shaped : o.out₀.Shaped ∧ o.out₁.Shaped ∧ o.out₂.Shaped
  assets : o.in₀.asset = o.txAsset ∧ o.in₁.asset = o.txAsset ∧
           o.out₀.asset = o.txAsset ∧ o.out₁.asset = o.txAsset ∧ o.out₂.asset = o.txAsset
  value : o.in₀.value.toNat + o.in₁.value.toNat =
          o.out₀.amount.toNat + o.out₁.amount.toNat + o.out₂.amount.toNat + pubOut.toNat

structure SpendOpened.Hashed {d : Nat} {scope : List Word} (Q : Asked)
    (o : SpendOpened d scope) : Prop where
  in₀ : o.in₀.Hashed Q
  in₁ : o.in₁.Hashed Q
  out₀ : Q note5Tag o.out₀.block
  out₁ : Q note5Tag o.out₁.block
  out₂ : Q note5Tag o.out₂.block

private def validOutNote {asset cm : List Word} {amt : Word} (v : ValidOutput5 asset cm amt) :
    Note :=
  ⟨asset, amt, v.owner, v.appTag, v.salt⟩

private theorem validOutNote_cm {asset cm : List Word} {amt : Word}
    (v : ValidOutput5 asset cm amt) : (validOutNote v).cm = cm := v.hcm.symm

private theorem validOutNote_shaped {asset cm : List Word} {amt : Word}
    (ha : asset.length = 4) (v : ValidOutput5 asset cm amt) : (validOutNote v).Shaped :=
  ⟨ha, v.howner, v.happ, v.hsalt⟩

private theorem spend_opens_zero {d : Nat} {scope binding : List Word} (hd : 2 * d < 64)
    {x : SpendStmt} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (transferWords scope binding x) w) :
    ∃ o : SpendOpened d scope, o.Of x 0#64 := by
  obtain ⟨txAsset, e₀, e₁, _, _, _, htxLen, ⟨v₀, _⟩, ⟨v₁, _⟩, hvo₀, hvo₁, hvo₂, hbal, _, hne, _⟩ :=
    pool5SpendCircuit_sat_implies_valid d hd x.anchor scope x.nf₀ x.nf₁ x.out₀ x.out₁ x.out₂
      none4 binding 0#64 hx.anchor hs hx.nf₀ hx.nf₁ hx.out₀ hx.out₁ hx.out₂ rfl hb w sat
  obtain ⟨vo₀⟩ := hvo₀; obtain ⟨vo₁⟩ := hvo₁; obtain ⟨vo₂⟩ := hvo₂
  exact ⟨⟨txAsset, ⟨x.anchor, x.nf₀, txAsset, e₀, v₀⟩, ⟨x.anchor, x.nf₁, txAsset, e₁, v₁⟩,
      validOutNote vo₀, validOutNote vo₁, validOutNote vo₂⟩,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hne,
      ⟨validOutNote_cm vo₀, validOutNote_cm vo₁, validOutNote_cm vo₂⟩,
      ⟨validOutNote_shaped htxLen vo₀, validOutNote_shaped htxLen vo₁, validOutNote_shaped htxLen vo₂⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, by simpa [validOutNote] using hbal⟩⟩

/-- **Private MASP transfer (`Op::Renew`, `pubOut = 0`) conserves EVERY 4-word asset with `DeltaVec = []`.** -/
theorem transfer_is_masp_act {d : Nat} {scope binding : List Word} (hd : 2 * d < 64)
    {x : SpendStmt} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (transferWords scope binding x) w) :
    ∃ (o : SpendOpened d scope) (act : Act d scope),
      o.Of x 0#64 ∧
      act.ins = [o.in₀, o.in₁] ∧
      act.outs = [o.out₀, o.out₁, o.out₂] ∧
      act.moved = deltaLift [] ∧
      act.rest = (fun _ => 0) ∧
      act.Even ∧
      ∀ Q : Asked, o.Hashed Q → act.Hashed Q := by
  obtain ⟨o, ho⟩ := spend_opens_zero hd hx hs hb sat
  let act : Act d scope :=
    { ins := [o.in₀, o.in₁]
      outs := [o.out₀, o.out₁, o.out₂]
      moved := deltaLift []
      rest := fun _ => 0 }
  refine ⟨o, act, ho, rfl, rfl, rfl, rfl, fun a => ?_, fun Q hq => ?_⟩
  · obtain ⟨a0, a1, ao0, ao1, ao2⟩ := ho.assets
    have hval := ho.value
    simp only [act, taken, total, deltaLift_nil, a0, a1, ao0, ao1, ao2, BitVec.toNat_zero,
      Nat.add_zero] at hval ⊢
    by_cases ha : o.txAsset = a
    · subst ha; simp only [ite_true]; omega
    · simp only [ha, ite_false]; omega
  · refine ⟨fun y hy => ?_, fun n hn => ?_⟩
    · simp only [act, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hq.in₀
      · exact hq.in₁
    · simp only [act, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · exact ⟨ho.shaped.1, hq.out₀⟩
      · exact ⟨ho.shaped.2.1, hq.out₁⟩
      · exact ⟨ho.shaped.2.2, hq.out₂⟩

/-- Single-asset debit `DeltaVec` emitted by `Op::Pay` or `Op::Exit` of `out` units of `asset`. -/
def payDeltas (asset : AssetId) (out : Word) : DeltaVec :=
  [⟨asset, BitVec.ofInt 64 (-(out.toNat : Int))⟩]

theorem payDeltas_net {asset : AssetId} {out : Word} (hout : out.toNat < 2 ^ 63) (a : AssetId) :
    DeltaVec.net (payDeltas asset out) a = if asset = a then -(out.toNat : Int) else 0 := by
  have hneg : (-(out.toNat : Int)).natAbs < 2 ^ 63 := by omega
  simp only [payDeltas, DeltaVec.net_cons, DeltaVec.net_nil, Int.add_zero, toInt_ofInt_lt hneg]

/-- **Multi-asset `Op::Pay` / `Op::Exit` conserves EVERY 4-word asset and isolates all other assets.** -/
theorem pay_is_masp_act {d : Nat} {scope binding : List Word} (hd : 2 * d < 64)
    {x : SpendStmt} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {asset : AssetId} {out : Word} (hpos : out ≠ 0#64) (hout : out.toNat < 2 ^ 63)
    {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (payWords scope binding x asset out) w) :
    ∃ (o : SpendOpened d scope) (act : Act d scope),
      o.Of x out ∧
      o.txAsset = noteAsset asset ∧
      act.ins = [o.in₀, o.in₁] ∧
      act.outs = [o.out₀, o.out₁, o.out₂] ∧
      act.moved = deltaLift (payDeltas asset out) ∧
      act.rest = (fun _ => 0) ∧
      act.Even ∧
      (∀ wAsset : List Word, wAsset ≠ noteAsset asset → act.moved wAsset = 0) ∧
      ∀ Q : Asked, o.Hashed Q → act.Hashed Q := by
  obtain ⟨txAsset, e₀, e₁, _, _, _, htxLen, ⟨v₀, _⟩, ⟨v₁, _⟩, hvo₀, hvo₁, hvo₂, hbal, hpub, hne, _⟩ :=
    pool5SpendCircuit_sat_implies_valid d hd x.anchor scope x.nf₀ x.nf₁ x.out₀ x.out₁ x.out₂
      (noteAsset asset) binding out hx.anchor hs hx.nf₀ hx.nf₁ hx.out₀ hx.out₁ hx.out₂ rfl hb w sat
  obtain ⟨vo₀⟩ := hvo₀; obtain ⟨vo₁⟩ := hvo₁; obtain ⟨vo₂⟩ := hvo₂
  have htx : txAsset = noteAsset asset := (hpub hpos).symm
  subst htx
  let o : SpendOpened d scope :=
    ⟨noteAsset asset, ⟨x.anchor, x.nf₀, noteAsset asset, e₀, v₀⟩,
      ⟨x.anchor, x.nf₁, noteAsset asset, e₁, v₁⟩,
      validOutNote vo₀, validOutNote vo₁, validOutNote vo₂⟩
  let act : Act d scope :=
    { ins := [o.in₀, o.in₁]
      outs := [o.out₀, o.out₁, o.out₂]
      moved := deltaLift (payDeltas asset out)
      rest := fun _ => 0 }
  refine ⟨o, act,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hne,
      ⟨validOutNote_cm vo₀, validOutNote_cm vo₁, validOutNote_cm vo₂⟩,
      ⟨validOutNote_shaped htxLen vo₀, validOutNote_shaped htxLen vo₁, validOutNote_shaped htxLen vo₂⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, by simpa [o, validOutNote] using hbal⟩,
    rfl, rfl, rfl, rfl, rfl, fun wAsset => ?_, fun wAsset hw => ?_, fun Q hq => ?_⟩
  · simp only [act, o, validOutNote, taken, total]
    cases hdec : assetOfNote wAsset with
    | none =>
      have hneW : noteAsset asset ≠ wAsset := by
        intro eq; rw [← eq, assetOfNote_noteAsset] at hdec; cases hdec
      rw [deltaLift_noncanonical _ hdec]
      simp [hneW]
    | some b =>
      obtain rfl := noteAsset_of_assetOfNote hdec
      rw [deltaLift_noteAsset, payDeltas_net hout]
      by_cases hab : asset = b
      · subst hab; simp only [ite_true]; omega
      · have hneN : noteAsset asset ≠ noteAsset b := fun e => hab (noteAsset_injective e)
        simp only [hab, hneN, ite_false]; omega
  · cases hdec : assetOfNote wAsset with
    | none => exact deltaLift_noncanonical _ hdec
    | some b =>
      obtain rfl := noteAsset_of_assetOfNote hdec
      have hneAB : asset ≠ b := fun e => hw (congrArg noteAsset e.symm)
      simp [act, deltaLift_noteAsset, payDeltas_net hout, hneAB]
  · refine ⟨fun y hy => ?_, fun n hn => ?_⟩
    · simp only [act, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hq.in₀
      · exact hq.in₁
    · simp only [act, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl
      · exact ⟨validOutNote_shaped htxLen vo₀, hq.out₀⟩
      · exact ⟨validOutNote_shaped htxLen vo₁, hq.out₁⟩
      · exact ⟨validOutNote_shaped htxLen vo₂, hq.out₂⟩

/-! ## 4. Real Composed Arbitrary-Pair MASP Swap (`SwapClear` + Per-Intent `Pool5Spend`) -/

/-- Two-asset `DeltaVec` emitted by a MASP swap on distinct pair `(a, b)`. -/
def swapDeltas (a b : AssetId) (dA dB : Int) : DeltaVec :=
  [⟨a, BitVec.ofInt 64 dA⟩, ⟨b, BitVec.ofInt 64 dB⟩]

theorem swapDeltas_net {a b : AssetId} (hne : a ≠ b) {dA dB : Int}
    (hA : dA.natAbs < 2 ^ 63) (hB : dB.natAbs < 2 ^ 63) (c : AssetId) :
    DeltaVec.net (swapDeltas a b dA dB) c =
      if c = a then dA else if c = b then dB else 0 := by
  simp only [swapDeltas, DeltaVec.net_cons, DeltaVec.net_nil, Int.add_zero,
    toInt_ofInt_lt hA, toInt_ofInt_lt hB]
  by_cases hca : c = a
  · subst hca; simp only [ite_true, Ne.symm hne, ite_false]; omega
  · by_cases hcb : c = b
    · subst hcb; simp only [hca, hne, ite_false, ite_true]; omega
    · simp only [hca, hcb, Ne.symm hca, Ne.symm hcb, ite_false]; omega

/-- Border of a signed movement `n` with rounding slack `slack`. -/
def borderOf (n : Int) (slack : Word) : Border :=
  ⟨BitVec.ofNat 64 n.toNat, BitVec.ofNat 64 (-n).toNat, slack⟩

theorem borderOf_even {n : Int} {slack : Word} (h : n.natAbs < 2 ^ 63) {x y : Nat}
    (e : (borderOf n slack).even x y) :
    ∃ rest : Nat, rest ≤ slack.toNat ∧ (x : Int) + n = y + rest := by
  obtain ⟨rest, le, e⟩ := e
  refine ⟨rest, le, ?_⟩
  simp only [borderOf, BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- Public data of an arbitrary-pair Unified MASP swap on `(assetA, assetB)` (`assetA ≠ assetB`). -/
structure MaspSwapPub where
  spends : List SpendStmt
  payouts : List (List Word)
  passed : List (List Word)
  back : List Word
  dA : Int
  dB : Int
  rate : Rate
  slackA : Word
  slackB : Word
  near : Word

def MaspSwapPub.slots (s : MaspSwapPub) (n : Nat) : List Slot :=
  (s.spends.zip s.payouts).map (fun x => (x.1.out₀, x.2)) ++
    (s.passed.map (·, none4) ++
      List.replicate (n - s.spends.length - s.passed.length) (none4, none4))

def MaspSwapPub.words (s : MaspSwapPub) (a b : AssetId) (n : Nat) : List Word :=
  publics (maspPair a b) s.rate s.near (borderOf s.dA s.slackA) (borderOf s.dB s.slackB) s.back (s.slots n)

def MaspSwapPub.made (s : MaspSwapPub) : List (List Word) :=
  s.payouts ++ s.back :: s.spends.flatMap fun x => [x.out₁, x.out₂]

/-- **Verified MASP swap proof witness** on ANY distinct pair `(a, b)`:
every intent spend satisfies `pool5SpendCircuit d` AND the clearing satisfies `clearCircuit n`
on `maspPair a b`. -/
structure MaspSwapShown (d n : Nat) (a b : AssetId) (scope : List Word) (bind : Nat → List Word)
    (slot : Nat) (s : MaspSwapPub) : Prop where
  sized : s.payouts.length = s.spends.length ∧ s.spends.length + s.passed.length ≤ n ∧ s.spends ≠ []
  shaped : (∀ x ∈ s.spends, x.Shaped) ∧ (∀ y ∈ s.payouts, y.length = 4) ∧
           (∀ y ∈ s.passed, y.length = 4) ∧ s.back.length = 4
  notes : ∀ y ∈ s.payouts, y ≠ none4
  lengths : scope.length = 4 ∧ ∀ u, (bind u).length = 4
  inTime : ∀ x ∈ s.spends, slot ≤ x.untilSlot
  amounts : s.dA.natAbs < 2 ^ 63 ∧ s.dB.natAbs < 2 ^ 63
  spendSat : ∀ x ∈ s.spends, ∃ w, (pool5SpendCircuit d).Sat (transferWords scope (bind x.untilSlot) x) w
  clearSat : ∃ w, (clearCircuit n).Sat (s.words a b n) w

private def intentNote (p : Pair) (i : Intent) : Note :=
  ⟨p.pick i.gives, i.amount, i.owner, termsTag i.owner i.least i.saltOut (p.pick (!i.gives)), i.saltIn⟩

private def payoutNote (p : Pair) (i : Intent) (paid : Word) : Note :=
  ⟨p.pick (!i.gives), paid, i.owner, none4, i.saltOut⟩

private def remNote (p : Pair) (i : Intent) (take : Word) : Note :=
  ⟨p.pick i.gives, i.amount - take, i.owner, none4, i.saltIn⟩

/-- What the clearing trace hashed for every filled lot and for the partial remainder note. -/
structure SwapClearHashed (Q : Asked) (p : Pair) (fs : List Lot) : Prop where
  filled : ∀ i take paid, Lot.filled i take paid ∈ fs →
    Q note5Tag (intentNote p i).block ∧ Q note5Tag (payoutNote p i paid).block
  left : ∀ i take paid rest, fs = Lot.filled i take paid :: rest →
    Q note5Tag (remNote p i take).block

private structure SwapDeal where
  intent : Intent
  take : Word
  paid : Word

private def SwapDeal.lot (x : SwapDeal) : Lot := .filled x.intent x.take x.paid

private theorem each_split {A B : Type} {P : A → B → Prop} :
    ∀ {l l' : List A} {m : List B}, Each P (l ++ l') m →
      ∃ m₁ m₂, m = m₁ ++ m₂ ∧ Each P l m₁ ∧ Each P l' m₂
  | [], _, m, h => ⟨[], m, rfl, .nil, h⟩
  | _ :: _, _, [], h => by cases h
  | _ :: l, l', y :: m, .cons h t => by
    obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := each_split t
    exact ⟨y :: m₁, m₂, rfl, .cons h h₁, h₂⟩

private theorem pair_pick_eq {p : Pair} (ne : p.a ≠ p.b) (b c : Bool) :
    p.pick b = p.pick c ↔ b = c := by
  cases b <;> cases c <;> simp [Pair.pick, ne, Ne.symm ne]

private theorem gave_app (b : Bool) : ∀ l m : List Lot, gave b (l ++ m) = gave b l + gave b m
  | [], _ => by simp [gave]
  | .empty :: l, m => gave_app b l m
  | .passed _ :: l, m => gave_app b l m
  | .filled _ _ _ :: l, m => by simp only [List.cons_append, gave, gave_app b l m]; omega

private theorem got_app (b : Bool) : ∀ l m : List Lot, got b (l ++ m) = got b l + got b m
  | [], _ => by simp [got]
  | .empty :: l, m => got_app b l m
  | .passed _ :: l, m => got_app b l m
  | .filled _ _ _ :: l, m => by simp only [List.cons_append, got, got_app b l m]; omega

private theorem swap_unpaid_slots {Q : Asked} {p : Pair} {r : Rate} {near : Nat} :
    ∀ {ss : List Slot} {fs : List Lot}, Each (LotOk p r near) ss fs →
      (∀ s ∈ ss, s.2 = none4) →
      (∀ i take paid, Lot.filled i take paid ∈ fs → Q note5Tag (payoutNote p i paid).block) →
      (∀ b, gave b fs = 0 ∧ got b fs = 0) ∨ Collide Q
  | _, _, .nil, _, _ => .inl fun _ => ⟨rfl, rfl⟩
  | _ :: ss, .empty :: fs, .cons _ t, h, hq => by
    simpa [gave, got] using swap_unpaid_slots (Q := Q) t
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun i k m hm => hq i k m (List.mem_cons_of_mem _ hm))
  | _ :: ss, .passed _ :: fs, .cons _ t, h, hq => by
    simpa [gave, got] using swap_unpaid_slots (Q := Q) t
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun i k m hm => hq i k m (List.mem_cons_of_mem _ hm))
  | s :: ss, .filled i take paid :: fs, .cons h t, hs, hq =>
    .inr (.inr ⟨note5Tag, (payoutNote p i paid).block,
      hq i take paid List.mem_cons_self,
      (congrArg Prod.snd h.2.1).symm.trans (hs s List.mem_cons_self)⟩)

private theorem swap_spends_open {d : Nat} {scope : List Word} (hd : 2 * d < 64)
    {bind : Nat → List Word} (hs : scope.length = 4) (hb : ∀ u, (bind u).length = 4) :
    ∀ {l : List SpendStmt},
      (∀ x ∈ l, x.Shaped) →
      (∀ x ∈ l, ∃ w, (pool5SpendCircuit d).Sat (transferWords scope (bind x.untilSlot) x) w) →
      ∃ os : List (SpendOpened d scope), Each (fun x o => o.Of x 0#64) l os
  | [], _, _ => ⟨[], .nil⟩
  | x :: l, sh, sat => by
    obtain ⟨w, hw⟩ := sat x List.mem_cons_self
    obtain ⟨o, ho⟩ := spend_opens_zero hd (sh x List.mem_cons_self) hs (hb x.untilSlot) hw
    obtain ⟨os, hos⟩ := swap_spends_open hd hs hb
      (fun y hy => sh y (List.mem_cons_of_mem _ hy))
      (fun y hy => sat y (List.mem_cons_of_mem _ hy))
    exact ⟨o :: os, .cons ho hos⟩

private theorem swap_spends_match {d : Nat} {scope : List Word} {Q : Asked} {p : Pair} {r : Rate}
    {near : Nat} (ha : p.a.length = 4) (hb : p.b.length = 4) :
    ∀ {xs : List SpendStmt} {ys : List (List Word)} {os : List (SpendOpened d scope)} {fs : List Lot},
      Each (fun x o => o.Of x 0#64) xs os → ys.length = xs.length →
      Each (LotOk p r near) ((xs.zip ys).map fun x => (x.1.out₀, x.2)) fs →
      (∀ y ∈ ys, y ≠ none4) → (∀ o ∈ os, o.Hashed Q) →
      (∀ i take paid, Lot.filled i take paid ∈ fs → Q note5Tag (intentNote p i).block) →
      (∃ ps : List SwapDeal, fs = ps.map SwapDeal.lot ∧
        os.map (·.out₀) = ps.map (fun x => intentNote p x.intent) ∧
        ys = ps.map (fun x => (payoutNote p x.intent x.paid).cm) ∧
        ∀ x ∈ ps, x.intent.Shaped) ∨ Collide Q
  | [], [], [], [], .nil, _, .nil, _, _, _ => .inl ⟨[], rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _ :: _, [], _, _, _, e, _, _, _, _ => by simp at e
  | [], _ :: _, _, _, _, e, _, _, _, _ => by simp at e
  | x :: xs, y :: ys, o :: os, .empty :: fs, .cons _ _, _, .cons h _, hy, _, _ =>
    absurd (congrArg Prod.snd h) (hy y List.mem_cons_self)
  | x :: xs, y :: ys, o :: os, .passed _ :: fs, .cons _ _, _, .cons h _, hy, _, _ =>
    absurd (congrArg Prod.snd h.2.1) (hy y List.mem_cons_self)
  | x :: xs, y :: ys, o :: os, .filled i take paid :: fs, .cons ho to, e, .cons hf tf, hy, hq, hi => by
    have shapeI : (intentNote p i).Shaped := ⟨by cases hgv : i.gives <;> simp [intentNote, Pair.pick, hgv, ha, hb], hf.1.1, rfl, hf.1.2.1⟩
    have cmEq : o.out₀.cm = (intentNote p i).cm := ho.cms.1.trans (congrArg Prod.fst hf.2.1)
    rcases Note.cm_inj ho.shaped.1 shapeI (hq o List.mem_cons_self).out₀
        (hi i take paid List.mem_cons_self) cmEq with eqN | c
    · rcases swap_spends_match ha hb to (Nat.succ.inj e) tf
          (fun z hz => hy z (List.mem_cons_of_mem _ hz))
          (fun z hz => hq z (List.mem_cons_of_mem _ hz))
          (fun j k m hm => hi j k m (List.mem_cons_of_mem _ hm)) with ⟨ps, rfl, e₂, e₃, sh⟩ | c
      · refine .inl ⟨⟨i, take, paid⟩ :: ps, rfl, by simp [eqN, e₂], ?_, ?_⟩
        · have hyEq : y = (payoutNote p i paid).cm := congrArg Prod.snd hf.2.1
          simp [hyEq, e₃]
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact hf.1
          · exact sh z hz
      · exact .inr c
    · exact .inr c

private theorem swap_total_intents {d : Nat} {scope : List Word} (a : List Word) :
    ∀ {xs : List SpendStmt} {os : List (SpendOpened d scope)}, Each (fun x o => o.Of x 0#64) xs os →
      taken a (os.flatMap fun o => [o.in₀, o.in₁]) =
        total a (os.map (·.out₀)) + total a (os.flatMap fun o => [o.out₁, o.out₂])
  | _, _, .nil => rfl
  | _, o :: os, .cons h t => by
    have ih := swap_total_intents a t
    obtain ⟨a0, a1, ao0, ao1, ao2⟩ := h.assets
    have hv := h.value
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, taken, total,
      a0, a1, ao0, ao1, ao2, BitVec.toNat_zero, Nat.add_zero] at ih hv ⊢
    rw [ih]; split <;> omega

private theorem swap_keeps_cm {d : Nat} {scope : List Word} :
    ∀ {xs : List SpendStmt} {os : List (SpendOpened d scope)}, Each (fun x o => o.Of x 0#64) xs os →
      (os.flatMap fun o => [o.out₁, o.out₂]).map Note.cm = xs.flatMap fun x => [x.out₁, x.out₂]
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    simp only [List.flatMap_cons, List.map_append, swap_keeps_cm t, List.map_cons, List.map_nil,
      h.cms.2.1, h.cms.2.2]

private theorem swap_gave_total {p : Pair} (ne : p.a ≠ p.b) (b : Bool) :
    ∀ ps : List SwapDeal, (∀ x ∈ ps, x.take = x.intent.amount) →
      gave b (ps.map SwapDeal.lot) = total (p.pick b) (ps.map (fun x => intentNote p x.intent))
  | [], _ => rfl
  | x :: ps, h => by
    have h1 := h x List.mem_cons_self
    have ih := swap_gave_total ne b ps (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, SwapDeal.lot, gave, total, intentNote, pair_pick_eq ne, ih, h1]

private theorem swap_gave_first {p : Pair} (ne : p.a ≠ p.b) (b : Bool)
    {i : Intent} {take paid : Word} (le : take.toNat ≤ i.amount.toNat)
    (ps : List SwapDeal) (whole : ∀ x ∈ ps, x.take = x.intent.amount) :
    gave b ((⟨i, take, paid⟩ :: ps : List SwapDeal).map SwapDeal.lot) +
        total (p.pick b) [remNote p i take] =
      total (p.pick b) ((⟨i, take, paid⟩ :: ps : List SwapDeal).map (fun x => intentNote p x.intent)) := by
  have sub : (i.amount - take).toNat = i.amount.toNat - take.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 le)
  have rest := swap_gave_total ne b ps whole
  simp only [List.map_cons, SwapDeal.lot, gave, total, intentNote, remNote, pair_pick_eq ne, rest, sub]
  split <;> omega

private theorem swap_got_total {p : Pair} (ne : p.a ≠ p.b) (b : Bool) :
    ∀ ps : List SwapDeal,
      got b (ps.map SwapDeal.lot) = total (p.pick b) (ps.map fun x => payoutNote p x.intent x.paid)
  | [] => rfl
  | x :: ps => by
    have ih := swap_got_total ne b ps
    simp only [List.map_cons, SwapDeal.lot, got, total, payoutNote, pair_pick_eq ne, ih]
    cases x.intent.gives <;> cases b <;> simp

private theorem swap_total_other {p : Pair} {w : List Word} (na : w ≠ p.a) (nb : w ≠ p.b) :
    ∀ l : List Note, (∀ n ∈ l, ∃ b, n.asset = p.pick b) → total w l = 0
  | [], _ => rfl
  | n :: l, h => by
    obtain ⟨b, hb⟩ := h n List.mem_cons_self
    have neW : n.asset ≠ w := by
      rw [hb]; cases b <;> simp [Pair.pick, Ne.symm na, Ne.symm nb]
    simp only [total, neW, ite_false, swap_total_other na nb l (fun m hm => h m (List.mem_cons_of_mem _ hm))]

/-- **REAL Composed Arbitrary-Pair MASP Swap Theorem (`MASP-1` closure).**
Consumes actual per-intent `(pool5SpendCircuit d).Sat` proofs AND an actual `(clearCircuit n).Sat`
proof on `maspPair a b` for **any two distinct `a ≠ b : AssetId`** (SOL↔SPL, SOL↔ERC-20,
SPL↔Token-2022, or `DRGRIGHT`↔SOL), and constructs a verified `Act d scope` with:
- `act.moved = deltaLift (swapDeltas a b s.dA s.dB)`,
- **`act.Even` across EVERY 4-word asset `w : List Word`** (canonical AND noncanonical),
- bounded rests `act.rest (noteAsset a) ≤ s.slackA.toNat`, `act.rest (noteAsset b) ≤ s.slackB.toNat`,
  and `act.rest w = 0` for all `w ∉ {noteAsset a, noteAsset b}`! -/
theorem masp_swap_is_act {d n : Nat} {a b : AssetId} {scope : List Word} {bind : Nat → List Word}
    {slot : Nat} {s : MaspSwapPub}
    (hd : 2 * d < 64) (hne : a ≠ b)
    (h : MaspSwapShown d n a b scope bind slot s) :
    ∃ (os : List (SpendOpened d scope)) (fs : List Lot),
      Each (fun x o => o.Of x 0#64) s.spends os ∧
      ClearOk (maspPair a b) s.rate s.near.toNat (borderOf s.dA s.slackA) (borderOf s.dB s.slackB)
        s.back (s.slots n) fs ∧
      ∀ Q : Asked, (∀ o ∈ os, o.Hashed Q) → SwapClearHashed Q (maspPair a b) fs →
        (∃ act : Act d scope,
          act.ins = os.flatMap (fun o => [o.in₀, o.in₁]) ∧
          act.outs.map Note.cm = s.made ∧
          act.moved = deltaLift (swapDeltas a b s.dA s.dB) ∧
          act.Even ∧
          act.Hashed Q ∧
          act.rest (noteAsset a) ≤ s.slackA.toNat ∧
          act.rest (noteAsset b) ≤ s.slackB.toNat ∧
          ∀ w, w ≠ noteAsset a → w ≠ noteAsset b → act.rest w = 0) ∨
        Collide Q := by
  obtain ⟨os, ho⟩ := swap_spends_open hd h.lengths.1 h.lengths.2 h.shaped.1 h.spendSat
  obtain ⟨wClear, hClearSat⟩ := h.clearSat
  have hSlotsLen : (s.slots n).length = n := by
    have := h.sized
    simp only [MaspSwapPub.slots, List.length_append, List.length_map, List.length_zip,
      List.length_replicate]; omega
  have hSlotsShaped : ∀ sl ∈ s.slots n, sl.1.length = 4 ∧ sl.2.length = 4 := by
    intro sl hsl
    rcases List.mem_append.1 hsl with hsl | hsl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hsl
      exact ⟨(h.shaped.1 _ (List.of_mem_zip hy).1).out₀, h.shaped.2.1 _ (List.of_mem_zip hy).2⟩
    · rcases List.mem_append.1 hsl with hsl | hsl
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hsl
        exact ⟨h.shaped.2.2.1 _ hy, rfl⟩
      · rw [List.eq_of_mem_replicate hsl]; exact ⟨rfl, rfl⟩
  obtain ⟨fs, ok⟩ := clearCircuit_sound (n := n) (p := maspPair a b) rfl rfl h.shaped.2.2.2
    hSlotsLen hSlotsShaped hClearSat
  have pa : (maspPair a b).a.length = 4 := rfl
  have pb : (maspPair a b).b.length = 4 := rfl
  have np := maspPair_ne hne
  refine ⟨os, fs, ho, ok, fun Q hq hc => ?_⟩
  obtain ⟨fs₁, fs₂, e, h₁, h₂⟩ := each_split ok.each
  subst e
  rcases swap_unpaid_slots (Q := Q) h₂ (fun sl hsl => by
      rcases List.mem_append.1 hsl with hsl | hsl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hsl; rfl
      · rw [List.eq_of_mem_replicate hsl])
      (fun i k m hm => (hc.filled i k m (List.mem_append_right _ hm)).2) with nothing | c
  · rcases swap_spends_match (Q := Q) pa pb ho h.sized.1 h₁ h.notes hq
        (fun i k m hm => (hc.filled i k m (List.mem_append_left _ hm)).1) with ⟨ps, rfl, e₂, e₃, sh⟩ | c
    · cases ps with
      | nil =>
        have := h.sized
        rw [e₃] at this
        exact absurd (List.eq_nil_of_length_eq_zero this.1.symm) this.2.2
      | cons x ps =>
        obtain ⟨i, take, paid⟩ := x
        have whole : ∀ x ∈ ps, x.take = x.intent.amount :=
          fun x m => ok.whole x.lot (List.mem_append_left _ (List.mem_map_of_mem m))
        obtain ⟨left, parts, eb⟩ : ∃ left : Word, take.toNat + left.toNat = i.amount.toNat ∧
            s.back = i.back (maspPair a b) left := ok.back _ rfl
        have le : take.toNat ≤ i.amount.toNat := by omega
        obtain rfl : left = i.amount - take :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 le)]; omega)
        have eb : s.back = (remNote (maspPair a b) i take).cm := eb
        have ea' := ok.evenA
        have eb' := ok.evenB
        rw [gave_app, got_app, (nothing _).1, (nothing _).2, swap_got_total np] at ea' eb'
        have ga := swap_gave_first np false (paid := paid) le ps whole
        have gb := swap_gave_first np true (paid := paid) le ps whole
        obtain ⟨rA, la, ea⟩ := borderOf_even h.amounts.1 ea'
        obtain ⟨rB, lb, eb₁⟩ := borderOf_even h.amounts.2 eb'
        clear ea' eb'
        let act : Act d scope :=
          { ins := os.flatMap fun o => [o.in₀, o.in₁]
            outs := (⟨i, take, paid⟩ :: ps : List SwapDeal).map (fun x => payoutNote (maspPair a b) x.intent x.paid) ++
              remNote (maspPair a b) i take :: os.flatMap fun o => [o.out₁, o.out₂]
            moved := deltaLift (swapDeltas a b s.dA s.dB)
            rest := fun w => if w = noteAsset a then rA else if w = noteAsset b then rB else 0 }
        refine .inl ⟨act, rfl, ?_, rfl, fun w => ?_, ⟨fun y hy => ?_, fun m hm => ?_⟩, ?_, ?_, fun w na nb => ?_⟩
        · show (_ ++ _ : List Note).map Note.cm = _
          rw [List.map_append, MaspSwapPub.made, e₃, eb, ← swap_keeps_cm ho, List.map_map]; rfl
        · show (taken w _ : Int) + deltaLift (swapDeltas a b s.dA s.dB) w =
            total w (_ ++ _) + ((if w = noteAsset a then rA else if w = noteAsset b then rB else 0 : Nat) : Int)
          have consT : ∀ (m : Note) (l : List Note), total w (m :: l) = total w [m] + total w l :=
            fun m l => by simp only [total]; omega
          rw [swap_total_intents w ho, total_append, consT, e₂]
          by_cases haW : w = noteAsset a
          · subst haW
            rw [deltaLift_noteAsset, swapDeltas_net hne h.amounts.1 h.amounts.2 a]
            have hp : (maspPair a b).pick false = noteAsset a := rfl
            rw [hp] at ea ga
            simp only [ite_true]; omega
          · by_cases hbW : w = noteAsset b
            · subst hbW
              rw [deltaLift_noteAsset, swapDeltas_net hne h.amounts.1 h.amounts.2 b]
              have hp : (maspPair a b).pick true = noteAsset b := rfl
              rw [hp] at eb₁ gb
              simp only [hne.symm, haW, ite_false, ite_true]; omega
            · have hmov0 : deltaLift (swapDeltas a b s.dA s.dB) w = 0 := by
                cases hdec : assetOfNote w with
                | none => exact deltaLift_noncanonical _ hdec
                | some c =>
                  obtain rfl := noteAsset_of_assetOfNote hdec
                  have hca : c ≠ a := fun q => haW (congrArg noteAsset q)
                  have hcb : c ≠ b := fun q => hbW (congrArg noteAsset q)
                  simp [deltaLift_noteAsset, swapDeltas_net hne h.amounts.1 h.amounts.2 c, hca, hcb]
              have z₁ := swap_total_other (p := maspPair a b) haW hbW
                ((⟨i, take, paid⟩ :: ps : List SwapDeal).map (fun x => intentNote (maspPair a b) x.intent))
                (fun m hm => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨_, rfl⟩)
              have z₂ := swap_total_other (p := maspPair a b) haW hbW
                ((⟨i, take, paid⟩ :: ps : List SwapDeal).map fun x => payoutNote (maspPair a b) x.intent x.paid)
                (fun m hm => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨_, rfl⟩)
              have z₃ := swap_total_other (p := maspPair a b) haW hbW [remNote (maspPair a b) i take]
                (fun m hm => by rw [List.mem_singleton.1 hm]; exact ⟨_, rfl⟩)
              simp only [hmov0, haW, hbW, ite_false, z₁, z₂, z₃]; omega
        · obtain ⟨o, mo, hy⟩ := List.mem_flatMap.1 hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact (hq o mo).in₀
          · exact (hq o mo).in₁
        · rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 hm
            have shx := sh x mx
            exact ⟨⟨by cases hgv : x.intent.gives <;> simp [payoutNote, Pair.pick, hgv, pa, pb], shx.1, rfl, shx.2.2⟩,
              (hc.filled x.intent x.take x.paid (List.mem_append_left _ (List.mem_map_of_mem (f := SwapDeal.lot) mx))).2⟩
          · rcases List.mem_cons.1 hm with rfl | hm
            · have sh0 := sh _ List.mem_cons_self
              exact ⟨⟨by cases hgv : i.gives <;> simp [remNote, Pair.pick, hgv, pa, pb], sh0.1, rfl, sh0.2.1⟩,
                hc.left i take paid _ rfl⟩
            · obtain ⟨o, mo, hm⟩ := List.mem_flatMap.1 hm
              have shapedK : ∀ {xs : List SpendStmt} {os : List (SpendOpened d scope)},
                  Each (fun x o => o.Of x 0#64) xs os → ∀ o ∈ os, o.out₁.Shaped ∧ o.out₂.Shaped := by
                intro xs os he
                induction he with
                | nil => intro o hm; cases hm
                | cons h _ ih =>
                  intro o hm
                  rcases List.mem_cons.1 hm with rfl | hm
                  · exact ⟨h.shaped.2.1, h.shaped.2.2⟩
                  · exact ih o hm
              have so := shapedK ho o mo
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact ⟨so.1, (hq o mo).out₁⟩
              · exact ⟨so.2, (hq o mo).out₂⟩
        · show (if noteAsset a = noteAsset a then rA else if noteAsset a = noteAsset b then rB else 0) ≤ s.slackA.toNat
          simpa using la
        · show (if noteAsset b = noteAsset a then rA else if noteAsset b = noteAsset b then rB else 0) ≤ s.slackB.toNat
          have hba : noteAsset b ≠ noteAsset a := Ne.symm np
          simpa [hba] using lb
        · show (if w = noteAsset a then rA else if w = noteAsset b then rB else 0) = 0
          simp [na, nb]
    · exact .inr c
  · exact .inr c

/-! ## 5. Full 4-Word Multi-Asset Port Conservation Across Arbitrary Mixed MASP Traces -/

/-- Full 4-word (`32`-byte) port balance map covering BOTH canonical `noteAsset a` AND every
noncanonical 4-word asset identifier (`MASP-3` closure). -/
abbrev FullPort := List Word → Int

/-- Apply a `DeltaVec` to a full 4-word port (leaves every noncanonical 4-word asset unchanged). -/
def applyFullPort (port : FullPort) (dv : DeltaVec) : FullPort :=
  fun w => port w + deltaLift dv w

/-- One verified MASP leg pairing its `NoteLedger.Act` with its ledger `DeltaVec`. -/
structure MaspLeg (d : Nat) (scope : List Word) where
  act : Act d scope
  deltas : DeltaVec
  movedEq : act.moved = deltaLift deltas

/-- Execute a sequence of MASP legs on `(L, port)` over the FULL 4-word asset domain. -/
def runMasp {d : Nat} {scope : List Word} :
    Notes → FullPort → List (MaspLeg d scope) → Option (Notes × FullPort)
  | L, port, [] => some (L, port)
  | L, port, leg :: rest =>
    (L.act leg.act).bind fun M => runMasp M (applyFullPort port leg.deltas) rest

/-- Cumulative rests in ANY 4-word asset `w` across a sequence of MASP legs. -/
def maspRestsW {d : Nat} {scope : List Word} (w : List Word) : List (MaspLeg d scope) → Nat
  | [] => 0
  | leg :: rest => leg.act.rest w + maspRestsW w rest

private theorem runMasp_eq_acts {d : Nat} {scope : List Word} :
    ∀ (legs : List (MaspLeg d scope)) {L L' : Notes} {port port' : FullPort},
      runMasp L port legs = some (L', port') →
      L.acts port (legs.map MaspLeg.act) = some (L', port')
  | [], L, L', port, port', h => by
    simp only [runMasp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | leg :: rest, L, L', port, port', h => by
    simp only [runMasp, Option.bind_eq_some_iff] at h
    obtain ⟨M, hM, hrest⟩ := h
    have hp : (fun w => port w + leg.act.moved w) = applyFullPort port leg.deltas := by
      funext w; rw [leg.movedEq]; rfl
    simp only [List.map_cons, Notes.acts, Option.bind_eq_some_iff]
    exact ⟨M, hM, hp ▸ runMasp_eq_acts rest hrest⟩

private theorem rests_map_maspW {d : Nat} {scope : List Word} (w : List Word) :
    ∀ legs : List (MaspLeg d scope), rests w (legs.map MaspLeg.act) = maspRestsW w legs
  | [] => rfl
  | leg :: rest => by simp [rests, maspRestsW, rests_map_maspW w rest]

/-- **Main Theorem 1 — Full 4-Word Unified MASP Port Conservation (`X2` + `MASP-3` closure).**
Quantifies over **EVERY 4-word `w : List Word`** (canonical AND noncanonical!), proving that across
any finite trace of mixed MASP legs (shields, transfers, pays/exits, arbitrary-pair swaps), either
a concrete hash collision (`Break`) occurred or for every `w : List Word`:
`port' w - L'.live w = port w - L.live w + maspRestsW w legs`. -/
theorem masp_multi_asset_port_conservation {d : Nat} {scope : List Word} {Q : Asked}
    (legs : List (MaspLeg d scope)) {L L' : Notes} {port port' : FullPort}
    (hgood : Good Q d scope L)
    (hlegs : ∀ leg ∈ legs, leg.act.Hashed Q ∧ leg.act.Even)
    (hrun : runMasp L port legs = some (L', port')) :
    (Good Q d scope L' ∧
      ∀ w : List Word,
        port' w - (L'.live w : Int) = port w - (L.live w : Int) + (maspRestsW w legs : Int)) ∨
    ∃ leg ∈ legs, ∃ x ∈ leg.act.ins, ∃ made, Break Q d made x := by
  have hacts := runMasp_eq_acts legs hrun
  have hts : ∀ t ∈ legs.map MaspLeg.act, t.Hashed Q ∧ t.Even := by
    intro t ht
    obtain ⟨leg, hmem, rfl⟩ := List.mem_map.mp ht
    exact hlegs leg hmem
  rcases live_covered (legs.map MaspLeg.act) hgood hts hacts with ⟨hg', hcov⟩ | ⟨t, ht, x, hx, made, hb⟩
  · refine .inl ⟨hg', fun w => ?_⟩
    simpa [rests_map_maspW w legs] using hcov w
  · obtain ⟨leg, hmem, rfl⟩ := List.mem_map.mp ht
    exact .inr ⟨leg, hmem, x, hx, made, hb⟩

/-- **Corollary — Full-Width Solvency & Noncanonical Asset Lock.**
If `∀ w, L.live w ≤ port w` at genesis (in particular `L.live w = 0 = port w` for every
noncanonical `w` with `assetOfNote w = none`), then across ANY trace of mixed MASP legs:
1. Every 4-word asset `w` remains 100% solvent (`L'.live w ≤ port' w`), AND
2. For every noncanonical `w` (`assetOfNote w = none`), `port' w = 0` AND `L'.live w = 0` forever! -/
theorem masp_every_asset_solvent_and_noncanonical_zero {d : Nat} {scope : List Word} {Q : Asked}
    (legs : List (MaspLeg d scope)) {L L' : Notes} {port port' : FullPort}
    (hgood : Good Q d scope L)
    (hsolv : ∀ w : List Word, (L.live w : Int) ≤ port w)
    (hnc0 : ∀ w : List Word, assetOfNote w = none → port w = 0)
    (hlegs : ∀ leg ∈ legs, leg.act.Hashed Q ∧ leg.act.Even)
    (hrun : runMasp L port legs = some (L', port')) :
    (Good Q d scope L' ∧
      (∀ w : List Word, (L'.live w : Int) ≤ port' w) ∧
      (∀ w : List Word, assetOfNote w = none → port' w = 0 ∧ L'.live w = 0)) ∨
    ∃ leg ∈ legs, ∃ x ∈ leg.act.ins, ∃ made, Break Q d made x := by
  have hncPres : ∀ (ls : List (MaspLeg d scope)) (A B : Notes) (p p' : FullPort),
      runMasp A p ls = some (B, p') → (∀ w, assetOfNote w = none → p w = 0) →
      ∀ w, assetOfNote w = none → p' w = 0 := by
    intro ls
    induction ls with
    | nil => intro A B p p' hr hp w hw; cases hr; exact hp w hw
    | cons leg rest ih =>
      intro A B p p' hr hp w hw
      simp only [runMasp, Option.bind_eq_some_iff] at hr
      obtain ⟨M, _, hr'⟩ := hr
      exact ih M B _ p' hr' (fun u hu => by simp [applyFullPort, hp u hu, deltaLift_noncanonical _ hu]) w hw
  have hncPort' := hncPres legs L L' port port' hrun hnc0
  rcases masp_multi_asset_port_conservation legs hgood hlegs hrun with ⟨hg', hcov⟩ | hb
  · refine .inl ⟨hg', fun w => ?_, fun w hw => ?_⟩
    · have h1 := hcov w; have h2 := hsolv w; omega
    · have hp0 := hncPort' w hw
      have h1 := hcov w; have h2 := hsolv w
      exact ⟨hp0, by omega⟩
  · exact .inr hb

/-! ## 6. Proof-Backed Frozen-Vault Multi-Asset Escape (`MASP-2` Closure) -/

/-- State of a frozen MASP vault over the FULL 4-word asset domain: one shared nullifier set
(`notes.spent`) and per-asset cumulative paid payouts (`paid : List Word → Nat`). -/
structure FrozenMasp where
  notes : Notes
  paid : List Word → Nat

/-- **Proof-backed frozen-vault multi-asset escape** (`MASP-2` closure: NO assumed asset or value
equalities — every escape consumes an actual circuit satisfaction witness!):
1. `spendExit`: `NoteOut::open_masp` (SOL, bridged SPL/Token-2022, ERC-20) or `FrozenSubAssetUnwind`
   (`DRGRIGHT/v1` burn) proved by a real `(pool5SpendCircuit d).Sat (payWords ...)` witness;
2. `singleNote`: `EscapeBridged` (`escape_token_note` / `escape_note`) proved by a real
   `(FrozenEscape.noteCircuit d).Sat (notePublics ...)` witness over ANY 4-word asset! -/
inductive FrozenEscapeProof (d : Nat) (scope : List Word) where
  | spendExit (asset : AssetId) (out : Word) (x : SpendStmt) (binding : List Word)
      (hx : x.Shaped) (hb : binding.length = 4) (hpos : out ≠ 0#64)
      (w : Nat → Word) (hsat : (pool5SpendCircuit d).Sat (payWords scope binding x asset out) w)
  | singleNote (asset : List Word) (out : Word) (root nf binding : List Word)
      (hr : root.length = 4) (hn : nf.length = 4) (ha : asset.length = 4)
      (w : Nat → Word) (hsat : (noteCircuit d).Sat (notePublics root scope nf asset out binding) w)

/-- Extract the verified `Act d scope` (and its claimed 4-word asset & payout) directly from a
real circuit satisfaction proof (`pool5SpendCircuit` or `FrozenEscape.noteCircuit`). -/
theorem frozen_proof_to_act {d : Nat} {scope : List Word} (hd : 2 * d < 64) (hs : scope.length = 4)
    (ep : FrozenEscapeProof d scope) :
    ∃ (assetW : List Word) (out : Word) (act : Act d scope),
      act.outs = [] ∧
      act.moved = (fun w => if w = assetW then -(out.toNat : Int) else 0) ∧
      act.Even ∧
      (∀ w, w ≠ assetW → act.rest w = 0) ∧
      match ep with
      | .spendExit a o x _ _ _ _ _ _ =>
        assetW = noteAsset a ∧ out = o ∧
        ∃ i₀ i₁ : Input d scope, act.ins = [i₀, i₁] ∧ i₀.anchor = x.anchor ∧ i₁.anchor = x.anchor ∧
          i₀.nf = x.nf₀ ∧ i₁.nf = x.nf₁ ∧ x.nf₀ ≠ x.nf₁
      | .singleNote a o r nf _ _ _ _ _ _ =>
        assetW = a ∧ out = o ∧
        ∃ i₀ : Input d scope, act.ins = [i₀] ∧ i₀.anchor = r ∧ i₀.nf = nf ∧ i₀.opened.isDummy = false := by
  cases ep with
  | spendExit a o x binding hx hb hpos w hsat =>
    obtain ⟨txAsset, e₀, e₁, o₀, o₁, o₂, _, ⟨v₀, _⟩, ⟨v₁, _⟩, _, _, _, hbal, hpub, hne, _⟩ :=
      pool5SpendCircuit_sat_implies_valid d hd x.anchor scope x.nf₀ x.nf₁ x.out₀ x.out₁ x.out₂
        (noteAsset a) binding o hx.anchor hs hx.nf₀ hx.nf₁ hx.out₀ hx.out₁ hx.out₂ rfl hb w hsat
    have htx : txAsset = noteAsset a := (hpub hpos).symm
    subst htx
    let i₀ : Input d scope := ⟨x.anchor, x.nf₀, noteAsset a, e₀, v₀⟩
    let i₁ : Input d scope := ⟨x.anchor, x.nf₁, noteAsset a, e₁, v₁⟩
    let dropped := o₀.toNat + o₁.toNat + o₂.toNat
    let act : Act d scope :=
      { ins := [i₀, i₁]
        outs := []
        moved := fun u => if u = noteAsset a then -(o.toNat : Int) else 0
        rest := fun u => if u = noteAsset a then dropped else 0 }
    refine ⟨noteAsset a, o, act, rfl, rfl, fun u => ?_, fun u hu => by simp [act, hu],
      rfl, rfl, i₀, i₁, rfl, rfl, rfl, rfl, rfl, hne⟩
    simp only [act, i₀, i₁, taken, total]
    by_cases hu : noteAsset a = u
    · subst hu; simp only [ite_true]; omega
    · have hu' : u ≠ noteAsset a := fun q => hu q.symm
      simp only [hu, hu', ite_false]; omega
  | singleNote a o r nf binding hr hn ha w hsat =>
    obtain ⟨i₀, hr0, hnf0, ha0, hv0, hreal⟩ := noteCircuit_sound hd hr hs hn ha hsat
    let act : Act d scope :=
      { ins := [i₀]
        outs := []
        moved := fun u => if u = a then -(o.toNat : Int) else 0
        rest := fun _ => 0 }
    refine ⟨a, o, act, rfl, rfl, fun u => ?_, fun _ _ => rfl, rfl, rfl, i₀, rfl, hr0, hnf0, hreal⟩
    simp only [act, taken, total, ha0, hv0]
    by_cases hu : a = u
    · subst hu; simp only [ite_true]; omega
    · have hu' : u ≠ a := fun q => hu q.symm
      simp only [hu, hu', ite_false]; omega

/-- Execute one proof-backed frozen escape step against `F`. -/
def FrozenMasp.applyAct {d : Nat} {scope : List Word} (F : FrozenMasp) (assetW : List Word)
    (out : Word) (act : Act d scope) : Option FrozenMasp :=
  (F.notes.act act).map fun M =>
    { notes := M
      paid := fun w => F.paid w + if w = assetW then out.toNat else 0 }

/-- Execute a sequence of verified proof-backed frozen escapes. -/
def FrozenMasp.applyActs {d : Nat} {scope : List Word} :
    FrozenMasp → List (List Word × Word × Act d scope) → Option FrozenMasp
  | F, [] => some F
  | F, (aW, out, act) :: rest => (F.applyAct aW out act).bind fun F' => F'.applyActs rest

/-- **Main Theorem 2 — Proof-Backed Frozen-Vault Multi-Asset Escape Conservation (`MASP-2` closure).**
Given ANY sequence of proof-backed frozen escapes extracted from real `(pool5SpendCircuit d).Sat`
(`NoteOut::open_masp` / `DRGRIGHT` burn) or `(FrozenEscape.noteCircuit d).Sat` (`EscapeBridged`),
either a concrete `Break` occurred or for **EVERY 4-word asset `w : List Word`**,
`paid'(w) + live'(w) ≤ portAtFreeze(w)`, with zero cross-asset leakage. -/
theorem frozen_masp_escape_conserves_from_proofs {d : Nat} {scope : List Word} {Q : Asked} :
    ∀ (steps : List (List Word × Word × Act d scope)) {F F' : FrozenMasp}
      {portAtFreeze : List Word → Nat},
      Good Q d scope F.notes →
      (∀ w : List Word, F.paid w + F.notes.live w ≤ portAtFreeze w) →
      (∀ st ∈ steps, st.2.2.outs = [] ∧
        st.2.2.moved = (fun w => if w = st.1 then -(st.2.1.toNat : Int) else 0) ∧
        st.2.2.Even ∧ st.2.2.Hashed Q) →
      F.applyActs steps = some F' →
      (Good Q d scope F'.notes ∧
        ∀ w : List Word, F'.paid w + F'.notes.live w ≤ portAtFreeze w) ∨
      ∃ st ∈ steps, ∃ x ∈ st.2.2.ins, Break Q d F.notes.made x
  | [], F, F', _, hgood, hcov, _, h => by
    simp only [FrozenMasp.applyActs, Option.some.injEq] at h
    subst h
    exact .inl ⟨hgood, hcov⟩
  | (aW, out, act) :: rest, F, F', portAtFreeze, hgood, hcov, hst, h => by
    simp only [FrozenMasp.applyActs, FrozenMasp.applyAct, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨F1, ⟨M, hM, rfl⟩, hrest⟩ := h
    obtain ⟨houts, hmov, hev, hq⟩ := hst (aW, out, act) List.mem_cons_self
    dsimp only at houts hmov hev hq
    rcases act_ok hgood hq hM with ⟨gM, hv⟩ | ⟨x, hx, hb⟩
    · have hcov1 : ∀ w : List Word, (F.paid w + if w = aW then out.toNat else 0) + M.live w ≤ portAtFreeze w := by
        intro w
        have hvw := hv w
        have hevw := hev w
        have hc0 := hcov w
        rw [houts] at hvw hevw
        rw [hmov] at hevw
        simp only [total] at hvw hevw
        by_cases hw : w = aW
        · subst hw; simp only [ite_true] at hvw hevw ⊢; omega
        · simp only [hw, ite_false] at hvw hevw ⊢; omega
      have hMmade : M.made = F.notes.made := by
        simp only [Notes.act, Option.map_eq_some_iff] at hM
        obtain ⟨K, hK, rfl⟩ := hM
        have hstep : ∀ (xs : List (Input d scope)) (A B : Notes), A.spendAll xs = some B → B.made = A.made := by
          intro xs
          induction xs with
          | nil => intro A B hs; cases hs; rfl
          | cons z zs ih =>
            intro A B hs
            simp only [Notes.spendAll] at hs
            split at hs
            · exact (ih _ _ hs).trans rfl
            · cases hs
        simp [houts, hstep _ _ _ hK]
      rcases frozen_masp_escape_conserves_from_proofs rest gM hcov1
          (fun u hu => hst u (List.mem_cons_of_mem _ hu)) hrest with ⟨g', hcov'⟩ | ⟨u, hu, x, hx, hb⟩
      · exact .inl ⟨g', hcov'⟩
      · exact .inr ⟨u, List.mem_cons_of_mem _ hu, x, hx, hMmade ▸ hb⟩
    · exact .inr ⟨(aW, out, act), List.mem_cons_self, x, hx, hb⟩

/-! ## 7. $O(1)$-RAM Stateless Validator Equivalence (`GlobalNullifiers.stepBatch`) -/

def masp_stateless_batch_sound {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) (MAX : Nat)
    {startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G)
    (ws : List (InsertWitness Digest)) {S' : VState Digest}
    (hstep : stepBatch HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) ws = some S') :
    PSum {G' : GState // Inv MAX startDepth maxDepth (hist ++ ws.map InsertWitness.nf) G' ∧
        G'.toV HLeaf HNode = S' ∧ (hist ++ ws.map InsertWitness.nf).Nodup}
      (MerkleCollision HLeaf HNode) :=
  match stepBatch_sound_or_collision HLeaf HNode MAX ws hinv hstep with
  | .inr col => .inr col
  | .inl ⟨G', hinv', htoV⟩ => .inl ⟨G', hinv', htoV, hinv'.fresh⟩

theorem masp_stateless_batch_complete {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) (MAX : Nat)
    {startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G)
    (nfs : List Nat)
    (hfresh : ∀ x ∈ nfs, 0 < x ∧ x < MAX ∧ x ∉ hist)
    (hnodup : nfs.Nodup)
    (hroom : G.next + nfs.length ≤ 2 ^ maxDepth) :
    ∃ (ws : List (InsertWitness Digest)) (G' : GState),
      ws.map InsertWitness.nf = nfs ∧
      Inv MAX startDepth maxDepth (hist ++ nfs) G' ∧
      stepBatch HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) ws = some (G'.toV HLeaf HNode) :=
  stepBatch_complete HLeaf HNode MAX nfs hinv hfresh hnodup hroom

/-! ## 8. Non-Vacuity Refusal Teeth (`#tooth`) -/

/-- Helper: in any satisfied `pool5SpendCircuit d` trace with `pubOut ≠ 0`, `txAsset` (words 37..40)
equals `pubAsset` (words 28..31) and every real input's asset equals `pubAsset`. -/
private theorem sat_payWords_txAsset {d : Nat} {scope binding : List Word} {x : SpendStmt}
    {asset : AssetId} {out : Word} {w : Nat → Word}
    (_hd : 2 * d < 64) (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    (hpos : out ≠ 0#64) (hsat : (pool5SpendCircuit d).Sat (payWords scope binding x asset out) w)
    (k : Nat) (hk : k < 4) :
    w (37 + k) = (noteAsset asset)[k]'(by simp [noteAsset]; omega) := by
  have hrows := (Dsig.Compiler.SlabGadgets.sat_iff_pubIo (pool5SpendCircuit d)
    (payWords scope binding x asset out) w).1 hsat
  obtain ⟨hpubIo, hand, _, _⟩ := hrows
  have hlen : (payWords scope binding x asset out).length = 37 := by
    simp only [payWords, List.length_append, List.length_singleton, hx.anchor, hs, hx.nf₀, hx.nf₁,
      hx.out₀, hx.out₁, hx.out₂, noteAsset_length, hb]
  have hget : ∀ m (hm : m < 37), w m = (payWords scope binding x asset out)[m]'(by omega) := by
    intro m hm
    have hmem := congrArg (fun l => l[m]?) hpubIo
    simp only [pool5SpendCircuit, List.getElem?_map, List.getElem?_range hm, Option.map_some,
      List.getElem?_eq_getElem (by omega : m < (payWords scope binding x asset out).length),
      Option.some.injEq] at hmem
    exact hmem.symm
  have hcons : ∀ r ∈ PanZk.Pool.Pool5Spend.conservation5Rows d, r.Sat w :=
    fun r hr => hand r (by simp [pool5SpendCircuit, Dsig.Compiler.SlabCircuit.SlabCircuit.allAndRows, hr])
  have hc0 := hcons (Dsig.Compiler.SlabDsl.carryRow (Dsig.Compiler.SlabCircuit.SlabLin.word 32)
      (Dsig.Compiler.SlabCircuit.SlabLin.const (BitVec.allOnes 64))
      Dsig.Compiler.SlabCircuit.SlabLin.zero (PanZk.Pool.Pool5Spend.flagCarry d))
    (by simp [PanZk.Pool.Pool5Spend.conservation5Rows])
  have hc1 := hcons (Dsig.Compiler.SlabCircuit.SlabAndRow.eqLin
      (Dsig.Compiler.SlabCircuit.SlabLin.word 41)
      (Dsig.Compiler.SlabCircuit.SlabLin.shift (PanZk.Pool.Pool5Spend.flagCarry d) (.sar 63)))
    (by simp [PanZk.Pool.Pool5Spend.conservation5Rows])
  have hmask := PanZk.Pool.Pool5Spend.nonzero_mask_of_carry hc0 hc1
  have hpref32 : (x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂ ++ noteAsset asset).length = 32 := by
    simp only [List.length_append, hx.anchor, hs, hx.nf₀, hx.nf₁, hx.out₀, hx.out₁, hx.out₂, noteAsset_length]
  have hrew32 : payWords scope binding x asset out =
      (x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂ ++ noteAsset asset) ++
      (out :: binding) := by
    simp [payWords, List.append_assoc]
  have hw32 : w 32 = out := by
    rw [hget 32 (by decide)]
    simp only [hrew32]
    rw [List.getElem_append_right (by omega :
      (x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂ ++ noteAsset asset).length ≤ 32)]
    simp only [hpref32, Nat.sub_self, List.getElem_cons_zero]
  rw [hw32, ite_eq_right hpos] at hmask
  have hr := hcons ⟨Dsig.Compiler.SlabCircuit.SlabLin.word 41,
    (Dsig.Compiler.SlabCircuit.SlabLin.word (28 + k)).xor
      (Dsig.Compiler.SlabCircuit.SlabLin.word (37 + k)),
    Dsig.Compiler.SlabCircuit.SlabLin.zero⟩ (by
      simp only [PanZk.Pool.Pool5Spend.conservation5Rows, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))))))
  unfold Dsig.Compiler.SlabCircuit.SlabAndRow.Sat at hr
  simp only [Dsig.Compiler.SlabGadgets.eval_word, Dsig.Compiler.SlabGadgets.eval_xor,
    Dsig.Compiler.SlabGadgets.eval_zero, hmask, BitVec.allOnes_and, BitVec.xor_zero,
    BitVec.xor_eq_zero_iff] at hr
  rw [← hr, hget (28 + k) (by omega)]
  have hpref : (x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂).length = 28 := by
    simp only [List.length_append, hx.anchor, hs, hx.nf₀, hx.nf₁, hx.out₀, hx.out₁, hx.out₂]
  have hrew : payWords scope binding x asset out =
      (x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂) ++
      (noteAsset asset ++ ([out] ++ binding)) := by
    simp [payWords, List.append_assoc]
  simp only [hrew]
  rw [List.getElem_append_right (by omega :
    (x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.out₀ ++ x.out₁ ++ x.out₂).length ≤ 28 + k)]
  simp only [hpref, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simp [noteAsset]; omega)]

/-- **Tooth 1 — Dummy-A / Real-B cross-asset spend & frozen-exit tamper refusal (`MASP-1`/`MASP-2`).**
If input slot `i ∈ {0, 1}` is a real input (`w (inB d i) = 0#64`) whose note asset is
`noteAsset assetB` (`assetA ≠ assetB`), the trace CANNOT satisfy `pool5SpendCircuit` claiming
`pubOut ≠ 0` of `assetA` (even when the other input slot is a dummy of `assetA`!). -/
#tooth tooth_dummy_a_real_b_spend_refused :
    ∀ {d i : Nat} {scope binding : List Word} {x : SpendStmt} {assetA assetB : AssetId}
      {out : Word} {w : Nat → Word},
      2 * d < 64 → (i = 0 ∨ i = 1) → x.Shaped → scope.length = 4 → binding.length = 4 →
      out ≠ 0#64 → assetA ≠ assetB →
      w (PanZk.Pool.Pool5Spend.inB d i) = 0#64 →
      w (PanZk.Pool.Pool5Spend.inB d i + 9) = assetB →
      ¬ (pool5SpendCircuit d).Sat (payWords scope binding x assetA out) w := by
  intro d i scope binding x assetA assetB out w hd hi hx hs hb hpos hne hreal hassetB hsat
  have h37 := sat_payWords_txAsset hd hx hs hb hpos hsat 0 (by decide)
  have hrows := (Dsig.Compiler.SlabGadgets.sat_iff_pubIo (pool5SpendCircuit d)
    (payWords scope binding x assetA out) w).1 hsat
  have hin : ∀ r ∈ PanZk.Pool.Pool5Spend.input5Rows d i, r.Sat w := by
    intro r hr
    apply hrows.2.1 r
    rcases hi with rfl | rfl <;>
      simp [pool5SpendCircuit, Dsig.Compiler.SlabCircuit.SlabCircuit.allAndRows, hr]
  have hrow := hin ⟨Dsig.Compiler.SlabCircuit.SlabLin.not (Dsig.Compiler.SlabCircuit.SlabLin.word (PanZk.Pool.Pool5Spend.inB d i)),
    (Dsig.Compiler.SlabCircuit.SlabLin.word (PanZk.Pool.Pool5Spend.inB d i + 9 + 0)).xor
      (Dsig.Compiler.SlabCircuit.SlabLin.word (37 + 0)),
    Dsig.Compiler.SlabCircuit.SlabLin.zero⟩ (by
      simp only [PanZk.Pool.Pool5Spend.input5Rows, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨0, by decide, rfl⟩)))))
  unfold Dsig.Compiler.SlabCircuit.SlabAndRow.Sat at hrow
  simp only [Dsig.Compiler.SlabGadgets.eval_not, Dsig.Compiler.SlabGadgets.eval_word,
    Dsig.Compiler.SlabGadgets.eval_xor, Dsig.Compiler.SlabGadgets.eval_zero, hreal,
    BitVec.not_zero, BitVec.allOnes_and, BitVec.xor_zero, BitVec.xor_eq_zero_iff,
    Nat.add_zero] at hrow
  rw [hassetB] at hrow
  simp only [noteAsset, List.getElem_cons_zero] at h37
  exact hne (by rw [← h37, ← hrow])

/-- **Tooth 2 — Noncanonical note cannot exit via canonical `payWords` (`MASP-3` closure).**
If a real input note has a noncanonical 4-word asset (`w (inB d i + 10) ≠ 0#64`), it CANNOT
satisfy `pool5SpendCircuit` with `pubOut ≠ 0` for ANY canonical `asset : AssetId`! -/
#tooth tooth_noncanonical_note_exit_refused :
    ∀ {d i : Nat} {scope binding : List Word} {x : SpendStmt} {asset : AssetId}
      {out : Word} {w : Nat → Word},
      2 * d < 64 → (i = 0 ∨ i = 1) → x.Shaped → scope.length = 4 → binding.length = 4 →
      out ≠ 0#64 →
      w (PanZk.Pool.Pool5Spend.inB d i) = 0#64 →
      w (PanZk.Pool.Pool5Spend.inB d i + 10) ≠ 0#64 →
      ¬ (pool5SpendCircuit d).Sat (payWords scope binding x asset out) w := by
  intro d i scope binding x asset out w hd hi hx hs hb hpos hreal hnc hsat
  have h38 := sat_payWords_txAsset hd hx hs hb hpos hsat 1 (by decide)
  have hrows := (Dsig.Compiler.SlabGadgets.sat_iff_pubIo (pool5SpendCircuit d)
    (payWords scope binding x asset out) w).1 hsat
  have hin : ∀ r ∈ PanZk.Pool.Pool5Spend.input5Rows d i, r.Sat w := by
    intro r hr
    apply hrows.2.1 r
    rcases hi with rfl | rfl <;>
      simp [pool5SpendCircuit, Dsig.Compiler.SlabCircuit.SlabCircuit.allAndRows, hr]
  have hrow := hin ⟨Dsig.Compiler.SlabCircuit.SlabLin.not (Dsig.Compiler.SlabCircuit.SlabLin.word (PanZk.Pool.Pool5Spend.inB d i)),
    (Dsig.Compiler.SlabCircuit.SlabLin.word (PanZk.Pool.Pool5Spend.inB d i + 9 + 1)).xor
      (Dsig.Compiler.SlabCircuit.SlabLin.word (37 + 1)),
    Dsig.Compiler.SlabCircuit.SlabLin.zero⟩ (by
      simp only [PanZk.Pool.Pool5Spend.input5Rows, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨1, by decide, rfl⟩)))))
  unfold Dsig.Compiler.SlabCircuit.SlabAndRow.Sat at hrow
  simp only [Dsig.Compiler.SlabGadgets.eval_not, Dsig.Compiler.SlabGadgets.eval_word,
    Dsig.Compiler.SlabGadgets.eval_xor, Dsig.Compiler.SlabGadgets.eval_zero, hreal,
    BitVec.not_zero, BitVec.allOnes_and, BitVec.xor_zero, BitVec.xor_eq_zero_iff] at hrow
  simp only [noteAsset, List.getElem_cons_succ, List.getElem_cons_zero] at h38
  have hidx : PanZk.Pool.Pool5Spend.inB d i + 9 + 1 = PanZk.Pool.Pool5Spend.inB d i + 10 := by omega
  rw [hidx, h38] at hrow
  exact hnc hrow

/-- **Tooth 3 — Cross-asset frozen-vault nullifier replay refusal (`MASP-2` closure).**
Once a frozen escape consumes nullifier `nf` (e.g. exiting `assetA`), attempting to replay that same
nullifier in a second frozen escape (even claiming a different `assetB`!) is refused (`= none`). -/
#tooth tooth_frozen_cross_asset_replay_refused :
    ∀ {d : Nat} {scope : List Word} {F F₁ : FrozenMasp}
      {assetA assetB : List Word} {outA outB : Word} {actA actB : Act d scope}
      {iA iB : Input d scope} {restA restB : List (Input d scope)},
      actA.ins = iA :: restA → actB.ins = iB :: restB →
      iA.nf = iB.nf →
      F.applyAct assetA outA actA = some F₁ →
      F₁.applyAct assetB outB actB = none := by
  intro d scope F F₁ assetA assetB outA outB actA actB iA iB restA restB hA hB hnf h1
  have kept : ∀ (l : List (Input d scope)) {A B : Notes}, A.spendAll l = some B →
      ∀ n ∈ A.spent, n ∈ B.spent := by
    intro l
    induction l with
    | nil => intro A B hs; cases hs; exact fun _ h => h
    | cons y l ih =>
      intro A B hs
      simp only [Notes.spendAll] at hs
      split at hs
      · exact fun n hn => ih hs n (List.mem_cons_of_mem _ hn)
      · cases hs
  simp only [FrozenMasp.applyAct, Notes.act, hA, Notes.spendAll, Option.map_eq_some_iff] at h1
  obtain ⟨M, ⟨K, hK, rfl⟩, rfl⟩ := h1
  split at hK
  · have hmem : iB.nf ∈ K.spent := hnf ▸ kept restA hK _ List.mem_cons_self
    simp only [FrozenMasp.applyAct, Notes.act, hB, Notes.spendAll, hmem, not_true_eq_false,
      and_false, ite_false, Option.map_none]
  · cases hK

/-- **Tooth 4 — Unbalanced cross-asset shield refusal.** -/
#tooth tooth_masp_unbalanced_shield_refused :
    ∀ {d : Nat} {scope : List Word} {assetA assetB : AssetId} (amt : Word)
      (owner tag salt : List Word),
      assetA ≠ assetB → 0 < amt.toNat → amt.toNat < 2 ^ 63 →
      ¬ ({ ins := []
           outs := [⟨noteAsset assetA, amt, owner, tag, salt⟩]
           moved := deltaLift [⟨assetB, amt⟩]
           rest := fun _ => 0 } : Act d scope).Even := by
  intro d scope assetA assetB amt owner tag salt hne hpos hlt hev
  have hA := hev (noteAsset assetA)
  simp only [taken, total, deltaLift_noteAsset, DeltaVec.net_cons, DeltaVec.net_nil,
    Int.add_zero, ite_true, Ne.symm hne, ite_false] at hA
  omega

/-- **Tooth 5 — Double-spend in a unified MASP batch is deterministically refused by `GlobalNullifiers.stepBatch`.** -/
#tooth tooth_masp_double_spend_refused :
    ∀ (w₁ w₂ : InsertWitness FreeHash), w₁.nf = 42 → w₂.nf = 42 →
      stepBatch FreeHash.leaf FreeHash.node 1000 4
        (genesisState FreeHash.leaf FreeHash.node 1000 2) [w₁, w₂] = none := by
  intro w₁ w₂ h1 h2
  cases hres : stepBatch FreeHash.leaf FreeHash.node 1000 4
      (genesisState FreeHash.leaf FreeHash.node 1000 2) [w₁, w₂] with
  | none => rfl
  | some S' =>
    exfalso
    have hinv := PanZk.Pool.GlobalNullifiers.inv_genesis 1000 (startDepth := 2) (maxDepth := 4)
      (by decide) (by decide)
    match masp_stateless_batch_sound FreeHash.leaf FreeHash.node 1000 hinv [w₁, w₂] hres with
    | .inr col => exact freeHash_no_collision col
    | .inl ⟨_, _, _, hnd⟩ => simp [h1, h2] at hnd

#assert_std_axioms
  externalAsset_injective
  noteAsset_injective
  externalAsset_noteAsset_injective
  assetOfNote_noteAsset
  noteAsset_of_assetOfNote
  deltaLift_noteAsset
  deltaLift_noncanonical
  maspPair_ne
  shieldDeltas_net
  checked_shield_note
  checked_shield_is_masp_act
  tooth_shield_asset_sum_refused
  shield_is_masp_act
  transfer_is_masp_act
  payDeltas_net
  pay_is_masp_act
  swapDeltas_net
  masp_swap_is_act
  masp_multi_asset_port_conservation
  masp_every_asset_solvent_and_noncanonical_zero
  frozen_proof_to_act
  frozen_masp_escape_conserves_from_proofs
  masp_stateless_batch_sound
  masp_stateless_batch_complete
  tooth_dummy_a_real_b_spend_refused
  tooth_noncanonical_note_exit_refused
  tooth_frozen_cross_asset_replay_refused
  tooth_masp_unbalanced_shield_refused
  tooth_masp_double_spend_refused

end PanZk.Pool.MultiAssetPoolConservation
