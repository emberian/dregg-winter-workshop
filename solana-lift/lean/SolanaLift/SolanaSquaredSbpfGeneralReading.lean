-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralRuntime
import SolanaLift.SolanaSquaredSbpfGeneralCoverage
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountSpec

/-!
# Reading the transaction table at each key

The public key names the mint of a mint account and selects the crossing
mark. The SPL amount belongs to the holding and is removed from the digest.
A marked account keeps all of its bytes. For a closed account, only the ledger projection
clears its owner and data. The bank result retains the actual bytes.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared.Book (Comp Dg Word EvItem feeW wide mintOf stOf)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (tokenIdSpec token2022Spec bridgeIdSpec belowSpec framedSpec headDgOf dataHashSpec)
open SolanaLift.SolanaSquared.SbpfEvidence (dgOfPubkey pubkeyOfDg bytesToWords)

set_option autoImplicit false

/-- Region 31's closure rule on an ordinary account. -/
def gone (a b : Account) : Bool :=
  let pre := dgOfPubkey a.owner
  let post := dgOfPubkey b.owner
  let stays := ((decide (pre = tokenIdSpec) || decide (pre = token2022Spec)) &&
    decide (pre = post)) || (decide (post = bridgeIdSpec) || decide (post = belowSpec))
  decide (b.lamports = 0) && !stays

def ledgerAfter (a b : Account) : Account :=
  if gone a b then { b with owner := Pubkey.zero, data := .empty } else b

def dataWords (a : Account) : List Word := bytesToWords a.data ((a.data.size + 7) / 8)

/-- State at byte 108, followed by the little-endian four-byte native option. -/
def tokenLive (a : Account) : Bool :=
  a.data.size == 165 && a.data.get! 108 != 0 && loadLE a.data 109 4 == 0

def tokenData (a : Account) : List Word :=
  let ws := dataWords a
  if a.data.size = 82 then
    (ws.set 4 (ws.getD 4 0#64 &&& 0xffffffff#64)).set 5 (ws.getD 5 0#64 &&& 0xffffffff00000000#64)
  else if tokenLive a then ws.set 8 0#64 else ws

/-- A reading for one key. No global choice of mint key, owner, or mark. -/
def readingOf (H : Comp) (key : Dg) (mark : Option Word) : Reading where
  digest a :=
    let owner := dgOfPubkey a.owner
    match mark with
    | some m => wide (headDgOf (framedSpec "solana-squared.guest/v1"
        [(8, [m]), (32, owner.words), (a.data.size, dataWords a)]))
    | none =>
      let ws := if owner = tokenIdSpec then tokenData a else dataWords a
      wide (headDgOf (framedSpec "solana-squared.account/v1"
        [(32, owner.words), (1, [if a.executable then 1#64 else 0#64]), (a.data.size, ws)]))
  asset a :=
    if mark.isNone && decide (dgOfPubkey a.owner = tokenIdSpec) && tokenLive a then
      some (mintOf H (headDgOf (dataWords a))).a
    else none
  mint a :=
    if mark.isNone && decide (dgOfPubkey a.owner = tokenIdSpec) && a.data.size == 82 then
      some (mintOf H key).a
    else none
  blind _ _ := ⟨rfl, rfl, rfl⟩

theorem marked (H : Comp) (key : Dg) (m : Word) (a : Account) :
    (readingOf H key (some m)).account a = .svm a.lamports none
      (wide (headDgOf (framedSpec "solana-squared.guest/v1"
        [(8, [m]), (32, (dgOfPubkey a.owner).words), (a.data.size, dataWords a)]))) := rfl

theorem ordinary (H : Comp) (key : Dg) (a : Account)
    (owner : dgOfPubkey a.owner ≠ tokenIdSpec) (plain : a.executable = false) :
    (readingOf H key none).account a = .svm a.lamports none
      (wide (dataHashSpec (dgOfPubkey a.owner) (a.data.size, dataWords a))) := by
  simp [readingOf, Reading.account, owner, plain, dataHashSpec]

theorem mint (H : Comp) (key : Dg) (a : Account) (owner : dgOfPubkey a.owner = tokenIdSpec)
    (plain : a.executable = false) (len : a.data.size = 82) :
    (readingOf H key none).account a = .mint a.lamports (mintOf H key).a (mintSupply a)
      (wide (dataHashSpec tokenIdSpec (82, tokenData a))) := by
  simp [readingOf, Reading.account, owner, plain, len, dataHashSpec]

theorem token (H : Comp) (key : Dg) (a : Account) (owner : dgOfPubkey a.owner = tokenIdSpec)
    (plain : a.executable = false) (len : a.data.size = 165) (live : tokenLive a = true) :
    (readingOf H key none).account a = .svm a.lamports
      (some ((mintOf H (headDgOf (dataWords a))).a, (PartialConservation.tokenBalance a).toNat))
      (wide (dataHashSpec tokenIdSpec (165, (dataWords a).set 8 0#64))) := by
  simp [readingOf, Reading.account, owner, plain, len, live, tokenData, dataHashSpec]

/-- Independent of the program's result. The fee and every mark are selected
on the table before the run. Each output update is authorized by the record walk. -/
structure ReadsRun {env : ExecEnv} (d : DeployedSparse env) (c : Call) (t₀ t : TxnCtx) (instr : InstrInfo)
    (key : Nat → Dg) (mark : Dg → Option Word) (ws : List Nat) where
  entry : Entry d c t instr
  charged : FeeCharged t₀ t 0 feeW.toNat
  keys : t.keys = t₀.keys
  payer : 0 ∈ ws
  distinct : ws.Nodup
  covers : Covers instr ws
  addresses : ∀ i ∈ ws, t.keys[i]? = some (pubkeyOfDg (key i))
  present : ∀ i ∈ ws, i < t₀.accounts.size
  walk : Walk t instr (c.output (d.buffer t instr))
  ordinary : ∀ i ∈ ws, (acct t₀ i).executable = false ∧ (acct walk.result i).executable = false
  rent : ∀ i ∈ ws, (mark (key i)).isSome = true →
    let a := acct t i
    let b := acct walk.result i
    (b.owner = Pubkey.zero ∧ b.data.size = 0) ∨ gone a b = true ∨
      2575 * (b.data.size + 128) ≤ b.lamports ∨
      (a.data.size = b.data.size ∧ a.lamports ≤ b.lamports)

namespace ReadsRun

variable {env : ExecEnv} {d : DeployedSparse env} {c : Call} {t₀ t : TxnCtx}
  {instr : InstrInfo} {key : Nat → Dg} {mark : Dg → Option Word} {ws : List Nat}
  (v : ReadsRun d c t₀ t instr key mark ws)

theorem outcome_eq {sr : Serialized} (ser : SerializedEntry d t instr sr) :
    outcome d c t instr sr.preLens =
      { txn := v.walk.result, cu := 200000 - c.cu.toNat, result := .ok () } := by
  unfold outcome
  rw [v.walk.deserialize (cfg := SerializeCfg.ofFeatures env.features) v.entry.legacy.noVas ser.preLens]
  rfl

def items (H : Comp) : List EvItem :=
  ws.map fun i =>
    let r := readingOf H (key i) (mark (key i))
    .write (key i) (some (r.account (acct t₀ i))) (r.account (ledgerAfter (acct t i) (acct v.walk.result i)))

def statement (H : Comp) (tx : Dg) (slot : Word) :=
  stOf tx slot feeW (.posted :: v.items H)

private theorem keepSome {α β : Type} (xs : List α) (f : α → β) :
    xs.filterMap (fun i => some (f i)) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.filterMap_cons, List.map_cons, ih]

theorem before (H : Comp) (tx : Dg) (slot : Word) :
    (v.statement H tx slot).before = ws.map fun i =>
      (wide (key i), some ((readingOf H (key i) (mark (key i))).account (acct t₀ i))) := by
  simp [statement, stOf, items, List.filterMap_cons, List.filterMap_map, Function.comp_def, EvItem.write?, keepSome]

theorem after (H : Comp) (tx : Dg) (slot : Word) :
    (v.statement H tx slot).after = ws.map fun i =>
      (wide (key i), (readingOf H (key i) (mark (key i))).account (ledgerAfter (acct t i) (acct v.walk.result i))) := by
  simp [statement, stOf, items, List.filterMap_cons, List.filterMap_map, Function.comp_def, EvItem.write?, keepSome]

/-- Compatibility condition for consumers still using a single unkeyed reading. -/
def Agrees (H : Comp) (r : Reading) : Prop :=
  ∀ i ∈ ws, let q := readingOf H (key i) (mark (key i))
    q.account (acct t₀ i) = r.account (acct t₀ i) ∧
    q.account (ledgerAfter (acct t i) (acct v.walk.result i)) = r.account (acct v.walk.result i)

end ReadsRun

#assert_std_axioms readingOf marked ordinary mint token ReadsRun.outcome_eq ReadsRun.before ReadsRun.after

end SolanaLift.SolanaSquared.SbpfGeneral
