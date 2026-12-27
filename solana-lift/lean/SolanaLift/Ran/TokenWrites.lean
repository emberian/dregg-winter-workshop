-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Callee

/-!
# Fixed-width data writes of SPL Token instructions

Predict the account table from the instruction and the accounts *before*
dispatch. Compare it with the entire table from the SVM, including slots
outside the instruction. The authority in a token account is a field of
its data at byte 32, distinct from the program that owns the account.

This is a per-invocation certificate. The prediction covers ordinary,
delegated and wrapped SOL transfers. A different effect, for instance
a transfer fee, requires a different prediction and fails closed.
-/

namespace SolanaLift.Ran.Token
open Svm SolanaLift.Refine
set_option autoImplicit false

structure Write where
  slot : Nat
  offset : Nat
  width : Nat
  value : Nat
  lamports : Option Nat := none

private def store (slot offset width value : Nat) : Write :=
  { slot, offset, width, value }

/-- Apply bounded stores in order, looking the account up again on every
write. This also handles multiple references to the same transaction slot. -/
def applyWrites (t : TxnCtx) : List Write → Option TxnCtx
  | [] => some t
  | w :: ws =>
    match t.accounts[w.slot]? with
    | none => none
    | some a =>
      if w.offset + w.width ≤ a.data.size then
        let data := storeLE a.data w.offset w.value w.width
        applyWrites (t.setAccount w.slot { a with data, lamports := w.lamports.getD a.lamports }) ws
      else none

/-- What no predicted write changes. -/
def header (a : Account) := (a.owner, a.data.size, a.executable)

theorem applyWrites_header {t v : TxnCtx} {ws : List Write} (h : applyWrites t ws = some v)
    (j : Nat) : v.accounts[j]?.map header = t.accounts[j]?.map header := by
  induction ws generalizing t with
  | nil => simp only [applyWrites, Option.some.injEq] at h; subst v; rfl
  | cons w ws ih =>
    rw [applyWrites] at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · exact (ih h).trans (setAccount_map header ha (by simp [header]) j)
      · cases h

private def slot (ix : InstrInfo) (i : Nat) : Option Nat :=
  ix.accounts[i]?.map (·.indexInTxn)

private def balance (t : TxnCtx) (j off : Nat) : Option Nat := do
  let a ← t.accounts[j]?
  guard (off + 8 ≤ a.data.size)
  return loadLE a.data off 8

/-- Transfer, TransferChecked and Burn. Burn debits the mint supply at
byte 36 in place of crediting a second token balance. -/
private def move (t : TxnCtx) (ix : InstrInfo) (tag : UInt8) : Option (List Write) := do
  guard (ix.data.size = if tag == 12 then 10 else 9)
  let src ← slot ix 0
  let dst ← slot ix (if tag == 12 then 2 else 1)
  let n := loadLE ix.data 1 8
  let x ← balance t src 64
  guard (n ≤ x)
  if tag != 8 && src == dst then return []
  let a ← t.accounts[src]?
  let b ← t.accounts[dst]?
  guard (129 ≤ a.data.size)
  let mut extra := []
  if loadLE a.data 72 4 == 1 then
    let auth ← t.keys[← slot ix (if tag == 12 then 3 else 2)]?
    if a.data.extract 76 108 == auth.bytes then
      let allowance := loadLE a.data 121 8
      guard (n ≤ allowance)
      extra := [store src 121 8 (allowance - n)]
      if n == allowance then extra := store src 72 4 0 :: extra
  let debit := store src 64 8 (x - n)
  if tag == 8 then
    let y ← balance t dst 36
    guard (n ≤ y)
    return debit :: store dst 36 8 (y - n) :: extra
  let y ← balance t dst 64
  guard (y + n < 2^64)
  let credit := store dst 64 8 (y + n)
  if loadLE a.data 109 4 == 1 then
    guard (n ≤ a.lamports ∧ b.lamports + n < 2^64)
    return { debit with lamports := some (a.lamports - n) } ::
      { credit with lamports := some (b.lamports + n) } :: extra
  return debit :: credit :: extra

/-- Mint authority, freeze authority, account owner and close authority.
Changing the account owner also clears delegation. -/
private def authority (ix : InstrInfo) (j : Nat) : Option (List Write) := do
  guard (3 ≤ ix.data.size)
  let kind := ix.data.get! 1
  let present := ix.data.get! 2
  guard (present ≤ 1 ∧ ix.data.size = if present == 1 then 35 else 3)
  let key := if present == 1 then loadLE ix.data 3 32 else 0
  if kind == 2 then
    guard (present == 1)
    return [store j 32 32 key, store j 72 4 0, store j 121 8 0]
  guard (kind == 0 || kind == 1 || kind == 3)
  let off := if kind == 0 then 0 else if kind == 1 then 46 else 129
  let option : Write := store j off 4 present.toNat
  return if present == 1 then [option, store j (off + 4) 32 key] else [option]

/-- InitializeAccount reads the authority from the third account,
InitializeAccount3 from the instruction. Both initialize a blank account. -/
private def initializeData (t : TxnCtx) (ix : InstrInfo) (j : Nat) (tag : UInt8) :
    Option (List Write) := do
  let mint ← t.keys[← slot ix 1]?
  let owner ← if tag == 1 then do
      guard (ix.data.size = 1)
      let k ← t.keys[← slot ix 2]?
      pure (loadLE k.bytes 0 32)
    else do
      guard (ix.data.size = 33)
      pure (loadLE ix.data 1 32)
  return [store j 0 32 (loadLE mint.bytes 0 32), store j 32 32 owner, store j 108 1 1]

def predict (t : TxnCtx) (ix : InstrInfo) : Option (List Write) := do
  let tag ← ix.data.data[0]?
  let j ← slot ix 0
  match tag with
  | 3 | 8 | 12 => move t ix tag
  | 6 => authority ix j
  | 1 | 18 => initializeData t ix j tag
  | 21 => return []  -- GetAccountDataSize answers by the return data and writes nothing.
  | _ => none

/-- The executor selects the image from the actual call's table and
environment. There is no separate ELF, post-state or account list to supply. -/
def check (n : Nat) (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) (cu : Nat) : Bool :=
  match (predict t ix).bind (applyWrites t) with
  | none => false
  | some v =>
    let o := executeInstrN n env t ix cu
    decide (o.result = .ok () ∧ o.txn.accounts = v.accounts)

theorem check_sound {n : Nat} {env : ExecEnv} {t : TxnCtx} {ix : InstrInfo} {cu : Nat}
    (ok : check n env t ix cu = true) :
    (executeInstrN n env t ix cu).result = .ok () ∧
    ∀ i : Nat, (executeInstrN n env t ix cu).txn.accounts[i]?.map header =
      t.accounts[i]?.map header := by
  unfold check at ok
  split at ok
  · cases ok
  · rename_i v hv
    obtain ⟨ws, _, h⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨success, eq⟩ := of_decide_eq_true ok
    exact ⟨success, fun i => by rw [eq]; exact applyWrites_header h i⟩

/-- A nonzero burn changes two distinct words. The same supply store
cannot be applied to a mint truncated by one byte. -/
theorem burn_example :
    let a : Account := ⟨1, storeLE (Bytes.zeros 165) 64 50 8, .tokenProgram, false⟩
    let m : Account := ⟨1, storeLE (Bytes.zeros 82) 36 70 8, .tokenProgram, false⟩
    let t : TxnCtx := { accounts := #[a, m], keys := #[] }
    let ix : InstrInfo := ⟨2, #[⟨0, 0, true, false⟩, ⟨1, 1, true, false⟩],
      ByteArray.mk #[8] ++ Bytes.u64le 7⟩
    let ws := predict t ix
    ((ws.bind (applyWrites t)).map fun v =>
      (balance v 0 64, balance v 1 36)) = some (some 43, some 63) ∧
    (ws.bind (applyWrites { t with accounts := #[a, { m with data := Bytes.zeros 43 }] })).isNone = true := by
  decide +kernel

#assert_std_axioms applyWrites_header check_sound burn_example
end SolanaLift.Ran.Token
