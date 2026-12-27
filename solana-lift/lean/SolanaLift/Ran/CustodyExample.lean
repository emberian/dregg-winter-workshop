-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CustodyAdmission

/-!
# Exercise the custody checks on the emitted vault

The token image is supplied by solana-token-frames after its digest check.
Start with an empty vault address and deposit both lamports and tokens.
The first Token-2022 deposit needs GetAccountDataSize, its return data,
InitializeAccount3 and TransferChecked. Settlement creates an outbox.

This fixture supplies the verifier-owned receipt. It tests the invocation
and replay checks, without running a verifier or constructing a proof of
the historical bank and signer premises.
-/

namespace SolanaLift.Ran.CustodyExample
open Svm

set_option autoImplicit false

private def key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩
private def pid := key 91
private def payer := key 6
private def mint := key 12
private def decider := key 13
private def circuit := (key 37).bytes

private def pda (name : String) (parts : List ByteArray) :=
  ((Ran.search (dgK pid) ((name.toUTF8 :: parts).map (·.data.toList))).map
    fun p => keyOfDg p.1).getD Pubkey.systemProgram

private def vault := pda "SSQVAULT" [payer.bytes, Bytes.zeros 32]
private def record (i : Nat) := pda "SSQINBOX" [vault.bytes, Bytes.u64le i]
private def reserve := pda "SSQRESRV" [vault.bytes, mint.bytes]
private def outbox := pda "SSQOUTBX" [vault.bytes, Bytes.u64le 0]
private def pin := Crypto.Keccak256.hash ("SSQVVK01".toUTF8 ++ decider.bytes ++ circuit ++ vault.bytes)

private def environment (slot : Nat) (mapped : Bool) : ExecEnv :=
  let clock := (⟨slot, 0, 0, 0, 0⟩ : ClockSysvar).encode
  let rent := (⟨3480, 0x4000000000000000, 50⟩ : RentSysvar).encode
  { features := { active := fun g => (mapped || g != .virtual_address_space_adjustments) && FeatureSet.all.active g }
    sysvars := (({} : SysvarCache).restoreOne .sysvarClock 1 clock).restoreOne .sysvarRent 1 rent
    epochStakes := .unavailable, slot }

private def init := ByteArray.mk #[1] ++ Bytes.zeros 32 ++ decider.bytes ++ Bytes.zeros 32 ++
  pin ++ (key 201).bytes ++ Bytes.zeros 96 ++ Bytes.u64le 100 ++ Bytes.u64le 1 ++ Bytes.u64le 20

private def enqueue (spl : Bool) := ByteArray.mk #[2] ++ (if spl then mint.bytes else Bytes.zeros 32) ++
  Bytes.u64le (if spl then 125 else 51) ++ payer.bytes ++ (key 55).bytes ++ Bytes.zeros 4 ++
  ByteArray.mk #[if spl then 6 else 0, 0, 0, 0]

private def receipt (chain : ByteArray) :=
  Bytes.u64le 2 ++ circuit ++ Bytes.zeros 96 ++ vault.bytes ++ Bytes.zeros 32 ++ (key 84).bytes ++
  Bytes.zeros 32 ++ (key 56).bytes ++ Bytes.u64le 1 ++ Bytes.u64le 17 ++ Bytes.zeros 32 ++ chain ++
  Bytes.u64le 2 ++ Bytes.u64le 6 ++ Bytes.zeros 56

private def blank : Account := ⟨0, .empty, .systemProgram, false⟩

private def table (elf tokenElf : ByteArray) (token : Pubkey) : TxnCtx :=
  let mintData := Bytes.le 4 1 ++ payer.bytes ++ Bytes.u64le 1000000 ++ ByteArray.mk #[6, 1] ++ Bytes.zeros 36
  let src := (mint.bytes ++ payer.bytes ++ Bytes.u64le 1000 ++ Bytes.zeros 93).set! 108 1
  { keys := #[payer, vault, record 0, record 1, key 7, reserve, outbox, .systemProgram, mint, token, key 42, pid]
    accounts := #[⟨2^40, .empty, .systemProgram, false⟩, blank, blank, blank, ⟨2039280, src, token, false⟩,
      blank, blank, ⟨1, .empty, .nativeLoader, true⟩, ⟨1461600, mintData, token, false⟩,
      ⟨100, tokenElf, .bpfLoader, true⟩, blank, ⟨100, elf, .bpfLoader, true⟩] }

private def writable := #[true, true, true, true, true, true, true, false, false, false, false, false]
private def budget : Nat := 1400000

private def tx (t : TxnCtx) (ix : CompiledInstr) : Txn := ⟨⟨1, 0, 5, t.keys, Bytes.zeros 32, #[ix]⟩, .legacy⟩

private def run (t : TxnCtx) (slot : Nat) (ci : CompiledInstr) (mapped : Bool) :=
  runInstructions (environment slot mapped) (tx t ci) writable {t with trace := #[]} budget 0 1

/-- Check both layouts against one another, then reconstruct the copied
course from the input alone. Require both the same output accounts and
the complete expected list of token operations. -/
private def checked (name : String) (t : TxnCtx) (slot : Nat) (ci : CompiledInstr)
    (tags : List UInt64) : Except String TxnCtx := do
  let old := environment slot false
  let a := run t slot ci false
  unless a.status = .ok () do throw s!"{name} failed in copied layout with {repr a.status}"
  let b := run t slot ci true
  unless b.status = .ok () do throw s!"{name} failed in mapped layout with {repr b.status}"
  unless a.txn.accounts = b.txn.accounts do throw s!"{name} account mismatch between layouts"
  let ix := (tx t ci).instrInfo writable ci
  let .ok u := (({t with trace := #[]} : TxnCtx).beginTopLevel ix 0).push ix | throw "push failed"
  let t' := {u with returnData := {}}
  let some (rp, false) := old.bpfTarget? t' ix | throw "no vault program"
  let .ok sr := serializeParameters (.ofFeatures old.features) t' ix false | throw "no serialized input"
  let c : Course := ⟨old, maxInstructionStackDepth - 1, t', ix, budget, rp, sr⟩
  unless c.done.result = .ok () && c.done.txn.accounts = a.txn.accounts do throw s!"{name} course mismatch"
  let result := Custody.check c
  unless result = some tags do throw s!"{name} expected {repr tags}, got {repr result}"
  return a.txn

def exercise (tokenElf : ByteArray) (token : Pubkey) : Except String (List UInt64) := do
  let .ok image := Vault.Clean.build | throw "vault did not build"
  unless Alike (environment 1 false).features image do throw "SVM and emitter disagree on the vault image"
  let tags : List UInt64 := if token = .tokenProgram then [18, 12] else [21, 18, 12]
  let t ← checked "initialize" (table image.elf tokenElf token) 1 ⟨11, #[0, 1, 7], init⟩ []
  let t ← checked "native deposit" t 2 ⟨11, #[0, 1, 2, 7], enqueue false⟩ []
  let t ← checked "token deposit" t 3 ⟨11, #[0, 1, 3, 7, 4, 8, 5, 9], enqueue true⟩ tags
  let v := t.accounts.getD 1 default
  let chain := v.data.extract 320 352
  let t := t.setAccount 10 ⟨10000000, receipt chain, decider, false⟩
  let settle : CompiledInstr := ⟨11, #[0, 1, 10, 6, 7, 3, 2], ByteArray.mk #[3]⟩
  let u ← checked "forced settlement" t 6 settle []
  let new := u.accounts.getD 1 default
  let field := fun (a : Account) o => loadLE a.data o 8
  unless field v 304 = 0 && field v 352 = 0 && field v 400 = 51 &&
      field new 304 = 1 && field new 352 = 2 && field new 400 = 34 && new.lamports = v.lamports &&
      field (u.accounts.getD 5 default) 64 = 125 && (u.accounts.getD 6 default).data.size = 344 do
    throw "settlement accounting mismatch"
  for mapped in [false, true] do
    let status := (run u 7 settle mapped).status
    unless status = .fail (0, .custom (Vault.refusal 311).toUInt32) do
      throw s!"expected a root mismatch on replay, got {repr status}"
  return tags

end SolanaLift.Ran.CustodyExample
