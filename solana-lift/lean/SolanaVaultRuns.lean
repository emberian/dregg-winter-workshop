-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Lives
import SolanaLift.Vault.Witness

/-!
# The specification of Solana's runtime runs the vault that Lean emits

`lake exe solana-vault-runs` builds the vault's file and has `Svm.executeTopLevel` run four instructions of it, one after another on the accounts that the one before left: a vault is opened, takes an entry of five lamports, ends because nobody
settled, and gives the five back. It says what each cost, and fails when one is refused, when the five do not arrive, or when the specification's loader does not read the file as the proofs do (`Ran.Alike`). `Ran.life_of_history` is about
such transactions; this is that there are some.
-/

open SolanaLift SolanaLift.Ran SolanaLift.Vault PanZk.Zkvm.SolanaSquared.Book Svm

namespace SolanaVaultRuns

/-- Every feature, but that accounts are regions of their own. -/
def older : FeatureSet := { FeatureSet.all with active := fun g => g != .virtual_address_space_adjustments && FeatureSet.all.active g }
def bB (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def find (I : Pubkey) (seeds : List (List UInt8)) : Pubkey := ((search (dgK I) seeds).map fun x => keyOfDg x.1).getD Pubkey.systemProgram

def prog : Pubkey := keyOfDg ⟨9, 9, 9, 9⟩
/-- The vault's address and its first entry's, as the specification derives them. -/
def vault : Pubkey := find prog [tagB "SSQVAULT", dgB openerK, List.replicate 32 0]
def entry : Pubkey := find prog [tagB "SSQDEPST", vault.bytes.data.toList, leB 8 0]
def bond : Pubkey := keyOfDg bondK
def bondBytes : List UInt8 := List.replicate 32 0 ++ (dgB (dgK vault) ++ (List.replicate 44 0 ++ ([1] ++ List.replicate 56 0)))

def keys : Array Pubkey := #[keyOfDg openerK, keyOfDg senderK, vault, entry, keyOfDg backK, bond, Pubkey.systemProgram, prog]
def wr : Array Bool := #[true, true, true, true, true, false, false, false]
/-- The table of a transaction that names them all: two people with lamports, the bonds' account, the System program, and the program with its file. -/
def table (elf : ByteArray) : TxnCtx :=
  let a (o : Pubkey) (n : Nat) (d : ByteArray) (x : Bool) : Account := { lamports := n, data := d, owner := o, executable := x }
  let s := Pubkey.systemProgram
  { keys, accounts := #[a s (2^40) .empty false, a s (2^40) .empty false, a s 0 .empty false, a s 0 .empty false, a s 0 .empty false, a (keyOfDg tokenK) 10000000 (bB bondBytes) false, a Pubkey.nativeLoader 1 .empty true, a Pubkey.bpfLoader 100 elf true] }

def envAt (slot : Nat) : ExecEnv :=
  { features := older, sysvars := ((({} : SysvarCache).restoreOne Pubkey.sysvarClock 1 (⟨slot, 0, 0, 0, 0⟩ : ClockSysvar).encode).restoreOne Pubkey.sysvarRent 1 ((⟨3480, 0x4000000000000000, 50⟩ : RentSysvar).encode)), epochStakes := .unavailable, slot }
def ins (accts : List (Nat × Bool × Bool)) (data : List UInt8) : InstrInfo :=
  { programIdx := 7, accounts := (accts.map fun (i, w, s) => { indexInTxn := i, indexInCaller := i, isWritable := w, isSigner := s : InstrAccount }).toArray, data := bB data }

def outcome (o : InstrOutcome) : String := match o.result with
  | .ok () => "taken"
  | .error (.gap _) => "not modelled"
  | .error (.failed e) => s!"refused, {repr e}"

def units : Nat := 1400000

/-- One instruction more, or a stop. -/
def next (name : String) (slot : Nat) (t : TxnCtx) (i : InstrInfo) : IO TxnCtx := do
  let o := executeTopLevel (envAt slot) t i units 0
  IO.println s!"{name}: {outcome o}, {units - o.cu} units"
  match o.result with
  | .ok () => return o.txn
  | _ => throw (IO.userError s!"{name} is not taken")

def run : IO Unit := do
  let .ok out := SolanaLift.Vault.build | throw (IO.userError "the vault is not built")
  unless Alike older out do throw (IO.userError "the specification's loader reads the file otherwise than the proofs do")
  IO.println s!"the file has {out.elf.size} bytes, and is read as the proofs read it"
  let t ← next "open" 1 (table out.elf) (ins [(0, true, true), (2, true, false), (5, false, false), (6, false, false)] (openTerms ⟨1, 2, 3, 4⟩))
  let t ← next "deposit" 2 t (ins [(1, true, true), (2, true, false), (3, true, false), (6, false, false)] (depositData 5 Dg.zero backK))
  let t ← next "freeze" 4 t (ins [(2, true, false)] freezeData)
  let t ← next "reclaim" 5 t (ins [(2, true, false), (3, true, false), (4, true, false), (1, true, false)] reclaimData)
  unless (t.accounts[4]?.map (·.lamports)) == some 5 do throw (IO.userError "the five lamports did not come back")
  IO.println "the five lamports came back"

end SolanaVaultRuns

def main : IO Unit := SolanaVaultRuns.run
