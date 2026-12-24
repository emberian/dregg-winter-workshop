-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Exec

/-!
# A small Solana

Accounts, a slot, and the runtime's own `Svm.executeTxn` for a transaction of one instruction. So what a program does here is what the Lean semantics of the runtime says of its bytes: any `.so`, the one
that Lean writes or the one that `rustc` does.
-/

namespace ClosedWorld
open Svm

set_option autoImplicit false

abbrev Accounts := List (Pubkey × Account)

structure Chain where
  accounts : Accounts
  slot : Nat
  /-- Programs that were read and verified before. What it has changes no outcome (`Svm.Exec.executeTxn_eq`). -/
  cache : Exec.ProgramCache := ⟨.all, {}⟩

/-- The programs that are there now are kept as they are read. -/
def Chain.known (c : Chain) : Chain := { c with cache := .build .all ((c.accounts.filter (·.2.executable)).map (·.2)).toArray }

def key (n : Nat) : Pubkey := (Pubkey.ofBytes? ⟨(Array.range 32).map fun i => (n / 256 ^ i % 256).toUInt8⟩).getD default

def Chain.get (c : Chain) (k : Pubkey) : Option Account := (c.accounts.find? (·.1 == k)).map (·.2)
def Chain.put (c : Chain) (k : Pubkey) (a : Account) : Chain := { c with accounts := (k, a) :: c.accounts.filter (·.1 != k) }
def Chain.lamports (c : Chain) (k : Pubkey) : Nat := ((c.get k).map (·.lamports)).getD 0

/-- An account that an instruction names. -/
structure Named where
  key : Pubkey
  signs : Bool := false
  writes : Bool := false

def rw (k : Pubkey) : Named := ⟨k, false, true⟩
def ro (k : Pubkey) : Named := ⟨k, false, false⟩
def by_ (k : Pubkey) : Named := ⟨k, true, true⟩

def blockhash : ByteArray := ⟨Array.replicate 32 7⟩

/-- Mainnet's rent sysvar. -/
def rentData : ByteArray := ⟨#[0x0f, 0x0a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xf0, 0x3f, 0x32]⟩
def clockData (slot : Nat) : ByteArray := Bytes.le 8 slot ++ ⟨Array.replicate 24 0⟩ ++ Bytes.le 8 1000

def Chain.bank (c : Chain) : Bank where
  features := .all
  slot := c.slot
  sysvars := (({} : SysvarCache).restoreOne Pubkey.sysvarRent 1 rentData).restoreOne Pubkey.sysvarClock 1 (clockData c.slot)
  epochStakes := .unavailable
  blockhashQueue := #[(blockhash, 0)]
  account := c.get

/-- A transaction of the instructions `(program, accounts, data)`, for which `payer` pays. -/
def message (payer : Pubkey) (is : List (Pubkey × List Named × ByteArray)) : Txn :=
  let all := ⟨payer, true, true⟩ :: is.flatMap fun (p, named, _) => named ++ [ro p]
  let keys := all.foldl (fun l a => if l.contains a.key then l else l ++ [a.key]) []
  let signs k := all.any fun a => a.key == k && a.signs
  let writes k := all.any fun a => a.key == k && a.writes
  let groups := [keys.filter fun k => signs k && writes k, keys.filter fun k => signs k && !writes k, keys.filter fun k => !signs k && writes k, keys.filter fun k => !signs k && !writes k]
  let table := groups.flatten
  let at_ k := (table.idxOf? k).getD 0
  { numSignatures := (groups[0]!).length + (groups[1]!).length, numReadonlySigned := (groups[1]!).length, numReadonlyUnsigned := (groups[3]!).length, staticKeys := table.toArray
    recentBlockhash := blockhash, instrs := (is.map fun (p, named, d) => ⟨at_ p, (named.map fun a => at_ a.key).toArray, d⟩).toArray
    format := .v1 { computeUnitLimit := some 1400000, loadedAccountsDataSizeLimit := some (64 * 1024 * 1024) } }

/-- The transaction runs, and its accounts are what it left of them; or it does not, and nothing is changed. -/
def Chain.send (c : Chain) (payer : Pubkey) (is : List (Pubkey × List Named × ByteArray)) : Except String Chain :=
  match Exec.executeTxn c.cache c.bank (message payer is) with
  | .ok (.executed r none) =>
    .ok <| (r.admitted.keys.toList.zip r.after.toList).foldl (fun c (k, a) => if (c.get k).isSome || a.lamports != 0 then (if a.lamports = 0 then { c with accounts := c.accounts.filter (·.1 != k) } else c.put k a) else c) c
  | .ok o => .error s!"{repr o.error}"
  | .error _ => .error "a gap of the semantics"

/-- The address of some seeds under a program, and its bump. -/
def pda (program : Pubkey) (seeds : List ByteArray) : Pubkey × UInt8 :=
  ((List.range 256).reverse.findSome? fun b => ((Svm.derivePda program.bytes seeds.toArray (some b.toUInt8)).bind Pubkey.ofBytes?).map (·, b.toUInt8)).getD (default, 0)

end ClosedWorld
