-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Chain
import SolanaLift.Vault.Program
import Dsig.Emit.TurboShake
import Svm.Spec.Crypto.Keccak256

/-!
# The vault, searched

The bytes of a vault program, run by `Svm.executeTxn`, in rounds. In each round strangers send what they like, and then a settler takes as many of the entries that wait as its proof has room for and
settles them, `pace` slots after its last batch. What is looked for is a round in which the settler's batch is refused: from there on nothing settles.

The settler is the best there is: it has a true check of whatever batch it makes, as the program of the last proof leaves one, and no committee to ask (a vault of entries alone). The ledger it runs has no
programs, so it gives a message back, and as the step book has it (`stuckOf`), the proof then leaves a claim: that the message could not run. It brings that claim to nobody, as the network of 2026-12-23 did, and
as the Lean program has no instruction for.
-/

namespace ClosedWorld.Vault
open Svm SolanaLift.Vault SolanaLift.Vault.Life SolanaLift.Vault.Settle

set_option autoImplicit false

abbrev B := ByteArray
def u64 (n : Nat) : B := Bytes.le 8 n
def text (s : String) : B := s.toUTF8
def zeros (n : Nat) : B := ⟨Array.replicate n 0⟩
def keccak (l : List B) : B := Crypto.Keccak256.hash (l.foldl (· ++ ·) .empty)
def word64 (b : B) (at_ : Nat) : Nat := (List.range 8).foldr (fun i n => 256 * n + (b.get! (at_ + i)).toNat) 0
/-- 32 bytes there. -/
def dg (b : B) (at_ : Nat := 0) : B := b.extract at_ (at_ + 32)
/-- The ledger's compression of two digests (`turbo`, in bytes). The program computes it too, and refuses a batch whose digests are others. -/
def turbo (a b : B) : B := Dsig.Emit.turboShake256 (a ++ b) 0x1F 32
def small (n : Nat) : B := u64 n ++ zeros 24

/-! ## Who and what there is -/

def program := key 97
def checker := key 98
def shower := key 99
def settler := key 3
def stranger := key 2
def authority := key 4
def circuit : B := (key 42).bytes
def instance_ : B := (key 77).bytes
def system := Pubkey.systemProgram
def mint := key 55
def bonds := key 56
def said := key 57
def check := key 58
def claimsAt := key 59

def vaultAt : Pubkey × UInt8 := pda program [text "SSQVAULT", authority.bytes, zeros 32]
def vault := vaultAt.1
def entryAt (i : Nat) : Pubkey := (pda program [text "SSQDEPST", vault.bytes, u64 i]).1
def batchAt (i : Nat) : Pubkey := (pda program [text "SSQBATCH", vault.bytes, u64 i]).1

/-- The first words of a true statement: a run from the start that ended well. No proof may choose them, so they are in the key, with the tenth. -/
def fixed : B := zeros 24 ++ u64 (2 ^ 32)

/-- The key that `take` gives the check of this circuit, and what a vault that settles by it names. -/
def checkKey : B := keccak [text "SSQLAST1", checker.bytes, circuit, fixed, u64 0]
/-- The keys that the vault settles by: of the proofs, and the program that shows what claims they leave. -/
def keysOf (shows : Pubkey) : B := checkKey ++ shows.bytes

/-- How a vault is opened, and how a settler goes about it. -/
structure Terms where
  window : Nat
  /-- Slots between two entries; none for a program from before there was a gap. -/
  gap : Option Nat
  /-- Entries that a batch has room for, and the slots between two batches. -/
  room : Nat
  pace : Nat
  /-- The program whose accounts of claims the vault takes: another, or for a vault program that shows them itself that one. -/
  shows : Pubkey

def wallet (n : Nat) : Account := ⟨n, .empty, system, false⟩

def genesis (elf : B) : Chain :=
  let token : B := mint.bytes ++ vault.bytes ++ zeros 44 ++ ⟨#[1]⟩ ++ zeros 56
  ({ accounts := [(program, ⟨10 ^ 10, elf, Pubkey.bpfLoader, true⟩), (settler, wallet (10 ^ 13)), (stranger, wallet (10 ^ 13)), (authority, wallet (10 ^ 13)), (system, ⟨1, text "system_program", Pubkey.nativeLoader, true⟩),
    (bonds, ⟨2039280, token, (Pubkey.ofBytes? (tokenKey.foldl (fun b w => b ++ u64 w.toNat) .empty)).getD default, false⟩)], slot := 1000 : Chain }).known

/-- The first state, and the slots past the lease, without which a vault does not end. -/
def openDataAt (state : B) (wind : Nat) (t : Terms) : B :=
  ⟨#[32]⟩ ++ zeros 32 ++ mint.bytes ++ (state ++ zeros 18) ++ zeros 116 ++ u64 100 ++ u64 9 ++ u64 7 ++ u64 wind ++ keccak [text "SSQKEYS1", instance_, keysOf t.shows] ++ u64 t.window ++ (zeros 42 ++ ⟨#[1]⟩) ++ u64 0 ++ u64 1 ++
    (match t.gap with | some g => u64 g | none => .empty)
def openData : Terms → B := openDataAt (zeros 32) 100

def opened (elf : B) (t : Terms) : Except String Chain :=
  (genesis elf).send authority [(program, [by_ authority, rw vault, ro bonds, ro system], openData t)]

/-! ## The vault's words -/

def Chain.data (c : Chain) (k : Pubkey) : B := ((c.get k).map (·.data)).getD .empty
def field (c : Chain) (o : Nat) : Nat := word64 (Chain.data c vault) o

/-! ## Strangers -/

/-- What a stranger sends: some deposits of a lamport, or a message. -/
inductive Sent where
  | deposits (n : Nat)
  | message

def deposit (c : Chain) : Except String Chain :=
  c.send stranger [(program, [by_ stranger, rw vault, rw (entryAt (field c vDeposits)), ro system], ⟨#[33]⟩ ++ u64 1 ++ stranger.bytes ++ zeros 18)]

/-- A message with one signer, two keys and no instruction. -/
def post (c : Chain) : Except String Chain :=
  let m : B := ⟨#[1, 0, 1, 2]⟩ ++ stranger.bytes ++ system.bytes ++ blockhash ++ ⟨#[0]⟩
  c.send stranger [(program, [by_ stranger, rw vault, rw (entryAt (field c vDeposits)), ro system, by_ stranger], ⟨#[80]⟩ ++ u64 5 ++ stranger.bytes ++ m)]

/-- Which of its calls was refused. -/
def labelled (what : String) : Except String Chain → Except String Chain
  | .ok c => .ok c
  | .error e => .error s!"{what}: {e}"

def Sent.go (c : Chain) : Sent → Except String Chain
  | .deposits n => (List.range n).foldlM (fun c _ => deposit c) c
  | .message => post c

/-! ## A batch -/

structure Crossed where
  to : B
  n : Nat
  kind : Nat
  data : B

def Crossed.words (x : Crossed) : B := x.to ++ u64 x.n ++ u64 x.kind ++ x.data
/-- The ledger's chain of what crosses. -/
def chained (k : Nat) (l : List Crossed) : B :=
  l.foldl (fun h x => turbo (turbo (turbo h x.to) x.data) (u64 k ++ u64 x.n ++ u64 x.kind ++ u64 0)) (zeros 32)

def entryOf (c : Chain) (i : Nat) : Crossed :=
  let r := Chain.data c (entryAt i)
  ⟨dg r dTo, word64 r dAmount, word64 r dKind, dg r dData⟩

/-- The root of the batch's exits. -/
def exitsRootOf (seq : Nat) (es : List Crossed) : B :=
  let leaves := es.zipIdx.map fun (e, i) => keccak [text "SSQEXIT2", vault.bytes, u64 seq, Bytes.le 4 i, e.to, u64 e.n, u64 e.kind, e.data]
  ((List.range 8).foldl (fun (l, z) _ =>
    let up := (List.range ((l.length + 1) / 2)).map fun i => keccak [text "SSQENOD1", l.getD (2 * i) z, l.getD (2 * i + 1) z]
    (up, keccak [text "SSQENOD1", z, z])) (leaves, zeros 32) |> fun (l, z) => l.getD 0 z)

/-- What a batch did: the entries that it took in, what it paid, and the ledger's state after it. -/
structure Batch where
  ins : List Crossed
  /-- What gives an entry back is where the entry is (`backOf`). -/
  outs : List Crossed
  post : B

/-- The exit that gives back the entry number `i`. -/
def backOf (outs : List Crossed) (i : Nat) : Option Crossed := outs.find? fun x => x.kind == kBack && x.data == small i

/-- A true check of such a batch goes to the vault, and settles it. -/
def settleAs (t : Terms) (c : Chain) (b : Batch) : Except String Chain := do
  let (inbox, seq) := (field c vInbox, field c vSeq)
  let n := b.ins.length
  let pre := dg (Chain.data c vault) vState
  -- In the order in which they are told: one that gives an entry back right after that entry.
  let backs := (List.range n).filterMap fun i => backOf b.outs (inbox + i)
  let outs := backs ++ b.outs.filter fun x => !backs.any (·.words == x.words)
  -- The claims: of each message given back, that it could not run.
  let calls := b.ins.filter fun (e : Crossed) => e.kind == kCall
  let claims := calls.foldl (fun h e => turbo (turbo h e.data) pre) (zeros 32)
  let statement := fixed ++ pre ++ zeros (8 * 3) ++ b.post ++ instance_ ++ u64 n ++ claims ++ chained 1 b.ins ++ chained 2 outs
  let c := c.put said ⟨10 ^ 7, u64 2 ++ circuit ++ zeros 64 ++ settler.bytes ++ statement ++ zeros 256, checker, false⟩
  let c := c.put check ⟨10 ^ 9, zeros (8 * checkWords), program, false⟩
  let ofCheck := [by_ settler, ro vault, rw check]
  let c ← labelled "TAKE" <| c.send settler [(program, [by_ settler, ro said, rw check], ⟨#[100]⟩)]
  let told (kind : UInt8) (c : Chain) (x : Crossed) := labelled s!"CHECK_FLOWS {kind}" <| c.send settler [(program, ofCheck, ⟨#[49, kind]⟩ ++ x.words)]
  let c ← b.ins.zipIdx.foldlM (fun c (e, i) => do
    let c ← told 1 c e
    match backOf b.outs (inbox + i) with
    | some x => told 2 c x
    | none => return c) c
  let c ← (outs.drop backs.length).foldlM (told 2) c
  -- The claims it leaves, as `claim_run::Head` has them when each is shown: none is under way, and all are of calls of the queue.
  let c := if calls.isEmpty then c else c.put claimsAt ⟨10 ^ 9, text "SSQCLM02" ++ settler.bytes ++ vault.bytes ++ instance_ ++ claims ++ u64 calls.length ++ zeros 30000, t.shows, false⟩
  let c ← labelled "CHECK_SETTLE" <| c.send settler [(program, if calls.isEmpty then ofCheck else ofCheck ++ [ro claimsAt], ⟨#[50]⟩ ++ keysOf t.shows)]
  let v := Chain.data c vault
  let chain := if n = 0 then v.extract vInboxChain (vInboxChain + 32) else (Chain.data c (entryAt (inbox + n - 1))).extract dChain (dChain + 32)
  let total := (outs.map (·.n)).foldl (· + ·) 0
  let header := vault.bytes ++ u64 0 ++ u64 seq ++ v.extract vState (vState + 50) ++ (b.post ++ zeros 18) ++ zeros 144 ++ u64 (inbox + n) ++ chain ++ exitsRootOf seq outs ++ u64 total ++ v.extract vTip (vTip + 38)
  let c ← labelled "SETTLE" <| c.send settler [(program, [by_ settler, rw vault, rw (batchAt seq), ro (entryAt (inbox + n - 1)), ro (entryAt (inbox + n)), ro Pubkey.sysvarInstructions, ro system, ro check], ⟨#[34]⟩ ++ header)]
  return { c with accounts := c.accounts.filter fun (k, _) => k != check && k != said && k != claimsAt }

/-- The settler takes in up to `room` of the entries that wait, and settles. A message goes back, for this ledger runs none. -/
def settle (t : Terms) (c : Chain) : Except String Chain :=
  let inbox := field c vInbox
  let n := min t.room (field c vDeposits - inbox)
  let ins := (List.range n).map fun i => entryOf c (inbox + i)
  let outs := ins.zipIdx.filterMap fun (e, i) => if e.kind = kCall then some (⟨e.to, e.n, kBack, small (inbox + i)⟩ : Crossed) else none
  if n = 0 then .ok c else settleAs t c ⟨ins, outs, turbo (dg (Chain.data c vault) vState) (chained 1 ins)⟩

/-! ## The search -/

structure World where
  c : Chain
  /-- Whether strangers have sent something in this round. -/
  sent : Bool
  /-- What the program said to the settler's last batch. -/
  refused : Option String

inductive Move where
  | send (s : Sent)
  | round

def step (t : Terms) (w : World) : Move → Option World
  | .send s => match s.go w.c with | .ok c => some { w with c, sent := true } | .error _ => none
  | .round => match settle t w.c with
    | .ok c => some ⟨{ c with slot := c.slot + t.pace }, false, none⟩
    | .error e => some { w with refused := some e }

/-- Strangers send at most once a round. -/
def moves (sends : List Sent) (w : World) : List Move :=
  if w.refused.isSome then [] else .round :: if w.sent then [] else sends.map .send

/-- What of a world the search tells apart: the vault's account and the slot; all else follows. -/
instance : Hashable World := ⟨fun w => mixHash (hash (Chain.data w.c vault)) (mixHash (hash w.c.slot) (mixHash (hash w.sent) (hash w.refused)))⟩

def tell : Move → String
  | .send (.deposits n) => s!"a stranger makes {n} deposit(s) of one lamport"
  | .send .message => "a stranger posts a message"
  | .round => "the settler's batch"

end ClosedWorld.Vault
