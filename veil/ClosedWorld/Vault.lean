-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Chain
import ClosedWorld.Sign
import SolanaLift.Vault.Program
import Dsig.Emit.TurboShake
import Svm.Spec.Crypto.Keccak256

/-!
# The vault, searched

The bytes of a vault program, run by `Svm.executeTxn`, in rounds. In each round strangers send what they like, and then a settler takes as many of the entries that wait as its proof has room for and
settles them, `pace` slots after its last batch. What is looked for is a round in which the settler's batch is refused: from there on nothing settles.

The settler is the best there is: it has a true check of whatever batch it makes, as the program of the last proof leaves one. A vault of entries alone asks nobody else; in one with a committee
(`Terms.seats`) a quorum signs the batch's header, and the runtime checks the signatures. The ledger it runs has no programs, so it gives a message back, and as the step book has it (`stuckOf`), the proof then
leaves a claim: that the message could not run. The account in which claims are shown is laid out as the instructions of `SolanaLift.Shown` leave it.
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
/-- Four words of a state made of eight: TurboSHAKE256 of 64 bytes, 32 of them, a word at a time. A search asks it some hundred thousand times. -/
def turbo8 (a b c d e f g h : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let s := Dsig.Emit.keccakP12 { a00 := a, a01 := b, a02 := c, a03 := d, a04 := e, a05 := f, a06 := g, a07 := h, a08 := 0x1F, a16 := 0x8000000000000000 }
  (s.a00, s.a01, s.a02, s.a03)
def word_ (b : B) (o : Nat) : UInt64 := (List.range 8).foldr (fun i n => n <<< 8 ||| (b.get! (o + i)).toUInt64) 0
def bytes_ (x : UInt64) (b : B) : B := (List.range 8).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b
/-- The ledger's compression of two digests (`turbo`, in bytes). The program computes it too, and refuses a batch whose digests are others. -/
def turbo (a b : B) : B :=
  let (w, x, y, z) := turbo8 (word_ a 0) (word_ a 8) (word_ a 16) (word_ a 24) (word_ b 0) (word_ b 8) (word_ b 16) (word_ b 24)
  bytes_ z (bytes_ y (bytes_ x (bytes_ w .empty)))
#guard (let (a, b) := (⟨Array.range 32 |>.map (·.toUInt8)⟩, ⟨Array.range 32 |>.map fun i => (255 - 7 * i).toUInt8⟩); turbo a b == Dsig.Emit.turboShake256 (a ++ b) 0x1F 32)
def small (n : Nat) : B := u64 n ++ zeros 24

/-! ## Who and what there is -/

def program := key 97
def checker := key 98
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

/-- How a vault is opened, and how a settler goes about it. -/
structure Terms where
  window : Nat
  /-- Slots between two entries; none for a program from before there was a gap. -/
  gap : Option Nat
  /-- Entries that a batch has room for, and the slots between two batches. -/
  room : Nat
  pace : Nat
  /-- The committee: how many may be corrupt, how many sign, and who sits in it. Without one the vault is of entries alone. -/
  corrupt : Nat := 0
  quorum : Nat := 0
  seats : List Sign.Signer := []
  /-- Slots in which a sealed entry can be opened, and who can. None is sealed where there are none. -/
  waits : Nat := 0
  holders : List Sign.Signer := []
  /-- Slots past the lease, without which a vault does not end. -/
  wind : Nat := 100

def rosterOf (l : List Sign.Signer) : B := l.foldl (fun b s => b ++ s.key) .empty

def wallet (n : Nat) : Account := ⟨n, .empty, system, false⟩

def genesis (elf : B) : Chain :=
  let token : B := mint.bytes ++ vault.bytes ++ zeros 44 ++ ⟨#[1]⟩ ++ zeros 56
  ({ accounts := [(program, ⟨10 ^ 10, elf, Pubkey.bpfLoader, true⟩), (settler, wallet (10 ^ 13)), (stranger, wallet (10 ^ 13)), (authority, wallet (10 ^ 13)), (system, ⟨1, text "system_program", Pubkey.nativeLoader, true⟩),
    (Pubkey.ed25519Precompile, ⟨1, .empty, Pubkey.nativeLoader, true⟩),
    (bonds, ⟨2039280, token, (Pubkey.ofBytes? (tokenKey.foldl (fun b w => b ++ u64 w.toNat) .empty)).getD default, false⟩)], slot := 1000 : Chain }).known

/-- A vault over the ledger with the root `state`. -/
def openData (t : Terms) (state : B := zeros 32) : B :=
  let committee := if t.seats.isEmpty then zeros 116 else zeros 72 ++ keccak [text "SSQMEMB1", rosterOf t.seats] ++ Bytes.le 4 t.seats.length ++ Bytes.le 4 t.corrupt ++ Bytes.le 4 t.quorum
  let queue := if t.waits = 0 then zeros 42 else u64 t.waits ++ keccak [text "SSQHOLD1", rosterOf t.holders] ++ ⟨#[t.holders.length.toUInt8, t.holders.length.toUInt8]⟩
  ⟨#[32]⟩ ++ zeros 32 ++ mint.bytes ++ (state ++ zeros 18) ++ committee ++ u64 100 ++ u64 9 ++ u64 7 ++ u64 t.wind ++ keccak [text "SSQKEYS1", instance_, checkKey] ++ u64 t.window ++
    (queue ++ ⟨#[if t.seats.isEmpty then 1 else 0]⟩) ++ u64 0 ++ u64 1 ++ (match t.gap with | some g => u64 g | none => .empty)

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

/-- Which of its calls was refused. The number that the program ends with is one more than that of the check (`refusal`). -/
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

/-- One transaction: what it is, who pays its fee, and its instructions. -/
structure Sent_ where
  what : String
  payer : Pubkey
  is : List (Pubkey × List Named × B)

def Sent_.go (c : Chain) (x : Sent_) : Except String Chain := labelled x.what (c.send x.payer x.is)

/-- The tip of the ledger's chain with one block more, in this slot (`Samasika.Checkpoint`): how many blocks there are, the last one's slot, and how many are in its sub-window and in each of the ten before. A vault of
entries alone has no chain. -/
def nextTip (c : Chain) : B :=
  let old := (Chain.data c vault).extract vTip (vTip + 38)
  if (Chain.data c vault).get! vEntries = 1 then old else
  let slot := (c.slot - field c vGenesis) / field c vSlotLen
  let on := slot / 2 ^ 14 - word64 old 8 / 2 ^ 14
  let count (i : Nat) : Nat := (if i < on then 0 else (old.get! (16 + 2 * (i - on))).toNat + 256 * (old.get! (17 + 2 * (i - on))).toNat) + (if i = 0 then 1 else 0)
  (List.range 11).foldl (fun b i => b ++ Bytes.le 2 (count i)) (u64 (word64 old 0 + 1) ++ u64 slot)

/-- The header of the next batch, which takes `n` entries in and pays `outs`, in the order in which a check is told them. -/
def headerOf (c : Chain) (n : Nat) (outs : List Crossed) (post : B) : B :=
  let (inbox, seq) := (field c vInbox, field c vSeq)
  let v := Chain.data c vault
  let chain := if n = 0 then v.extract vInboxChain (vInboxChain + 32) else (Chain.data c (entryAt (inbox + n - 1))).extract dChain (dChain + 32)
  let total := (outs.map (·.n)).foldl (· + ·) 0
  vault.bytes ++ u64 0 ++ u64 seq ++ v.extract vState (vState + 50) ++ (post ++ zeros 18) ++ zeros 144 ++ u64 (inbox + n) ++ chain ++ exitsRootOf seq outs ++ u64 total ++ nextTip c ++
    v.extract vLastBatch (vLastBatch + 32)

/-- What a member of the committee signs of a header. -/
def certOf (header : B) : B := text "SSQCERT1" ++ keccak [text "SSQHEAD3", header]

/-- What `who` sends to settle such a batch: the accounts that have a true check of it and its claims, and the transactions. `signed` sign the header, where there is a committee. -/
def settlement (t : Terms) (c : Chain) (b : Batch) (who : Pubkey) (signed : List Sign.Signer) : Chain × List Sent_ :=
  let (inbox, seq) := (field c vInbox, field c vSeq)
  let n := b.ins.length
  let pre := dg (Chain.data c vault) vState
  -- In the order in which they are told: one that gives an entry back right after that entry.
  let backs := (List.range n).filterMap fun i => backOf b.outs (inbox + i)
  let rest := b.outs.filter fun x => !backs.any (·.words == x.words)
  let outs := backs ++ rest
  -- The claims: of each message given back, that it could not run.
  let calls := b.ins.filter fun (e : Crossed) => e.kind == kCall
  let claims := calls.foldl (fun h e => turbo (turbo h e.data) pre) (zeros 32)
  let statement := fixed ++ pre ++ zeros (8 * 3) ++ b.post ++ instance_ ++ u64 n ++ claims ++ chained 1 b.ins ++ chained 2 outs
  let c := c.put said ⟨10 ^ 7, u64 2 ++ circuit ++ zeros 64 ++ who.bytes ++ statement ++ zeros 256, checker, false⟩
  let c := c.put check ⟨10 ^ 9, zeros (8 * checkWords), program, false⟩
  -- The claims it leaves, as `claim_run::Head` has them when each is shown: none is under way, and all are of calls of the queue.
  let c := if calls.isEmpty then c else c.put claimsAt ⟨10 ^ 9, text "SSQCLM02" ++ who.bytes ++ vault.bytes ++ instance_ ++ claims ++ u64 calls.length ++ zeros 30000, program, false⟩
  let ofCheck := [by_ who, ro vault, rw check]
  let one (what : String) (accounts : List Named) (data : B) : Sent_ := ⟨what, who, [(program, accounts, data)]⟩
  let told (kind : UInt8) (x : Crossed) := one s!"CHECK_FLOWS {kind}" ofCheck (⟨#[49, kind]⟩ ++ x.words)
  let flows := b.ins.zipIdx.flatMap (fun (e, i) => told 1 e :: ((backOf b.outs (inbox + i)).map (told 2)).toList) ++ rest.map (told 2)
  let header := headerOf c n outs b.post
  let accounts := [by_ who, rw vault, rw (batchAt seq), ro (entryAt (inbox + n - 1)), ro (entryAt (inbox + n)), ro Pubkey.sysvarInstructions, ro system, ro check]
  let last := if t.seats.isEmpty then [(program, accounts, ⟨#[34]⟩ ++ header)]
    else [(Pubkey.ed25519Precompile, [], Sign.shown (signed.map (·, certOf header))), (program, accounts, ⟨#[34]⟩ ++ header ++ ⟨#[0]⟩ ++ rosterOf t.seats)]
  (c, one "TAKE" [by_ who, ro said, rw check] ⟨#[100]⟩ :: flows ++
    [one "CHECK_SETTLE" (if calls.isEmpty then ofCheck else ofCheck ++ [ro claimsAt]) (⟨#[50]⟩ ++ checkKey), ⟨"SETTLE", who, last⟩])

/-- The accounts of a settlement that are nobody's afterwards. -/
def Chain.tidied (c : Chain) : Chain := { c with accounts := c.accounts.filter fun (k, _) => k != check && k != said && k != claimsAt }

/-- A true check of such a batch goes to the vault, with a quorum's signatures where there is a committee, and settles it. -/
def settleAs (t : Terms) (c : Chain) (b : Batch) : Except String Chain := do
  let (c, l) := settlement t c b settler (t.seats.take t.quorum)
  return Chain.tidied (← l.foldlM Sent_.go c)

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
