-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Vault
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# The vault to its end, searched

The bytes of a vault program under `Svm.executeTxn`, as in `ClosedWorld.Vault`, and below it the ledger's kernel itself, `SolanaSquared.apply`, whose state is hashed as the model has it
(`SolanaSquaredBook.rootOf`, over the few places that are taken: a tree by the first 32 bits of the hash of an address, and under a leaf that more than one address has, a tree of those by the next). Two ledgers: the vault's, and an instance settled on it. An address, `nest`, crosses with its lamports, may go on into the instance, and comes
home by an exit, by what no batch took, or out of the frozen vault.

What is looked for is a state from which the vault cannot be emptied to everybody's due (`ends`). In each state that is come to, a copy of the chain is let go past the lease and frozen; then whoever cares sends
what gives an entry back, claims an exit, takes an account out of the last state or brings `nest` home, by nobody's leave, until nothing more goes through. Then the vault has its rent and nothing else,
and alice and mallory have each what they had, less what they gave the other. So a payment made twice, one to somebody else, and one that nobody can get all show, whoever's instruction made the state.

A settled batch's exits and state are the ledger's. A committee of four settles, of which three sign and one may be corrupt, and one holder opens what is sealed (`terms`).
-/

namespace ClosedWorld.Ends
open Svm hiding Account
open ClosedWorld.Vault PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book SolanaLift.Vault SolanaLift.Vault.Life SolanaLift.Vault.Crossing

set_option autoImplicit false

/-! ## Digests -/

def dgOf (b : B) (o : Nat := 0) : Dg := ⟨.ofNat _ (word64 b o), .ofNat _ (word64 b (o + 8)), .ofNat _ (word64 b (o + 16)), .ofNat _ (word64 b (o + 24))⟩
def ofDg (x : Dg) : B := x.words.foldl (fun b w => b ++ u64 w.toNat) .empty
def H (a b : Dg) : Dg :=
  let w (x : Word) : UInt64 := ⟨x⟩
  let (p, q, r, s) := turbo8 (w a.a) (w a.b) (w a.c) (w a.d) (w b.a) (w b.b) (w b.c) (w b.d)
  ⟨p.toBitVec, q.toBitVec, r.toBitVec, s.toBitVec⟩
def keyOf (k : Pubkey) : Key := wide (dgOf k.bytes)

instance : Inhabited Dg := ⟨Dg.zero⟩
def zeroAt : Array Dg := (List.range 33).foldl (fun a _ => a.push (H a.back! a.back!)) #[Dg.zero]

/-- The root of a tree with these leaves alone, `d` levels high: `treeRoot`, without the places where nothing is. -/
def sparse : Nat → List (Nat × Dg) → Dg
  | d, [] => zeroAt[d]!
  | 0, (_, x) :: _ => x
  | d + 1, l => H (sparse d (l.filter (·.1 < 2 ^ d))) (sparse d ((l.filter (·.1 ≥ 2 ^ d)).map fun (i, x) => (i - 2 ^ d, x)))

/-- What lies beside the way from the leaf `p` up. -/
def beside (l : List (Nat × Dg)) (p : Nat) : List Dg :=
  (List.range 32).map fun i => sparse i ((l.filter fun e => e.1 / 2 ^ i == (p / 2 ^ i) ^^^ 1).map fun e => (e.1 % 2 ^ i, e.2))

/-- A set of records, each by the number of its key. -/
abbrev Leaves := List (Nat × Dg)
/-- The digit number `q` of the place that the key numbered `i` has. -/
def digitOf (q i : Nat) : Nat := digit q (placeOf H i)

mutual
/-- `mapRoot`'s `level`: the root of the tree of `l` by the digit `q`, for `n` more digits after it. -/
def levelOf : Nat → Nat → Leaves → Dg
  | n, q, l => sparse 32 (((l.map fun e => digitOf q e.1).eraseDups).map fun d => (d, cellOf n (q + 1) (l.filter fun e => digitOf q e.1 == d)))
termination_by n => (n, 1)
/-- `cell`: a record alone is its digest, and more of them are a tree's after zeros. -/
def cellOf : Nat → Nat → Leaves → Dg
  | _, _, [] => Dg.zero
  | _, _, [e] => e.2
  | 0, _, _ => Dg.zero
  | n + 1, q, l => H Dg.zero (levelOf n q l)
termination_by n => (n, 0)
end
def mapOf (l : Leaves) : Dg := levelOf 7 0 l

/-- What lies beside the way of the key numbered `i`, tree by tree, the undermost last. -/
def wayOf : Nat → Nat → Leaves → Nat → List (List Dg)
  | 0, _, _, _ => []
  | n + 1, q, l, i =>
    let there := l.filter fun e => digitOf q e.1 == digitOf q i
    beside (((l.map fun e => digitOf q e.1).eraseDups).map fun d => (d, cellOf n (q + 1) (l.filter fun e => digitOf q e.1 == d))) (digitOf q i) :: if there.length ≤ 1 then [] else wayOf n (q + 1) there i

def leavesOf (s : L2State) : Leaves := s.accounts.map fun e => (slot e.1, chain H (enc e.1 e.2))
def setOf (l : List Digest) : Leaves := l.map fun x => (regNum x, chain H (regL x))
def doneRoot (s : L2State) : Dg := mapOf (setOf s.done)
def registryRoot (s : L2State) : Dg := mapOf (setOf s.registry)
/-- `rootOf`. -/
def rootOf (s : L2State) : Dg :=
  chain H [chain H [mapOf (leavesOf s), doneRoot s, ⟨w64 s.fees, w64 s.inbox, 0, 0⟩], registryRoot s, ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0⟩]

/-- What opens the record of `k`: how many trees its place is found through comes before their siblings, and the undermost is the first. -/
def openingOf (s : L2State) (k : Key) (a : Account) : B :=
  let way := wayOf 8 0 (leavesOf s) (slot k)
  let blocks (b : B) (l : List Dg) : B := l.foldl (fun b x => b ++ ofDg x) b
  way.reverse.foldl blocks (blocks (ofDg (doneRoot s) ++ ofDg (registryRoot s) ++ u64 (vaultW s.vault).toNat ++ u64 s.fees ++ u64 s.slot ++ u64 s.bondPool) (enc k a) ++ u64 way.length)

/-- The digest of an account that is away under the number `mark` (`dsig_solana_wire::crossing::marked`). -/
def marked (mark : Nat) (owner data : B) : Dg :=
  let label := text "solana-squared.guest/v1"
  dgOf (Dsig.Emit.turboShake256 (u64 label.size ++ label ++ u64 8 ++ u64 mark ++ u64 32 ++ owner ++ u64 data.size ++ data) 0x1F 50)

/-! ## Who there is -/

def alice := key 101
def mallory := key 102
/-- An address of alice's, which signs for itself. -/
def nest := key 103
/-- Who pays for what is made on the way, and has it back. -/
def carrier := settler
def nobody : B := zeros 32
def bytesAt_ := key 60
/-- Anybody has the System program make an account of a program, as long as they like and all zero: this one is the vault program's. -/
def husk := key 61

def shellOf (k : Pubkey) : Pubkey := (pda program [text "SSQSHELL", k.bytes]).1
def nestShell := shellOf nest
/-- The record that the account of an address was paid. -/
def placesOf (k : Pubkey) : Pubkey := (pda program [text "SSQESCAP", vault.bytes, k.bytes]).1

/-- The instance: its key, and its address in the vault's ledger. -/
def instVk : Digest := .ofNat _ 0x71
def instKey := key 0x1234567
def wentOf (k : Pubkey) : Pubkey := (pda program [text "SSQWENT1", vault.bytes, k.bytes]).1

/-- What was paid below the instance, which has a name of its own (`crossing::name_below`). A program that keeps no such record reads one account too many, and nothing of it. -/
def placesBelow (k : Pubkey) : Pubkey :=
  (pda program [text "SSQESCAP", ofDg (chain H [dgOf vault.bytes, dgOf instKey.bytes]), k.bytes]).1

/-- Every proof is good: what the ledger's own rules refuse is in question elsewhere (`ClosedWorld.Ledger`). -/
def be : Backend Unit := { builtin := fun _ _ => true, bytecode := fun _ _ => true, leg := fun _ _ _ => true, handover := fun _ _ _ _ _ _ => true, floor := fun _ _ _ => true }

/-- An account of the System program without data, as the ledger has it. -/
def emptyX : Digest := wide (H Dg.zero Dg.zero)

/-- An entry as it was sent. -/
structure Entry where
  e : Crossed
  back : Pubkey
  payer : Pubkey
  /-- Of an account that comes down, its digest: the queue has that hashed with whom it goes back to, and the record has it as it is. -/
  account : Option Dg
  /-- Of a sealed one, the key and the message that open it. One without them is sealed for good. -/
  secret : Option (B × B) := none

/-- Four sit in the committee, and the last of them is mallory's. -/
def seats : List Sign.Signer := [1001, 1002, 1003, 1004].map Sign.signer
def terms : Terms := { window := 50, gap := some 1, room := 2, pace := 2, corrupt := 1, quorum := 3, seats, waits := 4, holders := [Sign.signer 2001], wind := 10 }

/-- An empty address of mallory's, which signs, and that of her seat, with whose key she stakes too. -/
def burrow := key 104
def seat4 : Sign.Signer := seats[3]!
def villain : Pubkey := (Pubkey.ofBytes? seat4.key).getD default
def theirs : List Pubkey := [mallory, burrow, villain]

def depositOf (e : Entry) : Deposit where
  asset := native
  amount := e.e.n
  to := wide (dgOf e.e.to)
  call := if e.e.kind = kCall then some (wide (dgOf e.e.data)) else none
  account := e.account.map wide

def cfg (ds : List Deposit) : Config where
  bridged a := a == native
  assetOf _ := 7#64
  deposits := ds
  empty := emptyX
  place := slot
  home _ _ _ _ := keyOf instKey
  names _ := some []
  handoverTx _ _ _ := 0

/-- An exit of a settled batch. -/
structure Out where
  seq : Nat
  index : Nat
  x : Crossed
  /-- All of the batch. -/
  among : List Crossed

/-- Where `nest`'s account is below. -/
inductive Where where
  | nowhere | ledger | instance_
  deriving BEq, Hashable

structure World where
  c : Chain
  /-- What the vault had when it was opened. -/
  rent : Nat
  s : L2State
  below : L2State
  entries : List Entry
  /-- Exits for the next batch. -/
  outs : List Crossed
  paid : List Out
  /-- The two ledgers when the last batch settled, and where `nest` was. -/
  last : L2State × L2State × Where
  at_ : Where
  /-- The number that `nest` wears below. -/
  mark : Nat
  /-- What mallory gave alice, less what alice gave mallory, on the ledger as it is and as it was when the last batch settled. -/
  given : Int
  gift : Int
  refused : Option String

def lamportsAt (s : L2State) (k : Pubkey) : Nat := match get (keyOf k) s.accounts with | some (.svm n _ _) => n | _ => 0

/-! ## On Solana -/

def deposit (from_ to back : Pubkey) (n : Nat) (c : Chain) : Except String Chain :=
  c.send carrier [(program, [by_ from_, rw vault, rw (entryAt (field c vDeposits)), ro system], ⟨#[33]⟩ ++ u64 n ++ to.bytes ++ zeros 18 ++ back.bytes)]

def takeNest (c : Chain) : Except String Chain :=
  c.send carrier [(program, [by_ nest, ro nest, by_ carrier, rw nestShell, rw vault, rw (entryAt (field c vDeposits)), ro system], ⟨#[70]⟩)]

def freeze_ (c : Chain) : Except String Chain := c.send carrier [(program, [rw vault], ⟨#[60]⟩)]

/-- An instruction as somebody sends it: accounts and data. -/
structure Call where
  what : String
  accounts : List Named
  data : B

def Call.go (c : Chain) (x : Call) : Except String Chain := labelled x.what (c.send carrier [(program, x.accounts, x.data)])

/-- The path of an exit under its batch's root. -/
def claimData (o : Out) : B :=
  let leaves := o.among.zipIdx.map fun (e, i) => keccak [text "SSQEXIT2", vault.bytes, u64 o.seq, Bytes.le 4 i, e.to, u64 e.n, u64 e.kind, e.data]
  let node a b := keccak [text "SSQENOD1", a, b]
  let sibs := ((List.range 8).foldl (fun ((l, z, i, out) : List B × B × Nat × B) _ =>
    ((List.range ((l.length + 1) / 2)).map (fun j => node (l.getD (2 * j) z) (l.getD (2 * j + 1) z)), node z z, i / 2, out ++ l.getD (i ^^^ 1) z)) (leaves, zeros 32, o.index, .empty)).2.2.2
  u64 o.seq ++ Bytes.le 4 o.index ++ u64 o.x.n ++ u64 o.x.kind ++ o.x.data ++ sibs

def ownerIs (c : Chain) (k p : Pubkey) : Bool := ((c.get k).map (·.owner == p)).getD false
/-- `nest`'s own bytes when it comes home: nobody's, and none. -/
def bare : B := nobody ++ ⟨#[0]⟩

/-- `nest` out of the last state of the frozen vault. -/
def homeCall (w : World) : Option (B × Call) := do
  let (s, below, at_) := w.last
  let a ← get (keyOf nest) s.accounts
  let first := openingOf s (keyOf nest) a
  let accounts := [by_ carrier, rw vault, rw (placesOf nest), rw nest, rw nestShell, ro system, ro bytesAt_]
  let told (b : B) : B := zeros 5 ++ b
  match at_ with
  | .instance_ => do
    let i ← get (keyOf instKey) s.accounts
    let there ← get (keyOf nest) below.accounts
    let left := marked w.mark nobody .empty
    let d : B := ⟨#[1]⟩ ++ first ++ instKey.bytes ++ nobody ++ ofDg left ++ openingOf s (keyOf instKey) i ++ u64 below.inbox ++ openingOf below (keyOf nest) there ++ ⟨#[0]⟩ ++ bare
    return (told d, ⟨"ESCAPE of nest, below", accounts ++ [rw (wentOf instKey), rw (placesBelow nest)], ⟨#[74, 1]⟩ ++ Bytes.le 4 5 ++ Bytes.le 4 d.size⟩)
  | _ =>
    let d : B := ⟨#[0]⟩ ++ first ++ ⟨#[0]⟩ ++ bare
    return (told d, ⟨"ESCAPE of nest", accounts, ⟨#[74, 1]⟩ ++ Bytes.le 4 5 ++ Bytes.le 4 d.size⟩)

/-- What gives an entry back, or closes the record of one that a batch took. -/
def ofEntries (w : World) : List Call := w.entries.zipIdx.flatMap fun (e, i) =>
    let r := entryAt i
    let to := (Pubkey.ofBytes? e.e.to).getD default
    if e.e.kind = kAccount then [⟨s!"RECLAIM of an account, entry {i}", [rw vault, rw r, rw e.payer, rw to, rw (shellOf to)], ⟨#[75]⟩⟩, ⟨s!"DEPOSIT_CLOSE {i}", [rw vault, rw r, rw e.payer], ⟨#[66]⟩⟩]
    else [⟨s!"RECLAIM {i}", [rw vault, rw r, rw e.back, rw e.payer], ⟨#[61]⟩⟩, ⟨s!"DEPOSIT_CLOSE {i}", [rw vault, rw r, rw e.payer], ⟨#[66]⟩⟩]

/-- What pays the exits of settled batches. -/
def ofExits (w : World) : List Call := w.paid.flatMap fun o =>
    let batch := batchAt o.seq
    let to := (Pubkey.ofBytes? o.x.to).getD default
    -- Who paid for the batch's record has it back.
    let sponsor := (Pubkey.ofBytes? (dg (Chain.data w.c batch) bPayer)).getD carrier
    if o.x.kind = kAccount then [⟨s!"LAND {o.seq}.{o.index}", [by_ carrier, rw vault, rw batch, rw sponsor, rw nest, rw nestShell, ro system, ro system], ⟨#[72]⟩ ++ claimData o ++ bare⟩]
    else if to == nestShell then [⟨s!"LAND {o.seq}.{o.index}, given back", [by_ carrier, rw vault, rw batch, rw sponsor, rw nest, rw nestShell, ro system, ro system], ⟨#[72]⟩ ++ claimData o⟩]
    else [⟨s!"CLAIM {o.seq}.{o.index}", [rw vault, rw batch, rw to, rw sponsor], ⟨#[35]⟩ ++ claimData o⟩]

/-- What pays the accounts of the last state at their own addresses. -/
def ofAccounts (w : World) : List Call := [alice, mallory, carrier, nest].filterMap fun k => (get (keyOf k) w.last.1.accounts).bind fun a =>
    if lamportsAt w.last.1 k = 0 then none else some (⟨s!"ESCAPE of {if k == alice then "alice" else if k == mallory then "mallory" else if k == nest then "nest, plain" else "the settler"}",
      [by_ carrier, rw vault, rw (placesOf k), rw k, ro system], ⟨#[62, 0]⟩ ++ openingOf w.last.1 (keyOf k) a⟩ : Call)

/-- What brings `nest` home. -/
def ofNest (w : World) : List Call := ((homeCall w).map (·.2)).toList ++ [⟨"BACK", [rw nest, ro system, rw nestShell, rw carrier, rw carrier], ⟨#[73]⟩⟩]

/-- All that there may be to send when somebody wants what is due. -/
def dues (w : World) : List Call := ofEntries w ++ ofExits w ++ ofAccounts w ++ ofNest w

/-- The bytes that a call reads from an account are in one. -/
def stocked (w : World) : Chain := match homeCall w with
  | some (b, _) => w.c.put bytesAt_ ⟨10 ^ 9, b, system, false⟩
  | none => w.c

/-! ## The end -/

/-- What each of the two has on Solana. -/
def hasAlice (c : Chain) : Nat := c.lamports alice + c.lamports nest
def start_ : Nat := 10 ^ 13
def nestHad : Nat := 7000000

/-- The vault has its rent and nothing else, and alice and mallory what is theirs. -/
def allPaid (w : World) (c : Chain) : Bool :=
  c.lamports vault == w.rent && (hasAlice c : Int) - start_ - nestHad == w.gift && (c.lamports mallory : Int) - start_ == -w.gift && !ownerIs c nest program

/-- Everybody sends what did not go through yet, until all are paid or nothing more does. -/
def drain (w : World) : Nat → List Call → Chain → List String → Chain × List String
  | 0, _, c, said => (c, said)
  | n + 1, calls, c, _ =>
    let (c', left, said) := calls.foldl (fun (c, left, said) x => match x.go c with
      | .ok c => (c, left, said)
      | .error e => (c, left ++ [x], said ++ [(e.take 160).toString])) (c, [], [])
    if allPaid w c' || left.length == calls.length then (c', said) else drain w n left c' said

/-- The vault pays everybody out from here: nothing, or what is wrong. -/
def ends (w : World) : Option String :=
  let c := { stocked w with slot := w.c.slot + 100000 }
  let c := if (Chain.data c vault).get! vFrozen = 1 then c else (freeze_ c).toOption.getD c
  if (Chain.data c vault).get! vFrozen != 1 then some "it cannot be frozen" else
  let (c, said) := drain w 6 (dues w) c []
  let (a, m) := ((hasAlice c : Int) - start_ - nestHad, (c.lamports mallory : Int) - start_)
  if allPaid w c then none
  else some s!"the vault keeps {(c.lamports vault : Int) - w.rent}; alice has {a} more and is due {w.gift}, mallory {m} and {-w.gift}; refused: {said}"

/-! ## What anybody does -/

inductive Move where
  /-- `who` sends an entry of `n` lamports to `to`: alice (0), mallory (1), nest (2). -/
  | sends (who to : Nat) (n : Nat := 1)
  | posts
  /-- `nest` goes down. -/
  | down
  /-- On the ledger: `who` pays `to`. -/
  | pays (who to : Nat) (n : Nat := 1)
  /-- An exit. -/
  | exits (who : Nat) (n : Nat := 1)
  /-- `nest` goes on into the instance; or leaves for home. -/
  | further | homeward
  | round
  /-- Alice sends a sealed entry, which its holder can open. -/
  | seals
  /-- Some slots go by. -/
  | waits
  /-- One of `dues`, by its number, sent by anybody. -/
  | due (i : Nat)
  /-- The same with the account number `j` another, `k` of those that there are. -/
  | wrong (i j k : Nat)
  /-- The lease is over, and somebody freezes the vault. -/
  | freeze
  deriving Repr, Inhabited, BEq

def person : Nat → Pubkey | 0 => alice | 1 => mallory | _ => nest

/-- What a lamport from the one to the other gives alice, who has `nest` too: from an address of mallory's, or to one. -/
def gives (a b : Pubkey) : Int :=
  let (hers, ours) := (fun k => theirs.contains k, fun k => k == alice || k == nest)
  if hers a && ours b then 1 else if ours a && hers b then -1 else 0

def fresh (w : World) : Digest := wide (H (dgOf (u64 w.s.done.length ++ zeros 24)) (dgOf (u64 7 ++ zeros 24)))

/-- An action of the ledger that writes these and has these legs. An account is made where its address has none. -/
def act (s : L2State) (writes : List (Key × Account)) (legs : List (Leg Unit)) (exits : Nat) (tx : Digest) : Option L2State :=
  if writes.any fun (k, _) => (get k s.accounts).isNone && !free (cfg []) k s.accounts then none else
  apply (cfg []) be s (.exec ⟨tx, writes, .builtin (), legs, if exits = 0 then [] else [(native, exits)], 0⟩)

/-! ### What is sealed -/

/-- What seals `m`, which `who` signs, under `k`. -/
def sealOf (who : Pubkey) (k m : B) : B := keccak [text "SSQSEAL1", vault.bytes, keccak [text "SSQSIGN1", who.bytes], k, m]

/-- `who` sends an entry with this commitment. -/
def sealed (who payer : Pubkey) (n : Nat) (commitment : B) (c : Chain) : List Named × B :=
  ([by_ payer, rw vault, rw (entryAt (field c vDeposits)), ro system, by_ who], ⟨#[84]⟩ ++ u64 n ++ who.bytes ++ commitment ++ ⟨#[1, 2, 3]⟩)

/-- What the first entries that wait became, by the holders' word where one of them is theirs to say: at most eight. -/
def resolution (t : Terms) (w : World) : Option (List (Pubkey × List Named × B)) :=
  let first := field w.c vResolved
  let n := min 8 (field w.c vDeposits - first)
  if n = 0 then none else
  let out := (List.range n).foldl (fun b i =>
    let r := Chain.data w.c (entryAt (first + i))
    if word64 r dKind != kSealed then b ++ ⟨#[0]⟩ else
    if w.c.slot > word64 r dSlot + t.waits then b ++ ⟨#[3]⟩ else
    match (w.entries[first + i]?).bind (·.secret) with
    | some (k, m) => b ++ ⟨#[1]⟩ ++ k ++ Bytes.le 2 m.size ++ m
    | none => b ++ ⟨#[2]⟩) ByteArray.empty
  let word := text "SSQOPEN1" ++ vault.bytes ++ u64 first ++ keccak [out]
  some [(Pubkey.ed25519Precompile, [], Sign.shown (t.holders.map (·, word))),
    (program, [rw vault, ro Pubkey.sysvarInstructions] ++ (List.range n).map fun i => rw (entryAt (first + i)), ⟨#[85, 0, t.holders.length.toUInt8]⟩ ++ rosterOf t.holders ++ out)]

/-- The entries that were sealed are what the vault has them as now. They are of as much, and for whom they were. -/
def unsealed (w : World) : Except String World := do
  let entries ← w.entries.zipIdx.mapM fun (e, i) => do
    if e.e.kind != kSealed || i ≥ field w.c vResolved then return e
    let x := entryOf w.c i
    if x.kind != kCall || x.n != e.e.n || x.to != e.e.to then throw s!"the sealed entry {i} became another"
    return { e with e := x }
  return { w with entries }

/-- All that waits for its turn gets it. -/
def resolved (t : Terms) : Nat → World → Except String World
  | 0, w => .ok w
  | n + 1, w => match resolution t w with
    | none => .ok w
    | some is => do
      let c ← labelled "RESOLVE" (w.c.send carrier is)
      resolved t n (← unsealed { w with c })

/-- The next batch, of up to `room` entries and the exits that wait, and the world when it settled: all but its chain. -/
def nextBatch (t : Terms) (w : World) : Except String (World × Batch) := do
  let (c, entries) := (w.c, w.entries)
  let inbox := field c vInbox
  let n := min t.room (field c vResolved - inbox)
  if n = 0 then throw "nothing to settle"
  let cf := cfg (entries.map depositOf)
  let mut s := w.s
  let mut backs : List Crossed := []
  let mut at_ := w.at_
  let mut mark := w.mark
  let mut given := w.given
  for i in List.range n do
    let some e := entries[inbox + i]? | throw "an entry that nobody sent"
    let took := if e.e.kind = kCall then none else apply cf be s .deposit
    match took with
    | some s' =>
      s := s'
      if e.e.kind = kAccount ∧ e.e.to = nest.bytes then
        at_ := .ledger
        mark := inbox + i
      given := given + e.e.n * gives e.payer ((Pubkey.ofBytes? e.e.to).getD default)
    | none =>
      let some s' := apply cf be s (.refund (depositOf e)) | throw "the ledger neither takes an entry nor gives it back"
      s := s'; backs := backs ++ [⟨e.back.bytes, e.e.n, kBack, small (inbox + i)⟩]
  let seq := field c vSeq
  let outs := backs ++ w.outs
  let ins := (List.range n).map fun i => entryOf c (inbox + i)
  return ({ w with s, outs := [], at_, mark, given, gift := given, last := (s, w.below, at_), paid := w.paid ++ outs.zipIdx.map fun (x, i) => ⟨seq, i, x, outs⟩ }, ⟨ins, outs, ofDg (rootOf s)⟩)

/-- The settler's round: what waits gets its turn, and the next batch settles. When there is no entry the settler makes one. -/
def round (t : Terms) (w : World) : Except String World := do
  let w ← if field w.c vInbox < field w.c vDeposits then pure w else do
    if w.outs.isEmpty then throw "nothing to settle"
    let c ← labelled "the settler's entry" (deposit carrier carrier carrier 1 w.c)
    pure { w with c, entries := w.entries ++ [⟨⟨carrier.bytes, 1, kValue, zeros 32⟩, carrier, carrier, none, none⟩] }
  let w ← resolved t 8 w
  let (v, b) ← nextBatch t w
  let c ← settleAs t w.c b
  return { v with c := { c with slot := c.slot + t.pace } }

/-- Those that a wrong account may be. -/
def others : List Pubkey := [vault, alice, mallory, nest, nestShell, placesOf alice, placesOf nest, wentOf instKey, placesBelow nest, entryAt 0, entryAt 1, batchAt 0, batchAt 1, carrier, system, husk]

def step (t : Terms) (w : World) : Move → Option World
  | .sends a b n =>
    let (p, q) := (person a, person b)
    match deposit p q p n w.c with
    | .ok c => some { w with c, entries := w.entries ++ [⟨⟨q.bytes, n, kValue, zeros 32⟩, p, p, none, none⟩] }
    | .error _ => none
  | .posts =>
    let i := field w.c vDeposits
    match post w.c with
    | .ok c => some { w with c, entries := w.entries ++ [⟨entryOf c i, stranger, stranger, none, none⟩] }
    | .error _ => none
  | .down =>
    let i := field w.c vDeposits
    match takeNest w.c with
    | .ok c => some { w with c, entries := w.entries ++ [⟨entryOf c i, nestShell, carrier, some (dgOf (Chain.data c (entryAt i)) depositLen), none⟩] }
    | .error _ => none
  | .pays a b n => do
    let (p, q) := (keyOf (person a), keyOf (person b))
    let .svm had _ x ← get p w.s.accounts | none
    if n = 0 ∨ had < n then none
    let to := match get q w.s.accounts with | some (.svm m _ y) => Account.svm (m + n) none y | _ => .svm n none emptyX
    let s ← act w.s [(p, .svm (had - n) none x), (q, to)] [] 0 (fresh w)
    return { w with s, given := w.given + n * gives (person a) (person b) }
  | .exits a n => do
    let .svm had _ x ← get (keyOf (person a)) w.s.accounts | none
    if n = 0 ∨ had < n then none
    let s ← act w.s [(keyOf (person a), .svm (had - n) none x)] [] n (fresh w)
    return { w with s, outs := w.outs ++ [⟨(person a).bytes, n, kValue, zeros 32⟩] }
  | .further => do
    if w.at_ != .ledger then none
    let .svm n _ x ← get (keyOf nest) w.s.accounts | none
    let below ← apply (cfg [⟨native, n, keyOf nest, none, some x, none⟩]) be { w.below with inbox := 0 } .deposit
    let gone := marked w.mark (text "SolanaSquared account gone below") (instKey.bytes ++ nobody ++ ofDg (nar x))
    let s ← act w.s [(keyOf nest, .svm 0 none (wide gone))] [⟨keyOf instKey, wide (rootOf below), [⟨native, .ofNat _ n⟩], (), 0⟩] 0 (fresh w)
    return { w with s, below, at_ := .instance_ }
  | .homeward => do
    if w.at_ != .ledger then none
    let .svm n _ x ← get (keyOf nest) w.s.accounts | none
    let s ← act w.s [(keyOf nest, .svm 0 none emptyX)] [] n (fresh w)
    return { w with s, at_ := .nowhere, outs := w.outs ++ [⟨nest.bytes, n, kAccount, ofDg (nar x)⟩] }
  | .round => match round t w with
    | .ok w => some w
    | .error e => if e = "nothing to settle" then none else some { w with refused := some e }
  | .seals =>
    let i := field w.c vDeposits
    let m : B := ⟨#[1, 0, 1, 2]⟩ ++ alice.bytes ++ system.bytes ++ blockhash ++ ⟨#[0]⟩
    let k := keccak [u64 i]
    let (accounts, data) := sealed alice alice 7 (sealOf alice k m) w.c
    match w.c.send carrier [(program, accounts, data)] with
    | .ok c => some { w with c, entries := w.entries ++ [⟨entryOf c i, alice, alice, none, some (k, m)⟩] }
    | .error _ => none
  -- A settler that keeps the pace of the queue leaves nobody waiting for long.
  | .waits =>
    let first := field w.c vInbox
    if first < field w.c vDeposits && w.c.slot ≥ word64 (Chain.data w.c (entryAt first)) dSlot + 20 then none else some { w with c := { w.c with slot := w.c.slot + 3 } }
  | .due i => do
    let x ← (dues w)[i]?
    let c ← (x.go (stocked w)).toOption
    return { w with c }
  | .wrong i j k => do
    let x ← (dues w)[i]?
    let a ← x.accounts[j]?
    let o ← others[k]?
    if o == a.key then none
    let c ← (({ x with accounts := x.accounts.set j { a with key := o } } : Call).go (stocked w)).toOption
    return { w with c }
  | .freeze => (freeze_ { w.c with slot := w.c.slot + 100000 }).toOption.map fun c => { w with c }

def isFrozen_ (w : World) : Bool := (Chain.data w.c vault).get! vFrozen == 1

/-- What is tried in a state. `wrongs` tries every account of each of `dues` as each of `others`. -/
def moves (wrongs : Bool) (w : World) : List Move :=
  if w.refused.isSome then [] else
  let n := (dues w).length
  let anybody := (List.range n).map Move.due
  let crooked := if wrongs then (dues w).zipIdx.flatMap fun (x, i) => (List.range x.accounts.length).flatMap fun j => (List.range others.length).map (Move.wrong i j ·) else []
  let live := [.sends 0 0, .sends 1 1, .sends 1 2, .posts, .down, .pays 0 1, .pays 1 0, .pays 1 2, .exits 0, .exits 1, .further, .homeward, .round, .seals, .waits, .freeze]
  (if isFrozen_ w then [] else live) ++ anybody ++ crooked

def account (k : Key × Account) : UInt64 := hash (repr k.2).pretty
instance : Hashable World := ⟨fun w =>
  let chain := w.c.accounts.foldl (fun h (k, a) => if k == carrier || k == program || k == bytesAt_ then h else h + mixHash (hash k.bytes) (mixHash (hash a.lamports) (mixHash (hash a.data) (hash a.owner.bytes)))) 0
  -- Use the eight-byte slot of the Clock sysvar. A wait changes only this word.
  -- The search depth bounds the waits, even before the first entry is sent.
  let chain := mixHash chain (hash w.c.slot.toUInt64)
  mixHash chain (mixHash (hash (w.s.accounts.map account)) (mixHash (hash (w.below.accounts.map account)) (mixHash (hash (w.outs.map (·.words))) (mixHash (hash w.at_) (mixHash (hash (w.given, w.gift)) (hash w.refused))))))⟩

def start (elf : B) (t : Terms) : Except String World := do
  let c := genesis elf
  let c := c.put alice (wallet start_) |>.put mallory (wallet start_) |>.put nest (wallet nestHad) |>.put husk ⟨10 ^ 9, zeros vaultLen, program, false⟩
  -- The instance is there, with nothing in it.
  let below : L2State := ⟨[], [], [], 0, 0, [], 0, 0⟩
  let s : L2State := ⟨[], [instVk], [], 0, 0, [], 0, 0⟩
  let some s := apply (cfg []) be s (.create instVk none (wide (rootOf below)) 0 ()) | throw "the instance is not made"
  let c ← c.send authority [(program, [by_ authority, rw vault, ro bonds, ro system], openData t (ofDg (rootOf s)))]
  -- The ledger's first slot has a block already.
  let c := { c with slot := c.slot + 1 }
  return ⟨c, c.lamports vault, s, below, [], [], [], (s, below, .nowhere), .nowhere, 0, 0, 0, none⟩

def tell (w : World) : Move → String
  | .sends a b n => s!"{name a} sends {name b} {n}" | .posts => "a stranger posts a message" | .down => "nest goes down" | .pays a b n => s!"{name a} pays {name b} {n} below"
  | .exits a n => s!"{name a} takes {n} out" | .further => "nest goes on into the instance" | .homeward => "nest leaves for home" | .round => "the settler's batch"
  | .seals => "alice sends a sealed entry" | .waits => "three slots go by"
  | .due i => ((dues w)[i]?.map (·.what)).getD "" | .freeze => "the lease is over, and the vault is frozen"
  | .wrong i j k => s!"{((dues w)[i]?.map (·.what)).getD ""}, with account {j} the one of number {k}"
where name : Nat → String | 0 => "alice" | 1 => "mallory" | _ => "nest"

/-- In a frozen vault, neither an address that shares the victim's low 32 bits (`key (1231 + 2^32)`) nor one whose
place shares all 32 bits of digit 0 (`key 37303`, found by searching `H(0, key n) % 2^32` against `key 1231`) can
keep the victim from being deposited or paid out in full, even when both others are paid first. -/
def sharingTooth (elf : B) : Except String Unit := do
  let victim := key 1231
  let sharer := key 37303
  let lowTwin := key (1231 + 2 ^ 32)
  if digitOf 0 (slot (keyOf victim)) != digitOf 0 (slot (keyOf sharer)) then
    throw "sharer does not share digit 0 of victim's place"
  if digitOf 1 (slot (keyOf victim)) == digitOf 1 (slot (keyOf sharer)) then
    throw "sharer unexpectedly shares digit 1 too"
  if slot (keyOf victim) % 2 ^ 32 != slot (keyOf lowTwin) % 2 ^ 32 then
    throw "lowTwin does not share victim's raw low 32 bits"
  let t : Terms := { terms with room := 4 }
  let s0 : L2State := ⟨[], [], [], 0, 0, [], 0, 0⟩
  let c0 := genesis elf |>.put lowTwin (wallet start_) |>.put sharer (wallet start_) |>.put victim (wallet start_)
  let c ← c0.send authority [(program, [by_ authority, rw vault, ro bonds, ro system], openData t (ofDg (rootOf s0)))]
  let rent := c.lamports vault
  let c := { c with slot := c.slot + 1 }
  let c ← deposit carrier lowTwin carrier 200 c
  let c ← deposit carrier sharer carrier 300 c
  let c ← deposit carrier victim carrier 500 c
  let entries : List Entry := [
    ⟨⟨lowTwin.bytes, 200, kValue, zeros 32⟩, carrier, carrier, none, none⟩,
    ⟨⟨sharer.bytes, 300, kValue, zeros 32⟩, carrier, carrier, none, none⟩,
    ⟨⟨victim.bytes, 500, kValue, zeros 32⟩, carrier, carrier, none, none⟩]
  let cf := cfg (entries.map depositOf)
  let some s1 := apply cf be s0 .deposit | throw "lowTwin deposit refused"
  let some s2 := apply cf be s1 .deposit | throw "sharer deposit refused"
  let some s := apply cf be s2 .deposit | throw "victim deposit refused"
  let some aLow := get (keyOf lowTwin) s.accounts | throw "lowTwin missing"
  let some aSharer := get (keyOf sharer) s.accounts | throw "sharer missing"
  let some aVictim := get (keyOf victim) s.accounts | throw "victim missing"
  if (wayOf 8 0 (leavesOf s) (slot (keyOf victim))).length != 2 then
    throw "victim does not sit in a nested 2-level tree"
  if (wayOf 8 0 (leavesOf s) (slot (keyOf sharer))).length != 2 then
    throw "sharer does not sit in a nested 2-level tree"
  let ins := (List.range 3).map fun i => entryOf c i
  let c ← settleAs t c ⟨ins, [], ofDg (rootOf s)⟩
  let c ← freeze_ { c with slot := c.slot + 100000 }
  let esc (k : Pubkey) (a : Account) : Call :=
    ⟨"ESCAPE", [by_ carrier, rw vault, rw (placesOf k), rw k, ro system], ⟨#[62, 0]⟩ ++ openingOf s (keyOf k) a⟩
  -- Both the low-32-bit twin and the 32-bit place-digit-0 sharer leave first.
  let c ← (esc lowTwin aLow).go c
  let c ← (esc sharer aSharer).go c
  if ((esc sharer aSharer).go c).isOk then throw "sharer was paid twice"
  -- The victim still leaves in full through its 2-level nested opening.
  let c ← (esc victim aVictim).go c
  if c.lamports lowTwin != start_ + 200 || c.lamports sharer != start_ + 300 || c.lamports victim != start_ + 500 then
    throw s!"wrong payouts: lowTwin={c.lamports lowTwin - start_}, sharer={c.lamports sharer - start_}, victim={c.lamports victim - start_}"
  if c.lamports vault != rent then
    throw s!"vault keeps {c.lamports vault - rent} above rent"

end ClosedWorld.Ends
