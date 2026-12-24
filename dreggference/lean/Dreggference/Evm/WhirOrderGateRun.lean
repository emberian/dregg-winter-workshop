-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirOrderGate
import Dreggference.Evm.WhirKeccakVerifier
import Dreggference.Evm.SendRun

/-!
# `evm-order-gate`: the escrow, the gate of proved roots and the opening verifier, run by Jaune

    ORDER_RECORDS=DIR cargo test -p panzk-zkvm --test solana_squared_e2e -- an_order_is_filled
    evm-order-gate statement DIR
    cargo run --profile test -p dsig-whir --example evm_whir_fixtures -- --only n16_johnson128 --sroot $(cat DIR/batch.sroot) --tag _batch
    cargo run --profile test -p dsig-whir --example evm_whir_fixtures -- --only n16_johnson128 --sroot $(cat DIR/made.sroot) --tag _made
    cp dreggference/evm/test/fixtures/whir/n16_johnson128_batch.proof.bin DIR/batch.proof
    cp dreggference/evm/test/fixtures/whir/n16_johnson128_made.proof.bin DIR/made.proof
    evm-order-gate run DIR

The first writes the calls that settle a filled order and an expired one, with the records as the Solana program left them. `statement` puts
the two records in a tree and writes the statement of that batch; the prover makes a real `Keccak256` opening under it; `run` deploys the compiled
bytes of `WhirKeccakVerifier`, of `WhirOrderGate.gate` pinned to it and of `OrderEscrow.escrow` asking that gate, admits the batch, opens
both leaves and settles both orders. Changed proofs, another key, another sequence number, unopened leaves, changed paths and changed
records must revert; admitting a batch again changes nothing. Each call's gas is printed. Exits 1 naming a check that fails.

`evm-order-gate dry` needs no files: made-up terms and records, and for the verifier a stand-in that says yes to everything and one that
says no. It runs what one opening cannot reach: batches in any order and again, the highest sequence number, key 0 as a root, an index past
the tree, ether and short call data on every entry. `solana_squared_e2e` (`the_escrow_settles_by_the_records`) runs it and `statement`.

**The last part of `run` is what this pinning does not give.** `made` is a tree over a record that no program wrote: a fill of the expired order for
a stranger. Its opening is of another random table, made by the same command under the other statement, and the gate admits it and the
escrow pays the stranger. An opening verifier accepts an opening under any statement, so with it pinned the gate's yes is anybody's
(`WhirOrderGate`'s header). When the verifier of a circuit of Solana's finality is pinned, that call must revert and the part turns over.
-/

namespace Dreggference.Evm.WhirOrderGate.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Run
set_option autoImplicit false

def verifierA : Nat := 0x7e41f1e40000000000000000000000000000000c
def gateA : Nat := 0x6a7e00000000000000000000000000000000000d
def otherGateA : Nat := 0x6a7e00000000000000000000000000000000000e
def escrowA : Nat := 0xe5c40000000000000000000000000000000000f
def anyoneA : Nat := 0xa11
def strangerA : Nat := 0x57a4

/-- The keys of the `2^16`-variable `Johnson128` and `Johnson106` schedules. -/
def vk128 : Nat := 0xf8c9b2b81072a43340036419477159db2bc79140c9bdb3ede41a3b5b358b1244
def vk106 : Nat := 0x294e1ec59ffa7125eed097b5e05a8f4aeb28fac12e17fa86d327c799e262754c
#guard WhirKeccak.Kat.profiles.any fun p => p.name == "n16_johnson128" && p.vk == vk128
#guard WhirKeccak.Kat.profiles.any fun p => p.name == "n16_johnson106" && p.vk == vk106

def num (b : List UInt8) : Nat := Bytes.toNat b
def tag (s : String) : List UInt8 := s.toUTF8.toList
def selector (n : Nat) : List UInt8 := (abi [n]).drop 28
#guard num (tag "DRGXC/RECORDS/v1" ++ List.replicate 16 0) == recordsTag

/-- The hash of a record as the escrow asks for it. -/
def leafOf (record : List UInt8) : Nat := keccakNat (tag "JSP2REV1/ACCOUNT/v1" ++ record)

/-! ## The tree of a batch -/

/-- The root of an empty tree of `k` levels. -/
def empty : Nat → Nat
  | 0 => 0
  | k + 1 => let z := empty k; node z z

/-- One level up; an odd end is paired with the empty tree `z`. -/
def up (z : Nat) : List Nat → List Nat
  | a :: b :: l => node a b :: up z l
  | [a] => [node a z]
  | [] => []

/-- The levels `k` to `k + n` of a tree whose level `k` begins with `l`, the rest empty. -/
def levels (l : List Nat) : Nat → Nat → List (List Nat)
  | _, 0 => [l]
  | k, n + 1 => l :: levels (up (empty k) l) (k + 1) n

def rootOf (leaves : List Nat) : Nat := (((levels leaves 0 depth).getLast?).bind (·.head?)).getD (empty depth)

/-- The siblings of leaf `i`, from the leaf up. -/
def pathOf (leaves : List Nat) (i : Nat) : List Nat :=
  ((levels leaves 0 depth).take depth).zipIdx.map fun (l, k) => l.getD ((i / 2 ^ k) ^^^ 1) (empty k)

#guard [0, 1, 2].all fun i => climbs ([11, 22, 33].getD i 0) i (pathOf [11, 22, 33] i) == rootOf [11, 22, 33]

/-! ## Call data -/

def fundData (t : List UInt8) : List UInt8 := selector OrderEscrow.Sel.fund ++ tag "DRGXC/TERMS/v1" ++ t
def settleData (t r : List UInt8) : List UInt8 :=
  selector OrderEscrow.Sel.settle ++ tag "DRGXC/TERMS/v1" ++ t ++ tag "JSP2REV1/ACCOUNT/v1" ++ r
def admitData (root seq : Nat) (π : List UInt8) : List UInt8 :=
  selector Sel.admitBatch ++ abi [root, seq, 96, π.length] ++ π ++ List.replicate ((32 - π.length % 32) % 32) 0
def openData (root leaf i : Nat) (sibs : List Nat) : List UInt8 := selector Sel.proveLeaf ++ abi ([root, leaf, i] ++ sibs)

/-! ## The scenario -/

/-- The gate, the escrow that asks it, the batch of the two records and the tree of a made record. -/
structure Plan where
  gate : Params
  other : Params
  escrow : OrderEscrow.Params
  leaves : List Nat
  made : List UInt8

def plan (filled fill expired : List UInt8) : Option Plan :=
  let (origin, target, program, genesis) := (num (filled.take 32), num ((filled.drop 32).take 32), num (fill.take 32), num ((fill.drop 32).take 32))
  if h : origin < 2 ^ 256 ∧ target < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ gateA < 2 ^ 160 then
    if g : verifierA < 2 ^ 160 ∧ vk128 < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 then
      if g' : verifierA < 2 ^ 160 ∧ vk106 < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 then
        some {
          gate := ⟨verifierA, vk128, program, genesis, g⟩
          other := ⟨verifierA, vk106, program, genesis, g'⟩
          escrow := ⟨origin, target, program, genesis, gateA, h⟩
          leaves := [leafOf fill, leafOf expired]
          -- The expired order's record with a fill's kind and time, and the stranger for its payee.
          made := expired.take 136 ++ [1] ++ (fill.drop 137).take 8 ++ (expired.drop 145).take 32 ++ (abi [strangerA]).drop 12 }
      else none
    else none
  else none

def hex (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (List.replicate (64 - d.length) '0' ++ d)

def inputs (dir : System.FilePath) : IO (List UInt8 × List UInt8 × List UInt8 × List UInt8 × Plan) := do
  let read (n : String) : IO (List UInt8) := do
    let c := (← IO.FS.readBinFile (dir / n)).toList
    unless c.length = 610 do throw (.userError s!"{n} has {c.length} bytes and not 610")
    return c
  let (settle, settleLate) := (← read "filled.settle", ← read "expired.settle")
  -- A call is the selector, a tag, the terms, a tag and the record.
  let (termsOf, recordOf) := (fun (c : List UInt8) => (c.drop 18).take 376, fun (c : List UInt8) => c.drop 413)
  let (filled, fill, late, expired) := (termsOf settle, recordOf settle, termsOf settleLate, recordOf settleLate)
  unless settleData filled fill = settle ∧ settleData late expired = settleLate do throw (.userError "a call is not laid out as here")
  match plan filled fill expired with
  | some pl => return (filled, fill, late, expired, pl)
  | none => throw (.userError "the records are too short")

/-- The statements that the two openings are to be made under. -/
def statements (dir : System.FilePath) : IO UInt32 := do
  let (_, _, _, _, pl) ← inputs dir
  IO.FS.writeFile (dir / "batch.sroot") (hex (statement pl.gate 1 (rootOf pl.leaves)))
  IO.FS.writeFile (dir / "made.sroot") (hex (statement pl.gate 1 (rootOf [leafOf pl.made])))
  IO.println s!"batch 1: root {hex (rootOf pl.leaves)}, statement {hex (statement pl.gate 1 (rootOf pl.leaves))}"
  IO.println s!"made: root {hex (rootOf [leafOf pl.made])}, statement {hex (statement pl.gate 1 (rootOf [leafOf pl.made]))}"
  return 0

def run (dir : System.FilePath) : IO UInt32 := do
  let (filled, fill, late, expired, pl) ← inputs dir
  let proof := (← IO.FS.readBinFile (dir / "batch.proof")).toList
  let madeProof := (← IO.FS.readBinFile (dir / "made.proof")).toList
  let verifier := match WhirKeccak.whirKeccakProg.compile with | .ok b => b | .error _ => .empty
  let (e, g, g') := (codeOf (OrderEscrow.escrow pl.escrow), codeOf (gate pl.gate), codeOf (gate pl.other))
  if e.size = 0 ∨ g.size = 0 ∨ g'.size = 0 ∨ verifier.size = 0 then throw (.userError "a contract does not compile")
  IO.println s!"escrow {e.size} bytes, gate {g.size} bytes, verifier {verifier.size} bytes, proof {proof.length} bytes"
  let maker := num ((filled.drop 224).take 32)
  let amount := num ((filled.drop 128).take 16)
  let payee := num (fill.drop 177)
  let (root, madeRoot) := (rootOf pl.leaves, rootOf [leafOf pl.made])
  let (leaf0, leaf1, madeLeaf) := (leafOf fill, leafOf expired, leafOf pl.made)
  let mut w : Jaune.State := default
  w := w.setCode (adr escrowA) e
  w := w.setCode (adr gateA) g
  w := w.setCode (adr otherGateA) g'
  w := w.setCode (adr verifierA) verifier
  w := w.addBalance (adr maker) (Nat.toU256 (10 * amount))
  let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
  let (fund, settle, admit, open_) := (fundData, settleData, admitData, openData)
  let reads (w : Jaune.State) (sel k : Nat) : Nat := num (send w 2000 anyoneA gateA 0 (selector sel ++ abi [k])).output
  let last (w : Jaune.State) : Nat := num (send w 2000 anyoneA gateA 0 (selector Sel.latest)).output
  let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
  let does (what : String) (s : Sent) : IO Jaune.State := do
    check what s.ok; IO.println s!"{what}: {s.gas} gas, {s.tx} as a transaction"; return s.world
  let refuses (what : String) (s : Sent) : IO Unit := check s!"{what} was taken" (!s.ok)
  check "the paths" (climbs leaf0 0 (pathOf pl.leaves 0) == root && climbs leaf1 1 (pathOf pl.leaves 1) == root &&
    climbs madeLeaf 0 (pathOf [madeLeaf] 0) == madeRoot)
  w ← does "fund" (send w 900 maker escrowA amount (fund filled))
  w ← does "fund" (send w 900 maker escrowA amount (fund late))
  let funded := w
  -- Before any root: no leaf is known, none can be opened, and nothing settles.
  check "a new gate knows nothing" (reads w OrderEscrow.Sel.known leaf0 == 0 && reads w Sel.admitted root == 0 && last w == 0)
  refuses "a question with ether" (send w 2000 maker gateA 1 (selector OrderEscrow.Sel.known ++ abi [leaf0]))
  refuses "a question cut short" (send w 2000 anyoneA gateA 0 (selector OrderEscrow.Sel.known ++ (abi [leaf0]).dropLast))
  refuses "a settlement with no root" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  refuses "a leaf under a root not admitted" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0)))
  -- The proof is of this root, at this sequence number, under this key, whole.
  refuses "the proof for another root" (send w 2000 anyoneA gateA 0 (admit madeRoot 1 proof))
  refuses "the proof at another sequence number" (send w 2000 anyoneA gateA 0 (admit root 2 proof))
  refuses "the proof at sequence number 0" (send w 2000 anyoneA gateA 0 (admit root 0 proof))
  refuses "the proof under another key" (send w 2000 anyoneA otherGateA 0 (admit root 1 proof))
  refuses "a proof cut short" (send w 2000 anyoneA gateA 0 (admit root 1 proof.dropLast))
  for i in [0, 40, proof.length / 2, proof.length - 1] do
    refuses s!"a changed proof, byte {i}" (send w 2000 anyoneA gateA 0 (admit root 1 (proof.modify i (· ^^^ 1))))
  refuses "ether with a proof" (send w 2000 maker gateA 1 (admit root 1 proof))
  w ← does "admitBatch" (send w 2000 anyoneA gateA 0 (admit root 1 proof))
  let marks (w : Jaune.State) := (reads w Sel.admitted root, last w, reads w OrderEscrow.Sel.known leaf0, reads w OrderEscrow.Sel.known root,
    reads w Sel.admitted leaf0)
  check "the root is admitted" (marks w == (1, 1, 0, 0, 0))
  w ← does "admitBatch, again" (send w 2000 anyoneA gateA 0 (admit root 1 proof))
  check "the batch again changes nothing" (marks w == (1, 1, 0, 0, 0))
  -- A leaf is known once it is opened, by its own path.
  refuses "a settlement before the leaf is opened" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  refuses "a leaf at another index" (send w 2000 anyoneA gateA 0 (open_ root leaf0 1 (pathOf pl.leaves 0)))
  refuses "an index past the tree" (send w 2000 anyoneA gateA 0 (open_ root leaf0 (2 ^ depth) (pathOf pl.leaves 0)))
  refuses "another leaf by this path" (send w 2000 anyoneA gateA 0 (open_ root madeLeaf 0 (pathOf pl.leaves 0)))
  for k in [0, 7, 15] do
    refuses s!"a changed sibling, level {k}" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 ((pathOf pl.leaves 0).modify k (· ^^^ 1))))
  refuses "a path one sibling short" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0).dropLast))
  w ← does "proveLeaf" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0)))
  check "the leaf is known" (reads w OrderEscrow.Sel.known leaf0 == 1 && reads w OrderEscrow.Sel.known leaf1 == 0 && reads w Sel.admitted root == 1)
  w ← does "proveLeaf, again" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0)))
  -- The record of one order for the other, and every byte of the record.
  refuses "another order's record" (send w 2000 anyoneA escrowA 0 (settle late fill))
  refuses "the other order, its leaf unopened" (send w 2000 anyoneA escrowA 0 (settle late expired))
  for i in [0:fill.length] do
    refuses s!"a changed record, byte {i}" (send w 2000 anyoneA escrowA 0 (settle filled (fill.modify i (· ^^^ 1))))
  w ← does "settle, filled" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  check "the payee's ether" (bal w payee == amount && bal w escrowA == amount)
  refuses "settling twice" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  w ← does "proveLeaf" (send w 2000 anyoneA gateA 0 (open_ root leaf1 1 (pathOf pl.leaves 1)))
  let before := bal w maker
  w ← does "settle, expired" (send w 2000 anyoneA escrowA 0 (settle late expired))
  check "the maker's ether" (bal w maker == before + amount && bal w escrowA == 0)
  IO.println "the batch's checks passed"
  -- What an opening verifier does not check: from the funded orders, a root nobody's program wrote.
  let mut b := funded
  refuses "the batch's proof for the made root" (send b 2000 strangerA gateA 0 (admit madeRoot 1 proof))
  b ← does "admitBatch, a made root" (send b 2000 strangerA gateA 0 (admit madeRoot 1 madeProof))
  b ← does "proveLeaf, the made record" (send b 2000 strangerA gateA 0 (open_ madeRoot madeLeaf 0 (pathOf [madeLeaf] 0)))
  b ← does "settle, by the made record" (send b 2000 strangerA escrowA 0 (settle late pl.made))
  check "the stranger's ether" (bal b strangerA == amount)
  IO.println "pinned to the opening verifier, the gate admitted a root over a record that no program wrote, and the escrow paid by it:"
  IO.println "an opening is accepted under any statement. A gate of finality pins the verifier of a circuit whose public input is the statement."
  return 0

/-! ## Without a prover -/

def be (n k : Nat) : List UInt8 := (abi [k]).drop (32 - n)

/-- Terms that the escrow of `origin`, `target` takes from `maker`: a million wei for five million lamports, until 1000. -/
def dryTerms (origin target maker nonce : Nat) : List UInt8 :=
  be 32 origin ++ be 32 target ++ be 32 7 ++ be 32 0 ++ be 16 1000000 ++ be 32 0 ++ be 16 5000000 ++ be 32 0xabc ++ be 32 maker ++
    be 32 0xabc ++ be 8 1000 ++ List.replicate 48 0 ++ be 32 nonce

/-- A record of the order with the terms `t`, as the evidence path has it. -/
def dryRecord (program genesis : Nat) (t : List UInt8) (kind time payee : Nat) : List UInt8 :=
  be 32 program ++ be 32 genesis ++ be 32 0xadd ++ tag "JSP2REV1" ++ be 32 (keccakNat (tag "DRGXC/TERMS/v1" ++ t)) ++ be 1 kind ++
    be 8 time ++ be 32 0x9a9e4 ++ be 20 payee

/-- Gates pinned to the stand-in that says yes (at `0x7e5`) and to the one that says no (at `0x70`), and the escrow asking the first. -/
def dryGate : Params := ⟨0x7e5, 0x5eed, 0x3333, 0x4444, by decide⟩
def dryNoGate : Params := ⟨0x70, 0x5eed, 0x3333, 0x4444, by decide⟩
def dryEscrow : OrderEscrow.Params := ⟨0x1111, 0x2222, 0x3333, 0x4444, gateA, by decide⟩

def dry : IO UInt32 := do
  let (makerA, payeeA, noGateA) := (0x3a4e4, 0x9a7ee, otherGateA)
  let (pg, pn, pe) := (dryGate, dryNoGate, dryEscrow)
  let (yesA, noA) := (pg.verifier, pn.verifier)
  let (t1, t2) := (dryTerms pe.origin pe.target makerA 1, dryTerms pe.origin pe.target makerA 2)
  let (r1, r2) := (dryRecord pg.program pg.genesis t1 1 1000 payeeA, dryRecord pg.program pg.genesis t2 2 1001 0)
  let (e, g, gn) := (codeOf (OrderEscrow.escrow pe), codeOf (gate pg), codeOf (gate pn))
  let (yes, no) := (codeOf (.ret (.ofList [1])), codeOf (.ret (.ofList [0])))
  if e.size = 0 ∨ g.size = 0 ∨ gn.size = 0 ∨ yes.size = 0 ∨ no.size = 0 then throw (.userError "a contract does not compile")
  IO.println s!"escrow {e.size} bytes, gate {g.size} bytes"
  let (leaf1, leaf2) := (leafOf r1, leafOf r2)
  let leaves := [leaf1, leaf2]
  let (root, root2) := (rootOf leaves, rootOf [leaf2])
  let mut w : Jaune.State := default
  w := w.setCode (adr escrowA) e
  w := w.setCode (adr gateA) g
  w := w.setCode (adr noGateA) gn
  w := w.setCode (adr yesA) yes
  w := w.setCode (adr noA) no
  w := w.addBalance (adr makerA) (Nat.toU256 (10 ^ 9))
  let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
  let reads (w : Jaune.State) (sel k : Nat) : Nat := num (send w 2000 anyoneA gateA 0 (selector sel ++ abi [k])).output
  let last (w : Jaune.State) : Nat := num (send w 2000 anyoneA gateA 0 (selector Sel.latest)).output
  let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
  let does (what : String) (s : Sent) : IO Jaune.State := do
    check what s.ok; IO.println s!"{what}: {s.gas} gas, {s.tx} as a transaction"; return s.world
  let refuses (what : String) (s : Sent) : IO Unit := check s!"{what} was taken" (!s.ok)
  let π : List UInt8 := List.replicate 100 7
  check "the paths" (climbs leaf1 0 (pathOf leaves 0) == root && climbs leaf2 1 (pathOf leaves 1) == root)
  w ← does "fund" (send w 900 makerA escrowA 1000000 (fundData t1))
  w ← does "fund" (send w 900 makerA escrowA 1000000 (fundData t2))
  -- Every entry: no ether, call data of its length.
  check "a new gate knows nothing" (reads w OrderEscrow.Sel.known leaf1 == 0 && reads w Sel.admitted root == 0 && last w == 0)
  for sel in [OrderEscrow.Sel.known, Sel.admitted] do
    refuses "a question with ether" (send w 2000 makerA gateA 1 (selector sel ++ abi [7]))
    refuses "a question cut short" (send w 2000 anyoneA gateA 0 (selector sel ++ (abi [7]).dropLast))
    refuses "a question with more" (send w 2000 anyoneA gateA 0 (selector sel ++ abi [7, 7]))
  refuses "the sequence number asked with ether" (send w 2000 makerA gateA 1 (selector Sel.latest))
  refuses "the sequence number asked with an argument" (send w 2000 anyoneA gateA 0 (selector Sel.latest ++ abi [7]))
  refuses "an unknown selector" (send w 2000 anyoneA gateA 0 (selector 0xdeadbeef ++ abi [7]))
  refuses "a settlement with no root" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  refuses "a leaf under a root not admitted" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0)))
  -- A root is marked when the verifier says yes, and only then.
  refuses "a batch the verifier says no to" (send w 2000 anyoneA noGateA 0 (admitData root 1 π))
  refuses "a sequence number of 2^64" (send w 2000 anyoneA gateA 0 (admitData root (2 ^ 64) π))
  refuses "a batch with ether" (send w 2000 makerA gateA 1 (admitData root 1 π))
  refuses "a batch cut short" (send w 2000 anyoneA gateA 0 ((admitData root 1 π).take 200))
  refuses "a proof at another offset" (send w 2000 anyoneA gateA 0 (selector Sel.admitBatch ++ abi [root, 1, 128, π.length, 0] ++ π))
  w ← does "admitBatch" (send w 2000 anyoneA gateA 0 (admitData root 1 π))
  let marks (w : Jaune.State) := (reads w Sel.admitted root, last w, reads w OrderEscrow.Sel.known leaf1, reads w OrderEscrow.Sel.known root,
    reads w Sel.admitted leaf1)
  check "the root is admitted" (marks w == (1, 1, 0, 0, 0))
  w ← does "admitBatch, again" (send w 2000 anyoneA gateA 0 (admitData root 1 π))
  check "the batch again changes nothing" (marks w == (1, 1, 0, 0, 0))
  -- A leaf is marked by its own path of sixteen, at an index inside the tree.
  refuses "a settlement before the leaf is opened" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  refuses "a leaf at another index" (send w 2000 anyoneA gateA 0 (openData root leaf1 1 (pathOf leaves 0)))
  refuses "an index past the tree" (send w 2000 anyoneA gateA 0 (openData root leaf1 (2 ^ depth) (pathOf leaves 0)))
  for k in [0:depth] do
    refuses s!"a changed sibling, level {k}" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 ((pathOf leaves 0).modify k (· ^^^ 1))))
  refuses "a path one sibling short" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0).dropLast))
  refuses "a path one sibling long" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0 ++ [0])))
  refuses "a leaf with ether" (send w 2000 makerA gateA 1 (openData root leaf1 0 (pathOf leaves 0)))
  w ← does "proveLeaf" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0)))
  check "the leaf is known" (marks w == (1, 1, 1, 0, 0) && reads w OrderEscrow.Sel.known leaf2 == 0)
  w ← does "proveLeaf, again" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0)))
  check "the leaf again changes nothing" (marks w == (1, 1, 1, 0, 0))
  -- The escrow pays by the opened record alone.
  refuses "another order's record" (send w 2000 anyoneA escrowA 0 (settleData t2 r1))
  refuses "the other order, its leaf unopened" (send w 2000 anyoneA escrowA 0 (settleData t2 r2))
  for i in [0:r1.length] do
    refuses s!"a changed record, byte {i}" (send w 2000 anyoneA escrowA 0 (settleData t1 (r1.modify i (· ^^^ 1))))
  w ← does "settle, filled" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  check "the payee's ether" (bal w payeeA == 1000000 && bal w escrowA == 1000000)
  refuses "settling twice" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  -- Batches in any order; the gate keeps the highest number, and the highest of all shuts nobody out.
  w ← does "admitBatch 5" (send w 2000 anyoneA gateA 0 (admitData root2 5 π))
  w ← does "admitBatch 3, after 5" (send w 2000 anyoneA gateA 0 (admitData 77 3 π))
  check "three roots" (reads w Sel.admitted root == 1 && reads w Sel.admitted root2 == 1 && reads w Sel.admitted 77 == 1 && last w == 5 &&
    reads w OrderEscrow.Sel.known leaf1 == 1)
  w ← does "admitBatch at the highest number" (send w 2000 anyoneA gateA 0 (admitData 78 (2 ^ 64 - 1) π))
  w ← does "admitBatch after it" (send w 2000 anyoneA gateA 0 (admitData 79 4 π))
  check "the highest number" (last w == 2 ^ 64 - 1 && reads w Sel.admitted 78 == 1 && reads w Sel.admitted 79 == 1)
  -- Key 0 holds the number, and is a root and a leaf like any other.
  w ← does "admitBatch, root 0" (send w 2000 anyoneA gateA 0 (admitData 0 6 π))
  check "key 0 as a root" (reads w Sel.admitted 0 == 1 && last w == 2 ^ 64 - 1 && reads w OrderEscrow.Sel.known 0 == 0)
  w ← does "proveLeaf, leaf 0" (send w 2000 anyoneA gateA 0 (openData root 0 2 (pathOf leaves 2)))
  check "key 0 as a leaf" (reads w OrderEscrow.Sel.known 0 == 1 && reads w Sel.admitted 0 == 1 && last w == 2 ^ 64 - 1)
  -- The second order, under either of its roots.
  w ← does "proveLeaf, under the second root" (send w 2000 anyoneA gateA 0 (openData root2 leaf2 0 (pathOf [leaf2] 0)))
  let before := bal w makerA
  w ← does "settle, expired" (send w 2000 anyoneA escrowA 0 (settleData t2 r2))
  check "the maker's ether" (bal w makerA == before + 1000000 && bal w escrowA == 0)
  IO.println "all checks passed"
  return 0

end Dreggference.Evm.WhirOrderGate.Run

def main : List String → IO UInt32
  | ["statement", dir] => Dreggference.Evm.WhirOrderGate.Run.statements dir
  | ["run", dir] => Dreggference.Evm.WhirOrderGate.Run.run dir
  | ["dry"] => Dreggference.Evm.WhirOrderGate.Run.dry
  | _ => do IO.eprintln "usage: evm-order-gate statement DIR | run DIR | dry"; return 2
