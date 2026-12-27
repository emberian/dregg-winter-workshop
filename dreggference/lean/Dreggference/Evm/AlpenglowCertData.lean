-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.AlpenglowCertVerifier
import Dsig.Bls12381.Pairing
import Lean.Data.Json

/-!
# The table and the call data of an Alpenglow certificate, from captured mainnet data

What a deployment pins and what a call of `AlpenglowCertVerifier`'s `finalize()` sends. `ranked` is Agave's rank map of an epoch's stakes
(`BLSPubkeyToRankMap::new`), read from a `SOLCAP01` sidecar. `finalizeData` lays a certificate, the table and a block's opening out as the
contract reads them. Nothing here is trusted: a wrong table has another hash, and a wrong call reverts.
-/

namespace Dreggference.Evm.AlpenglowCertVerifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551
open Solana.AlpenglowBlock (Packet packetRoot upLevel link tr)
open PanZk.Solana (leBytes)
open Lean (Json)
set_option autoImplicit false

/-! ## The table -/

/-- One row of an epoch's stakes. -/
structure Stake where
  vote : List UInt8
  node : List UInt8
  stake : Nat
  key : List UInt8
  deriving BEq

private def leAt (b : ByteArray) (o n : Nat) : Nat := (List.range n).foldl (fun a i => a + (b.get! (o + i)).toNat * 256 ^ i) 0
private def sub (b : ByteArray) (o n : Nat) : List UInt8 := (b.extract o (o + n)).toList

/-- The epoch stakes in a `SOLCAP01` sidecar (`consensus/solcap/src/blockctx.rs`). -/
def solcapStakes (b : ByteArray) : Except String (List Stake) := do
  unless sub b 0 8 == "SOLCAP01".toUTF8.toList do throw "no SOLCAP01 sidecar"
  let mut o := 49
  o := o + (if b.get! o == 1 then 2049 else 1)
  o := o + (if b.get! o == 1 then 9 else 1)
  unless b.get! o == 1 do throw "the sidecar has no epoch stakes"
  o := o + 9
  for _ in List.range 2 do
    o := o + (if b.get! o == 1 then 13 + 2 * leAt b (o + 9) 4 else 1)
  let n := leAt b o 4
  o := o + 4
  unless b.size == o + 121 * n do throw "the sidecar's length is not its rows'"
  return (List.range n).filterMap fun i =>
    let r := o + 121 * i
    if b.get! (r + 120) == 1 then some ⟨sub b r 32, sub b (r + 32) 32, leAt b (r + 64) 8, sub b (r + 72) 48⟩ else none

/-- Agave's order: staked rows whose key and node no other row has, by stake and then by key. -/
def rankStakes (l : List Stake) : List Stake :=
  let ok := (l.filter fun r => r.stake > 0 && r.key != List.replicate 48 0).toArray
  let count (f : Stake → List UInt8) : Std.HashMap (List UInt8) Nat := ok.foldl (fun m r => m.insert (f r) ((m.getD (f r) 0) + 1)) {}
  let (keys, nodes) := (count Stake.key, count Stake.node)
  let once := ok.filter fun r => keys.getD r.key 0 == 1 && nodes.getD r.node 0 == 1
  (once.qsort fun a b => a.stake > b.stake || (a.stake == b.stake && Bytes.toNat a.key < Bytes.toNat b.key)).toList

/-- The rows with their keys decompressed and checked: on the curve, in the subgroup, not the identity. -/
def rowsOf (l : List Stake) : Except String (List Row) := l.mapM fun r => do
  let .ok P := decompressG1 r.key | throw "a key that is no point"
  unless P.isOnCurve ∧ P.mulBy blsCurveOrder = ⟨0, 0⟩ ∧ P ≠ ⟨0, 0⟩ do throw "a key outside the subgroup"
  return ⟨Bytes.toNat r.vote, Bytes.toNat r.node, P, r.stake⟩

/-- The rows as Votor's table of an epoch. The network and the checkpoint are names that nothing on the EVM reads. -/
def scheduleOf (rows : List Row) (version epoch width : Nat) : Solana.Votor.Schedule := ⟨1, version, width, epoch, epoch, rows.map Row.voter⟩

/-- What the contract is made with for these rows, once `pinnedCheck` has passed. -/
def paramsOf (rows : List Row) (version epoch width : Nat) : Except String Params :=
  let table := keccakNat (tableBytes rows)
  if h : table < 2 ^ 256 ∧ 0 < rows.length ∧ rows.length ≤ 2000 ∧ version < 65536 ∧ epoch * width + width < 2 ^ 64 then
    let p : Params := ⟨table, rows.length, version, epoch * width, width, h⟩
    if pinnedCheck p (scheduleOf rows version epoch width) rows then .ok p else .error "the table is not a well-formed one in its order"
  else .error "a table's parameter is out of range"

/-! ## The call -/

/-- 256 bytes of a point of G2 from its 96 compressed bytes. -/
def sigBytes (b : List UInt8) : Except String (List UInt8) :=
  match Dsig.Bls12381.decodeG2 b with
  | some (.aff x y) => .ok ([x.c0, x.c1, y.c0, y.c1].flatMap fun c => Bytes.pack (Jaune.Nat.toBytes c.val) 64)
  | _ => .error "a signature that is no point"

/-- A block's opening as `consensus/src/footer.rs` takes it. -/
structure Opened where
  parentSlot : Nat
  parent : List UInt8
  prefix_ : List (List UInt8)
  shreds : List Packet

/-- One aggregate: a bit for each rank and the signature's 256 bytes. -/
structure Signers where
  bits : List Bool
  signature : List UInt8

def bitmap : List Bool → List UInt8
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l =>
    UInt8.ofNat ([b7, b6, b5, b4, b3, b2, b1, b0].foldl (fun a b => 2 * a + (if b then 1 else 0)) 0) :: bitmap l
  | l => [UInt8.ofNat (l.reverse.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0)]

/-- Every level of the BlockId tree over `l`, the first included, and the root. -/
partial def levels (l : List (List UInt8)) : List (List UInt8) × List UInt8 :=
  if l.length ≤ 1 then (l, l.headD []) else let (r, top) := levels (upLevel l); (l ++ r, top)

def shredBytes (p : Packet) : List UInt8 := p.header ++ p.chained ++ p.path.flatten ++ p.body

/-- The BlockId that the opening is of. -/
def Opened.tree (o : Opened) : List (List UInt8) × List UInt8 :=
  match o.shreds with
  | [before, first, _, tick, _] =>
    levels (o.prefix_ ++ [packetRoot 31 before, packetRoot 0 first, packetRoot 0 tick, link o.parentSlot o.parent (o.prefix_.length + 3)])
  | _ => ([], [])

/-- The call data of `finalize()`. -/
def finalizeData (rows : List Row) (slot_ : Nat) (notar : Signers) (fin : Option Signers) (o : Opened) : List UInt8 :=
  let (nodes, block) := o.tree
  let table := tableBytes rows
  let b1 := bitmap notar.bits
  let b2 := match fin with | some f => bitmap f.bits | none => List.replicate b1.length 0
  let s2 := match fin with | some f => f.signature | none => List.replicate 256 0
  let tree := nodes.flatMap tr
  let shreds := o.shreds.map shredBytes
  let start := 4 + 32 * 31
  let oTable := start
  let o1 := oTable + table.length
  let o2 := o1 + b1.length
  let oTree := o2 + b2.length
  let first := oTree + tree.length
  let offs := (shreds.foldl (fun (acc : List Nat × Nat) s => (acc.1 ++ [acc.2], acc.2 + s.length)) ([], first)).1
  (abi [Sel.finalize]).drop 28 ++ abi [slot_, Bytes.toNat block] ++ notar.signature ++ abi [if fin.isSome then 1 else 0] ++ s2 ++
    abi ([oTable, o1, o2, oTree, o.prefix_.length] ++ offs ++ [o.parentSlot]) ++ o.parent ++ table ++ b1 ++ b2 ++ tree ++ shreds.flatten

/-! ## The captured files -/

def unhexL (s : String) : Except String (List UInt8) :=
  let d (c : Char) : Except String Nat := if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 87) else .error "no hex"
  let rec go : List Char → Except String (List UInt8)
    | a :: b :: l => do return UInt8.ofNat (16 * (← d a) + (← d b)) :: (← go l)
    | [] => .ok []
    | [_] => .error "half a byte"
  go s.toList

/-- 32 bytes in base 58. -/
def unbase58 (s : String) : Except String (List UInt8) := do
  let alphabet := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList
  let n ← s.toList.foldlM (fun (a : Nat) c => match alphabet.findIdx? (· == c) with | some i => .ok (58 * a + i) | none => .error "no base 58") 0
  unless n < 2 ^ 256 do throw "more than 32 bytes"
  return abi [n]

/-- `block-*.opening.json`. -/
def openingOf (j : Json) : Except String Opened := do
  let hex (j : Json) : Except String (List UInt8) := do unhexL (← j.getStr?)
  let chunks (b : List UInt8) : List (List UInt8) := (List.range (b.length / 20)).map fun i => (b.drop (20 * i)).take 20
  let #[ps, pb] := (← (← j.getObjVal? "parent").getArr?) | throw "a parent has a slot and a block"
  let prefix_ ← (← (← j.getObjVal? "prefix").getArr?).toList.mapM hex
  let shreds ← (← (← j.getObjVal? "shreds").getArr?).toList.mapM fun s => do
    let #[h, b, t] := (← s.getArr?) | throw "a shred has three parts"
    let t ← hex t
    return (⟨← hex h, ← hex b, t.take 32, chunks (t.drop 32)⟩ : Packet)
  return ⟨← ps.getNat?, ← hex pb, prefix_, shreds⟩

/-- A certificate as a block's footer has it: the slot, the BlockId and its aggregates, for a table of `n` ranks. A fast one is the aggregate
over the notarization's payload that the footer calls `finalize`, with no other. -/
def certOf (j : Json) (n : Nat) : Except String (Nat × List UInt8 × Signers × Option Signers) := do
  let markers ← (← j.getObjVal? "markers").getArr?
  let some footer := markers.toList.findSome? fun m => (m.getObjVal? "footer").toOption | throw "no footer"
  let cert ← footer.getObjVal? "final_cert"
  let agg (j : Json) : Except String Signers := do
    let b ← unhexL (← (← j.getObjVal? "bitmap").getStr?)
    let 0 :: lo :: hi :: bits := b | throw "a bitmap of another kind"
    let count := lo.toNat + 256 * hi.toNat
    unless count ≤ n ∧ bits.length = (count + 7) / 8 do throw "a bitmap of another length"
    let a := bits.toArray
    return ⟨(List.range n).map fun i => i < count && (a.getD (i / 8) 0).toNat.testBit (i % 8), ← sigBytes (← unhexL (← (← j.getObjVal? "signature").getStr?))⟩
  let f ← agg (← cert.getObjVal? "finalize")
  let slot_ ← (← cert.getObjVal? "slot").getNat?
  let block ← unbase58 (← (← cert.getObjVal? "block_id").getStr?)
  match cert.getObjVal? "notarize" with
  | .ok .null | .error _ => return (slot_, block, f, none)
  | .ok nt => return (slot_, block, ← agg nt, some f)

/-! ## The capture in the repository

Slot 482,658,308 of Solana mainnet: the epoch's stakes and its fast certificate, from the footer of slot 482,658,310, and the block's opening. -/

def slotsPerEpoch : Nat := 432000

def readJson (f : System.FilePath) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile f))

def capturedOpening (root : System.FilePath) : IO Opened := do
  IO.ofExcept (openingOf (← readJson (root / "consensus/solcap/mainnet/block-482658308.opening.json")))

structure Capture where
  stakes : List Stake
  rows : List Row
  slot : Nat
  block : List UInt8
  notar : Signers
  fin : Option Signers
  opened : Opened

def capture (root : System.FilePath) : IO Capture := do
  let stakes := rankStakes (← IO.ofExcept (solcapStakes (← IO.FS.readBinFile (root / "consensus/helius/mainnet/block-482658310.footer.solcap"))))
  let rows ← IO.ofExcept (rowsOf stakes)
  let (slot, block, notar, fin) ← IO.ofExcept (certOf (← readJson (root / "consensus/helius/mainnet/block-482658310.footer.json")) rows.length)
  let opened ← capturedOpening root
  unless opened.tree.2 == block do throw (.userError "the opening is of another block than the certificate")
  return { stakes, rows, slot, block, notar, fin, opened }

/-- The bank hash in the block's footer. -/
def Capture.bank (c : Capture) : List UInt8 := ((c.opened.shreds.getD 1 ⟨[], [], [], []⟩).body.drop 14).take 32

def hexL (b : List UInt8) : String := "0x" ++ String.ofList (b.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

/-- `DIR/voters.json`, the epoch's ranked voters as `setup.json` has them under `voters`, and `DIR/finalize.json`, the call of `finalize()` for the captured slot. -/
def writeCapture (root out : System.FilePath) : IO UInt32 := do
  let c ← capture root
  IO.FS.writeFile (out / "voters.json") ((Json.mkObj [("version", .num 50093), ("epoch", .num (c.slot / slotsPerEpoch)), ("width", .num slotsPerEpoch),
    ("rows", .arr (c.stakes.map fun r => Json.mkObj [("vote", .str (hexL r.vote)), ("node", .str (hexL r.node)), ("key", .str (hexL r.key)),
      ("stake", .str (toString r.stake))]).toArray)]).compress ++ "\n")
  IO.FS.writeFile (out / "finalize.json") ((Json.mkObj [("slot", .num c.slot), ("bankHash", .str (hexL c.bank)),
    ("data", .str (hexL (finalizeData c.rows c.slot c.notar c.fin c.opened)))]).compress ++ "\n")
  return 0

end Dreggference.Evm.AlpenglowCertVerifier
