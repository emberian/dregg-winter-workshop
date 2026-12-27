-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs
import Dreggference.Evm.SolanaRecordsWprg
import Dreggference.Evm.ForcedInclusionInbox
import Dreggference.Evm.SendRun
import Dreggference.Evm.AlpenglowCertData
import Lean.Data.Json

/-!
# The contracts of one EVM chain as one deployment

`KeccakSlabPcs`, `KeccakSlabVerifierJ128`, `WhirOrderGate.gate`, `OrderEscrow.escrow`, `ForcedInclusionInbox.inbox` and `AlpenglowCertVerifier.verifier`. The first four are
linked in that order, and the gate also to the last: what each is built with is the address of the ones it calls, and every address is a `CREATE2` address of the bytes. `bundle` writes them for `dreggference/scripts/deploy-crosschain-escrow.mjs`, and
`run` deploys those bytes under Jaune and takes one order each way through them.

* **The verifier is made with its commitment contract** (`verifierInit`). `initialize(address)` is anybody's to call, once. If a deployment made the contract first and called
  it after, somebody else could call it in between with a contract that says yes to everything, and the gate would admit any root. Here the creation code writes the slot, so
  `initialize` never succeeds, and the verifier's address is of that commitment contract and no other.
* **An escrow's name is its chain's and its gate's** (`originOf`). The terms of an order name it, so one order is for one escrow.
* **One key serves successive batches** (`SolanaRecordsWprg`). The configured authority registers each anchor before admission, and the gate takes it only with a bank hash
  that the voters in `setup.json` finalized at the batch's slot (`AlpenglowCertVerifier`). They are the voters of ONE epoch, so a deployment registers no anchor of a later
  epoch. The root of the records is the authority's word.
  The rehearsal supplies those calls locally. New orders stay closed until a live publisher can supply future anchors.
-/

namespace Dreggference.Evm.CrosschainDeploy
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Run Dreggference.Evm.WhirOrderGate
open Dreggference.Evm.SolanaRecordsWprg (RecordsConfig recordsWprg vkDigest recordsWitnessInputs traceCheck emptyRoot)
open Lean (Json)
set_option autoImplicit false

/-! ## Bytes -/

def tag (s : String) : List UInt8 := s.toUTF8.toList
def num (b : List UInt8) : Nat := Bytes.toNat b
/-- The last `n` bytes of the word `k`. -/
def be (n k : Nat) : List UInt8 := (abi [k]).drop (32 - n)
def selector (n : Nat) : List UInt8 := be 4 n
def padded (b : List UInt8) : List UInt8 := b ++ List.replicate ((32 - b.length % 32) % 32) 0

def hexOf (b : List UInt8) : String :=
  let digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  b.foldl (fun s x => (s.push (digit (x.toNat / 16))).push (digit (x.toNat % 16))) "0x"

def unhex (s : String) : Except String (List UInt8) := do
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 87)
    else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 55) else throw s!"{c} is no hex digit"
  let rec go : List Char → List UInt8 → Except String (List UInt8)
    | a :: b :: l, acc => do go l (UInt8.ofNat (16 * (← digit a) + (← digit b)) :: acc)
    | [_], _ => throw "half a byte"
    | [], acc => pure acc.reverse
  match s.toList with
  | '0' :: 'x' :: l => go l []
  | _ => throw "hex begins with 0x"

/-! ## Creation -/

/-- The factory that has one address on every chain: call data is a salt and a creation code. -/
def factory : Nat := 0x4e59b44847b379578588920ca78fbf26c0b4956c

def create2 (salt : Nat) (init : List UInt8) : Nat :=
  keccakNat ([0xff] ++ be 20 factory ++ be 32 salt ++ be 32 (keccakNat init)) % 2 ^ 160

-- An example of EIP-1014: the deployer deadbeef, the salt cafebabe and the code deadbeef.
#guard keccakNat ([0xff] ++ be 20 0x00000000000000000000000000000000deadbeef ++ be 32 0xcafebabe ++ be 32 (keccakNat [0xde, 0xad, 0xbe, 0xef])) % 2 ^ 160 ==
  0x60f3f640a8508fc6a86d45df051962668e1e8ac7

/-- Creation code that returns `runtime`, after the instructions `before`. -/
def initOf (before runtime : List UInt8) : List UInt8 :=
  before ++ encodePush2 runtime.length ++ [0x80] ++ encodePush2 (before.length + 11) ++ [0x5f, 0x39, 0x5f, 0xf3] ++ runtime

/-- Creation code of the verifier: `PUSH20 pcs PUSH0 SSTORE`, and then it returns the runtime. -/
def verifierInit (pcs : Nat) (runtime : List UInt8) : List UInt8 := initOf ([0x73] ++ be 20 pcs ++ [0x5f, 0x55]) runtime

#guard KeccakSlab.slotPcs == 0

/-- An escrow's name, from its chain and its gate. -/
def originOf (chain gate : Nat) : Nat := keccakNat (tag "DRGXC/ORIGIN/v1" ++ be 32 chain ++ be 32 gate)

/-- The name of a vault of Solana (`dsig_solana_wire::vault_order::scope`). -/
def scopeOf (program genesis vault : Nat) : Nat := keccakNat (tag "DRGPOOL5/SCOPE/v1" ++ be 32 program ++ be 32 genesis ++ be 32 vault)

/-! ## The tree of a batch -/

/-- The level above one whose empty places are `z`. -/
def up (z : Nat) : List Nat → List Nat
  | a :: b :: l => node a b :: up z l
  | [a] => [node a z]
  | [] => []

/-- Occupied places and the empty subtree hash at each level, leaves first. -/
abbrev TreeRows := List (Array Nat × Nat)

def treeRows (leaves : List Nat) : TreeRows :=
  let rec go : Nat → Nat → List Nat → TreeRows
    | 0, z, xs => [(xs.toArray, z)]
    | n + 1, z, xs => (xs.toArray, z) :: go n (node z z) (up z xs)
  go depth 0 leaves

def rootOf (leaves : List Nat) : Nat :=
  match (treeRows leaves).getLast? with
  | some (row, z) => row.getD 0 z
  | none => emptyRoot depth

def pathFrom (rows : TreeRows) (i : Nat) : List Nat :=
  (rows.take depth).zipIdx.map fun ((row, z), k) => row.getD ((i >>> k) ^^^ 1) z

def pathOf (leaves : List Nat) (i : Nat) : List Nat :=
  pathFrom (treeRows leaves) i

/-- The hash of a record as the escrow asks the gate for it: of what is behind the terms in the call that settles. -/
def leafOf (settle : List UInt8) : Nat := keccakNat (settle.drop 394)

/-! ## What a deployment is made of -/

structure Batch where
  seq : Nat
  bankHash : Nat
  root : Nat
  leaves : List Nat

structure Setup where
  chain : Nat
  salt : Nat
  program : Nat
  genesis : Nat
  vault : Nat
  minSlot : Nat
  anchorAuthority : Nat
  gap : Nat
  /-- The table of voters whose certificates the gate takes, ranked: Solana's for one epoch. -/
  rows : List AlpenglowCertVerifier.Row
  voters : AlpenglowCertVerifier.Params
  head : Batch
  rest : List Batch
  /-- A name for the escrow instead of `originOf`: for a rehearsal of orders that were made for that name. -/
  origin : Option Nat

def Setup.batches (s : Setup) : List Batch := s.head :: s.rest

structure Abi where
  signature : String
  selector : Nat
  /-- How the arguments are laid out: `abi`, or in so many bytes without any encoding. -/
  layout : String := "abi"
  payable : Bool := false

structure Contract where
  name : String
  init : List UInt8
  runtime : List UInt8
  address : Nat
  /-- What the bytes were built with. -/
  built : List (String × Json)
  abi : List Abi
  /-- The storage it is made with. -/
  storage : List (Nat × Nat) := []

structure Linked where
  setup : Setup
  cfg : RecordsConfig
  target : Nat
  origin : Nat
  pcs : Contract
  verifier : Contract
  gate : Contract
  escrow : Contract
  inbox : Contract
  certificates : Contract

def Linked.all (l : Linked) : List Contract := [l.pcs, l.verifier, l.gate, l.escrow, l.inbox, l.certificates]

def pcsAbi : List Abi := [⟨"pcsVerify(uint256[64],bytes)", (abiSelector32 "pcsVerify(uint256[64],bytes)").toNat, "abi", false⟩]
def verifierAbi : List Abi := ["verifyReceipt(bytes32,bytes32,bytes)", KeccakSlab.stageSig, "pcs()"].map fun s => ⟨s, (abiSelector32 s).toNat, "abi", false⟩
def gateAbi : List Abi := [
  ⟨"admitBatch(bytes32,uint64,bytes32,bytes)", Sel.admitBatch, "abi", false⟩,
  ⟨"proveLeaf(bytes32,bytes32,uint256,bytes32[16])", Sel.proveLeaf, "abi", false⟩,
  ⟨"known(bytes32)", OrderEscrow.Sel.known, "abi", false⟩,
  ⟨"admitted(bytes32)", Sel.admitted, "abi", false⟩,
  ⟨"latest()", Sel.latest, "abi", false⟩,
  ⟨"setAnchor(bytes32,uint64,bytes32,bytes32)", Sel.setAnchor, "abi", false⟩,
  ⟨"anchored(bytes32)", Sel.anchored, "abi", false⟩]
def escrowAbi : List Abi := [⟨"fund()", OrderEscrow.Sel.fund, "packed:DRGXC/TERMS/v1,terms[376]", true⟩,
  ⟨"settle()", OrderEscrow.Sel.settle, "packed:DRGXC/TERMS/v1,terms[376],JSP2REV1/ACCOUNT/v1,program[32],genesis[32],record[32],outcome[101]", false⟩]
def inboxAbi : List Abi := [⟨"force(uint256,address,bytes)", ForcedInclusionInbox.Sel.force, "abi", false⟩, ⟨"head()", ForcedInclusionInbox.Sel.head, "abi", false⟩]

def certAbi : List Abi := [⟨"finalize()", AlpenglowCertVerifier.Sel.finalize, "packed:AlpenglowCertVerifier.finalizeC", false⟩,
  ⟨"finalizedBank(uint64)", AlpenglowCertVerifier.Sel.finalizedBank, "abi", false⟩, ⟨"pinned()", AlpenglowCertVerifier.Sel.pinned, "abi", false⟩]

#guard (gateAbi ++ escrowAbi ++ inboxAbi ++ certAbi).all fun a => (abiSelector32 a.signature).toNat == a.selector

def compiled (name : String) : Except String ByteArray → Except String (List UInt8)
  | .ok b => pure b.toList
  | .error e => throw s!"{name} does not compile: {e}"

def jword (n : Nat) : Json := .str (hexOf (be 32 n))
def jaddr (n : Nat) : Json := .str (hexOf (be 20 n))

def batchAnchor (cfg : RecordsConfig) (b : Batch) : Nat :=
  SolanaRecordsWprg.batchAnchorDigest cfg.program cfg.genesis b.seq b.root b.bankHash

def link (s : Setup) : Except String Linked := do
  let make (name : String) (runtime init : List UInt8) (built : List (String × Json)) (abi : List Abi) (storage : List (Nat × Nat) := []) : Contract :=
    { name, init, runtime, address := create2 s.salt init, built, abi, storage }
  unless s.batches.all fun b => b.root < 2 ^ 256 ∧ b.bankHash < 2 ^ 256 ∧ b.bankHash ≠ 0 ∧ s.minSlot ≤ b.seq ∧ b.seq < 2 ^ 63 do throw "a batch that no proof is of"
  unless s.batches.all (fun b =>
    let rows := treeRows b.leaves
    b.leaves.zipIdx.all fun (l, i) => climbs l i (pathFrom rows i) == b.root) do
    throw "a path that does not end at its root"
  let pcsCode ← compiled "KeccakSlabPcs" KeccakSlab.Pcs.keccakSlabPcsProg.compile
  let pcs := make "KeccakSlabPcs" pcsCode (initOf [] pcsCode) [] pcsAbi
  let verifierCode ← compiled "KeccakSlabVerifierJ128" KeccakSlab.stagedJ128.compile
  let verifier := make "KeccakSlabVerifierJ128" verifierCode (verifierInit pcs.address verifierCode) [("pcs", jaddr pcs.address)] verifierAbi [(0, pcs.address)]
  let certCode ← compiled "AlpenglowCertVerifier" (AlpenglowCertVerifier.verifier s.voters).prog.compile
  let certificates := make "AlpenglowCertVerifier" certCode (initOf [] certCode)
    [("table", jword s.voters.table), ("voters", .num s.voters.voters), ("shredVersion", .num s.voters.version), ("firstSlot", .num s.voters.first),
     ("slots", .num s.voters.width)] certAbi
  if small : s.program < 2 ^ 256 ∧ s.genesis < 2 ^ 256 ∧ s.minSlot < 2 ^ 63 then
    let cfg := RecordsConfig.mk s.program s.genesis s.minSlot small
    let vk := vkDigest cfg
    let target := scopeOf s.program s.genesis s.vault
    if hg : verifier.address < 2 ^ 160 ∧ vk < 2 ^ 256 ∧ s.program < 2 ^ 256 ∧ s.genesis < 2 ^ 256 ∧ s.anchorAuthority < 2 ^ 160 ∧
        certificates.address < 2 ^ 160 then
      let gateCode ← compiled "WhirOrderGate" (gate ⟨verifier.address, vk, s.program, s.genesis, s.anchorAuthority, certificates.address, hg⟩).prog.compile
      let gate := make "WhirOrderGate" gateCode (initOf [] gateCode)
        [("verifier", jaddr verifier.address), ("vkDigest", jword vk), ("program", jword s.program), ("genesis", jword s.genesis),
         ("anchorAuthority", jaddr s.anchorAuthority), ("certificates", jaddr certificates.address)] gateAbi
      let origin := s.origin.getD (originOf s.chain gate.address)
      if origin = 0 ∨ origin = target then throw "an escrow needs a name of its own"
      if he : origin < 2 ^ 256 ∧ target < 2 ^ 256 ∧ s.program < 2 ^ 256 ∧ s.genesis < 2 ^ 256 ∧ gate.address < 2 ^ 160 then
        let escrowCode ← compiled "OrderEscrow" (OrderEscrow.escrow ⟨origin, target, s.program, s.genesis, gate.address, he⟩).prog.compile
        let escrow := make "OrderEscrow" escrowCode (initOf [] escrowCode)
          [("origin", jword origin), ("target", jword target), ("program", jword s.program), ("genesis", jword s.genesis), ("gate", jaddr gate.address)] escrowAbi
        if hi : s.gap < 2 ^ 64 then
          let inboxCode ← compiled "ForcedInclusionInbox" (ForcedInclusionInbox.inbox ⟨s.gap, hi⟩).prog.compile
          let inbox := make "ForcedInclusionInbox" inboxCode (initOf [] inboxCode) [("gap", .num s.gap)] inboxAbi
          return { setup := s, cfg, target, origin, pcs, verifier, gate, escrow, inbox, certificates }
        else throw "a gap of 2^64 seconds or more"
      else throw "an escrow's parameter is no word"
    else throw "a gate's parameter is no word"
  else throw "a program, a genesis hash or a slot out of range"

/-! ## A creation under Jaune -/

/-- The same CREATE2 factory as the deployment script. Running the entire
transaction includes the salt, init code, CREATE2 and runtime code deposit. -/
def factoryCode : List UInt8 :=
  [0x7f] ++ List.replicate 31 0xff ++ [0xe0, 0x36, 0x01, 0x60, 0x00, 0x81, 0x60, 0x20,
    0x82, 0x37, 0x80, 0x35, 0x82, 0x82, 0x34, 0xf5, 0x80, 0x15, 0x15, 0x60, 0x39,
    0x57, 0x81, 0x82, 0xfd, 0x5b, 0x80, 0x82, 0x52, 0x50, 0x50, 0x50, 0x60, 0x14, 0x60, 0x0c, 0xf3]

def created (salt : Nat) (w : Jaune.State) (c : Contract) : Except String Jaune.State := do
  let tx := sendOrder w 0 0xa11 factory 0 (be 32 salt ++ c.init)
  unless tx.fits && tx.ok && tx.output == be 20 c.address do
    throw s!"creation of {c.name} failed or exceeded transaction limits ({tx.tx} gas, ≤{tx.signedBytes} bytes)"
  let account := tx.world.get (adr c.address)
  unless account.code.toList == c.runtime do throw s!"wrong runtime for {c.name}"
  for k in List.range 8 do
    unless (account.storage.get (Nat.toU256 k)).toNat == ((c.storage.lookup k).getD 0) do throw s!"slot {k} of a new {c.name}"
  return tx.world

def deployed (l : Linked) : Except String Jaune.State :=
  l.all.foldlM (created l.setup.salt) (Cost.GasRun.deploy [(adr factory, ⟨factoryCode.toArray⟩)])

/-! ## The setup and the bundle as JSON -/

def field (j : Json) (k : String) : Except String Json := (j.getObjVal? k).mapError fun _ => s!"no {k}"
def bytesAt (j : Json) (k : String) : Except String (List UInt8) := do unhex (← (← field j k).getStr?)
def wordAt (j : Json) (k : String) : Except String Nat := do
  let b ← bytesAt j k
  unless b.length = 32 do throw s!"{k} has {b.length} bytes and not 32"
  return num b
def natAt (j : Json) (k : String) : Except String Nat := do (← field j k).getNat?

def batchOf (j : Json) : Except String Batch := do
  let (seq, bankHash) := (← natAt j "seq", ← wordAt j "bankHash")
  let leaves ← match j.getObjVal? "leaves" with
    | .ok ls => (← ls.getArr?).toList.mapM fun x => do return num (← unhex (← x.getStr?))
    | .error _ => pure []
  if leaves.isEmpty then return ⟨seq, bankHash, ← wordAt j "root", []⟩
  if leaves.length > 2 ^ depth then throw "more records than a tree has places"
  return ⟨seq, bankHash, rootOf leaves, leaves⟩

/-- The voters of an epoch as `evm-crosschain-deploy certificate` writes them. They have to be in Votor's order, with keys of the subgroup. Whether each had a proof of
possession of its key is not in the file: Solana's vote program checks that before a key is in the stakes. -/
def votersOf (j : Json) : Except String (List AlpenglowCertVerifier.Row × AlpenglowCertVerifier.Params) := do
  let stakes ← (← (← field j "rows").getArr?).toList.mapM fun r => do
    let some stake := (← (← field r "stake").getStr?).toNat? | throw "a stake that is no number"
    return (⟨← bytesAt r "vote", ← bytesAt r "node", stake, ← bytesAt r "key"⟩ : AlpenglowCertVerifier.Stake)
  unless AlpenglowCertVerifier.rankStakes stakes == stakes do throw "the voters are not in their order"
  let rows ← AlpenglowCertVerifier.rowsOf stakes
  return (rows, ← AlpenglowCertVerifier.paramsOf rows (← natAt j "version") (← natAt j "epoch") (← natAt j "width"))

def setupOf (j : Json) : Except String Setup := do
  let (chain, salt, program, genesis, vault) := (← natAt j "chainId", ← wordAt j "salt", ← wordAt j "program", ← wordAt j "genesis", ← wordAt j "vault")
  let (minSlot, gap) := (← natAt j "minSlot", ← natAt j "gap")
  let authorityBytes ← bytesAt j "anchorAuthority"
  unless authorityBytes.length = 20 do throw "anchorAuthority needs 20 bytes"
  let anchorAuthority := num authorityBytes
  if anchorAuthority = 0 then throw "missing anchor authority"
  let origin ← match j.getObjVal? "origin" with
    | .ok _ => some <$> wordAt j "origin"
    | .error _ => pure none
  let (rows, voters) ← votersOf (← field j "voters")
  match ← (← (← field j "batches").getArr?).toList.mapM batchOf with
  | [] => throw "a rehearsal needs at least one batch"
  | head :: rest => return { chain, salt, program, genesis, vault, minSlot, anchorAuthority, gap, rows, voters, head, rest, origin }

def Contract.json (c : Contract) : Json := .mkObj [
  ("name", .str c.name), ("address", jaddr c.address),
  ("built", .mkObj c.built),
  ("runtimeBytes", .num c.runtime.length), ("codeHash", jword (keccakNat c.runtime)),
  ("initBytes", .num c.init.length), ("initCodeHash", jword (keccakNat c.init)),
  ("functions", .arr (c.abi.map fun a => Json.mkObj [("signature", .str a.signature), ("selector", .str (hexOf (selector a.selector))),
    ("layout", .str a.layout), ("payable", .bool a.payable)]).toArray),
  ("storage", .arr (c.storage.map fun (k, v) => Json.arr #[jword k, jword v]).toArray),
  ("runtime", .str (hexOf c.runtime)), ("initCode", .str (hexOf c.init))]

/-- The epoch gate is deployed with immutable window, program, genesis and
vault. Read these fields back before deriving the native escrow. Its origin
names the gate and chain, with no override. Legacy bundles stay record-only. -/
def epochEscrow (j : Json) : Except String Contract := do
  let (chain, salt, program, genesis, vault) := (← natAt j "chainId", ← wordAt j "salt", ← wordAt j "program",
    ← wordAt j "genesis", ← wordAt j "vault")
  let gateBytes ← bytesAt j "gate"
  let gateAddr := num gateBytes
  let grace ← natAt j "refundDelay"
  let stop ← natAt j "expiresAt"
  unless gateBytes.length = 20 ∧ gateAddr ≠ 0 ∧ grace > 0 ∧ grace < stop ∧ stop < 2^64 do
    throw "invalid gate or refund window"
  let origin := originOf chain gateAddr
  let target := scopeOf program genesis vault
  let win : OrderEscrow.Window ←
    if h : 0 < (UInt64.ofNat grace).toNat then pure ⟨UInt64.ofNat grace, UInt64.ofNat stop, h⟩
    else throw "empty settlement window"
  if he : origin < 2 ^ 256 ∧ target < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ gateAddr < 2 ^ 160 then
    let code ← compiled "EpochOrderEscrow" (OrderEscrow.clockEscrow ⟨origin,target,program,genesis,gateAddr,he⟩ win).prog.compile
    let init := initOf [] code
    return ⟨"EpochOrderEscrow", init, code, create2 salt init,
      [("origin", jword origin), ("target", jword target), ("program", jword program), ("genesis", jword genesis),
       ("vault", jword vault), ("gate", jaddr gateAddr), ("refundDelay", .num grace), ("expiresAt", .num stop)],
      escrowAbi ++ [⟨"refund()", OrderEscrow.Sel.refund, "packed:DRGXC/TERMS/v1,terms[376]", false⟩], []⟩
  else throw "invalid escrow scope"

def emitEpochEscrow (dir : System.FilePath) : IO UInt32 := do
  let c ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "epoch.json")) >>= epochEscrow)
  IO.FS.writeFile (dir / "epoch-escrow.json") (c.json.pretty ++ "\n")
  return 0

def Batch.json (cfg : RecordsConfig) (b : Batch) : Json :=
  let rows := treeRows b.leaves
  .mkObj [
    ("seq", .num b.seq), ("root", jword b.root), ("bankHash", jword b.bankHash), ("anchor", jword (batchAnchor cfg b)),
    ("statementsRoot", jword (SolanaRecordsWprg.recordsStatementsRoot cfg b.seq b.root (batchAnchor cfg b))),
    ("records", .arr (b.leaves.zipIdx.map fun (l, i) => Json.mkObj [("leaf", jword l), ("index", .num i),
      ("siblings", .arr ((pathFrom rows i).map jword).toArray)]).toArray)]

def Linked.json (l : Linked) : Json := .mkObj [
  ("format", .str "dregg-crosschain-evm/v1"),
  ("chainId", .num l.setup.chain), ("factory", jaddr factory), ("salt", jword l.setup.salt),
  ("origin", jword l.origin), ("originIsDerived", .bool l.setup.origin.isNone), ("target", jword l.target),
  ("program", jword l.setup.program), ("genesis", jword l.setup.genesis), ("vault", jword l.setup.vault),
  ("gap", .num l.setup.gap),
  -- Rehearsals supply anchors locally. A live deployment still needs a publisher.
  ("openToNewOrders", .bool false),
  ("records", .mkObj [("vkDigest", jword (vkDigest l.cfg)), ("minSlot", .num l.setup.minSlot), ("batches", .arr (l.setup.batches.map (Batch.json l.cfg)).toArray)]),
  ("contracts", .arr (l.all.map Contract.json).toArray)]

def u64s (ws : List (BitVec 64)) : ByteArray := ws.foldl Dsig.Compiler.SlabCircuit.pushU64LE .empty

/-- The public words of the circuit: one copy, and their places as `u16`s. -/
def publicPlaces (cfg : RecordsConfig) : ByteArray :=
  (SolanaRecordsWprg.solanaRecordsCircuit cfg).pubIoWords.foldl
    (fun b w => (b.push (UInt8.ofNat (w % 256))).push (UInt8.ofNat (w / 256))) (ByteArray.mk #[0])

def linkedIn (dir : System.FilePath) : IO Linked := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "setup.json")) >>= setupOf >>= link)

/-- `DIR/setup.json` to `DIR/bundle.json`, once the creation codes have run; and what
`cargo run --release -p dreggference-wire --example erc8551_screen -- DIR j128` proves the batches from. -/
def emit (dir : System.FilePath) : IO UInt32 := do
  let l ← linkedIn dir
  let _ ← IO.ofExcept (deployed l)
  for (b, i) in l.setup.batches.zipIdx do
    let input := recordsWitnessInputs l.cfg b.seq b.root (batchAnchor l.cfg b) b.bankHash
    unless traceCheck l.cfg input 1#64 do throw (.userError s!"batch {b.seq} has no trace")
    IO.FS.writeBinFile (dir / s!"records.batch{i}.in") (u64s input)
  IO.FS.writeBinFile (dir / "records.wprg") (recordsWprg l.cfg)
  IO.FS.writeBinFile (dir / "records.pub") (publicPlaces l.cfg)
  IO.FS.writeFile (dir / "bundle.json") (l.json.pretty ++ "\n")
  for c in l.all do
    IO.println s!"{c.name}: {c.runtime.length} bytes, code hash {hexOf (be 32 (keccakNat c.runtime))}, at {hexOf (be 20 c.address)}"
  return 0

/-! ## One order each way -/

/-- `DIR/calls.json`: what the Rust side of the wallet, the solver and the inbox made (`panzk-zkvm/tests/evm_crosschain.rs`). -/
structure Calls where
  maker : Nat
  wei : Nat
  payee : Nat
  now : Nat
  fund : List UInt8
  settle : List UInt8
  fundLate : List UInt8
  settleLate : List UInt8
  user : Nat
  force : List UInt8
  payload : List UInt8
  recipient : Nat

def callsOf (j : Json) : Except String Calls := do
  let n (k : String) : Except String Nat := num <$> bytesAt j k
  return ⟨← n "maker", ← n "wei", ← n "payee", ← natAt j "now", ← bytesAt j "fund", ← bytesAt j "settle", ← bytesAt j "fundLate", ← bytesAt j "settleLate", ← n "user",
    ← bytesAt j "force", ← bytesAt j "payload", ← n "recipient"⟩

/-- Deploy the bundle, fund two orders, admit the batch by its proof, settle one for the solver and one for the maker, and send the inbox an entry. `DIR/gas.json` has what
each call took. -/
def run (dir : System.FilePath) : IO UInt32 := do
  let l ← linkedIn dir
  let c ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "calls.json")) >>= callsOf)
  let envelope := (← IO.FS.readBinFile (dir / "records.batch0.j128.env")).toList
  let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
  let send := sendOrder
  let admits (w : Jaune.State) (d : List UInt8) : OrderTx := send w c.now 0xa11 l.gate.address 0 d
  let gas ← IO.mkRef ([] : List (String × Json))
  let does (what : String) (s : OrderTx) : IO Jaune.State := do
    check s!"{what} was refused with {hexOf s.output}" s.ok
    check s!"{what} exceeded transaction limits ({s.tx} gas, ≤{s.signedBytes} bytes)" s.fits
    IO.println s!"{what}: {s.gas} gas, {s.tx} as a transaction, {s.calldataBytes} calldata bytes, ≤{s.signedBytes} signed bytes"
    (← IO.getStdout).flush
    gas.modify (· ++ [(what, .mkObj [("call", .num s.gas), ("transaction", .num s.tx),
      ("calldataBytes", .num s.calldataBytes), ("signedBytesBound", .num s.signedBytes)])])
    return s.world
  let refuses (what : String) (s : OrderTx) : IO Unit := check s!"{what} did not revert within budget" s.reverted
  let (verifierA, gateA, escrowA, inboxA) := (l.verifier.address, l.gate.address, l.escrow.address, l.inbox.address)
  let anyone := 0xa11
  let b := l.setup.head
  let mut w ← IO.ofExcept (deployed l)
  w := (w.addBalance (adr c.maker) (Nat.toU256 (4 * c.wei))).addBalance (adr c.user) (Nat.toU256 ether)
  let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
  let asks (w : Jaune.State) (a sel : Nat) (args : List Nat) : Nat := num (send w c.now anyone a 0 (selector sel ++ abi args)).output
  let sel (s : String) : Nat := (abiSelector32 s).toNat
  -- The verifier has its commitment contract from its creation, and nobody gives it another.
  check "the verifier's commitment contract" (asks w verifierA (sel "pcs()") [] == l.pcs.address)
  refuses "initialize" (send w c.now anyone verifierA 0 (selector (sel "initialize(address)") ++ abi [anyone]))
  -- The maker's call, as the wallet makes it.
  check "the length of the calls" (c.fund.length == 394 && c.fundLate.length == 394 && c.settle.length == 610 && c.settleLate.length == 610)
  check "each order settles by its own terms" (c.fund.drop 4 == (c.settle.drop 4).take 390 && c.fundLate.drop 4 == (c.settleLate.drop 4).take 390)
  refuses "fund, from another than the maker" (send (w.addBalance (adr anyone) (Nat.toU256 c.wei)) c.now anyone escrowA c.wei c.fund)
  refuses "fund, with less" (send w c.now c.maker escrowA (c.wei - 1) c.fund)
  w ← does "fund" (send w c.now c.maker escrowA c.wei c.fund)
  let id := keccakNat (c.fund.drop 4)
  check "the order's word" (((w.get (adr escrowA)).storage.get (Nat.toU256 id)).toNat == 1)
  refuses "fund, twice" (send w c.now c.maker escrowA c.wei c.fund)
  w ← does "fund, the order nobody fills" (send w c.now c.maker escrowA c.wei c.fundLate)
  check "the escrow has both" (bal w escrowA == 2 * c.wei)
  -- The batch by its proof.
  let (leaf, late) := (leafOf c.settle, leafOf c.settleLate)
  check "the batch's records" (b.leaves == [leaf, late])
  let anchor := batchAnchor l.cfg b
  let register (root bank : Nat) : List UInt8 :=
    selector Sel.setAnchor ++ abi [SolanaRecordsWprg.batchAnchorDigest l.cfg.program l.cfg.genesis b.seq root bank, b.seq, root, bank]
  -- The certificate comes first, from anybody.
  let certificate ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "finalize.json")) >>= (bytesAt · "data"))
  refuses "setAnchor, before the certificate" (send w c.now l.setup.anchorAuthority gateA 0 (register b.root b.bankHash))
  refuses "finalize, a changed certificate" (send w c.now anyone l.certificates.address 0 (certificate.modify (68 + 100) (· ^^^ 1)))
  w ← does "finalize" (send w c.now anyone l.certificates.address 0 certificate)
  check "the finalized bank" (asks w l.certificates.address AlpenglowCertVerifier.Sel.finalizedBank [b.seq] == b.bankHash)
  refuses "setAnchor, from another than the authority" (send w c.now anyone gateA 0 (register b.root b.bankHash))
  refuses "setAnchor, another bank hash" (send w c.now l.setup.anchorAuthority gateA 0 (register b.root (b.bankHash ^^^ 1)))
  refuses "setAnchor, another root under the digest" (send w c.now l.setup.anchorAuthority gateA 0 (selector Sel.setAnchor ++ abi [anchor, b.seq, b.root ^^^ 1, b.bankHash]))
  w ← does "setAnchor" (send w c.now l.setup.anchorAuthority gateA 0 (register b.root b.bankHash))
  check "anchor registered" (asks w gateA Sel.anchored [anchor] == 1)
  let admit (root seq : Nat) (e : List UInt8) : List UInt8 := selector Sel.admitBatch ++ abi [root, seq, anchor, 128, e.length] ++ padded e
  let rows := treeRows b.leaves
  let opens (leaf i : Nat) : List UInt8 := selector Sel.proveLeaf ++ abi ([b.root, leaf, i] ++ pathFrom rows i)
  refuses "settle, before the batch" (send w c.now anyone escrowA 0 c.settle)
  let sr := SolanaRecordsWprg.recordsStatementsRoot l.cfg b.seq b.root anchor
  let (frontEnv, opening) ← IO.ofExcept (KeccakSlab.splitEnvelope envelope)
  let stage := KeccakSlab.stageData (vkDigest l.cfg) sr frontEnv
  let preview := send w c.now anyone verifierA 0 (stage 0)
  check "opening preview" (preview.fits && preview.ok && preview.output.length == 32 * KeccakSlab.stateWords)
  let packet := KeccakSlab.stagedReceipt opening preview.output
  let front := send w c.now anyone verifierA 0 (stage (keccakNat packet))
  let staged ← does "stageFront" front
  check "same state as the preview" (front.output == preview.output)
  check "staging alone cannot admit" (asks staged gateA Sel.admitted [b.root] == 0 && asks staged gateA Sel.latest [] == 0)
  refuses "admitBatch before staging" (admits w (admit b.root b.seq packet))
  w := staged
  refuses "admitBatch, a changed transcript" (admits w (admit b.root b.seq (packet.modify (4 + 32 * KeccakSlab.hoWords) (· ^^^ 1))))
  refuses "admitBatch, another root" (admits w (admit (b.root ^^^ 1) b.seq packet))
  refuses "admitBatch, another number" (admits w (admit b.root (b.seq + 1) packet))
  refuses "admitBatch, a changed proof" (admits w (admit b.root b.seq (packet.modify (packet.length - 1) (· ^^^ 1))))
  w ← does "admitBatch" (admits w (admit b.root b.seq packet))
  check "the root" (asks w gateA Sel.admitted [b.root] == 1 && asks w gateA Sel.latest [] == b.seq)
  refuses "settle, before its record is opened" (send w c.now anyone escrowA 0 c.settle)
  w ← does "proveLeaf" (send w c.now anyone gateA 0 (opens leaf 0))
  w ← does "settle, filled" (send w c.now anyone escrowA 0 c.settle)
  check "the solver's ether" (bal w c.payee == c.wei && bal w escrowA == c.wei)
  refuses "settle, twice" (send w c.now anyone escrowA 0 c.settle)
  w ← does "proveLeaf, the expiry" (send w c.now anyone gateA 0 (opens late 1))
  let before := bal w c.maker
  w ← does "settle, expired" (send w c.now anyone escrowA 0 c.settleLate)
  check "the maker's ether" (bal w c.maker == before + c.wei && bal w escrowA == 0)
  refuses "settle the expired one twice" (send w c.now anyone escrowA 0 c.settleLate)
  -- The inbox.
  let entry : ForcedInclusionInbox.Entry := ⟨.trade, c.recipient, keccakNat c.payload, c.now⟩
  w ← does "force" (send w c.now c.user inboxA 0 c.force)
  let head := send w c.now anyone inboxA 0 (selector ForcedInclusionInbox.Sel.head)
  check "the inbox's chain" (head.fits && head.ok && head.output == abi [1, ForcedInclusionInbox.chainOf [entry]])
  IO.FS.writeFile (dir / "gas.json") ((Json.mkObj (← gas.get)).pretty ++ "\n")
  IO.println "all checks passed"
  return 0

end Dreggference.Evm.CrosschainDeploy
