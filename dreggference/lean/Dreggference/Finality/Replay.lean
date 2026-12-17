-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Linked
import Dreggference.Finality.Mainnet
import Dreggference.Finality.LiveHead
import Dreggference.Finality.BankReplay
import Dreggference.Finality.VotorReplay

/-! The replay takes raw data, a pinned deployment, and a trusted native
BLS primitive. The Fulu reader itself selects each key and signing root.
Both typed inputs and the byte projection must match the signed VM run. -/
namespace Dreggference.Finality.Replay
open Lean (Json)
open HeadBytes
open Solana
set_option autoImplicit false

def bytes (file : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile file).data.toList

def document (file : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file))

private def publish (path : System.FilePath) (anchor : Head) (input : Program.Input)
    (expected : Bytes) : IO Head := do
  let prior := encode false anchor
  let some post := Program.publish Mainnet.clock prior expected input
    | throw (IO.userError "finality decision")
  let some (true,head) := decode post | throw (IO.userError "published head")
  unless (← bytes path) == prior ++ post do throw (IO.userError "VM/Lean head bytes differ")
  LiveHead.fixtureAgainst Mainnet.clock.window path anchor [LiveHead.payload input.route.last]
  return head

def historical (fixture binary trace : System.FilePath) : IO Unit := do
  let j ← document fixture
  let plan ← Mainnet.authenticate LiveHead.mainnetAnchor j binary
  let .cross first _ last := plan.route | throw (IO.userError "expected mainnet handoff")
  let expected ← IO.ofExcept (LightJson.word
    (.str "0x86df9345961b5da27d7f75a1db0d95f1d04e2c28d6aaaf9d6d6c34da695054b3"))
  let _ ← publish (trace / "mainnet.head") LiveHead.mainnetAnchor plan expected.toList
  IO.println s!"Fulu handoff {first.vote.finalized} → {last.vote.finalized} with {first.vote.count}/{last.vote.count} selected positions and two verified BLS aggregates"

/-- Fixed local genesis test policy. This is the deterministic SDK committee,
not an Ethereum mainnet deployment. Never derive the anchor from the update. -/
def localGenesis : Ssz.Word := Vector.replicate 32 0x53

def privateAnchor : Head :=
  let scope : History.Scope :=
    ⟨readBE (List.replicate 32 4),31337,0x5fbdb2315678afecb367f032d93f642f64180aa3,
      0xbf5e497e402f96a79f8cfda9afba2bfbfc68854d37ccf8d848ea6d307c36f9dd⟩
  ⟨packLane scope (Fulu.number localGenesis),
    0x185218a1c0e5eb7fd68abf31f2d84b22e665da1ccd358f7de26dd1d4762946c3,15867904,0,15868416⟩

def escrow (dir binary trace : System.FilePath) : IO Unit := do
  let j ← document (trace / "paid.update")
  let plan ← Mainnet.authenticate privateAnchor j binary
  let .same _ := plan.route | throw (IO.userError "expected direct finality")
  let pin ← bytes (dir / "pin.bin")
  let head ← publish (trace / "paid.head") privateAnchor plan (pin.take 32)
  unless (projection head).2 == pin do throw (IO.userError "deployment binding")
  let w : Linked.Witness := ⟨encode false privateAnchor,pin.take 32,plan,
    ← bytes (dir / "fill.bin"),← bytes (trace / "paid.bin")⟩
  let some result := Linked.run Mainnet.clock w | throw (IO.userError "funded receipt or ledger effect")
  unless result.reader.head == head do throw (IO.userError "wrong settlement root")
  Funded.fixtureAgainst (trace / "paid.bin") head
  IO.println s!"BLS → signed head → ordered vault receipt → outbox → paid solver, {result.receipt.count} insertion"

def run (root trace tools : System.FilePath) : IO Unit := do
  let consensus := root / "consensus"
  let binary := tools / "eth-replay"
  let capture := consensus / "research" / "eth" / "mainnet.json"
  let dir := root / "dreggference" / "crates" / "dreggference-wire" / "tests" / "fixtures" / "solana-fill-evidence"
  Transport.auditCapture capture
  historical capture binary trace
  LiveHead.succession (trace / "succession.head")
  escrow dir binary trace
  Receipt.fixture dir
  Osaka.fixture dir
  Osaka.webFixture (root / "dreggference" / "web" / "src" / "flows" / "osaka.json")
  Votor.fixture (consensus / "research" / "epoch")
  BankReplay.fixture (trace / "run10") (consensus / "research" / "deployment" / "pins.json") (tools / "bank-replay")

end Dreggference.Finality.Replay

def main (args : List String) : IO Unit := do
  let [root,trace,tools] := args | throw (IO.userError "expected workspace, private trace, trusted binary directory")
  Dreggference.Finality.Replay.run root trace tools
