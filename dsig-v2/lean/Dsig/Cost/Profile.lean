import Dsig.Cost.Hiding
import Dsig.Cost.PlanTable
import Dsig.Cost.Timing
import Dsig.Cost.Solana

/-!
# Rows by destination, at the common profile

Two things decide what an opening's row should minimise, and neither is the size alone.

**The tiers.** `Target.everyday80` is the default hiding tier by its own definition (both query
budgets, 32-byte digests); `Target.classical128` the stricter named tier at 48 bytes; and
`Target.common128` (`Dsig.ConcreteSecurity.BinPcsPlan`) is the level other
deployed hash-based systems report and the Ethereum Foundation's zkEVM requirement asks for the
end of 2026 (`soundcalc`: 128-bit provable security, the least round-by-round level over the
rounds, in the unique-decoding or Johnson regime, grinding added in full to the query round,
256-bit hashes, no adversary query budget; proofs of at most 300 KiB). The stricter targets
(`classical128`, `qrom128`, `qrom148`) stay as named options.

**The destination.** A proof that is posted to or verified on a chain pays for its bytes and its
queries there (Solana: 3,805 payload bytes a transaction and 4,307 compute units a query a tree;
Ethereum: calldata and the verifier's work per query); a proof that is only folded or joined off
chain pays for the prover's time. `Destination.psPerByte` states the exchange as one number: the
picoseconds of one-core proving that saving one proof byte is worth. `chain` is 10 ms a kilobyte;
`offchain` is 0.3 ms a kilobyte. `bestFor d n target` is the row of `n` bits with the least
`score` (expected bytes plus prover time at that exchange) over every rate `1/2 .. 1/512`, every
grinding level of the plan table and every schedule (`PlanTable.bestScheduleWith`, exact byte
objective). Prover time is `Dsig.Cost.Timing`'s fit (commitment, opening and the expected
grinding, one Zen 5 core at 4.0 GHz), measured at `2^24 .. 2^30` bits and rates `1/2 .. 1/64` and
extrapolated outside that range.

`hidingFor d n target` are the valid hiding plans (`HidingPlan.valid`, first folds `5 .. 8`) at
the destination row's rate and grinding, and `hidingLead` the one a size tries first
(`Dsig.Cost.leadOf`).

`solOpening` and `evmCalldataGas` price a row's opening on the two chains: the opening's part of
the Solana verifier (`Dsig.Cost.Solana`'s per-query and upload prices; the circuit's part does not
depend on the row) and the intrinsic calldata gas of the proof's bytes (16 gas a byte; the EVM
verifier's work per query for the binary-field opening is not modelled here).
-/

namespace Dsig.Cost.Profile

open Dsig.Cost Dsig.ConcreteSecurity.BinPcsPlan

/-- Where a proof goes. -/
inductive Destination
  | chain
  | offchain
  deriving DecidableEq, Repr

def Destination.code : Destination → String
  | .chain => "chain"
  | .offchain => "offchain"

/-- Picoseconds of one-core proving that one proof byte is worth: 10 ms a kilobyte on a chain,
0.3 ms a kilobyte off it. -/
def Destination.psPerByte : Destination → Nat
  | .chain => 10000000
  | .offchain => 300000

/-- The opening's one-core prover time at a row: commitment, opening and expected grinding. -/
def proverPs (r : Row) : Nat :=
  Timing.commitPs r.bitVars r.logInvRate + Timing.openPs r.bitVars r.logInvRate r.powBits

def score (d : Destination) (r : Row) (bytes : Float) : Float :=
  bytes + (proverPs r).toFloat / d.psPerByte.toFloat

/-- The rates a row may take (`Row.shapeOk`). -/
def rates : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The row of `n` bits at `target` with the least score for the destination, and its expected
bytes. -/
def bestFor (d : Destination) (n : Nat) (target : Target) (pows : List Nat := PlanTable.powLevels) :
    Option (Row × Float) := Id.run do
  let mut best : Option (Row × Float) := none
  for rate in rates do
    let wit := PlanTable.witnesses n rate
    for pow in pows do
      let some (r, b) := PlanTable.bestScheduleWith wit n target rate pow (exact := true) | continue
      match best with
      | some (r', b') => if score d r b < score d r' b' then best := some (r, b)
      | none => best := some (r, b)
  return best

/-- The valid hiding plans of `n` bits at the destination row's rate and grinding. -/
def hidingFor (d : Destination) (n : Nat) (target : Target) : List Candidate :=
  match bestFor d n target with
  | none => []
  | some (r, _) =>
    (sizedRows n target r.logInvRate r.powBits [5, 6, 7, 8]).filterMap fun row =>
      let plan : HidingPlan := ⟨⟨row, .merged, .full⟩, uniformRows128⟩
      if plan.valid then some ⟨plan, (plan.opening.expectedBytes 1).total⟩ else none

def hidingLead (d : Destination) (n : Nat) (target : Target) : Option Candidate :=
  leadOf (hidingFor d n target)

/-- The opening's part of the Solana verifier at a row and its bytes: compute units (queries by
trees, and the uploads) and upload transactions. -/
def solOpening (r : Row) (bytes : Nat) : Nat × Nat :=
  let p := Solana.run16
  let uploads := Solana.ceilDiv bytes p.uploadPayload
  (p.perQueryTree * r.queries * r.folds.length + uploads * p.uploadTx, uploads)

/-- Intrinsic calldata gas of a proof's bytes, every byte nonzero. -/
def evmCalldataGas (bytes : Nat) : Nat := 16 * bytes

/-- One line of the profile table: the row, one-core prover milliseconds, and at each digest width
of `digests` (the row's own first) its expected bytes, Solana opening compute units and upload
transactions, and calldata gas. -/
def line (label : String) (x : Option (Row × Float)) (digests : List Nat := [32, 40, 48]) : String :=
  match x with
  | none => s!"{label}\tnone"
  | some (r, _) =>
    let cols := (r.target.digestBytes :: digests.filter (· != r.target.digestBytes)).map fun d =>
      let bytes := ((⟨r, .merged, .full⟩ : Opening).expectedBytes 1 d).total.round.toUInt64.toNat
      let (cu, txs) := solOpening r bytes
      s!"d{d}:bytes={bytes},sol_cu={cu},sol_txs={txs},calldata_gas={evmCalldataGas bytes}"
    s!"{label}\trate=1/{2 ^ r.logInvRate}\tfolds={r.folds}\tfinal={r.finalVars}\tpow={r.powBits}\tq={r.queries}\tprover_ms={proverPs r / 1000000000}\t" ++ "\t".intercalate cols

end Dsig.Cost.Profile
