import Dsig.Cost.Hiding
import Dsig.Cost.PlanTable
import Dsig.Cost.Timing
import Dsig.Cost.Solana
import Dsig.ConcreteSecurity.Destination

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
chain pays for the prover's time. A chain row is bytes first, with prover time only as a cap; an
off-chain row exchanges them at `Destination.psPerByte`, the picoseconds of one-core proving that
saving one proof byte is worth (0.3 ms a kilobyte). `bestFor d n target` searches every rate
`1/2 .. 1/512`, every grinding level of the plan table and every schedule
(`PlanTable.bestScheduleWith`, exact byte objective): for `chain`, the fewest bytes within
`chainProverCap` (4) times the fastest row's prover time, ties to fewer Solana compute units; for
`offchain`, the least `score`. Prover time is `Dsig.Cost.Timing`'s fit (commitment, opening and the expected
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

/-- Picoseconds of one-core proving that one proof byte is worth off chain, 0.3 ms a kilobyte (the
chain objective does not exchange them; its entry is unused). `Destination` is
`Dsig.ConcreteSecurity.Destination`'s, which the verifiers that choose a plan by destination read. -/
def _root_.Dsig.ConcreteSecurity.BinPcsPlan.Destination.psPerByte : Destination → Nat
  | .chain => 10000000
  | .offchain => 300000

/-- Threads the grinding runs on. Grinding is pure compute and splits across cores, while the
commitment and the opening are memory-bound and leave cores idle; so a box's grinding runs on its
physical cores less the few those phases saturate. `grindThreadsBox` is a 12-core prover less two;
`grindThreadsBrowser` a single-thread or Wasm prover, which pays every try on its one core. -/
def grindThreadsBox : Nat := 10
def grindThreadsBrowser : Nat := 1

/-- The opening's prover wall time at a row: commitment and opening on one core, and the expected
grinding split over `grindThreads` threads. -/
def proverPs (r : Row) (grindThreads : Nat := grindThreadsBox) : Nat :=
  Timing.commitPs r.bitVars r.logInvRate + Timing.openPs r.bitVars r.logInvRate 0
    + Timing.grindPs r.powBits / max 1 grindThreads

def score (d : Destination) (r : Row) (bytes : Float) (grindThreads : Nat := grindThreadsBox) : Float :=
  bytes + (proverPs r grindThreads).toFloat / d.psPerByte.toFloat

/-- The rates a row may take (`Row.shapeOk`). -/
def rates : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The opening's part of the Solana verifier at a row and its bytes: compute units (queries by
trees, and the uploads) and upload transactions. -/
def solOpening (r : Row) (bytes : Nat) : Nat × Nat :=
  let p := Solana.run16
  let uploads := Solana.ceilDiv bytes p.uploadPayload
  (p.perQueryTree * r.queries * r.folds.length + uploads * p.uploadTx, uploads)

/-- Intrinsic calldata gas of a proof's bytes, every byte nonzero. -/
def evmCalldataGas (bytes : Nat) : Nat := 16 * bytes

/-- The prover-time cap of a chain row: at most this many times the one-core prover time of the
fastest admissible row of the size (ember, 2026-12-17: "larger proofs REALLY REALLY REALLY hurt
onchain. maybe more than the speedup gains"). -/
def chainProverCap : Nat := 4

/-- The grinding levels a destination row may take: the plan table's and 26, 28 and 30 bits. -/
def grindLevels : List Nat := PlanTable.powLevels ++ [26, 28, 30]

/-- Every admissible row of `n` bits at `target`: per rate and grinding level, the schedule with
the fewest expected bytes, with those bytes. -/
def candidates (n : Nat) (target : Target) (pows : List Nat := grindLevels) : List (Row × Float) :=
  rates.flatMap fun rate =>
    let wit := PlanTable.witnesses n rate
    pows.filterMap fun pow => PlanTable.bestScheduleWith wit n target rate pow (exact := true)

/-- The row of `n` bits at `target` for the destination, and its expected bytes.
* `chain`: the fewest bytes among the rows whose one-core prover time is at most `chainProverCap`
  times the fastest row's; ties to fewer Solana opening compute units, then to less prover time.
* `offchain`: the least `score` (bytes plus prover time at 0.3 ms a kilobyte). -/
def bestFor (d : Destination) (n : Nat) (target : Target) (pows : List Nat := grindLevels)
    (grindThreads : Nat := grindThreadsBox) : Option (Row × Float) := Id.run do
  let cs := candidates n target pows
  let proverPs := fun r => proverPs r grindThreads
  match d with
  | .offchain =>
    let mut best : Option (Row × Float) := none
    for (r, b) in cs do
      match best with
      | some (r', b') =>
        if score d r b grindThreads < score d r' b' grindThreads then best := some (r, b)
      | none => best := some (r, b)
    return best
  | .chain =>
    let fastest := cs.foldl (fun m (r, _) => min m (proverPs r)) (2 ^ 80)
    let cu := fun (r : Row) (b : Float) => (solOpening r b.round.toUInt64.toNat).1
    let mut best : Option (Row × Float) := none
    for (r, b) in cs do
      if proverPs r > chainProverCap * fastest then continue
      match best with
      | some (r', b') =>
        if b < b' || (b == b' && (cu r b < cu r' b' || (cu r b == cu r' b' && proverPs r < proverPs r'))) then
          best := some (r, b)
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
