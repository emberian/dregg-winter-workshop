-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551RefuteSound
import Dreggference.Evm.Cost.GasRun
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs

/-!
# `evm-erc8551`: the gate and the verifier run by Jaune

Every contract here is the compiled bytes of its Lean program, the pinned proof verifier is `KeccakSlabVerifier` with its
commitment contract, and every proof is a real one at `EvmJohnson128`. Each call's gas is printed.

* `single`: two withdrawals, each with its own proof. An ordinary one is screened clean and paid; one of 90% of the free
  balance is screened suspicious and held.
* `routes`: eight withdrawals wait. One `settleBatch` settles the eight claims, and each action is then settled by its path;
  a true assertion matures and resists refutation; two false ones, wrong at the hidden layer and at the output layer, are
  each refuted in one call; fallback, review, release, cancellation, configuration.

Changed proofs, verdicts, amounts, actions, callers and honest layers must revert. To make the proofs and run it:

    .lake/build/bin/evm-erc8551 statement DIR
    cargo run --locked --release -p dreggference-wire --features std --example erc8551_screen -- DIR j128
    .lake/build/bin/evm-erc8551 run DIR

`gas` is the frame's gas before refunds, with cold addresses and slots as in a fresh transaction. `tx`
adds 21,000 and the call data under EIP-2028 and the EIP-7623 floor. A call has the gas that a transaction at Osaka's cap
of `2^24` (EIP-7825) leaves it.
-/

namespace Dreggference.Evm.Erc8551.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Cost
set_option autoImplicit false

/-! ## The other contracts -/

/-- The bond token: `transfer` and `transferFrom` over `balances` (map 0) and `allowances` (map 1). -/
def token : Cmd :=
  let bal (a : Exp) : Exp := .hash 64 (.ofList [a, 0])
  let move (src dst amt : Exp) : List Cmd := [
    .set 4 (.sload (bal src)),
    .require (le amt (v 4)) Err.TransferFailed,
    .sstore (bal src) (v 4 - amt),
    .sstore (bal dst) (.sload (bal dst) + amt),
    .log (.ofList [.lit 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, src, dst]) (.ofList [amt]),
    .ret (.ofList [1])]
  .seq (.set 0 (shr (.cd 0) 224)) (dispatch [
    (Sel.transfer, .block (move (.env .caller) (.cd 4) (.cd 36))),
    (Sel.transferFrom, .block ([
      .set 5 (.hash 64 (.ofList [.env .caller, .hash 64 (.ofList [.cd 4, 1])])),
      .require (le (.cd 68) (.sload (v 5))) Err.TransferFailed,
      .sstore (v 5) (.sload (v 5) - .cd 68)] ++ move (.cd 4) (.cd 36) (.cd 68)))])

/-! ## Deployment -/

def bridgeA := 0xb41d6e
def councilA := 0xc0c1
def userA := 0x05e4
def anyoneA := 0xa11
def watcherA := 0x3a7c4
def gateA := 0x6a7e00000000000000000000000000000000001
def verifierA := 0x7e4100000000000000000000000000000000002
def proofA := 0x940f00000000000000000000000000000000003
def tokenA := 0xd4e6600000000000000000000000000000000004
def pcsA := 0x9c5000000000000000000000000000000000005
def strangerA := 0x57a6e4

def slabCode : ByteArray := match KeccakSlab.keccakSlabVerifierJ128.compile with | .ok b => b | .error _ => .empty
def pcsCode : ByteArray := match KeccakSlab.Pcs.keccakSlabPcsProg.compile with | .ok b => b | .error _ => .empty

def gateP : Gate.Params := {
  bridge := bridgeA, council := councilA, lock := 3 * 86400, review := 86400, delay := 86400
  bridge_lt := by decide, council_lt := by decide, lock_lt := by decide, lock_pos := by decide, review_lt := by decide
  delay_lt := by decide, delay_pos := by decide }

def ether : Nat := 10 ^ 18

open PanZk.Zkvm.WithdrawalScreen (policy verdict hiddenLayer outputLayer)

def verifierP : Verifier.Params := {
  proofVerifier := proofA, claimVk := Verifier.screenVk policy, batchVk := Verifier.batchKey policy, stepVk := Verifier.stepKey policy
  verdictWord := 59, stride := 64, stepUnit := fun i => 39 + 9 * i.val, stepVerdict := 62
  model := Verifier.modelCommitment policy, policy := Verifier.policyCommitment
  token := tokenA, bond := 1000 * ether, period := 3600
  proofVerifier_lt := by decide, token_lt := by decide, keys_lt := ⟨Verifier.keccak_lt _, Verifier.keccak_lt _, Verifier.keccak_lt _, Verifier.keccak_lt _, Verifier.keccak_lt _⟩
  words_lt := by decide
  bond_lt := by decide, period_lt := by decide, period_pos := by decide }

def codeOf (c : Cmd) : ByteArray := match c.prog.compile with | .ok b => b | .error _ => .empty

-- An error of the compiler (EIP-170's limit) is an empty code.
#guard (codeOf (Gate.gate gateP)).size > 0 && (codeOf (Verifier.verifier verifierP)).size > 0 && slabCode.size > 0 && pcsCode.size > 0

/-! ## Calls -/

def adr (n : Nat) : Address := (Nat.toU256 n).toAddress

structure Sent where
  world : Jaune.State
  ok : Bool
  output : List UInt8
  gas : Nat
  tx : Nat
  logs : List Log

/-- One transaction's top-level call, from a fresh access list. A failed call leaves the state. -/
def send (w : Jaune.State) (time src dst value : Nat) (data : List UInt8) : Sent :=
  let code := (w.get (adr dst)).code
  let w1 := ((w.subtractBalance (adr src) (Nat.toU256 value)).getD w).addBalance (adr dst) (Nat.toU256 value)
  let ctx0 := GasRun.callCtx (adr dst) code ⟨data.toArray⟩
  let ctx : CallContext := { ctx0 with
    caller := adr src, value := Nat.toU256 value
    block := { ctx0.block with timestamp := Nat.toU256 time }
    tx := { ctx0.tx with origin := adr src, originalState := w } }
  let nz := (data.filter (· ≠ 0)).length
  let z := data.length - nz
  let gas := 2 ^ 24 - 21000 - (4 * z + 16 * nz)
  let (out, _) := GasRun.runFrame false 0 ⟨0, ctx, GasRun.frameState w1 (adr dst) gas⟩ #[]
  let total (used : Nat) := 21000 + max (4 * z + 16 * nz + used) (10 * (z + 4 * nz))
  match out with
  | .ok (.finished o s) =>
    let used := gas - s.machine.gasLeft
    ⟨s.world.state, true, o, used, total used, s.substate.logs⟩
  | .ok (.reverted o s) => ⟨w, false, o, gas - s.machine.gasLeft, total (gas - s.machine.gasLeft), []⟩
  | .ok (.halted _ _) => ⟨w, false, [0xff], gas, total gas, []⟩
  | .error _ => ⟨w, false, [0xfe], gas, total gas, []⟩

def sel (n : Nat) : List UInt8 := natToBytesBE 4 n
def pad (b : List UInt8) : List UInt8 := b ++ List.replicate ((32 - b.length % 32) % 32) 0
/-- A `bytes` argument's tail. -/
def tailOf (b : List UInt8) : List UInt8 := abi [b.length] ++ pad b

def kn (b : List UInt8) : Nat := keccakNat b

def world0 : Jaune.State :=
  let put (w : Jaune.State) (a : Nat) (code : ByteArray) (balance : Nat) (st : Storage) : Jaune.State :=
    w.setPresent (adr a) { nonce := 1, balance := Nat.toU256 balance, storage := st, code := code }
  let balances : Storage := ((Storage.empty.set (Nat.toU256 (kn (abi [anyoneA, 0]))) (Nat.toU256 (5000 * ether))).set
    (Nat.toU256 (kn (abi [verifierA, kn (abi [anyoneA, 1])]))) (Nat.toU256 (5000 * ether)))
  let w := put .empty gateA (codeOf (Gate.gate gateP)) 0 .empty
  let w := put w verifierA (codeOf (Verifier.verifier verifierP)) 0 .empty
  let w := put w proofA slabCode 0 .empty
  let w := put w pcsA pcsCode 0 .empty
  let w := put w tokenA (codeOf token) 0 balances
  let w := put w bridgeA .empty (1000 * ether) .empty
  put w userA .empty (1 * ether) .empty

def word (w : Jaune.State) (a k : Nat) : Nat := ((w.get (adr a)).storage.get (Nat.toU256 k)).toNat
def balanceOf (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
def dreggOf (w : Jaune.State) (a : Nat) : Nat := word w tokenA (kn (abi [a, 0]))

def settleData (id : Nat) (output evidence : List UInt8) : List UInt8 :=
  sel Sel.settleAction ++ abi [id, 96, 160] ++ tailOf output ++ tailOf evidence

/-! ## Checks -/

abbrev M := StateT (Jaune.State × Array String × Bool) IO

def say (line : String) : M Unit := modify fun (w, l, b) => (w, l.push line, b)

def check (name : String) (b : Bool) : M Unit := do
  unless b do
    say s!"FAILED: {name}"
    modify fun (w, l, _) => (w, l, false)

def report (name : String) (s : Sent) : M Unit := say s!"{name}: gas {s.gas}, tx {s.tx}"

/-- Run parts from this world at the same time, and print them in order. The world stays. -/
def parts (ps : List (String × M Unit)) : M Unit := do
  let (w, _, _) ← get
  let ts ← ps.mapM fun (name, m) => return (name, ← IO.asTask (prio := .dedicated) (m.run (w, #[], true)))
  for (name, t) in ts do
    let ((), (_, lines, ok)) ← IO.ofExcept t.get
    say s!"-- {name}"
    modify fun (w, l, b) => (w, l ++ lines, b && ok)

/-- A call that must finish; the state advances. -/
def good (name : String) (time src dst value : Nat) (data : List UInt8) : M Sent := do
  let s := send (← get).1 time src dst value data
  check s!"{name} finishes (output {s.output.take 8})" s.ok
  report name s
  modify fun (_, l, b) => (s.world, l, b)
  return s

/-- A call that must revert with a selector. -/
def bad (name : String) (time src dst value : Nat) (data : List UInt8) (err : Nat) : M Unit := do
  let s := send (← get).1 time src dst value data
  check s!"{name} reverts with {err} (output {s.output.take 4})" (!s.ok && s.output.take 4 == sel err)

/-- A call that must revert with a selector and exactly these words. -/
def badWith (name : String) (time src dst : Nat) (data : List UInt8) (err : Nat) (words : List Nat) : M Unit := do
  let s := send (← get).1 time src dst 0 data
  check s!"{name} reverts with {err} {words} (output {s.output.take 36})" (!s.ok && s.output == sel err ++ abi words)

def topic (s : Sent) (t : Nat) : Bool := s.logs.any fun l => l.topics.head?.map U256.toNat == some t

def day : Nat := 86400

def claimDigest (w : Jaune.State) (id verdict : Nat) : Nat :=
  let input := word w gateA (Gate.actBase + 2 + 4 * id)
  (Claim.mk verifierP.model input (kn [UInt8.ofNat verdict]) verifierP.policy (actionContext 31337 gateA id)).digest

/-! ## Statements -/

def t0 : Nat := 1800000000
def t1 : Nat := t0 + day + 100

/-- An action's opening, with the policy's verdict. -/
def openingOf (id recipient amount balance isNew : Nat) : Verifier.Opening :=
  let o : Verifier.Opening := ⟨recipient, amount, balance, isNew, 0, actionContext 31337 gateA id⟩
  { o with verdict := verdict policy o.withdrawal }

def digestOf (o : Verifier.Opening) : Nat := (o.claim verifierP.model verifierP.policy).digest
def openingBytes (o : Verifier.Opening) : List UInt8 := abi [o.recipient, o.amount, o.balance, o.isNew, o.verdict, o.context]

/-- `single`: 60 of 500 free ether, and 450 of 500, each to a new recipient. -/
def ordinary : Verifier.Opening := openingOf 1 userA (60 * ether) (500 * ether) 1
def drain : Verifier.Opening := openingOf 2 strangerA (450 * ether) (500 * ether) 1

/-- `routes`: the amounts of eight withdrawals to one recipient, out of 500 ether. The sixth is most of what is left. -/
def amounts : List Nat := [60, 50, 50, 50, 50, 230, 5, 4]
def batchOf (k : Nat) : Verifier.Opening :=
  openingOf (k + 1) userA (amounts.getD k 0 * ether) ((500 - (amounts.take k).sum) * ether) (if k = 0 then 1 else 0)
def batchRootOf (os : Nat → Verifier.Opening) : Nat := Verifier.batchRoot fun k => digestOf (os k)

/-- The commitments of an assertion about `o`: its context, the hash of the withdrawal, of the units, of the verdict. -/
def commitUnits (h : List Nat) : Nat := kn (abi h)
def traceOf (o : Verifier.Opening) (units : List Nat) (verdict : Nat) : List Nat := [o.context, o.input, commitUnits units, kn [UInt8.ofNat verdict]]
def unitsOf (o : Verifier.Opening) : List Nat := hiddenLayer policy o.withdrawal

/-- The step at a layer of the policy: units `a` before the output layer (nothing's, when the hidden layer is refuted). -/
def stepOf (o : Verifier.Opening) (layer : Nat) : Verifier.StepOpening :=
  let a := if layer = 0 then [0, 0, 0] else unitsOf o
  ⟨{ o with verdict := outputLayer policy a, context := 0 }, a, unitsOf o⟩
def stepBytes (s : Verifier.StepOpening) : List UInt8 := abi ([s.x.recipient, s.x.amount, s.x.balance, s.x.isNew] ++ s.a ++ s.b ++ [s.x.verdict])

/-- The refutations: the drain called clean with a clean withdrawal's units (wrong from the hidden layer on), and with its own
units (wrong at the output layer); and a layer of a true assertion, by someone who lies about its output. -/
def lie : Verifier.Opening := { batchOf 5 with verdict := 1 }
def stepCases : List (String × Verifier.Opening × Nat) := [("hidden", lie, 0), ("output", lie, 1), ("honest", batchOf 3, 0)]
def stepDigestOf (caller : Nat) (o : Verifier.Opening) (layer : Nat) : Nat :=
  let s := stepOf o layer
  Verifier.stepDigest verifierP layer (s.before layer) (s.after layer) caller

def ins (l : List (BitVec 64)) : ByteArray := l.foldl Dsig.Compiler.SlabCircuit.pushU64LE .empty
def pubFile (k : Nat) (l : List Nat) : ByteArray := ⟨([UInt8.ofNat k] ++ l.flatMap Verifier.idx).toArray⟩

/-- What the prover needs: each key's circuit and public words, and each statement's input words. -/
def writeStatements (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let put (name : String) (b : ByteArray) := IO.FS.writeBinFile (dir / name) b
  put "screen.wprg" (Verifier.screenWprg policy)
  put "screen.pub" (pubFile 0 (List.range 10 ++ [59]))
  put "batch.wprg" (Verifier.screenWprg policy)
  put "batch.pub" (pubFile Verifier.batchLog [4, 5, 6, 7, 8, 9, 59])
  put "step.wprg" (Verifier.stepWprg policy)
  put "step.pub" (pubFile 0 (List.range 13 ++ [39, 48, 57, 62]))
  for (name, o) in [("ordinary", ordinary), ("drain", drain)] do
    put s!"screen.{name}.in" (ins (Verifier.digestWords (digestOf o) ++ o.withdrawal.words))
  put "batch.eight.in" (ins ((List.range 8).flatMap fun k => [0, 0, 0, 0] ++ (batchOf k).withdrawal.words))
  for (name, o, layer) in stepCases do
    let s := stepOf o layer
    put s!"step.{name}.in" (ins (Verifier.digestWords (stepDigestOf watcherA o layer) ++ s.x.withdrawal.words ++ s.a.map (BitVec.ofNat 64)))

def flip (l : List UInt8) (i : Nat) : List UInt8 := l.set i ((l.getD i 0) ^^^ 1)

/-- One changed bit in each part of an envelope with a key of `key` bytes and `pub` bytes of public words. -/
def spots (env : List UInt8) (key pub : Nat) : List (String × Nat) := [("the key", 100), ("the key's last word", 4 + key - 1), ("the commitment", 4 + key + 20),
  ("the last public word", 4 + key + 44 + pub - 8), ("a round of the zero-check", 4 + key + 44 + pub + 150), ("the opening", 4 + key + 44 + pub + 5000),
  ("a query's leaf", env.length / 2), ("the last hash", env.length - 3)]

/-- A heavy call from this world, in the thread pool. -/
def go (src dst time : Nat) (data : List UInt8) : M (Task Sent) := do
  let w := (← get).1
  return Task.spawn fun _ => send w time src dst 0 data

def took (name : String) (t : Task Sent) : M Sent := do
  let s := t.get
  check s!"{name} finishes (output {s.output.take 8})" s.ok
  report name s
  check s!"{name} fits a transaction" (s.tx ≤ 2 ^ 24)
  return s

def refused (name : String) (t : Task Sent) (err : Nat) (words : List Nat) : M Unit := do
  let s := t.get
  check s!"{name} reverts with {err} {words} (output {s.output.take 36})" (!s.ok && s.output == sel err ++ abi words)

def start : M Unit := do
  let _ ← good "initialize the commitment contract's address" t0 anyoneA proofA 0 (natToBytesBE 4 (abiSelector32 "initialize(address)").toNat ++ abi [pcsA])
  let _ ← good "deposit" t0 bridgeA gateA (500 * ether) []

def read (dir : System.FilePath) (name : String) : IO (List UInt8) := return (← IO.FS.readBinFile (dir / s!"{name}.j128.env")).data.toList

/-! ## A proof for each claim -/

def single (dir : System.FilePath) : M Unit := do
  start
  let _ ← good "proposeConfig (ValidityProof only)" t0 councilA gateA 0
    (sel Sel.proposeConfig ++ abi [verifierA, verifierP.model, verifierP.policy, 0b0010, day, 0])
  let _ ← good "applyConfig" (t0 + day) anyoneA gateA 0 (sel Sel.applyConfig)
  let _ ← good "queueWithdrawal, 60 of 500 ether" t1 bridgeA gateA 0 (sel Sel.queueWithdrawal ++ abi [userA, 60 * ether])
  let _ ← good "deposit" t1 bridgeA gateA (60 * ether) []
  let _ ← good "queueWithdrawal, 450 of 500 ether" t1 bridgeA gateA 0 (sel Sel.queueWithdrawal ++ abi [strangerA, 450 * ether])
  let w := (← get).1
  let (env1, env2) := (← read dir "screen.ordinary", ← read dir "screen.drain")
  let (o1, o2) := (ordinary, drain)
  let (d1, d2) := (claimDigest w 1 1, claimDigest w 2 2)
  check "the opened claims are the gate's" (digestOf o1 == d1 && digestOf o2 == d2)
  let settleP (d : Nat) (ev : List UInt8) := sel Sel.settleProof ++ abi [d, 64] ++ tailOf ev
  let (ev1, ev2) := (openingBytes o1 ++ env1, openingBytes o2 ++ env2)
  -- accepted
  let a1 ← go anyoneA verifierA t1 (settleP d1 ev1)
  let a2 ← go anyoneA verifierA t1 (settleP d2 ev2)
  let b1 ← go anyoneA gateA t1 (settleData 1 [1] ev1)
  let b2 ← go anyoneA gateA t1 (settleData 2 [2] ev2)
  -- refused: a bit of the proof, in each of its parts
  let tampered ← (spots env2 ((Verifier.screenWprg policy).size + 8) 112).mapM fun (name, i) =>
    return (name, ← go anyoneA verifierA t1 (settleP d2 (openingBytes o2 ++ flip env2 i)))
  let c1 ← go anyoneA gateA t1 (settleData 2 [2] (openingBytes o2 ++ flip env2 (env2.length / 2)))
  -- refused: the drain called clean, with its proof, and another action's proof
  let d2' := claimDigest w 2 1
  let c2 ← go anyoneA gateA t1 (settleData 2 [1] (openingBytes { o2 with verdict := 1 } ++ env2))
  let c3 ← go anyoneA gateA t1 (settleData 2 [1] ev1)
  let c4 ← go anyoneA verifierA t1 (settleP d2 (openingBytes { o2 with amount := 60 * ether } ++ env2))
  let c5 ← go anyoneA verifierA t1 (settleP d2' (openingBytes { o2 with verdict := 1 } ++ env2))
  let before := balanceOf w userA
  let s ← took "settleProof, ordinary withdrawal" a1
  check "stored as ValidityProof" (word s.world verifierA (kn (abi [d1, 1])) == 1)
  modify fun (_, l, b) => (s.world, l, b)
  let s ← good "settleAction, ordinary, settled claim" t1 anyoneA gateA 0 (settleData 1 [1] [])
  check "paid 60" (balanceOf s.world userA == before + 60 * ether)
  let s ← took "settleAction, ordinary, proof in the call" b1
  check "paid 60 in one call" (balanceOf s.world userA == before + 60 * ether && topic s Ev.ActionSettled)
  let s ← took "settleProof, 90% drain" a2
  modify fun (_, l, b) => (s.world, l, b)
  badWith "settle the drain as clean on its settled verdict" t1 anyoneA gateA (settleData 2 [1] []) Err.InvalidInferenceVerification [d2']
  let s ← good "settleAction, drain, settled claim (review lock)" t1 anyoneA gateA 0 (settleData 2 [2] [])
  check "nothing paid, held" (balanceOf s.world strangerA == 0 && topic s Ev.WithdrawalLocked)
  let s ← took "settleAction, drain, proof in the call" b2
  check "nothing paid, held in one call" (balanceOf s.world strangerA == 0 && topic s Ev.WithdrawalLocked)
  for (name, x) in tampered do refused s!"one bit of {name}" x Err.ProofRejected []
  refused "a changed proof at the gate" c1 Err.InvalidInferenceVerification [d2]
  refused "the drain called clean" c2 Err.InvalidInferenceVerification [d2']
  refused "another action's proof" c3 Err.InvalidInferenceVerification [d2']
  refused "another amount" c4 Err.InvalidInput []
  refused "the drain settled as clean" c5 Err.ProofRejected []

/-! ## Every other route -/

/-- Configured, and eight withdrawals wait. -/
def queued : M Unit := do
  let world := (← get).1
  say s!"gate {(world.get (adr gateA)).code.size} bytes, verifier {(world.get (adr verifierA)).code.size} bytes"
  check "code sizes" ((world.get (adr gateA)).code.size > 0 && (world.get (adr verifierA)).code.size > 0)
  start
  let queue (amt : Nat) := sel Sel.queueWithdrawal ++ abi [userA, amt]
  bad "queue without configuration" t0 bridgeA gateA 0 (queue ether) Err.NoPendingConfig
  let config (mask cap : Nat) := sel Sel.proposeConfig ++ abi [verifierA, verifierP.model, verifierP.policy, mask, day, cap]
  bad "mask with bit 0" t0 councilA gateA 0 (config 0b1111 0) Err.InvalidAssuranceMask
  bad "stranger proposes" t0 anyoneA gateA 0 (config 0b1110 0) Err.OnlyCouncil
  let s ← good "proposeConfig" t0 councilA gateA 0 (config 0b1110 (100 * ether))
  check "ConfigProposed" (topic s Ev.ConfigProposed)
  bad "apply early" (t0 + day - 1) anyoneA gateA 0 (sel Sel.applyConfig) Err.ConfigTimelockNotElapsed
  let _ ← good "applyConfig" (t0 + day) anyoneA gateA 0 (sel Sel.applyConfig)
  bad "stranger queues" t1 anyoneA gateA 0 (queue ether) Err.OnlyBridge
  for (amt, k) in amounts.zipIdx do
    let s ← good s!"queueWithdrawal {k + 1}, {amt} ether" t1 bridgeA gateA 0 (queue (amt * ether))
    check "queue returns the identifier" (s.output == abi [k + 1])
    check "ActionQueued" (topic s Ev.ActionQueued)
  bad "a split that no longer fits" t1 bridgeA gateA 0 (queue (2 * ether)) Err.InsufficientVaultBalance
  let w := (← get).1
  for k in List.range 8 do
    let o := batchOf k
    check s!"the opening of {k + 1} is the gate's claim" (digestOf o == claimDigest w (k + 1) o.verdict)
  check "the sixth is suspicious and no other" ((List.range 8).map (fun k => (batchOf k).verdict) == [1, 1, 1, 1, 1, 2, 1, 1])
  let s ← good "claimDigestOf (hashClaim)" t1 anyoneA gateA 0 (sel Sel.claimDigestOf ++ abi [1, 64] ++ tailOf [1])
  check "claimDigestOf agrees with the EIP-712 digest" (s.output == abi [digestOf (batchOf 0)])

/-- The path of claim `k` in the batch's tree: root, index, ten siblings. -/
def witnessOf (k : Nat) : List UInt8 :=
  let l := fun i => Verifier.leaf (digestOf (batchOf i))
  let sibs := [l (k ^^^ 1), Verifier.tree l 1 (2 * (k / 2 ^^^ 1)), Verifier.tree l 2 (4 * (k / 4 ^^^ 1))] ++ List.replicate Verifier.spareLevels 0
  abi ([batchRootOf batchOf, k] ++ sibs)

def batchPart (dir : System.FilePath) : M Unit := do
  let env ← read dir "batch.eight"
  let settle (root : Nat) (os : Nat → Verifier.Opening) (env : List UInt8) := sel Sel.settleBatch ++ abi [root, 64] ++
    tailOf ((List.range 8).flatMap (fun k => openingBytes (os k)) ++ env)
  let root := batchRootOf batchOf
  let a ← go anyoneA verifierA t1 (settle root batchOf env)
  let tampered ← (spots env ((Verifier.screenWprg policy).size + 8) 562).mapM fun (name, i) =>
    return (name, ← go anyoneA verifierA t1 (settle root batchOf (flip env i)))
  -- one verdict of the eight flipped, under the honest root and under its own; two claims in each other's place
  let os' : Nat → Verifier.Opening := fun k => if k = 5 then lie else batchOf k
  let c1 ← go anyoneA verifierA t1 (settle root os' env)
  let c2 ← go anyoneA verifierA t1 (settle (batchRootOf os') os' env)
  let swapped : Nat → Verifier.Opening := fun k => batchOf (if k = 1 then 2 else if k = 2 then 1 else k)
  let c3 ← go anyoneA verifierA t1 (settle (batchRootOf swapped) swapped env)
  let c4 ← go anyoneA verifierA t1 (settle root batchOf (← read dir "screen.ordinary"))
  let d1 := digestOf (batchOf 0)
  bad "unknown verdict" t1 anyoneA gateA 0 (settleData 1 [3] []) Err.UnsupportedVerdict
  badWith "settle without evidence" t1 anyoneA gateA (settleData 1 [1] []) Err.InvalidInferenceVerification [d1]
  badWith "a verifier that reverts" t1 anyoneA gateA (settleData 1 [1] (List.replicate 200 7)) Err.InvalidInferenceVerification [d1]
  badWith "a path to a root nobody settled" t1 anyoneA gateA (settleData 1 [1] (witnessOf 0)) Err.InvalidInferenceVerification [d1]
  let s ← took "settleBatch, one proof of 8 claims" a
  modify fun (_, l, b) => (s.world, l, b)
  for (name, x) in tampered do refused s!"batch: one bit of {name}" x Err.ProofRejected []
  refused "a batch with one verdict flipped, honest root" c1 Err.InvalidInput []
  refused "a batch with one verdict flipped, its own root" c2 Err.ProofRejected []
  refused "a batch with two claims swapped" c3 Err.ProofRejected []
  refused "a single claim's proof for a batch" c4 Err.ProofRejected []
  let before := balanceOf (← get).1 userA
  badWith "a path at another index" t1 anyoneA gateA (settleData 3 [1] (abi [root, 3] ++ (witnessOf 2).drop 64)) Err.InvalidInferenceVerification [digestOf (batchOf 2)]
  badWith "the drain as clean, by its path" t1 anyoneA gateA (settleData 6 [1] (witnessOf 5)) Err.InvalidInferenceVerification [digestOf lie]
  let mut gas := s.gas
  let mut tx := s.tx
  for k in [0, 1, 2, 3, 4, 6, 7] do
    let s ← good s!"settleAction {k + 1}, batch path (384 bytes)" t1 anyoneA gateA 0 (settleData (k + 1) [1] (witnessOf k))
    check "ActionSettled" (topic s Ev.ActionSettled)
    gas := gas + s.gas; tx := tx + s.tx
    bad "settle twice" t1 anyoneA gateA 0 (settleData (k + 1) [1] (witnessOf k)) Err.ActionNotPending
  let w := (← get).1
  check "paid seven" (balanceOf w userA == before + (500 - 1 - 230) * ether)
  let s ← good "settleAction 6, SUSPICIOUS, batch path (review lock)" t1 anyoneA gateA 0 (settleData 6 [2] (witnessOf 5))
  check "nothing paid" (balanceOf s.world userA == balanceOf w userA && topic s Ev.WithdrawalLocked)
  say s!"eight claims settled and enforced: gas {gas + s.gas}, tx {tx + s.tx}, an eighth of it {(tx + s.tx) / 8}"
  let s ← good "cancelWithdrawal" t1 councilA gateA 0 (sel Sel.cancelWithdrawal ++ abi [6])
  check "nothing owed" (word s.world gateA Gate.sReserved == 0)

def assertData (o : Verifier.Opening) (trace : List Nat) : List UInt8 :=
  sel Sel.initiateSettlement ++ abi [digestOf o, 64] ++ tailOf (abi trace ++ abi [o.recipient, o.amount, o.balance, o.isNew])

def refuteData (o : Verifier.Opening) (layer next : Nat) (trace : List Nat) (s : Verifier.StepOpening) (env : List UInt8) : List UInt8 :=
  sel Sel.refuteStep ++ abi [digestOf o, layer, next, 160, 160 + 32 + 32 * trace.length] ++ tailOf (abi trace) ++ tailOf (stepBytes s ++ env)

/-- A true assertion matures; who claims another output for one of its layers has no proof of it. -/
def bondPart (dir : System.FilePath) : M Unit := do
  let env ← read dir "step.honest"
  let o := batchOf 3
  let tr := traceOf o (unitsOf o) o.verdict
  let s ← good "initiateSettlement (bonded)" t1 anyoneA verifierA 0 (assertData o tr)
  check "SettlementInitiated" (topic s Ev.SettlementInitiated)
  check "bond taken" (dreggOf s.world verifierA == 1000 * ether)
  bad "assert twice" t1 anyoneA verifierA 0 (assertData o tr) Err.SettlementAlreadyExists
  let st := stepOf o 0
  let honest := st.after 0
  bad "a true layer refutes nothing" (t1 + 10) watcherA verifierA 0 (refuteData o 0 honest tr st env) Err.StepNotFalse
  bad "another output than the opened one" (t1 + 10) watcherA verifierA 0 (refuteData o 0 (honest + 1) tr st env) Err.BadTrace
  let st' := { st with b := st.b.map (· + 1) }
  let c1 ← go watcherA verifierA (t1 + 10) (refuteData o 0 (st'.after 0) tr st' env)
  let st1 := { stepOf o 1 with x := { o with verdict := 2, context := 0 } }
  let c2 ← go watcherA verifierA (t1 + 10) (refuteData o 1 (st1.after 1) tr st1 env)
  refused "an honest hidden layer, with a false output" c1 Err.ProofRejected []
  refused "an honest output layer, with a false verdict" c2 Err.ProofRejected []
  bad "settle inside the window" (t1 + 3599) anyoneA gateA 0 (settleData 4 [1] []) Err.InvalidInferenceVerification
  let _ ← good "settleAction, matured bond (two SLOADs)" (t1 + 3600) anyoneA gateA 0 (settleData 4 [1] [])
  let s ← good "finalizeOptimistic" (t1 + 3600) anyoneA verifierA 0 (sel Sel.finalizeOptimistic ++ abi [digestOf o])
  check "bond back" (dreggOf s.world anyoneA == 5000 * ether)

/-- The drain asserted clean, refuted in one call at the first layer that is wrong. -/
def refutePart (dir : System.FilePath) (name : String) (layer : Nat) (units : List Nat) : M Unit := do
  let env ← read dir s!"step.{name}"
  let tr := traceOf lie units 1
  let _ ← good s!"initiateSettlement, false at the {name} layer" t1 anyoneA verifierA 0 (assertData lie tr)
  let st := stepOf lie layer
  let data := refuteData lie layer (st.after layer) tr st
  bad "after the window" (t1 + 3600) watcherA verifierA 0 (data env) Err.DisputeWindowClosed
  let a ← go watcherA verifierA (t1 + 10) (data env)
  let front ← go userA verifierA (t1 + 10) (data env)
  let tampered ← (spots env ((Verifier.stepWprg policy).size + 8) 172).mapM fun (part, i) => return (part, ← go watcherA verifierA (t1 + 10) (data (flip env i)))
  let s ← took s!"refuteStep, {name} layer" a
  refused "the same call by someone else" front Err.ProofRejected []
  for (part, x) in tampered do refused s!"refuteStep: one bit of {part}" x Err.ProofRejected []
  modify fun (_, l, b) => (s.world, l, b)
  check "ClaimDisputed" (topic s Ev.ClaimDisputed)
  check "a tenth to the watcher, the rest burned" (dreggOf s.world watcherA == 100 * ether && dreggOf s.world Verifier.burnAddress == 900 * ether && dreggOf s.world verifierA == 0)
  bad "a refuted claim settles nothing" (t1 + 3700) anyoneA gateA 0 (settleData 6 [1] []) Err.InvalidInferenceVerification
  let s := send (← get).1 (t1 + 20) anyoneA verifierA 0 (assertData lie tr)
  check "a refuted digest can be asserted again" s.ok

def fallbackPart : M Unit := do
  bad "fallback before the deadline" (t1 + day) anyoneA gateA 0 (sel Sel.triggerFallback ++ abi [5]) Err.ProofWindowNotExpired
  bad "settle after the deadline" (t1 + day + 1) anyoneA gateA 0 (settleData 5 [1] []) Err.ProofWindowExpired
  let late := t1 + 10 * day
  let s ← good "triggerFallback" late anyoneA gateA 0 (sel Sel.triggerFallback ++ abi [5])
  check "ActionFallback" (topic s Ev.ActionFallback)
  bad "fallback twice" late anyoneA gateA 0 (sel Sel.triggerFallback ++ abi [5]) Err.ActionNotPending
  bad "release in review" (late + day - 1) anyoneA gateA 0 (sel Sel.releaseUnlocked ++ abi [5]) Err.WithdrawalNotUnlockable
  bad "council after the review" (late + day) councilA gateA 0 (sel Sel.cancelWithdrawal ++ abi [5]) Err.WithdrawalNotLocked
  let b0 := balanceOf s.world userA
  let s ← good "releaseUnlocked" (late + day) anyoneA gateA 0 (sel Sel.releaseUnlocked ++ abi [5])
  check "fallback paid in full" (balanceOf s.world userA == b0 + 50 * ether)
  let s ← good "supportsInterface(gate)" t1 anyoneA gateA 0 (sel Sel.supportsInterface ++ abi [iInferenceActionGate * 2 ^ 224])
  check "supported" (s.output == abi [1])

def run (dir : System.FilePath) : M Unit := do
  say s!"KeccakSlabVerifier (EvmJohnson128) {slabCode.size} bytes, KeccakSlabPcs {pcsCode.size} bytes, keys {(Verifier.screenWprg policy).size + 8} and {(Verifier.stepWprg policy).size + 8} bytes"
  parts [("a proof for each claim", single dir), ("eight withdrawals", do
    queued
    parts [("a batch", batchPart dir), ("a true assertion", bondPart dir), ("false at the hidden layer", refutePart dir "hidden" 0 (unitsOf (batchOf 1))),
      ("false at the output layer", refutePart dir "output" 1 (unitsOf lie)), ("no answer", fallbackPart)])]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", dir] =>
    IO.FS.createDirAll dir
    IO.FS.writeBinFile (System.FilePath.mk dir / "Erc8551ActionGate.bin") (codeOf (Gate.gate gateP))
    IO.FS.writeBinFile (System.FilePath.mk dir / "Erc8551Verifier.bin") (codeOf (Verifier.verifier verifierP))
    return 0
  | ["statement", dir] => writeStatements dir; return 0
  | ["run", dir] =>
    let ((), (_, lines, ok)) ← (run dir).run (world0, #[], true)
    for l in lines do IO.println l
    IO.println (if ok then "every check passed" else "a check FAILED")
    return if ok then 0 else 1
  | _ => IO.eprintln "usage: evm-erc8551 (emit | statement | run) DIR"; return 2

end Dreggference.Evm.Erc8551.Run

def main := Dreggference.Evm.Erc8551.Run.main
