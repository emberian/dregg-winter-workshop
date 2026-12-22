-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551VerifierSound
import Dreggference.Evm.Cost.GasRun
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs

/-!
# `evm-erc8551`: the gate and the verifier run by Jaune

Every contract here is the compiled bytes of its Lean program. Two scenarios, each call's gas printed:

* `proofs DIR` (`proofScenario`): the pinned proof verifier is `KeccakSlabVerifier` with its commitment contract, and the
  proofs are real ones of the withdrawal screen: an ordinary withdrawal, screened clean and paid; and a withdrawal of
  90% of the free balance, screened suspicious and held. Changed proofs, verdicts, amounts and actions must revert.
  To make them and run it (`j128` is the tier):

      .lake/build/bin/evm-erc8551 statement DIR
      cargo run --locked --release -p dreggference-wire --features std --example erc8551_screen -- DIR j128
      .lake/build/bin/evm-erc8551 proofs DIR

* no argument (`scenario`): every other route (batch witness, bond, refutation, fallback, release, cancel, configuration).
  No circuit exists yet for `batchVk` and `stepVk`, so for those two keys, and nothing else, the proof verifier is a
  marker (`markerVerifier`), and the calls that ask it are printed without a proof's gas.

`gas` is the frame's gas before refunds, with cold addresses and slots as in a fresh transaction. `tx`
adds 21,000 and the call data under EIP-2028 and the EIP-7623 floor. A call has the gas that a transaction at Osaka's cap
of `2^24` (EIP-7825) leaves it.
-/

namespace Dreggference.Evm.Erc8551.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Cost
set_option autoImplicit false

/-! ## The other contracts -/

/-- For the two keys no circuit exists for: `verifyReceipt` answers 1 when the envelope's first word is `keccak (vk ‖
statement)`, and reverts otherwise and for every other key. -/
def markerVerifier (batchVk stepVk : Nat) : Cmd := .block [
  .require (bor (eq (.cd 4) (.lit batchVk)) (eq (.cd 4) (.lit stepVk))) Err.ProofRejected,
  .require (eq (.cd 132) (.hash 64 (.ofList [.cd 4, .cd 36]))) Err.ProofRejected,
  .ret (.ofList [1])]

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

def gateP : Gate.Params := {
  bridge := bridgeA, council := councilA, lock := 3 * 86400, review := 86400, delay := 86400
  bridge_lt := by decide, council_lt := by decide, lock_lt := by decide, lock_pos := by decide, review_lt := by decide
  delay_lt := by decide, delay_pos := by decide }

def ether : Nat := 10 ^ 18
def layers : Nat := 24

open PanZk.Zkvm.WithdrawalScreen (policy)

def verifierP : Verifier.Params := {
  proofVerifier := proofA, claimVk := Verifier.screenVk policy, verdictWord := Verifier.screenVerdict policy
  batchVk := 0xba7c4, stepVk := 0x57e9, model := Verifier.modelCommitment policy, policy := Verifier.policyCommitment
  layers := layers, token := tokenA, bond := 1000 * ether, period := 3600
  proofVerifier_lt := by decide, token_lt := by decide, keys_lt := ⟨Verifier.keccak_lt _, by decide, by decide, Verifier.keccak_lt _, Verifier.keccak_lt _⟩
  verdictWord_lt := by rw [Verifier.policy_words.2]; decide
  layers_lt := by decide, layers_pos := by decide
  bond_lt := by decide, period_lt := by decide, period_pos := by decide }

def codeOf (c : Cmd) : ByteArray := match c.prog.compile with | .ok b => b | .error _ => .empty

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
  let w := put w proofA (codeOf (markerVerifier verifierP.batchVk verifierP.stepVk)) 0 .empty
  let w := put w tokenA (codeOf token) 0 balances
  let w := put w bridgeA .empty (1000 * ether) .empty
  put w userA .empty (1 * ether) .empty

def word (w : Jaune.State) (a k : Nat) : Nat := ((w.get (adr a)).storage.get (Nat.toU256 k)).toNat
def balanceOf (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
def dreggOf (w : Jaune.State) (a : Nat) : Nat := word w tokenA (kn (abi [a, 0]))

/-- The envelope `markerVerifier` accepts for a key and a digest. -/
def envelope (vk d : Nat) : List UInt8 := abi [kn (abi [vk, Verifier.statementOf d])]

def settleData (id : Nat) (output evidence : List UInt8) : List UInt8 :=
  sel Sel.settleAction ++ abi [id, 96, 160] ++ tailOf output ++ tailOf evidence

/-! ## The scenario -/

abbrev M := StateT (Jaune.State × List String × Bool) IO

def check (name : String) (b : Bool) : M Unit := do
  unless b do
    IO.println s!"FAILED: {name}"
    modify fun (w, l, _) => (w, l, false)

def report (name : String) (s : Sent) : M Unit := do
  let line := s!"{name}: gas {s.gas}, tx {s.tx}"
  IO.println line
  modify fun (w, l, b) => (w, l ++ [line], b)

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

/-- A path of ten siblings, the root over a digest's leaf with it, and the witness. -/
def witnessOf (d idx : Nat) : Nat × List UInt8 :=
  let sib := (List.range 10).map (0x51b + ·)
  let root := (List.range 10).foldl (fun h k => if idx >>> k % 2 = 1 then Verifier.node (0x51b + k) h else Verifier.node h (0x51b + k)) (Verifier.leaf d)
  (root, abi ([root, idx] ++ sib))

/-- A trace whose commitment after layer `wrong` is off. -/
def traceOf (ctxW input output : Nat) (wrong : Option Nat) : List Nat :=
  [ctxW] ++ (List.range (layers + 1)).map fun i =>
    if i = 0 then input else if i = layers then output else if some i = wrong then 0xbad else 0x57a7e + i

def scenario : M Unit := do
  let t0 := 1800000000
  let world := (← get).1
  check "code sizes" ((world.get (adr gateA)).code.size > 0 && (world.get (adr verifierA)).code.size > 0)
  IO.println s!"gate {(world.get (adr gateA)).code.size} bytes, verifier {(world.get (adr verifierA)).code.size} bytes"
  let _ ← good "deposit" t0 bridgeA gateA (500 * ether) []
  -- nothing queues before a configuration waited
  let queue (amt : Nat) := sel Sel.queueWithdrawal ++ abi [userA, amt]
  bad "queue without configuration" t0 bridgeA gateA 0 (queue ether) Err.NoPendingConfig
  let config (mask cap : Nat) := sel Sel.proposeConfig ++ abi [verifierA, verifierP.model, verifierP.policy, mask, day, cap]
  bad "mask with bit 0" t0 councilA gateA 0 (config 0b1111 0) Err.InvalidAssuranceMask
  bad "stranger proposes" t0 anyoneA gateA 0 (config 0b1110 0) Err.OnlyCouncil
  let s ← good "proposeConfig" t0 councilA gateA 0 (config 0b1110 (100 * ether))
  check "ConfigProposed" (topic s Ev.ConfigProposed)
  bad "apply early" (t0 + day - 1) anyoneA gateA 0 (sel Sel.applyConfig) Err.ConfigTimelockNotElapsed
  let _ ← good "applyConfig" (t0 + day) anyoneA gateA 0 (sel Sel.applyConfig)
  let t := t0 + day + 100
  -- queueing
  bad "stranger queues" t anyoneA gateA 0 (queue ether) Err.OnlyBridge
  let s ← good "queueAction (new recipient)" t bridgeA gateA 0 (queue (60 * ether))
  check "queue returns 1" (s.output == abi [1])
  check "ActionQueued" (topic s Ev.ActionQueued)
  let _ ← good "queueAction (known recipient)" t bridgeA gateA 0 (queue (50 * ether))
  let _ ← good "queueAction 3" t bridgeA gateA 0 (queue (50 * ether))
  let _ ← good "queueAction 4" t bridgeA gateA 0 (queue (50 * ether))
  let _ ← good "queueAction 5" t bridgeA gateA 0 (queue (50 * ether))
  let _ ← good "queueAction 6 (above the optimistic cap)" t bridgeA gateA 0 (queue (150 * ether))
  bad "a split that no longer fits" t bridgeA gateA 0 (queue (100 * ether)) Err.InsufficientVaultBalance
  -- hashClaim
  let w := (← get).1
  let d1 := claimDigest w 1 1
  let s ← good "claimDigestOf (hashClaim)" t anyoneA gateA 0 (sel Sel.claimDigestOf ++ abi [1, 64] ++ tailOf [1])
  check "claimDigestOf agrees with the EIP-712 digest" (s.output == abi [d1])
  -- 1, 2. a batch of claims settled before
  bad "unknown verdict" t anyoneA gateA 0 (settleData 1 [3] []) Err.UnsupportedVerdict
  badWith "settle without evidence" t anyoneA gateA (settleData 1 [1] []) Err.InvalidInferenceVerification [d1]
  badWith "a verifier that reverts" t anyoneA gateA (settleData 1 [1] (List.replicate 200 7)) Err.InvalidInferenceVerification [d1]
  let settleRoot (root : Nat) := sel Sel.settleBatch ++ abi [root, 64] ++ tailOf (envelope verifierP.batchVk (kn (abi [Verifier.batchTag, root])))
  let before := balanceOf w userA
  let d2 := claimDigest w 2 1
  for (id, d) in [(1, d1), (2, d2)] do
    let (root, witness) := witnessOf d id
    let _ ← good s!"settleBatch for {id} (without a proof's gas)" t anyoneA verifierA 0 (settleRoot root)
    let s ← good s!"settleAction {id}, batch witness" t anyoneA gateA 0 (settleData id [1] witness)
    check "ActionSettled" (topic s Ev.ActionSettled)
    bad "settle twice" t anyoneA gateA 0 (settleData id [1] witness) Err.ActionNotPending
  check "paid 110" (balanceOf (← get).1 userA == before + 110 * ether)
  let s := { world := (← get).1, ok := true, output := [], gas := 0, tx := 0, logs := [] : Sent }
  -- 3. a batch witness of 1,024 claims
  let d3 := claimDigest s.world 3 1
  let idx := 0b1011001110
  let (root, witness) := witnessOf d3 idx
  let _ ← good "settleBatch (without a proof's gas)" t anyoneA verifierA 0 (settleRoot root)
  badWith "batch witness at another index" t anyoneA gateA (settleData 3 [1] (abi [root, idx + 1] ++ witness.drop 64)) Err.InvalidInferenceVerification [d3]
  let _ ← good "settleAction, batch witness (384 bytes)" t anyoneA gateA 0 (settleData 3 [1] witness)
  -- 4. a bonded assertion
  let w := (← get).1
  let inputOf (id : Nat) : List UInt8 := abi (match id with
    | 4 => [userA, 50 * ether, (500 - 60 - 50 - 50) * ether, 0] | _ => [userA, 50 * ether, (500 - 60 - 50 - 50 - 50) * ether, 0])
  let assertOf (id verdict : Nat) (wrong : Option Nat) : Nat × List UInt8 :=
    let d := claimDigest w id verdict
    let tr := traceOf (actionContext 31337 gateA id) (kn (inputOf id)) (kn [UInt8.ofNat verdict]) wrong
    (d, sel Sel.initiateSettlement ++ abi [d, 64] ++ tailOf (abi tr ++ inputOf id))
  let (d4, a4) := assertOf 4 1 none
  let s ← good "initiateSettlement (24 layers, bonded)" t anyoneA verifierA 0 a4
  check "SettlementInitiated" (topic s Ev.SettlementInitiated)
  check "bond taken" (dreggOf s.world verifierA == 1000 * ether)
  bad "assert twice" t anyoneA verifierA 0 a4 Err.SettlementAlreadyExists
  bad "settle inside the window" (t + 3599) anyoneA gateA 0 (settleData 4 [1] []) Err.InvalidInferenceVerification
  let _ ← good "settleAction, matured bond (two SLOADs)" (t + 3600) anyoneA gateA 0 (settleData 4 [1] [])
  let s ← good "finalizeOptimistic" (t + 3600) anyoneA verifierA 0 (sel Sel.finalizeOptimistic ++ abi [d4])
  check "bond back" (dreggOf s.world anyoneA == 5000 * ether)
  -- 5. a false assertion, refuted in one call
  let (d5, a5) := assertOf 5 1 (some 7)
  let _ ← good "initiateSettlement, false at layer 7" t anyoneA verifierA 0 a5
  let tr := traceOf (actionContext 31337 gateA 5) (kn (inputOf 5)) (kn [1]) (some 7)
  let refute (layer next src : Nat) (caller : Nat) : List UInt8 :=
    sel Sel.refuteStep ++ abi [d5, layer, next, 160, 160 + 32 + 32 * tr.length] ++ tailOf (abi tr) ++
      tailOf (envelope verifierP.stepVk (Verifier.stepDigest verifierP layer (tr[layer + 1]!) next caller)) ++ [].take src
  bad "a true step refutes nothing" (t + 10) watcherA verifierA 0 (refute 3 (0x57a7e + 4) 0 watcherA) Err.StepNotFalse
  bad "another caller's proof" (t + 10) userA verifierA 0 (refute 6 (0x57a7e + 7) 0 watcherA) Err.ProofRejected
  bad "after the window" (t + 3600) watcherA verifierA 0 (refute 6 (0x57a7e + 7) 0 watcherA) Err.DisputeWindowClosed
  let s ← good "refuteStep (without a proof's gas)" (t + 10) watcherA verifierA 0 (refute 6 (0x57a7e + 7) 0 watcherA)
  check "ClaimDisputed" (topic s Ev.ClaimDisputed)
  check "a tenth to the watcher, the rest burned" (dreggOf s.world watcherA == 100 * ether && dreggOf s.world Verifier.burnAddress == 900 * ether && dreggOf s.world verifierA == 0)
  bad "a refuted claim settles nothing" (t + 3700) anyoneA gateA 0 (settleData 5 [1] []) Err.InvalidInferenceVerification
  let (_, a5') := assertOf 5 1 none
  let s := send (← get).1 (t + 20) anyoneA verifierA 0 a5'
  check "a refuted digest can be asserted again" s.ok
  -- 6. the optimistic cap, the fallback and the review
  bad "fallback before the deadline" (t + day) anyoneA gateA 0 (sel Sel.triggerFallback ++ abi [5]) Err.ProofWindowNotExpired
  bad "settle after the deadline" (t + day + 1) anyoneA gateA 0 (settleData 5 [1] []) Err.ProofWindowExpired
  let late := t + 10 * day
  let s ← good "triggerFallback" late anyoneA gateA 0 (sel Sel.triggerFallback ++ abi [5])
  check "ActionFallback" (topic s Ev.ActionFallback)
  bad "fallback twice" late anyoneA gateA 0 (sel Sel.triggerFallback ++ abi [5]) Err.ActionNotPending
  bad "release in review" (late + day - 1) anyoneA gateA 0 (sel Sel.releaseUnlocked ++ abi [5]) Err.WithdrawalNotUnlockable
  bad "council after the review" (late + day) councilA gateA 0 (sel Sel.cancelWithdrawal ++ abi [5]) Err.WithdrawalNotLocked
  let b0 := balanceOf s.world userA
  let s ← good "releaseUnlocked" (late + day) anyoneA gateA 0 (sel Sel.releaseUnlocked ++ abi [5])
  check "fallback paid in full" (balanceOf s.world userA == b0 + 50 * ether)
  let w := (← get).1
  let d6 := claimDigest w 6 2
  let (root, witness) := witnessOf d6 6
  let _ ← good "settleBatch (a suspicious claim, without a proof's gas)" t anyoneA verifierA 0 (settleRoot root)
  let s ← good "settleAction, SUSPICIOUS (review lock)" t anyoneA gateA 0 (settleData 6 [2] witness)
  check "nothing paid" (balanceOf s.world userA == balanceOf w userA)
  let s ← good "cancelWithdrawal" t councilA gateA 0 (sel Sel.cancelWithdrawal ++ abi [6])
  check "nothing owed" (word s.world gateA Gate.sReserved == 0)
  let s ← good "supportsInterface(gate)" t anyoneA gateA 0 (sel Sel.supportsInterface ++ abi [iInferenceActionGate * 2 ^ 224])
  check "supported" (s.output == abi [1])

/-! ## Real proofs -/

def pcsA := 0x9c5000000000000000000000000000000000005
def strangerA := 0x57a6e4

def slabCode : ByteArray := match KeccakSlab.keccakSlabVerifierJ128.compile with | .ok b => b | .error _ => .empty
def pcsCode : ByteArray := match KeccakSlab.Pcs.keccakSlabPcsProg.compile with | .ok b => b | .error _ => .empty

/-- The world with `KeccakSlabVerifier` (`EvmJohnson128`) as the pinned proof verifier. -/
def realWorld : Jaune.State :=
  (world0.setPresent (adr proofA) { nonce := 1, balance := 0, storage := .empty, code := slabCode }).setPresent (adr pcsA)
    { nonce := 1, balance := 0, storage := .empty, code := pcsCode }

def t1 : Nat := 1800000000 + day + 100

/-- Configured; two withdrawals wait: 60 of 500 free ether, and 450 of 500, each to a new recipient. -/
def queued : M Unit := do
  let t0 := 1800000000
  let _ ← good "initialize the commitment contract's address" t0 anyoneA proofA 0 (natToBytesBE 4 (abiSelector32 "initialize(address)").toNat ++ abi [pcsA])
  let _ ← good "deposit" t0 bridgeA gateA (500 * ether) []
  let _ ← good "proposeConfig (ValidityProof only)" t0 councilA gateA 0
    (sel Sel.proposeConfig ++ abi [verifierA, verifierP.model, verifierP.policy, 0b0010, day, 0])
  let _ ← good "applyConfig" (t0 + day) anyoneA gateA 0 (sel Sel.applyConfig)
  let _ ← good "queueWithdrawal, 60 of 500 ether" t1 bridgeA gateA 0 (sel Sel.queueWithdrawal ++ abi [userA, 60 * ether])
  let _ ← good "deposit" t1 bridgeA gateA (60 * ether) []
  let _ ← good "queueWithdrawal, 450 of 500 ether" t1 bridgeA gateA 0 (sel Sel.queueWithdrawal ++ abi [strangerA, 450 * ether])

/-- The cases: a name, the action, and how its claim opens. -/
def cases : List (String × Nat × Verifier.Opening) := [
  ("ordinary", 1, ⟨userA, 60 * ether, 500 * ether, 1, 1, actionContext 31337 gateA 1⟩),
  ("drain", 2, ⟨strangerA, 450 * ether, 500 * ether, 1, 2, actionContext 31337 gateA 2⟩)]

def openingBytes (o : Verifier.Opening) : List UInt8 := abi [o.recipient, o.amount, o.balance, o.isNew, o.verdict, o.context]

/-- What the prover needs: the circuit, and each statement's ten input words. -/
def writeStatements (dir : System.FilePath) : IO UInt32 := do
  let ((), (w, _, ok)) ← queued.run (realWorld, [], true)
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "screen.wprg") (Verifier.screenWprg policy)
  for (name, id, o) in cases do
    let d := claimDigest w id o.verdict
    IO.FS.writeBinFile (dir / s!"{name}.in") (((Verifier.publicWords d o).take 10).foldl Dsig.Compiler.SlabCircuit.pushU64LE .empty)
  return if ok then 0 else 1

def flip (l : List UInt8) (i : Nat) : List UInt8 := l.set i ((l.getD i 0) ^^^ 1)

/-- Each heavy call starts from the world in which both withdrawals wait, so they run at the same time. -/
def proofScenario (dir : System.FilePath) : M Unit := do
  IO.println s!"KeccakSlabVerifier (EvmJohnson128) {slabCode.size} bytes, KeccakSlabPcs {pcsCode.size} bytes, screen key {(Verifier.screenWprg policy).size + 8} bytes"
  queued
  let w := (← get).1
  let read (name : String) : IO (List UInt8) := return (← IO.FS.readBinFile (dir / s!"{name}.j128.env")).data.toList
  let (env1, env2) := (← read "ordinary", ← read "drain")
  let some (_, _, o1) := cases[0]? | return
  let some (_, _, o2) := cases[1]? | return
  let (d1, d2) := (claimDigest w 1 1, claimDigest w 2 2)
  check "the opened claims are the gate's" ((o1.claim verifierP.model verifierP.policy).digest == d1 && (o2.claim verifierP.model verifierP.policy).digest == d2)
  let settleP (d : Nat) (ev : List UInt8) := sel Sel.settleProof ++ abi [d, 64] ++ tailOf ev
  let (ev1, ev2) := (openingBytes o1 ++ env1, openingBytes o2 ++ env2)
  let go (dst : Nat) (data : List UInt8) : Task Sent := Task.spawn fun _ => send w t1 anyoneA dst 0 data
  -- accepted
  let a1 := go verifierA (settleP d1 ev1)
  let a2 := go verifierA (settleP d2 ev2)
  let b1 := go gateA (settleData 1 [1] ev1)
  let b2 := go gateA (settleData 2 [2] ev2)
  -- refused: a bit of the proof, in each of its parts
  let key := 4 + (Verifier.screenWprg policy).size + 8
  let spots := [("the key", 100), ("the commitment", key + 20), ("the verdict's public word", key + 44 + 2 + 10 * 10 + 2), ("a round of the zero-check", key + 300),
    ("the opening", key + 5000), ("a query's leaf", env2.length / 2), ("the last hash", env2.length - 3)]
  let tampered := spots.map fun (name, i) => (name, go verifierA (settleP d2 (openingBytes o2 ++ flip env2 i)))
  let c1 := go gateA (settleData 2 [2] (openingBytes o2 ++ flip env2 (env2.length / 2)))
  -- refused: the drain called clean, with its proof, and another action's proof
  let d2' := claimDigest w 2 1
  let c2 := go gateA (settleData 2 [1] (openingBytes { o2 with verdict := 1 } ++ env2))
  let c3 := go gateA (settleData 2 [1] ev1)
  let c4 := go verifierA (settleP d2 (openingBytes { o2 with amount := 60 * ether } ++ env2))
  let c5 := go verifierA (settleP d2' (openingBytes { o2 with verdict := 1 } ++ env2))
  let take (name : String) (s : Sent) : M Sent := do
    check s!"{name} finishes (output {s.output.take 8})" s.ok
    report name s
    check s!"{name} fits a transaction" (s.tx ≤ 2 ^ 24)
    return s
  let refused (name : String) (s : Sent) (err : Nat) (words : List Nat) : M Unit :=
    check s!"{name} reverts with {err} {words} (output {s.output.take 36})" (!s.ok && s.output == sel err ++ abi words)
  let before := balanceOf w userA
  let s ← take "settleProof, ordinary withdrawal" a1.get
  check "stored as ValidityProof" (word s.world verifierA (kn (abi [d1, 1])) == 1)
  modify fun (_, l, b) => (s.world, l, b)
  let s ← good "settleAction, ordinary, settled claim" t1 anyoneA gateA 0 (settleData 1 [1] [])
  check "paid 60" (balanceOf s.world userA == before + 60 * ether)
  let s ← take "settleAction, ordinary, proof in the call" b1.get
  check "paid 60 in one call" (balanceOf s.world userA == before + 60 * ether && topic s Ev.ActionSettled)
  let s ← take "settleProof, 90% drain" a2.get
  modify fun (_, l, b) => (s.world, l, b)
  badWith "settle the drain as clean on its settled verdict" t1 anyoneA gateA (settleData 2 [1] []) Err.InvalidInferenceVerification [d2']
  let s ← good "settleAction, drain, settled claim (review lock)" t1 anyoneA gateA 0 (settleData 2 [2] [])
  check "nothing paid, held" (balanceOf s.world strangerA == 0 && topic s Ev.WithdrawalLocked)
  let s ← take "settleAction, drain, proof in the call" b2.get
  check "nothing paid, held in one call" (balanceOf s.world strangerA == 0 && topic s Ev.WithdrawalLocked)
  for (name, x) in tampered do refused s!"one bit of {name}" x.get Err.ProofRejected []
  refused "a changed proof at the gate" c1.get Err.InvalidInferenceVerification [d2]
  refused "the drain called clean" c2.get Err.InvalidInferenceVerification [d2']
  refused "another action's proof" c3.get Err.InvalidInferenceVerification [d2']
  refused "another amount" c4.get Err.InvalidInput []
  refused "the drain settled as clean" c5.get Err.ProofRejected []

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", dir] =>
    IO.FS.createDirAll dir
    IO.FS.writeBinFile (System.FilePath.mk dir / "Erc8551ActionGate.bin") (codeOf (Gate.gate gateP))
    IO.FS.writeBinFile (System.FilePath.mk dir / "Erc8551Verifier.bin") (codeOf (Verifier.verifier verifierP))
    return 0
  | ["statement", dir] => writeStatements dir
  | ["proofs", dir] =>
    let ((), (_, _, ok)) ← (proofScenario dir).run (realWorld, [], true)
    IO.println (if ok then "every check passed" else "a check FAILED")
    return if ok then 0 else 1
  | _ =>
    let ((), (_, _, ok)) ← scenario.run (world0, [], true)
    IO.println (if ok then "every check passed" else "a check FAILED")
    return if ok then 0 else 1

end Dreggference.Evm.Erc8551.Run

def main := Dreggference.Evm.Erc8551.Run.main
