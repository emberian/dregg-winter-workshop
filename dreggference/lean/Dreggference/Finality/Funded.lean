-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.Settlement
import Dreggference.Finality.HeadBytes
import Dreggference.Finality.Osaka

/-!
Read the wire order and fill, then compare the signed origin reservation
against an execution through the actual InterchainConservation ledger.
A legacy log alone does not prove receipt inclusion. A caller linking the
authenticated head must also check the originating receipt and deployment.
-/
namespace Dreggference.Finality.Funded
open Dreggference.InterchainConservation HeadBytes
set_option autoImplicit false

def part (b : Bytes) (i n : Nat) := (b.drop i).take n
def num (b : Bytes) (i n : Nat) := Osaka.big (part b i n)
def textBytes (s : String) := s.toUTF8.data.toList
def digest (tag : String) (body : Bytes) := Osaka.keccak (textBytes tag ++ body)

def intent (terms : Bytes) := digest "DRGXC/TERMS/v1" terms
def fillKey (terms : Bytes) :=
  digest "DRGXC/FILLKEY/v1" (be 32 (intent terms) ++ part terms 32 32)

/-- solana_fill::SolanaFillLane and CrossChainCoReceiptTerms. The caller
must still compare this whole 596-byte prefix with the approved order. -/
def order (b : Bytes) : Option Bytes := do
  guard (b.length == 596)
  let t := b.drop 220
  let orig := digest "DRGPOOL5/SCOPE/v1" (b.take 96)
  let target := digest "DRGPOOL5/EVM/SCOPE/v1" (part b 96 60)
  guard (orig != 0 && target != 0 && orig != target &&
         num t 0 32 == orig && num t 32 32 == target)
  guard (num t 64 32 != 0 && num t 128 16 != 0 && num t 128 8 == 0 &&
         num t 176 16 != 0 && num t 192 32 != 0 && num t 224 32 != 0 &&
         num t 288 8 != 0 && num t 344 32 != 0 && num b 188 32 != 0)
  guard (num t 344 32 == digest "DRGXC/SOLANA-EVM/OPEN/v1" (t.take 64 ++ part b 188 32))
  return t

structure Observation where
  terms : Bytes
  intent : Nat
  origin : Nat
  target : Nat
  spine : Nat
  sell : Nat
  minimum : Nat
  delivered : Nat
  stamp : Nat
  expiry : Nat
  solver : Nat
  commitment : Nat
  deriving DecidableEq

def event : String :=
  "SolanaIntentFilledOnTarget(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint64)"

def legacy (b : Bytes) : Option Observation := do
  guard (b.length == 852)
  let t ← order (b.take 596)
  let id := intent t
  let key := fillKey t
  let delivered := num b 772 16
  let stamp := num b 844 8
  let expiry := num t 288 8
  let minimum := num t 176 16
  let solver := num b 724 32
  guard (num b 596 32 == Osaka.keccak (textBytes event) && num b 628 32 == id &&
         num b 660 32 == key && num b 692 32 == num t 0 32)
  guard (num b 756 16 == 0 && num b 820 24 == 0 && solver != 0 &&
         delivered ≥ minimum && stamp ≤ expiry)
  let salt := (be 32 (digest "DRGCOREC/EVM/PSALT/v1" (be 32 key ++ part t 64 32 ++ part t 32 32))).take 24
  let cm := digest "DRGPN5K" (part t 144 32 ++ be 16 delivered ++ part t 192 32 ++
      List.replicate 32 0 ++ salt)
  guard (num b 788 32 == cm && (num t 256 32 == 0 || num t 256 32 == cm))
  return ⟨t,id,num t 0 32,num t 32 32,num b 156 32,num t 128 16,minimum,delivered,stamp,
    expiry,solver,cm⟩

/-- SolanaOpenFill::leaf_hash includes all 32 payout bytes.
    The zero recipient and amount inside the EVM leaf are intentional. -/
def leaf (o : Observation) : Nat :=
  let key := be 32 (fillKey o.terms)
  let inner := digest "DRGSPV02/EVM/OUTBOX/v1" (be 32 o.spine ++ be 32 o.target ++
    be 32 o.intent ++ key ++ part o.terms 96 32 ++ List.replicate 36 0 ++ key ++
    be 8 o.stamp ++ part o.terms 296 48)
  digest "DRGXC/SOLANA-EVM/FILL/v1" (be 32 inner ++ be 32 o.solver)

/-- Concrete reservation and adapter account projection from
`origin_adapter.rs`, using strict, index-zero settlement only. -/
structure Trace where
  head : Head
  observed : Observation
  maker : Nat
  adapter : Nat
  escrowBefore : Nat
  escrowAfter : Nat
  solverBefore : Nat
  solverAfter : Nat

def firstRecord (o : Observation) : Bytes :=
  textBytes "DRGXC101" ++ be 32 o.spine ++ be 16 o.delivered ++
    List.replicate 16 0 ++ be 32 (leaf o)

def reservation (o : Observation) (maker adapter : Nat) : Bytes :=
  textBytes "DRGXCS01" ++ o.terms ++ be 32 maker ++ be 32 adapter ++
    be 32 o.spine ++ be 8 0

def decodePaid (b : Bytes) : Option Trace := do
  guard (b.length == 2326 && num b 1136 4 == 537 && num b 1677 4 == 537 &&
      num b 2218 4 == 104)
  let some (true,head) := HeadBytes.decode (b.take 212) | none
  let log := part b 212 852
  let o ← legacy log
  let lane := scope head
  guard (o.spine != 0 && lane.spine == o.spine && lane.chain == num log 96 8 &&
    lane.vault == num log 104 20 && lane.code != 0 && head.block != 0)
  guard (num o.terms 96 32 == 0 && num o.terms 144 32 == 0 && num o.terms 296 48 != 0)
  guard (num b 1064 32 == o.intent && num b 1096 8 == o.sell && o.stamp > 0)
  let maker := num b 1524 32
  let adapter := num b 1556 32
  guard (maker != 0 && maker != o.solver && adapter != 0)
  let prefixBytes := reservation o maker adapter
  guard (part b 1140 537 == prefixBytes ++ List.replicate 49 0)
  guard (part b 1681 537 == prefixBytes ++ [2] ++ be 32 o.solver ++ be 16 o.delivered)
  guard (b.drop 2222 == firstRecord o)
  return ⟨head,o,maker,adapter,num b 1104 8,num b 1112 8,num b 1120 8,num b 1128 8⟩

def Trace.chains (t : Trace) := [t.observed.origin, t.observed.target]

/-- Both wire asset IDs are zero for native assets. Give the two
different denominations distinct ledger indices by using their scopes. -/
def Trace.claim (t : Trace) : TargetFillRecord :=
  let o := t.observed
  ⟨o.intent,o.target,⟨o.intent,o.target⟩,o.target,o.delivered,o.stamp⟩

/-- Semantic one-publication projection. The Solana adapter writes a
singleton record, not an EVM SpineTip. Use the initial scope as prior
root, the Keccak digest of those record bytes as the new root, and the
leaf as the statement. The adapter program ID names the admission key.
No direct Spine payout or separate nullifier-tree update is claimed. -/
def Trace.fields (t : Trace) : SpineTipFieldsSpec :=
  let o := t.observed
  ⟨1, o.spine, Osaka.keccak (firstRecord o), leaf o, 0, t.head.block, 0, o.target⟩

def Trace.rules (t : Trace) : Settlement.Rules :=
  let o := t.observed
  { lane := t.head.lane
    domain := o.target
    target := o.target
    asset := o.origin
    vk := t.adapter
    canonicalRoot := fun f => Osaka.keccak (textBytes "DRGXC101" ++ be 32 f.prevTipRoot ++
        be 16 o.delivered ++ List.replicate 16 0 ++ be 32 f.outboxRoot)
    stmtOf := fun f => f.outboxRoot
    opening := fun h prev id =>
      if h = t.head ∧ prev = o.spine ∧ id = o.intent then some (t.fields,t.claim) else none }

/-- Execution at an already checked head. No fictitious signatures or
generic proof-valid switch. The bridge to the authenticated transition is
definitional, and requires the caller's actual Step. -/
def settleAt (t : Trace) (l : VerifiedTipLedger) (s : MultichainState) :
    Option (VerifiedTipLedger × MultichainState) := do
  let p := t.rules
  let id := t.observed.intent
  let next ← stepVerifiedTip p.canonicalRoot p.stmtOf
    (Settlement.rel p t.head l.finalizedTipRoot id t.fields t.claim) l t.fields t.adapter
  let published ← stepInterchain t.chains s (Settlement.publish p.asset p.stmtOf t.fields)
  let reconciled ← stepInterchain t.chains published (.finalizeSpineFill t.claim)
  let escrow ← findEscrow? reconciled.escrows id
  if escrow.buyAsset ≠ t.claim.buyAsset ∨ t.claim.buyDelivered < escrow.minBuyAmount then none else
    let paid ← stepInterchain t.chains reconciled (.settleOriginViaSpine id t.claim)
    return (next,paid)

theorem linked (t : Trace) {auth : Authority} {prior : Head}
    (adv : Step auth prior t.head) (l : VerifiedTipLedger) (s : MultichainState) :
    settleAt t l s = Settlement.settle t.rules adv t.chains l s
        t.observed.intent t.fields t.claim t.adapter := rfl

def Trace.initial (t : Trace) := VerifiedTipLedger.init t.observed.spine [t.adapter]

/-- Clock before the fill is reconstructed from the local signed test
harness, which reserves at fillTimestamp - 1. Preserve the actual event
timestamp even if the authenticated checkpoint arrives later. -/
def prepare (t : Trace) : Option MultichainState := do
  let o := t.observed
  let step := stepInterchain t.chains
  let deposited ← step MultichainState.init (.deposit o.origin o.origin o.sell)
  let opened ← step deposited (.advanceClock (o.stamp - 1))
  let reserved ← step opened (.escrowCrossChain o.intent o.origin o.target o.origin
    o.sell o.target o.minimum o.expiry 0)
  let live ← step reserved (.advanceClock 1)
  step live (.fillTargetChain o.intent o.target o.target o.delivered)

def execute (t : Trace) : Option (VerifiedTipLedger × MultichainState) := do
  let staged ← prepare t
  settleAt t t.initial staged

/-- No post-state or backing invariant is taken as input. Each of the
five successful preparations composes the original transition theorem. -/
theorem prepare_backed {t : Trace} {s : MultichainState} (hc : t.chains.Nodup)
    (run : prepare t = some s) :
    Settlement.Backed t.chains t.rules.asset t.observed.spine t.initial s := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨d,dep,a,advance,b,reserve,c,tick,fill⟩ := run
  have h0 := Settlement.backed_init t.chains t.observed.origin t.observed.spine [t.adapter]
  have h1 := Settlement.backed_local hc h0 (a := .deposit ..) (by rfl) dep
  have h2 := Settlement.backed_local hc h1 (a := .advanceClock ..) (by rfl) advance
  have h3 := Settlement.backed_local hc h2 (a := .escrowCrossChain ..) (by rfl) reserve
  have h4 := Settlement.backed_local hc h3 (a := .advanceClock ..) (by rfl) tick
  exact Settlement.backed_local hc h4 (a := .fillTargetChain ..) (by rfl) fill

theorem execution_sound {t : Trace} {auth : Authority} {prior : Head}
    (adv : Step auth prior t.head) (hc : t.chains.Nodup)
    {next : VerifiedTipLedger} {paid : MultichainState}
    (run : execute t = some (next,paid)) :
    ∃ staged, prepare t = some staged ∧
      Settlement.Effects t.rules t.chains t.observed.spine t.observed.intent t.claim
        t.fields t.initial staged next paid ∧
      ∀ tail, let future := runInterchainTrace t.chains paid tail
        MultichainInvariant t.chains future ∧
        (∀ r, stepInterchain t.chains future (.settleOriginViaSpine t.observed.intent r) = none) ∧
        stepInterchain t.chains future (.reclaimExpiredOrigin t.observed.intent) = none := by
  simp only [execute,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨staged,prepared,settled⟩ := run
  rw [linked t adv] at settled
  have backed := prepare_backed hc prepared
  exact ⟨staged,prepared,(Settlement.settlement_sound hc backed settled).2,
    Settlement.after_payment hc backed settled⟩

/-- Fixed public controls for the SDK's builtin index-zero test. These
digests are from solana-fill.bin and solana-fill-evidence/pin.bin,
independently of the sibling process's paid.bin. -/
def pinned (b : Bytes) (t : Trace) : Bool :=
  Osaka.keccak (part b 212 852) ==
    0xc55b5727fc9e6bb8be3b494670e1a5f4f1a83f511fc002d037c2fb122e67058a &&
  Osaka.keccak (HeadBytes.projection t.head).2 ==
    0x2ebb67efb43e351a39b0c3c3ce143b2b25b298acf1e7810e58b18b7869977589

def compare (t : Trace) (l : VerifiedTipLedger) (s : MultichainState) : Bool :=
  let o := t.observed
  let paid := s.totalWithdrawn o.origin
  let received := s.poolLiability o.target o.target
  l.finalizedHeight == 1 && s.verifiedSettlementCount == 1 &&
  l.spineOutboxLiability == 0 && l.spineTreasury == 0 &&
  s.spineFinalizedFills == [t.claim] && paid == o.sell &&
  s.poolReserve o.origin o.origin == 0 && s.poolLiability o.origin o.origin == 0 &&
  s.totalDeposited o.origin == paid && s.totalDeposited o.target == received &&
  received == o.delivered && s.poolReserve o.target o.target == received &&
  t.escrowBefore == t.escrowAfter + paid && t.escrowAfter > 0 &&
  t.solverBefore == 0 && t.solverAfter == t.solverBefore + paid &&
  ((findEscrow? s.escrows o.intent).map (·.status)) == some .settledToSolver

private def checkFixture (path : System.FilePath) (expected : Option Head) : IO Unit := do
  let b := (← IO.FS.readBinFile path).data.toList
  let some t := decodePaid b | throw (IO.userError "signed payment frame or record mismatch")
  unless pinned b t && (expected.isNone || expected == some t.head) do
    throw (IO.userError "payment outside registered fixture or wrong published head")
  let some (l,s) := execute t | throw (IO.userError "funding, reservation, delivery or settlement refused")
  unless compare t l s do throw (IO.userError "paid reservation or solver/escrow balance mismatch")
  let o := t.observed
  IO.println s!"{path} {s.totalWithdrawn o.origin} lamports paid, delivery {s.totalDeposited o.target} wei (minimum {o.minimum}) at {o.stamp}, escrow {t.escrowBefore} → {t.escrowAfter}, solver {t.solverBefore} → {t.solverAfter}, tip {l.finalizedHeight}, direct payout {l.spineOutboxLiability}"

/-- Structural and economic comparison against the pinned fixture. -/
def fixture (path : System.FilePath) : IO Unit := checkFixture path none

/-- Also require the identical 212-byte head semantics reconstructed by the caller. -/
def fixtureAgainst (path : System.FilePath) (expected : Head) : IO Unit :=
  checkFixture path (some expected)

end Dreggference.Finality.Funded

#assert_std_axioms
  Dreggference.Finality.Funded.linked
  Dreggference.Finality.Funded.prepare_backed
  Dreggference.Finality.Funded.execution_sound
