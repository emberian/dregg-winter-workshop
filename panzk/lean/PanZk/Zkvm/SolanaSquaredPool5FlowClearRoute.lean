-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearArena
import PanZk.Zkvm.ProofFission.Sound
import PanZk.Zkvm.SolanaSquaredBook.SettleV3JointOpening

/-! One off-L1 D12 waiting batch and its public constant-product venue.
The ledger supplies the two accounts, the registered terms and the joint
pre-rotation opening. The witness opens the pool commitment. Try every
candidate in priority order, using the actual fission fill and reserve
rule, before choosing the least draw. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.FlowCurve (FlowStepSchedule buyDemandByTick)
open PanZk.Pool.FlowReserve (clearingFee best best_mem best_le)
open PanZk.Pool.FlowClearMove (In coverOf limit)
open PanZk.Zkvm.ProofFission (fill gains fill_moves fill_ok)
open PanZk.Zkvm.ProofFission.Book (dgOf poolOf termsOf poolTag)
open Dsig.Compiler.SlabKeccak (le8)

set_option autoImplicit false

/-- Inputs from the ledger and span. The fees and transaction in this
record are independently recomputed below. -/
structure Prior where
  pre : Dg
  terms : Dg
  account : Dg
  vk : Dg
  venue : Dg
  nonce : Word
  slot : Word
  seq : Word
  fee : Word
  asset : Word
  tx : Dg
  ladder : Ladder
  poolBefore : Dg
  poolVk : Dg
  rates : Dg
  poolNonce : Word
  joint : SpanHistory.Joint.Opening

def Prior.poolKey (p : Prior) (book : List UInt8) :=
  dgAt (ShieldedFlowAggregate.hash32 "solana-squared.vk.fissioned-pool/v1"
    [book, (p.rates.words ++ [p.asset]).flatMap le8]) 0

def poolCommit (H : Comp) (pool : ProofFission.Pool) := H (dgOf pool) poolTag

def validPool (H : Comp) (book : List UInt8) (p : Prior) (data : Dg) : Bool :=
  let t := termsOf p.rates
  let x := poolOf data
  decide (book.length = 48 ∧ p.poolVk = p.poolKey book ∧ p.poolBefore = poolCommit H x ∧
    t.fee.num ≤ ProofFission.parts ∧ t.transfer.num ≤ ProofFission.parts ∧
    x.sol.held < ProofFission.lim ∧ x.token.held < ProofFission.lim)

def Prior.transaction (p : Prior) (H : Comp) (crosses : Bool) :=
  let seed := H ⟨p.seq, 0x776f6c662d717373, 0, 0⟩ Dg.zero
  Book.chain H ([seed, p.account] ++ if crosses then [p.venue] else [])

def feeFor (s : FlowStepSchedule) := buyDemandByTick s 0 * clearingFee

structure Route where
  idx : Nat
  ask : Option ProofFission.Order

def Route.execution (r : Route) (p : Prior) (data : Dg) : ProofFission.Pool × Option Nat :=
  match r.ask with
  | none => (poolOf data, none)
  | some a =>
    let out := fill (termsOf p.rates) (poolOf data) a
    (out.1, some out.2)

def Route.delta (r : Route) (p : Prior) (data : Dg) : Int × Int :=
  let old := poolOf data
  let new := (r.execution p data).1
  ((new.sol.held : Int) - old.sol.held, (new.token.held : Int) - old.token.held)

def routeAt (p : Prior) (data : Dg) (j : Nat) (i : In) : Option (Nat × Route) :=
  let lends := if i.feeLots * clearingFee < clearingFee then (0,0) else i.reserve
  let n := i.bought - i.sold + (i.sold - i.bought)
  let money := n * i.price
  let goods := n * i.size
  if n < 2^64 ∧ money < limit ∧ goods < limit then
    if n = 0 then some (0, ⟨j, none⟩) else
      let sell := decide (i.bought < i.sold)
      let owed := if sell then money else goods
      let has := if sell then lends.1 else lends.2
      let cv := if sell then coverOf owed has 1 1 else coverOf owed has (max i.top i.price) i.size
      let a : ProofFission.Order := ⟨sell, if sell then goods else money, owed - cv⟩
      let paid := (fill (termsOf p.rates) (poolOf data) a).2
      if 0 < paid ∧ a.least ≤ paid ∧ owed ≤ has + paid ∧ has + paid - owed < 2^64 then
        some ((owed - paid) * (if sell then i.size else i.price), ⟨j, some a⟩)
      else none
  else none

def trials (p : Prior) (data : Dg) (reserve : Nat × Nat) (s : FlowStepSchedule) :=
  (choices p.ladder s).zipIdx.filterMap fun (c,j) =>
    routeAt p data j (quote p.ladder s c reserve none)

def route (p : Prior) (data : Dg) (reserve : Nat × Nat) (s : FlowStepSchedule) :=
  (best (trials p data reserve s)).map Prod.snd

theorem chosen {p : Prior} {data : Dg} {reserve : Nat × Nat} {s : FlowStepSchedule} {r : Route}
    (h : route p data reserve s = some r) :
    ∃ cost, (cost, r) ∈ trials p data reserve s ∧ ∀ x ∈ trials p data reserve s, cost ≤ x.1 := by
  obtain ⟨⟨cost, pick⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨cost, best_mem hb, best_le hb⟩

/-- Fission's theorem gives the actual changes to both holdings, including
fees and withheld amounts. A balanced batch leaves this account alone. -/
theorem pool_moves {H : Comp} {book : List UInt8} {p : Prior} {data : Dg}
    (hv : validPool H book p data = true) (r : Route) :
    let out := r.execution p data
    p.poolVk = p.poolKey book ∧ p.poolBefore = poolCommit H (poolOf data) ∧ out.1.Ok ∧
    match r.ask with
    | none => out = (poolOf data, none) ∧ r.delta p data = (0,0)
    | some a =>
      let x := fill (termsOf p.rates) (poolOf data) a
      out = (x.1, some x.2) ∧ r.delta p data = (-(gains a x.2).1, -(gains a x.2).2) := by
  obtain ⟨_, key, before, fee, transfer, sol, token⟩ := of_decide_eq_true hv
  have t : (termsOf p.rates).Ok := ⟨fee, transfer⟩
  have v : (poolOf data).Ok := ⟨sol, token⟩
  refine ⟨key, before, ?_⟩
  cases h : r.ask with
  | none => simp [Route.delta, Route.execution, h, v]
  | some a =>
    have mv := fill_moves t (poolOf data) a
    simp only [Route.delta, Route.execution, h]
    exact ⟨fill_ok t v a, trivial, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

def routeCheck (H : Comp) (p : Prior) (mem : Heap) (s : FlowStepSchedule) (r : Route) (data : Dg) : Bool :=
  let paid := (r.execution p data).2
  decide (r.idx = (mem 30#64).1.toNat ∧
    (mem 30#64).2 = (if paid.isSome then 1 else 0) ∧ (mem 31#64).1.toNat = paid.getD 0 ∧
    p.tx = p.transaction H r.ask.isSome ∧ p.fee.toNat = feeFor s)

def balanced (p : Prior) (data : Dg) (r : Route) (res : Result) : Bool :=
  decide (res.movement.d0 + (r.delta p data).1 + p.fee.toNat = 0 ∧
    res.movement.d1 + (r.delta p data).2 = 0)

#assert_std_axioms chosen pool_moves

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
