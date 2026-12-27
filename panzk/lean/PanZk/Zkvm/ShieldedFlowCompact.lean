-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowOpening
import PanZk.Pool.FlowOrderAdmissionSound

/-!
# From compact admissions to a deferred clearing

The receiver supplies the ordered public submissions and draws. An
acceptance here is satisfaction of the specialized circuit with the actual
ciphertext coefficients. A proof verifier must establish that premise.
Neither this theorem nor the compact circuit authenticates the epoch key,
derives random-oracle draws or verifies opening shares.

`resolve` keeps an exceptional draw for either prime, or recovers a list
of witnesses in submission order. `clear` takes precisely that successful
relation, the public mask and policy check, and the spend traces and hash
queries of the ledger. In particular its spend comparison is between
public commitments. No private order is part of a Submission.
-/

namespace PanZk.Zkvm.ShieldedFlowCompact

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.MultiVenueSuperposition
open PanZk.Pool.FlowKeeperSettle (Market Order Clear boughtOf soldOf)
open PanZk.Pool.FlowOrderAdmission (Ladder Admitted)
open PanZk.Pool.FlowOrderAdmission.Compact (Draw Rare Accepted compact_admission)
open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (note5Tag)
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFlowFrozenExit
open PanZk.Zkvm.ShieldedFlowDeferred
open PanZk.Zkvm.ShieldedFlowOpening
open Dsig.Spine.PrimeField (PField)
open Dsig.Piop.Twist (tuples)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 640

structure Submission where
  cm : List Word
  fee : List Word
  dg : List Word
  u : CrtVecFlow
  w : CrtPoly
  low : Draw q0
  high : Draw q1

variable {m : Market} {l : Ladder} {a : Fin flowRank → CrtVecFlow} {s pk : FlowCoeffs}
  {S : List (PField q0)} {T : List (PField q1)}

structure Passed (m : Market) (l : Ladder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S : List (PField q0)) (T : List (PField q1)) (x : Submission) : Prop where
  cm : x.cm.length = 4
  fee : x.fee.length = 4
  canonical : (∀ i c, (x.u i c).1 < q0 ∧ (x.u i c).2 < q1) ∧
    ∀ c, (x.w c).1 < q0 ∧ (x.w c).2 < q1
  low : x.low.inSet (tuples S 6656)
  high : x.high.inSet (tuples T 6656)
  sat : ∃ w, Accepted m l x.cm x.fee x.dg
    (x.low.fold (ciphertextRowsQ0 a s pk x.u x.w))
    (x.high.fold (ciphertextRowsQ1 a s pk x.u x.w)) w

def Exceptional (m : Market) (l : Ladder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (S : List (PField q0)) (T : List (PField q1)) (x : Submission) :=
  ∃ o bs, Admitted m l x.cm x.fee x.dg [] o bs ∧
    (Rare S (ciphertextRowsQ0 a s pk x.u x.w) x.low o bs ∨
     Rare T (ciphertextRowsQ1 a s pk x.u x.w) x.high o bs)

abbrev Witness := WireFlowOrder × Submission

structure Resolved (m : Market) (l : Ladder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (ys : List Submission) (rs : List Witness) : Prop where
  submitted : rs.map Prod.snd = ys
  same : ∀ p ∈ rs, p.1.u = p.2.u ∧ p.1.w = p.2.w
  admitted : ∀ p ∈ rs, Admitted m l p.2.cm p.2.fee p.2.dg [] p.1.ord p.1.bs
  linked : ∀ p ∈ rs, p.1.matchesEntry a s pk

theorem resolve (hm : m.Shaped) (most : l.most.toNat ≤ 2^30)
    (nd : S.Nodup) (nd' : T.Nodup) (full : S.length = q0) (full' : T.length = q1)
    (ys : List Submission) (pass : ∀ x ∈ ys, Passed m l a s pk S T x) :
    (∃ rs, Resolved m l a s pk ys rs) ∨ ∃ x ∈ ys, Exceptional m l a s pk S T x := by
  induction ys with
  | nil =>
    exact .inl ⟨[], rfl, by simp, by simp, by simp⟩
  | cons x ys ih =>
    have h := pass x List.mem_cons_self
    obtain ⟨w, hw⟩ := h.sat
    obtain ⟨o, bs, ok, _, yes | bad⟩ := compact_admission hm most h.cm h.fee
      a s pk x.u x.w h.canonical S T nd nd' full full' x.low x.high h.low h.high hw
    · rcases ih (fun y hy => pass y (List.mem_cons_of_mem _ hy)) with ⟨rs, tail⟩ | ⟨y, mem, bad⟩
      · refine .inl ⟨(⟨o, bs, x.u, x.w⟩, x) :: rs, ?_, ?_, ?_, ?_⟩
        · exact congrArg (List.cons x) tail.submitted
        · intro p mem
          rcases List.mem_cons.mp mem with rfl | m'
          · exact ⟨rfl, rfl⟩
          · exact tail.same p m'
        · intro p mem
          rcases List.mem_cons.mp mem with rfl | m'
          · exact ok
          · exact tail.admitted p m'
        · intro p mem
          rcases List.mem_cons.mp mem with rfl | m'
          · exact yes
          · exact tail.linked p m'
      · exact .inr ⟨y, List.mem_cons_of_mem _ mem, bad⟩
    · exact .inr ⟨x, List.mem_cons_self, o, bs, ok, bad⟩

def fromWire (ys : List Submission) (mask : CrtPoly) : FlowStepSchedule :=
  decodeAggregate (crtSub (crtSumBatch (ys.map Submission.w)) mask)

variable {d : Nat} {scope : List Word}

theorem clear {K : Nat} (hs : KeyBound K s) (hp : KeyBound K pk) (cap : K ≤ 2 ^ 40)
    (hm : m.Shaped) (ne : m.money ≠ m.goods) (most : l.most.toNat ≤ 2 ^ 30)
    {ys : List Submission} {rs : List Witness} (r : Resolved m l a s pk ys rs)
    (count : 2 ≤ ys.length ∧ ys.length ≤ 48)
    {flood : Fin 256 → Int} (hf : IntNormLe (2048 * 2 ^ 64) flood)
    {mask : CrtPoly}
    (shares : mask = crtAdd (keyMask (flowHat s) (crtVecSumBatch (ys.map Submission.u))) (encodeIntPoly flood))
    {c : Clear} {i : Fin 128} (tick : c.tick.toNat = i.val) (price : Priced l c)
    {quote : Clear → Nat → Nat → Option Nat}
    (policy : choose l quote (fromWire ys mask) = some c)
    {Q : Asked} {L M : Notes} (g : Good Q d scope L)
    {xs : List SpendPub} {os : List (SpendOpen d scope)} (ops : Each SpendOpen.Of xs os)
    (bound : xs.map SpendPub.intent = ys.map Submission.cm)
    (qz : ∀ z ∈ os, Q note5Tag z.intent.block)
    (qo : ∀ o ∈ orders rs, Q note5Tag (escrowNote m o).block)
    {t : Act d scope} (ins : t.ins = os.flatMap fun o => [o.in₀, o.in₁])
    (change : t.outs = os.flatMap fun o => [o.keep₀, o.keep₁])
    (hq : t.Hashed Q) (step : L.act t = some M) (old : List Waits) :
    let b := boughtOf (fromWire ys mask) i c.kBuy.toNat
    let u := soldOf (fromWire ys mask) i c.kSell.toNat
    (choose l quote (sumSchedules ((orders rs).map Order.schedule)) = some c ∧
      Issued m c i ((orders rs).zip os) xs t ∧ Good Q d scope M ∧
      cash m M (waiting c (orders rs) ++ old) + b * c.price.toNat = cash m L old + u * c.price.toNat ∧
      stock m M (waiting c (orders rs) ++ old) + u * c.size.toNat = stock m L old + b * c.size.toNat) ∨
      (∃ x ∈ t.ins, Break Q d L.made x) ∨ Collide Q := by
  have sameU : ys.map Submission.u = rs.map (fun p => p.1.u) := by
    rw [← r.submitted, List.map_map]
    exact List.map_congr_left fun p h => (r.same p h).1.symm
  have sameW : ys.map Submission.w = rs.map (fun p => p.1.w) := by
    rw [← r.submitted, List.map_map]
    exact List.map_congr_left fun p h => (r.same p h).2.symm
  have read : fromWire ys mask = opened rs mask := by
    unfold fromWire opened
    rw [sameW]
  have spent : xs.map SpendPub.intent = (orders rs).map (fun o => o.note m) := by
    unfold orders
    rw [bound, ← r.submitted, List.map_map, List.map_map]
    exact List.map_congr_left fun p h => (r.admitted p h).note
  rw [← r.submitted, List.length_map] at count
  rw [sameU] at shares
  rw [read] at policy ⊢
  exact clear_from_entries hs hp cap hm ne most count
    (fun p h => ⟨_, _, _, _, r.admitted p h⟩) r.linked hf shares tick price policy
    g ops spent qz qo ins change hq step old

#assert_std_axioms resolve clear

end PanZk.Zkvm.ShieldedFlowCompact
