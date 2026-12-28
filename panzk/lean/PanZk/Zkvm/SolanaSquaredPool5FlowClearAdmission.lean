-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearSound
import PanZk.Zkvm.ShieldedFlowAggregate

/-!
# Order-by-order spend evidence for the charged clearing

Use the same public spends, in the same order, for the admission checker
and the spend circuits. Each spend has its own expiry and ciphertext
digest. The epoch and current sequence still need to come from custody.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowKeeperSettle (Market)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.NoteLedger
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFlowFrozenExit
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Zkvm.ShieldedFlowOpening (orders)
open PanZk.Zkvm.ShieldedFlowCompact (Submission fromWire Resolved)
open PanZk.Zkvm.ShieldedFlowAggregate (orderBinding orderBinding_length)

set_option autoImplicit false

/-- Scope, venue and the per-order digest enter the public statement of the spend.
Both the log sequence in the aggregate and the ledger slot here must be checked. -/
structure Spent (d : Nat) (scope venue : List Word) (slot : Nat) (x : SpendPub)
    (digest : List Word) : Prop where
  shaped : x.Shaped
  current : slot ≤ x.untilSlot
  fits : x.untilSlot < 2^64
  sat : ∃ w, (Pool5Spend.pool5SpendCircuit d).Sat
    (x.words scope (orderBinding scope venue x.untilSlot digest)) w

variable {d slot : Nat} {scope venue : List Word} {xs : List SpendPub}
  {digests : List (List Word)}

/-- Check every row on its own witness. No zip truncation. -/
def checkSpends (d : Nat) (scope venue : List Word) (slot : Nat) :
    List SpendPub → List (List Word) → List (Nat → Word) → Bool
  | [], [], [] => true
  | x :: xs, di :: ds, w :: ws =>
      decide (x.anchor.length = 4 ∧ x.nf₀.length = 4 ∧ x.nf₁.length = 4 ∧
        x.intent.length = 4 ∧ x.keep₀.length = 4 ∧ x.keep₁.length = 4 ∧
        slot ≤ x.untilSlot ∧ x.untilSlot < 2^64) &&
      MosaicVkRegistry.checkBaseSat (Pool5Spend.pool5SpendCircuit d)
        (x.words scope (orderBinding scope venue x.untilSlot di)) w &&
      checkSpends d scope venue slot xs ds ws
  | _, _, _ => false

theorem spent_of_check : ∀ {xs : List SpendPub} {ds : List (List Word)} {ws : List (Nat → Word)},
    checkSpends d scope venue slot xs ds ws = true → Each (Spent d scope venue slot) xs ds
  | [], [], [], _ => .nil
  | x :: xs, di :: ds, w :: ws, h => by
    simp only [checkSpends, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, h0, h1, hi, hc, hf, now, fits⟩, ok⟩, rest⟩ := h
    exact .cons ⟨⟨ha, h0, h1, hi, hc, hf⟩, now, fits,
      ⟨w, (MosaicVkRegistry.checkBaseSat_eq_true_iff _ _ _).mp ok⟩⟩ (spent_of_check rest)
  | [], [], _ :: _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h

theorem spend_openings (hd : 2 * d < 64) (hs : scope.length = 4)
    (h : Each (Spent d scope venue slot) xs digests) :
    ∃ os : List (SpendOpen d scope), Each SpendOpen.Of xs os ∧
      ∀ x ∈ xs, slot ≤ x.untilSlot ∧ x.untilSlot < 2^64 := by
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons p _ ih =>
    obtain ⟨_, hw⟩ := p.sat
    obtain ⟨o, ho⟩ := spend_opens hd p.shaped hs (orderBinding_length _ _ _ _) hw
    obtain ⟨os, ops, valid⟩ := ih
    exact ⟨o :: os, .cons ho ops, List.forall_mem_cons.mpr ⟨⟨p.current, p.fits⟩, valid⟩⟩

private theorem change_hashes {Q : Asked} {os : List (SpendOpen d scope)}
    (ops : Each SpendOpen.Of xs os) (h : ∀ o ∈ os, o.Hashed Q) : (changes os).Hashed Q := by
  induction ops with
  | nil => constructor <;> simp [changes]
  | @cons x o xs os op _ ih =>
    have head := h o List.mem_cons_self
    have tail := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    constructor
    · intro i hi
      simp only [changes, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hi
      rcases hi with rfl | rfl | h'
      · exact head.in₀
      · exact head.in₁
      · exact tail.ins _ h'
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h'
      · exact ⟨op.shaped.2.1, head.keep₀⟩
      · exact tail.outs _ h'

private theorem output_names {os : List (SpendOpen d scope)} (ops : Each SpendOpen.Of xs os) :
    os.map (fun o => o.intent.cm) = xs.map SpendPub.intent ∧
    os.map (fun o => o.keep₁.cm) = xs.map SpendPub.keep₁ := by
  induction ops with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    simp only [List.map_cons, h.cms.1, h.cms.2.2, ih.1, ih.2, and_true]

/-- The checkers produce both kinds of openings. The account is covered
for *every* matching pair. Thus nobody may choose other openings for the
purpose of exhibiting a collision. -/
def Clearance (m : Market) (l : Ladder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (ys : List Submission) (mask : CrtPoly) (xs : List SpendPub) (d : Nat) (scope : List Word)
    (slot : Nat) (old : List Waits) (reserve : Nat × Nat) (r : Result) : Prop :=
  (∃ rs, Resolved m l a s pk ys rs ∧
    fromWire ys mask = sumSchedules ((orders rs).map FlowKeeperSettle.Order.schedule)) ∧
  (∃ os : List (SpendOpen d scope), Each SpendOpen.Of xs os) ∧
  (∀ x ∈ xs, slot ≤ x.untilSlot ∧ x.untilSlot < 2^64) ∧
  (∀ rs (os : List (SpendOpen d scope)), Resolved m l a s pk ys rs → Each SpendOpen.Of xs os →
    os.map (fun o => o.intent.cm) = rs.map (fun p => p.2.cm) ∧
    os.map (fun o => o.keep₁.cm) = rs.map (fun p => p.2.fee)) ∧
  ∀ rs (os : List (SpendOpen d scope)),
    Resolved m l a s pk ys rs →
    fromWire ys mask = sumSchedules ((orders rs).map FlowKeeperSettle.Order.schedule) →
    Each SpendOpen.Of xs os →
    ∀ {L M : Notes} {Q : Asked}, Good Q d scope L → (∀ o ∈ os, o.Hashed Q) →
      L.act (changes os) = some M →
      (Good Q d scope M ∧ Backed m L M old reserve (orders rs) r ∧
        FlowReserve.charge (orders rs) = ((orders rs).map FlowReserve.feeOf).sum) ∨
      Clash m (orders rs) os ∨ ∃ x ∈ (changes os).ins, Break Q d L.made x

/-- A checked aggregate and ordered pool spend traces produce openings,
not a claimed balance or a quorum-supplied schedule. The state transition
checks freshness, window membership and anchor links in the notes model. -/
theorem clear_from_proofs {m : Market} {l : Ladder} {a : Fin flowRank → CrtVecFlow}
    {s pk : FlowCoeffs} {seq : Nat} {ys : List Submission} {mask : CrtPoly}
    {e : ShieldedFlowAggregate.Evidence} {r : Result} {idx : Nat} {paid : Option Nat} {old : List Waits}
    {reserve : Nat × Nat}
    (hd : 2 * d < 64) (hs : scope.length = 4)
    (input : ShieldedFlowAggregate.Checked m l a s pk scope seq xs digests ys mask e)
    (spends : Each (Spent d scope m.venue slot) xs digests)
    (run : settle l (fromWire ys mask) xs (table m old) reserve idx paid = some r) :
    ShieldedFlowAggregate.Failure m l a s pk ys e ∨
    Clearance m l a s pk ys mask xs d scope slot old reserve r := by
  rcases ShieldedFlowAggregate.aggregate input with found | bad
  · obtain ⟨os, ops, live⟩ := spend_openings hd hs spends
    refine .inr ⟨found, ⟨os, ops⟩, live, ?_, ?_⟩
    · intro rs zs resolved aligned
      obtain ⟨escrow, fee⟩ := output_names aligned
      rw [escrow, fee, input.intent, input.fee, ← resolved.submitted, List.map_map, List.map_map]
      exact ⟨rfl, rfl⟩
    intro rs zs resolved opening aligned _ _ _ good hq step
    exact settle_backed input.market resolved opening input.intent input.fee aligned good
      (change_hashes aligned hq) step run
  · exact .inl bad

/-- Consume the two checkers directly. The installed epoch replaces any
epoch field supplied in evidence. The authority for this input is the
pre-state, which still has to be opened by the custody span. -/
theorem clear_checked {m : Market} {l : Ladder} {s pk : FlowCoeffs} {seq : Nat}
    {e : ShieldedFlowAggregate.Evidence} {r : Result} {idx : Nat} {paid : Option Nat} {old : List Waits}
    {reserve : Nat × Nat} {ws : List (Nat → Word)}
    (epoch : ShieldedFlowAggregate.Epoch) (hd : 2 * d < 64)
    (pass : ShieldedFlowAggregate.check m l s pk scope seq {e with epoch} = true)
    (rows : checkSpends d scope m.venue slot (e.selected.map ShieldedFlowAggregate.Entry.spend)
      (e.selected.map (ShieldedFlowAggregate.Entry.digest m.venue)) ws = true)
    (run : settle l (fromWire (({e with epoch} : ShieldedFlowAggregate.Evidence).submitted m l) e.mask)
      (e.selected.map ShieldedFlowAggregate.Entry.spend) (table m old) reserve idx paid = some r) :
    let ys := ({e with epoch} : ShieldedFlowAggregate.Evidence).submitted m l
    ShieldedFlowAggregate.Failure m l epoch.matrix s pk ys {e with epoch} ∨
    Clearance m l epoch.matrix s pk ys e.mask (e.selected.map ShieldedFlowAggregate.Entry.spend)
      d scope slot old reserve r := by
  have input := ShieldedFlowAggregate.checked_of_check pass
  have len : scope.length = 4 := by
    rw [← input.account]
    exact (of_decide_eq_true input.shape).1
  exact clear_from_proofs hd len input (spent_of_check rows) run

#assert_std_axioms spent_of_check spend_openings clear_from_proofs clear_checked

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
