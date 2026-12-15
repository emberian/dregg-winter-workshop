-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Reserve
import Dreggference.RowService.Exit
import Dreggference.RowService.Footprint
import Dreggference.RowService.Settlement
import Dreggference.RowService.Handoff
import Dreggference.RowService.Underwriting
import Dreggference.RowService.Rotation
import Dreggference.RowService.Fairness
import Dreggference.RowService.Simulation
import Dreggference.RowService.Environment
import Dreggference.RowService.Portfolio
import Dreggference.RowService.Quotes
import Dreggference.RowService.Liveness

/-!
# A Solana proof service

The current mechanism is a bounded line of rent, a separate writer bond and
a reusable public fee address. The selector is an offline wallet policy.
Interval credits and their separate underwriting are a proposed alternative
to paying the whole residual to the distribution signer.
-/
namespace Dreggference.RowService
set_option autoImplicit false

/-- For a winning bid, the closer's cash is covered on any successful
distribution with at least the quoted balance. The exposure to *losing*
a race is priced separately in the selection predicate. -/
theorem chosen_split {r : Quotes.Request} {q : Quotes.Offer} {book : List Quotes.Offer}
    (chosen : Quotes.choose r book = some q) {t : Nat}
    (funded : q.total ≤ t) (fits : t < 2^64) :
    ∃ x, Fees.feeShares t q.capitalBps q.uploadBps = some x ∧
      q.capitalShare ≤ x.capital ∧ q.uploadShare ≤ x.upload ∧ r.finish ≤ x.closer ∧
      x.capital + x.upload + x.closer = t := by
  have pos := (Quotes.choose_budget chosen).1
  have rates := (Quotes.choose_spec chosen).2.1.2.2.1
  have h : Fees.feeShares t q.capitalBps q.uploadBps = some (Fees.split t q.capitalBps q.uploadBps) := Fees.accepted_iff.mpr
    ⟨by omega, fits, rates, rfl⟩
  obtain ⟨a,b,c⟩ := Fees.dust_bound rates funded
  have hc := Quotes.win_covers_finish chosen
  simp only [Fees.split, Fees.part_eq] at a b c
  refine ⟨_,h,?_,?_,?_,(Fees.conserves h).1⟩
  · simpa only [Fees.split, Fees.part_eq, Quotes.Offer.capitalShare] using a
  · simpa only [Fees.split, Fees.part_eq, Quotes.Offer.uploadShare] using b
  simp only [Fees.split, Fees.part_eq]
  unfold Quotes.Offer.closerShare Quotes.Offer.uploadShare Quotes.Offer.capitalShare at hc
  omega

/-- The selected offer's resource and slot checks imply that the reserve
    draw fits, including dust, and every bounded schedule of the projected
    packets lands before expiry. A live root and successful operations are
    still required. -/
theorem chosen_plan {r : Quotes.Request} {q : Quotes.Offer} {book : List Quotes.Offer}
    (chosen : Quotes.choose r book = some q) (prefund floor n cap : Nat)
    (budget : (n+1)*cap ≤ r.minSlots) :
    Reserve.advance q.reserve r.rent prefund floor ≤ q.reserve ∧
    ∀ gaps : List Nat, gaps.length = n+1 → Liveness.Bounded gaps cap →
      Liveness.run q.deadline r.now (.openStage n) gaps = .settled := by
  obtain ⟨_,_,live,fits⟩ := Quotes.choose_budget chosen
  refine ⟨(Reserve.advance_bounds (idle := q.reserve) (rent := r.rent)
      (prefund := prefund) (floor := floor) (by omega)).1, ?_⟩
  apply (Liveness.admit_iff ..).mp
  simp only [Liveness.admit, decide_eq_true_eq]
  omega

/-- Replacing a final-signer reward with the proposed progress curve
    fits the demo split, even after an unsolicited pot credit. There
    must be one source of payment, with prior draws deducted on close. -/
theorem funded_handoff {t : Nat} (funded : 3500000 ≤ t)
    {x : Fees.Shares} (split : Fees.feeShares t 200 600 = some x)
    (auth : Handoff.Receipt → Bool) (rs : List Handoff.Receipt)
    (requests : Nat → List Nat) (actors : List Nat) (unique : actors.Nodup)
    (authentic : ∀ i n, n ∈ requests i →
      n ≤ (Handoff.run auth Handoff.protocolCurve 29 Handoff.empty rs).earned i) :
    (actors.map fun i => Handoff.redeemed 0 (requests i)).sum ≤ x.closer := by
  apply Nat.le_trans (Handoff.total_redemption_cap auth rs requests actors unique authentic)
  have he := (Fees.accepted_iff.mp split).2.2.2
  subst x
  have h := Fees.rounding (t := t) (a := 200) (b := 600) (by decide)
  change (Fees.split t 200 600).closer * 10000 = t * 9200 + (t*200)%10000 + (t*600)%10000 at h
  omega

/-- A different quote can satisfy the present closer participation rule
    yet still be too small to fund the replacement curve. -/
theorem curve_requires_readmission :
    let lowRisk := {Quotes.ordinary with races := 0, expiries := 0}
    Quotes.choose lowRisk [Quotes.discount] = some Quotes.discount ∧
    Quotes.discount.closerShare < Handoff.protocolCurve 29 := by decide

/-- Settlement fixture with the original, reusable fee address. -/
def exampleRoute : Settlement.Route := ⟨10,11,200,600⟩
def exampleSpend : Settlement.Spend := ⟨7,8,3500000,exampleRoute,500,true⟩

theorem signed_fixture :
    let s : Settlement.State := { backing := 100000000 }
    Settlement.commit exampleRoute s [.spend 499 exampleSpend, .split exampleRoute 12] =
      { backing := 96500000, used := [7,8], capital := 70000, upload := 210000,
        completion := 3220000, lastSigner := some 12 } ∧
    Settlement.commit exampleRoute s [.spend 500 exampleSpend, .split exampleRoute 12] = s ∧
    Settlement.commit exampleRoute s [.spend 499 exampleSpend, .split {exampleRoute with writer := 13} 12] = s := by
  decide

/-- A joined spend and split, projected onto both the leased line and
    the fixed route. The lease account and public statement are assumed
    to have been authenticated together. Other active leases stay live.
    A failed instruction reverts both projections. -/
def joined (route supplied : Settlement.Route) (signer : Nat)
    (p : Settlement.Spend) (s : Settlement.State) (line : Reserve.State)
    (stage : Reserve.Lease) (rest : List Reserve.Lease) :
    Settlement.State × Reserve.State :=
  match Settlement.execute route s [.spend line.slot p, .split supplied signer] with
  | none => (s,line)
  | some t => (t, {line with active := rest, idle := line.idle + stage.drawn + stage.gift
                             returnedBonds := line.returnedBonds + Reserve.bond})

theorem joined_effect {r q : Settlement.Route} {k : Nat} {p : Settlement.Spend}
    {s : Settlement.State} {l : Reserve.State} {stage : Reserve.Lease}
    {before after : List Reserve.Lease}
    (accounted : Reserve.Accounted l)
    (present : l.active = before ++ stage :: after) :
    let result := joined r q k p s l stage (before ++ after)
    result = (s,l) ∨
      (Reserve.Accounted result.2 ∧ Settlement.Preserved s result.1 ∧
       result.1.pot = 0 ∧ result.1.backing + p.amount = s.backing ∧
       result.2.idle = l.idle + stage.drawn + stage.gift ∧
       result.2.returnedBonds = l.returnedBonds + Reserve.bond ∧
       result.1.lastSigner = some k ∧ q = r ∧ l.slot < p.deadline) := by
  dsimp only [joined]
  cases h : Settlement.execute r s [.spend l.slot p, .split q k] with
  | none => exact .inl rfl
  | some t =>
    have paid := Settlement.paid h
    have route : q = r := by
      by_cases same : q = r
      · exact same
      · cases e : Settlement.debit r l.slot p s <;>
          simp [Settlement.execute, Settlement.applyCall, e, Settlement.distribute, same] at h
    have live : l.slot < p.deadline := by
      by_cases e : l.slot < p.deadline
      · exact e
      · simp [Settlement.execute, Settlement.applyCall, Settlement.debit, e] at h
    have step := Reserve.Step.settle (line := ⟨r.sponsor, r.writer, p.deadline⟩)
      l before after stage present live
    exact .inr ⟨step.preserves accounted, Settlement.execute_effect h, paid.2.1,
      paid.1, rfl, rfl, paid.2.2.1, route, live⟩

end Dreggference.RowService
