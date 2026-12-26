-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import PanZk.Zkvm.ScoringDealerRun
import PanZk.Zkvm.FinancialNonGriefdomCapstone

/-!
# A run of one dealer proof

The fixture of `FinancialNonGriefdomCapstone` (`dealerPub`, `dealerWit`: a fill of cash in 1515 with fee 15) is a proof under the market key too: its nine payoff
words are the three legs at the three knots of a market of degree one. So `ScoringDealerRun.Runs` has a run that is not empty, and what `run_keeps_the_floor` says is
said of it.
-/

namespace PanZk.Zkvm.ScoringDealer

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open PanZk.Zkvm.MosaicVkRegistry (checkBaseSat checkBaseSat_eq_true_iff)
open PanZk.Zkvm.FinancialNonGriefdom (dealerPub dealerWit dealer_book_checks)

set_option autoImplicit false

/-- Three legs over the knots 0, 1 and 2, each leg all of one knot. -/
def fixtureMarket : DealerMarket := ⟨⟨1, [0, 0, 1, 2, 2], [1, 1, 1]⟩, 0, 1, 2⟩

theorem dealerPayoffWords_eq : dealerPayoffWords = [31, 32, 33, 34, 35, 36, 37, 38, 39] := by
  have layout := marketScoringDealerCircuit_layout
  have both : scoringDealerCircuit.base.pubIoWords ++ dealerPayoffWords = List.range 15 ++ [31, 32, 33, 34, 35, 36, 37, 38, 39] := layout.2.1
  exact (List.append_inj both (by rw [layout.1]; rfl)).2

theorem fixture_rows_checked : fixtureMarket.check ([31, 32, 33, 34, 35, 36, 37, 38, 39].map dealerWit) = true := by
  kernel_decide

/-- The fixture, as a proof under the market key against `fixtureMarket`. -/
def fixtureShown : Shown fixtureMarket where
  pub := dealerPub
  rows := dealerPayoffWords.map dealerWit
  wit := dealerWit
  len := rfl
  sat := (marketScoringDealerCircuit_sat_iff (by rw [marketScoringDealerCircuit_layout.1]; rfl)).2
    ⟨⟨(checkBaseSat_eq_true_iff _ _ _).1 dealer_book_checks, fun b hb => by cases hb⟩, rfl⟩
  checked := by rw [dealerPayoffWords_eq]; exact fixture_rows_checked

/-- **There is a run that is not empty**: the fixture's proof, from its first commitment to its second. -/
#tooth a_run_there_is : Runs fixtureMarket (dealerPub.take 4) [fixtureShown] ((dealerPub.drop 4).take 4) :=
  .step fixtureShown (.refl _)

/-- **The fixture's cash is in the statement**: whoever knows the book of the fixture's first commitment has, at its second, a book with 1515 more cash (the fixture pays
nothing out), or two books of one of the two commitments. -/
#tooth fixture_takes_its_cash : ∀ B : Book, B.commit = dealerPub.take 4 →
    (∃ e ∈ passed (dealerPub.take 4) [fixtureShown], Forked e) ∨
      ∃ A : Book, A.commit = (dealerPub.drop 4).take 4 ∧ A.cash.toNat = B.cash.toNat + 1515 := by
  intro B opens
  obtain ⟨B', A, s⟩ := fixtureShown.step
  by_cases same : B' = B
  · subst same
    refine .inr ⟨A, s.after.symm, ?_⟩
    have flow := s.flow
    have cashIn : (fixtureShown.pub.getD 13 0#64).toNat = 1515 := by decide
    have cashOut : (fixtureShown.pub.getD 12 0#64).toNat = 0 := by decide
    omega
  · exact .inl ⟨_, List.mem_cons_self, B', B, same, s.before.symm, opens⟩

#assert_std_axioms dealerPayoffWords_eq fixture_rows_checked a_run_there_is fixture_takes_its_cash

end PanZk.Zkvm.ScoringDealer
