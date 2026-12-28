-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Contracts
import Dsig.Tooth

/-! # Refusals and a rebalancer episode

The witness runs the threshold program and the agent state machine. Its
verifier checks a fixed prompt and output. Sound.lean handles the proof
of the actual child verifier separately.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi (brainHost)

set_option autoImplicit false
set_option maxRecDepth 8192

theorem trySpendAssetDeltas_bounds (T : Terms) (a : Asset) :
    ∀ (ds : List (Asset × Nat)) (sp bg sp' bg' : List (Asset × Nat)),
      trySpendAssetDeltas T sp bg ds = some (sp', bg') →
      assocGet sp' a = assocGet sp a + deltaSumAt ds a ∧
      assocGet bg' a + deltaSumAt ds a = assocGet bg a ∧
      min (assocGet bg a) (T.reserveAt a) ≤ assocGet bg' a ∧
      assocGet sp' a ≤ max (assocGet sp a) (T.epochCapAt a)
    := by
    intro ds sp bg sp' bg' h
    obtain ⟨bal, res, spend, cap⟩ := trySpend_meter T a h
    exact ⟨spend, bal, res, cap⟩

/-! ## Refusals -/

/-- Tooth 1: Distinct brain descriptors (`brainDesc₁ ≠ brainDesc₂`) commit to distinct `Mind.dg`
digests unless `H` breaks — a proof from another brain cannot pass `o3 = Mind.dg (.vk (wide brainDesc))`. -/
#tooth tooth_wrong_brain_desc_refused :
    ∀ {H : Comp} {Q : Asked} {d₁ d₂ : Dg}, ¬ Book.Broken H Q → d₁ ≠ d₂ →
      ChainIn H Q Dg.zero [tagD 2 0 0, d₁, Dg.zero] →
      ChainIn H Q Dg.zero [tagD 2 0 0, d₂, Dg.zero] →
      Mind.dg H (.vk (wide d₁)) ≠ Mind.dg H (.vk (wide d₂)) := by
  intro H Q d₁ d₂ nb hne q₁ q₂ heq
  simp only [Mind.dg, nar_wide, hi_wide] at heq
  have h := chain_eq nb q₁ q₂ heq
  exact hne (List.cons.inj (List.cons.inj h).2).1

/-- Tooth 2: A `Mind.vk d` whose high 144 bits `hi d` are nonzero can NEVER open as
`chain [tagD 2 0 0, brainDesc, Dg.zero]` without breaking `H`. -/
#tooth tooth_brain_nonzero_hi_refused :
    ∀ {H : Comp} {Q : Asked} {d : Digest} {brainDesc : Dg}, ¬ Book.Broken H Q → hi d ≠ Dg.zero →
      ChainIn H Q Dg.zero [tagD 2 0 0, nar d, hi d] →
      ChainIn H Q Dg.zero [tagD 2 0 0, brainDesc, Dg.zero] →
      Mind.dg H (.vk d) ≠ chain H [tagD 2 0 0, brainDesc, Dg.zero] := by
  intro H Q d brainDesc nb hne q₁ q₂ heq
  unfold Mind.dg at heq
  have h := chain_eq nb q₁ q₂ heq
  exact hne (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1

/-- Tooth 3: An over-budget native deed (`n > T.epochCap` or `budget - n < T.reserve`) is NEVER
admitted by `Sovereign.outcome`, regardless of what `Mind.vk` outputs. -/
#tooth tooth_over_budget_native_refused :
    ∀ (T : Terms) (p : Prompt Reflex) (to : Key) (n : Nat),
      (p.spent + n > T.epochCap ∨ p.cut.budget - n < T.reserve) →
      (outcome T p ⟨[], [.pay to n]⟩).acts = [] := by
  intro T p to n hbad
  change admitted T (Purse.ofPrompt p) [.pay to n] = []
  rw [admitted]
  split
  · rename_i ok
    rw [(Purse.admits_of_cost_some T _ _ n rfl).1, decide_eq_true_eq] at ok
    simp only [Purse.ofPrompt, SpendOk] at ok
    omega
  · rfl

/-- Tooth 4: An over-budget `PayVec` delta (exceeding an `AssetCap.epochCap`, breaching an
`AssetCap.reserve`, or naming an unconfigured asset) is NEVER admitted by `Sovereign.outcome`,
regardless of what `Mind.vk` outputs. -/
#tooth tooth_over_budget_payvec_refused :
    ∀ (T : Terms) (p : Prompt Reflex) (to : Key) (a : Asset) (n : Nat),
      (assocGet p.cut.assetSpent a + n > T.epochCapAt a ∨ assocGet p.cut.assetBudgets a - n < T.reserveAt a) →
      (outcome T p ⟨[], [.payVec to [(a, n)]]⟩).acts = [] := by
  intro T p to a n hbad
  change admitted T (Purse.ofPrompt p) [.payVec to [(a, n)]] = []
  rw [admitted]
  split
  · rename_i ok
    simp only [Purse.admits, Purse.ofPrompt, Bool.and_eq_true] at ok
    have meter := ok.2
    simp only [trySpendAssetDeltas] at meter
    split at meter
    · rename_i passed
      simp only [Bool.and_eq_true] at passed
      have within := of_decide_eq_true passed.2
      unfold SpendOk at within
      unfold Terms.epochCapAt Terms.reserveAt at hbad
      omega
    · cases meter
  · rfl

/-- Tooth 5: `BrainAbi.inWords` refuses (`= none`) any prompt with `memory.length > 2`, never
silently truncating memory words. -/
#tooth tooth_long_memory_refused :
    ∀ (H : Comp) (me : Dg) (p : Prompt Reflex) (draw : Dg),
      p.memory.length > BrainAbi.maxMemory → BrainAbi.inWords H me p draw = none := by
  intro H me p draw hgt
  unfold BrainAbi.inWords
  exact ite_eq_right (Nat.not_le_of_gt hgt)

/-! ## Paying two assets and lamports -/

namespace Witness

def wMe : Dg := ⟨0xa9e47#64, 1#64, 2#64, 3#64⟩
def wAlice : Key := wide ⟨0xa11ce#64, 4#64, 5#64, 6#64⟩
def wBrainDesc : Dg := ⟨0xb4a14#64, 10#64, 20#64, 30#64⟩
def wDraw : Dg := ⟨0xdead#64, 0xbeef#64, 7#64, 8#64⟩

def wTerms : Terms :=
  { least := 5_000, reserve := 1_000_000, epochCap := 500_000, epochSlots := 100,
    bounty := 10_000, room := 8, words := 8, lapse := 50, delay := 20,
    assetCaps := [⟨7#64, 100, 500⟩, ⟨8#64, 200, 600⟩], soonVks := [], asks := none,
    depth := 4, roots := [wide ⟨77#64, 0#64, 0#64, 0#64⟩] }

def wBeforeCut : Agent Reflex :=
  { mind := .vk (wide wBrainDesc)
    memory := [0, 0]
    episode := 0
    inbox := [⟨wAlice, [1, 187_420_000, 100_000], 5_000⟩]
    cut := none
    treasury := 2_000_000
    epoch := 0
    spent := 0
    wakeAt := none
    dues := []
    next := none
    assetVaults := [⟨7#64, 1_000, 0⟩, ⟨8#64, 1_200, 0⟩]
    assetDues := [] }

def wCut : Cut :=
  { slot := 3, letters := [⟨wAlice, [1, 187_420_000, 100_000], 5_000⟩], woke := false,
    reward := 5_000, budget := 2_000_000, places := 8,
    assetSpent := [(7#64, 0), (8#64, 0)], assetBudgets := [(7#64, 1_000), (8#64, 1_200)],
    assetPlaces := 8 }

def wAfterCut : Agent Reflex := { wBeforeCut with inbox := [], cut := some wCut }

/-- All eighteen words of the above-threshold case. Keep the evaluation
of the well-founded RVSDG interpreter separate from the kernel reduction
of the two state transitions. -/
def wOut : List Word :=
  [2, 1, 187_420_000, 1, 0xa11ce, 4, 5, 6, 100_000, 0xa11ce, 4, 5, 6, 2, 7, 250, 8, 400]

#guard BrainAbi.regionThinks Kat.H wMe (BrainAbi.Rebalancer.region BrainAbi.Rebalancer.defaultCfg)
    (wAfterCut.asks wCut) wDraw == some wOut

def wVerify : Digest → Prompt Reflex → Digest → Shown → Bool :=
  fun d pr _ x => decide (d = wide wBrainDesc ∧ pr.episode = 0 ∧ pr.mind = wAfterCut.mind ∧
    pr.memory = wAfterCut.memory ∧ pr.spent = 0 ∧ pr.cut = wCut ∧ x.words = wOut)

def wHost : Host Reflex :=
  brainHost Kat.H wTerms (wide wMe) (fun slot => if slot = 4 then some (wide wDraw) else none) wVerify

def wAfterCrank : Agent Reflex :=
  { wAfterCut with
    memory := [1, 187_420_000]
    episode := 1
    cut := none
    treasury := 1_900_000
    spent := 100_000
    dues := [⟨wAlice, 100_000, .here, 53⟩]
    assetVaults := [⟨7#64, 750, 250⟩, ⟨8#64, 800, 400⟩]
    assetDues := [⟨wAlice, [(7#64, 250)], 53⟩, ⟨wAlice, [(8#64, 400)], 53⟩] }

set_option maxHeartbeats 4000000 in
/-- The rebalancer pays one native and two asset dues in the same crank. -/
theorem rebalancer_two_asset_step_ok :
    step wHost wTerms 3 wBeforeCut .cut = some wAfterCut ∧
    step wHost wTerms 5 wAfterCut (.crank (some ⟨wOut, []⟩)) = some wAfterCrank ∧
    Good wTerms wAfterCrank ∧
    GoodAssets wTerms wAfterCrank ∧
    min wBeforeCut.treasury wTerms.reserve ≤ wAfterCrank.treasury ∧
    wAfterCrank.spent ≤ wTerms.epochCap := by
  have hcut : step wHost wTerms 3 wBeforeCut .cut = some wAfterCut := by decide +kernel
  have hcrank : step wHost wTerms 5 wAfterCut (.crank (some ⟨wOut, []⟩)) = some wAfterCrank := by decide +kernel
  have hg0 : Good wTerms wBeforeCut :=
    ⟨by decide, by decide, by decide, fun _ h => (nomatch h), fun _ h => (nomatch h), List.nodup_nil⟩
  have hg1 : Good wTerms wAfterCut := step_good hg0 hcut
  have hg2 : Good wTerms wAfterCrank := step_good hg1 hcrank
  have hrun : Run wHost wTerms wBeforeCut wAfterCrank := .cons hcut (.cons hcrank (.nil _))
  exact ⟨hcut, hcrank, hg2, ⟨by decide, fun _ h => (nomatch h)⟩,
    reserve_never_touched hrun hg0, (epoch_cap hg1 hcrank).1⟩

end Witness

#assert_std_axioms trySpendAssetDeltas_bounds
  tooth_wrong_brain_desc_refused tooth_brain_nonzero_hi_refused
  tooth_over_budget_native_refused tooth_over_budget_payvec_refused tooth_long_memory_refused
  Witness.rebalancer_two_asset_step_ok

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
