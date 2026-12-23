-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Theorem2

/-!
# Our rules beside the paper's

Section 7 of Ouroboros Samasika (Bonneau, Meckler, Rao, Shapiro, ePrint 2020/352), rule by rule. Where ours differs,
the line names the theorem that says what ours does.

| The paper | Ours | |
|---|---|---|
| `maxvalid-sc`, short range: the longer chain; the local one on a tie | `betterChain`: length, then last VRF output, then hash | Differs on ties only (`better_of_paperBetter`, `tie_of_better`). Ours does not depend on the order chains arrive in (`canonicalTip_congr`); the analysis gives ties to the other side either way (`Tree.Viable`). |
| long range: the chain with strictly higher `getMinDen`; the local one otherwise | higher density, then as in the short range | Differs on ties only (the same two theorems). Where the theorem applies the densities differ (`long_range_density`). |
| `getMinDen`: the minimum stored in the chain's last block | `densityAt`: that minimum as of the reader's clock | The stored minimum never rises along a chain, so a party away for a while would keep its old tip (`tooth_stored_density_holds_an_old_tip`). At one clock the density is a number of the chain alone (`betterChain_trans_long`), and a chain loses to its own extension (`extension_wins`). |
| `isShortRange` (Fig. 8): the two tips' `prevLock` equal | `shortRange`: the lock checkpoint of the epoch before the reader's, as each tip's chain has it | As printed, a tip and its own extension into the next epoch have different `prevLock`, and the extension is never denser: `tooth_printed_range_holds_a_party`. Ours follows section 7.7's words. |
| the lock checkpoint: the last block of the first two thirds of an epoch | the same (`anchorAt_eq`) | Mina's code has that block's parent: `tooth_parent_as_lock`. With the paper's, one checkpoint is one seed (`short_range_one_seed`). |
| the `ν`-shifting `ω`-window, `shiftWindow`, `isWindowStop` | ten sub-windows and the current one; `advance`, `projectedMin` | Fig. 13 shifts only at a block on a window stop, and its new minimum is misprinted. Ours is the fewest blocks of any completed window (`minWindowDensity_eq_historical_min`), which is what the text describes. |
| `ω = (1 + ε_s) s_CG`, `ν = ε_s s_CG` | `ε_s = 1/9` | `Theorem2Premises` in `Parameters`. |
| `minDen` begins at `ω`; `getMinDen` of the genesis block is 0 | begins full; no window before `graceSubWindows` is measured | Deliberate, as in Mina: the first windows hold slots before the genesis block. A fork that early is drawn as the run is to its epoch's end, and is measured by the first measured window: the hypothesis `inside` of `long_range_density` with `lim` there. |
| Lemma 5's window: the first that begins after `sl_fork + s_CG + Δ` | any measured window that begins after a pivot past the fork | `long_range_density`. Until then producers on the rules may be on both sides (`Tree.fork_off_rules`). |
| `IsValidChain` | a proof of each block (`SamasikaBook.OneBlock`), spans of them | The slot was won against the seed and stake of its epoch, the header is `step` of its parent's, the parent is named. The reader's clock refuses later blocks (`candidates`). |
| a slot is won when `y < T = 2^ℓ φ_f(α)` | `wins`, `thresholdValue` | The same function in integers (`miss_accuracy`); splitting a stake gains nothing (`split_list_never_gains`). |
| two VRF values, one tested and one for the seed | one output: its first word is tested, all of it goes into the seed | Deliberate, as in Mina. The test reads the first word only (`wins_first_word`), so among the outputs that win the other three words are free. |
| the seed of an epoch: from the first two thirds of the one before | `nextSeedEta`, gathered before `seedCutoff` | The same (`seed_of_start`, `next_epoch_seed_fixed`). |
| the stake of an epoch: as at the last slot of the one two before | the table an epoch's first block takes in, drawn with in the next epoch | The same lag. The table is L1's (`Slashing.table_at_start`), so a fork does not choose it. |
| "for `R/3` slots after a fork the distributions are unskewed" | `Parameters.fork_draws_alike` | The same. |
| registration of a VRF key and a key-evolving signature key | a VRF key beside the stake in L1's table; `ForwardSecure` | The key schedule is another file's. |
| `f` | `1/40` | The paper's testnet had `1/2`, outside its own theorem (`Parameters.half_never`). |
| Theorem 2 | `Run.theorem2`; at `ssqParams`, `Run.theorem2_ssq` for `betterChain` and `Run.theorem2_ssq_shown` for `betterWith`; the odds of its counts in `MarginOdds` | See `Theorem2`. |
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- The paper's `maxvalid-sc` on two tips (its Figure 7), with the densities taken at the reader's clock: the candidate
replaces the local chain only when it is strictly longer in the short range, strictly denser in the long. -/
def paperBetter (p : Params) (now : Nat) (cand loc : Tip) : Bool :=
  if shortRange p now cand loc then decide (loc.summary.chainLength < cand.summary.chainLength)
  else decide (densityAt p loc.summary now < densityAt p cand.summary now)

/-- **What the paper's rule takes, ours takes.** -/
theorem better_of_paperBetter {p : Params} {now : Nat} {a b : Tip} (h : paperBetter p now a b = true) :
    betterChain p now a b = true := by
  unfold paperBetter at h
  cases s : shortRange p now a b with
  | true =>
    rw [s] at h
    exact (better_short s).mpr (tieRank_of_longer (of_decide_eq_true h))
  | false =>
    rw [s] at h
    exact (better_long s).mpr (.inl (of_decide_eq_true h))

/-- **Ours takes more only on a tie**: of lengths in the short range, of densities in the long. -/
theorem tie_of_better {p : Params} {now : Nat} {a b : Tip} (h : betterChain p now a b = true)
    (no : paperBetter p now a b = false) :
    (shortRange p now a b = true → a.summary.chainLength = b.summary.chainLength) ∧
      (shortRange p now a b = false → densityAt p a.summary now = densityAt p b.summary now) := by
  unfold paperBetter at no
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [s] at no
    have n1 : ¬ b.summary.chainLength < a.summary.chainLength := of_decide_eq_false no
    have n2 : ¬ a.summary.chainLength < b.summary.chainLength := fun lt => by
      have := tieRank_of_longer lt
      have := (better_short s).mp h
      omega
    omega
  · rw [s] at no
    have n1 : ¬ densityAt p b.summary now < densityAt p a.summary now := of_decide_eq_false no
    have d := (better_long s).mp h
    unfold Denser at d
    omega

/-- **The test of a slot reads the output's first word only.** -/
theorem wins_first_word {out out' : Dg} (h : out.a = out'.a) (stake total : Nat) :
    wins out stake total = wins out' stake total := by
  unfold wins; rw [h]

/-- **Figure 8 as printed.** Epochs of 60 slots. A chain has a block at slot 10, and its extension one more at slot
61. The `prevLock` of the two tips differ, so the printed `isShortRange` sends them to the long-range rule, by which
the extension is taken only if its minimum density is strictly higher, and it is not higher: a party would keep the
shorter chain. By our rule the two are short-range for a reader at slot 61 and the extension is better. -/
#tooth tooth_printed_range_holds_a_party :
    let d (n : Nat) : Dg := ⟨BitVec.ofNat 64 n, 0#64, 0#64, 0#64⟩
    let mix : Dg → Dg → Dg := fun x y => ⟨x.a * 1000003#64 + y.a + 1#64, x.b, x.c, x.d⟩
    let g := genesis toyParams (d 1) (d 0) (d 7)
    let loc : Tip := ⟨replay toyParams mix g [⟨10, d 3, d 7, d 0⟩], d 8⟩
    let ext : Tip := ⟨replay toyParams mix g [⟨10, d 3, d 7, d 0⟩, ⟨61, d 4, d 8, d 0⟩], d 9⟩
    loc.summary.stakingLock ≠ ext.summary.stakingLock ∧
      ext.summary.minWindowDensity ≤ loc.summary.minWindowDensity ∧
      shortRange toyParams 61 ext loc = true ∧ betterChain toyParams 61 ext loc = true := by decide +kernel

#assert_std_axioms better_of_paperBetter tie_of_better wins_first_word tooth_printed_range_holds_a_party

end PanZk.Zkvm.Samasika
