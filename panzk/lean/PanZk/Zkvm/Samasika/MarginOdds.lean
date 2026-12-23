-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.SlotOdds

/-!
# How likely the margins are

`ConsensusSound` proves persistence and the long-range rule from two comparisons between counts of slots won,
`ShortRangeMargin` and `LongRangeMargin`. Here: of the draws of `SlotOdds` (every key's first word at every slot,
uniform and independent), the fraction on which a margin fails. A bound `num / den` on that fraction is stated as
`failures draws P * den ≤ num * draws.length`.

The inputs are the odds of one slot (`SlotOdds`, from the stake table by `Share.odds`), a Chernoff parameter `E / Y`
and, for the isolated honest slots, a certificate `Cert` for the recurrence of `DrawCount`. `MarginNumbers` supplies
them for the stake fractions and delays of interest and evaluates the bounds.

* `race_fails_le`: the slots won off the rules in one window against the isolated honest slots in another. The bound
  falls geometrically in the lengths of the windows, by the factor `L · R / (DP · E · DA · Y)` a slot of both.
* `short_margin_fails_le`: that race for one fork point `t₀` and one reader's slot `now`.
* `short_margins_fail_le`: every fork point before slot `b` and every reader's slot from `b + k` up to any horizon,
  at once; `persistence_but_rarely` is `short_range_persistence` with that in place of its margin.
* `honest_window_fails_le`, `off_window_fails_le`: one window of slots, for the long-range rule.
* `long_margins_fail_le`: every fork and every reader's slot up to sub-window `S`, at once. The count of windows is
  in the bound, `S + 1 - windowLen - graceSubWindows` of them: the floor is asked of every window since the grace
  period, so no bound holds for an unbounded stretch. `long_range_rule_but_rarely` is
  `margin_beats_long_range_fork` with that in place of its margin.
* `failures_among_seeds`: a party that chooses among `g` seeds, knowing everything, multiplies a bound by `g`.

## What is lost, and what is not modelled

* Isolated slots are counted exactly, by their recurrence, not in blocks of `delay` slots. What is lost is in the
  margin itself (every slot won off the rules is counted against the honest chain, whatever is done with it), in
  reading each window from state 0 (as if an honest slot had just been won before it), and in the union bounds.
* **The window floor is for a stretch of time.** `long_margins_fail_le` holds for the measured windows up to `S`,
  whatever is decided for the time after an outage: a rule that forgets windows before a checkpoint is `Params` with
  `graceSubWindows` at that checkpoint, and the count of windows in the bound then starts there.
* **Seeds.** A draw is for fixed seeds. The seed of an epoch is frozen at the cutoff of the one before
  (`next_epoch_seed_fixed`); a party off the rules that can still bring about one of `g` seeds chooses among `g`
  draws, each uniform, and `failures_among_seeds` charges the factor `g` with no assumption on how it chooses. Every
  whole draw it can bring about has to be one of the `g`, a key registered after its outputs were seen included. How
  large `g` is, is not bounded here.
* **One stake table.** A draw is for one table and one division of its keys (`SlotOdds`): a stretch within an epoch,
  or over epochs with the same table. Slots at or past the horizon of a draw are won by nobody (`won_undrawn`).
* **The critical window** of a fork lies in the fork's epoch, or in the next with the fork past the cutoff, when it is
  short enough (`critical_window_epochs`); there `next_epoch_seed_fixed` gives both chains one seed and stake. The slots a fork wins later, with its own seeds and its own ledger, are not drawn
  here and no margin asks for them.
* For the long-range rule a key is off the rules if its secret ever reaches the party that forks, however long after
  the slots in question: the stake table is the one of the time, and the honest fraction is of keys never given up.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-! ## Slots counted in a window of the draw -/

theorem slotsIn_cons (w : Nat → Bool) (a m : Nat) :
    slotsIn w a (a + (m + 1)) = (if w a = true then 1 else 0) + slotsIn w (a + 1) (a + 1 + m) := by
  induction m with
  | zero =>
    rw [show a + (0 + 1) = a + 1 by rfl, slotsIn_succ, slotsIn_empty w (Nat.le_refl a), Nat.add_zero,
      slotsIn_empty w (Nat.le_refl _)]
    simp
  | succ m ih =>
    rw [show a + (m + 1 + 1) = a + (m + 1) + 1 by omega, slotsIn_succ, ih,
      show a + 1 + (m + 1) = a + 1 + m + 1 by omega, slotsIn_succ, show a + (m + 1) = a + 1 + m by omega]
    have h1 : a ≤ a + 1 + m := by omega
    have h2 : a + 1 ≤ a + 1 + m := by omega
    simp only [h1, h2, true_and]; omega

/-- Slots of `w` from `a` on, read from a list. -/
theorem slotsIn_eq_countP {β : Type} (w : Nat → Bool) (g : β → Bool) (d : β) : ∀ (xs : List β) (a : Nat),
    (∀ i, i < xs.length → w (a + i) = g (xs.getD i d)) → slotsIn w a (a + xs.length) = xs.countP g
  | [], a, _ => by simpa using slotsIn_empty w (Nat.le_refl a)
  | x :: xs, a, h => by
    have h0 : w a = g x := by simpa using h 0 (by simp)
    have ih := slotsIn_eq_countP w g d xs (a + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rwa [show a + (i + 1) = a + 1 + i by omega, List.getD_cons_succ] at this
    rw [List.length_cons, slotsIn_cons, ih, h0, List.countP_cons]; omega

/-- The isolated slots of `w` from `a` on are at least the isolated hits of the list, read with the `c` slots before
`a` known not to be won. -/
theorem isoN_le_slotsIn {β : Type} (Δ : Nat) (w : Nat → Bool) (g : β → Bool) (d : β) : ∀ (xs : List β) (a c : Nat),
    (∀ i, i < xs.length → w (a + i) = g (xs.getD i d)) → (∀ j, 1 ≤ j → j ≤ c → w (a - j) = false) → c < Δ →
    isoN Δ g c xs ≤ slotsIn (isolated Δ w) a (a + xs.length)
  | [], _, _, _, _, _ => Nat.zero_le _
  | x :: xs, a, c, h, hq, hc => by
    have h0 : w a = g x := by simpa using h 0 (by simp)
    have hx : ∀ i, i < xs.length → w (a + 1 + i) = g (xs.getD i d) := fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rwa [show a + (i + 1) = a + 1 + i by omega, List.getD_cons_succ] at this
    rw [List.length_cons, slotsIn_cons]
    simp only [isoN]
    by_cases hg : g x = true
    · have ih := isoN_le_slotsIn Δ w g d xs (a + 1) 0 hx (fun j h1 h2 => by omega) (by omega)
      simp only [hg, ite_true]
      by_cases hr : Δ ≤ c + 1
      · have iso : isolated Δ w a = true := by
          simp only [isolated, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
            decide_eq_true_eq, Bool.not_eq_true']
          refine ⟨h0.trans hg, fun i hi => ?_⟩
          by_cases i0 : i = 0
          · exact Or.inl i0
          · exact Or.inr (hq i (by omega) (by omega))
        simp only [hr, ite_true, iso]; omega
      · simp only [hr, ite_false]; omega
    · have hg' : g x = false := by simpa using hg
      have ih := isoN_le_slotsIn Δ w g d xs (a + 1) (nxt Δ c) hx (fun j h1 h2 => by
        have hn : nxt Δ c ≤ c + 1 := by unfold nxt; split <;> omega
        by_cases j1 : j = 1
        · subst j1; rw [Nat.add_sub_cancel, h0]; exact hg'
        · have := hq (j - 1) (by omega) (by omega)
          rwa [show a - (j - 1) = a + 1 - j by omega] at this) (nxt_lt hc)
      simp only [hg', Bool.false_eq_true, ite_false]; omega

/-- Slots `a … a + m - 1` of a table. -/
def window (T : List (List Nat)) (a m : Nat) : List (List Nat) := (T.drop a).take m

section Windows
variable (hs os : List Nat) (total : Nat) (ω : Draw)

theorem off_slots_window {a m : Nat} (h : a + m ≤ ω.off.length) :
    slotsIn (won (producersOf hs os ω) total false) a (a + m) = (window ω.off a m).countP (anyWins total os) := by
  have := slotsIn_eq_countP (won (producersOf hs os ω) total false) (anyWins total os) [] (window ω.off a m) a
    fun i hi => by
      rw [window, length_window h] at hi
      rw [won_producersOf, window, getD_window _ _ _ _ _ hi]; rfl
  rwa [window, length_window h] at this

theorem honest_iso_window (Δ : Nat) (hΔ : 0 < Δ) {a m : Nat} (h : a + m ≤ ω.honest.length) :
    isoN Δ (anyWins total hs) 0 (window ω.honest a m) ≤
      slotsIn (isolated Δ (won (producersOf hs os ω) total true)) a (a + m) := by
  have := isoN_le_slotsIn Δ (won (producersOf hs os ω) total true) (anyWins total hs) [] (window ω.honest a m) a 0
    (fun i hi => by
      rw [window, length_window h] at hi
      rw [won_producersOf, window, getD_window _ _ _ _ _ hi]; rfl) (fun j h1 h2 => by omega) hΔ
  rwa [window, length_window h] at this

end Windows

/-! ## A window of the draw alone -/

theorem length_tables (k N : Nat) : (tables k N).length = (slotDraws k).length ^ N := length_seqs _ _

theorem sumOver_tables_window (k : Nat) {N a m : Nat} (h : a + m ≤ N) (F : List (List Nat) → Nat) :
    sumOver (tables k N) (fun T => F (window T a m)) = (slotDraws k).length ^ (N - m) * sumOver (tables k m) F := by
  obtain ⟨r, rfl⟩ : ∃ r, N = a + (m + r) := ⟨N - a - m, by omega⟩
  rw [show a + (m + r) - m = a + r by omega]
  exact sumOver_seqs_window (slotDraws k) a m r F

theorem scale_le {cb cnt T Om c num : Nat} (h1 : cb * T = cnt * Om) (h2 : cnt * c ≤ num * T) (hT : 0 < T) :
    cb * c ≤ num * Om := by
  apply Nat.le_of_mul_le_mul_right _ hT
  calc cb * c * T = cb * T * c := by ac_rfl
    _ = cnt * c * Om := by rw [h1]; ac_rfl
    _ ≤ num * T * Om := Nat.mul_le_mul_right _ h2
    _ = num * Om * T := by ac_rfl

/-- A statement about a window of the honest words holds on the same fraction of the draws as of the windows. -/
theorem countP_draws_honest (kh ko : Nat) {N a m : Nat} (h : a + m ≤ N) (q : List (List Nat) → Bool) :
    (draws kh ko N).countP (fun ω => q (window ω.honest a m)) * (tables kh m).length =
      (tables kh m).countP q * (draws kh ko N).length := by
  have e : sumOver (draws kh ko N) (fun ω => if q (window ω.honest a m) = true then 1 else 0) =
      sumOver (draws kh ko N) fun ω => (fun T => if q (window T a m) = true then 1 else 0) ω.honest *
        (fun _ => 1) ω.off := sumOver_congr fun ω _ => (Nat.mul_one _).symm
  rw [countP_eq_sumOver, e, sumOver_draws kh ko N (fun T => if q (window T a m) = true then 1 else 0) fun _ => 1,
    sumOver_tables_window kh h fun T => if q T = true then 1 else 0, ← countP_eq_sumOver, ← length_eq_sumOver,
    length_draws, length_tables, length_tables kh N]
  obtain ⟨r, rfl⟩ : ∃ r, N = r + m := ⟨N - m, by omega⟩
  simp only [Nat.add_sub_cancel, length_tables, Nat.pow_add]
  ac_rfl

theorem countP_draws_off (kh ko : Nat) {N a m : Nat} (h : a + m ≤ N) (q : List (List Nat) → Bool) :
    (draws kh ko N).countP (fun ω => q (window ω.off a m)) * (tables ko m).length =
      (tables ko m).countP q * (draws kh ko N).length := by
  have e : sumOver (draws kh ko N) (fun ω => if q (window ω.off a m) = true then 1 else 0) =
      sumOver (draws kh ko N) fun ω => (fun _ => 1) ω.honest *
        (fun T => if q (window T a m) = true then 1 else 0) ω.off := sumOver_congr fun ω _ => (Nat.one_mul _).symm
  rw [countP_eq_sumOver, e, sumOver_draws kh ko N (fun _ => 1) fun T => if q (window T a m) = true then 1 else 0,
    sumOver_tables_window ko h fun T => if q T = true then 1 else 0, ← countP_eq_sumOver, ← length_eq_sumOver,
    length_draws, length_tables, length_tables ko N]
  obtain ⟨r, rfl⟩ : ∃ r, N = r + m := ⟨N - m, by omega⟩
  simp only [Nat.add_sub_cancel, length_tables, Nat.pow_add]
  ac_rfl

section Odds
variable {hs os : List Nat} {total PL PH DP PA DA : Nat}

/-- **Few isolated honest slots in a window are rare.** Of all draws, those with fewer than `φ` isolated honest slots
in the `W` slots from `a` on are at most the fraction `v 0 / m0 · (L / (DP · E))^W · (E / Y)^(φ - 1)`. -/
theorem honest_window_fails_le (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {a W N φ : Nat} (hN : a + W ≤ N) (hφ : 0 < φ)
    (hφW : φ ≤ W + 1) :
    failures (draws hs.length os.length N)
        (fun ω => φ ≤ slotsIn (isolated Δ (won (producersOf hs os ω) total true)) a (a + W)) *
        (Y ^ (φ - 1) * E ^ (W - (φ - 1)) * DP ^ W * m0) ≤ v 0 * L ^ W * (draws hs.length os.length N).length := by
  have h1 : failures (draws hs.length os.length N)
      (fun ω => φ ≤ slotsIn (isolated Δ (won (producersOf hs os ω) total true)) a (a + W)) ≤
      (draws hs.length os.length N).countP fun ω =>
        (fun xs => decide (isoN Δ (anyWins total hs) 0 xs < φ)) (window ω.honest a W) := by
    refine failures_le_countP fun ω hω hfail => ?_
    have hw := honest_iso_window hs os total ω Δ hΔ (a := a) (m := W) (by rw [(mem_draws hω).1]; exact hN)
    simp only [decide_eq_true_eq]; omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ h1) ?_
  exact scale_le (countP_draws_honest hs.length os.length hN fun xs => decide (isoN Δ (anyWins total hs) 0 xs < φ))
    (iso_tail cert hΔ hYE odds.lo odds.hi odds.hPH hφ hφW) (tables_pos _ _)

/-- **Many slots won off the rules in a window are rare.** Of all draws, those with at least `φ` such slots in the `W`
slots from `a` on are at most the fraction `((PA · E + (DA - PA) · Y) / (DA · Y))^W · (Y / E)^φ`. -/
theorem off_window_fails_le (odds : SlotOdds hs os total PL PH DP PA DA) {Y E : Nat} (hYE : Y ≤ E)
    {a W N φ : Nat} (hN : a + W ≤ N) (hφ : φ ≤ W) :
    failures (draws hs.length os.length N)
        (fun ω => slotsIn (won (producersOf hs os ω) total false) a (a + W) < φ) *
        (E ^ φ * Y ^ (W - φ) * DA ^ W) ≤
      (PA * E + (DA - PA) * Y) ^ W * (draws hs.length os.length N).length := by
  have h1 : failures (draws hs.length os.length N)
      (fun ω => slotsIn (won (producersOf hs os ω) total false) a (a + W) < φ) ≤
      (draws hs.length os.length N).countP fun ω =>
        (fun xs => decide (φ ≤ xs.countP (anyWins total os))) (window ω.off a W) := by
    refine failures_le_countP fun ω hω hfail => ?_
    have hw := off_slots_window hs os total ω (a := a) (m := W) (by rw [(mem_draws hω).2]; exact hN)
    simp only [decide_eq_true_eq]; omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ h1) ?_
  exact scale_le (countP_draws_off hs.length os.length hN fun xs => decide (φ ≤ xs.countP (anyWins total os)))
    (hits_tail hYE odds.hPA odds.off hφ) (tables_pos _ _)

/-! ## A race between two windows -/

/-- **The race.** Of all draws, those on which the slots won off the rules in the `n` slots from `a'` on are not fewer
than the isolated honest slots in the `m` slots from `a` on are at most the fraction

  `v 0 / m0 · (L / (DP · E))^m · ((PA · E + (DA - PA) · Y) / (DA · Y))^n`:

a factor for each slot in which an isolated honest slot is counted and a factor for each slot in which a slot won off
the rules is. The two windows are any two. -/
theorem race_fails_le (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {a m a' n N : Nat} (ha : a + m ≤ N)
    (ha' : a' + n ≤ N) :
    failures (draws hs.length os.length N)
        (fun ω => slotsIn (won (producersOf hs os ω) total false) a' (a' + n) <
          slotsIn (isolated Δ (won (producersOf hs os ω) total true)) a (a + m)) *
        ((DP * E) ^ m * (DA * Y) ^ n * m0) ≤
      v 0 * L ^ m * (PA * E + (DA - PA) * Y) ^ n * (draws hs.length os.length N).length := by
  -- the draws on which the race is lost in the two windows
  have h1 : failures (draws hs.length os.length N)
      (fun ω => slotsIn (won (producersOf hs os ω) total false) a' (a' + n) <
        slotsIn (isolated Δ (won (producersOf hs os ω) total true)) a (a + m)) ≤
      (draws hs.length os.length N).countP fun ω => decide (isoN Δ (anyWins total hs) 0
        (window ω.honest a m) ≤ (window ω.off a' n).countP (anyWins total os)) := by
    refine failures_le_countP fun ω hω hfail => ?_
    obtain ⟨l1, l2⟩ := mem_draws hω
    have hA := off_slots_window hs os total ω (a := a') (m := n) (by omega)
    have hI := honest_iso_window hs os total ω Δ hΔ (a := a) (m := m) (by omega)
    simp only [decide_eq_true_eq]; omega
  -- Markov, with the two weights
  have h2 : (draws hs.length os.length N).countP (fun ω => decide (isoN Δ (anyWins total hs) 0
        (window ω.honest a m) ≤ (window ω.off a' n).countP (anyWins total os))) * (E ^ m * Y ^ n) ≤
      sumOver (draws hs.length os.length N) fun ω =>
        (fun T => isoW Δ (anyWins total hs) Y E 0 (window T a m)) ω.honest *
          (fun T => advW (anyWins total os) E Y (window T a' n)) ω.off := by
    refine countP_mul_le_sumOver fun ω hω hbad => ?_
    obtain ⟨l1, l2⟩ := mem_draws hω
    have e1 : (window ω.honest a m).length = m := length_window (by omega)
    have e2 : (window ω.off a' n).length = n := length_window (by omega)
    have b1 := isoN_le_length Δ (anyWins total hs) 0 (window ω.honest a m)
    have b2 := List.countP_le_length (p := anyWins total os) (l := window ω.off a' n)
    simp only [isoW_eq, advW_eq, e1, e2]
    exact race_weight_le hYE (by omega) (by omega) (by simpa using hbad)
  rw [sumOver_draws hs.length os.length N (fun T => isoW Δ (anyWins total hs) Y E 0 (window T a m))
      fun T => advW (anyWins total os) E Y (window T a' n),
    sumOver_tables_window hs.length ha (isoW Δ (anyWins total hs) Y E 0),
    sumOver_tables_window os.length ha' (advW (anyWins total os) E Y)] at h2
  have h3 := sumOver_isoW_le (Y := Y) (E := E) cert odds.lo odds.hi odds.hPH m hΔ
  have h4 := sumOver_advW_le (E := E) (Y := Y) hYE odds.hPA odds.off n
  rw [length_draws, length_tables, length_tables]
  obtain ⟨rm, hrm⟩ : ∃ rm, N = rm + m := ⟨N - m, by omega⟩
  obtain ⟨rn, hrn⟩ : ∃ rn, N = rn + n := ⟨N - n, by omega⟩
  rw [show N - m = rm by omega, show N - n = rn by omega] at h2
  rw [← tables] at h3 h4
  generalize sumOver (tables hs.length m) (isoW Δ (anyWins total hs) Y E 0) = SH at *
  generalize sumOver (tables os.length n) (advW (anyWins total os) E Y) = SA at *
  generalize (slotDraws hs.length).length = uH at *
  generalize (slotDraws os.length).length = uA at *
  generalize failures (draws hs.length os.length N) _ = F at *
  generalize (draws hs.length os.length N).countP _ = C at *
  generalize PA * E + (DA - PA) * Y = R at *
  calc F * ((DP * E) ^ m * (DA * Y) ^ n * m0) ≤ C * ((DP * E) ^ m * (DA * Y) ^ n * m0) :=
        Nat.mul_le_mul_right _ h1
    _ = C * (E ^ m * Y ^ n) * (DP ^ m * DA ^ n * m0) := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
    _ ≤ uH ^ rm * SH * (uA ^ rn * SA) * (DP ^ m * DA ^ n * m0) := Nat.mul_le_mul_right _ h2
    _ = uH ^ rm * uA ^ rn * ((SH * DP ^ m * m0) * (SA * DA ^ n)) := by ac_rfl
    _ ≤ uH ^ rm * uA ^ rn * (((uH * L) ^ m * v 0) * (uA * R) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h4)
    _ = v 0 * L ^ m * R ^ n * (uH ^ N * uA ^ N) := by
        rw [Nat.mul_pow, Nat.mul_pow]
        conv => rhs; rw [hrm]; arg 2; arg 2; rw [← hrm, hrn]
        rw [Nat.pow_add, Nat.pow_add]; ac_rfl

/-! ## The short-range margin -/

/-- **One fork point, one reader.** Of all draws, those on which `ShortRangeMargin` fails for the fork point `t₀` and
the reader's slot `now` are at most the fraction of `race_fails_le` with `n = now - t₀` and `m = n + 1 - 2Δ`. When
`n < 2Δ` no slot is counted for the honest side (`m = 0`): the margin fails on every draw and the bound is above one. -/
theorem short_margin_fails_le (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {t₀ now N : Nat} (heard : t₀ + Δ ≤ now)
    (hN : now < N) :
    failures (draws hs.length os.length N) (fun ω => ShortRangeMargin (producersOf hs os ω) total Δ t₀ now) *
        ((DP * E) ^ (now + 1 - t₀ - 2 * Δ) * (DA * Y) ^ (now - t₀) * m0) ≤
      v 0 * L ^ (now + 1 - t₀ - 2 * Δ) * (PA * E + (DA - PA) * Y) ^ (now - t₀) *
        (draws hs.length os.length N).length := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (failures_mono fun ω _ race => ⟨heard, ?_⟩))
    (race_fails_le odds cert hΔ hYE (a := t₀ + Δ) (m := now + 1 - t₀ - 2 * Δ) (a' := t₀ + 1) (n := now - t₀)
      (N := N) (by omega) (by omega))
  rw [show t₀ + 1 + (now - t₀) = now + 1 by omega] at race
  by_cases hm : now + 1 - t₀ - 2 * Δ = 0
  · rw [hm] at race
    have e := slotsIn_empty (isolated Δ (won (producersOf hs os ω) total true)) (a := t₀ + Δ) (b := t₀ + Δ + 0)
      (Nat.le_refl _)
    omega
  · rwa [show t₀ + Δ + (now + 1 - t₀ - 2 * Δ) = now - Δ + 1 by omega] at race

/-- The same as a geometric bound in `n = now - t₀` alone:
`v 0 / m0 · (DP · E / L)^(2Δ - 1) · (L · R / (DP · E · DA · Y))^n`. -/
theorem short_margin_geometric (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {t₀ now N : Nat} (heard : t₀ + 2 * Δ ≤ now + 1)
    (hN : now < N) :
    failures (draws hs.length os.length N) (fun ω => ShortRangeMargin (producersOf hs os ω) total Δ t₀ now) *
        (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y)) ^ (now - t₀) ≤
      v 0 * (DP * E) ^ (2 * Δ - 1) * (draws hs.length os.length N).length *
        (L * (PA * E + (DA - PA) * Y)) ^ (now - t₀) := by
  have h := short_margin_fails_le odds cert hΔ hYE (t₀ := t₀) (now := now) (N := N) (by omega) hN
  obtain ⟨m, hm⟩ : ∃ m, m = now + 1 - t₀ - 2 * Δ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 * Δ - 1 := ⟨_, rfl⟩
  have hme : now - t₀ = m + e := by omega
  rw [← hm, hme] at h
  rw [← he, hme]
  generalize failures (draws hs.length os.length N) _ = F at *
  generalize (draws hs.length os.length N).length = Om at *
  generalize PA * E + (DA - PA) * Y = R at *
  calc F * (L ^ e * m0) * (DP * E * (DA * Y)) ^ (m + e)
      = F * ((DP * E) ^ m * (DA * Y) ^ (m + e) * m0) * (L ^ e * (DP * E) ^ e) := by
        rw [Nat.mul_pow (DP * E), Nat.pow_add (DP * E)]; ac_rfl
    _ ≤ v 0 * L ^ m * R ^ (m + e) * Om * (L ^ e * (DP * E) ^ e) := Nat.mul_le_mul_right _ h
    _ = v 0 * (DP * E) ^ e * Om * (L * R) ^ (m + e) := by
        rw [Nat.mul_pow L, Nat.pow_add L]; ac_rfl

/-- **Every fork point before `b` and every reader from `b + k` on.** Of all draws, those on which some
`ShortRangeMargin` with `t₀ < b` and `b + k ≤ now < N` fails are at most the fraction

  `c · λ^(k + 1) / (1 - λ)^2`,  `λ = L · R / (DP · E · DA · Y)`,  `c = v 0 / m0 · (DP · E / L)^(2Δ - 1)`,

whatever `b` and the horizon `N` are. It says something when `λ < 1`; at `λ = 1` both sides are 0. -/
theorem short_margins_fail_le (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {b k N : Nat} (hk : 2 * Δ ≤ k + 2)
    (hlam : L * (PA * E + (DA - PA) * Y) ≤ DP * E * (DA * Y)) (hpos : 0 < DP * E * (DA * Y)) :
    failures (draws hs.length os.length N)
        (fun ω => ∀ t₀ now, t₀ < b → b + k ≤ now → now < N →
          ShortRangeMargin (producersOf hs os ω) total Δ t₀ now) *
        ((L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
          (DP * E * (DA * Y)) ^ (k + 1)) ≤
      v 0 * (DP * E) ^ (2 * Δ - 1) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) ^ 2 *
        (draws hs.length os.length N).length := by
  -- the fork point is `b - 1 - i`, the reader's slot `b + k + j`
  have cover : failures (draws hs.length os.length N)
      (fun ω => ∀ t₀ now, t₀ < b → b + k ≤ now → now < N →
        ShortRangeMargin (producersOf hs os ω) total Δ t₀ now) ≤
      sumOver (List.range b) fun i => sumOver (List.range (N - (b + k))) fun j =>
        failures (draws hs.length os.length N)
          (fun ω => ShortRangeMargin (producersOf hs os ω) total Δ (b - 1 - i) (b + k + j)) := by
    refine Nat.le_trans (failures_mono (P := fun ω => ∀ i, i ∈ List.range b → ∀ j, j ∈ List.range (N - (b + k)) →
      ShortRangeMargin (producersOf hs os ω) total Δ (b - 1 - i) (b + k + j)) fun ω _ h t₀ now h1 h2 h3 => ?_) ?_
    · have := h (b - 1 - t₀) (List.mem_range.mpr (by omega)) (now - (b + k)) (List.mem_range.mpr (by omega))
      rwa [show b - 1 - (b - 1 - t₀) = t₀ by omega, show b + k + (now - (b + k)) = now by omega] at this
    · exact Nat.le_trans (failures_forall_le _ _ _) (sumOver_le fun i _ => failures_forall_le _ _ _)
  have each : ∀ i, i < b → ∀ j, j < N - (b + k) →
      failures (draws hs.length os.length N)
          (fun ω => ShortRangeMargin (producersOf hs os ω) total Δ (b - 1 - i) (b + k + j)) *
        (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y)) ^ (k + 1 + i + j) ≤
      v 0 * (DP * E) ^ (2 * Δ - 1) * (draws hs.length os.length N).length *
        (L * (PA * E + (DA - PA) * Y)) ^ (k + 1 + i + j) := by
    intro i hi j hj
    have := short_margin_geometric odds cert hΔ hYE (t₀ := b - 1 - i) (now := b + k + j) (N := N) (by omega)
      (by omega)
    rwa [show b + k + j - (b - 1 - i) = k + 1 + i + j by omega] at this
  have goal_eq : v 0 * (DP * E) ^ (2 * Δ - 1) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) ^ 2 *
      (draws hs.length os.length N).length = v 0 * (DP * E) ^ (2 * Δ - 1) * (draws hs.length os.length N).length *
        (DP * E * (DA * Y)) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) := by
    rw [Nat.pow_two]; ac_rfl
  rw [goal_eq]
  generalize DP * E * (DA * Y) = D at *
  generalize L * (PA * E + (DA - PA) * Y) = Nm at *
  generalize v 0 * (DP * E) ^ (2 * Δ - 1) * (draws hs.length os.length N).length = K at *
  have inner : ∀ i, i < b →
      (sumOver (List.range (N - (b + k))) fun j => failures (draws hs.length os.length N)
        (fun ω => ShortRangeMargin (producersOf hs os ω) total Δ (b - 1 - i) (b + k + j))) *
        ((L ^ (2 * Δ - 1) * m0) * (D - Nm)) * D ^ (k + 1 + i) ≤ K * D * Nm ^ (k + 1 + i) := by
    intro i hi
    have := geom_sum_le (c := (L ^ (2 * Δ - 1) * m0)) (K := K) hlam hpos (N - (b + k)) (k + 1 + i) _ (each i hi)
    calc _ = _ * (L ^ (2 * Δ - 1) * m0) * D ^ (k + 1 + i) * (D - Nm) := by ac_rfl
      _ ≤ K * Nm ^ (k + 1 + i) * D := this
      _ = _ := by ac_rfl
  have outer := geom_sum_le (c := (L ^ (2 * Δ - 1) * m0) * (D - Nm)) (K := K * D) hlam hpos b (k + 1) _ inner
  generalize failures (draws hs.length os.length N) _ = F at *
  generalize (sumOver (List.range b) fun i => sumOver (List.range (N - (b + k))) fun j => _) = S at *
  calc F * ((L ^ (2 * Δ - 1) * m0) * (D - Nm) ^ 2 * D ^ (k + 1))
      ≤ S * ((L ^ (2 * Δ - 1) * m0) * (D - Nm) ^ 2 * D ^ (k + 1)) := Nat.mul_le_mul_right _ cover
    _ = S * ((L ^ (2 * Δ - 1) * m0) * (D - Nm)) * D ^ (k + 1) * (D - Nm) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ K * D * Nm ^ (k + 1) * D := outer

/-- **Persistence, but for rare draws.** `short_range_persistence` for every fork that leaves before slot `b` and
every reader from slot `b + k` on, with the margin replaced by the draw: the fraction of draws on which some reader
does not keep its chain against some such fork is at most the bound of `short_margins_fail_le`. Whoever makes the fork
may know the whole draw. -/
theorem persistence_but_rarely (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {b k N : Nat} (hk : 2 * Δ ≤ k + 2)
    (hlam : L * (PA * E + (DA - PA) * Y) ≤ DP * E * (DA * Y)) (hpos : 0 < DP * E * (DA * Y)) :
    failures (draws hs.length os.length N)
        (fun ω => ∀ (p : Params) (mix : Dg → Dg → Dg) (now : Nat) (len : Nat → Nat) (s : SamasikaSummary)
          (hb fs : List Block) (h₁ h₂ : Dg), s.globalSlot < b → b + k ≤ now → now < N →
          Delivery Δ (won (producersOf hs os ω) total true) len → s.chainLength ≤ len s.globalSlot →
          len (now - Δ) ≤ (replay p mix s hb).chainLength → Ascending s.globalSlot fs →
          (∀ x, x ∈ fs → x.slot ≤ now ∧ won (producersOf hs os ω) total false x.slot = true) →
          shortRange p now ⟨replay p mix s fs, h₂⟩ ⟨replay p mix s hb, h₁⟩ = true →
          selectChain p now ⟨replay p mix s hb, h₁⟩ ⟨replay p mix s fs, h₂⟩ = ⟨replay p mix s hb, h₁⟩) *
        ((L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
          (DP * E * (DA * Y)) ^ (k + 1)) ≤
      v 0 * (DP * E) ^ (2 * Δ - 1) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) ^ 2 *
        (draws hs.length os.length N).length :=
  Nat.le_trans (Nat.mul_le_mul_right _ (failures_mono fun _ _ margins _ _ now _ s _ _ _ _ h1 h2 h3 d base
      seen asc slots short =>
    short_range_persistence d base seen asc slots (margins s.globalSlot now h1 h2 h3) short))
    (short_margins_fail_le odds cert hΔ hYE hk hlam hpos)

/-! ## The long-range margin -/

theorem sumOver_le_const {ι : Type} {I : List ι} {f : ι → Nat} {d c : Nat} (h : ∀ i, i ∈ I → f i * d ≤ c) :
    sumOver I f * d ≤ I.length * c := by
  rw [← sumOver_mul_right, ← sumOver_const]
  exact sumOver_le h

/-- **Every fork and every reader up to sub-window `S`.** Of all draws, those on which some `LongRangeMargin` with the
reader's slot in a sub-window up to `S` fails for the floor `floor` are at most

  `(S + 1 - windowLen - graceSubWindows) · (off + honest)`,

a term for each measured window: `off`, the chance that the slots won off the rules in it reach the floor
(`off_window_fails_le`, with its own `Ea / Ya`), and `honest`, the chance that the isolated honest slots in it do not
(`honest_window_fails_le`). -/
theorem long_margins_fail_le (p : Params) (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat}
    {v : Nat → Nat} (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {Ya Ea : Nat} (hYEa : Ya ≤ Ea)
    {floor S N : Nat} (hfl : 0 < floor) (hfW : floor ≤ p.fullDensity) (hN : S * p.subWindowSlots ≤ N) :
    failures (draws hs.length os.length N)
        (fun ω => ∀ fork now, p.subWindow now ≤ S → p.graceSubWindows ≤ p.subWindow fork + 1 →
          p.subWindow fork + 1 + windowLen ≤ p.subWindow now →
          LongRangeMargin p (producersOf hs os ω) total Δ fork now floor) *
        (Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity *
          (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0)) ≤
      (S + 1 - windowLen - p.graceSubWindows) *
        (((PA * Ea + (DA - PA) * Ya) ^ p.fullDensity *
            (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0) +
          v 0 * L ^ p.fullDensity * (Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity)) *
          (draws hs.length os.length N).length) := by
  obtain ⟨k, hk⟩ : ∃ k, k = S + 1 - windowLen - p.graceSubWindows := ⟨_, rfl⟩
  rw [← hk]
  -- window `j` starts at sub-window `graceSubWindows + j`
  have cover : failures (draws hs.length os.length N)
      (fun ω => ∀ fork now, p.subWindow now ≤ S → p.graceSubWindows ≤ p.subWindow fork + 1 →
        p.subWindow fork + 1 + windowLen ≤ p.subWindow now →
        LongRangeMargin p (producersOf hs os ω) total Δ fork now floor) ≤
      sumOver (List.range k) fun j =>
        failures (draws hs.length os.length N) (fun ω => slotsIn (won (producersOf hs os ω) total false)
          ((p.graceSubWindows + j) * p.subWindowSlots)
          ((p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity) < floor) +
        failures (draws hs.length os.length N) (fun ω => floor ≤
          slotsIn (isolated Δ (won (producersOf hs os ω) total true)) ((p.graceSubWindows + j) * p.subWindowSlots)
            ((p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity)) := by
    refine Nat.le_trans (failures_mono (P := fun ω => ∀ j, j ∈ List.range k →
        slotsIn (won (producersOf hs os ω) total false) ((p.graceSubWindows + j) * p.subWindowSlots)
          ((p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity) < floor ∧
        floor ≤ slotsIn (isolated Δ (won (producersOf hs os ω) total true))
          ((p.graceSubWindows + j) * p.subWindowSlots)
          ((p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity)) fun ω _ good fork now h1 h2 h3 => ?_) ?_
    · refine ⟨h2, h3, ?_, fun s hs1 hs2 => ?_⟩
      · have := (good (p.subWindow fork + 1 - p.graceSubWindows) (List.mem_range.mpr (by omega))).1
        rwa [show p.graceSubWindows + (p.subWindow fork + 1 - p.graceSubWindows) = p.subWindow fork + 1 by
          omega] at this
      · have := (good (s - p.graceSubWindows) (List.mem_range.mpr (by omega))).2
        rwa [show p.graceSubWindows + (s - p.graceSubWindows) = s by omega] at this
    · exact Nat.le_trans (failures_forall_le _ _ _) (sumOver_le fun j _ => failures_and_le _ _ _)
  refine Nat.le_trans (Nat.mul_le_mul_right _ cover) ?_
  have := sumOver_le_const (I := List.range k) (d := Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity *
      (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0))
    (c := ((PA * Ea + (DA - PA) * Ya) ^ p.fullDensity *
            (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0) +
          v 0 * L ^ p.fullDensity * (Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity)) *
          (draws hs.length os.length N).length) (f := fun j =>
        failures (draws hs.length os.length N) (fun ω => slotsIn (won (producersOf hs os ω) total false)
          ((p.graceSubWindows + j) * p.subWindowSlots)
          ((p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity) < floor) +
        failures (draws hs.length os.length N) (fun ω => floor ≤
          slotsIn (isolated Δ (won (producersOf hs os ω) total true)) ((p.graceSubWindows + j) * p.subWindowSlots)
            ((p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity))) fun j hj => by
    have hj' : p.graceSubWindows + j + windowLen ≤ S := by have := List.mem_range.mp hj; omega
    have hwin : (p.graceSubWindows + j) * p.subWindowSlots + p.fullDensity ≤ N := by
      refine Nat.le_trans ?_ hN
      rw [Params.fullDensity, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hj'
    have hA := off_window_fails_le odds hYEa (a := (p.graceSubWindows + j) * p.subWindowSlots) hwin hfW
    have hH := honest_window_fails_le odds cert hΔ hYE (a := (p.graceSubWindows + j) * p.subWindowSlots) hwin hfl
      (by omega)
    generalize failures (draws hs.length os.length N) (fun ω => slotsIn (won (producersOf hs os ω) total false)
      _ _ < floor) = FA at *
    generalize failures (draws hs.length os.length N) (fun ω => floor ≤ slotsIn _ _ _) = FH at *
    generalize Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity = dA at *
    generalize Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0 = dH at *
    generalize (PA * Ea + (DA - PA) * Ya) ^ p.fullDensity = nA at *
    generalize v 0 * L ^ p.fullDensity = nH at *
    generalize (draws hs.length os.length N).length = Om at *
    calc (FA + FH) * (dA * dH) = FA * dA * dH + FH * dH * dA := by rw [Nat.add_mul]; ac_rfl
      _ ≤ nA * Om * dH + nH * Om * dA := Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hH)
      _ = (nA * dH + nH * dA) * Om := by rw [Nat.add_mul]; ac_rfl
  rwa [List.length_range] at this

/-- **The long-range rule, but for rare draws.** `margin_beats_long_range_fork` for every fork and every reader up to
sub-window `S`, with the margin replaced by the draw. Whoever makes the fork may know the whole draw. -/
theorem long_range_rule_but_rarely (p : Params) (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat}
    {v : Nat → Nat} (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {Ya Ea : Nat} (hYEa : Ya ≤ Ea)
    {floor S N : Nat} (hfl : 0 < floor) (hfW : floor ≤ p.fullDensity) (hN : S * p.subWindowSlots ≤ N) :
    failures (draws hs.length os.length N)
        (fun ω => ∀ (mix : Dg → Dg → Dg) (seed stakes hash : Dg) (fork now : Nat) (hb fs : List Block)
          (h₁ h₂ : Dg), p.subWindow now ≤ S → p.graceSubWindows ≤ p.subWindow fork + 1 →
          p.subWindow fork + 1 + windowLen ≤ p.subWindow now →
          Ascending 0 hb → (replay p mix (genesis p seed stakes hash) hb).globalSlot ≤ now →
          (∀ t, t < p.subWindow now * p.subWindowSlots →
            isolated Δ (won (producersOf hs os ω) total true) t = true → t ∈ 0 :: hb.map Block.slot) →
          Ascending 0 fs → (replay p mix (genesis p seed stakes hash) fs).globalSlot ≤ now →
          (∀ x, x ∈ fs → fork < x.slot → won (producersOf hs os ω) total false x.slot = true) →
          shortRange p now ⟨replay p mix (genesis p seed stakes hash) hb, h₁⟩
            ⟨replay p mix (genesis p seed stakes hash) fs, h₂⟩ = false →
          betterChain p now ⟨replay p mix (genesis p seed stakes hash) hb, h₁⟩
            ⟨replay p mix (genesis p seed stakes hash) fs, h₂⟩ = true) *
        (Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity *
          (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0)) ≤
      (S + 1 - windowLen - p.graceSubWindows) *
        (((PA * Ea + (DA - PA) * Ya) ^ p.fullDensity *
            (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0) +
          v 0 * L ^ p.fullDensity * (Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity)) *
          (draws hs.length os.length N).length) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (failures_mono fun _ _ margins _ _ _ _ fork now _ _ _ _ h1
      h2 h3 asc last kept asc' last' slots long =>
    margin_beats_long_range_fork (margins fork now h1 h2 h3) asc last kept asc' last' slots long))
    (long_margins_fail_le p odds cert hΔ hYE hYEa hfl hfW hN)

end Odds

/-! ## Seeds -/

section Seeds
variable {κ α : Type}

/-- `π` reads a uniform draw from a world: every set of draws has the same share of the worlds as of the draws. -/
def Uniform (W : List κ) (Ω : List α) (π : κ → α) : Prop :=
  ∀ b : α → Bool, W.countP (fun w => b (π w)) * Ω.length = Ω.countP b * W.length

theorem uniform_id (Ω : List α) : Uniform Ω Ω id := fun _ => rfl

/-- **A choice among seeds.** A world holds a draw for each seed that could still come about (`πs`), each one
uniform; nothing is assumed about how they depend on one another. A statement that fails on at most `num / den` of
the draws fails for some seed on at most `g · num / den` of the worlds, `g` the number of seeds: whoever chooses the
seed, knowing the whole world, gains at most the factor `g`. -/
theorem failures_among_seeds {W : List κ} {Ω : List α} (πs : List (κ → α)) (uni : ∀ π, π ∈ πs → Uniform W Ω π)
    {P : α → Prop} {num den : Nat} (h : failures Ω P * den ≤ num * Ω.length) (hΩ : 0 < Ω.length) :
    failures W (fun w => ∀ π, π ∈ πs → P (π w)) * den ≤ πs.length * (num * W.length) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (failures_forall_le W πs fun π w => P (π w))) ?_
  refine sumOver_le_const fun π hπ => ?_
  have e : failures W (fun w => P (π w)) * Ω.length = failures Ω P * W.length :=
    uni π hπ fun ω => @decide (¬ P ω) (Classical.propDecidable _)
  apply Nat.le_of_mul_le_mul_right _ hΩ
  calc failures W (fun w => P (π w)) * den * Ω.length = failures Ω P * den * W.length := by
        rw [Nat.mul_right_comm, e, Nat.mul_right_comm]
    _ ≤ num * Ω.length * W.length := Nat.mul_le_mul_right _ h
    _ = num * W.length * Ω.length := Nat.mul_right_comm _ _ _

/-- **Independent seeds.** A world of `g` draws, one for each seed and each independent of the others: the draw of
seed `c` is uniform. With `failures_among_seeds`, a party that picks the seed after seeing all `g` draws gains at most
the factor `g`. -/
theorem uniform_seqs (Ω : List α) {g c : Nat} (d : α) (hc : c < g) :
    Uniform (seqs Ω g) Ω fun w => w.getD c d := by
  intro b
  obtain ⟨r, rfl⟩ : ∃ r, g = c + (1 + r) := ⟨g - c - 1, by omega⟩
  have key : ∀ w : List α, w.getD c d = ((w.drop c).take 1).headD d := fun w => by
    simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_take, List.head?_drop]
  have e : sumOver (seqs Ω (c + (1 + r))) (fun w => if b (w.getD c d) = true then 1 else 0) =
      sumOver (seqs Ω (c + (1 + r))) fun w =>
        (fun xs => if b (xs.headD d) = true then 1 else 0) ((w.drop c).take 1) :=
    sumOver_congr fun w _ => by rw [key]
  have one : sumOver (seqs Ω 1) (fun xs => if b (xs.headD d) = true then 1 else 0) =
      sumOver Ω fun x => if b x = true then 1 else 0 := by
    rw [sumOver_seqs_succ]; simp [seqs]
  rw [countP_eq_sumOver, countP_eq_sumOver, e,
    sumOver_seqs_window Ω c 1 r fun xs => if b (xs.headD d) = true then 1 else 0, one, length_seqs]
  simp only [Nat.pow_add, Nat.pow_one]
  ac_rfl

end Seeds

/-- **Where the critical window lies.** When a window and a sub-window fit between the cutoff and the end of an epoch,
each slot of a fork's critical window is in the fork's epoch, or in the next one with the fork past the cutoff. (That
both chains then draw it with one seed and stake is `next_epoch_seed_fixed`, not this.) -/
theorem critical_window_epochs {p : Params} {fork t : Nat}
    (fit : p.fullDensity + p.subWindowSlots + p.seedCutoff ≤ p.slotsPerEpoch) (h1 : criticalStart p fork ≤ t)
    (h2 : t < criticalStart p fork + p.fullDensity) :
    p.epochOf t = p.epochOf fork ∨ (p.epochOf t = p.epochOf fork + 1 ∧ p.inSeedRange fork = false) := by
  have hs := p.subWindowSlots_pos
  have he := p.slotsPerEpoch_pos
  have c1 := lt_criticalStart p fork
  have c2 : criticalStart p fork ≤ fork + p.subWindowSlots := by
    have := Nat.div_mul_le_self fork p.subWindowSlots
    rw [criticalStart, Params.subWindow, Nat.add_mul, Nat.one_mul]; omega
  have m1 := Nat.div_add_mod fork p.slotsPerEpoch
  have m2 := Nat.mod_lt fork he
  unfold Params.epochOf Params.inSeedRange
  generalize fork / p.slotsPerEpoch = e at *
  generalize fork % p.slotsPerEpoch = r at *
  generalize p.slotsPerEpoch = spe at *
  have lower : e ≤ t / spe := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm]; omega
  by_cases hr : r < p.seedCutoff
  · left
    refine Nat.le_antisymm ?_ lower
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul he).mpr ?_)
    rw [Nat.succ_mul, Nat.mul_comm]; omega
  · have upper : t / spe ≤ e + 1 := by
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul he).mpr ?_)
      rw [show (e + 1).succ = e + 2 by rfl, Nat.add_mul, Nat.mul_comm]; omega
    rcases Nat.eq_or_lt_of_le lower with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨by omega, by simpa using hr⟩

#assert_std_axioms honest_window_fails_le off_window_fails_le race_fails_le short_margin_fails_le short_margins_fail_le
  persistence_but_rarely long_margins_fail_le long_range_rule_but_rarely failures_among_seeds uniform_seqs
  critical_window_epochs

end PanZk.Zkvm.Samasika
