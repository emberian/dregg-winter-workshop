-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ConsensusSound
import PanZk.Zkvm.Samasika.DrawCount

/-!
# What is drawn, and the odds of a slot

**The draw.** A stake table is two lists of stakes: the keys that follow the rules (`hs`) and the keys off them (`os`).
For each of `N` slots every key draws one 64-bit word, the first word of its VRF output at that slot. A `Draw` is all of
these words, and `draws` lists every draw once: the words are uniform and independent, over keys and over slots.
`producersOf` are the producers of `ConsensusSound` with those first words; `wins` reads nothing else of an output.

The table is one for all `N` slots: a stretch drawn with one stake table and one division of its keys into honest
and not. Stake that changes from epoch to epoch, and keys given up to a party that has seen the draw, are not covered.

Nothing else is drawn, and nothing is said of what a producer does with its output. The margins are comparisons between
counts of slots won, so a bound on the draws that fail one holds whatever blocks are then published or withheld, by a
party that may know the whole draw in advance. What a party off the rules can still choose is the draw itself, where the
seed lets it: see `SeedChoice` in `MarginOdds`.

**The odds of a slot**, with every rounding of the integer threshold counted:

* `off_odds`: the keys off the rules, however many they are, win a slot no more often than one key with all their
  stake (`split_list_never_gains`).
* `honest_odds_lo`: the honest keys, with `Q₀` parts of `2^32` between them, miss a slot with chance at most
  `(missWord Q₀ + 23) / (2^64 - 320 · keys)`. A key's stake is rounded down to whole parts and 128 words of slack go
  to missing, so each honest key costs a little: a table of dust keys wins nothing, and the bound says so.
* `Share.odds`: both from the honest fraction of the stake, the number of honest keys and a total of at least `2^32`.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-! ## The draw -/

/-- The first words a key can draw. -/
def words : List Nat := List.range (2 ^ 64)

/-- What `k` keys can draw at one slot: a word each. -/
def slotDraws (k : Nat) : List (List Nat) := seqs words k

/-- What `k` keys can draw over `N` slots. -/
def tables (k N : Nat) : List (List (List Nat)) := seqs (slotDraws k) N

/-- The first words of every VRF output: at each slot, a word for each honest key and a word for each key off the
rules. -/
structure Draw where
  honest : List (List Nat)
  off : List (List Nat)

/-- Every draw of `N` slots for `kh` honest keys and `ko` keys off the rules, once. -/
def draws (kh ko N : Nat) : List Draw := (tables kh N).flatMap fun x => (tables ko N).map (Draw.mk x)

/-- A VRF output with the first word `v`. -/
def firstWord (v : Nat) : Dg := ⟨BitVec.ofNat 64 v, 0#64, 0#64, 0#64⟩

/-- A producer for each stake; `row t` holds their words at slot `t`, in order. A key with no word there has the
last word, which wins nothing: a slot that was not drawn is won by nobody (`won_undrawn`). -/
def keysOf (honest : Bool) : List Nat → (Nat → List Nat) → List Producer
  | [], _ => []
  | s :: ss, row =>
    ⟨s, honest, fun t => firstWord ((row t).headD (2 ^ 64 - 1))⟩ :: keysOf honest ss fun t => (row t).tail

/-- The producers of a stake table, with the first words of their VRF outputs as drawn. -/
def producersOf (hs os : List Nat) (ω : Draw) : List Producer :=
  keysOf true hs (fun t => ω.honest.getD t []) ++ keysOf false os (fun t => ω.off.getD t [])

/-- Some key wins with the slot's words `x`. -/
def anyWins (total : Nat) : List Nat → List Nat → Bool
  | [], _ => false
  | s :: ss, x => decide (x.headD (2 ^ 64 - 1) % 2 ^ 64 < thresholdValue s total) || anyWins total ss x.tail

theorem wins_firstWord (v s total : Nat) :
    wins (firstWord v) s total = decide (v % 2 ^ 64 < thresholdValue s total) := by
  simp [wins, firstWord]

theorem any_keysOf (b b' : Bool) (total t : Nat) : ∀ (ss : List Nat) (row : Nat → List Nat),
    (keysOf b ss row).any (fun q => q.honest == b' && wins (q.vrf t) q.stake total) =
      ((b == b') && anyWins total ss (row t)) := by
  intro ss
  induction ss with
  | nil => intro row; simp [keysOf, anyWins]
  | cons s ss ih =>
    intro row
    simp only [keysOf, anyWins, List.any_cons, ih, wins_firstWord]
    cases (b == b') <;> simp

/-- The slots won are read from the draw: slot `t` from the words of slot `t`. -/
theorem won_producersOf (hs os : List Nat) (ω : Draw) (total : Nat) (b : Bool) (t : Nat) :
    won (producersOf hs os ω) total b t =
      if b then anyWins total hs (ω.honest.getD t []) else anyWins total os (ω.off.getD t []) := by
  simp only [won, producersOf, List.any_append, any_keysOf]
  cases b <;> simp

theorem anyWins_nil (total : Nat) (ss : List Nat) : anyWins total ss [] = false := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have := threshold_lt s total
    simp only [anyWins, List.headD_nil, List.tail_nil, ih, Bool.or_false]
    exact decide_eq_false (by omega)

/-- **A slot at or past the horizon of the draw is won by nobody.** -/
theorem won_undrawn {kh ko N : Nat} {ω : Draw} (hω : ω ∈ draws kh ko N) (hs os : List Nat) (total : Nat) (b : Bool)
    {t : Nat} (ht : N ≤ t) : won (producersOf hs os ω) total b t = false := by
  have hl : ω.honest.length = N ∧ ω.off.length = N := by
    simp only [draws, List.mem_flatMap, List.mem_map] at hω
    obtain ⟨x, hx, y, hy, rfl⟩ := hω
    exact ⟨length_of_mem_seqs hx, length_of_mem_seqs hy⟩
  have e1 : ω.honest.getD t [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have e2 : ω.off.getD t [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [won_producersOf, e1, e2]
  simp [anyWins_nil]

/-! ## Counting the draws -/

theorem length_slotDraws (k : Nat) : (slotDraws k).length = (2 ^ 64) ^ k := by
  simp [slotDraws, length_seqs, words]

theorem length_draws (kh ko N : Nat) : (draws kh ko N).length = (tables kh N).length * (tables ko N).length := by
  rw [length_eq_sumOver, draws, sumOver_flatMap]
  simp only [← length_eq_sumOver, List.length_map, sumOver_const]

theorem mem_draws {kh ko N : Nat} {ω : Draw} (h : ω ∈ draws kh ko N) : ω.honest.length = N ∧ ω.off.length = N := by
  simp only [draws, List.mem_flatMap, List.mem_map] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨length_of_mem_seqs hx, length_of_mem_seqs hy⟩

/-- A sum over the draws of a product, one factor for each side of the table. -/
theorem sumOver_draws (kh ko N : Nat) (F G : List (List Nat) → Nat) :
    sumOver (draws kh ko N) (fun ω => F ω.honest * G ω.off) = sumOver (tables kh N) F * sumOver (tables ko N) G := by
  simp only [draws, sumOver_flatMap, sumOver_map, sumOver_mul_left, sumOver_mul_right]

theorem tables_pos (k N : Nat) : 0 < (tables k N).length := by
  rw [tables, length_seqs, length_slotDraws]
  exact Nat.pow_pos (Nat.pow_pos (by decide))

theorem draws_pos (kh ko N : Nat) : 0 < (draws kh ko N).length := by
  rw [length_draws]; exact Nat.mul_pos (tables_pos _ _) (tables_pos _ _)

theorem countP_add_countP_not {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.countP_cons, List.length_cons]; cases p x <;> simp <;> omega

/-- Of the words below `n`, those not below `T`. -/
theorem countP_range_not_lt (n T : Nat) : ∀ m, m ≤ n →
    (List.range m).countP (fun v => !decide (v % n < T)) = m - T := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.countP_append, ih (by omega), List.countP_cons, List.countP_nil,
      Nat.mod_eq_of_lt (by omega)]
    by_cases h : m < T <;> simp [h] <;> omega

/-- The chance that no key wins a slot is the product of the chances that each one misses. -/
def missProd (total : Nat) (ss : List Nat) : Nat := (ss.map fun s => missValue s total).foldr (· * ·) 1

theorem ind_not_or (a b : Bool) : (if (!(a || b)) = true then 1 else 0) =
    (if (!a) = true then 1 else 0) * (if (!b) = true then 1 else 0) := by cases a <;> cases b <;> rfl

theorem misses_slotDraws (total : Nat) (ss : List Nat) :
    (slotDraws ss.length).countP (fun x => !anyWins total ss x) = missProd total ss := by
  induction ss with
  | nil => simp [slotDraws, seqs, anyWins, missProd]
  | cons s ss ih =>
    have split : ∀ (v : Nat) (x : List Nat), (if (!anyWins total (s :: ss) (v :: x)) = true then 1 else 0) =
        (if (!decide (v % 2 ^ 64 < thresholdValue s total)) = true then 1 else 0) *
          (if (!anyWins total ss x) = true then 1 else 0) := by
      intro v x
      simp only [anyWins, List.headD_cons, List.tail_cons]
      exact ind_not_or _ _
    rw [countP_eq_sumOver] at ih ⊢
    rw [List.length_cons, slotDraws, sumOver_seqs_succ]
    simp only [split, sumOver_mul_left]
    rw [sumOver_mul_right, ← slotDraws, ih, ← countP_eq_sumOver, words,
      countP_range_not_lt (2 ^ 64) _ _ (Nat.le_refl _)]
    simp [missProd, missValue]

theorem wins_add_misses (total : Nat) (ss : List Nat) :
    (slotDraws ss.length).countP (anyWins total ss) + missProd total ss = (slotDraws ss.length).length := by
  rw [← misses_slotDraws]; exact countP_add_countP_not _ _

/-! ## The keys off the rules -/

/-- **However the stake off the rules is split into keys, it wins a slot no more often than one key holding a bound
`B` on all of it.** -/
theorem off_odds {os : List Nat} {total B : Nat} (hsum : os.sum ≤ B) (hB : B ≤ total) :
    (slotDraws os.length).countP (anyWins total os) * 2 ^ 64 ≤
      thresholdValue B total * (slotDraws os.length).length := by
  have h1 := split_list_never_gains os (Nat.le_trans hsum hB)
  have h2 := missValue_anti hsum hB
  have h3 := wins_add_misses total os
  have h4 := threshold_lt B total
  rw [length_slotDraws] at h3 ⊢
  change (2 ^ 64) ^ os.length * missValue os.sum total ≤ 2 ^ 64 * missProd total os at h1
  have h5 : (2 ^ 64) ^ os.length * missValue B total ≤ (2 ^ 64) ^ os.length * missValue os.sum total :=
    Nat.mul_le_mul_left _ h2
  have h6 : (2 ^ 64) ^ os.length * 2 ^ 64 =
      (2 ^ 64) ^ os.length * thresholdValue B total + (2 ^ 64) ^ os.length * missValue B total := by
    rw [← Nat.mul_add]; unfold missValue; congr 1; omega
  generalize (2 ^ 64) ^ os.length = u at *
  generalize (slotDraws os.length).countP (anyWins total os) = n at *
  generalize missProd total os = M at *
  subst h3
  rw [Nat.add_mul] at h6
  rw [Nat.mul_comm (thresholdValue B total)]
  grind

/-! ## The honest keys -/

/-- One key: its misses against `2^(-units / 2^32)`, with the slack. -/
theorem key_miss_le {s total : Nat} (h : s ≤ total) :
    missValue s total * (2 ^ 128) ^ units s total ≤ unitMiss ^ units s total * (2 ^ 64 + 320) := by
  rcases Nat.eq_zero_or_pos (units s total) with h0 | hpos
  · rw [missValue_of_no_units h0, h0]; simp
  · have hq := units_lt h
    rw [missValue_of_units h hpos]
    have n1 := (missWord_near hq).1
    have n2 := miss_ge (Nat.le_of_lt hq)
    generalize units s total = q at *
    generalize (2 ^ 128) ^ q = D at *
    generalize unitMiss ^ q = U at *
    rw [Nat.add_mul, Nat.mul_add]
    omega

/-- The parts of `2^32` the keys hold between them, each key rounded down. -/
def unitsOf (total : Nat) (ss : List Nat) : Nat := (ss.map fun s => units s total).sum

theorem missProd_le {total : Nat} : ∀ {ss : List Nat}, ss.sum ≤ total →
    missProd total ss * (2 ^ 128) ^ unitsOf total ss ≤ unitMiss ^ unitsOf total ss * (2 ^ 64 + 320) ^ ss.length := by
  intro ss
  induction ss with
  | nil => intro _; simp [missProd, unitsOf]
  | cons s ss ih =>
    intro h
    simp only [List.sum_cons] at h
    have h1 := key_miss_le (s := s) (total := total) (by omega)
    have h2 := ih (by omega)
    simp only [missProd, unitsOf, List.map_cons, List.foldr_cons, List.sum_cons, List.length_cons] at h2 ⊢
    generalize (2 ^ 64 + 320 : Nat) = A at *
    generalize (2 ^ 128 : Nat) = D at *
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_succ]
    calc missValue s total * _ * (D ^ units s total * D ^ _)
        = missValue s total * D ^ units s total * (_ * D ^ _) := by ac_rfl
      _ ≤ unitMiss ^ units s total * A * (unitMiss ^ _ * A ^ ss.length) := Nat.mul_le_mul h1 h2
      _ = _ := by ac_rfl

theorem bernoulli_le (a b : Nat) : ∀ k, (a + b) ^ k * (a - k * b) ≤ a ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge a ((k + 1) * b) with hlt | hge
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]; simp
    · obtain ⟨r, hr⟩ : ∃ r, a = (k + 1) * b + r := ⟨a - (k + 1) * b, by omega⟩
      have e1 : a - (k + 1) * b = r := by omega
      have e2 : a - k * b = r + b := by rw [hr, Nat.add_mul]; omega
      rw [e1]
      rw [e2] at ih
      have hra : b * r ≤ a * b := by rw [Nat.mul_comm a b]; exact Nat.mul_le_mul_left _ (by omega)
      calc (a + b) ^ (k + 1) * r = (a + b) ^ k * (a * r + b * r) := by rw [Nat.pow_succ]; grind
        _ ≤ (a + b) ^ k * (a * r + a * b) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hra _)
        _ = a * ((a + b) ^ k * (r + b)) := by grind
        _ ≤ a * a ^ (k + 1) := Nat.mul_le_mul_left _ ih
        _ = a ^ (k + 1 + 1) := by rw [Nat.pow_succ a (k + 1), Nat.mul_comm]

theorem pow_ratio_anti {u D q q' : Nat} (hu : u ≤ D) (h : q ≤ q') : u ^ q' * D ^ q ≤ u ^ q * D ^ q' := by
  obtain ⟨e, rfl⟩ : ∃ e, q' = q + e := ⟨q' - q, by omega⟩
  rw [Nat.pow_add, Nat.pow_add]
  calc u ^ q * u ^ e * D ^ q = u ^ q * D ^ q * u ^ e := by ac_rfl
    _ ≤ u ^ q * D ^ q * D ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu e)
    _ = u ^ q * (D ^ q * D ^ e) := Nat.mul_assoc _ _ _

/-- **The honest keys miss a slot with chance at most `(missWord Q₀ + 23) / (2^64 - 320 · keys)`**, when they hold
`Q₀` parts of `2^32` between them. -/
theorem honest_miss_le {hs : List Nat} {total Q₀ : Nat} (hsum : hs.sum ≤ total) (hQ : Q₀ ≤ unitsOf total hs)
    (hQ₀ : Q₀ < 2 ^ 32) :
    missProd total hs * (2 ^ 64 - 320 * hs.length) ≤ (2 ^ 64) ^ hs.length * (missWord Q₀ + 23) := by
  have h1 := missProd_le hsum
  have h2 := bernoulli_le (2 ^ 64) 320 hs.length
  have h3 := pow_ratio_anti (D := 2 ^ 128) unitMiss_le hQ
  have h4 := (missWord_near hQ₀).2
  have ha : 0 < (2 : Nat) ^ 64 := by decide
  have hD : 0 < (2 : Nat) ^ 128 := by decide
  rw [Nat.mul_comm hs.length 320] at h2
  generalize unitsOf total hs = Q at *
  generalize missProd total hs = M at *
  generalize hs.length = k at *
  generalize (2 : Nat) ^ 128 = D at *
  generalize (2 : Nat) ^ 64 = a at *
  rw [Nat.pow_succ] at h2
  have hpos : 0 < D ^ Q * D ^ Q₀ * a := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hD) (Nat.pow_pos hD)) ha
  apply Nat.le_of_mul_le_mul_right _ hpos
  generalize D ^ Q = DQ at *
  generalize D ^ Q₀ = D0 at *
  generalize unitMiss ^ Q = UQ at *
  generalize unitMiss ^ Q₀ = U0 at *
  generalize missWord Q₀ + 23 = w at *
  generalize (a + 320) ^ k = AB at *
  generalize a ^ k = ak at *
  generalize a - 320 * k = r at *
  calc M * r * (DQ * D0 * a) = M * DQ * (r * D0 * a) := by ac_rfl
    _ ≤ UQ * AB * (r * D0 * a) := Nat.mul_le_mul_right _ h1
    _ = AB * r * (UQ * D0 * a) := by ac_rfl
    _ ≤ ak * a * (UQ * D0 * a) := Nat.mul_le_mul_right _ h2
    _ = ak * a * a * (UQ * D0) := by ac_rfl
    _ ≤ ak * a * a * (U0 * DQ) := Nat.mul_le_mul_left _ h3
    _ = ak * a * DQ * (U0 * a) := by ac_rfl
    _ ≤ ak * a * DQ * (w * D0) := Nat.mul_le_mul_left _ h4
    _ = ak * w * (DQ * D0 * a) := by ac_rfl

/-- **The honest keys win a slot with chance at least `1 - (missWord Q₀ + 23) / (2^64 - 320 K)`**, for at most `K`
keys holding `Q₀` parts of `2^32` between them. -/
theorem honest_odds_lo {hs : List Nat} {total Q₀ K : Nat} (hsum : hs.sum ≤ total) (hQ : Q₀ ≤ unitsOf total hs)
    (hQ₀ : Q₀ < 2 ^ 32) (hK : hs.length ≤ K) :
    (2 ^ 64 - 320 * K - (missWord Q₀ + 23)) * (slotDraws hs.length).length ≤
      (slotDraws hs.length).countP (anyWins total hs) * (2 ^ 64 - 320 * K) := by
  have h1 := honest_miss_le hsum hQ hQ₀
  have h2 := wins_add_misses total hs
  have h3 : 2 ^ 64 - 320 * K ≤ 2 ^ 64 - 320 * hs.length := by omega
  rw [length_slotDraws] at h2 ⊢
  generalize (2 ^ 64) ^ hs.length = u at *
  generalize (slotDraws hs.length).countP (anyWins total hs) = n at *
  generalize missProd total hs = M at *
  generalize missWord Q₀ + 23 = w at *
  have h4 : M * (2 ^ 64 - 320 * K) ≤ u * w := Nat.le_trans (Nat.mul_le_mul_left _ h3) h1
  generalize 2 ^ 64 - 320 * K = DP at *
  subst h2
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_comm DP n, Nat.mul_comm DP M, Nat.mul_comm w]
  omega

/-- The honest keys win a slot no more often than one key with the whole stake. -/
theorem honest_odds_hi {hs : List Nat} {total : Nat} (hsum : hs.sum ≤ total) :
    (slotDraws hs.length).countP (anyWins total hs) * 2 ^ 64 ≤
      thresholdOfUnits (2 ^ 32 - 1) * (slotDraws hs.length).length := by
  refine Nat.le_trans (off_odds hsum (Nat.le_refl _)) (Nat.mul_le_mul_right _ ?_)
  have hq := units_lt (Nat.le_refl total)
  rcases Nat.eq_or_lt_of_le (show units total total ≤ 2 ^ 32 - 1 by omega) with e | e
  · rw [thresholdValue, e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (thresholdOfUnits_strict e (by decide))

/-! ## From a fraction of the stake -/

theorem add_div_le (x y d : Nat) (hd : 0 < d) : (x + y) / d ≤ x / d + y / d + 1 := by
  have h1 := Nat.lt_div_mul_add (a := x) hd
  have h2 := Nat.lt_div_mul_add (a := y) hd
  have h3 : x + y < d * (x / d + y / d + 2) := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.add_mul]; omega
  have := Nat.div_lt_of_lt_mul h3
  omega

theorem units_add_le (a b total : Nat) : units (a + b) total ≤ units a total + units b total + 1 := by
  unfold units
  rw [Nat.add_mul]
  exact add_div_le _ _ _ (Nat.succ_pos _)

/-- Rounding each key down costs at most one part a key. -/
theorem units_sum_le (total : Nat) (ss : List Nat) : units ss.sum total ≤ unitsOf total ss + ss.length := by
  induction ss with
  | nil => simp [units_zero]
  | cons s ss ih =>
    have := units_add_le s ss.sum total
    simp only [unitsOf, List.sum_cons, List.map_cons, List.length_cons] at ih ⊢
    omega

/-- A holder of `num / den` of a total of at least `2^32 - 1` has that fraction of the `2^32` parts, less one. -/
theorem units_of_share {H total num den : Nat} (h : num * total ≤ den * H) (hnd : num ≤ den) (hden : 0 < den)
    (large : 2 ^ 32 ≤ total + 1) : num * 2 ^ 32 / den ≤ units H total + 1 := by
  unfold units
  generalize (2 : Nat) ^ 32 = W at *
  rcases Nat.eq_zero_or_pos (num * W / den) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨r, hr⟩ : ∃ r, num * W / den = r + 1 := ⟨num * W / den - 1, by omega⟩
  rw [hr]
  refine Nat.succ_le_succ ?_
  rw [Nat.le_div_iff_mul_le (show 0 < total + 1 by omega)]
  have e1 : (r + 1) * den ≤ num * W := hr ▸ Nat.div_mul_le_self _ _
  have e2 : num * W ≤ den * (total + 1) := Nat.mul_le_mul hnd large
  have e3 : (r + 1) * den * (total + 1) ≤ num * W * (total + 1) := Nat.mul_le_mul_right _ e1
  have e4 : num * total * W ≤ den * H * W := Nat.mul_le_mul_right _ h
  have key : r * (total + 1) * den + den * (total + 1) ≤ num * total * W + den * (total + 1) :=
    calc r * (total + 1) * den + den * (total + 1) = (r + 1) * den * (total + 1) := by grind
      _ ≤ num * W * (total + 1) := e3
      _ = num * total * W + num * W := by grind
      _ ≤ num * total * W + den * (total + 1) := Nat.add_le_add_left e2 _
  apply Nat.le_of_mul_le_mul_right _ hden
  calc r * (total + 1) * den ≤ num * total * W := Nat.le_of_add_le_add_right key
    _ ≤ den * H * W := e4
    _ = H * W * den := by ac_rfl

/-- A holder of at most `num / den` of the total has at most that fraction of the `2^32` parts. -/
theorem units_le_of_share {A total num den : Nat} (h : A * den ≤ num * total) (hden : 0 < den) :
    units A total ≤ num * 2 ^ 32 / den := by
  unfold units
  rw [Nat.le_div_iff_mul_le hden]
  have h1 : A * 2 ^ 32 / (total + 1) * (total + 1) ≤ A * 2 ^ 32 := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos total)
  calc A * 2 ^ 32 / (total + 1) * den * (total + 1) = A * 2 ^ 32 / (total + 1) * (total + 1) * den := by ac_rfl
    _ ≤ A * 2 ^ 32 * den := Nat.mul_le_mul_right _ h1
    _ = A * den * 2 ^ 32 := by ac_rfl
    _ ≤ num * total * 2 ^ 32 := Nat.mul_le_mul_right _ h
    _ ≤ num * 2 ^ 32 * (total + 1) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- **The stake table.** The keys that follow the rules hold at least `num / den` of `total`; there are at most `K` of
them; the stakes are within `total`, which is at least `2^32 - 1`. Nothing is asked of the keys off the rules. -/
structure Share (hs os : List Nat) (total num den K : Nat) : Prop where
  within : hs.sum + os.sum ≤ total
  honest : num * total ≤ den * hs.sum
  keys : hs.length ≤ K
  large : 2 ^ 32 ≤ total + 1

/-- **The odds of a slot.** Some honest key wins with chance in `[PL / DP, PH / DP]`; some key off the rules with
chance at most `PA / DA`. -/
structure SlotOdds (hs os : List Nat) (total PL PH DP PA DA : Nat) : Prop where
  lo : PL * (slotDraws hs.length).length ≤ (slotDraws hs.length).countP (anyWins total hs) * DP
  hi : (slotDraws hs.length).countP (anyWins total hs) * DP ≤ PH * (slotDraws hs.length).length
  hPH : PH ≤ DP
  off : (slotDraws os.length).countP (anyWins total os) * DA ≤ PA * (slotDraws os.length).length
  hPA : PA ≤ DA

/-- The parts of `2^32` at most `K` honest keys with `num / den` of the stake are sure to hold between them. -/
def shareUnits (num den K : Nat) : Nat := num * 2 ^ 32 / den - 1 - K

/-- **The odds from the stake table.** -/
theorem Share.odds {hs os : List Nat} {total num den K : Nat} (sh : Share hs os total num den K)
    (hnum : 0 < num) (hnd : num ≤ den) (hK : thresholdOfUnits (2 ^ 32 - 1) ≤ 2 ^ 64 - 320 * K) :
    SlotOdds hs os total (2 ^ 64 - 320 * K - (missWord (shareUnits num den K) + 23)) (thresholdOfUnits (2 ^ 32 - 1))
      (2 ^ 64 - 320 * K) (thresholdOfUnits ((den - num) * 2 ^ 32 / den)) (2 ^ 64) := by
  have hden : 0 < den := by omega
  have hQ : shareUnits num den K ≤ unitsOf total hs := by
    have h1 := units_of_share sh.honest hnd hden sh.large
    have h2 := units_sum_le total hs
    have h3 := sh.keys
    unfold shareUnits; omega
  have hQ₀ : shareUnits num den K < 2 ^ 32 := by
    have : num * 2 ^ 32 / den ≤ 2 ^ 32 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hnd)
    unfold shareUnits; omega
  have hoff : os.sum * den ≤ (den - num) * total := by
    have h1 := sh.within
    have h2 := sh.honest
    have h3 : os.sum * den + hs.sum * den ≤ total * den := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul, Nat.mul_comm den total]
    rw [Nat.mul_comm den hs.sum] at h2
    omega
  have hqa : (den - num) * 2 ^ 32 / den < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (by omega) (by decide))
  have hsum : os.sum ≤ total := by have := sh.within; omega
  refine ⟨honest_odds_lo (by have := sh.within; omega) hQ hQ₀ sh.keys, ?_, hK, ?_, Nat.le_of_lt (by
    unfold thresholdOfUnits slack; split <;> omega)⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (honest_odds_hi (by have := sh.within; omega))
  · refine Nat.le_trans (off_odds (Nat.le_refl _) hsum) (Nat.mul_le_mul_right _ ?_)
    have hu := units_le_of_share hoff hden
    rw [thresholdValue]
    rcases Nat.eq_or_lt_of_le hu with e | e
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (thresholdOfUnits_strict e hqa)

#assert_std_axioms won_producersOf won_undrawn misses_slotDraws off_odds honest_odds_lo honest_odds_hi Share.odds

end PanZk.Zkvm.Samasika
