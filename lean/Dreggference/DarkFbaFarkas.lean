-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Sealed `Dark FBA` Walrasian Clearing, Opcode 1/2 FIFO & Farkas LP Optimality

Mechanizes the exact shipped `#![no_std]` Solana SBF uniform-price frequent batch auction verifier
in `crates/dreggference-darkfba/src/lib.rs` (`STATE_SIZE = 77`, `MAX_ORDERS = 2000`, `64`-tick
`FBA1` wire book, `first_cross`, `best_volume`, `price = dual` for nonempty batches, FIFO marginal
fills for `opcode 1` and `opcode 2`) AND bridges it directly to general `N`-order Farkas LP Strong
Duality:

1. **Exact `FBA1` Wire Layout (`fbaState_encoded_length`)**:
   77-byte `FBA1` batch state account layout matching `dreggference-darkfba/src/lib.rs:12,101-112`.
2. **Walrasian Clearing Equilibrium (`first_cross_walrasian_equilibrium`)**:
   Proves for EVERY 64-tick order book that `firstCross book < 64` always exists, satisfies
   `supply book (firstCross book) ≥ demand book (firstCross book + 1)` with strict minimality,
   and attains `bestVolume book = min (supply book (firstCross book)) (demand book (firstCross book))`.
3. **Opcode 2 FIFO Reconstruction Soundness (`opcode2_fifo_satisfies_shipped_loop`)**:
   Proves that `opcode 2`'s compact 2-counter FIFO fill reconstructor (`lib.rs:177-215`) always
   satisfies `verify`'s box bounds, individual rationality, strict-ITM/OTM complementary slackness,
   and `marginal_closed` FIFO prefix priority, plus `fifo_strict_itm_full` & `fifo_marginal_exhausted_zeros_tail`.
4. **Farkas Strong Duality & Direct Bridge to Shipped SBF Verifier
   (`market_clears_exact`, `individual_rationality_of_farkas`, `strict_in_the_money_fully_filled`,
    `farkas_certified_global_surplus_optimal`, `shipped_darkfba_farkas_optimal`)**:
   Constructs canonical non-negative Farkas dual multipliers `(u_i, v_i)` from ANY clearing accepted
   by `verifyShippedClearing` (`dreggference-darkfba/src/lib.rs:25-87`), proving exact base/quote
   conservation, individual rationality, strict-ITM 100% full fill, and global welfare optimality
   (no strictly higher-surplus primal-feasible allocation exists).
5. **Adversarial MEV Underfill Falsifier (`omitting_dual_nonnegativity_allows_mev_underfill`)**:
   Constructively proves that dropping dual non-negativity (`v_i ≥ 0`) allows a malicious matcher
   to underfill a strictly in-the-money buyer (`tick 50 > dual 40`) to fill its own at-the-money
   order and extract `1,000` units of MEV while degrading welfare from `2,000` to `1,000`, whereas
   both `ValidFarkasClearing` and `verifyShippedClearing` strictly reject every underfilling witness.
-/

namespace Dreggference.DarkFbaFarkas

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Deployed `dreggference-darkfba` Constants & Exact `FBA1` Wire Layout -/

def fbaStateSize     : Nat := 77
def fbaEmptyTick     : Nat := 64

/-- Exact `FBA1` 77-byte account state (`dreggference-darkfba/src/lib.rs:12,101-112,148-155`). -/
structure FbaBatchState where
  magic : Vector UInt8 4
  numOrders : UInt16
  bookRoot : Digest32
  settled : UInt8
  price : UInt8
  dual : UInt8
  volume : UInt32
  fillRoot : Digest32

def encodeFbaState (s : FbaBatchState) : List UInt8 :=
  s.magic.toList ++ leBytes s.numOrders.toNat 2 ++ s.bookRoot.toList ++
  [s.settled, s.price, s.dual] ++ leBytes s.volume.toNat 4 ++ s.fillRoot.toList

theorem fbaState_encoded_length (s : FbaBatchState) :
    (encodeFbaState s).length = fbaStateSize := by
  simp [encodeFbaState, leBytes_length, fbaStateSize]

/-! ## 2. Shipped 64-Tick Order Book, Supply/Demand Curves & Walrasian `first_cross` -/

/-- Exact 3-byte wire order (`dreggference-darkfba/src/lib.rs:36-44`). -/
structure FbaOrder where
  buy : Bool
  tick : Fin 64
  quantity : UInt16
  deriving DecidableEq, Repr

def lots (book : List FbaOrder) (accept : FbaOrder → Bool) : Nat :=
  ((book.filter accept).map fun o => o.quantity.toNat).sum

def supply (book : List FbaOrder) (t : Nat) : Nat :=
  lots book fun o => !o.buy && decide (o.tick.val ≤ t)

def demand (book : List FbaOrder) (t : Nat) : Nat :=
  lots book fun o => o.buy && decide (t ≤ o.tick.val)

theorem lots_mono (book : List FbaOrder) (p q : FbaOrder → Bool)
    (hImp : ∀ o, p o = true → q o = true) :
    lots book p ≤ lots book q := by
  induction book with
  | nil => simp [lots]
  | cons o rest ih =>
    unfold lots at ih ⊢
    cases hp : p o with
    | false =>
      cases hq : q o with
      | false => simpa [List.filter_cons, hp, hq] using ih
      | true =>
        simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
    | true =>
      have hq : q o = true := hImp o hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem supply_mono (book : List FbaOrder) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    supply book t₁ ≤ supply book t₂ := by
  apply lots_mono
  intro o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
  exact ⟨ho.1, Nat.le_trans ho.2 h⟩

theorem demand_anti (book : List FbaOrder) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    demand book t₂ ≤ demand book t₁ := by
  apply lots_mono
  intro o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
  exact ⟨ho.1, Nat.le_trans h ho.2⟩

theorem demand_ge_64_eq_zero (book : List FbaOrder) {t : Nat} (ht : 64 ≤ t) :
    demand book t = 0 := by
  induction book with
  | nil => simp [demand, lots]
  | cons o rest ih =>
    have hLt : o.tick.val < 64 := o.tick.isLt
    have hNot : ¬ (t ≤ o.tick.val) := by omega
    unfold demand lots at ih ⊢
    simp [hNot, ih]

/-- Maximum crossing volume over ticks `0..63` (`dreggference-darkfba/src/lib.rs:73-76`). -/
def bestVolumeAux (book : List FbaOrder) : Nat → Nat
  | 0 => 0
  | n + 1 => max (bestVolumeAux book n) (min (supply book n) (demand book n))

def bestVolume (book : List FbaOrder) : Nat :=
  bestVolumeAux book 64

theorem bestVolumeAux_ge (book : List FbaOrder) :
    ∀ n t, t < n → min (supply book t) (demand book t) ≤ bestVolumeAux book n
  | 0, _, ht => by omega
  | n + 1, t, ht => by
    dsimp only [bestVolumeAux]
    by_cases hEq : t = n
    · subst hEq; exact Nat.le_max_right _ _
    · exact Nat.le_trans (bestVolumeAux_ge book n t (by omega)) (Nat.le_max_left _ _)

theorem bestVolumeAux_le (book : List FbaOrder) (bound : Nat) :
    ∀ n, (∀ t, t < n → min (supply book t) (demand book t) ≤ bound) →
      bestVolumeAux book n ≤ bound
  | 0, _ => Nat.zero_le _
  | n + 1, hAll => by
    dsimp only [bestVolumeAux]
    exact Nat.max_le.mpr ⟨bestVolumeAux_le book bound n (fun t ht => hAll t (by omega)),
      hAll n (by omega)⟩

/-- First crossing tick `t ∈ [0, 63]` where `supply book t ≥ demand book (t + 1)`
    (`dreggference-darkfba/src/lib.rs:78-80`). -/
def firstCrossFrom (book : List FbaOrder) : Nat → Nat → Nat
  | _, 0 => fbaEmptyTick
  | t, fuel + 1 =>
    if supply book t ≥ demand book (t + 1) then t
    else firstCrossFrom book (t + 1) fuel

def firstCross (book : List FbaOrder) : Nat :=
  firstCrossFrom book 0 64

/-- Shipped payment tick rule (`dreggference-darkfba/src/lib.rs:82`):
    nonempty batches clear at `price = dual`; zero-volume batches record `EMPTY = 64`. -/
def paymentTick (book : List FbaOrder) : Nat :=
  if bestVolume book = 0 then fbaEmptyTick else firstCross book

theorem firstCrossFrom_spec (book : List FbaOrder) :
    ∀ (fuel start : Nat),
      (∃ k, k < fuel ∧ supply book (start + k) ≥ demand book (start + k + 1)) →
      let d := firstCrossFrom book start fuel
      start ≤ d ∧ d < start + fuel ∧
      supply book d ≥ demand book (d + 1) ∧
      (∀ t, start ≤ t → t < d → supply book t < demand book (t + 1))
  | 0, _, ⟨_, hk, _⟩ => by omega
  | fuel + 1, start, ⟨k, hk, hSat⟩ => by
    dsimp only [firstCrossFrom]
    by_cases hNow : supply book start ≥ demand book (start + 1)
    · rw [ite_eq_left hNow]
      refine ⟨Nat.le_refl _, by omega, hNow, ?_⟩
      intro t h1 h2; omega
    · rw [ite_eq_right hNow]
      cases k with
      | zero =>
        simp only [Nat.add_zero] at hSat
        exact False.elim (hNow hSat)
      | succ k' =>
        have hExTail : ∃ m, m < fuel ∧ supply book (start + 1 + m) ≥ demand book (start + 1 + m + 1) :=
          ⟨k', by omega, by
            have h1 : start + 1 + k' = start + (k' + 1) := by omega
            rw [h1]; exact hSat⟩
        have ih := firstCrossFrom_spec book fuel (start + 1) hExTail
        refine ⟨by omega, by omega, ih.2.2.1, ?_⟩
        intro t hGe hLt
        by_cases htStart : t = start
        · subst htStart; omega
        · exact ih.2.2.2 t (by omega) hLt

/-- **Apex Theorem 3A — Walrasian Clearing Equilibrium of `first_cross`
    (`first_cross_walrasian_equilibrium`)**:
    For EVERY 64-tick order book `book`:
    1. `firstCross book < 64` ALWAYS exists (never falls off to `EMPTY = 64`);
    2. `supply book (firstCross book) ≥ demand book (firstCross book + 1)` and for every strictly
       lower tick `t < firstCross book`, `supply book t < demand book (t + 1)`;
    3. `firstCross book` ALWAYS achieves the exact maximum crossing volume:
       `bestVolume book = min (supply book (firstCross book)) (demand book (firstCross book))`! -/
theorem first_cross_walrasian_equilibrium (book : List FbaOrder) :
    let d := firstCross book
    d < 64 ∧
    supply book d ≥ demand book (d + 1) ∧
    (∀ t, t < d → supply book t < demand book (t + 1)) ∧
    bestVolume book = min (supply book d) (demand book d) := by
  have hEx63 : ∃ k, k < 64 ∧ supply book (0 + k) ≥ demand book (0 + k + 1) := by
    refine ⟨63, by decide, ?_⟩
    rw [show 0 + 63 + 1 = 64 from rfl, demand_ge_64_eq_zero book (Nat.le_refl 64)]
    exact Nat.zero_le _
  have hSpec := firstCrossFrom_spec book 64 0 hEx63
  dsimp only [firstCross]
  generalize hd : firstCrossFrom book 0 64 = d at hSpec ⊢
  rcases hSpec with ⟨_, hdLt, hCross, hMin⟩
  have hBestEq : bestVolume book = min (supply book d) (demand book d) := by
    apply Nat.le_antisymm
    · apply bestVolumeAux_le
      intro t ht
      by_cases hLt : t < d
      · have hSCross : supply book t < demand book (t + 1) := hMin t (Nat.zero_le t) hLt
        have hSLeSd : supply book t ≤ supply book d := supply_mono book (by omega)
        have hDLeD : demand book d ≤ demand book (t + 1) := demand_anti book (by omega)
        have hSLeDd : supply book t < demand book d := by
          have hPrev : supply book (d - 1) < demand book d := by
            have := hMin (d - 1) (Nat.zero_le _) (by omega)
            rwa [show d - 1 + 1 = d by omega] at this
          exact Nat.lt_of_le_of_lt (supply_mono book (by omega)) hPrev
        have hMinLeS : min (supply book t) (demand book t) ≤ supply book t := Nat.min_le_left _ _
        exact Nat.le_trans hMinLeS (Nat.le_min.mpr ⟨hSLeSd, by omega⟩)
      · by_cases hEq : t = d
        · subst hEq; exact Nat.le_refl _
        · have hGt : d + 1 ≤ t := by omega
          have hDtLe : demand book t ≤ demand book (d + 1) := demand_anti book hGt
          have hDtLeDd : demand book t ≤ demand book d := demand_anti book (by omega)
          have hDtLeSd : demand book t ≤ supply book d := Nat.le_trans hDtLe hCross
          exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_min.mpr ⟨hDtLeSd, hDtLeDd⟩)
    · exact bestVolumeAux_ge book 64 d hdLt
  exact ⟨by omega, hCross, fun t ht => hMin t (Nat.zero_le t) ht, hBestEq⟩

/-! ## 3. Exact Shipped `verify` & Opcode 2 FIFO Reconstructor (`dreggference-darkfba/src/lib.rs`) -/

/-- Per-order loop predicate matching `dreggference-darkfba/src/lib.rs:35-65` line for line:
    checks `fill ≤ qty`, individual rationality (`LIMIT`), strict slackness (`SLACK`), and
    FIFO `marginal_closed` progression (`Custom(6)`). -/
def verifyOrderLoop (price dual : Nat) :
    Bool → Bool → List FbaOrder → List UInt16 → Prop
  | _, _, [], [] => True
  | mcSell, mcBuy, o :: os, f :: fs =>
    f.toNat ≤ o.quantity.toNat ∧
    (f.toNat ≠ 0 →
      price ≠ fbaEmptyTick ∧
      (o.buy = true → price ≤ o.tick.val) ∧
      (o.buy = false → o.tick.val ≤ price)) ∧
    (if o.tick.val = dual then
      let mc := if o.buy then mcBuy else mcSell
      (mc = true → f.toNat = 0) ∧
      let mc' := mc || decide (f.toNat < o.quantity.toNat)
      verifyOrderLoop price dual
        (if o.buy then mcSell else mc') (if o.buy then mc' else mcBuy) os fs
    else
      f.toNat = (if (decide (o.tick.val > dual) == o.buy) then o.quantity.toNat else 0) ∧
      verifyOrderLoop price dual mcSell mcBuy os fs)
  | _, _, _, _ => False

/-- Exact fill-sum helpers on shipped `FbaOrder` / `UInt16` vectors. -/
def shippedSideFilled (buy : Bool) : List FbaOrder → List UInt16 → Nat
  | o :: os, f :: fs => (if o.buy == buy then f.toNat else 0) + shippedSideFilled buy os fs
  | _, _ => 0

/-- Full specification of `dreggference-darkfba/src/lib.rs::verify(orders, fills, price, dual)`. -/
def verifyShippedClearing (book : List FbaOrder) (fills : List UInt16)
    (price dual : Nat) : Prop :=
  price ≤ fbaEmptyTick ∧
  dual < fbaEmptyTick ∧
  verifyOrderLoop price dual false false book fills ∧
  shippedSideFilled false book fills = shippedSideFilled true book fills ∧
  paymentTick book = price ∧
  firstCross book = dual ∧
  bestVolume book = shippedSideFilled false book fills

/-- Opcode 2 deterministic FIFO fill reconstruction (`dreggference-darkfba/src/lib.rs:195-213`),
    returning `(reconstructedFills, remainingSell, remainingBuy)`. -/
def opcode2FifoReconstruct (dual : Nat) : Nat → Nat → List FbaOrder → List UInt16 × Nat × Nat
  | remS, remB, [] => ([], remS, remB)
  | remS, remB, o :: rest =>
    if o.tick.val = dual then
      if o.buy then
        let take := min remB o.quantity.toNat
        let (fs, rS, rB) := opcode2FifoReconstruct dual remS (remB - take) rest
        (UInt16.ofNat take :: fs, rS, rB)
      else
        let take := min remS o.quantity.toNat
        let (fs, rS, rB) := opcode2FifoReconstruct dual (remS - take) remB rest
        (UInt16.ofNat take :: fs, rS, rB)
    else
      let fill := if (decide (o.tick.val > dual) == o.buy) then o.quantity else 0
      let (fs, rS, rB) := opcode2FifoReconstruct dual remS remB rest
      (fill :: fs, rS, rB)

/-- Reconstructed fills are submitted to settlement only after both u32 marginal budgets reach zero. -/
def opcode2CheckedFills (dual : Nat) (sell buy : UInt32) (book : List FbaOrder) : Option (List UInt16) :=
  let result := opcode2FifoReconstruct dual sell.toNat buy.toNat book
  if result.2 = (0, 0) then some result.1 else none

theorem opcode2_accepted_budgets_exhausted {dual : Nat} {sell buy : UInt32} {book fills}
    (h : opcode2CheckedFills dual sell buy book = some fills) :
    (opcode2FifoReconstruct dual sell.toNat buy.toNat book).2 = (0, 0) := by
  dsimp only [opcode2CheckedFills] at h
  split at h
  · rename_i g
    exact g
  · cases h

theorem empty_book_clears_at_sentinel :
    opcode2CheckedFills 0 0 0 [] = some [] ∧ paymentTick [] = fbaEmptyTick ∧
    verifyOrderLoop fbaEmptyTick 0 false false [] [] := by
  exact ⟨rfl, rfl, trivial⟩

/-- Single-side FIFO fill slice matching the compact marginal allocation rule. -/
def fifoSide (buy : Bool) (d : Nat) : Nat → List FbaOrder → List Nat
  | _, [] => []
  | budget, o :: rest =>
    if o.buy != buy then 0 :: fifoSide buy d budget rest
    else if o.tick.val = d then
      let take := min budget o.quantity.toNat
      take :: fifoSide buy d (budget - take) rest
    else
      (if (decide (o.tick.val > d) == buy) then o.quantity.toNat else 0) :: fifoSide buy d budget rest

theorem fifo_strict_itm_full (book rest : List FbaOrder) (o : FbaOrder) (budget : Nat)
    (hTrades : bestVolume book ≠ 0) (hBuy : o.buy = true) (hItm : o.tick.val > paymentTick book) :
    (fifoSide true (firstCross book) budget (o :: rest)).head? = some o.quantity.toNat := by
  simp only [paymentTick, hTrades, ↓reduceIte] at hItm
  have hNe : o.tick.val ≠ firstCross book := Nat.ne_of_gt hItm
  simp [fifoSide, hBuy, hNe, hItm]

theorem fifo_marginal_exhausted_zeros_tail (d : Nat) (a b : FbaOrder) (rest : List FbaOrder)
    (budget : Nat) (ha : a.buy = true) (hb : b.buy = true)
    (hat : a.tick.val = d) (hbt : b.tick.val = d) (hShort : budget ≤ a.quantity.toNat) :
    (fifoSide true d budget (a :: b :: rest))[1]? = some 0 := by
  simp [fifoSide, ha, hb, hat, hbt, Nat.min_eq_left hShort]

private theorem uint16_toNat_ofNat_le {x : Nat} {q : UInt16} (h : x ≤ q.toNat) :
    (UInt16.ofNat x).toNat = x := by
  have hq : q.toNat < 65536 := q.toNat_lt
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- Reconstructed per-order fills satisfy the verification loop at price equal to
    the dual tick. This lemma concerns the individual fills before the remaining
    marginal budgets and aggregate volume are checked. -/
theorem opcode2_fifo_satisfies_shipped_loop (dual : Nat) (hDual : dual < fbaEmptyTick) :
    ∀ (book : List FbaOrder) (remS remB : Nat) (mcS mcB : Bool),
      (mcS = true → remS = 0) →
      (mcB = true → remB = 0) →
      verifyOrderLoop dual dual mcS mcB book (opcode2FifoReconstruct dual remS remB book).1
  | [], _, _, _, _, _, _ => trivial
  | o :: os, remS, remB, mcS, mcB, hMcS, hMcB => by
    dsimp only [opcode2FifoReconstruct]
    by_cases hTick : o.tick.val = dual
    · rw [ite_eq_left hTick]
      cases hBuy : o.buy with
      | true =>
        simp only [↓reduceIte]
        have hTakeLe : min remB o.quantity.toNat ≤ o.quantity.toNat := Nat.min_le_right _ _
        have hTakeNat : (UInt16.ofNat (min remB o.quantity.toNat)).toNat =
            min remB o.quantity.toNat := uint16_toNat_ofNat_le hTakeLe
        dsimp only [verifyOrderLoop]
        refine ⟨by rw [hTakeNat]; exact hTakeLe, ?_, ?_⟩
        · intro _
          refine ⟨Nat.ne_of_lt hDual, fun _ => by omega, fun hF => by rw [hBuy] at hF; cases hF⟩
        · rw [ite_eq_left hTick]
          simp only [hBuy, ↓reduceIte, hTakeNat]
          refine ⟨?_, ?_⟩
          · intro hMc
            have hZ := hMcB hMc
            simp [hZ]
          · apply opcode2_fifo_satisfies_shipped_loop dual hDual os remS
              (remB - min remB o.quantity.toNat) mcS
              (mcB || decide (min remB o.quantity.toNat < o.quantity.toNat)) hMcS
            intro hOr
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hOr
            rcases hOr with hOld | hLt
            · have hZ := hMcB hOld; omega
            · omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hTakeLe : min remS o.quantity.toNat ≤ o.quantity.toNat := Nat.min_le_right _ _
        have hTakeNat : (UInt16.ofNat (min remS o.quantity.toNat)).toNat =
            min remS o.quantity.toNat := uint16_toNat_ofNat_le hTakeLe
        dsimp only [verifyOrderLoop]
        refine ⟨by rw [hTakeNat]; exact hTakeLe, ?_, ?_⟩
        · intro _
          refine ⟨Nat.ne_of_lt hDual, (fun hT => by rw [hBuy] at hT; cases hT), (fun _ => by omega)⟩
        · rw [ite_eq_left hTick]
          simp only [hBuy, Bool.false_eq_true, ↓reduceIte, hTakeNat]
          refine ⟨?_, ?_⟩
          · intro hMc
            have hZ := hMcS hMc
            simp [hZ]
          · apply opcode2_fifo_satisfies_shipped_loop dual hDual os
              (remS - min remS o.quantity.toNat) remB
              (mcS || decide (min remS o.quantity.toNat < o.quantity.toNat)) mcB
            · intro hOr
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hOr
              rcases hOr with hOld | hLt
              · have hZ := hMcS hOld; omega
              · omega
            · exact hMcB
    · rw [ite_eq_right hTick]
      dsimp only [verifyOrderLoop]
      have hTail := opcode2_fifo_satisfies_shipped_loop dual hDual os remS remB mcS mcB hMcS hMcB
      by_cases hItm : (decide (o.tick.val > dual) == o.buy) = true
      · simp only [hItm, ↓reduceIte]
        refine ⟨Nat.le_refl _, ?_, ?_⟩
        · intro _
          refine ⟨Nat.ne_of_lt hDual, ?_, ?_⟩
          · intro hBuy
            simp only [hBuy, beq_iff_eq, decide_eq_true_eq] at hItm
            omega
          · intro hSell
            simp only [hSell, beq_iff_eq, decide_eq_false_iff_not] at hItm
            omega
        · rw [ite_eq_right hTick]
          exact ⟨by simp, hTail⟩
      · simp only [hItm, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.zero_le _, ?_, ?_⟩
        · intro hNe
          exact False.elim (hNe rfl)
        · rw [ite_eq_right hTick]
          exact ⟨by simp, hTail⟩

/-! ## 4. General `N`-Order Farkas LP Primal-Dual Theory -/

inductive Side where
  | sell
  | buy
  deriving DecidableEq, Repr

/-- A general integer-priced sealed limit order `(side, limitPrice, maxQty)`. -/
structure SealedOrder where
  side : Side
  limitPrice : Int
  maxQty : Int
  deriving DecidableEq, Repr

/-- Canonical embedding of a shipped 64-tick `FbaOrder` into `SealedOrder`. -/
def FbaOrder.toSealed (o : FbaOrder) : SealedOrder :=
  ⟨if o.buy then .buy else .sell, (o.tick.val : Int), (o.quantity.toNat : Int)⟩

/-- Per-order Farkas KKT witness `(fill, capDual u_i, floorDual v_i)`. -/
structure OrderFarkasWitness where
  fill : Int
  capDual : Int
  floorDual : Int
  deriving DecidableEq, Repr

/-- Reduced marginal surplus of `o` at uniform clearing price `pStar`:
    `p_i - p*` for a buy order, `p* - p_i` for a sell order. -/
def orderMargin (o : SealedOrder) (pStar : Int) : Int :=
  match o.side with
  | .buy  => o.limitPrice - pStar
  | .sell => pStar - o.limitPrice

/-- Declared welfare contribution of filling `f` units of order `o`:
    `+p_i * f` for a buyer, `-p_i * f` for a seller. -/
def orderSurplusTerm (o : SealedOrder) (f : Int) : Int :=
  match o.side with
  | .buy  => o.limitPrice * f
  | .sell => -(o.limitPrice * f)

/-- Signed base-token flow (`+f` to buyer, `-f` from seller). -/
def orderBaseFlow (o : SealedOrder) (f : Int) : Int :=
  match o.side with
  | .buy  => f
  | .sell => -f

/-- Signed quote-token payment at uniform clearing price `pStar`. -/
def orderQuoteFlow (o : SealedOrder) (pStar f : Int) : Int :=
  match o.side with
  | .buy  => pStar * f
  | .sell => -(pStar * f)

theorem orderQuoteFlow_eq_price_mul_baseFlow (o : SealedOrder) (pStar f : Int) :
    orderQuoteFlow o pStar f = pStar * orderBaseFlow o f := by
  cases h : o.side <;> simp [orderQuoteFlow, orderBaseFlow, h, Int.mul_neg]

theorem orderSurplusTerm_lagrangian_decomp (o : SealedOrder) (pStar f : Int) :
    orderSurplusTerm o f = orderQuoteFlow o pStar f + orderMargin o pStar * f := by
  cases h : o.side <;> simp only [orderSurplusTerm, orderQuoteFlow, orderMargin, h]
  · rw [Int.sub_mul]; omega
  · rw [Int.sub_mul]; omega

def buyFilled : List SealedOrder → List Int → Int
  | o :: os, f :: fs => (if o.side == .buy then f else 0) + buyFilled os fs
  | _, _ => 0

def sellFilled : List SealedOrder → List Int → Int
  | o :: os, f :: fs => (if o.side == .sell then f else 0) + sellFilled os fs
  | _, _ => 0

def netBaseFlow : List SealedOrder → List Int → Int
  | o :: os, f :: fs => orderBaseFlow o f + netBaseFlow os fs
  | _, _ => 0

def totalQuoteFlow (pStar : Int) : List SealedOrder → List Int → Int
  | o :: os, f :: fs => orderQuoteFlow o pStar f + totalQuoteFlow pStar os fs
  | _, _ => 0

def totalSurplus : List SealedOrder → List Int → Int
  | o :: os, f :: fs => orderSurplusTerm o f + totalSurplus os fs
  | _, _ => 0

def dualObjective : List SealedOrder → List OrderFarkasWitness → Int
  | o :: os, w :: ws => w.capDual * o.maxQty + dualObjective os ws
  | _, _ => 0

theorem netBaseFlow_eq_buy_sub_sell :
    ∀ (orders : List SealedOrder) (fills : List Int),
      netBaseFlow orders fills = buyFilled orders fills - sellFilled orders fills
  | [], _ => rfl
  | _ :: _, [] => rfl
  | o :: os, f :: fs => by
    simp only [netBaseFlow, buyFilled, sellFilled, netBaseFlow_eq_buy_sub_sell os fs]
    cases h : o.side <;> simp [orderBaseFlow, h] <;> omega

theorem totalQuoteFlow_eq_price_mul_netBaseFlow (pStar : Int) :
    ∀ (orders : List SealedOrder) (fills : List Int),
      totalQuoteFlow pStar orders fills = pStar * netBaseFlow orders fills
  | [], _ => by simp [totalQuoteFlow, netBaseFlow]
  | _ :: _, [] => by simp [totalQuoteFlow, netBaseFlow]
  | o :: os, f :: fs => by
    simp only [totalQuoteFlow, netBaseFlow, orderQuoteFlow_eq_price_mul_baseFlow,
      totalQuoteFlow_eq_price_mul_netBaseFlow pStar os fs, Int.mul_add]

def OrderBoxFeasible : List SealedOrder → List Int → Prop
  | [], [] => True
  | o :: os, f :: fs => 0 ≤ f ∧ f ≤ o.maxQty ∧ OrderBoxFeasible os fs
  | _, _ => False

def PrimalFeasible (orders : List SealedOrder) (fills : List Int) : Prop :=
  OrderBoxFeasible orders fills ∧ buyFilled orders fills = sellFilled orders fills

def ValidOrderFarkas (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) : Prop :=
  0 ≤ w.fill ∧ w.fill ≤ o.maxQty ∧
  0 ≤ w.capDual ∧ 0 ≤ w.floorDual ∧
  w.capDual - w.floorDual = orderMargin o pStar ∧
  w.capDual * (o.maxQty - w.fill) = 0 ∧
  w.floorDual * w.fill = 0

instance (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) :
    Decidable (ValidOrderFarkas o pStar w) := by
  unfold ValidOrderFarkas; infer_instance

def AllOrdersFarkasValid (pStar : Int) : List SealedOrder → List OrderFarkasWitness → Prop
  | [], [] => True
  | o :: os, w :: ws => ValidOrderFarkas o pStar w ∧ AllOrdersFarkasValid pStar os ws
  | _, _ => False

def decAllOrdersFarkasValid (pStar : Int) :
    (os : List SealedOrder) → (ws : List OrderFarkasWitness) → Decidable (AllOrdersFarkasValid pStar os ws)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse False.elim
  | _ :: _, [] => isFalse False.elim
  | o :: os, w :: ws =>
    let _ := decAllOrdersFarkasValid pStar os ws
    inferInstanceAs (Decidable (ValidOrderFarkas o pStar w ∧ AllOrdersFarkasValid pStar os ws))

instance (pStar : Int) (os : List SealedOrder) (ws : List OrderFarkasWitness) :
    Decidable (AllOrdersFarkasValid pStar os ws) :=
  decAllOrdersFarkasValid pStar os ws

def ValidFarkasClearing (orders : List SealedOrder) (pStar : Int)
    (witnesses : List OrderFarkasWitness) : Prop :=
  let fills := witnesses.map OrderFarkasWitness.fill
  0 ≤ pStar ∧
  AllOrdersFarkasValid pStar orders witnesses ∧
  buyFilled orders fills = sellFilled orders fills

instance (orders : List SealedOrder) (pStar : Int) (witnesses : List OrderFarkasWitness) :
    Decidable (ValidFarkasClearing orders pStar witnesses) := by
  unfold ValidFarkasClearing; infer_instance

/-- **Apex Theorem 3B — Exact Base & Quote Conservation (`market_clears_exact`)**. -/
theorem market_clears_exact (orders : List SealedOrder) (pStar : Int)
    (witnesses : List OrderFarkasWitness)
    (hValid : ValidFarkasClearing orders pStar witnesses) :
    let fills := witnesses.map OrderFarkasWitness.fill
    buyFilled orders fills = sellFilled orders fills ∧
    netBaseFlow orders fills = 0 ∧
    totalQuoteFlow pStar orders fills = 0 := by
  intro fills
  have hBal : buyFilled orders fills = sellFilled orders fills := hValid.2.2
  have hNet : netBaseFlow orders fills = 0 := by
    rw [netBaseFlow_eq_buy_sub_sell, hBal, Int.sub_self]
  have hQuote : totalQuoteFlow pStar orders fills = 0 := by
    rw [totalQuoteFlow_eq_price_mul_netBaseFlow, hNet, Int.mul_zero]
  exact ⟨hBal, hNet, hQuote⟩

/-- **Apex Theorem 3C — Individual Rationality & OTM Zero Fill (`individual_rationality_of_farkas`)**. -/
theorem individual_rationality_of_farkas {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) :
    (0 < w.fill → o.side = .buy → pStar ≤ o.limitPrice) ∧
    (0 < w.fill → o.side = .sell → o.limitPrice ≤ pStar) ∧
    (orderMargin o pStar < 0 → w.fill = 0) := by
  rcases h with ⟨hF0, _, hU0, hV0, hStat, _, hCompV⟩
  have hVZ : 0 < w.fill → w.floorDual = 0 := by
    intro hPos
    rcases Int.mul_eq_zero.mp hCompV with hv | hf
    · exact hv
    · omega
  refine ⟨?_, ?_, ?_⟩
  · intro hPos hBuy
    have hv := hVZ hPos
    unfold orderMargin at hStat
    rw [hBuy, hv] at hStat
    dsimp only [] at hStat
    omega
  · intro hPos hSell
    have hv := hVZ hPos
    unfold orderMargin at hStat
    rw [hSell, hv] at hStat
    dsimp only [] at hStat
    omega
  · intro hNeg
    by_cases hPos : 0 < w.fill
    · have hv := hVZ hPos; omega
    · omega

/-- **Apex Theorem 3D — Strict Price-Priority (`strict_in_the_money_fully_filled`)**. -/
theorem strict_in_the_money_fully_filled {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) :
    ((o.side = .buy ∧ pStar < o.limitPrice) → w.fill = o.maxQty) ∧
    ((o.side = .sell ∧ o.limitPrice < pStar) → w.fill = o.maxQty) := by
  rcases h with ⟨_, _, _, hV0, hStat, hCompU, _⟩
  constructor
  · rintro ⟨hBuy, hLt⟩
    unfold orderMargin at hStat
    rw [hBuy] at hStat
    dsimp only [] at hStat
    have hUPos : 0 < w.capDual := by omega
    rcases Int.mul_eq_zero.mp hCompU with hu | hq <;> omega
  · rintro ⟨hSell, hLt⟩
    unfold orderMargin at hStat
    rw [hSell] at hStat
    dsimp only [] at hStat
    have hUPos : 0 < w.capDual := by omega
    rcases Int.mul_eq_zero.mp hCompU with hu | hq <;> omega

theorem per_order_margin_le_dual {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) {f' : Int} (hf0 : 0 ≤ f') (hfq : f' ≤ o.maxQty) :
    orderMargin o pStar * f' ≤ w.capDual * o.maxQty := by
  rcases h with ⟨_, _, hU0, hV0, hStat, _, _⟩
  rw [← hStat, Int.sub_mul]
  have hvf : 0 ≤ w.floorDual * f' := Int.mul_nonneg hV0 hf0
  have huf : w.capDual * f' ≤ w.capDual * o.maxQty := Int.mul_le_mul_of_nonneg_left hfq hU0
  omega

theorem per_order_margin_eq_dual {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) :
    orderMargin o pStar * w.fill = w.capDual * o.maxQty := by
  rcases h with ⟨_, _, _, _, hStat, hCompU, hCompV⟩
  rw [← hStat, Int.sub_mul, hCompV, Int.sub_zero]
  have hDiff : w.capDual * o.maxQty - w.capDual * w.fill = 0 := by
    rw [← Int.mul_sub]; exact hCompU
  omega

theorem weak_duality_sum_bound (pStar : Int) :
    ∀ (orders : List SealedOrder) (witnesses : List OrderFarkasWitness) (altFills : List Int),
      AllOrdersFarkasValid pStar orders witnesses →
      OrderBoxFeasible orders altFills →
      totalSurplus orders altFills ≤ totalQuoteFlow pStar orders altFills + dualObjective orders witnesses
  | [], [], [], _, _ => by simp [totalSurplus, totalQuoteFlow, dualObjective]
  | [], _ :: _, _, hW, _ => by cases hW
  | _ :: _, [], _, hW, _ => by cases hW
  | _ :: _, _ :: _, [], _, hF => by cases hF
  | [], _, _ :: _, _, hF => by cases hF
  | o :: os, w :: ws, f' :: fs, hW, hF => by
    rcases hW with ⟨hw, hws⟩
    rcases hF with ⟨hf0, hfq, hfs⟩
    simp only [totalSurplus, totalQuoteFlow, dualObjective]
    rw [orderSurplusTerm_lagrangian_decomp o pStar f']
    have hHead := per_order_margin_le_dual hw hf0 hfq
    have hTail := weak_duality_sum_bound pStar os ws fs hws hfs
    omega

theorem strong_duality_sum_eq (pStar : Int) :
    ∀ (orders : List SealedOrder) (witnesses : List OrderFarkasWitness),
      AllOrdersFarkasValid pStar orders witnesses →
      let fills := witnesses.map OrderFarkasWitness.fill
      totalSurplus orders fills = totalQuoteFlow pStar orders fills + dualObjective orders witnesses
  | [], [], _ => rfl
  | [], _ :: _, hW => by cases hW
  | _ :: _, [], hW => by cases hW
  | o :: os, w :: ws, hW => by
    rcases hW with ⟨hw, hws⟩
    dsimp only [List.map, totalSurplus, totalQuoteFlow, dualObjective]
    rw [orderSurplusTerm_lagrangian_decomp o pStar w.fill, per_order_margin_eq_dual hw,
      strong_duality_sum_eq pStar os ws hws]
    omega

/-- **Apex Theorem 3E — Farkas Strong Duality & Global Welfare Optimality
    (`farkas_certified_global_surplus_optimal`)**:
    For ANY `N`-order book, a `ValidFarkasClearing` achieves Strong Duality
    (`totalSurplus orders fills = dualObjective orders witnesses`) and beats or ties EVERY
    primal-feasible balanced allocation `altFills` (`totalSurplus orders altFills ≤ totalSurplus orders fills`). -/
theorem farkas_certified_global_surplus_optimal
    (orders : List SealedOrder) (pStar : Int) (witnesses : List OrderFarkasWitness)
    (hCert : ValidFarkasClearing orders pStar witnesses) :
    let fills := witnesses.map OrderFarkasWitness.fill
    PrimalFeasible orders fills ∧
    totalSurplus orders fills = dualObjective orders witnesses ∧
    ∀ altFills : List Int,
      PrimalFeasible orders altFills →
      totalSurplus orders altFills ≤ totalSurplus orders fills := by
  intro fills
  have hCapBounds : ∀ (os : List SealedOrder) (ws : List OrderFarkasWitness),
      AllOrdersFarkasValid pStar os ws → OrderBoxFeasible os (ws.map OrderFarkasWitness.fill) := by
    intro os
    induction os with
    | nil =>
      intro ws hW; cases ws with
      | nil => trivial
      | cons _ _ => cases hW
    | cons o rest ih =>
      intro ws hW; cases ws with
      | nil => cases hW
      | cons w wrest => exact ⟨hW.1.1, hW.1.2.1, ih wrest hW.2⟩
  have hPrimal : PrimalFeasible orders fills := ⟨hCapBounds orders witnesses hCert.2.1, hCert.2.2⟩
  have hQuoteZ : totalQuoteFlow pStar orders fills = 0 :=
    (market_clears_exact orders pStar witnesses hCert).2.2
  have hStrong : totalSurplus orders fills = dualObjective orders witnesses := by
    have hs := strong_duality_sum_eq pStar orders witnesses hCert.2.1
    dsimp only [] at hs
    change totalSurplus orders fills = totalQuoteFlow pStar orders fills + dualObjective orders witnesses at hs
    rw [hQuoteZ, Int.zero_add] at hs
    exact hs
  refine ⟨hPrimal, hStrong, ?_⟩
  intro altFills hAlt
  have hAltQuoteZ : totalQuoteFlow pStar orders altFills = 0 := by
    rw [totalQuoteFlow_eq_price_mul_netBaseFlow, netBaseFlow_eq_buy_sub_sell, hAlt.2,
      Int.sub_self, Int.mul_zero]
  have hWeak := weak_duality_sum_bound pStar orders witnesses altFills hCert.2.1 hAlt.1
  rw [hAltQuoteZ, Int.zero_add, ← hStrong] at hWeak
  exact hWeak

/-! ## 5. Direct Bridge: Shipped `dreggference-darkfba` Verifier Implies Farkas Global Optimality -/

/-- Canonical Farkas primal-dual witness vector induced directly by a shipped `verify` acceptance
    at dual tick `dual`: `u_i = max(0, margin(o_i, dual))`, `v_i = max(0, -margin(o_i, dual))`. -/
def canonicalDualWitness (dual : Nat) (o : FbaOrder) (f : UInt16) : OrderFarkasWitness :=
  let m := orderMargin o.toSealed (dual : Int)
  ⟨(f.toNat : Int), max 0 m, max 0 (-m)⟩

def canonicalDualWitnesses (dual : Nat) : List FbaOrder → List UInt16 → List OrderFarkasWitness
  | o :: os, f :: fs => canonicalDualWitness dual o f :: canonicalDualWitnesses dual os fs
  | _, _ => []

theorem canonicalDualWitnesses_fills (dual : Nat) :
    ∀ (book : List FbaOrder) (fills : List UInt16),
      book.length = fills.length →
      (canonicalDualWitnesses dual book fills).map OrderFarkasWitness.fill =
        fills.map (fun f => (f.toNat : Int))
  | [], [], _ => rfl
  | _ :: _, [], hL => by simp at hL
  | [], _ :: _, hL => by simp at hL
  | o :: os, f :: fs, hL => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    simp [canonicalDualWitnesses, canonicalDualWitness, canonicalDualWitnesses_fills dual os fs hL]

theorem verifyOrderLoop_length (price dual : Nat) :
    ∀ (mcS mcB : Bool) (book : List FbaOrder) (fills : List UInt16),
      verifyOrderLoop price dual mcS mcB book fills → book.length = fills.length
  | _, _, [], [], _ => rfl
  | _, _, [], _ :: _, h => by cases h
  | _, _, _ :: _, [], h => by cases h
  | mcS, mcB, o :: os, f :: fs, h => by
    rcases h with ⟨_, _, hBranch⟩
    by_cases hTick : o.tick.val = dual
    · rw [ite_eq_left hTick] at hBranch
      have hTail := verifyOrderLoop_length price dual _ _ os fs hBranch.2
      simp [hTail]
    · rw [ite_eq_right hTick] at hBranch
      have hTail := verifyOrderLoop_length price dual mcS mcB os fs hBranch.2
      simp [hTail]

theorem shippedSideFilled_eq_sealed (buy : Bool) :
    ∀ (book : List FbaOrder) (fills : List UInt16),
      (shippedSideFilled buy book fills : Int) =
        (if buy then
          buyFilled (book.map FbaOrder.toSealed) (fills.map (fun f => (f.toNat : Int)))
        else
          sellFilled (book.map FbaOrder.toSealed) (fills.map (fun f => (f.toNat : Int))))
  | [], _ => by cases buy <;> rfl
  | _ :: _, [] => by cases buy <;> rfl
  | o :: os, f :: fs => by
    have ih := shippedSideFilled_eq_sealed buy os fs
    cases buy <;> cases hOb : o.buy <;>
      simp [shippedSideFilled, FbaOrder.toSealed, buyFilled, sellFilled, hOb, Int.natCast_add] at ih ⊢ <;>
      omega

theorem verifyOrderLoop_implies_allOrdersFarkasValid (price dual : Nat) :
    ∀ (mcS mcB : Bool) (book : List FbaOrder) (fills : List UInt16),
      verifyOrderLoop price dual mcS mcB book fills →
      AllOrdersFarkasValid (dual : Int) (book.map FbaOrder.toSealed)
        (canonicalDualWitnesses dual book fills)
  | _, _, [], [], _ => trivial
  | _, _, [], _ :: _, h => by cases h
  | _, _, _ :: _, [], h => by cases h
  | mcS, mcB, o :: os, f :: fs, h => by
    rcases h with ⟨hBox, _, hBranch⟩
    dsimp only [List.map, canonicalDualWitnesses, AllOrdersFarkasValid]
    constructor
    · dsimp only [ValidOrderFarkas, canonicalDualWitness, orderMargin, FbaOrder.toSealed]
      by_cases hTick : o.tick.val = dual
      · cases hBuy : o.buy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩ <;>
          (have hZero : max (0 : Int) ((o.tick.val : Int) - (dual : Int)) = 0 ∧
                        max (0 : Int) ((dual : Int) - (o.tick.val : Int)) = 0 ∧
                        max (0 : Int) (-((o.tick.val : Int) - (dual : Int))) = 0 ∧
                        max (0 : Int) (-((dual : Int) - (o.tick.val : Int))) = 0 := by omega
           simp [hZero.1, hZero.2.1, hZero.2.2.1, hZero.2.2.2])
      · rw [ite_eq_right hTick] at hBranch
        have hFillEq := hBranch.1
        cases hBuy : o.buy with
        | true =>
          simp only [↓reduceIte]
          by_cases hGt : o.tick.val > dual
          · simp [hBuy, hGt] at hFillEq
            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
            · have hSub : (o.quantity.toNat : Int) - (f.toNat : Int) = 0 := by omega
              rw [hSub, Int.mul_zero]
            · have hFloorZ : max (0 : Int) (-((o.tick.val : Int) - (dual : Int))) = 0 := by omega
              rw [hFloorZ, Int.zero_mul]
          · simp [hBuy, hGt] at hFillEq
            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
            · have hCapZ : max (0 : Int) ((o.tick.val : Int) - (dual : Int)) = 0 := by omega
              rw [hCapZ, Int.zero_mul]
            · have hFZ : (f.toNat : Int) = 0 := by omega
              rw [hFZ, Int.mul_zero]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hGt : o.tick.val > dual
          · simp [hBuy, hGt] at hFillEq
            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
            · have hCapZ : max (0 : Int) ((dual : Int) - (o.tick.val : Int)) = 0 := by omega
              rw [hCapZ, Int.zero_mul]
            · have hFZ : (f.toNat : Int) = 0 := by omega
              rw [hFZ, Int.mul_zero]
          · simp [hBuy, hGt] at hFillEq
            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
            · have hSub : (o.quantity.toNat : Int) - (f.toNat : Int) = 0 := by omega
              rw [hSub, Int.mul_zero]
            · have hFloorZ : max (0 : Int) (-((dual : Int) - (o.tick.val : Int))) = 0 := by omega
              rw [hFloorZ, Int.zero_mul]
    · by_cases hTick : o.tick.val = dual
      · rw [ite_eq_left hTick] at hBranch
        exact verifyOrderLoop_implies_allOrdersFarkasValid price dual _ _ os fs hBranch.2
      · rw [ite_eq_right hTick] at hBranch
        exact verifyOrderLoop_implies_allOrdersFarkasValid price dual mcS mcB os fs hBranch.2

/-- **Apex Theorem 3F — End-to-End Shipped `dreggference-darkfba` Global Optimality
    (`shipped_darkfba_farkas_optimal`)**:
    ANY `(book, fills, price, dual)` accepted by the exact shipped SBF verifier
    `verifyShippedClearing` (covering both `opcode 1` and `opcode 2`!) induces a valid Farkas
    certificate at `pStar = dual`, guaranteeing:
    1. Exact base/quote conservation (`buyFilled = sellFilled`, `netBaseFlow = 0`, `totalQuoteFlow = 0`);
    2. `bestVolume book = min (supply book dual) (demand book dual)` (Walrasian max-volume crossing);
    3. **Global Social Surplus Optimality**: NO primal-feasible balanced allocation `altFills`
       can achieve a strictly higher surplus than `fills`! -/
theorem shipped_darkfba_farkas_optimal
    (book : List FbaOrder) (fills : List UInt16) (price dual : Nat)
    (hShipped : verifyShippedClearing book fills price dual) :
    let sealed := book.map FbaOrder.toSealed
    let fillInts := fills.map (fun f => (f.toNat : Int))
    let witnesses := canonicalDualWitnesses dual book fills
    ValidFarkasClearing sealed (dual : Int) witnesses ∧
    buyFilled sealed fillInts = sellFilled sealed fillInts ∧
    totalQuoteFlow (dual : Int) sealed fillInts = 0 ∧
    bestVolume book = min (supply book dual) (demand book dual) ∧
    (∀ altFills : List Int,
      PrimalFeasible sealed altFills →
      totalSurplus sealed altFills ≤ totalSurplus sealed fillInts) := by
  rcases hShipped with ⟨_, _, hLoop, hBalNat, _, hDualEq, _⟩
  intro sealed fillInts witnesses
  have hLen : book.length = fills.length := verifyOrderLoop_length price dual false false book fills hLoop
  have hMapFills : witnesses.map OrderFarkasWitness.fill = fillInts :=
    canonicalDualWitnesses_fills dual book fills hLen
  have hAllFarkas : AllOrdersFarkasValid (dual : Int) sealed witnesses :=
    verifyOrderLoop_implies_allOrdersFarkasValid price dual false false book fills hLoop
  have hBuyEq : (shippedSideFilled true book fills : Int) = buyFilled sealed fillInts := by
    simpa [sealed, fillInts] using shippedSideFilled_eq_sealed true book fills
  have hSellEq : (shippedSideFilled false book fills : Int) = sellFilled sealed fillInts := by
    simpa [sealed, fillInts] using shippedSideFilled_eq_sealed false book fills
  have hBalInt : buyFilled sealed fillInts = sellFilled sealed fillInts := by
    rw [← hBuyEq, ← hSellEq, hBalNat]
  have hCert : ValidFarkasClearing sealed (dual : Int) witnesses := by
    refine ⟨Int.natCast_nonneg dual, hAllFarkas, ?_⟩
    rwa [hMapFills]
  have hClears := market_clears_exact sealed (dual : Int) witnesses hCert
  rw [hMapFills] at hClears
  have hOpt := farkas_certified_global_surplus_optimal sealed (dual : Int) witnesses hCert
  rw [hMapFills] at hOpt
  have hWalras := (first_cross_walrasian_equilibrium book).2.2.2
  rw [hDualEq] at hWalras
  exact ⟨hCert, hBalInt, hClears.2.2, hWalras, hOpt.2.2⟩

/-! ## 6. Adversarial MEV Underfill Falsifier (64-Tick & General Farkas) -/

def BuggyOrderWitnessNoSign (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) : Prop :=
  0 ≤ w.fill ∧ w.fill ≤ o.maxQty ∧
  0 ≤ w.capDual ∧
  -- MISSING: `0 ≤ w.floorDual`!
  w.capDual - w.floorDual = orderMargin o pStar ∧
  w.capDual * (o.maxQty - w.fill) = 0 ∧
  w.floorDual * w.fill = 0

instance (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) :
    Decidable (BuggyOrderWitnessNoSign o pStar w) := by
  unfold BuggyOrderWitnessNoSign; infer_instance

def BuggyClearingNoDualNonneg (orders : List SealedOrder) (pStar : Int)
    (witnesses : List OrderFarkasWitness) : Prop :=
  let fills := witnesses.map OrderFarkasWitness.fill
  0 ≤ pStar ∧
  orders.length = witnesses.length ∧
  (∀ p ∈ orders.zip witnesses, BuggyOrderWitnessNoSign p.1 pStar p.2) ∧
  buyFilled orders fills = sellFilled orders fills

instance (orders : List SealedOrder) (pStar : Int) (witnesses : List OrderFarkasWitness) :
    Decidable (BuggyClearingNoDualNonneg orders pStar witnesses) := by
  unfold BuggyClearingNoDualNonneg; infer_instance

/-- Concrete 64-tick 3-order book:
    - Order 0 (Victim Buyer): `Buy` `100` lots at tick `50` (strictly ITM at `dual = 40`)
    - Order 1 (Matcher MEV Bot): `Buy` `100` lots at tick `40` (at-the-money)
    - Order 2 (Seller): `Sell` `100` lots at tick `30` (strictly ITM at `dual = 40`) -/
def mevShippedBook : List FbaOrder :=
  [ ⟨true,  ⟨50, by decide⟩, 100⟩,
    ⟨true,  ⟨40, by decide⟩, 100⟩,
    ⟨false, ⟨30, by decide⟩, 100⟩ ]

def mevExampleBook : List SealedOrder := mevShippedBook.map FbaOrder.toSealed

def honestOptimalWitnesses : List OrderFarkasWitness :=
  [ ⟨100, 10, 0⟩,
    ⟨0,    0, 0⟩,
    ⟨100, 10, 0⟩ ]

/-- Malicious MEV witness at `p* = 40` exploiting negative `floorDual = -10 < 0` on Order 0:
    underfills strictly-ITM Buyer 0 (`fill = 0`), fills Matcher Bot (`fill = 100`), slashing
    social surplus from `2,000` down to `1,000` and extracting `1,000` units of MEV! -/
def mevUnderfillWitnesses : List OrderFarkasWitness :=
  [ ⟨0,    0, -10⟩,
    ⟨100,  0,   0⟩,
    ⟨100, 10,   0⟩ ]

/-- **Apex Theorem 3G — Adversarial Falsifier (`omitting_dual_nonnegativity_allows_mev_underfill`)**:
    1. On `mevShippedBook`, `firstCross = 40`, `paymentTick = 40`, `bestVolume = 100`;
    2. `honestOptimalWitnesses` passes `ValidFarkasClearing` with surplus `2,000`;
    3. `mevUnderfillWitnesses` **PASSES** `BuggyClearingNoDualNonneg` while starving Buyer 0 (`fill = 0`)
       and degrading surplus to `1,000 < 2,000`;
    4. Both `ValidFarkasClearing` AND `verifyShippedClearing` **STRICTLY REJECT** any clearing
       that underfills Buyer 0 (`fill < 100`)! -/
theorem omitting_dual_nonnegativity_allows_mev_underfill :
    firstCross mevShippedBook = 40 ∧
    paymentTick mevShippedBook = 40 ∧
    bestVolume mevShippedBook = 100 ∧
    ValidFarkasClearing mevExampleBook 40 honestOptimalWitnesses ∧
    BuggyClearingNoDualNonneg mevExampleBook 40 mevUnderfillWitnesses ∧
    totalSurplus mevExampleBook (mevUnderfillWitnesses.map OrderFarkasWitness.fill) = 1000 ∧
    totalSurplus mevExampleBook (honestOptimalWitnesses.map OrderFarkasWitness.fill) = 2000 ∧
    (∀ ws : List OrderFarkasWitness,
      ValidFarkasClearing mevExampleBook 40 ws →
      ∀ w0 ∈ ws.head?, w0.fill = 100) ∧
    (∀ fills : List UInt16,
      verifyShippedClearing mevShippedBook fills 40 40 →
      ∀ f0 ∈ fills.head?, f0.toNat = 100) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro ws hValid w0 hw0
    cases ws with
    | nil => cases hw0
    | cons hd tl =>
      simp only [List.head?, Option.mem_def, Option.some.injEq] at hw0
      subst hw0
      have hOrder0 : ValidOrderFarkas ⟨.buy, 50, 100⟩ 40 hd := hValid.2.1.1
      exact (strict_in_the_money_fully_filled hOrder0).1 ⟨rfl, by decide⟩
  · intro fills hShip f0 hf0
    have hCert := (shipped_darkfba_farkas_optimal mevShippedBook fills 40 40 hShip).1
    cases fills with
    | nil => cases hf0
    | cons hd tl =>
      simp only [List.head?, Option.mem_def, Option.some.injEq] at hf0
      subst hf0
      have hOrder0 : ValidOrderFarkas ⟨.buy, 50, 100⟩ 40
          (canonicalDualWitness 40 ⟨true, ⟨50, by decide⟩, 100⟩ hd) := hCert.2.1.1
      have hFill := (strict_in_the_money_fully_filled hOrder0).1 ⟨rfl, by decide⟩
      dsimp only [canonicalDualWitness] at hFill
      omega

/-! ## 6B. Hardened Bonded `$DREGG` Dark FBA (`142 B` `FBA1`, Pinned `bondProgram`, Opcode Separation & Non-Closability) -/

def zeroDigest32 : Digest32 := Vector.replicate 32 0

/-- Exact `142 B` bonded `FBA1` account length (`77 B` canonical state + `require_bonded: u8` +
    `bond_program: [u8; 32]` + `source_record: [u8; 32]`, `dreggference-darkfba/src/lib.rs`). -/
def fbaBondedStateSize : Nat := 77 + 1 + 32 + 32

theorem fbaBondedStateSize_exact : fbaBondedStateSize = 142 := by decide

/-- On-chain `FBA1` account header distinguishing unbonded (`77 B`, `requireBonded = 0`)
    from `$DREGG`-bonded (`142 B`, `requireBonded = 1`, pinned `bondProgram` & `sourceRecord`). -/
structure FbaBatchHeader where
  stateLen : Nat
  requireBonded : UInt8
  bondProgram : Digest32
  sourceRecord : Digest32
  deriving DecidableEq

/-- Minimal view of `OperatorBond` (`180 B`) + `OperatorRegistry` (`3,085 B`) checked in
    `dreggference-darkfba::verify_active_bonded_operator` (`opcode 5`, zero-alloc SBF). -/
structure BondedOperatorWitness where
  operator : Digest32
  operatorIsSigner : Bool
  bondProgram : Digest32
  bondProgramExecutable : Bool
  bondAccountOwner : Digest32
  bondPdaMatches : Bool
  bondOperatorField : Digest32
  bondActive : UInt8
  registryOwner : Digest32
  registryPdaMatches : Bool
  activeRegistry : List Digest32
  deriving DecidableEq

/-- Exact zero-alloc active-operator check matching hardened `dreggference-darkfba/src/lib.rs`:
    strictly pins `w.bondProgram == expectedBondProgram` (read from `FBA1[78..110]`, nonzero) so
    no attacker can pass a fake executable `bond_program` owning forged `DRGOPBD3`/`DRGREG02` PDAs! -/
def verifyActiveBondedOperator (expectedBondProgram : Digest32) (w : BondedOperatorWitness) : Bool :=
  expectedBondProgram != zeroDigest32 &&
  w.bondProgram == expectedBondProgram &&
  w.operatorIsSigner &&
  w.bondProgramExecutable &&
  w.bondAccountOwner == w.bondProgram &&
  w.registryOwner == w.bondProgram &&
  w.bondPdaMatches &&
  w.registryPdaMatches &&
  w.bondOperatorField == w.operator &&
  w.bondActive == 1 &&
  w.activeRegistry.length ≤ 64 &&
  w.activeRegistry.contains w.operator

/-- Exact settlement opcode dispatch guard in `dreggference-darkfba`:
    - Opcodes `1` and `2` strictly require unbonded `77 B` accounts (`requireBonded = 0`);
    - Opcode `5` strictly requires bonded `142 B` accounts (`requireBonded = 1`) AND
      `verifyActiveBondedOperator fba.bondProgram w = true`. -/
def darkFbaSettleOpcodeGuard (opcode : UInt8) (fba : FbaBatchHeader)
    (w : BondedOperatorWitness) : Bool :=
  if opcode == 1 || opcode == 2 then
    fba.stateLen == 77 && fba.requireBonded == 0
  else if opcode == 5 then
    fba.stateLen == fbaBondedStateSize && fba.requireBonded == 1 &&
    verifyActiveBondedOperator fba.bondProgram w
  else false

/-- Exact `verify_bonded_batch_closable` guard for `dreggference-darkfba` tags `3` and `4`
    on bonded (`142 B`, `requireBonded = 1`) batches (`recStatus = 0` means `Frozen`). -/
def darkFbaBondedCloseGuard (fba : FbaBatchHeader) (recAddr recOwner : Digest32)
    (recLamports : Nat) (recStatus : UInt8) : Bool :=
  fba.bondProgram != zeroDigest32 &&
  fba.sourceRecord != zeroDigest32 &&
  recAddr == fba.sourceRecord &&
  (recLamports == 0 || (recOwner == fba.bondProgram && recStatus != 0))

/-- **Exploit-Exclusion Theorem 3H-1 (`bonded_batch_rejects_unbonded_op1_op2`)**:
    Opcodes `1` and `2` STRICTLY REJECT any `$DREGG`-bonded `FBA1` batch (`requireBonded = 1`),
    blocking permissionless bypass of `verify_active_bonded_operator`. -/
theorem bonded_batch_rejects_unbonded_op1_op2
    (fba : FbaBatchHeader) (w : BondedOperatorWitness)
    (hBonded : fba.requireBonded = 1) :
    darkFbaSettleOpcodeGuard 1 fba w = false ∧
    darkFbaSettleOpcodeGuard 2 fba w = false := by
  unfold darkFbaSettleOpcodeGuard
  simp [hBonded]

/-- **Exploit-Exclusion Theorem 3H-2 (`bonded_op5_rejects_impersonated_bond_program`)**:
    Any attacker supplying a fake executable `w.bondProgram ≠ fba.bondProgram` (even with valid
    forged PDAs and `bondActive = 1`) is STRICTLY REJECTED by `dreggference-darkfba` opcode 5! -/
theorem bonded_op5_rejects_impersonated_bond_program
    (fba : FbaBatchHeader) (w : BondedOperatorWitness)
    (hImpersonate : w.bondProgram ≠ fba.bondProgram) :
    darkFbaSettleOpcodeGuard 5 fba w = false := by
  unfold darkFbaSettleOpcodeGuard verifyActiveBondedOperator
  simp [hImpersonate]

/-- **Exploit-Exclusion Theorem 3H-3 (`frozen_bonded_batch_rejects_close_brick`)**:
    While the linked `FbaBatchRecord` is live (`recLamports > 0`) and `Frozen` (`recStatus = 0`),
    `dreggference-darkfba` tags `3` and `4` STRICTLY REJECT closing the bonded `FBA1` account,
    preventing permanent operator bond-bricking! -/
theorem frozen_bonded_batch_rejects_close_brick
    (fba : FbaBatchHeader) (recAddr recOwner : Digest32) (recLamports : Nat)
    (hLive : 0 < recLamports) :
    darkFbaBondedCloseGuard fba recAddr recOwner recLamports 0 = false := by
  unfold darkFbaBondedCloseGuard
  have hNe : recLamports ≠ 0 := Nat.ne_of_gt hLive
  simp [hNe]

/-- **Apex Theorem 3H-4 — Hardened Bonded Dark FBA Opcode 5 Soundness & Farkas Optimality
    (`opcode5_bonded_settle_requires_pinned_operator_and_farkas`)**:
    Any `opcode 5` single-packet settlement accepted on a bonded `142 B` `FBA1` batch
    simultaneously binds `w.bondProgram = fba.bondProgram` (non-zero, pinned in `FBA1`),
    verifies `w.operator` is a signing active operator in that pinned registry, AND certifies
    global Farkas LP surplus optimality (`ValidFarkasClearing`) over the frozen book! -/
theorem opcode5_bonded_settle_requires_pinned_operator_and_farkas
    (fba : FbaBatchHeader) (w : BondedOperatorWitness)
    (book : List FbaOrder) (fills : List UInt16) (price dual : Nat)
    (hOp : darkFbaSettleOpcodeGuard 5 fba w = true)
    (hShip : verifyShippedClearing book fills price dual) :
    let sealed := book.map FbaOrder.toSealed
    let fillInts := fills.map (fun f => (f.toNat : Int))
    let witnesses := canonicalDualWitnesses dual book fills
    fba.stateLen = 142 ∧
    fba.requireBonded = 1 ∧
    fba.bondProgram ≠ zeroDigest32 ∧
    w.bondProgram = fba.bondProgram ∧
    w.bondAccountOwner = fba.bondProgram ∧
    w.registryOwner = fba.bondProgram ∧
    w.operatorIsSigner = true ∧
    w.bondActive = 1 ∧
    w.operator ∈ w.activeRegistry ∧
    ValidFarkasClearing sealed (dual : Int) witnesses ∧
    buyFilled sealed fillInts = sellFilled sealed fillInts ∧
    totalQuoteFlow (dual : Int) sealed fillInts = 0 ∧
    (∀ altFills : List Int,
      PrimalFeasible sealed altFills →
      totalSurplus sealed altFills ≤ totalSurplus sealed fillInts) := by
  simp [darkFbaSettleOpcodeGuard, verifyActiveBondedOperator, fbaBondedStateSize, and_assoc] at hOp
  rcases hOp with ⟨hLen, hReq, hProgNz, hPin, hSig, _, hBo, hRo, _, _, _, hAct, _, hxMem⟩
  have hFarkas := shipped_darkfba_farkas_optimal book fills price dual hShip
  refine ⟨hLen, hReq, hProgNz, hPin, hBo.trans hPin, hRo.trans hPin, hSig, hAct, hxMem,
    hFarkas.1, hFarkas.2.1, hFarkas.2.2.1, hFarkas.2.2.2.2⟩

/-! ## 7. Compile-Time Pinned Axiom Audit (`#guard_msgs`) -/

/-- info: 'Dreggference.DarkFbaFarkas.bonded_batch_rejects_unbonded_op1_op2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bonded_batch_rejects_unbonded_op1_op2

/-- info: 'Dreggference.DarkFbaFarkas.bonded_op5_rejects_impersonated_bond_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bonded_op5_rejects_impersonated_bond_program

/-- info: 'Dreggference.DarkFbaFarkas.frozen_bonded_batch_rejects_close_brick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms frozen_bonded_batch_rejects_close_brick

/-- info: 'Dreggference.DarkFbaFarkas.opcode5_bonded_settle_requires_pinned_operator_and_farkas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms opcode5_bonded_settle_requires_pinned_operator_and_farkas

/-- info: 'Dreggference.DarkFbaFarkas.fbaState_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms fbaState_encoded_length

/-- info: 'Dreggference.DarkFbaFarkas.first_cross_walrasian_equilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms first_cross_walrasian_equilibrium

/-- info: 'Dreggference.DarkFbaFarkas.opcode2_fifo_satisfies_shipped_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms opcode2_fifo_satisfies_shipped_loop

/-- info: 'Dreggference.DarkFbaFarkas.market_clears_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms market_clears_exact

/-- info: 'Dreggference.DarkFbaFarkas.individual_rationality_of_farkas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms individual_rationality_of_farkas

/-- info: 'Dreggference.DarkFbaFarkas.strict_in_the_money_fully_filled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms strict_in_the_money_fully_filled

/-- info: 'Dreggference.DarkFbaFarkas.farkas_certified_global_surplus_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms farkas_certified_global_surplus_optimal

/-- info: 'Dreggference.DarkFbaFarkas.shipped_darkfba_farkas_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shipped_darkfba_farkas_optimal

/-- info: 'Dreggference.DarkFbaFarkas.omitting_dual_nonnegativity_allows_mev_underfill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms omitting_dual_nonnegativity_allows_mev_underfill

end Dreggference.DarkFbaFarkas
