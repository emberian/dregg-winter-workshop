-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.FinDist
import Dsig.Crypto.UniformShippedBridge
import PanZk.ZkLean.UpgradeFloor
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Pool.NoteLedger
import PanZk.Pool.AmbientFlowPrivacy
import PanZk.Pool.CompactDarkOrder
import PanZk.Pool.FlowZeroLeakClearing

/-!
# `PanZk.Pool.OwlAgileComposablePrivacy` — Cryptographic Agility (`AgilePoolVk`), Budgeted `OracleComp` Bunched-Frame Emulation & Composable Multi-Layer Privacy

Bridges `OwlAgility` (budgeted free-monad `OracleComp` game-hopping + assumption-cone `Genealogy`)
into `PanZk.Pool`, unifying `Pool5` cryptographic agility, `UpgradeFloor` admission,
`UniformShippedBridge` (`ZKU1`), quantized dyadic anchor-ring sampling, fee-tier quantization, and
`AutopoieticVenue` passive dark-batch cover liquidity (`0` Mathlib, `#assert_std_axioms`, `0 sorry`):

1. **Monadic `SampleDist` Algebra Over `Dsig.Prelude.FinDist`**:
   Reuses `Dsig.Prelude.FinDist.{QProb, SampleDist, SampleDist.tv}` directly (zero duplicate
   probability types) and extends it with LCM-normalized `distBind`, independent `distProduct`,
   exact mass-transfer laws (`tv_zero_iff_forall_mass`, `distBind_assoc_tv_zero`,
   `distBind_comm_tv_zero`, `distBind_tv_le_of_pointwise`), and `[DecidableEq]`-free bijection
   mass invariance (`distMass_eq_of_bijection`) so non-decidable transcript views like
   `UniformShippedBridge.ShippedZku1View` compose directly.

2. **Assumption-Cone Agility & Unified-Anonymity-Set `Pool5` Migration (`AgilePoolVk`,
   `deprecateAssumption_minimal_invalidation`, `agile_pool5_upgrade_preserves_anonymity_set`)**:
   - Models `CryptoPrimitiveTag`, `DeprecationPolicy` (with bounded grace window `graceEpochs`),
     and `AgilePoolVk` carrying explicit `cone`, `assetScope`, `floorDigest : Dg`, `pool5Desc : Dg`,
     and certified `upgradeCode : UpgradeFloor.Code`.
   - Proves **`deprecateAssumption_minimal_invalidation`**: deprecating `tag` invalidates a
     previously valid `AgilePoolVk` **if and only if** `tag ∈ vk.cone` (zero collateral invalidation
     of orthogonal VKs).
   - Proves **`agile_pool5_upgrade_preserves_anonymity_set`**: admitting `vkNew` under
     `UpgradeFloor.FloorStatement` while deprecating a compromised primitive in `vkOld` after a
     bounded grace window preserves the single unified `NoteLedger` commitment tree, `anchors`,
     `nullifiers`, `assetScope` fungibility, and `floorDigest` frozen-exit safety with **zero**
     forced public unshield-reshield linkability (`publicExits` unchanged).

3. **Budgeted Free-Monad `OracleComp`, `OracleHandler`, `OracleSim`, & `OracleEmulates`**:
   - Proves **`oracleEmulates_trans`** (sequential composition adding advantages `ε₁ + ε₂`,
     amplifying inner budgets by `SimWithinAmp`, and concatenating assumption cones `C₁ ++ C₂`),
     **`oracleEmulates_frame_withinBudget`** & **`oracleEmulates_bunched_frame`** (parallel
     framing of any independent disjoint-state handler with identical advantage `ε` and cone `C`),
     and **`deprecateAssumption_revokes_oracleEmulates`**.

4. **Four-Layer Composable Ledger Privacy (`composable_ledger_privacy_frame`) & `AutopoieticCoverBand`**:
   - Composes via `oracleEmulates_bunched_frame` + `oracleEmulates_trans`:
     (1) `UniformShippedBridge` (`ZKU1` coin-check ZK, `TV = 0`, cone `[.volePrg]`),
     (2) quantized uniform dyadic anchor-age sampling in the 256-anchor ring (`AnchorPolicy`,
         `TV = 0` independent of wallet sync lag and note age),
     (3) constant-size fee-tier quantized actions & unlinkable nullifier oracle (`TV = 0`,
         cone `[.sha3Qrom]`, conditional on RO/PRF unlinkability of distinct unspent nullifiers),
     (4) `AutopoieticCoverBand` passive reserve curve + bounded noise share inside
         `FlowClearingSearch.first` / `FlowZeroLeakClearing` (`TV = 0` on `clearedTick` even for
         `N = 1` lone human trader, plus instant 1-batch crossing `autopoietic_lone_trader_instant_cross`
         and exact reserve conservation `autopoietic_cover_conserves_reserves`, cone
         `[.rlweRankGe2, .shamirGfQ1]`).
   - Proves **`#tooth` controls** showing deterministic latest-anchor selection (`TV = 1 > 0`),
     zero-cover `N = 1` clearing (`matchedLots = 0` stall + `TV = 1 > 0` limit-tick leak),
     zero-cover `N = 2` volume subtraction (`TV = 1 > 0`), and assumption-cone revocation +
     bricked `UpgradeFloor` refusal.
-/

namespace PanZk.Pool.OwlAgileComposablePrivacy

set_option autoImplicit false

open Dsig.Prelude.FinDist

/-! ## 1. Monadic `SampleDist` Algebra Over `Dsig.Prelude.FinDist` -/

/-- Least common multiple of a list of natural numbers (prevents product denominator blowup). -/
def listLcmNat : List Nat → Nat
  | [] => 1
  | n :: ns => Nat.lcm n (listLcmNat ns)

theorem listLcmNat_pos : (l : List Nat) → (∀ n ∈ l, 0 < n) → 0 < listLcmNat l
  | [], _ => Nat.zero_lt_one
  | n :: ns, h => by
    have hn : 0 < n := h n (.head _)
    have hns : 0 < listLcmNat ns := listLcmNat_pos ns (fun m hm => h m (.tail _ hm))
    simp only [listLcmNat, Nat.lcm]
    have hDvd : Nat.gcd n (listLcmNat ns) ∣ n * listLcmNat ns :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right n _)
    cases hQ : (n * listLcmNat ns) / Nat.gcd n (listLcmNat ns) with
    | zero =>
      have hMul0 := Nat.mul_div_cancel' hDvd
      rw [hQ, Nat.mul_zero] at hMul0
      exact False.elim (Nat.ne_of_gt (Nat.mul_pos hn hns) hMul0.symm)
    | succ k => exact Nat.succ_pos k

theorem dvd_listLcmNat : (l : List Nat) → (x : Nat) → x ∈ l → x ∣ listLcmNat l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listLcmNat]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.dvd_lcm_left x (listLcmNat ys)
    · exact Nat.dvd_trans (dvd_listLcmNat ys x htl) (Nat.dvd_lcm_right y (listLcmNat ys))

/-- Dirac point-mass `SampleDist`. -/
def pureDist {α : Type} (a : α) : SampleDist α where
  card    := 1
  cardPos := Nat.zero_lt_one
  sample  := fun _ => a

/-- Uniform distribution over `Fin n` (`0 < n`). -/
def uniformFin (n : Nat) (hn : 0 < n) : SampleDist (Fin n) where
  card    := n
  cardPos := hn
  sample  := fun i => i

/-- Sequential two-step uniform sampling over `Fin d₁.card × Fin n₂`. -/
def seqStep {α β : Type} (d₁ : SampleDist α) (n₂ : Nat) (hn₂ : 0 < n₂)
    (k : α → Fin n₂ → β) : SampleDist (α × β) where
  card    := d₁.card * n₂
  cardPos := Nat.mul_pos d₁.cardPos hn₂
  sample  := fun idx =>
    let i : Fin d₁.card := ⟨idx.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr idx.isLt⟩
    let j : Fin n₂ := ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩
    (d₁.sample i, k (d₁.sample i) j)

/-- Independent product of two `SampleDist`s. -/
def distProduct {α β : Type} (d : SampleDist α) (e : SampleDist β) : SampleDist (α × β) :=
  seqStep d e.card e.cardPos (fun _ => e.sample)

/-- Unnormalized observable mass `∑_{i < d.card} f (d.sample i)`. -/
def distMass {α : Type} (d : SampleDist α) (f : α → Nat) : Nat :=
  listSumNat (d.vals.map f)

/-- Common coin period for a dependent continuation `k`. -/
def distPeriod {α β : Type} (d : SampleDist α) (k : α → SampleDist β) : Nat :=
  listLcmNat (d.vals.map fun x => (k x).card)

theorem distPeriod_pos {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    0 < distPeriod d k := by
  apply listLcmNat_pos
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact (k x).cardPos

theorem distPeriod_dvd {α β : Type} {d : SampleDist α} {k : α → SampleDist β}
    {x : α} (hx : x ∈ d.vals) : (k x).card ∣ distPeriod d k :=
  dvd_listLcmNat _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Draw from `d` using a coin in `Fin n` (exact when `d.card ∣ n`). -/
def distDraw {α : Type} (d : SampleDist α) (n : Nat) (i : Fin n) : α :=
  d.sample ⟨i.val % d.card, Nat.mod_lt _ d.cardPos⟩

/-- LCM-normalized monadic bind on `SampleDist`. -/
def distBind {α β : Type} (d : SampleDist α) (k : α → SampleDist β) : SampleDist β :=
  (seqStep d (distPeriod d k) (distPeriod_pos d k) (fun x => distDraw (k x) _)).map Prod.snd

theorem finRange_prod_sum (n₁ n₂ : Nat) (hn₂ : 0 < n₂)
    (f : Fin n₁ → Fin n₂ → Nat) :
    listSumNat ((finRange (n₁ * n₂)).map fun idx =>
      f ⟨idx.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr idx.isLt⟩
        ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩) =
    listSumNat ((finRange n₁).map fun i => listSumNat ((finRange n₂).map fun j => f i j)) := by
  let pairOf : Fin (n₁ * n₂) → Fin n₁ × Fin n₂ := fun idx =>
    (⟨idx.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr idx.isLt⟩,
     ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩)
  let prodList : List (Fin n₁ × Fin n₂) :=
    (finRange n₁).flatMap fun i => (finRange n₂).map fun j => (i, j)
  have hFlatSum :
      listSumNat ((finRange n₁).map fun i => listSumNat ((finRange n₂).map fun j => f i j)) =
      listSumNat (prodList.map fun p => f p.1 p.2) := by
    have hAppend : ∀ a b : List Nat, listSumNat (a ++ b) = listSumNat a + listSumNat b := by
      intro a b; induction a with
      | nil => simp [listSumNat]
      | cons x xs ih => simp [listSumNat, ih, Nat.add_assoc]
    have aux : ∀ (l₁ : List (Fin n₁)),
        listSumNat (l₁.map fun i => listSumNat ((finRange n₂).map fun j => f i j)) =
        listSumNat ((l₁.flatMap fun i => (finRange n₂).map fun j => (i, j)).map fun p => f p.1 p.2) := by
      intro l₁
      induction l₁ with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, listSumNat, hAppend, ih,
          List.map_map]
        rfl
    exact aux (finRange n₁)
  rw [hFlatSum]
  have hMapEq :
      listSumNat ((finRange (n₁ * n₂)).map fun idx => f (pairOf idx).1 (pairOf idx).2) =
      listSumNat (((finRange (n₁ * n₂)).map pairOf).map fun p => f p.1 p.2) := by
    rw [List.map_map]; rfl
  rw [hMapEq]
  have hNodupLeft : VecNodup ((finRange (n₁ * n₂)).map pairOf) := by
    have hInj : ∀ a b : Fin (n₁ * n₂), pairOf a = pairOf b → a = b := by
      intro a b hEq
      have hDiv : a.val / n₂ = b.val / n₂ := congrArg (fun p => p.1.val) hEq
      have hMod : a.val % n₂ = b.val % n₂ := congrArg (fun p => p.2.val) hEq
      apply Fin.ext
      have ha := Nat.div_add_mod a.val n₂
      have hb := Nat.div_add_mod b.val n₂
      rw [← ha, ← hb, hDiv, hMod]
    have aux : ∀ l : List (Fin (n₁ * n₂)), VecNodup l → VecNodup (l.map pairOf) := by
      intro l hl
      induction hl with
      | nil => exact .nil
      | @cons x xs hNot _ ih =>
        refine .cons ?_ ih
        intro hIn
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
        exact hNot (hInj y x hyEq ▸ hy)
    exact aux (finRange (n₁ * n₂)) (nodup_finRange (n₁ * n₂))
  have hNodupRight : VecNodup prodList := by
    have hApp : ∀ {α : Type} (l₁ l₂ : List α), VecNodup l₁ → VecNodup l₂ →
        (∀ x ∈ l₁, x ∉ l₂) → VecNodup (l₁ ++ l₂) := by
      intro α l₁ l₂ h1 h2 hDisj
      induction h1 with
      | nil => exact h2
      | @cons x xs hNot _ ih =>
        refine .cons ?_ (ih (fun z hz => hDisj z (.tail _ hz)))
        intro hMem
        cases List.mem_append.mp hMem with
        | inl hInXs => exact hNot hInXs
        | inr hInL2 => exact hDisj x (.head _) hInL2
    have aux : ∀ (l₁ : List (Fin n₁)), VecNodup l₁ →
        VecNodup (l₁.flatMap fun i => (finRange n₂).map fun j => (i, j)) := by
      intro l₁ hl₁
      induction hl₁ with
      | nil => exact .nil
      | @cons i rest hNot _ ih =>
        simp only [List.flatMap_cons]
        apply hApp
        · have hRow : ∀ l₂ : List (Fin n₂), VecNodup l₂ → VecNodup (l₂.map fun j => (i, j)) := by
            intro l₂ hl₂
            induction hl₂ with
            | nil => exact .nil
            | @cons j js hnj _ ihr =>
              refine .cons ?_ ihr
              intro hIn
              obtain ⟨j', hj', hjEq⟩ := List.mem_map.mp hIn
              have : j' = j := (Prod.mk.inj hjEq).2
              exact hnj (this ▸ hj')
          exact hRow (finRange n₂) (nodup_finRange n₂)
        · exact ih
        · intro p hp hInRest
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
          obtain ⟨i', hi', hp'⟩ := List.mem_flatMap.mp hInRest
          obtain ⟨j', _, hPairEq⟩ := List.mem_map.mp hp'
          have : i' = i := (Prod.mk.inj hPairEq).1
          exact hNot (this ▸ hi')
    exact aux (finRange n₁) (nodup_finRange n₁)
  apply listSumNat_map_eq_of_support _ _ prodList hNodupLeft hNodupRight
  intro p _
  constructor
  · intro _
    exact List.mem_flatMap.mpr ⟨p.1, mem_finRange p.1,
      List.mem_map.mpr ⟨p.2, mem_finRange p.2, rfl⟩⟩
  · intro _
    have hLt : p.1.val * n₂ + p.2.val < n₁ * n₂ := by
      have h1 : p.1.val + 1 ≤ n₁ := p.1.isLt
      have hMul : (p.1.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ h1
      have h2 : p.2.val < n₂ := p.2.isLt
      rw [Nat.add_mul, Nat.one_mul] at hMul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hMul
    let idx : Fin (n₁ * n₂) := ⟨p.1.val * n₂ + p.2.val, hLt⟩
    refine List.mem_map.mpr ⟨idx, mem_finRange idx, ?_⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp only [pairOf, idx]
      have hDiv : (p.2.val + p.1.val * n₂) / n₂ = p.2.val / n₂ + p.1.val :=
        Nat.add_mul_div_right p.2.val p.1.val hn₂
      have hZero : p.2.val / n₂ = 0 := Nat.div_eq_of_lt p.2.isLt
      rw [Nat.add_comm (p.1.val * n₂) p.2.val, hDiv, hZero, Nat.zero_add]
    · apply Fin.ext
      dsimp only [pairOf, idx]
      rw [Nat.add_comm (p.1.val * n₂) p.2.val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt p.2.isLt]

private theorem mass_count_local {α : Type} [DecidableEq α] (d : SampleDist α) (x : α) :
    distMass d (fun y => if y = x then 1 else 0) = countIn x d.vals := by
  rw [distMass, SampleDist.vals, List.map_map, countIn_map_eq_listSumNat]
  rfl

private theorem mass_map_local {α β : Type} (d : SampleDist α) (g : α → β) (f : β → Nat) :
    distMass (d.map g) f = distMass d (fun x => f (g x)) := by
  simp only [distMass, SampleDist.vals, SampleDist.map, List.map_map, Function.comp_def]

private theorem mass_const_local {α : Type} (d : SampleDist α) (c : Nat) :
    distMass d (fun _ => c) = d.card * c := by
  rw [distMass, listSumNat_map_const, SampleDist.vals, List.length_map, length_finRange]

private theorem period_const_one {α β : Type} (d : SampleDist α) (k : α → SampleDist β)
    (h1 : ∀ x ∈ d.vals, (k x).card = 1) : distPeriod d k = 1 := by
  unfold distPeriod
  have aux : ∀ l : List α, (∀ x ∈ l, (k x).card = 1) →
      listLcmNat (l.map fun x => (k x).card) = 1 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, listLcmNat, hl a (.head _), ih (fun x hx => hl x (.tail _ hx))]
      exact Nat.lcm_one_right 1
  exact aux d.vals h1

private theorem seqStep_sample_at {α β : Type}
    (d₁ : SampleDist α) (n₂ : Nat) (hn₂ : 0 < n₂) (k : α → Fin n₂ → β)
    (ia : Fin d₁.card) (ib : Fin n₂) :
    ∃ idx : Fin (d₁.card * n₂), (seqStep d₁ n₂ hn₂ k).sample idx = (d₁.sample ia, k (d₁.sample ia) ib) := by
  have hLt : ia.val * n₂ + ib.val < d₁.card * n₂ := by
    have h1 := Nat.add_lt_add_left ib.isLt (ia.val * n₂)
    have h2 : ia.val * n₂ + n₂ = (ia.val + 1) * n₂ := by rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right n₂ ia.isLt)
  refine ⟨⟨ia.val * n₂ + ib.val, hLt⟩, ?_⟩
  dsimp only [seqStep]
  have hDiv : (ia.val * n₂ + ib.val) / n₂ = ia.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn₂, Nat.div_eq_of_lt ib.isLt, Nat.zero_add]
  have hMod : (ia.val * n₂ + ib.val) % n₂ = ib.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ib.isLt]
  have hIa : (⟨(ia.val * n₂ + ib.val) / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr hLt⟩ : Fin d₁.card) = ia :=
    Fin.ext hDiv
  have hIb : (⟨(ia.val * n₂ + ib.val) % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) = ib :=
    Fin.ext hMod
  exact Prod.ext (congrArg d₁.sample hIa) (by rw [hIa, hIb])

private theorem mem_product_vals {α β : Type} {d₁ : SampleDist α} {d₂ : SampleDist β}
    {a : α} {b : β} (ha : a ∈ d₁.vals) (hb : b ∈ d₂.vals) :
    (a, b) ∈ (distProduct d₁ d₂).vals := by
  obtain ⟨ia, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ib, _, rfl⟩ := List.mem_map.mp hb
  obtain ⟨idx, hSample⟩ := seqStep_sample_at d₁ d₂.card d₂.cardPos (fun _ => d₂.sample) ia ib
  exact List.mem_map.mpr ⟨idx, mem_finRange idx, hSample⟩

private theorem mem_bind_vals {α β : Type} {d : SampleDist α} {k : α → SampleDist β}
    {a : α} {b : β} (ha : a ∈ d.vals) (hb : b ∈ (k a).vals) :
    b ∈ (distBind d k).vals := by
  obtain ⟨ia, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ib, _, rfl⟩ := List.mem_map.mp hb
  let P := distPeriod d k
  have hPosP : 0 < P := distPeriod_pos d k
  have hDvd : (k (d.sample ia)).card ∣ P :=
    distPeriod_dvd (List.mem_map.mpr ⟨ia, mem_finRange ia, rfl⟩)
  have hIbLtP : ib.val < P := by
    obtain ⟨m, hm⟩ := hDvd
    cases m with
    | zero => rw [Nat.mul_zero] at hm; omega
    | succ m' =>
      have : (k (d.sample ia)).card * 1 ≤ (k (d.sample ia)).card * (m' + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_pos m')
      omega
  obtain ⟨idx, hSample⟩ := seqStep_sample_at d P hPosP (fun x => distDraw (k x) P) ia ⟨ib.val, hIbLtP⟩
  refine List.mem_map.mpr ⟨idx, mem_finRange idx, ?_⟩
  dsimp only [distBind, SampleDist.map]
  rw [hSample]
  dsimp only [distDraw]
  exact congrArg (k (d.sample ia)).sample (Fin.ext (Nat.mod_eq_of_lt ib.isLt))

private theorem draw_mass_local {α : Type} (d : SampleDist α) (n : Nat) (hd : d.card ∣ n)
    (f : α → Nat) :
    listSumNat ((finRange n).map fun i => f (distDraw d n i)) = distMass d f * (n / d.card) := by
  obtain ⟨q, hq⟩ := hd
  rw [Nat.mul_comm] at hq
  subst n
  unfold distDraw
  rw [finRange_prod_sum q d.card d.cardPos (fun _ j => f (d.sample j)),
      listSumNat_map_const, length_finRange, Nat.mul_div_cancel _ d.cardPos, Nat.mul_comm]
  simp only [distMass, SampleDist.vals, List.map_map, Function.comp_def]

private theorem bind_mass_local {α β : Type} (d : SampleDist α) (k : α → SampleDist β)
    (f : β → Nat) :
    distMass (distBind d k) f =
      distMass d (fun x => distMass (k x) f * (distPeriod d k / (k x).card)) := by
  rw [distBind, mass_map_local]
  simp only [distMass, SampleDist.vals, List.map_map, Function.comp_def, seqStep]
  rw [finRange_prod_sum d.card (distPeriod d k) (distPeriod_pos d k)
    (fun i j => f (distDraw (k (d.sample i)) _ j))]
  apply congrArg listSumNat
  apply List.map_congr_left
  intro i hi
  simpa only [distMass, SampleDist.vals, List.map_map, Function.comp_def] using
    draw_mass_local (k (d.sample i)) (distPeriod d k)
      (distPeriod_dvd (d := d) (k := k) (List.mem_map.mpr ⟨i, hi, rfl⟩)) f

private theorem product_mass_local {α β : Type} (d : SampleDist α) (e : SampleDist β)
    (f : α × β → Nat) :
    distMass (distProduct d e) f = distMass d (fun x => distMass e (fun y => f (x, y))) := by
  simp only [distMass, distProduct, SampleDist.vals, seqStep,
    List.map_map, Function.comp_def]
  exact finRange_prod_sum d.card e.card e.cardPos (fun i j => f (d.sample i, e.sample j))

private theorem mass_transfer_local {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) (f : α → Nat) :
    distMass d f * e.card = distMass e f * d.card := by
  let s := dedupList (d.vals ++ e.vals)
  have expand : ∀ xs : List α, (∀ x ∈ xs, x ∈ s) →
      listSumNat (xs.map f) = listSumNat (s.map fun x => f x * countIn x xs) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [countIn, listSumNat_map_const, listSumNat]
    | cons a xs ih =>
      intro cov
      have ha := cov a (.head _)
      have eq : (fun x => f x * (if a = x then 1 else 0)) =
          (fun x => if a = x then f a else 0) := by
        funext x; by_cases he : a = x <;> simp [he]
      simp only [List.map_cons, listSumNat, countIn, Nat.mul_add, listSumNat_map_add]
      rw [eq, listSumNat_map_single s (nodup_dedupList _) _ ha,
        ih (fun x hx => cov x (.tail _ hx))]
  unfold distMass
  rw [expand d.vals (fun x hx => (mem_dedupList_iff _ _).mpr (List.mem_append_left _ hx)),
      expand e.vals (fun x hx => (mem_dedupList_iff _ _).mpr (List.mem_append_right _ hx)),
      ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  simp only [Nat.mul_assoc, tv_zero_counts h]

theorem tv_zero_iff_forall_mass {α : Type} [DecidableEq α] (d₁ d₂ : SampleDist α) :
    (SampleDist.tv d₁ d₂).num = 0 ↔
      ∀ f : α → Nat, distMass d₁ f * d₂.card = distMass d₂ f * d₁.card := by
  constructor
  · exact mass_transfer_local
  · intro h
    apply counts_tv_zero
    intro x
    rw [← mass_count_local, ← mass_count_local]
    exact h (fun y => if y = x then 1 else 0)

theorem tv_zero_trans {α : Type} [DecidableEq α] {d₁ d₂ d₃ : SampleDist α}
    (h12 : (SampleDist.tv d₁ d₂).num = 0) (h23 : (SampleDist.tv d₂ d₃).num = 0) :
    (SampleDist.tv d₁ d₃).num = 0 := by
  have hLe := sampleDist_tv_le_of_zero_left (ε := QProb.zero) h12 (sampleDist_tv_zero_le h23)
  unfold QProb.le at hLe
  simp only [QProb.zero, Nat.zero_mul, Nat.mul_one, Nat.le_zero] at hLe
  exact hLe

private theorem tv_zero_of_eq {α : Type} [DecidableEq α] {a a' b b' : SampleDist α}
    (ha : a = a') (hb : b = b') (h : (SampleDist.tv a' b').num = 0) :
    (SampleDist.tv a b).num = 0 := by
  subst ha; subst hb; exact h

/-- `[DecidableEq]`-free mass preservation under a coin-space bijection. Works on arbitrary
transcript spaces including function-valued `UniformShippedBridge.ShippedZku1View`. -/
theorem distMass_eq_of_bijection {α : Type}
    (d₁ d₂ : SampleDist α)
    (f : Fin d₁.card → Fin d₂.card) (g : Fin d₂.card → Fin d₁.card)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j)
    (hSample : ∀ i, d₂.sample (f i) = d₁.sample i) (obs : α → Nat) :
    distMass d₁ obs = distMass d₂ obs := by
  unfold distMass SampleDist.vals
  rw [List.map_map, List.map_map]
  have hMapEq :
      (finRange d₁.card).map (obs ∘ d₁.sample) =
      ((finRange d₁.card).map f).map (obs ∘ d₂.sample) := by
    rw [List.map_map]
    refine congrArg (fun fn => List.map fn (finRange d₁.card)) ?_
    funext i
    dsimp only [Function.comp]
    rw [hSample i]
  rw [hMapEq]
  have hInj : ∀ a b : Fin d₁.card, f a = f b → a = b := by
    intro a b hEq
    have := congrArg g hEq
    rwa [hgf a, hgf b] at this
  have hNodupMap : ∀ (l : List (Fin d₁.card)), VecNodup l → VecNodup (l.map f) := by
    intro l hl
    induction hl with
    | nil => exact .nil
    | @cons x xs hNot _ ih =>
      refine .cons ?_ ih
      intro hIn
      obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
      exact hNot (hInj y x hyEq ▸ hy)
  apply listSumNat_map_eq_of_support _ ((finRange d₁.card).map f) (finRange d₂.card)
    (hNodupMap (finRange d₁.card) (nodup_finRange d₁.card)) (nodup_finRange d₂.card)
  intro j _
  constructor
  · intro _; exact mem_finRange j
  · intro _; exact List.mem_map.mpr ⟨g j, mem_finRange (g j), hfg j⟩

theorem distBind_assoc_tv_zero {α β γ : Type} [DecidableEq γ]
    (d : SampleDist α) (f : α → SampleDist β) (g : β → SampleDist γ) :
    (SampleDist.tv (distBind (distBind d f) g) (distBind d (fun a => distBind (f a) g))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := distPeriod d f
  let P2 := distPeriod (distBind d f) g
  let Q := fun a => distPeriod (f a) g
  let P3 := distPeriod d (fun a => distBind (f a) g)
  have hCardL : (distBind (distBind d f) g).card = d.card * P1 * P2 := rfl
  have hCardR : (distBind d (fun a => distBind (f a) g)).card = d.card * P3 := rfl
  rw [hCardL, hCardR]
  rw [bind_mass_local (distBind d f) g obs, bind_mass_local d f, bind_mass_local d (fun a => distBind (f a) g) obs]
  have hSubVals : ∀ a ∈ d.vals, ∀ b ∈ (f a).vals, b ∈ (distBind d f).vals :=
    fun _ ha _ hb => mem_bind_vals ha hb
  have hLhsExpand :
      distMass d (fun x => distMass (f x) (fun b => distMass (g b) obs * (P2 / (g b).card)) * (P1 / (f x).card)) =
      listSumNat (d.vals.map fun a =>
        listSumNat ((f a).vals.map fun b => distMass (g b) obs * (P2 / (g b).card)) * (P1 / (f a).card)) := rfl
  have hRhsExpand :
      distMass d (fun a => distMass (distBind (f a) g) obs * (P3 / (distBind (f a) g).card)) =
      listSumNat (d.vals.map fun a =>
        listSumNat ((f a).vals.map fun b => distMass (g b) obs * (Q a / (g b).card)) *
          (P3 / ((f a).card * Q a))) := by
    unfold distMass
    refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
    have hInner := bind_mass_local (f a) g obs
    have hCardFa : (distBind (f a) g).card = (f a).card * Q a := rfl
    rw [hCardFa]
    exact congrArg (· * (P3 / ((f a).card * Q a))) hInner
  change distMass d (fun x => distMass (f x) (fun b => distMass (g b) obs * (P2 / (g b).card)) * (P1 / (f x).card)) *
      (d.card * P3) =
    distMass d (fun a => distMass (distBind (f a) g) obs * (P3 / (distBind (f a) g).card)) * (d.card * P1 * P2)
  rw [hLhsExpand, hRhsExpand, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right,
      ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun b hb => ?_)
  have hCancelF : (f a).card * (P1 / (f a).card) = P1 := Nat.mul_div_cancel' (distPeriod_dvd ha)
  have hCancelG2 : (g b).card * (P2 / (g b).card) = P2 :=
    Nat.mul_div_cancel' (distPeriod_dvd (hSubVals a ha b hb))
  have hCancelGQ : (g b).card * (Q a / (g b).card) = Q a := Nat.mul_div_cancel' (distPeriod_dvd hb)
  have hBindCard : (distBind (f a) g).card = (f a).card * Q a := rfl
  have hCancelP3 : ((f a).card * Q a) * (P3 / ((f a).card * Q a)) = P3 :=
    Nat.mul_div_cancel' (by rw [← hBindCard]; exact distPeriod_dvd ha)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (f a).cardPos (g b).cardPos)
  let M_gb := distMass (g b) obs
  change M_gb * (P2 / (g b).card) * (P1 / (f a).card) * (d.card * P3) * ((f a).card * (g b).card) =
    M_gb * (Q a / (g b).card) * (P3 / ((f a).card * Q a)) * (d.card * P1 * P2) * ((f a).card * (g b).card)
  have hLHS :
      M_gb * (P2 / (g b).card) * (P1 / (f a).card) * (d.card * P3) * ((f a).card * (g b).card) =
      M_gb * d.card * P1 * P2 * P3 := by
    calc
      _ = M_gb * d.card * ((f a).card * (P1 / (f a).card)) * ((g b).card * (P2 / (g b).card)) * P3 := by ac_rfl
      _ = M_gb * d.card * P1 * P2 * P3 := by rw [hCancelF, hCancelG2]
  have hRHS :
      M_gb * (Q a / (g b).card) * (P3 / ((f a).card * Q a)) * (d.card * P1 * P2) * ((f a).card * (g b).card) =
      M_gb * d.card * P1 * P2 * P3 := by
    calc
      _ = M_gb * d.card * P1 * P2 * (((f a).card * ((g b).card * (Q a / (g b).card))) * (P3 / ((f a).card * Q a))) := by ac_rfl
      _ = M_gb * d.card * P1 * P2 * (((f a).card * Q a) * (P3 / ((f a).card * Q a))) := by rw [hCancelGQ]
      _ = M_gb * d.card * P1 * P2 * P3 := by rw [hCancelP3]
  rw [hLHS, hRHS]

theorem distBind_pure_left_tv_zero {α β : Type} [DecidableEq β]
    (a : α) (k : α → SampleDist β) :
    (SampleDist.tv (distBind (pureDist a) k) (k a)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hPer : distPeriod (pureDist a) k = (k a).card := by
    unfold distPeriod
    change Nat.lcm (k a).card 1 = (k a).card
    exact Nat.lcm_one_right (k a).card
  have hCard : (distBind (pureDist a) k).card = 1 * distPeriod (pureDist a) k := rfl
  rw [hCard, bind_mass_local, hPer, Nat.one_mul]
  have hPureEval :
      distMass (pureDist a) (fun x => distMass (k x) obs * ((k a).card / (k x).card)) =
        distMass (k a) obs * ((k a).card / (k a).card) := by
    simp [distMass, pureDist, SampleDist.vals, finRange, listSumNat]
  rw [hPureEval, Nat.div_self (k a).cardPos, Nat.mul_one]

theorem distMap_bind_tv_zero {α β γ : Type} [DecidableEq γ]
    (d : SampleDist α) (f : α → β) (k : β → SampleDist γ) :
    (SampleDist.tv (distBind (d.map f) k) (distBind d (fun a => k (f a)))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hPerEq : distPeriod (d.map f) k = distPeriod d (fun a => k (f a)) := by
    simp [distPeriod, SampleDist.vals, SampleDist.map, List.map_map, Function.comp_def]
  have hCardL : (distBind (d.map f) k).card = d.card * distPeriod (d.map f) k := rfl
  have hCardR : (distBind d (fun a => k (f a))).card = d.card * distPeriod d (fun a => k (f a)) := rfl
  rw [hCardL, hCardR, hPerEq, bind_mass_local, bind_mass_local, mass_map_local]
  simp only [hPerEq]

theorem distBind_map_tv_zero {α β γ : Type} [DecidableEq γ]
    (d : SampleDist α) (k : α → SampleDist β) (f : β → γ) :
    (SampleDist.tv ((distBind d k).map f) (distBind d (fun a => (k a).map f))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hPerEq : distPeriod d (fun a => (k a).map f) = distPeriod d k := rfl
  have hCardL : ((distBind d k).map f).card = d.card * distPeriod d k := rfl
  have hCardR : (distBind d (fun a => (k a).map f)).card = d.card * distPeriod d k := by
    change d.card * distPeriod d (fun a => (k a).map f) = _
    rw [hPerEq]
  rw [hCardL, hCardR, mass_map_local, bind_mass_local, bind_mass_local, hPerEq]
  congr 1
  unfold distMass
  refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
  have hM := mass_map_local (k a) f obs
  unfold distMass at hM
  rw [hM]
  rfl

theorem distBind_inner_congr_tv_zero {α β : Type} [DecidableEq β]
    (d : SampleDist α) {k₁ k₂ : α → SampleDist β}
    (hk : ∀ a ∈ d.vals, (SampleDist.tv (k₁ a) (k₂ a)).num = 0) :
    (SampleDist.tv (distBind d k₁) (distBind d k₂)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := distPeriod d k₁
  let P2 := distPeriod d k₂
  have hCard1 : (distBind d k₁).card = d.card * P1 := rfl
  have hCard2 : (distBind d k₂).card = d.card * P2 := rfl
  rw [hCard1, hCard2, bind_mass_local, bind_mass_local]
  unfold distMass
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  have hTrans := mass_transfer_local (hk a ha) obs
  have hCancel1 : (k₁ a).card * (P1 / (k₁ a).card) = P1 := Nat.mul_div_cancel' (distPeriod_dvd ha)
  have hCancel2 : (k₂ a).card * (P2 / (k₂ a).card) = P2 := Nat.mul_div_cancel' (distPeriod_dvd ha)
  calc
    distMass (k₁ a) obs * (P1 / (k₁ a).card) * (d.card * P2)
        = d.card * (distMass (k₁ a) obs * ((k₂ a).card * (P2 / (k₂ a).card))) * (P1 / (k₁ a).card) := by
            rw [hCancel2]; ac_rfl
    _ = d.card * ((distMass (k₁ a) obs * (k₂ a).card) * (P2 / (k₂ a).card)) * (P1 / (k₁ a).card) := by ac_rfl
    _ = d.card * ((distMass (k₂ a) obs * (k₁ a).card) * (P2 / (k₂ a).card)) * (P1 / (k₁ a).card) := by
          rw [hTrans]
    _ = distMass (k₂ a) obs * (P2 / (k₂ a).card) * (d.card * ((k₁ a).card * (P1 / (k₁ a).card))) := by ac_rfl
    _ = distMass (k₂ a) obs * (P2 / (k₂ a).card) * (d.card * P1) := by rw [hCancel1]

theorem distBind_outer_mass_tv_zero {α β : Type} [DecidableEq β]
    (d₁ d₂ : SampleDist α) (k : α → SampleDist β)
    (hMass : ∀ g : α → Nat, distMass d₁ g * d₂.card = distMass d₂ g * d₁.card)
    (hSupp12 : ∀ a ∈ d₁.vals, a ∈ d₂.vals) :
    (SampleDist.tv (distBind d₁ k) (distBind d₂ k)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P1 := distPeriod d₁ k
  let P2 := distPeriod d₂ k
  have hCard1 : (distBind d₁ k).card = d₁.card * P1 := rfl
  have hCard2 : (distBind d₂ k).card = d₂.card * P2 := rfl
  rw [hCard1, hCard2, bind_mass_local, bind_mass_local]
  let g2 : α → Nat := fun a => distMass (k a) obs * (P2 / (k a).card)
  have hRow : ∀ a ∈ d₁.vals,
      (distMass (k a) obs * (P1 / (k a).card)) * P2 = g2 a * P1 := by
    intro a ha1
    have ha2 := hSupp12 a ha1
    have hC1 : (k a).card * (P1 / (k a).card) = P1 := Nat.mul_div_cancel' (distPeriod_dvd ha1)
    have hC2 : (k a).card * (P2 / (k a).card) = P2 := Nat.mul_div_cancel' (distPeriod_dvd ha2)
    dsimp only [g2]
    calc
      (distMass (k a) obs * (P1 / (k a).card)) * P2
          = distMass (k a) obs * (P1 / (k a).card) * ((k a).card * (P2 / (k a).card)) := by rw [hC2]
      _ = (distMass (k a) obs * (P2 / (k a).card)) * ((k a).card * (P1 / (k a).card)) := by ac_rfl
      _ = (distMass (k a) obs * (P2 / (k a).card)) * P1 := by rw [hC1]
  have hD1 :
      distMass d₁ (fun a => distMass (k a) obs * (P1 / (k a).card)) * P2 = distMass d₁ g2 * P1 := by
    unfold distMass
    rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    exact congrArg listSumNat (List.map_congr_left hRow)
  calc
    distMass d₁ (fun a => distMass (k a) obs * (P1 / (k a).card)) * (d₂.card * P2)
        = (distMass d₁ (fun a => distMass (k a) obs * (P1 / (k a).card)) * P2) * d₂.card := by ac_rfl
    _ = (distMass d₁ g2 * d₂.card) * P1 := by rw [hD1]; ac_rfl
    _ = (distMass d₂ g2 * d₁.card) * P1 := by rw [hMass g2]
    _ = distMass d₂ g2 * (d₁.card * P1) := by ac_rfl

theorem distProduct_bind_tv_zero {α β γ : Type} [DecidableEq γ]
    (d₁ : SampleDist α) (d₂ : SampleDist β) (k : α × β → SampleDist γ) :
    (SampleDist.tv
      (distBind (distProduct d₁ d₂) k)
      (distBind d₁ (fun a => distBind d₂ (fun b => k (a, b))))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P_prod := distPeriod (distProduct d₁ d₂) k
  let P_b := fun a => distPeriod d₂ (fun b => k (a, b))
  let P_a := distPeriod d₁ (fun a => distBind d₂ (fun b => k (a, b)))
  have hCardL : (distBind (distProduct d₁ d₂) k).card = d₁.card * d₂.card * P_prod := rfl
  have hCardR : (distBind d₁ (fun a => distBind d₂ (fun b => k (a, b)))).card = d₁.card * P_a := rfl
  rw [hCardL, hCardR, bind_mass_local, bind_mass_local, product_mass_local]
  have hInProd : ∀ a ∈ d₁.vals, ∀ b ∈ d₂.vals, (a, b) ∈ (distProduct d₁ d₂).vals :=
    fun _ ha _ hb => mem_product_vals ha hb
  have hLhsExp :
      distMass d₁ (fun x => distMass d₂ (fun y => distMass (k (x, y)) obs * (P_prod / (k (x, y)).card))) =
      listSumNat (d₁.vals.map fun a =>
        listSumNat (d₂.vals.map fun b => distMass (k (a, b)) obs * (P_prod / (k (a, b)).card))) := rfl
  have hRhsExp :
      distMass d₁ (fun a => distMass (distBind d₂ (fun b => k (a, b))) obs * (P_a / (distBind d₂ (fun b => k (a, b))).card)) =
      listSumNat (d₁.vals.map fun a =>
        listSumNat (d₂.vals.map fun b => distMass (k (a, b)) obs * (P_b a / (k (a, b)).card)) *
          (P_a / (d₂.card * P_b a))) := by
    unfold distMass
    refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
    have hInner := bind_mass_local d₂ (fun b => k (a, b)) obs
    have hCardB : (distBind d₂ (fun b => k (a, b))).card = d₂.card * P_b a := rfl
    rw [hCardB]
    exact congrArg (· * (P_a / (d₂.card * P_b a))) hInner
  change distMass d₁ (fun x => distMass d₂ (fun y => distMass (k (x, y)) obs * (P_prod / (k (x, y)).card))) *
      (d₁.card * P_a) =
    distMass d₁ (fun a => distMass (distBind d₂ (fun b => k (a, b))) obs * (P_a / (distBind d₂ (fun b => k (a, b))).card)) *
      (d₁.card * d₂.card * P_prod)
  rw [hLhsExp, hRhsExp, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun b hb => ?_)
  have hCProd : (k (a, b)).card * (P_prod / (k (a, b)).card) = P_prod :=
    Nat.mul_div_cancel' (distPeriod_dvd (hInProd a ha b hb))
  have hCB : (k (a, b)).card * (P_b a / (k (a, b)).card) = P_b a :=
    Nat.mul_div_cancel' (distPeriod_dvd hb)
  have hCardBindB : (distBind d₂ (fun b' => k (a, b'))).card = d₂.card * P_b a := rfl
  have hCA : (d₂.card * P_b a) * (P_a / (d₂.card * P_b a)) = P_a :=
    Nat.mul_div_cancel' (by rw [← hCardBindB]; exact distPeriod_dvd ha)
  apply Nat.eq_of_mul_eq_mul_right (k (a, b)).cardPos
  let M_k := distMass (k (a, b)) obs
  change M_k * (P_prod / (k (a, b)).card) * (d₁.card * P_a) * (k (a, b)).card =
    M_k * (P_b a / (k (a, b)).card) * (P_a / (d₂.card * P_b a)) * (d₁.card * d₂.card * P_prod) * (k (a, b)).card
  have hL :
      M_k * (P_prod / (k (a, b)).card) * (d₁.card * P_a) * (k (a, b)).card =
      M_k * d₁.card * P_prod * P_a := by
    calc
      _ = M_k * d₁.card * ((k (a, b)).card * (P_prod / (k (a, b)).card)) * P_a := by ac_rfl
      _ = M_k * d₁.card * P_prod * P_a := by rw [hCProd]
  have hR :
      M_k * (P_b a / (k (a, b)).card) * (P_a / (d₂.card * P_b a)) *
        (d₁.card * d₂.card * P_prod) * (k (a, b)).card =
      M_k * d₁.card * P_prod * P_a := by
    calc
      _ = M_k * d₁.card * P_prod *
          ((d₂.card * ((k (a, b)).card * (P_b a / (k (a, b)).card))) * (P_a / (d₂.card * P_b a))) := by ac_rfl
      _ = M_k * d₁.card * P_prod * ((d₂.card * P_b a) * (P_a / (d₂.card * P_b a))) := by rw [hCB]
      _ = M_k * d₁.card * P_prod * P_a := by rw [hCA]
  rw [hL, hR]

theorem distBind_comm_tv_zero {α β γ : Type} [DecidableEq γ]
    (d₁ : SampleDist α) (d₂ : SampleDist β) (k : α → β → SampleDist γ) :
    (SampleDist.tv
      (distBind d₁ (fun a => distBind d₂ (fun b => k a b)))
      (distBind d₂ (fun b => distBind d₁ (fun a => k a b)))).num = 0 := by
  refine tv_zero_trans
    (sampleDist_tv_zero_symm (distProduct_bind_tv_zero d₁ d₂ (fun p => k p.1 p.2))) ?_
  refine tv_zero_trans ?_
    (distProduct_bind_tv_zero d₂ d₁ (fun q => k q.2 q.1))
  rw [tv_zero_iff_forall_mass]
  intro obs
  let P12 := distPeriod (distProduct d₁ d₂) (fun p => k p.1 p.2)
  let P21 := distPeriod (distProduct d₂ d₁) (fun q => k q.2 q.1)
  have hCard12 : (distBind (distProduct d₁ d₂) (fun p => k p.1 p.2)).card = d₁.card * d₂.card * P12 := rfl
  have hCard21 : (distBind (distProduct d₂ d₁) (fun q => k q.2 q.1)).card = d₂.card * d₁.card * P21 := rfl
  rw [hCard12, hCard21, bind_mass_local, bind_mass_local, product_mass_local, product_mass_local]
  have hIn12 : ∀ a ∈ d₁.vals, ∀ b ∈ d₂.vals, (a, b) ∈ (distProduct d₁ d₂).vals :=
    fun _ ha _ hb => mem_product_vals ha hb
  have hIn21 : ∀ a ∈ d₁.vals, ∀ b ∈ d₂.vals, (b, a) ∈ (distProduct d₂ d₁).vals :=
    fun _ ha _ hb => mem_product_vals hb ha
  unfold distMass
  rw [listSumNat_map_swap d₂.vals d₁.vals]
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun a ha => ?_)
  rw [← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  refine congrArg listSumNat (List.map_congr_left fun b hb => ?_)
  have hC12 : (k a b).card * (P12 / (k a b).card) = P12 :=
    Nat.mul_div_cancel' (distPeriod_dvd (hIn12 a ha b hb))
  have hC21 : (k a b).card * (P21 / (k a b).card) = P21 :=
    Nat.mul_div_cancel' (distPeriod_dvd (hIn21 a ha b hb))
  apply Nat.eq_of_mul_eq_mul_right (k a b).cardPos
  let M_k := listSumNat ((k a b).vals.map obs)
  change M_k * (P12 / (k a b).card) * (d₂.card * d₁.card * P21) * (k a b).card =
    M_k * (P21 / (k a b).card) * (d₁.card * d₂.card * P12) * (k a b).card
  have hL : M_k * (P12 / (k a b).card) * (d₂.card * d₁.card * P21) * (k a b).card =
      M_k * d₁.card * d₂.card * P12 * P21 := by
    calc
      _ = M_k * d₁.card * d₂.card * ((k a b).card * (P12 / (k a b).card)) * P21 := by ac_rfl
      _ = M_k * d₁.card * d₂.card * P12 * P21 := by rw [hC12]
  have hR : M_k * (P21 / (k a b).card) * (d₁.card * d₂.card * P12) * (k a b).card =
      M_k * d₁.card * d₂.card * P12 * P21 := by
    calc
      _ = M_k * d₁.card * d₂.card * P12 * ((k a b).card * (P21 / (k a b).card)) := by ac_rfl
      _ = M_k * d₁.card * d₂.card * P12 * P21 := by rw [hC21]
  rw [hL, hR]

theorem distBind_tv_le_of_pointwise {α β : Type} [DecidableEq β]
    (d : SampleDist α) (k₁ k₂ : α → SampleDist β) (ε : QProb)
    (hk : ∀ s ∈ d.vals, QProb.le (SampleDist.tv (k₁ s) (k₂ s)) ε) :
    QProb.le (SampleDist.tv (distBind d k₁) (distBind d k₂)) ε := by
  let D1 := distBind d k₁
  let D2 := distBind d k₂
  let P1 := distPeriod d k₁
  let P2 := distPeriod d k₂
  let supp := dedupList (D1.vals ++ D2.vals)
  have hNodup : VecNodup supp := nodup_dedupList _
  have hCountBind1 : ∀ x : β,
      countIn x D1.vals =
        listSumNat (d.vals.map fun s => countIn x (k₁ s).vals * (P1 / (k₁ s).card)) := by
    intro x
    rw [← mass_count_local, bind_mass_local]
    change listSumNat (d.vals.map fun s => distMass (k₁ s) (fun y => if y = x then 1 else 0) * (P1 / (k₁ s).card)) = _
    refine congrArg listSumNat (List.map_congr_left fun s _ => ?_)
    rw [mass_count_local]
  have hCountBind2 : ∀ x : β,
      countIn x D2.vals =
        listSumNat (d.vals.map fun s => countIn x (k₂ s).vals * (P2 / (k₂ s).card)) := by
    intro x
    rw [← mass_count_local, bind_mass_local]
    change listSumNat (d.vals.map fun s => distMass (k₂ s) (fun y => if y = x then 1 else 0) * (P2 / (k₂ s).card)) = _
    refine congrArg listSumNat (List.map_congr_left fun s _ => ?_)
    rw [mass_count_local]
  have hCard1 : D1.card = d.card * P1 := rfl
  have hCard2 : D2.card = d.card * P2 := rfl
  have hExactNumBound :
      (SampleDist.tv D1 D2).num ≤
        listSumNat (d.vals.map fun s =>
          listSumNat (supp.map fun x =>
            absDiff
              (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
              (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)))) := by
    unfold SampleDist.tv
    dsimp only
    rw [← listSumNat_map_swap]
    apply listSumNat_map_le
    intro x _
    rw [hCountBind1 x, hCountBind2 x, hCard1, hCard2,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    exact absDiff_sum_le d.vals _ _
  have hRowBound : ∀ s ∈ d.vals,
      listSumNat (supp.map fun x =>
        absDiff
          (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
          (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))) * ε.den ≤
      ε.num * (2 * d.card * P1 * P2) := by
    intro s hs
    have hC1 : (k₁ s).card * (P1 / (k₁ s).card) = P1 := Nat.mul_div_cancel' (distPeriod_dvd hs)
    have hC2 : (k₂ s).card * (P2 / (k₂ s).card) = P2 := Nat.mul_div_cancel' (distPeriod_dvd hs)
    let mult := d.card * (P1 / (k₁ s).card) * (P2 / (k₂ s).card)
    have hTermFactor : ∀ x : β,
        absDiff
          (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
          (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)) =
        absDiff (countIn x (k₁ s).vals * (k₂ s).card) (countIn x (k₂ s).vals * (k₁ s).card) * mult := by
      intro x
      rw [← absDiff_mul_right]
      congr 1
      · dsimp only [mult]
        calc
          countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2)
              = countIn x (k₁ s).vals * (P1 / (k₁ s).card) *
                  (d.card * ((k₂ s).card * (P2 / (k₂ s).card))) := by rw [hC2]
          _ = countIn x (k₁ s).vals * (k₂ s).card *
                (d.card * (P1 / (k₁ s).card) * (P2 / (k₂ s).card)) := by ac_rfl
      · dsimp only [mult]
        calc
          countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1)
              = countIn x (k₂ s).vals * (P2 / (k₂ s).card) *
                  (d.card * ((k₁ s).card * (P1 / (k₁ s).card))) := by rw [hC1]
          _ = countIn x (k₂ s).vals * (k₁ s).card *
                (d.card * (P1 / (k₁ s).card) * (P2 / (k₂ s).card)) := by ac_rfl
    have hSumEq :
        listSumNat (supp.map fun x =>
          absDiff
            (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
            (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))) =
        (SampleDist.tv (k₁ s) (k₂ s)).num * mult := by
      have hMap :
          (supp.map fun x =>
            absDiff
              (countIn x (k₁ s).vals * (P1 / (k₁ s).card) * (d.card * P2))
              (countIn x (k₂ s).vals * (P2 / (k₂ s).card) * (d.card * P1))) =
          supp.map (fun x =>
            absDiff (countIn x (k₁ s).vals * (k₂ s).card) (countIn x (k₂ s).vals * (k₁ s).card) * mult) :=
        List.map_congr_left fun x _ => hTermFactor x
      rw [hMap, listSumNat_map_mul_right]
      congr 1
      have hInSupp1 : ∀ x ∈ (k₁ s).vals, x ∈ supp := fun x hx =>
        (mem_dedupList_iff x _).mpr (List.mem_append_left _ (mem_bind_vals hs hx))
      have hInSupp2 : ∀ x ∈ (k₂ s).vals, x ∈ supp := fun x hx =>
        (mem_dedupList_iff x _).mpr (List.mem_append_right _ (mem_bind_vals hs hx))
      apply listSumNat_map_eq_of_support _ supp (dedupList ((k₁ s).vals ++ (k₂ s).vals))
        hNodup (nodup_dedupList _)
      intro x hne
      have hMem12 : x ∈ (k₁ s).vals ∨ x ∈ (k₂ s).vals := by
        by_cases h1 : x ∈ (k₁ s).vals
        · exact Or.inl h1
        · by_cases h2 : x ∈ (k₂ s).vals
          · exact Or.inr h2
          · exfalso
            rw [countIn_eq_zero_of_not_mem x h1, countIn_eq_zero_of_not_mem x h2] at hne
            simp [absDiff] at hne
      rcases hMem12 with hx1 | hx2
      · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx1),
               fun _ => hInSupp1 x hx1⟩
      · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx2),
               fun _ => hInSupp2 x hx2⟩
    rw [hSumEq]
    have hKs := hk s hs
    unfold QProb.le at hKs
    have hDenKs : (SampleDist.tv (k₁ s) (k₂ s)).den = 2 * (k₁ s).card * (k₂ s).card := rfl
    rw [hDenKs] at hKs
    have hScaled := Nat.mul_le_mul_right mult hKs
    calc
      (SampleDist.tv (k₁ s) (k₂ s)).num * mult * ε.den
          = (SampleDist.tv (k₁ s) (k₂ s)).num * ε.den * mult := by ac_rfl
      _ ≤ ε.num * (2 * (k₁ s).card * (k₂ s).card) * mult := hScaled
      _ = ε.num * (2 * d.card * ((k₁ s).card * (P1 / (k₁ s).card)) *
            ((k₂ s).card * (P2 / (k₂ s).card))) := by dsimp only [mult]; ac_rfl
      _ = ε.num * (2 * d.card * P1 * P2) := by rw [hC1, hC2]
  unfold QProb.le
  have hDenD : (SampleDist.tv D1 D2).den = 2 * (d.card * P1) * (d.card * P2) := rfl
  rw [hDenD]
  have hStep1 := Nat.mul_le_mul_right ε.den hExactNumBound
  rw [← listSumNat_map_mul_right] at hStep1
  have hStep2 := Nat.le_trans hStep1
    (listSumNat_map_le d.vals _ (fun _ => ε.num * (2 * d.card * P1 * P2)) hRowBound)
  rw [listSumNat_map_const] at hStep2
  have hLenD : d.vals.length = d.card := by
    rw [SampleDist.vals, List.length_map, length_finRange]
  rw [hLenD] at hStep2
  refine Nat.le_trans hStep2 (Nat.le_of_eq ?_)
  ac_rfl

private theorem get_finRange_map {α : Type} : (xs : List α) → (finRange xs.length).map xs.get = xs
  | [] => rfl
  | a :: xs => by
    simp only [List.length_cons, finRange, List.map_cons, List.map_map]
    exact congrArg (a :: ·) (get_finRange_map xs)

/-! ## 2. Cryptographic Agility (`AgilePoolVk`), Bounded Grace-Window Deprecation & `Pool5` Unified-Anonymity-Set Migration -/

/-- Cryptographic hardness assumption tag tracked in UC emulation cones and agile Pool5 VKs. -/
inductive CryptoPrimitiveTag where
  | sha3Qrom
  | blake3Rom
  | moduleSisKappaGe2
  | rlweRankGe2
  | volePrg
  | rank1SmoothRingSis
  | mlKem768
  | mlDsa65
  | shamirGfQ1
  deriving DecidableEq, Repr, Inhabited

/-- Assumption-cone liveness predicate: every primitive in `cone` is absent from `deprecated`. -/
def ConeActive (deprecated cone : List CryptoPrimitiveTag) : Prop :=
  ∀ tag ∈ cone, tag ∉ deprecated

deriving instance DecidableEq for PanZk.ZkLean.UpgradeFloor.Act
deriving instance DecidableEq for PanZk.ZkLean.UpgradeFloor.Code

/-- Agile `Pool5` verification key carrying its explicit assumption cone, `PoolTerms` descriptor
(`pool5Desc`), fungible `assetScope`, immutable frozen-exit `floorDigest`, and certified
`UpgradeFloor.Code` admission payload. -/
structure AgilePoolVk where
  vkId        : BitVec 64
  epoch       : Nat
  pool5Desc   : PanZk.Zkvm.SolanaSquared.Book.Dg
  /-- The descriptor of the depth-20 spend, which the leg reads once the note tree has grown past `4^12`. -/
  wideDesc    : PanZk.Zkvm.SolanaSquared.Book.Dg
  /-- What the orders of the account's flow curve are bound to, and the descriptor of the proof that settles one that waits. -/
  venue       : PanZk.Zkvm.SolanaSquared.Book.Dg
  selfDesc    : PanZk.Zkvm.SolanaSquared.Book.Dg
  assetScope  : BitVec 64
  /-- The digest of the account's key (`vk.shielded/v5`): its epochs and its floor are under it. -/
  key         : PanZk.Zkvm.SolanaSquared.Book.Dg
  floorDigest : PanZk.Zkvm.SolanaSquared.Book.Dg
  upgradeCode : PanZk.ZkLean.UpgradeFloor.Code
  cone        : List CryptoPrimitiveTag
  deriving DecidableEq

/-- Project an `AgilePoolVk` onto the exact lane-18 `Pool5Leg.PoolTerms` committed under `boundKey`. -/
def AgilePoolVk.toPoolTerms (vk : AgilePoolVk) : PanZk.Zkvm.SolanaSquared.Pool5Leg.PoolTerms where
  asset     := vk.assetScope
  key       := vk.key
  pool5Desc := vk.pool5Desc
  wideDesc  := vk.wideDesc
  venue     := vk.venue
  selfDesc  := vk.selfDesc

/-- Bounded grace-window deprecation record for a compromised cryptographic primitive. -/
structure DeprecationPolicy where
  tag          : CryptoPrimitiveTag
  deprecatedAt : Nat
  graceEpochs  : Nat
  deriving DecidableEq, Repr

/-- Whether a deprecation policy has elapsed its bounded grace window at `curEpoch`. -/
def DeprecationPolicy.enforcedAt (p : DeprecationPolicy) (curEpoch : Nat) : Bool :=
  decide (p.deprecatedAt + p.graceEpochs ≤ curEpoch)

/-- Primitive tags actively retired at `curEpoch` under policy list `policies`. -/
def activeDeprecatedAt (policies : List DeprecationPolicy) (curEpoch : Nat) :
    List CryptoPrimitiveTag :=
  (policies.filter (·.enforcedAt curEpoch)).map (·.tag)

/-- Computable VK admission check against an active deprecated-primitive list. -/
def vkValid (deprecated : List CryptoPrimitiveTag) (vk : AgilePoolVk) : Bool :=
  vk.cone.all fun t => !memBool t deprecated

/-- Computable VK admission check at epoch `curEpoch` respecting bounded grace windows. -/
def vkValidAt (policies : List DeprecationPolicy) (curEpoch : Nat) (vk : AgilePoolVk) : Bool :=
  vkValid (activeDeprecatedAt policies curEpoch) vk

theorem vkValid_eq_true_iff (deprecated : List CryptoPrimitiveTag) (vk : AgilePoolVk) :
    vkValid deprecated vk = true ↔ ConeActive deprecated vk.cone := by
  unfold vkValid ConeActive
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    have hb := h t ht
    rw [Bool.not_eq_true'] at hb
    exact (memBool_eq_false_iff t deprecated).mp hb
  · intro h t ht
    rw [Bool.not_eq_true']
    exact (memBool_eq_false_iff t deprecated).mpr (h t ht)

/-- Cryptographic-agility registry for `Pool5` verification keys. -/
structure PoolAgilityRegistry where
  vks        : List AgilePoolVk
  deprecated : List CryptoPrimitiveTag

/-- Immediately deprecate a single cryptographic assumption `tag` in `reg`. -/
def deprecateAssumption (tag : CryptoPrimitiveTag) (reg : PoolAgilityRegistry) :
    PoolAgilityRegistry :=
  { reg with deprecated := tag :: reg.deprecated }

/-- **Minimal Assumption-Cone Invalidation (`deprecateAssumption_minimal_invalidation`):**
Deprecating `tag` invalidates a previously valid `AgilePoolVk` **if and only if** `tag ∈ vk.cone`,
guaranteeing zero collateral invalidation of orthogonal VKs. -/
theorem deprecateAssumption_minimal_invalidation
    (reg : PoolAgilityRegistry) (tag : CryptoPrimitiveTag) (vk : AgilePoolVk)
    (hWasValid : vkValid reg.deprecated vk = true) :
    vkValid (deprecateAssumption tag reg).deprecated vk = false ↔ tag ∈ vk.cone := by
  have hPrev : ConeActive reg.deprecated vk.cone := (vkValid_eq_true_iff reg.deprecated vk).mp hWasValid
  constructor
  · intro hNowFalse
    by_cases hIn : tag ∈ vk.cone
    · exact hIn
    · exfalso
      have hNowTrue : vkValid (deprecateAssumption tag reg).deprecated vk = true := by
        rw [vkValid_eq_true_iff]
        intro t ht hMem
        cases List.mem_cons.mp hMem with
        | inl hEq => exact hIn (hEq ▸ ht)
        | inr hOld => exact hPrev t ht hOld
      rw [hNowTrue] at hNowFalse
      cases hNowFalse
  · intro hIn
    cases hVal : vkValid (deprecateAssumption tag reg).deprecated vk with
    | false => rfl
    | true =>
      exfalso
      have hNotDep := (vkValid_eq_true_iff _ vk).mp hVal tag hIn
      exact hNotDep (.head _)

/-- Zero-collateral corollary for orthogonal verification keys. -/
theorem deprecateAssumption_preserves_orthogonal_vk
    (reg : PoolAgilityRegistry) (tag : CryptoPrimitiveTag) (vk : AgilePoolVk)
    (hWasValid : vkValid reg.deprecated vk = true) (hNotIn : tag ∉ vk.cone) :
    vkValid (deprecateAssumption tag reg).deprecated vk = true := by
  cases hVal : vkValid (deprecateAssumption tag reg).deprecated vk with
  | true => rfl
  | false =>
    exact absurd ((deprecateAssumption_minimal_invalidation reg tag vk hWasValid).mp hVal) hNotIn

/-- Single rolling epoch upgrade step preserving `assetScope`, `floorDigest`, and `UpgradeFloor`
admission while advancing epoch and excluding deprecated assumptions. -/
def ValidPoolEpochStep (deprecated : List CryptoPrimitiveTag)
    (vkOld vkNew : AgilePoolVk) : Prop :=
  vkOld.epoch < vkNew.epoch ∧
  vkNew.assetScope = vkOld.assetScope ∧
  vkNew.floorDigest = vkOld.floorDigest ∧
  PanZk.ZkLean.UpgradeFloor.FloorStatement vkNew.upgradeCode ∧
  vkValid deprecated vkNew = true

/-- Multi-epoch rolling migration chain from `vkStart` to `vkEnd`. -/
inductive ValidPoolEpochChain (deprecated : List CryptoPrimitiveTag) :
    AgilePoolVk → AgilePoolVk → Prop where
  | single {vkOld vkNew : AgilePoolVk}
      (hStep : ValidPoolEpochStep deprecated vkOld vkNew) :
      ValidPoolEpochChain deprecated vkOld vkNew
  | step {vkStart vkMid vkEnd : AgilePoolVk}
      (hHead : ValidPoolEpochStep deprecated vkStart vkMid)
      (hTail : ValidPoolEpochChain deprecated vkMid vkEnd) :
      ValidPoolEpochChain deprecated vkStart vkEnd

/-- Multi-epoch rolling migration preserves `assetScope` fungibility, `floorDigest` exit safety,
strict epoch ordering, `UpgradeFloor` admission, and purges `compromised`. -/
theorem agileEpochUpgrade_preserves_assetId_and_floor
    {deprecated : List CryptoPrimitiveTag} {vkOld vkNew : AgilePoolVk}
    (compromised : CryptoPrimitiveTag)
    (hComp : compromised ∈ deprecated)
    (hChain : ValidPoolEpochChain deprecated vkOld vkNew) :
    vkNew.assetScope = vkOld.assetScope ∧
    vkNew.floorDigest = vkOld.floorDigest ∧
    vkOld.epoch < vkNew.epoch ∧
    PanZk.ZkLean.UpgradeFloor.FloorStatement vkNew.upgradeCode ∧
    compromised ∉ vkNew.cone ∧
    vkValid deprecated vkNew = true := by
  induction hChain with
  | @single a b hStep =>
    obtain ⟨hEp, hAsset, hFloor, hUpg, hValid⟩ := hStep
    have hNotIn : compromised ∉ b.cone := fun hIn =>
      (vkValid_eq_true_iff deprecated b).mp hValid compromised hIn hComp
    exact ⟨hAsset, hFloor, hEp, hUpg, hNotIn, hValid⟩
  | @step a mid b hHead _ ih =>
    obtain ⟨hEp1, hAsset1, hFloor1, _, _⟩ := hHead
    obtain ⟨hAsset2, hFloor2, hEp2, hUpg, hNotIn, hValid⟩ := ih
    exact ⟨hAsset2.trans hAsset1, hFloor2.trans hFloor1, Nat.lt_trans hEp1 hEp2, hUpg, hNotIn, hValid⟩

/-- Live `Pool5` shielded-account state with agile multi-VK admission sharing ONE unified
`NoteLedger` commitment tree, anchor ring, and nullifier set. -/
structure UnifiedPool5State where
  poolScope   : List (BitVec 64)
  noteTree    : List PanZk.Pool.NoteLedger.Note
  anchors     : List (List (BitVec 64))
  nullifiers  : List (List (BitVec 64))
  activeVks   : List AgilePoolVk
  assetScope  : BitVec 64
  floorDigest : PanZk.Zkvm.SolanaSquared.Book.Dg
  policies    : List DeprecationPolicy
  curEpoch    : Nat
  publicExits : Nat

/-- Admission predicate for migrating a unified `Pool5` pool from `vkOld` to `vkNew` under
`UpgradeFloor` with a bounded grace window `graceEpochs` retiring `compromised`. -/
structure ValidPool5Migration (st : UnifiedPool5State) (vkOld vkNew : AgilePoolVk)
    (compromised : CryptoPrimitiveTag) (graceEpochs : Nat) : Prop where
  oldRegistered   : vkOld ∈ st.activeVks
  oldMatchesScope : vkOld.assetScope = st.assetScope ∧ vkOld.floorDigest = st.floorDigest
  epochAdvances   : vkOld.epoch < vkNew.epoch
  sameAssetScope  : vkNew.assetScope = vkOld.assetScope
  sameFloorDigest : vkNew.floorDigest = vkOld.floorDigest
  floorAdmitted   : PanZk.ZkLean.UpgradeFloor.FloorStatement vkNew.upgradeCode
  purgedCompromised : compromised ∉ vkNew.cone
  newValidAfterGrace :
    ConeActive (activeDeprecatedAt st.policies (st.curEpoch + graceEpochs)) vkNew.cone

/-- State transition admitting `vkNew` and scheduling bounded-grace deprecation of `compromised`
without touching the unified note commitment tree, anchors, nullifiers, or forcing public exits. -/
def migratePool5Vk (st : UnifiedPool5State) (vkNew : AgilePoolVk)
    (compromised : CryptoPrimitiveTag) (graceEpochs : Nat) : UnifiedPool5State :=
  { st with
    activeVks := vkNew :: st.activeVks
    policies  := ⟨compromised, st.curEpoch, graceEpochs⟩ :: st.policies }

private theorem mem_activeDeprecatedAt_cons (p : DeprecationPolicy) (ps : List DeprecationPolicy)
    (e : Nat) (t : CryptoPrimitiveTag) :
    t ∈ activeDeprecatedAt (p :: ps) e ↔
      (p.enforcedAt e = true ∧ t = p.tag) ∨ t ∈ activeDeprecatedAt ps e := by
  unfold activeDeprecatedAt
  simp only [List.filter_cons]
  cases p.enforcedAt e <;> simp

/-- **`agile_pool5_upgrade_preserves_anonymity_set`:**
Admitting a successor `vkNew` certified under `UpgradeFloor.FloorStatement` while deprecating a
compromised primitive tag in `vkOld` after a bounded grace window `graceEpochs`:
1. Preserves a **single unified note commitment tree** (`noteTree`, `NoteLedger.leavesOf`,
   `anchors`, and `nullifiers` are identically preserved — zero anonymity-set fragmentation);
2. Forces **zero public unshield-reshield exits** (`publicExits` unchanged);
3. Preserves `assetScope` fungibility and `floorDigest` frozen-exit safety under `UpgradeFloor`;
4. Keeps `vkOld` spendable strictly inside the grace window (`e < st.curEpoch + graceEpochs`),
   retires `vkOld` once `e = st.curEpoch + graceEpochs`, admits `vkNew` with `compromised ∉ vkNew.cone`,
   and preserves every orthogonal VK whose cone excludes `compromised`. -/
theorem agile_pool5_upgrade_preserves_anonymity_set
    (st : UnifiedPool5State) (vkOld vkNew : AgilePoolVk)
    (compromised : CryptoPrimitiveTag) (graceEpochs : Nat)
    (hMig : ValidPool5Migration st vkOld vkNew compromised graceEpochs)
    (hCompInOld : compromised ∈ vkOld.cone) :
    let st' := migratePool5Vk st vkNew compromised graceEpochs
    st'.noteTree = st.noteTree ∧
    PanZk.Pool.NoteLedger.leavesOf st'.noteTree = PanZk.Pool.NoteLedger.leavesOf st.noteTree ∧
    st'.anchors = st.anchors ∧
    st'.nullifiers = st.nullifiers ∧
    st'.publicExits = st.publicExits ∧
    vkNew.assetScope = st.assetScope ∧
    vkNew.floorDigest = st.floorDigest ∧
    st'.assetScope = st.assetScope ∧
    st'.floorDigest = st.floorDigest ∧
    PanZk.ZkLean.UpgradeFloor.FloorStatement vkNew.upgradeCode ∧
    vkNew ∈ st'.activeVks ∧
    vkOld ∈ st'.activeVks ∧
    (∀ e, e < st.curEpoch + graceEpochs →
      vkValidAt st.policies e vkOld = true →
      vkValidAt st'.policies e vkOld = true) ∧
    vkValidAt st'.policies (st.curEpoch + graceEpochs) vkOld = false ∧
    vkValidAt st'.policies (st.curEpoch + graceEpochs) vkNew = true ∧
    (∀ vkOther e, vkValidAt st.policies e vkOther = true →
      compromised ∉ vkOther.cone →
      vkValidAt st'.policies e vkOther = true) := by
  intro st'
  let newPol : DeprecationPolicy := ⟨compromised, st.curEpoch, graceEpochs⟩
  have hEnfBefore : ∀ e, e < st.curEpoch + graceEpochs → newPol.enforcedAt e = false := by
    intro e he
    unfold newPol DeprecationPolicy.enforcedAt
    exact decide_eq_false (Nat.not_le_of_lt he)
  have hEnfAt : newPol.enforcedAt (st.curEpoch + graceEpochs) = true := by
    unfold newPol DeprecationPolicy.enforcedAt
    exact decide_eq_true (Nat.le_refl _)
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    hMig.sameAssetScope.trans hMig.oldMatchesScope.1,
    hMig.sameFloorDigest.trans hMig.oldMatchesScope.2,
    rfl, rfl, hMig.floorAdmitted, .head _, .tail _ hMig.oldRegistered,
    ?_, ?_, ?_, ?_⟩
  · -- Inside bounded grace window: `vkOld` remains spendable for zero-disruption migration.
    intro e he hValOld
    rw [vkValidAt, vkValid_eq_true_iff] at hValOld ⊢
    intro t ht hIn
    rcases (mem_activeDeprecatedAt_cons newPol st.policies e t).mp hIn with ⟨hEnf, _⟩ | hPrev
    · rw [hEnfBefore e he] at hEnf; cases hEnf
    · exact hValOld t ht hPrev
  · -- At grace expiry: `vkOld` is retired because `compromised ∈ vkOld.cone`.
    cases hVal : vkValidAt st'.policies (st.curEpoch + graceEpochs) vkOld with
    | false => rfl
    | true =>
      exfalso
      have hAct := (vkValid_eq_true_iff _ vkOld).mp hVal compromised hCompInOld
      exact hAct ((mem_activeDeprecatedAt_cons newPol st.policies _ compromised).mpr
        (Or.inl ⟨hEnfAt, rfl⟩))
  · -- At grace expiry: `vkNew` is admitted because `compromised ∉ vkNew.cone`.
    rw [vkValidAt, vkValid_eq_true_iff]
    intro t ht hIn
    rcases (mem_activeDeprecatedAt_cons newPol st.policies _ t).mp hIn with ⟨_, rfl⟩ | hPrev
    · exact hMig.purgedCompromised ht
    · exact hMig.newValidAfterGrace t ht hPrev
  · -- Zero collateral invalidation for orthogonal VKs.
    intro vkOther e hValOther hNotIn
    rw [vkValidAt, vkValid_eq_true_iff] at hValOther ⊢
    intro t ht hIn
    rcases (mem_activeDeprecatedAt_cons newPol st.policies e t).mp hIn with ⟨_, rfl⟩ | hPrev
    · exact hNotIn ht
    · exact hValOther t ht hPrev

/-! ### 2.1 VK-Independent Nullifiers & Cross-VK Grace-Window Double-Spend Prevention -/

/-- Canonical `Pool5` nullifier derivation: depends strictly on `(sk, cm, leafIdx, scope)` —
NEVER on `vkId`, `pool5Desc`, or `cone`. Migration authenticates verification keys, never a new
nullifier namespace. -/
def vkIndependentNullifier (sk cm : List (BitVec 64)) (leafIdx : BitVec 64)
    (scope : List (BitVec 64)) : List (BitVec 64) :=
  PanZk.Pool.Pool5Spend.note5Nullifier sk cm leafIdx scope

/-- Registration checks the entire admitted key, including epoch, timing and upgrade code. -/
def vkRegistered (st : UnifiedPool5State) (vk : AgilePoolVk) : Bool :=
  memBool vk st.activeVks && (vk.assetScope == st.assetScope) && (vk.floorDigest == st.floorDigest)

/-- Internal freshness check shared with the broken-tag control. Only the witness
transition below accepts a spend. The ledger clock determines grace. -/
private def UnifiedPool5State.recordUnderVk (st : UnifiedPool5State) (vk : AgilePoolVk) (e : Nat)
    (anchor nf : List (BitVec 64)) : Option UnifiedPool5State :=
  if e = st.curEpoch ∧ vkRegistered st vk = true ∧ vkValidAt st.policies st.curEpoch vk = true ∧
     anchor ∈ st.anchors ∧ nf ∉ st.nullifiers then
    some { st with nullifiers := nf :: st.nullifiers }
  else
    none

/-- **Cross-VK Grace-Window Double-Spend Prevention (`cross_vk_grace_double_spend_rejected`):**
For ANY two verification keys `vk1, vk2` (including `vkOld` followed by `vkNew`, `vkNew` followed
by `vkOld`, old-proof/new-state, new-proof/old-state, or identical public inputs under distinct
VKs) and ANY two epochs `e1, e2` and anchors `a1, a2`:
once a note with VK-independent nullifier `nf = vkIndependentNullifier sk cm leafIdx scope` is
spent under `vk1`, ANY subsequent spend of that same note under `vk2` is unconditionally refused
(`none`), even while both VKs remain live inside the grace window. -/
theorem cross_vk_grace_double_spend_rejected
    (st st1 : UnifiedPool5State) (vk1 vk2 : AgilePoolVk) (e1 e2 : Nat)
    (a1 a2 : List (BitVec 64))
    (sk cm scope : List (BitVec 64)) (leafIdx : BitVec 64)
    (hFirst : st.recordUnderVk vk1 e1 a1 (vkIndependentNullifier sk cm leafIdx scope) = some st1) :
    vkIndependentNullifier sk cm leafIdx scope ∈ st1.nullifiers ∧
    st1.recordUnderVk vk2 e2 a2 (vkIndependentNullifier sk cm leafIdx scope) = none := by
  unfold UnifiedPool5State.recordUnderVk at hFirst ⊢
  split at hFirst
  · cases hFirst
    refine ⟨.head _, ite_eq_right ?_⟩
    intro h
    exact h.2.2.2.2 (.head _)
  · cases hFirst

/-- Real `Pool5Spend` circuit-opening spend witness tied directly to `PanZk.Pool.Pool5Spend.ValidInput5`
(note commitment, quad-Merkle membership under `anchor`, spend key `skSpend`, and canonical
VK-independent `note5Nullifier`), authenticated under a registered `AgilePoolVk`. -/
structure Pool5SpendWitness (d : Nat) (scope : List (BitVec 64)) where
  vk       : AgilePoolVk
  anchor   : List (BitVec 64)
  nf       : List (BitVec 64)
  asset    : List (BitVec 64)
  value    : BitVec 64
  input    : PanZk.Pool.Pool5Spend.ValidInput5 d anchor scope nf asset value
  notDummy : input.isDummy = false

/-- Spend only an authenticated, non-dummy input. The opening supplies its canonical
nullifier via `ValidInput5.hnf` and its exact membership via `ValidInput5.hrealMember`. -/
def UnifiedPool5State.spendUnderVk {d : Nat} {scope : List (BitVec 64)}
    (st : UnifiedPool5State) (epoch : Nat) (w : Pool5SpendWitness d scope) :
    Option UnifiedPool5State :=
  if scope = st.poolScope then st.recordUnderVk w.vk epoch w.anchor w.nf else none

/-- The relational transition is the graph of the checked computation. -/
def SpendStep {d : Nat} {scope : List (BitVec 64)}
    (st : UnifiedPool5State) (epoch : Nat) (w : Pool5SpendWitness d scope)
    (st' : UnifiedPool5State) : Prop :=
  st.spendUnderVk epoch w = some st'

theorem spendStep_iff {d : Nat} {scope : List (BitVec 64)}
    {st st' : UnifiedPool5State} {epoch : Nat} {w : Pool5SpendWitness d scope} :
    SpendStep st epoch w st' ↔
      scope = st.poolScope ∧ epoch = st.curEpoch ∧ vkRegistered st w.vk = true ∧
      vkValidAt st.policies st.curEpoch w.vk = true ∧ w.anchor ∈ st.anchors ∧
      w.nf ∉ st.nullifiers ∧ { st with nullifiers := w.nf :: st.nullifiers } = st' := by
  simp only [SpendStep, UnifiedPool5State.spendUnderVk, UnifiedPool5State.recordUnderVk,
    Option.ite_none_right_eq_some, Option.some.injEq, and_assoc]

theorem stale_epoch_spend_rejected {d : Nat} {scope : List (BitVec 64)}
    (st : UnifiedPool5State) (epoch : Nat) (w : Pool5SpendWitness d scope)
    (h : epoch ≠ st.curEpoch) : st.spendUnderVk epoch w = none := by
  simp [UnifiedPool5State.spendUnderVk, UnifiedPool5State.recordUnderVk, h]

/-- Canonical `ValidInput5` nullifier equality: two real `Pool5SpendWitness`es opening the exact
same note `(skSpend, noteCm, leafIdx)` under ANY two (possibly distinct!) `AgilePoolVk`s derive
the **exact same** `note5Nullifier` — neither `vkId`, `pool5Desc`, nor `cone` enters the nullifier. -/
theorem validInput5_nullifier_vk_independent {d : Nat} {scope : List (BitVec 64)}
    (w1 w2 : Pool5SpendWitness d scope)
    (hSk : w1.input.skSpend = w2.input.skSpend)
    (hAsset : w1.input.asset = w2.input.asset)
    (hAmt : w1.input.amt = w2.input.amt)
    (hGuard : w1.input.guardRoot = w2.input.guardRoot)
    (hApp : w1.input.appTag = w2.input.appTag)
    (hSalt : w1.input.salt = w2.input.salt)
    (hIdx : w1.input.leafIdx = w2.input.leafIdx) :
    w1.nf = w2.nf := by
  rw [w1.input.hnf, w2.input.hnf, hSk, hAsset, hAmt, hGuard, hApp, hSalt, hIdx]

/-- **Full Circuit-Opening Cross-VK Double-Spend Impossibility Across Arbitrary Migrations
(`cross_vk_opening_double_spend_rejected`):**
Suppose witness `w1` spends a real `Pool5` note under `w1.vk` at epoch `e1`, producing `st1`, and
`st2` is ANY later state whose nullifier set monotonically retains `st1.nullifiers` (including
after arbitrary `migratePool5Vk` additions, capability retirements, or unrelated spends).
Then ANY second witness `w2` opening the same note `(skSpend, asset, amt, guardRoot, appTag, salt, leafIdx)`
under ANY second `w2.vk` (whether `vkOld → vkNew`, `vkNew → vkOld`, old-proof/new-state, or
new-proof/old-state) is **unconditionally refused** (`¬ SpendStep st2 e2 w2 st3`)! -/
theorem cross_vk_opening_double_spend_rejected {d : Nat} {scope : List (BitVec 64)}
    {st st1 st2 st3 : UnifiedPool5State} {e1 e2 : Nat}
    (w1 w2 : Pool5SpendWitness d scope)
    (hSk : w1.input.skSpend = w2.input.skSpend)
    (hAsset : w1.input.asset = w2.input.asset)
    (hAmt : w1.input.amt = w2.input.amt)
    (hGuard : w1.input.guardRoot = w2.input.guardRoot)
    (hApp : w1.input.appTag = w2.input.appTag)
    (hSalt : w1.input.salt = w2.input.salt)
    (hIdx : w1.input.leafIdx = w2.input.leafIdx)
    (hFirst : SpendStep st e1 w1 st1)
    (hMono : ∀ nf ∈ st1.nullifiers, nf ∈ st2.nullifiers) :
    ¬ SpendStep st2 e2 w2 st3 := by
  intro hSecond
  have hNfEq : w1.nf = w2.nf :=
    validInput5_nullifier_vk_independent w1 w2 hSk hAsset hAmt hGuard hApp hSalt hIdx
  obtain ⟨_, _, _, _, _, _, rfl⟩ := spendStep_iff.mp hFirst
  obtain ⟨_, _, _, _, _, hFresh, _⟩ := spendStep_iff.mp hSecond
  have hIn1 : w2.nf ∈ w1.nf :: st.nullifiers := by rw [← hNfEq]; exact .head _
  exact hFresh (hMono w2.nf hIn1)

/-- `migratePool5Vk` preserves the nullifier namespace identically (hence monotonically). -/
theorem migratePool5Vk_preserves_nullifiers_mono
    (st : UnifiedPool5State) (vkNew : AgilePoolVk)
    (compromised : CryptoPrimitiveTag) (graceEpochs : Nat) :
    ∀ nf ∈ st.nullifiers, nf ∈ (migratePool5Vk st vkNew compromised graceEpochs).nullifiers :=
  fun _ h => h

/-! ### 2.2 Labelled Assumption-Cone Genealogy (No Silent Assumption Creep) -/

/-- A labelled succession step between two `AgilePoolVk`s:
- `zeroTrustRefinement` may only discard assumptions (`next.cone ⊆ old.cone`), never add one;
- `assumptionMigration` explicitly names the old and new cones and witnesses at least one new tag. -/
inductive PoolGenealogyLink (old next : AgilePoolVk) where
  | zeroTrustRefinement
      (hStep : ValidPoolEpochStep [] old next)
      (hSubset : ∀ tag ∈ next.cone, tag ∈ old.cone)
  | assumptionMigration
      (oldCone newCone : List CryptoPrimitiveTag)
      (hStep : ValidPoolEpochStep [] old next)
      (hSrc : oldCone = old.cone)
      (hDst : newCone = next.cone)
      (hAdded : ∃ tag ∈ newCone, tag ∉ oldCone)

theorem PoolGenealogyLink.step {a b : AgilePoolVk} (l : PoolGenealogyLink a b) :
    ValidPoolEpochStep [] a b := by
  cases l with
  | zeroTrustRefinement h _ => exact h
  | assumptionMigration _ _ h _ _ _ => exact h

/-- A `zeroTrustRefinement` never silently adds a cryptographic assumption: every active deprecation
policy that admitted `old` still admits `next`. -/
theorem zeroTrustRefinement_no_assumption_creep {old next : AgilePoolVk}
    (_hStep : ValidPoolEpochStep [] old next)
    (hSub : ∀ tag ∈ next.cone, tag ∈ old.cone)
    (dep : List CryptoPrimitiveTag) :
    ConeActive dep old.cone → ConeActive dep next.cone :=
  fun hOld tag ht => hOld tag (hSub tag ht)

/-- Historical genealogy chain recording every VK succession from `start` to `last`. -/
inductive PoolGenealogyChain (start : AgilePoolVk) : AgilePoolVk → Type where
  | genesis : PoolGenealogyChain start start
  | snoc {mid last : AgilePoolVk} (prior : PoolGenealogyChain start mid)
      (link : PoolGenealogyLink mid last) : PoolGenealogyChain start last

/-- Total accumulated cryptographic trust cone across every historical VK in the chain. -/
def PoolGenealogyChain.accumulatedCone {a : AgilePoolVk} : {b : AgilePoolVk} →
    PoolGenealogyChain a b → List CryptoPrimitiveTag
  | _, .genesis => a.cone
  | b, .snoc prior _ => prior.accumulatedCone ++ b.cone

/-- Historical chain validity against `dep`: every VK in the chain must have an active cone. -/
def PoolGenealogyChain.valid (dep : List CryptoPrimitiveTag) {a : AgilePoolVk} :
    {b : AgilePoolVk} → PoolGenealogyChain a b → Bool
  | _, .genesis => vkValid dep a
  | b, .snoc prior _ => prior.valid dep && vkValid dep b

theorem poolGenealogyChain_valid_iff_accumulatedCone_active {a b : AgilePoolVk}
    (chain : PoolGenealogyChain a b) (dep : List CryptoPrimitiveTag) :
    chain.valid dep = true ↔ ConeActive dep chain.accumulatedCone := by
  induction chain with
  | genesis => exact vkValid_eq_true_iff _ _
  | @snoc mid last prior _ ih =>
    rw [PoolGenealogyChain.valid, Bool.and_eq_true, ih, vkValid_eq_true_iff,
      PoolGenealogyChain.accumulatedCone]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact h1 t ht1
      · exact h2 t ht2
    · intro hAll
      exact ⟨fun t ht => hAll t (List.mem_append_left _ ht),
             fun t ht => hAll t (List.mem_append_right _ ht)⟩

theorem poolGenealogyChain_minimal_invalidation {a b : AgilePoolVk}
    (chain : PoolGenealogyChain a b) (reg : PoolAgilityRegistry) (tag : CryptoPrimitiveTag)
    (hOk : chain.valid reg.deprecated = true) :
    chain.valid (deprecateAssumption tag reg).deprecated = false ↔
      tag ∈ chain.accumulatedCone := by
  have hOld := (poolGenealogyChain_valid_iff_accumulatedCone_active chain reg.deprecated).mp hOk
  constructor
  · intro hFalse
    by_cases hIn : tag ∈ chain.accumulatedCone
    · exact hIn
    · exfalso
      have hTrue : chain.valid (deprecateAssumption tag reg).deprecated = true := by
        rw [poolGenealogyChain_valid_iff_accumulatedCone_active]
        intro t ht hMem
        rcases List.mem_cons.mp hMem with rfl | hPrev
        · exact hIn ht
        · exact hOld t ht hPrev
      rw [hTrue] at hFalse; cases hFalse
  · intro hIn
    cases hVal : chain.valid (deprecateAssumption tag reg).deprecated with
    | false => rfl
    | true =>
      exfalso
      have hAct := (poolGenealogyChain_valid_iff_accumulatedCone_active chain _).mp hVal tag hIn
      exact hAct (.head _)

/-! ## 3. Budgeted Free-Monad `OracleComp`, `OracleHandler`, `OracleSim` & `OracleEmulates` -/

/-- Constructive free-monad computation tree over polynomial oracle signature `(I, O : I → Type)`. -/
inductive OracleComp (I : Type) (O : I → Type) (α : Type) : Type where
  | pure  : α → OracleComp I O α
  | query : (op : I) → (O op → OracleComp I O α) → OracleComp I O α

namespace OracleComp

def bind {I : Type} {O : I → Type} {α β : Type} :
    OracleComp I O α → (α → OracleComp I O β) → OracleComp I O β
  | .pure a, k => k a
  | .query op cont, k => .query op (fun r => bind (cont r) k)

def map {I : Type} {O : I → Type} {α β : Type}
    (f : α → β) (c : OracleComp I O α) : OracleComp I O β :=
  c.bind (fun a => .pure (f a))

def call {I : Type} {O : I → Type} (op : I) : OracleComp I O (O op) :=
  .query op .pure

theorem bind_assoc {I : Type} {O : I → Type} {α β γ : Type}
    (c : OracleComp I O α) (f : α → OracleComp I O β) (g : β → OracleComp I O γ) :
    (c.bind f).bind g = c.bind (fun a => (f a).bind g) := by
  induction c with
  | pure a => rfl
  | query op cont ih =>
    simp only [bind]
    exact congrArg (OracleComp.query op) (funext fun r => ih r)

end OracleComp

/-- Disjoint sum of two oracle response families `(I₁, O₁) ⊕ (I₂, O₂)`. -/
def SumOut {I₁ I₂ : Type} (O₁ : I₁ → Type) (O₂ : I₂ → Type) : Sum I₁ I₂ → Type
  | .inl i₁ => O₁ i₁
  | .inr i₂ => O₂ i₂

/-- Syntactic total query-depth bound on an `OracleComp` tree. -/
inductive WithinTotalQueries {I : Type} {O : I → Type} {α : Type} :
    Nat → OracleComp I O α → Prop where
  | pure (n : Nat) (a : α) : WithinTotalQueries n (.pure a)
  | query {n : Nat} (op : I) (cont : O op → OracleComp I O α)
      (hCont : ∀ r : O op, WithinTotalQueries n (cont r)) :
      WithinTotalQueries (n + 1) (.query op cont)

theorem withinTotalQueries_mono {I : Type} {O : I → Type} {α : Type}
    {m n : Nat} {c : OracleComp I O α}
    (h : WithinTotalQueries m c) (hle : m ≤ n) : WithinTotalQueries n c := by
  induction h generalizing n with
  | pure _ a => exact .pure n a
  | @query m' op cont _ ih =>
    cases n with
    | zero => omega
    | succ n' =>
      exact .query op cont (fun r => ih r (Nat.le_of_succ_le_succ hle))

theorem withinTotalQueries_bind {I : Type} {O : I → Type} {α β : Type}
    {q₁ q₂ : Nat} {c : OracleComp I O α} {k : α → OracleComp I O β}
    (hc : WithinTotalQueries q₁ c) (hk : ∀ a, WithinTotalQueries q₂ (k a)) :
    WithinTotalQueries (q₁ + q₂) (c.bind k) := by
  induction hc with
  | pure n a =>
    simp only [OracleComp.bind]
    exact withinTotalQueries_mono (hk a) (Nat.le_add_left q₂ n)
  | @query n op cont _ ih =>
    have hEq : n + 1 + q₂ = n + q₂ + 1 := by omega
    rw [hEq]
    exact .query op (fun r => (cont r).bind k) ih

/-- Per-family query budget `(qLeft, qRight)` on a sum interface `Sum I₁ I₂`. -/
structure OracleBudget where
  qLeft  : Nat
  qRight : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Inductive per-family syntactic budget witness on `Sum I₁ I₂`. -/
inductive WithinBudget {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type} {α : Type} :
    OracleBudget → OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α → Prop where
  | pure (B : OracleBudget) (a : α) : WithinBudget B (.pure a)
  | queryLeft {qL qR : Nat} (op : I₁)
      (cont : O₁ op → OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α)
      (hCont : ∀ r : O₁ op, WithinBudget ⟨qL, qR⟩ (cont r)) :
      WithinBudget ⟨qL + 1, qR⟩ (.query (.inl op) cont)
  | queryRight {qL qR : Nat} (op : I₂)
      (cont : O₂ op → OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α)
      (hCont : ∀ r : O₂ op, WithinBudget ⟨qL, qR⟩ (cont r)) :
      WithinBudget ⟨qL, qR + 1⟩ (.query (.inr op) cont)

theorem withinBudget_mono {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type} {α : Type}
    {B₁ B₂ : OracleBudget} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinBudget B₁ c) (hL : B₁.qLeft ≤ B₂.qLeft) (hR : B₁.qRight ≤ B₂.qRight) :
    WithinBudget B₂ c := by
  induction h generalizing B₂ with
  | pure _ a => exact .pure B₂ a
  | @queryLeft qL qR op cont _ ih =>
    rcases B₂ with ⟨bL, bR⟩
    dsimp only at hL hR
    cases bL with
    | zero => omega
    | succ bL' =>
      exact .queryLeft op cont (fun r => ih r (Nat.le_of_succ_le_succ hL) hR)
  | @queryRight qL qR op cont _ ih =>
    rcases B₂ with ⟨bL, bR⟩
    dsimp only at hL hR
    cases bR with
    | zero => omega
    | succ bR' =>
      exact .queryRight op cont (fun r => ih r hL (Nat.le_of_succ_le_succ hR))

theorem withinBudget_withinTotalQueries {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} {B : OracleBudget} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinBudget B c) : WithinTotalQueries (B.qLeft + B.qRight) c := by
  induction h with
  | pure B a => exact .pure _ a
  | @queryLeft qL qR op cont _ ih =>
    have hEq : qL + 1 + qR = qL + qR + 1 := by omega
    change WithinTotalQueries (qL + 1 + qR) _
    rw [hEq]
    exact WithinTotalQueries.query (O := SumOut O₁ O₂) (Sum.inl op) cont ih
  | @queryRight qL qR op cont _ ih =>
    change WithinTotalQueries (qL + qR + 1) _
    exact WithinTotalQueries.query (O := SumOut O₁ O₂) (Sum.inr op) cont ih

theorem withinTotalQueries_withinBudget {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} {q : Nat} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinTotalQueries q c) : WithinBudget ⟨q, q⟩ c := by
  induction h with
  | pure n a => exact .pure _ a
  | @query n op cont _ ih =>
    cases op with
    | inl op₁ =>
      exact .queryLeft op₁ cont
        (fun r => withinBudget_mono (ih r) (Nat.le_refl n) (Nat.le_succ n))
    | inr op₂ =>
      exact .queryRight op₂ cont
        (fun r => withinBudget_mono (ih r) (Nat.le_succ n) (Nat.le_refl n))

/-- Randomized stateful handler interpreting `(I, O)` into `SampleDist`. -/
structure OracleHandler (I : Type) (O : I → Type) where
  State    : Type
  initDist : SampleDist State
  handle   : State → (op : I) → SampleDist (State × O op)

/-- Evaluate `OracleComp I O α` from fixed handler state `st`. -/
def OracleHandler.evalFrom {I : Type} {O : I → Type} {α : Type}
    (H : OracleHandler I O) (st : H.State) :
    OracleComp I O α → SampleDist (H.State × α)
  | .pure a => pureDist (st, a)
  | .query op cont =>
      distBind (H.handle st op) (fun p => H.evalFrom p.1 (cont p.2))

/-- Evaluate `OracleComp I O α` from `H.initDist` and project to the return value. -/
def OracleHandler.evalDist {I : Type} {O : I → Type} {α : Type}
    (H : OracleHandler I O) (c : OracleComp I O α) : SampleDist α :=
  (distBind H.initDist (fun st => H.evalFrom st c)).map Prod.snd

/-- Disjoint-state parallel composition `parHandler H₁ H₂` over `Sum I₁ I₂`. -/
def parHandler {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    (H₁ : OracleHandler I₁ O₁) (H₂ : OracleHandler I₂ O₂) :
    OracleHandler (Sum I₁ I₂) (SumOut O₁ O₂) where
  State    := H₁.State × H₂.State
  initDist := distProduct H₁.initDist H₂.initDist
  handle   := fun (s₁, s₂) op =>
    match op with
    | .inl i₁ => (H₁.handle s₁ i₁).map (fun (s₁', r₁) => ((s₁', s₂), r₁))
    | .inr i₂ => (H₂.handle s₂ i₂).map (fun (s₂', r₂) => ((s₁, s₂'), r₂))

/-- Stateful oracle simulator / reduction translating outer `(I_A, O_A)` queries into `I_B, O_B`. -/
structure OracleSim (I_A : Type) (O_A : I_A → Type) (I_B : Type) (O_B : I_B → Type) where
  SimState : Type
  initSim  : SampleDist SimState
  simQuery : SimState → (op : I_A) → OracleComp I_B O_B (SimState × O_A op)

def liftLeftComp {I_B I_F : Type} {O_B : I_B → Type} {O_F : I_F → Type} {γ : Type} :
    OracleComp I_B O_B γ → OracleComp (Sum I_B I_F) (SumOut O_B O_F) γ
  | .pure x => .pure x
  | .query opB k => .query (.inl opB) (fun r => liftLeftComp (k r))

namespace OracleSim

def id (I : Type) (O : I → Type) : OracleSim I O I O where
  SimState := Unit
  initSim  := pureDist ()
  simQuery := fun _ op => (OracleComp.call op).map (fun r => ((), r))

def translateFrom {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type} {α : Type}
    (S : OracleSim I_A O_A I_B O_B) (sSt : S.SimState) :
    OracleComp I_A O_A α → OracleComp I_B O_B (S.SimState × α)
  | .pure a => .pure (sSt, a)
  | .query op cont =>
      (S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2))

def wrap {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (S : OracleSim I_A O_A I_B O_B) (H_B : OracleHandler I_B O_B) :
    OracleHandler I_A O_A where
  State    := S.SimState × H_B.State
  initDist := distProduct S.initSim H_B.initDist
  handle   := fun (sSt, bSt) op =>
    (H_B.evalFrom bSt (S.simQuery sSt op)).map (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))

def comp {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type}
    (S₁ : OracleSim I_A O_A I_B O_B) (S₂ : OracleSim I_B O_B I_C O_C) :
    OracleSim I_A O_A I_C O_C where
  SimState := S₁.SimState × S₂.SimState
  initSim  := distProduct S₁.initSim S₂.initSim
  simQuery := fun (s₁, s₂) op =>
    (S₂.translateFrom s₂ (S₁.simQuery s₁ op)).map (fun (s₂', (s₁', out)) => ((s₁', s₂'), out))

def liftFrame {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (S : OracleSim I_A O_A I_B O_B) (I_F : Type) (O_F : I_F → Type) :
    OracleSim (Sum I_A I_F) (SumOut O_A O_F) (Sum I_B I_F) (SumOut O_B O_F) where
  SimState := S.SimState
  initSim  := S.initSim
  simQuery := fun sSt op =>
    match op with
    | .inl opA => liftLeftComp (S.simQuery sSt opA)
    | .inr opF => .query (.inr opF) (fun rF => .pure (sSt, rF))

end OracleSim

/-- Multiplicative query-amplification bound of an `OracleSim`. -/
def SimWithinAmp {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (amp : Nat) (S : OracleSim I_A O_A I_B O_B) : Prop :=
  ∀ (sSt : S.SimState) (op : I_A), WithinTotalQueries amp (S.simQuery sSt op)

theorem simWithinAmp_id (I : Type) (O : I → Type) : SimWithinAmp 1 (OracleSim.id I O) := by
  intro _ op
  exact .query op _ (fun _ => .pure 0 _)

theorem translateFrom_withinTotalQueries {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α : Type} {amp q : Nat} {S : OracleSim I_A O_A I_B O_B}
    (hAmp : SimWithinAmp amp S) :
    ∀ {c : OracleComp I_A O_A α}, WithinTotalQueries q c →
      ∀ sSt : S.SimState, WithinTotalQueries (q * amp) (S.translateFrom sSt c) := by
  intro c hc
  induction hc with
  | pure n a => intro sSt; exact .pure (n * amp) (sSt, a)
  | @query n op cont _ ih =>
    intro sSt
    simp only [OracleSim.translateFrom]
    have hEq : (n + 1) * amp = amp + n * amp := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hEq]
    exact withinTotalQueries_bind (hAmp sSt op) (fun p => ih p.2 p.1)

theorem simWithinAmp_comp {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type}
    {amp₁ amp₂ : Nat}
    {S₁ : OracleSim I_A O_A I_B O_B} {S₂ : OracleSim I_B O_B I_C O_C}
    (h₁ : SimWithinAmp amp₁ S₁) (h₂ : SimWithinAmp amp₂ S₂) :
    SimWithinAmp (amp₁ * amp₂) (S₁.comp S₂) := by
  rintro ⟨s₁, s₂⟩ op
  simp only [OracleSim.comp, OracleComp.map]
  have hTr := translateFrom_withinTotalQueries h₂ (h₁ s₁ op) s₂
  have hBind := withinTotalQueries_bind hTr (fun p => .pure 0 ((p.2.1, p.1), p.2.2))
  simpa using hBind

theorem evalFrom_rel_tv_zero {I : Type} {O : I → Type} {α : Type} [DecidableEq α]
    (H₁ H₂ : OracleHandler I O)
    (R : H₁.State → H₂.State → Prop)
    (hStep : ∀ {γ : Type} [DecidableEq γ] (s₁ : H₁.State) (s₂ : H₂.State),
      R s₁ s₂ → ∀ (op : I)
        (k₁ : H₁.State × O op → SampleDist γ)
        (k₂ : H₂.State × O op → SampleDist γ),
        (∀ p₁ p₂, R p₁.1 p₂.1 → p₁.2 = p₂.2 → (SampleDist.tv (k₁ p₁) (k₂ p₂)).num = 0) →
        (SampleDist.tv (distBind (H₁.handle s₁ op) k₁) (distBind (H₂.handle s₂ op) k₂)).num = 0) :
    ∀ (c : OracleComp I O α) (s₁ : H₁.State) (s₂ : H₂.State),
      R s₁ s₂ →
      (SampleDist.tv ((H₁.evalFrom s₁ c).map Prod.snd) ((H₂.evalFrom s₂ c).map Prod.snd)).num = 0
  | .pure a, s₁, s₂, _ => sampleDist_tv_self (pureDist a)
  | .query op cont, s₁, s₂, hR => by
    simp only [OracleHandler.evalFrom]
    refine tv_zero_trans (distBind_map_tv_zero (H₁.handle s₁ op) _ Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm (distBind_map_tv_zero (H₂.handle s₂ op) _ Prod.snd))
    refine hStep s₁ s₂ hR op
      (fun p₁ => (H₁.evalFrom p₁.1 (cont p₁.2)).map Prod.snd)
      (fun p₂ => (H₂.evalFrom p₂.1 (cont p₂.2)).map Prod.snd) ?_
    intro p₁ p₂ hR' hOutEq
    rw [hOutEq]
    exact evalFrom_rel_tv_zero H₁ H₂ R hStep (cont p₂.2) p₁.1 p₂.1 hR'

theorem evalFrom_map_snd_tv_zero {I : Type} {O : I → Type} {α β : Type} [DecidableEq β]
    (H : OracleHandler I O) (f : α → β) :
    ∀ (c : OracleComp I O α) (st : H.State),
      (SampleDist.tv
        ((H.evalFrom st (c.map f)).map Prod.snd)
        ((H.evalFrom st c).map (fun p => f p.2))).num = 0
  | .pure a, st => sampleDist_tv_self (pureDist (f a))
  | .query op cont, st => by
    simp only [OracleComp.map, OracleComp.bind, OracleHandler.evalFrom]
    refine tv_zero_trans
      (distBind_map_tv_zero (H.handle st op)
        (fun p => H.evalFrom p.1 ((cont p.2).bind (fun a => .pure (f a)))) Prod.snd) ?_
    refine tv_zero_trans ?_
      (sampleDist_tv_zero_symm
        (distBind_map_tv_zero (H.handle st op)
          (fun p => H.evalFrom p.1 (cont p.2)) (fun p : H.State × α => f p.2)))
    exact distBind_inner_congr_tv_zero (H.handle st op)
      (fun p _ => evalFrom_map_snd_tv_zero H f (cont p.2) p.1)

theorem evalFrom_bind_snd_tv_zero {I : Type} {O : I → Type} {α β : Type} [DecidableEq β]
    (H : OracleHandler I O)
    (m : OracleComp I O α) (k : α → OracleComp I O β) :
    ∀ (st : H.State),
      (SampleDist.tv
        ((H.evalFrom st (m.bind k)).map Prod.snd)
        (distBind (H.evalFrom st m) (fun p => (H.evalFrom p.1 (k p.2)).map Prod.snd))).num = 0 := by
  induction m with
  | pure x =>
    intro st
    simp only [OracleComp.bind, OracleHandler.evalFrom]
    exact sampleDist_tv_zero_symm
      (distBind_pure_left_tv_zero (st, x)
        (fun p => (H.evalFrom p.1 (k p.2)).map Prod.snd))
  | query opB kB ihB =>
    intro st
    simp only [OracleComp.bind, OracleHandler.evalFrom]
    refine tv_zero_trans (distBind_map_tv_zero (H.handle st opB) _ Prod.snd) ?_
    refine tv_zero_trans
      (distBind_inner_congr_tv_zero (H.handle st opB) (fun p _ => ihB p.2 p.1)) ?_
    exact sampleDist_tv_zero_symm
      (distBind_assoc_tv_zero (H.handle st opB)
        (fun p => H.evalFrom p.1 (kB p.2))
        (fun q => (H.evalFrom q.1 (k q.2)).map Prod.snd))

theorem wrap_evalFrom_tv_zero {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α : Type} [DecidableEq α]
    (S : OracleSim I_A O_A I_B O_B) (H_B : OracleHandler I_B O_B) :
    ∀ (c : OracleComp I_A O_A α) (sSt : S.SimState) (bSt : H_B.State),
      (SampleDist.tv
        (((S.wrap H_B).evalFrom (sSt, bSt) c).map Prod.snd)
        ((H_B.evalFrom bSt (S.translateFrom sSt c)).map (fun p => p.2.2))).num = 0
  | .pure a, sSt, bSt => sampleDist_tv_self (pureDist a)
  | .query op cont, sSt, bSt => by
    have hEvL : (S.wrap H_B).evalFrom (sSt, bSt) (.query op cont) =
        distBind ((H_B.evalFrom bSt (S.simQuery sSt op)).map
          (fun (bSt', (sSt', out)) => ((sSt', bSt'), out)))
            (fun p => (S.wrap H_B).evalFrom p.1 (cont p.2)) := rfl
    have hEvR : S.translateFrom sSt (.query op cont) =
        (S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2)) := rfl
    rw [hEvL, hEvR]
    apply tv_zero_trans
    · apply distBind_map_tv_zero
    apply tv_zero_trans
    · apply distMap_bind_tv_zero
    apply tv_zero_trans
    · refine distBind_inner_congr_tv_zero (H_B.evalFrom bSt (S.simQuery sSt op))
        (k₂ := fun q => (H_B.evalFrom q.1 (S.translateFrom q.2.1 (cont q.2.2))).map (fun p => p.2.2))
        (fun ⟨bSt', sSt', out⟩ _ => ?_)
      dsimp only
      exact wrap_evalFrom_tv_zero S H_B (cont out) sSt' bSt'
    have hCompMap :
        (S.simQuery sSt op).bind (fun p => (S.translateFrom p.1 (cont p.2)).map Prod.snd) =
        ((S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2))).map Prod.snd := by
      unfold OracleComp.map
      rw [OracleComp.bind_assoc]
    have hBindSnd := evalFrom_bind_snd_tv_zero H_B (S.simQuery sSt op)
      (fun p => (S.translateFrom p.1 (cont p.2)).map Prod.snd) bSt
    have hInnerMap :
        (SampleDist.tv
          (distBind (H_B.evalFrom bSt (S.simQuery sSt op)) (fun q =>
            (H_B.evalFrom q.1 (S.translateFrom q.2.1 (cont q.2.2))).map (fun p => p.2.2)))
          (distBind (H_B.evalFrom bSt (S.simQuery sSt op)) (fun q =>
            (H_B.evalFrom q.1 ((S.translateFrom q.2.1 (cont q.2.2)).map Prod.snd)).map Prod.snd))).num = 0 :=
      distBind_inner_congr_tv_zero (H_B.evalFrom bSt (S.simQuery sSt op))
        (fun q _ => sampleDist_tv_zero_symm
          (evalFrom_map_snd_tv_zero H_B Prod.snd (S.translateFrom q.2.1 (cont q.2.2)) q.1))
    refine tv_zero_trans hInnerMap ?_
    refine tv_zero_trans (sampleDist_tv_zero_symm hBindSnd) ?_
    rw [hCompMap]
    exact evalFrom_map_snd_tv_zero H_B Prod.snd
      ((S.simQuery sSt op).bind (fun p => S.translateFrom p.1 (cont p.2))) bSt

theorem wrap_evalDist_tv_zero {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α : Type} [DecidableEq α]
    (S : OracleSim I_A O_A I_B O_B) (H_B : OracleHandler I_B O_B)
    (c : OracleComp I_A O_A α) :
    (SampleDist.tv
      ((S.wrap H_B).evalDist c)
      (distBind S.initSim (fun sSt => H_B.evalDist ((S.translateFrom sSt c).map Prod.snd)))).num = 0 := by
  unfold OracleHandler.evalDist
  dsimp only [OracleSim.wrap]
  refine tv_zero_trans (distBind_map_tv_zero (distProduct S.initSim H_B.initDist) _ Prod.snd) ?_
  refine tv_zero_trans (distProduct_bind_tv_zero S.initSim H_B.initDist _) ?_
  refine distBind_inner_congr_tv_zero S.initSim (fun sSt _ => ?_)
  refine tv_zero_trans ?_
    (sampleDist_tv_zero_symm (distBind_map_tv_zero H_B.initDist _ Prod.snd))
  refine distBind_inner_congr_tv_zero H_B.initDist (fun bSt _ => ?_)
  refine tv_zero_trans (wrap_evalFrom_tv_zero S H_B c sSt bSt) ?_
  exact sampleDist_tv_zero_symm (evalFrom_map_snd_tv_zero H_B Prod.snd (S.translateFrom sSt c) bSt)

theorem translateFrom_id_map_snd {I : Type} {O : I → Type} {α : Type} :
    (t : OracleComp I O α) → ((OracleSim.id I O).translateFrom () t).map Prod.snd = t
  | .pure _ => rfl
  | .query op cont => by
    change ((((OracleComp.call op).map (fun r => ((), r))).bind
      (fun p => (OracleSim.id I O).translateFrom p.1 (cont p.2)))).map Prod.snd =
      OracleComp.query op cont
    unfold OracleComp.call OracleComp.map OracleComp.bind
    dsimp only
    exact congrArg (OracleComp.query op) (funext fun r => translateFrom_id_map_snd (cont r))

theorem wrap_id_evalDist_tv_zero {I : Type} {O : I → Type} {α : Type} [DecidableEq α]
    (H : OracleHandler I O) (c : OracleComp I O α) :
    (SampleDist.tv (((OracleSim.id I O).wrap H).evalDist c) (H.evalDist c)).num = 0 := by
  refine tv_zero_trans (wrap_evalDist_tv_zero (OracleSim.id I O) H c) ?_
  have hInitId : (OracleSim.id I O).initSim = pureDist () := rfl
  rw [hInitId]
  refine tv_zero_trans (distBind_pure_left_tv_zero () _) ?_
  rw [translateFrom_id_map_snd c]
  exact sampleDist_tv_self _

/-- **Budgeted Oracle Emulation (`OracleEmulates`):**
Under deprecated-assumption policy `deprecated`, `H₁` emulates `H₂` via simulator `S` at query
budget `qMax` within rational TV bound `ε` under assumption cone `cone`. -/
def OracleEmulates {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (deprecated : List CryptoPrimitiveTag)
    (qMax : Nat)
    (H₁ : OracleHandler I_A O_A) (H₂ : OracleHandler I_B O_B)
    (S : OracleSim I_A O_A I_B O_B) (ε : QProb)
    (cone : List CryptoPrimitiveTag) : Prop :=
  ConeActive deprecated cone ∧
  ∀ (Adv : OracleComp I_A O_A Bool),
    WithinTotalQueries qMax Adv →
    QProb.le (SampleDist.tv (H₁.evalDist Adv) ((S.wrap H₂).evalDist Adv)) ε

private theorem translateFrom_bind {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    {α β : Type} (S : OracleSim I_A O_A I_B O_B) :
    (m : OracleComp I_A O_A α) → (k : α → OracleComp I_A O_A β) → (sSt : S.SimState) →
      S.translateFrom sSt (m.bind k) =
        (S.translateFrom sSt m).bind (fun p => S.translateFrom p.1 (k p.2))
  | .pure a, k, sSt => rfl
  | .query op cont, k, sSt => by
    simp only [OracleComp.bind, OracleSim.translateFrom, OracleComp.bind_assoc]
    exact congrArg ((S.simQuery sSt op).bind) (funext fun p => translateFrom_bind S (cont p.2) k p.1)

private theorem translateFrom_comp_eq {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type} {α : Type}
    (S₁ : OracleSim I_A O_A I_B O_B) (S₂ : OracleSim I_B O_B I_C O_C) :
    (c : OracleComp I_A O_A α) → (s₁ : S₁.SimState) → (s₂ : S₂.SimState) →
      ((S₁.comp S₂).translateFrom (s₁, s₂) c).map Prod.snd =
        (S₂.translateFrom s₂ ((S₁.translateFrom s₁ c).map Prod.snd)).map Prod.snd
  | .pure a, s₁, s₂ => rfl
  | .query op cont, s₁, s₂ => by
    change (((S₁.comp S₂).simQuery (s₁, s₂) op).bind (fun p => (S₁.comp S₂).translateFrom p.1 (cont p.2))).map Prod.snd =
      (S₂.translateFrom s₂ (((S₁.simQuery s₁ op).bind (fun p => S₁.translateFrom p.1 (cont p.2))).map Prod.snd)).map Prod.snd
    unfold OracleComp.map
    dsimp only [OracleSim.comp]
    unfold OracleComp.map
    simp only [OracleComp.bind_assoc, translateFrom_bind, OracleComp.bind]
    refine congrArg ((S₂.translateFrom s₂ (S₁.simQuery s₁ op)).bind) (funext fun ⟨s₂', s₁', out⟩ => ?_)
    have hIH := translateFrom_comp_eq S₁ S₂ (cont out) s₁' s₂'
    unfold OracleComp.map at hIH
    dsimp only [OracleSim.comp] at hIH
    unfold OracleComp.map at hIH
    dsimp only
    rw [hIH, translateFrom_bind, OracleComp.bind_assoc]

/-- **Budgeted Reduction Transitivity (`oracleEmulates_trans`):**
Sequential game-hopping composes simulators `S₁.comp S₂`, adds advantages `QProb.add ε₁ ε₂`,
scales inner budget by `amp₁`, and concatenates assumption cones `C₁ ++ C₂`. -/
theorem oracleEmulates_trans {I_A I_B I_C : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_C : I_C → Type}
    {deprecated : List CryptoPrimitiveTag}
    {qMax amp₁ : Nat}
    {H₁ : OracleHandler I_A O_A} {H₂ : OracleHandler I_B O_B} {H₃ : OracleHandler I_C O_C}
    {S₁ : OracleSim I_A O_A I_B O_B} {S₂ : OracleSim I_B O_B I_C O_C}
    {ε₁ ε₂ : QProb} {C₁ C₂ : List CryptoPrimitiveTag}
    (hAmp₁ : SimWithinAmp amp₁ S₁)
    (h₁ : OracleEmulates deprecated qMax H₁ H₂ S₁ ε₁ C₁)
    (h₂ : OracleEmulates deprecated (qMax * amp₁) H₂ H₃ S₂ ε₂ C₂) :
    OracleEmulates deprecated qMax H₁ H₃ (S₁.comp S₂) (QProb.add ε₁ ε₂) (C₁ ++ C₂) := by
  refine ⟨?_, ?_⟩
  · intro tag hMem
    rcases List.mem_append.mp hMem with hIn1 | hIn2
    · exact h₁.1 tag hIn1
    · exact h₂.1 tag hIn2
  · intro Adv hBudget
    have hStep1 : QProb.le (SampleDist.tv (H₁.evalDist Adv) ((S₁.wrap H₂).evalDist Adv)) ε₁ :=
      h₁.2 Adv hBudget
    let Adv_B (s₁ : S₁.SimState) : OracleComp I_B O_B Bool :=
      (S₁.translateFrom s₁ Adv).map Prod.snd
    have hAdvBBudget : ∀ s₁ : S₁.SimState, WithinTotalQueries (qMax * amp₁) (Adv_B s₁) := by
      intro s₁
      dsimp only [Adv_B, OracleComp.map]
      have hTr := translateFrom_withinTotalQueries hAmp₁ hBudget s₁
      have hBind := withinTotalQueries_bind hTr (fun p => .pure 0 p.2)
      simpa using hBind
    have hPointwise2 : ∀ s₁ ∈ S₁.initSim.vals,
        QProb.le (SampleDist.tv (H₂.evalDist (Adv_B s₁)) ((S₂.wrap H₃).evalDist (Adv_B s₁))) ε₂ :=
      fun s₁ _ => h₂.2 (Adv_B s₁) (hAdvBBudget s₁)
    have hBindLe :
        QProb.le
          (SampleDist.tv
            (distBind S₁.initSim (fun s₁ => H₂.evalDist (Adv_B s₁)))
            (distBind S₁.initSim (fun s₁ => (S₂.wrap H₃).evalDist (Adv_B s₁))))
          ε₂ :=
      distBind_tv_le_of_pointwise S₁.initSim _ _ ε₂ hPointwise2
    have hL1 := wrap_evalDist_tv_zero S₁ H₂ Adv
    have hR1 := sampleDist_tv_zero_symm (wrap_evalDist_tv_zero S₁ (S₂.wrap H₃) Adv)
    have hStep2 :
        QProb.le
          (SampleDist.tv ((S₁.wrap H₂).evalDist Adv) ((S₁.wrap (S₂.wrap H₃)).evalDist Adv))
          ε₂ :=
      sampleDist_tv_le_of_zero_left hL1 (sampleDist_tv_le_of_zero_right hR1 hBindLe)
    have hAssocZero :
        (SampleDist.tv
          ((S₁.wrap (S₂.wrap H₃)).evalDist Adv)
          (((S₁.comp S₂).wrap H₃).evalDist Adv)).num = 0 := by
      refine tv_zero_trans (wrap_evalDist_tv_zero S₁ (S₂.wrap H₃) Adv) ?_
      refine tv_zero_trans
        (distBind_inner_congr_tv_zero S₁.initSim
          (fun s₁ _ => wrap_evalDist_tv_zero S₂ H₃ (Adv_B s₁))) ?_
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm (wrap_evalDist_tv_zero (S₁.comp S₂) H₃ Adv))
      dsimp only [OracleSim.comp]
      refine tv_zero_trans ?_
        (sampleDist_tv_zero_symm
          (distProduct_bind_tv_zero S₁.initSim S₂.initSim
            (fun p => H₃.evalDist (((S₁.comp S₂).translateFrom p Adv).map Prod.snd))))
      refine distBind_inner_congr_tv_zero S₁.initSim (fun s₁ _ => ?_)
      refine distBind_inner_congr_tv_zero S₂.initSim (fun s₂ _ => ?_)
      rw [translateFrom_comp_eq S₁ S₂ Adv s₁ s₂]
      exact sampleDist_tv_self _
    have hTri := sampleDistTv_triangle
      (H₁.evalDist Adv)
      ((S₁.wrap H₂).evalDist Adv)
      ((S₁.wrap (S₂.wrap H₃)).evalDist Adv)
    exact sampleDist_tv_le_of_zero_right hAssocZero
      (QProb.le_trans hTri (QProb.add_le_add hStep1 hStep2))

/-! ### 3.1 Bunched Parallel Framing (`oracleEmulates_bunched_frame`) & Revocation -/

def absorbFrameTape {I_A I_F : Type} {O_A : I_A → Type} {O_F : I_F → Type} {α : Type}
    (Frame : OracleHandler I_F O_F) (stepPeriod : Nat) :
    List (Fin stepPeriod) → Frame.State →
    OracleComp (Sum I_A I_F) (SumOut O_A O_F) α →
    OracleComp I_A O_A α
  | _, _, .pure a => .pure a
  | [], fSt, .query (.inl opA) cont =>
      .query opA (fun rA => absorbFrameTape Frame stepPeriod [] fSt (cont rA))
  | [], fSt, .query (.inr opF) cont =>
      let d := Frame.handle fSt opF
      let (fSt', rF) := d.sample ⟨0, d.cardPos⟩
      absorbFrameTape Frame stepPeriod [] fSt' (cont rF)
  | _ :: cs, fSt, .query (.inl opA) cont =>
      .query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA))
  | c :: cs, fSt, .query (.inr opF) cont =>
      let (fSt', rF) := distDraw (Frame.handle fSt opF) stepPeriod c
      absorbFrameTape Frame stepPeriod cs fSt' (cont rF)

theorem absorbFrameTape_withinBudget {I_A I_F : Type} {O_A : I_A → Type} {O_F : I_F → Type}
    {α : Type} (Frame : OracleHandler I_F O_F) (stepPeriod : Nat) :
    ∀ {B : OracleBudget} {c : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α},
      WithinBudget B c →
      ∀ (tape : List (Fin stepPeriod)) (fSt : Frame.State),
        WithinTotalQueries B.qLeft (absorbFrameTape Frame stepPeriod tape fSt c) := by
  intro B c hc
  induction hc with
  | pure B a => intro _ _; exact .pure _ a
  | @queryLeft qL qR op cont _ ih =>
    intro tape fSt
    cases tape with
    | nil => simp only [absorbFrameTape]; exact .query op _ (fun rA => ih rA [] fSt)
    | cons c cs => simp only [absorbFrameTape]; exact .query op _ (fun rA => ih rA cs fSt)
  | @queryRight qL qR op cont _ ih =>
    intro tape fSt
    cases tape with
    | nil => simp only [absorbFrameTape]; exact ih _ [] _
    | cons c cs => simp only [absorbFrameTape]; exact ih _ cs _

def allCoinLists (p : Nat) : (k : Nat) → List (List (Fin p))
  | 0 => [[]]
  | k + 1 =>
    (finRange p).flatMap fun c =>
      (allCoinLists p k).map fun cs => c :: cs

theorem allCoinLists_length (p : Nat) : (k : Nat) → (allCoinLists p k).length = p ^ k
  | 0 => rfl
  | k + 1 => by
    have aux : ∀ (l : List (Fin p)),
        (l.flatMap fun c => (allCoinLists p k).map (c :: ·)).length =
          l.length * (allCoinLists p k).length := by
      intro l
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
          List.length_cons, Nat.succ_mul]
        exact Nat.add_comm _ _
    rw [allCoinLists, aux, length_finRange, allCoinLists_length p k,
        Nat.pow_succ, Nat.mul_comm]

def coinListDist (p : Nat) (hp : 0 < p) (k : Nat) : SampleDist (List (Fin p)) where
  card    := (allCoinLists p k).length
  cardPos := by rw [allCoinLists_length]; exact Nat.pow_pos hp
  sample  := (allCoinLists p k).get

private theorem coinListDist_cons_tv_zero {γ : Type} [DecidableEq γ]
    (p : Nat) (hp : 0 < p) (k : Nat) (g : Fin p → List (Fin p) → SampleDist γ) :
    (SampleDist.tv
      (distBind (coinListDist p hp (k + 1)) (fun l =>
        match l with
        | [] => g ⟨0, hp⟩ []
        | c :: cs => g c cs))
      (distBind (uniformFin p hp) (fun c => distBind (coinListDist p hp k) (fun cs => g c cs)))).num = 0 := by
  refine tv_zero_trans ?_
    (distProduct_bind_tv_zero (uniformFin p hp) (coinListDist p hp k)
      (fun q => g q.1 q.2))
  let D_cons := (distProduct (uniformFin p hp) (coinListDist p hp k)).map
    (fun q : Fin p × List (Fin p) => q.1 :: q.2)
  let fn : List (Fin p) → SampleDist γ := fun l =>
    match l with
    | [] => g ⟨0, hp⟩ []
    | c :: cs => g c cs
  have hRhsMapBind := distMap_bind_tv_zero
    (distProduct (uniformFin p hp) (coinListDist p hp k))
    (fun q : Fin p × List (Fin p) => q.1 :: q.2) fn
  refine tv_zero_trans ?_ hRhsMapBind
  refine distBind_outer_mass_tv_zero (coinListDist p hp (k + 1)) D_cons fn ?_ ?_
  · intro obs
    have hVals1 : (coinListDist p hp (k + 1)).vals = allCoinLists p (k + 1) := get_finRange_map _
    have hCard1 : (coinListDist p hp (k + 1)).card = p * (allCoinLists p k).length := by
      change (allCoinLists p (k + 1)).length = _
      rw [allCoinLists_length, allCoinLists_length, Nat.pow_succ, Nat.mul_comm]
    have hCard2 : D_cons.card = p * (allCoinLists p k).length := rfl
    rw [hCard1, hCard2, mass_map_local, product_mass_local]
    unfold distMass
    rw [hVals1]
    have hValsU : (uniformFin p hp).vals = finRange p := List.map_id _
    have hValsK : (coinListDist p hp k).vals = allCoinLists p k := get_finRange_map _
    rw [hValsU, hValsK]
    congr 1
    dsimp only [allCoinLists]
    have hFlatSum : ∀ (cs : List (Fin p)),
        listSumNat ((cs.flatMap fun c => (allCoinLists p k).map (c :: ·)).map obs) =
        listSumNat (cs.map fun c => listSumNat ((allCoinLists p k).map fun l => obs (c :: l))) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        have hApp : ∀ a b : List Nat, listSumNat (a ++ b) = listSumNat a + listSumNat b := by
          intro a b; induction a with
          | nil => simp [listSumNat]
          | cons u us ihu => simp [listSumNat, ihu, Nat.add_assoc]
        simp only [List.flatMap_cons, List.map_append, listSumNat, hApp, ih,
          List.map_cons, List.map_map, Function.comp_def]
    exact hFlatSum (finRange p)
  · intro l hl
    have hVals1 : (coinListDist p hp (k + 1)).vals = allCoinLists p (k + 1) := get_finRange_map _
    rw [hVals1] at hl
    obtain ⟨c, hcMem, hlMem⟩ := List.mem_flatMap.mp hl
    obtain ⟨cs, hcsMem, rfl⟩ := List.mem_map.mp hlMem
    have hValsU : (uniformFin p hp).vals = finRange p := List.map_id _
    have hValsK : (coinListDist p hp k).vals = allCoinLists p k := get_finRange_map _
    rw [← hValsU] at hcMem
    rw [← hValsK] at hcsMem
    have hInProd : (c, cs) ∈ (distProduct (uniformFin p hp) (coinListDist p hp k)).vals :=
      mem_product_vals hcMem hcsMem
    obtain ⟨idx, _, hSampleProd⟩ := List.mem_map.mp hInProd
    refine List.mem_map.mpr ⟨idx, mem_finRange idx, ?_⟩
    dsimp only [D_cons, SampleDist.map]
    rw [hSampleProd]

private theorem uniformFin_draw_bind_tv_zero {α γ : Type} [DecidableEq γ]
    (d : SampleDist α) (p : Nat) (hp : 0 < p) (hDvd : d.card ∣ p)
    (k : α → SampleDist γ) :
    (SampleDist.tv
      (distBind (uniformFin p hp) (fun c => k (distDraw d p c)))
      (distBind d k)).num = 0 := by
  have hMapBind := sampleDist_tv_zero_symm
    (distMap_bind_tv_zero (uniformFin p hp) (distDraw d p) k)
  refine tv_zero_trans hMapBind ?_
  refine distBind_outer_mass_tv_zero ((uniformFin p hp).map (distDraw d p)) d k ?_ ?_
  · intro obs
    rw [mass_map_local]
    unfold distMass
    have hValsU : (uniformFin p hp).vals = finRange p := List.map_id _
    rw [hValsU]
    have hDraw := draw_mass_local d p hDvd obs
    rw [hDraw]
    have hCardL : ((uniformFin p hp).map (distDraw d p)).card = p := rfl
    rw [hCardL]
    have hCancel : d.card * (p / d.card) = p := Nat.mul_div_cancel' hDvd
    unfold distMass
    calc
      listSumNat (d.vals.map obs) * (p / d.card) * d.card
          = listSumNat (d.vals.map obs) * (d.card * (p / d.card)) := by ac_rfl
      _ = listSumNat (d.vals.map obs) * p := by rw [hCancel]
  · intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨⟨c.val % d.card, Nat.mod_lt _ d.cardPos⟩, mem_finRange _, rfl⟩

theorem parHandler_evalFrom_absorb_tv_zero {I_A I_F : Type}
    {O_A : I_A → Type} {O_F : I_F → Type} {α : Type} [DecidableEq α]
    (M : OracleHandler I_A O_A) (Frame : OracleHandler I_F O_F)
    (stepPeriod : Nat) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (fSt : Frame.State) (opF : I_F), (Frame.handle fSt opF).card ∣ stepPeriod) :
    ∀ {q : Nat} {c : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α},
      WithinTotalQueries q c →
      ∀ (mSt : M.State) (fSt : Frame.State),
        (SampleDist.tv
          (((parHandler M Frame).evalFrom (mSt, fSt) c).map Prod.snd)
          (distBind (coinListDist stepPeriod hStepPos q) (fun tape =>
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt c)).map Prod.snd))).num = 0 := by
  intro q c hc
  induction hc with
  | pure n a =>
    intro mSt fSt
    have hPureEach : ∀ tape : List (Fin stepPeriod),
        (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd =
          pureDist a := fun _ => rfl
    rw [tv_zero_iff_forall_mass]
    intro obs
    let D_t := coinListDist stepPeriod hStepPos n
    have hPer : distPeriod D_t (fun tape => (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd) = 1 :=
      period_const_one D_t _ (fun tape _ => by rw [hPureEach tape]; rfl)
    have hCardR : (distBind D_t (fun tape => (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd)).card = D_t.card * 1 := by
      change D_t.card * distPeriod D_t _ = _; rw [hPer]
    have hCardL : (((parHandler M Frame).evalFrom (mSt, fSt) (.pure a)).map Prod.snd).card = 1 := rfl
    rw [hCardL, hCardR, bind_mass_local, hPer]
    simp only [Nat.mul_one]
    have hRhsMass :
        distMass D_t (fun tape =>
          distMass ((M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd) obs *
            (1 / ((M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.pure a))).map Prod.snd).card)) =
        distMass D_t (fun _ => obs a) := by
      unfold distMass
      refine congrArg listSumNat (List.map_congr_left fun tape _ => ?_)
      rw [hPureEach tape]
      simp [pureDist, SampleDist.vals, finRange, listSumNat]
    rw [hRhsMass, mass_const_local]
    have hML : distMass (((parHandler M Frame).evalFrom (mSt, fSt) (.pure a)).map Prod.snd) obs = obs a := by
      simp [OracleHandler.evalFrom, SampleDist.map, distMass, pureDist,
        SampleDist.vals, finRange, listSumNat]
    rw [hML, Nat.mul_comm]
  | @query n op cont _ ih =>
    intro mSt fSt
    have hConstBind : ∀ {β γ : Type} [DecidableEq γ] (d : SampleDist β) (e : SampleDist γ),
        (SampleDist.tv (distBind d (fun _ => e)) e).num = 0 := by
      intro β γ _ d e
      rw [tv_zero_iff_forall_mass]
      intro obs
      let P := distPeriod d (fun _ => e)
      have hCardL : (distBind d (fun _ => e)).card = d.card * P := rfl
      rw [hCardL, bind_mass_local]
      have hSampleMem : d.sample ⟨0, d.cardPos⟩ ∈ d.vals :=
        List.mem_map.mpr ⟨⟨0, d.cardPos⟩, mem_finRange _, rfl⟩
      have hDvd : e.card ∣ P := distPeriod_dvd (d := d) (k := fun _ => e) hSampleMem
      have hCancel : e.card * (P / e.card) = P := Nat.mul_div_cancel' hDvd
      rw [mass_const_local]
      calc
        d.card * (distMass e obs * (P / e.card)) * e.card
            = distMass e obs * (d.card * (e.card * (P / e.card))) := by ac_rfl
        _ = distMass e obs * (d.card * P) := by rw [hCancel]
    cases op with
    | inl opA =>
      have hEv : (parHandler M Frame).evalFrom (mSt, fSt) (.query (.inl opA) cont) =
          distBind ((M.handle mSt opA).map (fun (mSt', rA) => ((mSt', fSt), rA)))
            (fun p => (parHandler M Frame).evalFrom p.1 (cont p.2)) := rfl
      rw [hEv]
      apply tv_zero_trans
      · apply distBind_map_tv_zero
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      refine tv_zero_trans
        (distBind_inner_congr_tv_zero (M.handle mSt opA)
          (fun p _ => ih p.2 p.1 fSt)) ?_
      refine tv_zero_trans
        (distBind_comm_tv_zero (M.handle mSt opA) (coinListDist stepPeriod hStepPos n)
          (fun p tape => (M.evalFrom p.1 (absorbFrameTape Frame stepPeriod tape fSt (cont p.2))).map Prod.snd)) ?_
      apply sampleDist_tv_zero_symm
      have hSplitCons := coinListDist_cons_tv_zero stepPeriod hStepPos n
        (fun _c cs => (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA)))).map Prod.snd)
      have hMatchEq :
          distBind (coinListDist stepPeriod hStepPos (n + 1)) (fun tape =>
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape fSt (.query (.inl opA) cont))).map Prod.snd) =
          distBind (coinListDist stepPeriod hStepPos (n + 1)) (fun l =>
            match l with
            | [] => (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod [] fSt (cont rA)))).map Prod.snd
            | _c :: cs => (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA)))).map Prod.snd) := by
        congr 1; funext l; cases l <;> rfl
      rw [hMatchEq]
      refine tv_zero_trans hSplitCons ?_
      refine tv_zero_trans
        (hConstBind (uniformFin stepPeriod hStepPos)
          (distBind (coinListDist stepPeriod hStepPos n) fun cs =>
            (M.evalFrom mSt (.query opA (fun rA => absorbFrameTape Frame stepPeriod cs fSt (cont rA)))).map Prod.snd)) ?_
      refine distBind_inner_congr_tv_zero (coinListDist stepPeriod hStepPos n) (fun cs _ => ?_)
      simp only [OracleHandler.evalFrom]
      exact distBind_map_tv_zero (M.handle mSt opA)
        (fun p => M.evalFrom p.1 (absorbFrameTape Frame stepPeriod cs fSt (cont p.2))) Prod.snd
    | inr opF =>
      have hEv : (parHandler M Frame).evalFrom (mSt, fSt) (.query (.inr opF) cont) =
          distBind ((Frame.handle fSt opF).map (fun (fSt', rF) => ((mSt, fSt'), rF)))
            (fun p => (parHandler M Frame).evalFrom p.1 (cont p.2)) := rfl
      rw [hEv]
      apply tv_zero_trans
      · apply distBind_map_tv_zero
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      refine tv_zero_trans
        (distBind_inner_congr_tv_zero (Frame.handle fSt opF)
          (fun p _ => ih p.2 mSt p.1)) ?_
      refine tv_zero_trans
        (sampleDist_tv_zero_symm
          (uniformFin_draw_bind_tv_zero (Frame.handle fSt opF) stepPeriod hStepPos
            (hStepDvd fSt opF)
            (fun p => distBind (coinListDist stepPeriod hStepPos n) fun tape =>
              (M.evalFrom mSt (absorbFrameTape Frame stepPeriod tape p.1 (cont p.2))).map Prod.snd))) ?_
      apply sampleDist_tv_zero_symm
      have hSplitCons := coinListDist_cons_tv_zero stepPeriod hStepPos n
        (fun c cs =>
          let p := distDraw (Frame.handle fSt opF) stepPeriod c
          (M.evalFrom mSt (absorbFrameTape Frame stepPeriod cs p.1 (cont p.2))).map Prod.snd)
      have hNonEmpty : ∀ l ∈ (coinListDist stepPeriod hStepPos (n + 1)).vals,
          (M.evalFrom mSt (absorbFrameTape Frame stepPeriod l fSt (.query (.inr opF) cont))).map Prod.snd =
          match l with
          | [] =>
            let p := distDraw (Frame.handle fSt opF) stepPeriod ⟨0, hStepPos⟩
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod [] p.1 (cont p.2))).map Prod.snd
          | c :: cs =>
            let p := distDraw (Frame.handle fSt opF) stepPeriod c
            (M.evalFrom mSt (absorbFrameTape Frame stepPeriod cs p.1 (cont p.2))).map Prod.snd := by
        intro l hl
        have hVals : (coinListDist stepPeriod hStepPos (n + 1)).vals = allCoinLists stepPeriod (n + 1) :=
          get_finRange_map _
        rw [hVals] at hl
        obtain ⟨c, _, hlMem⟩ := List.mem_flatMap.mp hl
        obtain ⟨cs, _, rfl⟩ := List.mem_map.mp hlMem
        rfl
      refine tv_zero_trans
        (distBind_inner_congr_tv_zero (coinListDist stepPeriod hStepPos (n + 1))
          (fun l hl => by rw [hNonEmpty l hl]; exact sampleDist_tv_self _)) ?_
      exact hSplitCons

theorem liftFrame_wrap_parHandler_tv_zero {I_A I_B I_F : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_F : I_F → Type}
    {α : Type} [DecidableEq α]
    (S : OracleSim I_A O_A I_B O_B)
    (M₂ : OracleHandler I_B O_B) (Frame : OracleHandler I_F O_F)
    (Adv : OracleComp (Sum I_A I_F) (SumOut O_A O_F) α) :
    (SampleDist.tv
      (((S.liftFrame I_F O_F).wrap (parHandler M₂ Frame)).evalDist Adv)
      ((parHandler (S.wrap M₂) Frame).evalDist Adv)).num = 0 := by
  let H_left := (S.liftFrame I_F O_F).wrap (parHandler M₂ Frame)
  let H_right := parHandler (S.wrap M₂) Frame
  have hLiftLeftEval : ∀ {γ δ : Type} [DecidableEq δ]
      (m : OracleComp I_B O_B γ) (mSt : M₂.State) (fSt : Frame.State)
      (kL : (M₂.State × Frame.State) × γ → SampleDist δ)
      (kR : M₂.State × γ → SampleDist δ),
      (∀ mSt' g, (SampleDist.tv (kL ((mSt', fSt), g)) (kR (mSt', g))).num = 0) →
      (SampleDist.tv
        (distBind ((parHandler M₂ Frame).evalFrom (mSt, fSt) (liftLeftComp m)) kL)
        (distBind (M₂.evalFrom mSt m) kR)).num = 0 := by
    intro γ δ _ m
    induction m with
    | pure g =>
      intro mSt fSt kL kR hk
      simp only [liftLeftComp, OracleHandler.evalFrom]
      refine tv_zero_trans (distBind_pure_left_tv_zero ((mSt, fSt), g) kL) ?_
      refine tv_zero_trans (hk mSt g) ?_
      exact sampleDist_tv_zero_symm (distBind_pure_left_tv_zero (mSt, g) kR)
    | query opB kB ihB =>
      intro mSt fSt kL kR hk
      have hEvL : (parHandler M₂ Frame).evalFrom (mSt, fSt) (liftLeftComp (.query opB kB)) =
          distBind ((M₂.handle mSt opB).map (fun (mSt', rB) => ((mSt', fSt), rB)))
            (fun p => (parHandler M₂ Frame).evalFrom p.1 (liftLeftComp (kB p.2))) := rfl
      have hEvR : M₂.evalFrom mSt (.query opB kB) =
          distBind (M₂.handle mSt opB) (fun p => M₂.evalFrom p.1 (kB p.2)) := rfl
      rw [hEvL, hEvR]
      apply tv_zero_trans
      · apply distBind_assoc_tv_zero
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply distBind_assoc_tv_zero
      apply sampleDist_tv_zero_symm
      exact distBind_inner_congr_tv_zero (M₂.handle mSt opB)
        (fun ⟨mSt', rB⟩ _ => ihB rB mSt' fSt kL kR hk)
  have hStateRel : ∀ (sSt : S.SimState) (mSt : M₂.State) (fSt : Frame.State),
      (SampleDist.tv
        ((H_left.evalFrom (sSt, (mSt, fSt)) Adv).map Prod.snd)
        ((H_right.evalFrom ((sSt, mSt), fSt) Adv).map Prod.snd)).num = 0 := by
    intro sSt mSt fSt
    refine evalFrom_rel_tv_zero H_left H_right
      (fun stL stR => stL = (stR.1.1, (stR.1.2, stR.2))) ?_ Adv
      (sSt, (mSt, fSt)) ((sSt, mSt), fSt) rfl
    intro γ _ stL ⟨⟨s₀, m₀⟩, f₀⟩ hEq op k₁ k₂ hk
    subst hEq
    dsimp only
    cases op with
    | inl opA =>
      have hEqL : distBind (H_left.handle (s₀, (m₀, f₀)) (.inl opA)) k₁ =
          distBind (((parHandler M₂ Frame).evalFrom (m₀, f₀) (liftLeftComp (S.simQuery s₀ opA))).map
            (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))) k₁ := rfl
      have hEqR : distBind (H_right.handle ((s₀, m₀), f₀) (.inl opA)) k₂ =
          distBind (((M₂.evalFrom m₀ (S.simQuery s₀ opA)).map
            (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).map
              (fun (s₁', r₁) => ((s₁', f₀), r₁))) k₂ := rfl
      refine tv_zero_of_eq hEqL hEqR ?_
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      refine hLiftLeftEval (S.simQuery s₀ opA) m₀ f₀ _ _ ?_
      intro mSt' ⟨sSt', outA⟩
      exact hk ((sSt', (mSt', f₀)), outA) (((sSt', mSt'), f₀), outA) rfl rfl
    | inr opF =>
      have hEqL : distBind (H_left.handle (s₀, (m₀, f₀)) (.inr opF)) k₁ =
          distBind ((distBind ((Frame.handle f₀ opF).map (fun (s₂', r₂) => ((m₀, s₂'), r₂)))
            (fun p => pureDist (p.1, (s₀, p.2)))).map
              (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))) k₁ := rfl
      have hEqR : distBind (H_right.handle ((s₀, m₀), f₀) (.inr opF)) k₂ =
          distBind ((Frame.handle f₀ opF).map (fun (s₂', r₂) => (((s₀, m₀), s₂'), r₂))) k₂ := rfl
      refine tv_zero_of_eq hEqL hEqR ?_
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply tv_zero_trans
      · apply distBind_assoc_tv_zero
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      refine distBind_inner_congr_tv_zero (Frame.handle f₀ opF) (fun ⟨f', rF⟩ _ => ?_)
      refine tv_zero_trans (distBind_pure_left_tv_zero ((m₀, f'), (s₀, rF)) _) ?_
      exact hk ((s₀, (m₀, f')), rF) (((s₀, m₀), f'), rF) rfl rfl
  unfold OracleHandler.evalDist
  refine tv_zero_trans
    (distBind_map_tv_zero H_left.initDist (fun st => H_left.evalFrom st Adv) Prod.snd) ?_
  refine tv_zero_trans ?_
    (sampleDist_tv_zero_symm
      (distBind_map_tv_zero H_right.initDist (fun st => H_right.evalFrom st Adv) Prod.snd))
  have hInitL : H_left.initDist = distProduct S.initSim (distProduct M₂.initDist Frame.initDist) := rfl
  have hInitR : H_right.initDist = distProduct (distProduct S.initSim M₂.initDist) Frame.initDist := rfl
  rw [hInitL, hInitR]
  refine tv_zero_trans
    (distProduct_bind_tv_zero S.initSim (distProduct M₂.initDist Frame.initDist)
      (fun p => (H_left.evalFrom p Adv).map Prod.snd)) ?_
  refine tv_zero_trans
    (distBind_inner_congr_tv_zero S.initSim (fun sSt _ =>
      distProduct_bind_tv_zero M₂.initDist Frame.initDist
        (fun q => (H_left.evalFrom (sSt, q) Adv).map Prod.snd))) ?_
  refine tv_zero_trans
    (distBind_inner_congr_tv_zero S.initSim (fun sSt _ =>
      distBind_inner_congr_tv_zero M₂.initDist (fun mSt _ =>
        distBind_inner_congr_tv_zero Frame.initDist (fun fSt _ =>
          hStateRel sSt mSt fSt)))) ?_
  apply sampleDist_tv_zero_symm
  refine tv_zero_trans
    (distProduct_bind_tv_zero (distProduct S.initSim M₂.initDist) Frame.initDist
      (fun p => (H_right.evalFrom p Adv).map Prod.snd)) ?_
  exact distProduct_bind_tv_zero S.initSim M₂.initDist
    (fun sm => distBind Frame.initDist (fun fSt => (H_right.evalFrom (sm, fSt) Adv).map Prod.snd))

/-- **Per-family-budget framing (`oracleEmulates_frame_withinBudget`).** -/
theorem oracleEmulates_frame_withinBudget {I_A I_B I_F : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_F : I_F → Type}
    {deprecated : List CryptoPrimitiveTag} {qMax : Nat}
    {H₁ : OracleHandler I_A O_A} {H₂ : OracleHandler I_B O_B}
    {S : OracleSim I_A O_A I_B O_B} {ε : QProb} {C : List CryptoPrimitiveTag}
    (Frame : OracleHandler I_F O_F)
    (stepPeriod : Nat) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (fSt : Frame.State) (opF : I_F), (Frame.handle fSt opF).card ∣ stepPeriod)
    (hEmul : OracleEmulates deprecated qMax H₁ H₂ S ε C)
    {qF : Nat} (Adv : OracleComp (Sum I_A I_F) (SumOut O_A O_F) Bool)
    (hBudget : WithinBudget ⟨qMax, qF⟩ Adv) :
    QProb.le
      (SampleDist.tv ((parHandler H₁ Frame).evalDist Adv)
        (((S.liftFrame I_F O_F).wrap (parHandler H₂ Frame)).evalDist Adv)) ε := by
  have hTot : WithinTotalQueries (qMax + qF) Adv := withinBudget_withinTotalQueries hBudget
  have hParAbsorb : ∀ (M : OracleHandler I_A O_A),
      (SampleDist.tv
        ((parHandler M Frame).evalDist Adv)
        (distBind Frame.initDist (fun fSt =>
          distBind (coinListDist stepPeriod hStepPos (qMax + qF)) (fun tape =>
            M.evalDist (absorbFrameTape Frame stepPeriod tape fSt Adv))))).num = 0 := by
    intro M
    unfold OracleHandler.evalDist
    dsimp only [parHandler]
    refine tv_zero_trans (distBind_map_tv_zero _ _ Prod.snd) ?_
    refine tv_zero_trans (distProduct_bind_tv_zero M.initDist Frame.initDist _) ?_
    refine tv_zero_trans
      (distBind_inner_congr_tv_zero M.initDist (fun mSt _ =>
        distBind_inner_congr_tv_zero Frame.initDist (fun fSt _ =>
          parHandler_evalFrom_absorb_tv_zero M Frame stepPeriod hStepPos hStepDvd hTot mSt fSt))) ?_
    refine tv_zero_trans (distBind_comm_tv_zero M.initDist Frame.initDist _) ?_
    refine distBind_inner_congr_tv_zero Frame.initDist (fun fSt _ => ?_)
    refine tv_zero_trans
      (distBind_comm_tv_zero M.initDist (coinListDist stepPeriod hStepPos (qMax + qF)) _) ?_
    refine distBind_inner_congr_tv_zero (coinListDist stepPeriod hStepPos (qMax + qF))
      (fun tape _ => ?_)
    exact sampleDist_tv_zero_symm (distBind_map_tv_zero M.initDist _ Prod.snd)
  have hLeftZero := hParAbsorb H₁
  have hRightZero := sampleDist_tv_zero_symm
    (tv_zero_trans
      (liftFrame_wrap_parHandler_tv_zero S H₂ Frame Adv)
      (hParAbsorb (S.wrap H₂)))
  refine sampleDist_tv_le_of_zero_left hLeftZero (sampleDist_tv_le_of_zero_right hRightZero ?_)
  refine distBind_tv_le_of_pointwise Frame.initDist _ _ ε (fun fSt _ => ?_)
  refine distBind_tv_le_of_pointwise (coinListDist stepPeriod hStepPos (qMax + qF)) _ _ ε
    (fun tape _ => ?_)
  exact hEmul.2 (absorbFrameTape Frame stepPeriod tape fSt Adv)
    (absorbFrameTape_withinBudget Frame stepPeriod hBudget tape fSt)

/-- **Bunched Parallel Framing (`oracleEmulates_bunched_frame`):**
Framing any independent disjoint-state handler `Frame` preserves `OracleEmulates` with identical
advantage `ε` and assumption cone `C`. -/
theorem oracleEmulates_bunched_frame {I_A I_B I_F : Type}
    {O_A : I_A → Type} {O_B : I_B → Type} {O_F : I_F → Type}
    {deprecated : List CryptoPrimitiveTag} {qMax : Nat}
    {H₁ : OracleHandler I_A O_A} {H₂ : OracleHandler I_B O_B}
    {S : OracleSim I_A O_A I_B O_B} {ε : QProb} {C : List CryptoPrimitiveTag}
    (Frame : OracleHandler I_F O_F)
    (stepPeriod : Nat) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (fSt : Frame.State) (opF : I_F), (Frame.handle fSt opF).card ∣ stepPeriod)
    (hEmul : OracleEmulates deprecated qMax H₁ H₂ S ε C) :
    OracleEmulates deprecated qMax
      (parHandler H₁ Frame) (parHandler H₂ Frame) (S.liftFrame I_F O_F) ε C :=
  ⟨hEmul.1, fun Adv hBudget =>
    oracleEmulates_frame_withinBudget Frame stepPeriod hStepPos hStepDvd hEmul Adv
      (withinTotalQueries_withinBudget hBudget)⟩

/-- **Assumption Deprecation Revokes / Preserves Budgeted Oracle Emulation.** -/
theorem deprecateAssumption_revokes_oracleEmulates
    {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
    (deprecated : List CryptoPrimitiveTag) (tag : CryptoPrimitiveTag)
    (qMax : Nat)
    (H₁ : OracleHandler I_A O_A) (H₂ : OracleHandler I_B O_B)
    (S : OracleSim I_A O_A I_B O_B) (ε : QProb) (cone : List CryptoPrimitiveTag) :
    (tag ∈ cone → ¬ OracleEmulates (tag :: deprecated) qMax H₁ H₂ S ε cone) ∧
    (tag ∉ cone → OracleEmulates deprecated qMax H₁ H₂ S ε cone →
      OracleEmulates (tag :: deprecated) qMax H₁ H₂ S ε cone) := by
  constructor
  · intro hIn hEmul
    exact hEmul.1 tag hIn (.head _)
  · intro hNotIn hEmul
    refine ⟨?_, hEmul.2⟩
    intro t ht hMem
    rcases List.mem_cons.mp hMem with hEq | hOld
    · exact hNotIn (hEq ▸ ht)
    · exact hEmul.1 t ht hOld

/-! ### 3.2 Symmetric Left-Framing & Clean Identity-Simulator Parallel Composition -/

/-- Swap the two branches of a sum computation tree. -/
def swapComp {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type} {α : Type} :
    OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α →
    OracleComp (Sum I₂ I₁) (SumOut O₂ O₁) α
  | .pure a => .pure a
  | .query (.inl op₁) cont => .query (.inr op₁) (fun r => swapComp (cont r))
  | .query (.inr op₂) cont => .query (.inl op₂) (fun r => swapComp (cont r))

theorem swapComp_withinTotalQueries {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} {q : Nat} {c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α}
    (h : WithinTotalQueries q c) : WithinTotalQueries q (swapComp c) := by
  induction h with
  | pure n a => exact .pure n a
  | query op cont _ ih =>
    cases op with
    | inl op₁ =>
      rw [swapComp]
      exact .query (Sum.inr op₁) (fun r => swapComp (cont r)) ih
    | inr op₂ =>
      rw [swapComp]
      exact .query (Sum.inl op₂) (fun r => swapComp (cont r)) ih

theorem parHandler_swap_evalDist_tv_zero {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} [DecidableEq α]
    (H₁ : OracleHandler I₁ O₁) (H₂ : OracleHandler I₂ O₂)
    (c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α) :
    (SampleDist.tv
      ((parHandler H₁ H₂).evalDist c)
      ((parHandler H₂ H₁).evalDist (swapComp c))).num = 0 := by
  have hFrom : ∀ (t : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α) (s₁ : H₁.State) (s₂ : H₂.State),
      (SampleDist.tv
        (((parHandler H₁ H₂).evalFrom (s₁, s₂) t).map Prod.snd)
        (((parHandler H₂ H₁).evalFrom (s₂, s₁) (swapComp t)).map Prod.snd)).num = 0 := by
    intro t
    induction t with
    | pure a => intros; exact sampleDist_tv_self _
    | query op cont ih =>
      intro s₁ s₂
      cases op with
      | inl op₁ =>
        have hEvL : (parHandler H₁ H₂).evalFrom (s₁, s₂) (.query (.inl op₁) cont) =
            distBind ((H₁.handle s₁ op₁).map (fun (s₁', r₁) => ((s₁', s₂), r₁)))
              (fun p => (parHandler H₁ H₂).evalFrom p.1 (cont p.2)) := rfl
        have hEvR : (parHandler H₂ H₁).evalFrom (s₂, s₁) (swapComp (.query (.inl op₁) cont)) =
            distBind ((H₁.handle s₁ op₁).map (fun (s₁', r₁) => ((s₂, s₁'), r₁)))
              (fun p => (parHandler H₂ H₁).evalFrom p.1 (swapComp (cont p.2))) := rfl
        rw [hEvL, hEvR]
        apply tv_zero_trans
        · apply distBind_map_tv_zero
        apply tv_zero_trans
        · apply distMap_bind_tv_zero
        apply sampleDist_tv_zero_symm
        apply tv_zero_trans
        · apply distBind_map_tv_zero
        apply tv_zero_trans
        · apply distMap_bind_tv_zero
        apply sampleDist_tv_zero_symm
        exact distBind_inner_congr_tv_zero (H₁.handle s₁ op₁) (fun ⟨s₁', r₁⟩ _ => ih r₁ s₁' s₂)
      | inr op₂ =>
        have hEvL : (parHandler H₁ H₂).evalFrom (s₁, s₂) (.query (.inr op₂) cont) =
            distBind ((H₂.handle s₂ op₂).map (fun (s₂', r₂) => ((s₁, s₂'), r₂)))
              (fun p => (parHandler H₁ H₂).evalFrom p.1 (cont p.2)) := rfl
        have hEvR : (parHandler H₂ H₁).evalFrom (s₂, s₁) (swapComp (.query (.inr op₂) cont)) =
            distBind ((H₂.handle s₂ op₂).map (fun (s₂', r₂) => ((s₂', s₁), r₂)))
              (fun p => (parHandler H₂ H₁).evalFrom p.1 (swapComp (cont p.2))) := rfl
        rw [hEvL, hEvR]
        apply tv_zero_trans
        · apply distBind_map_tv_zero
        apply tv_zero_trans
        · apply distMap_bind_tv_zero
        apply sampleDist_tv_zero_symm
        apply tv_zero_trans
        · apply distBind_map_tv_zero
        apply tv_zero_trans
        · apply distMap_bind_tv_zero
        apply sampleDist_tv_zero_symm
        exact distBind_inner_congr_tv_zero (H₂.handle s₂ op₂) (fun ⟨s₂', r₂⟩ _ => ih r₂ s₁ s₂')
  unfold OracleHandler.evalDist
  refine tv_zero_trans (distBind_map_tv_zero _ _ Prod.snd) ?_
  refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (distBind_map_tv_zero _ _ Prod.snd))
  have hI1 : (parHandler H₁ H₂).initDist = distProduct H₁.initDist H₂.initDist := rfl
  have hI2 : (parHandler H₂ H₁).initDist = distProduct H₂.initDist H₁.initDist := rfl
  rw [hI1, hI2]
  refine tv_zero_trans (distProduct_bind_tv_zero H₁.initDist H₂.initDist _) ?_
  refine tv_zero_trans
    (distBind_inner_congr_tv_zero H₁.initDist (fun s₁ _ =>
      distBind_inner_congr_tv_zero H₂.initDist (fun s₂ _ => hFrom c s₁ s₂))) ?_
  refine tv_zero_trans (distBind_comm_tv_zero H₁.initDist H₂.initDist _) ?_
  exact sampleDist_tv_zero_symm (distProduct_bind_tv_zero H₂.initDist H₁.initDist _)

/-- Stripping a lifted identity simulator on `parHandler` preserves output distribution at `TV = 0`. -/
theorem liftFrame_id_strip_tv_zero {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {α : Type} [DecidableEq α]
    (M₁ : OracleHandler I₁ O₁) (M₂ : OracleHandler I₂ O₂)
    (c : OracleComp (Sum I₁ I₂) (SumOut O₁ O₂) α) :
    (SampleDist.tv
      ((((OracleSim.id I₁ O₁).liftFrame I₂ O₂).wrap (parHandler M₁ M₂)).evalDist c)
      ((parHandler M₁ M₂).evalDist c)).num = 0 := by
  refine tv_zero_trans (liftFrame_wrap_parHandler_tv_zero (OracleSim.id I₁ O₁) M₁ M₂ c) ?_
  let P1 := parHandler ((OracleSim.id I₁ O₁).wrap M₁) M₂
  let P2 := parHandler M₁ M₂
  have hRel : ∀ (mSt : M₁.State) (rSt : M₂.State),
      (SampleDist.tv
        ((P1.evalFrom (((), mSt), rSt) c).map Prod.snd)
        ((P2.evalFrom (mSt, rSt) c).map Prod.snd)).num = 0 := by
    intro mSt rSt
    refine evalFrom_rel_tv_zero P1 P2 (fun s1 s2 => s1 = (((), s2.1), s2.2)) ?_
      c (((), mSt), rSt) (mSt, rSt) rfl
    intro γ _ s1 ⟨m₀, r₀⟩ hEq op k₁ k₂ hk
    subst hEq
    dsimp only
    cases op with
    | inl x =>
      have hEqL : distBind (P1.handle (((), m₀), r₀) (.inl x)) k₁ =
          distBind (((distBind (M₁.handle m₀ x) (fun p => pureDist (p.1, ((), p.2)))).map
            (fun (bSt', (sSt', out)) => ((sSt', bSt'), out))).map
              (fun (s₁', r₁) => ((s₁', r₀), r₁))) k₁ := rfl
      have hEqR : distBind (P2.handle (m₀, r₀) (.inl x)) k₂ =
          distBind ((M₁.handle m₀ x).map (fun (s₁', r₁) => ((s₁', r₀), r₁))) k₂ := rfl
      refine tv_zero_of_eq hEqL hEqR ?_
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply distBind_assoc_tv_zero
      apply distBind_inner_congr_tv_zero
      rintro ⟨m', y⟩ _
      dsimp only
      refine tv_zero_trans (distBind_pure_left_tv_zero (m', ((), y)) _) ?_
      exact hk ((((), m'), r₀), y) ((m', r₀), y) rfl rfl
    | inr sx =>
      have hEqL : distBind (P1.handle (((), m₀), r₀) (.inr sx)) k₁ =
          distBind ((M₂.handle r₀ sx).map (fun (s₂', r₂) => ((((), m₀), s₂'), r₂))) k₁ := rfl
      have hEqR : distBind (P2.handle (m₀, r₀) (.inr sx)) k₂ =
          distBind ((M₂.handle r₀ sx).map (fun (s₂', r₂) => ((m₀, s₂'), r₂))) k₂ := rfl
      refine tv_zero_of_eq hEqL hEqR ?_
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply tv_zero_trans
      · apply distMap_bind_tv_zero
      apply sampleDist_tv_zero_symm
      apply distBind_inner_congr_tv_zero
      rintro ⟨r', y⟩ _
      exact hk ((((), m₀), r'), y) ((m₀, r'), y) rfl rfl
  unfold OracleHandler.evalDist
  refine tv_zero_trans (distBind_map_tv_zero P1.initDist (fun st => P1.evalFrom st c) Prod.snd) ?_
  refine tv_zero_trans ?_
    (sampleDist_tv_zero_symm (distBind_map_tv_zero P2.initDist (fun st => P2.evalFrom st c) Prod.snd))
  have hInit1 : P1.initDist = distProduct (distProduct (pureDist ()) M₁.initDist) M₂.initDist := rfl
  have hInit2 : P2.initDist = distProduct M₁.initDist M₂.initDist := rfl
  rw [hInit1, hInit2]
  refine tv_zero_trans
    (distProduct_bind_tv_zero (distProduct (pureDist ()) M₁.initDist) M₂.initDist
      (fun p => (P1.evalFrom p c).map Prod.snd)) ?_
  refine tv_zero_trans
    (distProduct_bind_tv_zero (pureDist ()) M₁.initDist
      (fun um => distBind M₂.initDist (fun rSt => (P1.evalFrom (um, rSt) c).map Prod.snd))) ?_
  refine tv_zero_trans (distBind_pure_left_tv_zero () _) ?_
  refine tv_zero_trans
    (distBind_inner_congr_tv_zero M₁.initDist (fun mSt _ =>
      distBind_inner_congr_tv_zero M₂.initDist (fun rSt _ => hRel mSt rSt))) ?_
  exact sampleDist_tv_zero_symm
    (distProduct_bind_tv_zero M₁.initDist M₂.initDist
      (fun p => (P2.evalFrom p c).map Prod.snd))

/-- Parallel composition of two identity-simulator emulations proved directly via
`oracleEmulates_bunched_frame` and `oracleEmulates_trans`. -/
theorem oracleEmulates_par_id {I₁ I₂ : Type} {O₁ : I₁ → Type} {O₂ : I₂ → Type}
    {deprecated : List CryptoPrimitiveTag} {qMax : Nat}
    {H₁ H₁' : OracleHandler I₁ O₁} {H₂ H₂' : OracleHandler I₂ O₂}
    {ε₁ ε₂ : QProb} {C₁ C₂ : List CryptoPrimitiveTag}
    (p₁ : Nat) (hp₁ : 0 < p₁) (hd₁ : ∀ st op, (H₁'.handle st op).card ∣ p₁)
    (p₂ : Nat) (hp₂ : 0 < p₂) (hd₂ : ∀ st op, (H₂.handle st op).card ∣ p₂)
    (h₁ : OracleEmulates deprecated qMax H₁ H₁' (OracleSim.id I₁ O₁) ε₁ C₁)
    (h₂ : OracleEmulates deprecated qMax H₂ H₂' (OracleSim.id I₂ O₂) ε₂ C₂) :
    OracleEmulates deprecated qMax
      (parHandler H₁ H₂) (parHandler H₁' H₂')
      (OracleSim.id _ _) (QProb.add ε₁ ε₂) (C₁ ++ C₂) := by
  have hHop1Raw := oracleEmulates_bunched_frame H₂ p₂ hp₂ hd₂ h₁
  have hHop1 : OracleEmulates deprecated qMax
      (parHandler H₁ H₂) (parHandler H₁' H₂)
      (OracleSim.id _ _) ε₁ C₁ := by
    refine ⟨hHop1Raw.1, fun Adv hB => ?_⟩
    have hRaw := hHop1Raw.2 Adv hB
    exact sampleDist_tv_le_of_zero_right
      (tv_zero_trans (liftFrame_id_strip_tv_zero H₁' H₂ Adv)
        (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ Adv))) hRaw
  have hHop2Swapped := oracleEmulates_bunched_frame H₁' p₁ hp₁ hd₁ h₂
  have hHop2 : OracleEmulates deprecated (qMax * 1)
      (parHandler H₁' H₂) (parHandler H₁' H₂')
      (OracleSim.id _ _) ε₂ C₂ := by
    refine ⟨hHop2Swapped.1, fun Adv hB => ?_⟩
    have hB' : WithinTotalQueries qMax (swapComp Adv) := by
      rw [Nat.mul_one] at hB
      exact swapComp_withinTotalQueries hB
    have hRaw := hHop2Swapped.2 (swapComp Adv) hB'
    have hL := parHandler_swap_evalDist_tv_zero H₁' H₂ Adv
    have hR := tv_zero_trans (liftFrame_id_strip_tv_zero H₂' H₁' (swapComp Adv))
      (tv_zero_trans (sampleDist_tv_zero_symm (parHandler_swap_evalDist_tv_zero H₁' H₂' Adv))
        (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ Adv)))
    exact sampleDist_tv_le_of_zero_left hL (sampleDist_tv_le_of_zero_right hR hRaw)
  have hComp := oracleEmulates_trans (simWithinAmp_id _ _) hHop1 hHop2
  refine ⟨hComp.1, fun Adv hB => ?_⟩
  have hRaw := hComp.2 Adv hB
  have hStrip :
      (SampleDist.tv
        ((((OracleSim.id _ _).comp (OracleSim.id _ _)).wrap (parHandler H₁' H₂')).evalDist Adv)
        (((OracleSim.id _ _).wrap (parHandler H₁' H₂')).evalDist Adv)).num = 0 := by
    refine tv_zero_trans (wrap_evalDist_tv_zero _ _ Adv) ?_
    refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero _ Adv))
    let S := OracleSim.id (Sum I₁ I₂) (SumOut O₁ O₂)
    have hInit : (S.comp S).initSim = distProduct (pureDist ()) (pureDist ()) := rfl
    rw [hInit]
    refine tv_zero_trans (distProduct_bind_tv_zero (pureDist ()) (pureDist ()) _) ?_
    refine tv_zero_trans (distBind_pure_left_tv_zero () _) ?_
    refine tv_zero_trans (distBind_pure_left_tv_zero () _) ?_
    have hAdv := (translateFrom_comp_eq S S Adv () ()).trans
      ((translateFrom_id_map_snd _).trans (translateFrom_id_map_snd Adv))
    exact tv_zero_of_eq (congrArg (parHandler H₁' H₂').evalDist hAdv) rfl (sampleDist_tv_self _)
  exact sampleDist_tv_le_of_zero_right hStrip hRaw

/-- Zero-advantage simplification: `QProb.add QProb.zero QProb.zero` reduces to `QProb.zero`. -/
theorem qprob_le_zero_of_add_zero {p : QProb}
    (h : QProb.le p (QProb.add QProb.zero QProb.zero)) :
    QProb.le p QProb.zero := by
  exact h

/-- Helper: if two `OracleHandler`s have subsingleton states (`∀ x y, x = y`), and for every
query `op` have equal cardinality with a sample-preserving bijection (NO `[DecidableEq (O op)]`!),
then `H₁` emulates `H₂` at `TV = 0` under any active `cone`. -/
theorem oracleEmulates_of_stateless_bijection {I : Type} {O : I → Type}
    (deprecated cone : List CryptoPrimitiveTag) (qMax : Nat)
    (hCone : ConeActive deprecated cone)
    (H₁ H₂ : OracleHandler I O)
    (hSub1 : ∀ x y : H₁.State, x = y)
    (hSub2 : ∀ x y : H₂.State, x = y)
    (hStep : ∀ (s₁ : H₁.State) (s₂ : H₂.State) (op : I),
      (H₁.handle s₁ op).card = (H₂.handle s₂ op).card ∧
      ∃ (f : Fin (H₁.handle s₁ op).card → Fin (H₂.handle s₂ op).card)
        (g : Fin (H₂.handle s₂ op).card → Fin (H₁.handle s₁ op).card),
        (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) ∧
        (∀ i, ((H₂.handle s₂ op).sample (f i)).2 = ((H₁.handle s₁ op).sample i).2)) :
    OracleEmulates deprecated qMax H₁ H₂ (OracleSim.id I O) QProb.zero cone := by
  refine ⟨hCone, fun Adv _ => ?_⟩
  have hZero : (SampleDist.tv (H₁.evalDist Adv) (H₂.evalDist Adv)).num = 0 := by
    have hEval : ∀ (t : OracleComp I O Bool) (s₁ : H₁.State) (s₂ : H₂.State),
        (SampleDist.tv ((H₁.evalFrom s₁ t).map Prod.snd)
          ((H₂.evalFrom s₂ t).map Prod.snd)).num = 0 := by
      intro t
      induction t with
      | pure b => intros; exact sampleDist_tv_self (pureDist b)
      | query op cont ih =>
        intro s₁ s₂
        simp only [OracleHandler.evalFrom]
        refine tv_zero_trans (distBind_map_tv_zero (H₁.handle s₁ op) _ Prod.snd) ?_
        refine tv_zero_trans ?_
          (sampleDist_tv_zero_symm (distBind_map_tv_zero (H₂.handle s₂ op) _ Prod.snd))
        obtain ⟨hCard, f, g, hgf, hfg, hOut⟩ := hStep s₁ s₂ op
        let k₂ : H₂.State × O op → SampleDist Bool :=
          fun p => (H₂.evalFrom p.1 (cont p.2)).map Prod.snd
        let k₁ : H₁.State × O op → SampleDist Bool :=
          fun p => (H₁.evalFrom p.1 (cont p.2)).map Prod.snd
        let k₂_fixed : O op → SampleDist Bool :=
          fun r => (H₂.evalFrom s₂ (cont r)).map Prod.snd
        have hEq1 : (SampleDist.tv (distBind (H₁.handle s₁ op) k₁)
            (distBind ((H₁.handle s₁ op).map Prod.snd) k₂_fixed)).num = 0 := by
          refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (distMap_bind_tv_zero _ Prod.snd k₂_fixed))
          exact distBind_inner_congr_tv_zero (H₁.handle s₁ op) (fun p _ => ih p.2 p.1 s₂)
        have hEq2 : (SampleDist.tv (distBind ((H₂.handle s₂ op).map Prod.snd) k₂_fixed)
            (distBind (H₂.handle s₂ op) k₂)).num = 0 := by
          refine tv_zero_trans (distMap_bind_tv_zero _ Prod.snd k₂_fixed) ?_
          refine distBind_inner_congr_tv_zero (H₂.handle s₂ op) (fun p _ => ?_)
          dsimp only [k₂_fixed, k₂]
          rw [hSub2 p.1 s₂]
          exact sampleDist_tv_self _
        have hMid : (SampleDist.tv
            (distBind ((H₁.handle s₁ op).map Prod.snd) k₂_fixed)
            (distBind ((H₂.handle s₂ op).map Prod.snd) k₂_fixed)).num = 0 := by
          refine distBind_outer_mass_tv_zero _ _ k₂_fixed ?_ ?_
          · intro obs
            have hM := distMass_eq_of_bijection
              ((H₁.handle s₁ op).map Prod.snd) ((H₂.handle s₂ op).map Prod.snd)
              f g hgf hfg (fun i => hOut i) obs
            have hC : ((H₁.handle s₁ op).map Prod.snd).card =
                ((H₂.handle s₂ op).map Prod.snd).card := hCard
            rw [hM, hC]
          · intro r hr
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
            exact List.mem_map.mpr ⟨f i, mem_finRange (f i), hOut i⟩
        exact tv_zero_trans hEq1 (tv_zero_trans hMid hEq2)
    unfold OracleHandler.evalDist
    refine tv_zero_trans (distBind_map_tv_zero H₁.initDist _ Prod.snd) ?_
    refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (distBind_map_tv_zero H₂.initDist _ Prod.snd))
    let s1₀ : H₁.State := H₁.initDist.sample ⟨0, H₁.initDist.cardPos⟩
    let s2₀ : H₂.State := H₂.initDist.sample ⟨0, H₂.initDist.cardPos⟩
    have hC1 : (SampleDist.tv
        (distBind H₁.initDist (fun s => (H₁.evalFrom s Adv).map Prod.snd))
        ((H₁.evalFrom s1₀ Adv).map Prod.snd)).num = 0 := by
      have hSub : (SampleDist.tv
          (distBind H₁.initDist (fun s => (H₁.evalFrom s Adv).map Prod.snd))
          (distBind H₁.initDist (fun _ => (H₁.evalFrom s1₀ Adv).map Prod.snd))).num = 0 :=
        distBind_inner_congr_tv_zero H₁.initDist (fun s _ => by rw [hSub1 s s1₀]; exact sampleDist_tv_self _)
      refine tv_zero_trans hSub ?_
      rw [tv_zero_iff_forall_mass]
      intro obs
      let E := (H₁.evalFrom s1₀ Adv).map Prod.snd
      let P := distPeriod H₁.initDist (fun _ => E)
      have hCardL : (distBind H₁.initDist (fun _ => E)).card = H₁.initDist.card * P := rfl
      rw [hCardL, bind_mass_local]
      have hMem0 : s1₀ ∈ H₁.initDist.vals := List.mem_map.mpr ⟨⟨0, H₁.initDist.cardPos⟩, mem_finRange _, rfl⟩
      have hCancel : E.card * (P / E.card) = P :=
        Nat.mul_div_cancel' (distPeriod_dvd (d := H₁.initDist) (k := fun _ => E) hMem0)
      rw [mass_const_local]
      calc
        H₁.initDist.card * (distMass E obs * (P / E.card)) * E.card
            = distMass E obs * (H₁.initDist.card * (E.card * (P / E.card))) := by ac_rfl
        _ = distMass E obs * (H₁.initDist.card * P) := by rw [hCancel]
    have hC2 : (SampleDist.tv
        ((H₂.evalFrom s2₀ Adv).map Prod.snd)
        (distBind H₂.initDist (fun s => (H₂.evalFrom s Adv).map Prod.snd))).num = 0 := by
      apply sampleDist_tv_zero_symm
      have hSub : (SampleDist.tv
          (distBind H₂.initDist (fun s => (H₂.evalFrom s Adv).map Prod.snd))
          (distBind H₂.initDist (fun _ => (H₂.evalFrom s2₀ Adv).map Prod.snd))).num = 0 :=
        distBind_inner_congr_tv_zero H₂.initDist (fun s _ => by rw [hSub2 s s2₀]; exact sampleDist_tv_self _)
      refine tv_zero_trans hSub ?_
      rw [tv_zero_iff_forall_mass]
      intro obs
      let E := (H₂.evalFrom s2₀ Adv).map Prod.snd
      let P := distPeriod H₂.initDist (fun _ => E)
      have hCardL : (distBind H₂.initDist (fun _ => E)).card = H₂.initDist.card * P := rfl
      rw [hCardL, bind_mass_local]
      have hMem0 : s2₀ ∈ H₂.initDist.vals := List.mem_map.mpr ⟨⟨0, H₂.initDist.cardPos⟩, mem_finRange _, rfl⟩
      have hCancel : E.card * (P / E.card) = P :=
        Nat.mul_div_cancel' (distPeriod_dvd (d := H₂.initDist) (k := fun _ => E) hMem0)
      rw [mass_const_local]
      calc
        H₂.initDist.card * (distMass E obs * (P / E.card)) * E.card
            = distMass E obs * (H₂.initDist.card * (E.card * (P / E.card))) := by ac_rfl
        _ = distMass E obs * (H₂.initDist.card * P) := by rw [hCancel]
    exact tv_zero_trans hC1 (tv_zero_trans (hEval Adv s1₀ s2₀) hC2)
  exact sampleDist_tv_zero_le
    (tv_zero_trans hZero (sampleDist_tv_zero_symm (wrap_id_evalDist_tv_zero H₂ Adv)))

/-! ## 4. The Four Composable Privacy Layers & `AutopoieticCoverBand` -/

/-! ### Layer (1): `UniformShippedBridge` (`ZKU1`) Coin-Check ZK Handler -/

/-- `UniformShippedBridge` (`ZKU1`) proof-transcript oracle handler at fixed verifier coins. -/
noncomputable def zku1ProofHandler
    {KW Shape PubIo Witness Coins LaterOut : Type} {tapeSize : Nat}
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan)
      tapeSize)
    (hTapePos : 0 < tapeSize) (coins : Coins) (w wRef : Witness) :
    OracleHandler Unit (fun _ => Option (Dsig.Crypto.UniformShippedBridge.ShippedZku1View
      ctx.B.plan.bitVars (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.f0 ctx.B.plan) LaterOut)) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _ =>
    { card    := tapeSize
      cardPos := hTapePos
      sample  := fun i => ((), ctx.proverDist codec coins w wRef i) }

/-- Layer (1) Emulation Theorem: any two valid witnesses of `stmt` have exact `TV = 0` under
`zku1ProofHandler` (directly from `UniformShippedBridge.ShippedZku1Context.shipped_zku1_two_witness_bijection`),
explicitly tracking assumption cone `[.volePrg]`. -/
theorem zku1_layer_emulates_zero
    {KW Shape PubIo Witness Coins LaterOut : Type} {tapeSize : Nat}
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan)
      tapeSize)
    (hTapePos : 0 < tapeSize)
    (stmt : Dsig.Crypto.UniformZkWholeProofHvzk.PublicStatement Shape PubIo)
    (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1)
    (deprecated : List CryptoPrimitiveTag) (qMax : Nat)
    (hCone : ConeActive deprecated [.volePrg]) :
    OracleEmulates deprecated qMax
      (zku1ProofHandler ctx codec hTapePos coins w0 w1)
      (zku1ProofHandler ctx codec hTapePos coins w1 w0)
      (OracleSim.id _ _) QProb.zero [.volePrg] := by
  obtain ⟨φ₀₁, φ₁₀, h10_01, h01_10, _, _, hOutEq⟩ :=
    ctx.shipped_zku1_two_witness_bijection stmt coins w0 w1 hw0 hw1
  refine oracleEmulates_of_stateless_bijection deprecated [.volePrg] qMax hCone _ _
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro _ _ _
  refine ⟨rfl,
    (fun i => codec.encode (φ₀₁ (codec.decode i))),
    (fun j => codec.encode (φ₁₀ (codec.decode j))),
    ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [codec.decode_encode, h10_01]
    exact codec.encode_decode i
  · intro j
    dsimp only
    rw [codec.decode_encode, h01_10]
    exact codec.encode_decode j
  · intro i
    dsimp only [zku1ProofHandler, Dsig.Crypto.UniformShippedBridge.ShippedZku1Context.proverDist,
      Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.proverDist]
    rw [codec.decode_encode]
    exact (hOutEq (codec.decode i)).symm

/-! ### Layer (2): Quantized Uniform Dyadic Anchor-Age Sampling in the 256-Anchor Ring -/

/-- Anchor ring capacity matching `dsig_solana_wire::note_out::ANCHORS = 256` and
`SolanaSquared.Pool5Leg.anchorDepth = 8`. -/
def anchorRingSize : Nat := 256

/-- Quantized dyadic anchor-age bucket inside the 256-anchor ring:
selects uniformly from ages `[minAge, minAge + 2^bucketLog2)` with `1 ≤ bucketLog2 ≤ 8` and
`minAge + 2^bucketLog2 ≤ 256`. Any wallet whose sync lag satisfies `syncLag ≤ minAge` and whose
note age satisfies `minAge + 2^bucketLog2 - 1 ≤ noteAge` possesses every anchor in the bucket. -/
structure AnchorPolicy where
  minAge     : Nat
  bucketLog2 : Nat
  logPos     : 1 ≤ bucketLog2
  fitsRing   : minAge + 2 ^ bucketLog2 ≤ anchorRingSize

def AnchorPolicy.width (p : AnchorPolicy) : Nat := 2 ^ p.bucketLog2

theorem AnchorPolicy.width_pos (p : AnchorPolicy) : 0 < p.width :=
  Nat.pow_pos (by decide : 0 < 2)

/-- Secret wallet-activity timing state (sync lag + note birth age). -/
structure WalletTimingSecret where
  syncLag : Nat
  noteAge : Nat
  deriving DecidableEq, Repr

/-- Compatibility of a wallet's secret timing with `AnchorPolicy`: the wallet is synced up to
`minAge` and its note already existed before the oldest anchor in the bucket. -/
def AnchorPolicy.covers (p : AnchorPolicy) (w : WalletTimingSecret) : Prop :=
  w.syncLag ≤ p.minAge ∧ p.minAge + p.width ≤ w.noteAge + 1

/-- Quantized uniform anchor-age handler: for any `blockQuery : Nat` (spend block height), emits
an anchor age drawn uniformly from `[p.minAge, p.minAge + p.width)` inside `Fin anchorRingSize`,
completely independent of the wallet's secret `(syncLag, noteAge)` whenever `p.covers w`. -/
def anchorBucketHandler (p : AnchorPolicy) (_w : WalletTimingSecret) :
    OracleHandler Nat (fun _ => Fin anchorRingSize) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _block =>
    { card    := p.width
      cardPos := p.width_pos
      sample  := fun i =>
        ((), ⟨p.minAge + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt p.minAge) p.fitsRing⟩) }

/-- Layer (2) Emulation Theorem: under `AnchorPolicy`, any two wallets with distinct secret
sync lags and note ages that cover `p` produce identically distributed anchor-ring indices (`TV = 0`). -/
theorem anchor_bucket_emulates_zero
    (p : AnchorPolicy) (w0 w1 : WalletTimingSecret)
    (_hc0 : p.covers w0) (_hc1 : p.covers w1)
    (deprecated : List CryptoPrimitiveTag) (qMax : Nat) :
    OracleEmulates deprecated qMax
      (anchorBucketHandler p w0) (anchorBucketHandler p w1)
      (OracleSim.id _ _) QProb.zero [] := by
  refine oracleEmulates_of_stateless_bijection deprecated [] qMax
    (fun _ h => by cases h) _ _ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro _ _ _
  exact ⟨rfl, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Vulnerable baseline: deterministic "latest-known-anchor" handler selecting `anchorAge = syncLag`
(capped at `255`), directly leaking wallet sync/activity timing! -/
def latestAnchorHandler (w : WalletTimingSecret) :
    OracleHandler Nat (fun _ => Fin anchorRingSize) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _block =>
    pureDist ((), ⟨min w.syncLag (anchorRingSize - 1), by unfold anchorRingSize; omega⟩)

/-! ### Layer (3): Constant-Size Fee-Tier Quantized Actions & Unlinkable Nullifier Oracle -/

/-- Constant-size quantized fee-tier policy (matching `OwlLength.fixed` padded wire frames). -/
structure FeeTierPolicy where
  numTiers     : Nat
  tiersPos     : 0 < numTiers
  fixedWireLen : Nat
  nfSpaceCard  : Nat
  nfPos        : 0 < nfSpaceCard

/-- Secret spend payload carrying variable private amount, memo, exact tip, and spend key seed. -/
structure SecretSpendAction (pol : FeeTierPolicy) where
  feeBucket   : Fin pol.numTiers
  exactAmount : Nat
  exactMemo   : List Bool
  spendSecret : Nat

/-- Public action metadata emitted per spend: `(nullifier, feeBucket, constantWireLen)`.
Under the `[.sha3Qrom]` random-oracle/PRF idealization for distinct unspent `note5Nullifier`
evaluations, each spend emits an independent uniform nullifier in `Fin pol.nfSpaceCard` paired
with its quantized public `feeBucket` and constant padded `fixedWireLen`. -/
def feeNullifierHandler (pol : FeeTierPolicy) (act : SecretSpendAction pol) :
    OracleHandler Nat (fun _ => Fin pol.nfSpaceCard × Fin pol.numTiers × Nat) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _block =>
    { card    := pol.nfSpaceCard
      cardPos := pol.nfPos
      sample  := fun nf => ((), (nf, act.feeBucket, pol.fixedWireLen)) }

/-- Layer (3) Emulation Theorem: any two secret spend actions mapped to the same public `feeBucket`
produce identical `(nullifier, feeBucket, fixedWireLen)` distributions (`TV = 0`) under cone
`[.sha3Qrom]`. -/
theorem fee_nullifier_emulates_zero
    (pol : FeeTierPolicy) (a0 a1 : SecretSpendAction pol)
    (hTier : a0.feeBucket = a1.feeBucket)
    (deprecated : List CryptoPrimitiveTag) (qMax : Nat)
    (hCone : ConeActive deprecated [.sha3Qrom]) :
    OracleEmulates deprecated qMax
      (feeNullifierHandler pol a0) (feeNullifierHandler pol a1)
      (OracleSim.id _ _) QProb.zero [.sha3Qrom] := by
  refine oracleEmulates_of_stateless_bijection deprecated [.sha3Qrom] qMax hCone _ _
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro _ _ _
  refine ⟨rfl, id, id, fun _ => rfl, fun _ => rfl, fun nf => ?_⟩
  dsimp only [feeNullifierHandler, id]
  rw [hTier]

/-! ### Layer (4): `AutopoieticCoverBand` Passive Reserve Curve, Instant `< 2s` Lone-Trader Crossing & Clamped Clearing -/

/-- Single-tick limit-order buy step schedule (`lots` at `limitTick`). -/
def singleBuySchedule (limitTick : Fin 128) (lots : Nat) : PanZk.Pool.FlowCurve.FlowStepSchedule where
  buySteps  := fun t => if t = limitTick then lots else 0
  sellSteps := fun _ => 0

/-- Single-tick limit-order sell step schedule (`lots` at `limitTick`). -/
def singleSellSchedule (limitTick : Fin 128) (lots : Nat) : PanZk.Pool.FlowCurve.FlowStepSchedule where
  buySteps  := fun _ => 0
  sellSteps := fun t => if t = limitTick then lots else 0

private theorem suffixSumFrom_zero : ∀ r : Nat,
    PanZk.Pool.FlowCurve.suffixSumFrom (fun _ => 0) r = 0
  | 0 => rfl
  | r + 1 => by simp [PanZk.Pool.FlowCurve.suffixSumFrom, suffixSumFrom_zero r]

private theorem prefixSumTo_zero : ∀ k : Nat,
    PanZk.Pool.FlowCurve.prefixSumTo (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [PanZk.Pool.FlowCurve.prefixSumTo, prefixSumTo_zero k]

private theorem suffixSumFrom_single (lim : Fin 128) (lots : Nat) : ∀ (r : Nat), r ≤ 128 →
    PanZk.Pool.FlowCurve.suffixSumFrom (fun j => if j = lim then lots else 0) r =
      if 128 - r ≤ lim.val then lots else 0
  | 0, _ => by
    have hlt := lim.isLt
    simp [PanZk.Pool.FlowCurve.suffixSumFrom, show ¬ (128 ≤ lim.val) by omega]
  | r + 1, hr => by
    have ih := suffixSumFrom_single lim lots r (by omega)
    unfold PanZk.Pool.FlowCurve.suffixSumFrom
    rw [ih]
    have hidx : 128 - (r + 1) < 128 := by omega
    dsimp only
    rw [dite_eq_left hidx]
    by_cases heq : 128 - (r + 1) = lim.val
    · have hfeq : (⟨128 - (r + 1), hidx⟩ : Fin 128) = lim := Fin.ext heq
      have hnot : ¬ (128 - r ≤ lim.val) := by omega
      have hle : 128 - (r + 1) ≤ lim.val := by omega
      rw [ite_eq_left hfeq, ite_eq_right hnot, ite_eq_left hle, Nat.add_zero]
    · have hfne : (⟨128 - (r + 1), hidx⟩ : Fin 128) ≠ lim := fun h => heq (congrArg Fin.val h)
      by_cases hlt : 128 - (r + 1) < lim.val
      · have h1 : 128 - r ≤ lim.val := by omega
        have h2 : 128 - (r + 1) ≤ lim.val := by omega
        rw [ite_eq_right hfne, ite_eq_left h1, ite_eq_left h2, Nat.zero_add]
      · have h1 : ¬ (128 - r ≤ lim.val) := by omega
        have h2 : ¬ (128 - (r + 1) ≤ lim.val) := by omega
        rw [ite_eq_right hfne, ite_eq_right h1, ite_eq_right h2, Nat.zero_add]

private theorem prefixSumTo_single (lim : Fin 128) (lots : Nat) : ∀ (k : Nat), k < 128 →
    PanZk.Pool.FlowCurve.prefixSumTo (fun j => if j = lim then lots else 0) k =
      if lim.val ≤ k then lots else 0
  | 0, _ => by
    unfold PanZk.Pool.FlowCurve.prefixSumTo
    by_cases h0 : lim.val = 0
    · have hfeq : (⟨0, by decide⟩ : Fin 128) = lim := Fin.ext h0.symm
      simp [hfeq, h0]
    · have hfne : (0 : Fin 128) ≠ lim := fun h => h0 (congrArg Fin.val h).symm
      have hnot : ¬ (lim.val ≤ 0) := by omega
      simp [hfne, hnot]
  | k + 1, hk => by
    have ih := prefixSumTo_single lim lots k (by omega)
    unfold PanZk.Pool.FlowCurve.prefixSumTo
    rw [ih, dite_eq_left hk]
    by_cases heq : k + 1 = lim.val
    · have hfeq : (⟨k + 1, hk⟩ : Fin 128) = lim := Fin.ext heq
      have hnot : ¬ (lim.val ≤ k) := by omega
      have hle : lim.val ≤ k + 1 := by omega
      simp [hfeq, hnot, hle]
    · have hfne : (⟨k + 1, hk⟩ : Fin 128) ≠ lim := fun h => heq (congrArg Fin.val h)
      by_cases hle : lim.val ≤ k
      · have hle' : lim.val ≤ k + 1 := by omega
        simp [hfne, hle, hle']
      · have hnot' : ¬ (lim.val ≤ k + 1) := by omega
        simp [hfne, hle, hnot']

theorem buyDemand_singleBuy (lim : Fin 128) (lots : Nat) (t : Fin 128) :
    PanZk.Pool.FlowCurve.buyDemandByTick (singleBuySchedule lim lots) t =
      if t.val ≤ lim.val then lots else 0 := by
  unfold PanZk.Pool.FlowCurve.buyDemandByTick singleBuySchedule
  dsimp only
  rw [suffixSumFrom_single lim lots (128 - t.val) (by omega)]
  have hsub : 128 - (128 - t.val) = t.val := by omega
  rw [hsub]

theorem sellSupply_singleBuy (lim : Fin 128) (lots : Nat) (t : Fin 128) :
    PanZk.Pool.FlowCurve.sellSupplyByTick (singleBuySchedule lim lots) t = 0 :=
  prefixSumTo_zero t.val

theorem buyDemand_singleSell (lim : Fin 128) (lots : Nat) (t : Fin 128) :
    PanZk.Pool.FlowCurve.buyDemandByTick (singleSellSchedule lim lots) t = 0 :=
  suffixSumFrom_zero (128 - t.val)

theorem sellSupply_singleSell (lim : Fin 128) (lots : Nat) (t : Fin 128) :
    PanZk.Pool.FlowCurve.sellSupplyByTick (singleSellSchedule lim lots) t =
      if lim.val ≤ t.val then lots else 0 :=
  prefixSumTo_single lim lots t.val t.isLt

/-- Unique characterization of `FlowClearingSearch.first` via sign change of `gap`. -/
theorem first_eq_of_gap (os : List PanZk.Pool.FlowCurve.FlowStepSchedule) (t₀ : Nat) (ht₀ : t₀ ≤ 127)
    (hle : PanZk.Pool.FlowClearingSearch.gap (PanZk.Pool.FlowCurve.sumSchedules os) t₀ ≤ 0)
    (hlt : ∀ i, i < t₀ → 0 < PanZk.Pool.FlowClearingSearch.gap (PanZk.Pool.FlowCurve.sumSchedules os) i) :
    PanZk.Pool.FlowClearingSearch.first (PanZk.Pool.FlowCurve.sumSchedules os) = t₀ := by
  obtain ⟨hBound, hAt, hBefore⟩ := PanZk.Pool.FlowClearingSearch.first_spec os
  apply Nat.le_antisymm
  · rcases Nat.lt_or_eq_of_le ht₀ with _ | rfl
    · exact Nat.le_of_not_gt (fun h => (Int.not_lt_of_ge hle) (hBefore t₀ h))
    · exact hBound
  · exact Nat.le_of_not_gt (fun h => (Int.not_lt_of_ge hAt) (hlt _ h))

/-- Protocol-owned `AutopoieticVenue` passive dark-batch cover band:
places conserved passive buy liquidity `bidDepth` at `bidTick` (backed by `quoteReserve`) and
conserved passive sell liquidity `askDepth` at `askTick` (`bidTick < askTick`, backed by
`baseReserve`), governed by a strictly positive monotone tick pricing law AND the constant-product
`x * y` spot-bracket bounds (`xySellSpotOk`, `xyBuySpotOk`), plus bounded cover-noise amplitude
`noiseCap` (`0 < noiseCap + 1`). -/
structure AutopoieticCoverBand where
  bidTick         : Fin 128
  askTick         : Fin 128
  spreadPos       : bidTick.val < askTick.val
  bidDepth        : Nat
  askDepth        : Nat
  baseReserve     : Nat
  quoteReserve    : Nat
  priceAt         : Fin 128 → Nat
  pricePos        : ∀ t : Fin 128, 0 < priceAt t
  priceStrictMono : ∀ t1 t2 : Fin 128, t1.val < t2.val → priceAt t1 < priceAt t2
  baseBacked      : askDepth ≤ baseReserve
  quoteBacked     : bidDepth * priceAt bidTick ≤ quoteReserve
  /-- Constant-product sell-side pricing law: selling up to `askDepth` at `≥ askTick` never
  drops `base * quote` below `baseReserve * quoteReserve`. -/
  xySellSpotOk    : quoteReserve ≤ priceAt askTick * (baseReserve - askDepth)
  /-- Constant-product buy-side pricing law: buying up to `bidDepth` at `≤ bidTick` never
  drops `base * quote` below `baseReserve * quoteReserve`. -/
  xyBuySpotOk     : priceAt bidTick * (baseReserve + bidDepth) ≤ quoteReserve
  noiseCap        : Nat

theorem AutopoieticCoverBand.priceMono (b : AutopoieticCoverBand) {t1 t2 : Fin 128}
    (h : t1.val ≤ t2.val) : b.priceAt t1 ≤ b.priceAt t2 := by
  by_cases heq : t1.val = t2.val
  · have : t1 = t2 := Fin.ext heq; subst this; exact Nat.le_refl _
  · exact Nat.le_of_lt (b.priceStrictMono t1 t2 (by omega))

/-- Deterministic passive `FlowStepSchedule` contributed by `AutopoieticCoverBand`. -/
def AutopoieticCoverBand.passiveSchedule (b : AutopoieticCoverBand) :
    PanZk.Pool.FlowCurve.FlowStepSchedule where
  buySteps  := fun t => if t = b.bidTick then b.bidDepth else 0
  sellSteps := fun t => if t = b.askTick then b.askDepth else 0

theorem AutopoieticCoverBand.buyDemand_passive (b : AutopoieticCoverBand) (t : Fin 128) :
    PanZk.Pool.FlowCurve.buyDemandByTick b.passiveSchedule t =
      if t.val ≤ b.bidTick.val then b.bidDepth else 0 := by
  unfold PanZk.Pool.FlowCurve.buyDemandByTick passiveSchedule
  dsimp only
  rw [suffixSumFrom_single b.bidTick b.bidDepth (128 - t.val) (by omega)]
  have hsub : 128 - (128 - t.val) = t.val := by omega
  rw [hsub]

theorem AutopoieticCoverBand.sellSupply_passive (b : AutopoieticCoverBand) (t : Fin 128) :
    PanZk.Pool.FlowCurve.sellSupplyByTick b.passiveSchedule t =
      if b.askTick.val ≤ t.val then b.askDepth else 0 :=
  prefixSumTo_single b.askTick b.askDepth t.val t.isLt

/-- Bounded randomized cover-noise share `(cBuy, cSell) ∈ [0, noiseCap]²` placed inside the
passive band (`cBuy` at `bidTick`, `cSell` at `askTick`) to mask residual trader volume against
`K - 1` volume-subtraction observers while never crossing the spread. -/
def AutopoieticCoverBand.noiseSchedule (b : AutopoieticCoverBand) (cBuy cSell : Nat) :
    PanZk.Pool.FlowCurve.FlowStepSchedule where
  buySteps  := fun t => if t = b.bidTick then cBuy else 0
  sellSteps := fun t => if t = b.askTick then cSell else 0

theorem AutopoieticCoverBand.buyDemand_noise (b : AutopoieticCoverBand) (cBuy cSell : Nat) (t : Fin 128) :
    PanZk.Pool.FlowCurve.buyDemandByTick (b.noiseSchedule cBuy cSell) t =
      if t.val ≤ b.bidTick.val then cBuy else 0 := by
  unfold PanZk.Pool.FlowCurve.buyDemandByTick noiseSchedule
  dsimp only
  rw [suffixSumFrom_single b.bidTick cBuy (128 - t.val) (by omega)]
  have hsub : 128 - (128 - t.val) = t.val := by omega
  rw [hsub]

theorem AutopoieticCoverBand.sellSupply_noise (b : AutopoieticCoverBand) (cBuy cSell : Nat) (t : Fin 128) :
    PanZk.Pool.FlowCurve.sellSupplyByTick (b.noiseSchedule cBuy cSell) t =
      if b.askTick.val ≤ t.val then cSell else 0 :=
  prefixSumTo_single b.askTick cSell t.val t.isLt

private theorem gap_eq_def (s : PanZk.Pool.FlowCurve.FlowStepSchedule) (i : Nat) :
    PanZk.Pool.FlowClearingSearch.gap s i =
      (PanZk.Pool.FlowKeeperSettle.demandPast s ⟨min i 127, by omega⟩ : Int) -
        PanZk.Pool.FlowCurve.sellSupplyByTick s ⟨min i 127, by omega⟩ := rfl

/-- **Instant 1-Batch (`< 2s`) Lone-Trader Execution & Tick Invariance (`autopoietic_lone_trader_instant_cross`):**
Even when `N = 1` lone human trader submits a single order without any human counterparty:
1. A lone buyer `(limitTick ≥ askTick, 0 < lots ≤ askDepth)` crosses **immediately in 1 batch**
   at `first = askTick` with positive matched volume `lots > 0` (100% filled!) for EVERY cover
   noise `(cBuy, cSell)`, and `clearedTick = askTick` leaks zero bits of `limitTick` or `lots`!
2. A lone seller `(limitTick ≤ bidTick, 0 < lots < bidDepth)` crosses **immediately in 1 batch**
   at `first = bidTick` with positive matched volume `lots > 0` (100% filled!) for EVERY cover
   noise `(cBuy, cSell)`, and `clearedTick = bidTick` leaks zero bits of `limitTick` or `lots`! -/
theorem autopoietic_lone_trader_instant_cross (b : AutopoieticCoverBand) (cBuy cSell : Nat) :
    (∀ (limitTick : Fin 128) (lots : Nat),
      b.askTick.val ≤ limitTick.val → 0 < lots → lots ≤ b.askDepth →
      let agg := PanZk.Pool.FlowCurve.sumSchedules
        [singleBuySchedule limitTick lots, b.passiveSchedule, b.noiseSchedule cBuy cSell]
      PanZk.Pool.FlowClearingSearch.first agg = b.askTick.val ∧
      min (PanZk.Pool.FlowCurve.buyDemandByTick agg b.askTick)
          (PanZk.Pool.FlowCurve.sellSupplyByTick agg b.askTick) = lots ∧
      0 < min (PanZk.Pool.FlowCurve.buyDemandByTick agg b.askTick)
              (PanZk.Pool.FlowCurve.sellSupplyByTick agg b.askTick)) ∧
    (∀ (limitTick : Fin 128) (lots : Nat),
      limitTick.val ≤ b.bidTick.val → 0 < lots → lots < b.bidDepth →
      let agg := PanZk.Pool.FlowCurve.sumSchedules
        [singleSellSchedule limitTick lots, b.passiveSchedule, b.noiseSchedule cBuy cSell]
      PanZk.Pool.FlowClearingSearch.first agg = b.bidTick.val ∧
      min (PanZk.Pool.FlowCurve.buyDemandByTick agg b.bidTick)
          (PanZk.Pool.FlowCurve.sellSupplyByTick agg b.bidTick) = lots ∧
      0 < min (PanZk.Pool.FlowCurve.buyDemandByTick agg b.bidTick)
              (PanZk.Pool.FlowCurve.sellSupplyByTick agg b.bidTick)) := by
  constructor
  · -- Lone buyer crossing passive ask band immediately at `b.askTick`
    intro limitTick lots hLim hPos hLe agg
    let os := [singleBuySchedule limitTick lots, b.passiveSchedule, b.noiseSchedule cBuy cSell]
    have hExact := PanZk.Pool.FlowCurve.prefix_sum_excess_demand_exact_and_monotone os
    have hD : ∀ t : Fin 128, PanZk.Pool.FlowCurve.buyDemandByTick agg t =
        (if t.val ≤ limitTick.val then lots else 0) +
        (if t.val ≤ b.bidTick.val then b.bidDepth else 0) +
        (if t.val ≤ b.bidTick.val then cBuy else 0) := by
      intro t
      have h1 := hExact.1 t
      simp only [os, agg, PanZk.Pool.FlowCurve.sumCurveAt, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, buyDemand_singleBuy,
        b.buyDemand_passive, b.buyDemand_noise] at h1 ⊢
      omega
    have hS : ∀ t : Fin 128, PanZk.Pool.FlowCurve.sellSupplyByTick agg t =
        (if b.askTick.val ≤ t.val then b.askDepth else 0) +
        (if b.askTick.val ≤ t.val then cSell else 0) := by
      intro t
      have h2 := hExact.2.1 t
      simp only [os, agg, PanZk.Pool.FlowCurve.sumCurveAt, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, sellSupply_singleBuy,
        b.sellSupply_passive, b.sellSupply_noise] at h2 ⊢
      exact h2
    have hFirst : PanZk.Pool.FlowClearingSearch.first agg = b.askTick.val := by
      apply first_eq_of_gap os b.askTick.val (by omega)
      · rw [gap_eq_def]
        have hMin : min b.askTick.val 127 = b.askTick.val := by omega
        have hSAt : PanZk.Pool.FlowCurve.sellSupplyByTick agg ⟨min b.askTick.val 127, by omega⟩ =
            b.askDepth + cSell := by
          rw [hS]; simp [hMin]
        rw [hSAt]
        unfold PanZk.Pool.FlowKeeperSettle.demandPast
        split
        · next hNext =>
          rw [hD]
          have hGtBid : ¬ (min b.askTick.val 127 + 1 ≤ b.bidTick.val) := by
            have := b.spreadPos; omega
          simp only [hGtBid, ↓reduceIte, Nat.add_zero]
          split <;> omega
        · omega
      · intro i hi
        rw [gap_eq_def]
        have hMin : min i 127 = i := by omega
        have hNext : min i 127 + 1 < 128 := by omega
        have hSAt : PanZk.Pool.FlowCurve.sellSupplyByTick agg ⟨min i 127, by omega⟩ = 0 := by
          rw [hS]; simp [hMin, show ¬ (b.askTick.val ≤ i) by omega]
        rw [hSAt]
        unfold PanZk.Pool.FlowKeeperSettle.demandPast
        rw [dite_eq_left hNext, hD]
        have hInLim : min i 127 + 1 ≤ limitTick.val := by omega
        simp only [hInLim, ↓reduceIte]
        omega
    have hDAt : PanZk.Pool.FlowCurve.buyDemandByTick agg b.askTick = lots := by
      rw [hD]
      have hNotBid : ¬ (b.askTick.val ≤ b.bidTick.val) := by have := b.spreadPos; omega
      simp [hLim, hNotBid]
    have hSAt : PanZk.Pool.FlowCurve.sellSupplyByTick agg b.askTick = b.askDepth + cSell := by
      rw [hS]; simp
    have hMatched : min (PanZk.Pool.FlowCurve.buyDemandByTick agg b.askTick)
        (PanZk.Pool.FlowCurve.sellSupplyByTick agg b.askTick) = lots := by
      rw [hDAt, hSAt]; omega
    exact ⟨hFirst, hMatched, by omega⟩
  · -- Lone seller crossing passive bid band immediately at `b.bidTick`
    intro limitTick lots hLim hPos hLt agg
    let os := [singleSellSchedule limitTick lots, b.passiveSchedule, b.noiseSchedule cBuy cSell]
    have hExact := PanZk.Pool.FlowCurve.prefix_sum_excess_demand_exact_and_monotone os
    have hD : ∀ t : Fin 128, PanZk.Pool.FlowCurve.buyDemandByTick agg t =
        (if t.val ≤ b.bidTick.val then b.bidDepth else 0) +
        (if t.val ≤ b.bidTick.val then cBuy else 0) := by
      intro t
      have h1 := hExact.1 t
      simp only [os, agg, PanZk.Pool.FlowCurve.sumCurveAt, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, buyDemand_singleSell,
        b.buyDemand_passive, b.buyDemand_noise] at h1 ⊢
      exact h1
    have hS : ∀ t : Fin 128, PanZk.Pool.FlowCurve.sellSupplyByTick agg t =
        (if limitTick.val ≤ t.val then lots else 0) +
        (if b.askTick.val ≤ t.val then b.askDepth else 0) +
        (if b.askTick.val ≤ t.val then cSell else 0) := by
      intro t
      have h2 := hExact.2.1 t
      simp only [os, agg, PanZk.Pool.FlowCurve.sumCurveAt, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, sellSupply_singleSell,
        b.sellSupply_passive, b.sellSupply_noise] at h2 ⊢
      omega
    have hFirst : PanZk.Pool.FlowClearingSearch.first agg = b.bidTick.val := by
      apply first_eq_of_gap os b.bidTick.val (by omega)
      · rw [gap_eq_def]
        have hMin : min b.bidTick.val 127 = b.bidTick.val := by omega
        have hSAt : PanZk.Pool.FlowCurve.sellSupplyByTick agg ⟨min b.bidTick.val 127, by omega⟩ =
            lots := by
          rw [hS]
          have hNotAsk : ¬ (b.askTick.val ≤ b.bidTick.val) := by
            have := b.spreadPos; omega
          simp [hMin, hLim, hNotAsk]
        rw [hSAt]
        unfold PanZk.Pool.FlowKeeperSettle.demandPast
        split
        · next hNext =>
          rw [hD]
          have hGtBid : ¬ (min b.bidTick.val 127 + 1 ≤ b.bidTick.val) := by omega
          simp only [hGtBid, ↓reduceIte, Nat.add_zero]
          omega
        · omega
      · intro i hi
        rw [gap_eq_def]
        have hMin : min i 127 = i := by omega
        have hNext : min i 127 + 1 < 128 := by omega
        have hNotAsk : ¬ (b.askTick.val ≤ i) := by have := b.spreadPos; omega
        have hSAt : PanZk.Pool.FlowCurve.sellSupplyByTick agg ⟨min i 127, by omega⟩ ≤ lots := by
          rw [hS]; simp only [hMin, hNotAsk, ↓reduceIte, Nat.add_zero]; split <;> omega
        unfold PanZk.Pool.FlowKeeperSettle.demandPast
        rw [dite_eq_left hNext, hD]
        have hInBid : min i 127 + 1 ≤ b.bidTick.val := by omega
        simp only [hInBid, ↓reduceIte]
        dsimp only [agg, os] at hSAt ⊢
        omega
    have hDAt : PanZk.Pool.FlowCurve.buyDemandByTick agg b.bidTick = b.bidDepth + cBuy := by
      rw [hD]; simp
    have hSAt : PanZk.Pool.FlowCurve.sellSupplyByTick agg b.bidTick = lots := by
      rw [hS]
      have hNotAsk : ¬ (b.askTick.val ≤ b.bidTick.val) := by have := b.spreadPos; omega
      simp [hLim, hNotAsk]
    have hMatched : min (PanZk.Pool.FlowCurve.buyDemandByTick agg b.bidTick)
        (PanZk.Pool.FlowCurve.sellSupplyByTick agg b.bidTick) = lots := by
      rw [hDAt, hSAt]; omega
    exact ⟨hFirst, hMatched, by omega⟩

/-- Per-trade side & tick pricing authorization law for the passive reserve:
`sellBase = true` requires `askTick ≤ t` and `Δ ≤ askDepth`;
`sellBase = false` requires `t ≤ bidTick` and `Δ ≤ bidDepth`. -/
def ReserveTradeAuthorized (b : AutopoieticCoverBand) (sellBase : Bool)
    (t : Fin 128) (Δ : Nat) : Prop :=
  if sellBase then b.askTick.val ≤ t.val ∧ Δ ≤ b.askDepth
  else t.val ≤ b.bidTick.val ∧ Δ ≤ b.bidDepth

/-- Only the reserve's own step schedule supplies depth. Cover noise and other
orders in the aggregate are not inventory. Off the band the schedule is zero,
so the implication needs a positive fill. -/
theorem passive_fill_authorized (b : AutopoieticCoverBand) (sellBase : Bool)
    (t : Fin 128) {Δ : Nat} (positive : 0 < Δ)
    (fill : Δ ≤ if sellBase then PanZk.Pool.FlowCurve.sellSupplyByTick b.passiveSchedule t
      else PanZk.Pool.FlowCurve.buyDemandByTick b.passiveSchedule t) :
    ReserveTradeAuthorized b sellBase t Δ := by
  cases sellBase <;>
    simp only [ReserveTradeAuthorized, Bool.false_eq_true, ↓reduceIte,
      b.sellSupply_passive, b.buyDemand_passive] at fill ⊢ <;>
    split at fill <;> omega

/-- **Exact Authorized Passive Reserve Conservation (`autopoietic_cover_conserves_reserves`):**
Conservation is paired with per-side tick authorization (`ReserveTradeAuthorized`):
- Authorized passive sell (`askTick ≤ t ∧ Δ ≤ askDepth`) yields `(baseReserve - Δ, quoteReserve + Δ * priceAt t)`
  with `b.priceAt b.askTick ≤ b.priceAt t`, exact per-asset conservation, and zero insolvency;
- Authorized passive buy (`t ≤ bidTick ∧ Δ ≤ bidDepth`) yields `(baseReserve + Δ, quoteReserve - Δ * priceAt t)`
  with `b.priceAt t ≤ b.priceAt b.bidTick`, exact per-asset conservation, and zero insolvency. -/
theorem autopoietic_cover_conserves_reserves (b : AutopoieticCoverBand) (t : Fin 128) (Δ : Nat) :
    (ReserveTradeAuthorized b true t Δ →
      let baseAfter := b.baseReserve - Δ
      let quoteAfter := b.quoteReserve + Δ * b.priceAt t
      b.priceAt b.askTick ≤ b.priceAt t ∧
      Δ ≤ b.baseReserve ∧
      baseAfter + Δ = b.baseReserve ∧
      b.quoteReserve + Δ * b.priceAt t = quoteAfter) ∧
    (ReserveTradeAuthorized b false t Δ →
      let baseAfter := b.baseReserve + Δ
      let quoteAfter := b.quoteReserve - Δ * b.priceAt t
      b.priceAt t ≤ b.priceAt b.bidTick ∧
      Δ * b.priceAt t ≤ b.quoteReserve ∧
      b.baseReserve + Δ = baseAfter ∧
      quoteAfter + Δ * b.priceAt t = b.quoteReserve) := by
  constructor
  · intro hAuth
    simp only [ReserveTradeAuthorized, ↓reduceIte] at hAuth
    have hBase : Δ ≤ b.baseReserve := Nat.le_trans hAuth.2 b.baseBacked
    exact ⟨b.priceMono hAuth.1, hBase, Nat.sub_add_cancel hBase, rfl⟩
  · intro hAuth
    simp only [ReserveTradeAuthorized, Bool.false_eq_true, ↓reduceIte] at hAuth
    have hPrice : b.priceAt t ≤ b.priceAt b.bidTick := b.priceMono hAuth.1
    have hCost : Δ * b.priceAt t ≤ b.quoteReserve :=
      Nat.le_trans (Nat.mul_le_mul hAuth.2 hPrice) b.quoteBacked
    exact ⟨hPrice, hCost, rfl, Nat.sub_add_cancel hCost⟩

/-- Reserve state pair `(base, quote)` for multi-step authorized passive settlement sequences. -/
structure ReserveBalances where
  base  : Nat
  quote : Nat
  deriving DecidableEq, Repr

/-- Single-step constant-product authorized passive reserve transition:
refuses zero-price ticks, solvency violations, and any off-market tick that would drop `base * quote`. -/
def authorizedXyStep (priceAt : Fin 128 → Nat) (cur : ReserveBalances)
    (sellBase : Bool) (t : Fin 128) (Δ : Nat) : Option ReserveBalances :=
  let p := priceAt t
  if sellBase then
    if 0 < p ∧ Δ ≤ cur.base ∧ cur.quote ≤ p * (cur.base - Δ) then
      some ⟨cur.base - Δ, cur.quote + Δ * p⟩
    else none
  else
    if 0 < p ∧ Δ * p ≤ cur.quote ∧ p * (cur.base + Δ) ≤ cur.quote then
      some ⟨cur.base + Δ, cur.quote - Δ * p⟩
    else none

/-- Execute an arbitrary adversarial sequence of proposed reserve fills, applying every authorized
fill and atomically refusing (leaving state unchanged) any unauthorized or hostile-tick fill. -/
def runAuthorizedReserveSeq (priceAt : Fin 128 → Nat) :
    ReserveBalances → List (Bool × Fin 128 × Nat) → ReserveBalances
  | cur, [] => cur
  | cur, (sellBase, t, Δ) :: rest =>
    let next := match authorizedXyStep priceAt cur sellBase t Δ with
      | some s => s
      | none   => cur
    runAuthorizedReserveSeq priceAt next rest

/-- **Single-step `authorizedXyStep` Conservation & `x * y` Monotonicity.** -/
theorem authorizedXyStep_conserves_and_xy_monotone (priceAt : Fin 128 → Nat)
    (cur next : ReserveBalances) (sellBase : Bool) (t : Fin 128) (Δ : Nat)
    (hStep : authorizedXyStep priceAt cur sellBase t Δ = some next) :
    cur.base * cur.quote ≤ next.base * next.quote ∧
    (if sellBase then
      0 < priceAt t ∧ next.base + Δ = cur.base ∧ next.quote = cur.quote + Δ * priceAt t
     else
      0 < priceAt t ∧ next.base = cur.base + Δ ∧ next.quote + Δ * priceAt t = cur.quote) := by
  unfold authorizedXyStep at hStep
  dsimp only at hStep
  cases sellBase with
  | true =>
    simp only [↓reduceIte] at hStep ⊢
    split at hStep
    · rename_i hCond
      cases hStep
      obtain ⟨hPos, hLe, hSpot⟩ := hCond
      refine ⟨?_, hPos, Nat.sub_add_cancel hLe, rfl⟩
      have hMulSpot : Δ * cur.quote ≤ (cur.base - Δ) * (Δ * priceAt t) := by
        have h1 := Nat.mul_le_mul_left Δ hSpot
        have hEq : Δ * (priceAt t * (cur.base - Δ)) = (cur.base - Δ) * (Δ * priceAt t) := by ac_rfl
        rwa [hEq] at h1
      have hDecomp : cur.base * cur.quote = (cur.base - Δ) * cur.quote + Δ * cur.quote := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hLe]
      rw [hDecomp, Nat.mul_add]
      exact Nat.add_le_add_left hMulSpot _
    · cases hStep
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
    split at hStep
    · rename_i hCond
      cases hStep
      obtain ⟨hPos, hCost, hSpot⟩ := hCond
      refine ⟨?_, hPos, rfl, Nat.sub_add_cancel hCost⟩
      have hMulSpot : cur.base * (Δ * priceAt t) ≤ Δ * (cur.quote - Δ * priceAt t) := by
        have h1 := Nat.mul_le_mul_left Δ hSpot
        have hLHS : Δ * (priceAt t * (cur.base + Δ)) =
            cur.base * (Δ * priceAt t) + Δ * (Δ * priceAt t) := by
          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
        rw [hLHS] at h1
        rw [Nat.mul_sub]
        omega
      have hDecomp : cur.base * cur.quote =
          cur.base * (cur.quote - Δ * priceAt t) + cur.base * (Δ * priceAt t) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hCost]
      rw [hDecomp, Nat.add_mul]
      exact Nat.add_le_add_left hMulSpot _
    · cases hStep

/-- **Arbitrary Adversarial Sequence `x * y` Invariant (`authorized_reserve_sequence_xy_monotone`):**
Across ANY arbitrary-length adversarial sequence of buy/sell/off-market/zero-price/overflow
proposals, `runAuthorizedReserveSeq` NEVER decreases `base * quote`! -/
theorem authorized_reserve_sequence_xy_monotone (priceAt : Fin 128 → Nat)
    (init : ReserveBalances) (ops : List (Bool × Fin 128 × Nat)) :
    init.base * init.quote ≤
      (runAuthorizedReserveSeq priceAt init ops).base *
      (runAuthorizedReserveSeq priceAt init ops).quote := by
  induction ops generalizing init with
  | nil => exact Nat.le_refl _
  | cons op rest ih =>
    rcases op with ⟨sellBase, t, Δ⟩
    simp only [runAuthorizedReserveSeq]
    cases hStep : authorizedXyStep priceAt init sellBase t Δ with
    | none => exact ih init
    | some next =>
      exact Nat.le_trans
        (authorizedXyStep_conserves_and_xy_monotone priceAt init next sellBase t Δ hStep).1
        (ih next)

/-- **Clearing-to-Settlement End-to-End Binding (`autopoietic_lone_buyer_clears_and_settles_authorized`):**
When an `N = 1` lone human buyer submits `(limitTick ≥ askTick, 0 < lots ≤ askDepth)` against
`AutopoieticCoverBand`, `FlowClearingSearch.first` clears at `b.askTick` with `matched = lots > 0`,
AND `authorizedXyStep` accepts the passive reserve fill at that exact clearing tick `b.askTick`,
conserving base/quote and preserving `base * quote`! -/
theorem autopoietic_lone_buyer_clears_and_settles_authorized
    (b : AutopoieticCoverBand) (cBuy cSell : Nat)
    (limitTick : Fin 128) (lots : Nat)
    (hLim : b.askTick.val ≤ limitTick.val) (hPos : 0 < lots) (hLe : lots ≤ b.askDepth) :
    let agg := PanZk.Pool.FlowCurve.sumSchedules
      [singleBuySchedule limitTick lots, b.passiveSchedule, b.noiseSchedule cBuy cSell]
    let cleared := b.askTick
    PanZk.Pool.FlowClearingSearch.first agg = cleared.val ∧
    min (PanZk.Pool.FlowCurve.buyDemandByTick agg cleared)
        (PanZk.Pool.FlowCurve.sellSupplyByTick agg cleared) = lots ∧
    ∃ after : ReserveBalances,
      authorizedXyStep b.priceAt ⟨b.baseReserve, b.quoteReserve⟩ true cleared lots = some after ∧
      after.base + lots = b.baseReserve ∧
      after.quote = b.quoteReserve + lots * b.priceAt cleared ∧
      b.baseReserve * b.quoteReserve ≤ after.base * after.quote := by
  intro agg cleared
  have hCross := (autopoietic_lone_trader_instant_cross b cBuy cSell).1 limitTick lots hLim hPos hLe
  have auth := passive_fill_authorized b true cleared hPos (by
    simpa [cleared, b.sellSupply_passive] using hLe)
  have hBase := ((autopoietic_cover_conserves_reserves b cleared lots).1 auth).2.1
  have hRem : b.baseReserve - b.askDepth ≤ b.baseReserve - lots := Nat.sub_le_sub_left hLe _
  have hSpot : b.quoteReserve ≤ b.priceAt cleared * (b.baseReserve - lots) :=
    Nat.le_trans b.xySellSpotOk (Nat.mul_le_mul_left _ hRem)
  have hStep : authorizedXyStep b.priceAt ⟨b.baseReserve, b.quoteReserve⟩ true cleared lots =
      some ⟨b.baseReserve - lots, b.quoteReserve + lots * b.priceAt cleared⟩ := by
    unfold authorizedXyStep
    dsimp only
    simp [b.pricePos cleared, hBase, hSpot]
  have hCons := authorizedXyStep_conserves_and_xy_monotone b.priceAt
    ⟨b.baseReserve, b.quoteReserve⟩ _ true cleared lots hStep
  exact ⟨hCross.1, hCross.2.1, _, hStep, hCons.2.2.1, hCons.2.2.2, hCons.1⟩

/-- **Constant-Product (`x * y`) Non-Decreasing Pricing Law (`autopoietic_cover_xy_nondecreasing`):**
Conservation alone is insufficient against hostile ticks; under `ReserveTradeAuthorized`, EVERY
authorized passive sell (`t ≥ askTick, Δ ≤ askDepth`) AND EVERY authorized passive buy
(`t ≤ bidTick, Δ ≤ bidDepth`) preserves `baseReserve * quoteReserve ≤ baseAfter * quoteAfter`,
blocking hostile-tick inventory drainage. -/
theorem autopoietic_cover_xy_nondecreasing (b : AutopoieticCoverBand) (sellBase : Bool)
    (t : Fin 128) (Δ : Nat) (hAuth : ReserveTradeAuthorized b sellBase t Δ) :
    match sellBase with
    | true =>
        Δ ≤ b.baseReserve ∧
        b.baseReserve * b.quoteReserve ≤ (b.baseReserve - Δ) * (b.quoteReserve + Δ * b.priceAt t)
    | false =>
        Δ * b.priceAt t ≤ b.quoteReserve ∧
        b.baseReserve * b.quoteReserve ≤ (b.baseReserve + Δ) * (b.quoteReserve - Δ * b.priceAt t) := by
  cases sellBase with
  | true =>
    simp only [ReserveTradeAuthorized, ↓reduceIte] at hAuth
    obtain ⟨hTick, hDepth⟩ := hAuth
    have hBase : Δ ≤ b.baseReserve := Nat.le_trans hDepth b.baseBacked
    refine ⟨hBase, ?_⟩
    have hPrice : b.priceAt b.askTick ≤ b.priceAt t := b.priceMono hTick
    have hRem : b.baseReserve - b.askDepth ≤ b.baseReserve - Δ := Nat.sub_le_sub_left hDepth _
    have hSpot : b.quoteReserve ≤ b.priceAt t * (b.baseReserve - Δ) :=
      Nat.le_trans b.xySellSpotOk (Nat.mul_le_mul hPrice hRem)
    have hMulSpot : Δ * b.quoteReserve ≤ (b.baseReserve - Δ) * (Δ * b.priceAt t) := by
      have h1 := Nat.mul_le_mul_left Δ hSpot
      have hEq : Δ * (b.priceAt t * (b.baseReserve - Δ)) = (b.baseReserve - Δ) * (Δ * b.priceAt t) := by
        ac_rfl
      rwa [hEq] at h1
    have hDecomp : b.baseReserve * b.quoteReserve =
        (b.baseReserve - Δ) * b.quoteReserve + Δ * b.quoteReserve := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hBase]
    rw [hDecomp, Nat.mul_add]
    exact Nat.add_le_add_left hMulSpot _
  | false =>
    simp only [ReserveTradeAuthorized, Bool.false_eq_true, ↓reduceIte] at hAuth
    obtain ⟨hTick, hDepth⟩ := hAuth
    have hPrice : b.priceAt t ≤ b.priceAt b.bidTick := b.priceMono hTick
    have hCost : Δ * b.priceAt t ≤ b.quoteReserve :=
      Nat.le_trans (Nat.mul_le_mul hDepth hPrice) b.quoteBacked
    refine ⟨hCost, ?_⟩
    have hAddLe : b.baseReserve + Δ ≤ b.baseReserve + b.bidDepth := Nat.add_le_add_left hDepth _
    have hSpot : b.priceAt t * (b.baseReserve + Δ) ≤ b.quoteReserve :=
      Nat.le_trans (Nat.mul_le_mul hPrice hAddLe) b.xyBuySpotOk
    have hMulSpot : b.baseReserve * (Δ * b.priceAt t) ≤ Δ * (b.quoteReserve - Δ * b.priceAt t) := by
      have h1 := Nat.mul_le_mul_left Δ hSpot
      have hLHS : Δ * (b.priceAt t * (b.baseReserve + Δ)) =
          b.baseReserve * (Δ * b.priceAt t) + Δ * (Δ * b.priceAt t) := by
        rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      rw [hLHS] at h1
      rw [Nat.mul_sub]
      omega
    have hDecomp : b.baseReserve * b.quoteReserve =
        b.baseReserve * (b.quoteReserve - Δ * b.priceAt t) + b.baseReserve * (Δ * b.priceAt t) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hCost]
    rw [hDecomp, Nat.add_mul]
    exact Nat.add_le_add_left hMulSpot _

/-- **Strict Round-Trip Non-Extraction (`autopoietic_cover_round_trip_no_drain`):**
Any authorized passive sell of `Δ > 0` lots at `tSell ≥ askTick` paired with an authorized
passive buy of `Δ` lots at `tBuy ≤ bidTick` leaves net base unchanged and strictly increases the
reserve's quote balance by at least `Δ * (priceAt askTick - priceAt bidTick) > 0`. -/
theorem autopoietic_cover_round_trip_no_drain (b : AutopoieticCoverBand)
    (tSell tBuy : Fin 128) (Δ : Nat) (hPos : 0 < Δ)
    (hSell : ReserveTradeAuthorized b true tSell Δ)
    (hBuy : ReserveTradeAuthorized b false tBuy Δ) :
    Δ * b.priceAt tBuy < Δ * b.priceAt tSell ∧
    b.quoteReserve < b.quoteReserve + Δ * b.priceAt tSell - Δ * b.priceAt tBuy := by
  simp only [ReserveTradeAuthorized, ↓reduceIte, Bool.false_eq_true] at hSell hBuy
  have hSp : b.priceAt b.bidTick < b.priceAt b.askTick := b.priceStrictMono _ _ b.spreadPos
  have hLt : b.priceAt tBuy < b.priceAt tSell :=
    Nat.lt_of_le_of_lt (b.priceMono hBuy.1) (Nat.lt_of_lt_of_le hSp (b.priceMono hSell.1))
  have hMul : Δ * b.priceAt tBuy < Δ * b.priceAt tSell := Nat.mul_lt_mul_of_pos_left hLt hPos
  exact ⟨hMul, by omega⟩

/-- Equal positive fills against the two posted schedules earn the spread.
The two depth tests are independent of the aggregate's cover noise. -/
theorem passive_round_trip (b : AutopoieticCoverBand) (sell buy : Fin 128) (Δ : Nat)
    (pos : 0 < Δ)
    (supply : Δ ≤ PanZk.Pool.FlowCurve.sellSupplyByTick b.passiveSchedule sell)
    (demand : Δ ≤ PanZk.Pool.FlowCurve.buyDemandByTick b.passiveSchedule buy) :
    Δ * b.priceAt buy < Δ * b.priceAt sell ∧
    b.quoteReserve < b.quoteReserve + Δ * b.priceAt sell - Δ * b.priceAt buy :=
  autopoietic_cover_round_trip_no_drain b sell buy Δ pos
    (passive_fill_authorized b true sell pos supply)
    (passive_fill_authorized b false buy pos demand)

/-- Clamped price-only dark-batch clearing handler with `AutopoieticCoverBand` passive reserve
curve and uniform bounded cover-noise shares `(cBuy, cSell) ← Fin (b.noiseCap + 1)²`.
Emits ONLY the public clearing tick `Fin 128` computed by `FlowClearingSearch.first` on
`FlowCurve.sumSchedules (orders ++ [b.passiveSchedule, b.noiseSchedule cBuy cSell])`. -/
def autopoieticClearingHandler (b : AutopoieticCoverBand)
    (orders : List PanZk.Pool.FlowCurve.FlowStepSchedule) :
    OracleHandler Nat (fun _ => Fin 128) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _batch =>
    let M := b.noiseCap + 1
    have hM : 0 < M := Nat.succ_pos b.noiseCap
    { card    := M * M
      cardPos := Nat.mul_pos hM hM
      sample  := fun idx =>
        let cBuy := idx.val / M
        let cSell := idx.val % M
        let agg := PanZk.Pool.FlowCurve.sumSchedules
          (orders ++ [b.passiveSchedule, b.noiseSchedule cBuy cSell])
        let t := PanZk.Pool.FlowClearingSearch.first agg
        ((), ⟨min t 127, by omega⟩) }

/-- Layer (4) Emulation Theorem: any two secret dark-batch order lists (including `N = 1` lone
traders of distinct sizes and limits inside `b`!) that clear at the same public `clearedTick`
across bounded cover shares produce identically distributed `clearedTick` outputs (`TV = 0`)
under cone `[.rlweRankGe2, .shamirGfQ1]`. -/
theorem autopoietic_clearing_emulates_zero
    (b : AutopoieticCoverBand)
    (orders0 orders1 : List PanZk.Pool.FlowCurve.FlowStepSchedule)
    (clearedTick : Fin 128)
    (hClr0 : ∀ cBuy cSell, cBuy ≤ b.noiseCap → cSell ≤ b.noiseCap →
      PanZk.Pool.FlowClearingSearch.first
        (PanZk.Pool.FlowCurve.sumSchedules
          (orders0 ++ [b.passiveSchedule, b.noiseSchedule cBuy cSell])) = clearedTick.val)
    (hClr1 : ∀ cBuy cSell, cBuy ≤ b.noiseCap → cSell ≤ b.noiseCap →
      PanZk.Pool.FlowClearingSearch.first
        (PanZk.Pool.FlowCurve.sumSchedules
          (orders1 ++ [b.passiveSchedule, b.noiseSchedule cBuy cSell])) = clearedTick.val)
    (deprecated : List CryptoPrimitiveTag) (qMax : Nat)
    (hCone : ConeActive deprecated [.rlweRankGe2, .shamirGfQ1]) :
    OracleEmulates deprecated qMax
      (autopoieticClearingHandler b orders0) (autopoieticClearingHandler b orders1)
      (OracleSim.id _ _) QProb.zero [.rlweRankGe2, .shamirGfQ1] := by
  refine oracleEmulates_of_stateless_bijection deprecated [.rlweRankGe2, .shamirGfQ1] qMax hCone
    _ _ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro _ _ _
  refine ⟨rfl, id, id, fun _ => rfl, fun _ => rfl, fun idx => ?_⟩
  let M := b.noiseCap + 1
  have hM : 0 < M := Nat.succ_pos b.noiseCap
  have hBuyLe : idx.val / M ≤ b.noiseCap := by
    have hLt : idx.val / M < M := (Nat.div_lt_iff_lt_mul hM).mpr idx.isLt
    omega
  have hSellLe : idx.val % M ≤ b.noiseCap := by
    have hLt : idx.val % M < M := Nat.mod_lt idx.val hM
    omega
  dsimp only [autopoieticClearingHandler, id]
  have h0 := hClr0 (idx.val / M) (idx.val % M) hBuyLe hSellLe
  have h1 := hClr1 (idx.val / M) (idx.val % M) hBuyLe hSellLe
  apply Fin.ext
  exact congrArg (fun t : Nat => min t 127) (h1.trans h0.symm)

/-- **Multi-Layer Composable Ledger Privacy Frame (`composable_ledger_privacy_frame`):**
Composes ALL FOUR privacy layers via `oracleEmulates_bunched_frame` + `oracleEmulates_trans`:
1. `UniformShippedBridge` (`ZKU1` coin-check ZK, `TV = 0`, cone `[.volePrg]`),
2. `AnchorPolicy` quantized uniform dyadic anchor-age sampling in the 256-anchor ring (`TV = 0`),
3. `FeeTierPolicy` constant-size fee-tier quantized actions & unlinkable nullifier oracle
   (`TV = 0`, cone `[.sha3Qrom]`), and
4. `AutopoieticCoverBand` passive reserve curve + bounded noise share inside clamped price-only
   clearing (`TV = 0`, cone `[.rlweRankGe2, .shamirGfQ1]`).

Across any multi-block adaptive adversary `Adv` within total query budget `qMax` interacting with
all four subsystems simultaneously `(zku1Proof, anchors, (nullifiers, feeBucket, fixedLen), clearedTick)`,
two completely different secret worlds (different valid ZKU1 witnesses, different wallet sync lags
& note ages, different private spend amounts/memos, and different secret `N = 1` or `N ≥ 1` dark
orders clearing at the same public `clearedTick`) have **exact `0` total-variation distance**
under the composed assumption cone `[.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1]`. -/
theorem composable_ledger_privacy_frame
    {KW Shape PubIo Witness Coins LaterOut : Type} {tapeSize : Nat}
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan)
      tapeSize)
    (hTapePos : 0 < tapeSize)
    (stmt : Dsig.Crypto.UniformZkWholeProofHvzk.PublicStatement Shape PubIo)
    (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1)
    (ancPol : AnchorPolicy) (wt0 wt1 : WalletTimingSecret)
    (hc0 : ancPol.covers wt0) (hc1 : ancPol.covers wt1)
    (feePol : FeeTierPolicy) (act0 act1 : SecretSpendAction feePol)
    (hTier : act0.feeBucket = act1.feeBucket)
    (band : AutopoieticCoverBand)
    (orders0 orders1 : List PanZk.Pool.FlowCurve.FlowStepSchedule)
    (clearedTick : Fin 128)
    (hClr0 : ∀ cBuy cSell, cBuy ≤ band.noiseCap → cSell ≤ band.noiseCap →
      PanZk.Pool.FlowClearingSearch.first
        (PanZk.Pool.FlowCurve.sumSchedules
          (orders0 ++ [band.passiveSchedule, band.noiseSchedule cBuy cSell])) = clearedTick.val)
    (hClr1 : ∀ cBuy cSell, cBuy ≤ band.noiseCap → cSell ≤ band.noiseCap →
      PanZk.Pool.FlowClearingSearch.first
        (PanZk.Pool.FlowCurve.sumSchedules
          (orders1 ++ [band.passiveSchedule, band.noiseSchedule cBuy cSell])) = clearedTick.val)
    (deprecated : List CryptoPrimitiveTag) (qMax : Nat)
    (hCone : ConeActive deprecated [.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1]) :
    let H1_0 := zku1ProofHandler ctx codec hTapePos coins w0 w1
    let H1_1 := zku1ProofHandler ctx codec hTapePos coins w1 w0
    let H2_0 := anchorBucketHandler ancPol wt0
    let H2_1 := anchorBucketHandler ancPol wt1
    let H3_0 := feeNullifierHandler feePol act0
    let H3_1 := feeNullifierHandler feePol act1
    let H4_0 := autopoieticClearingHandler band orders0
    let H4_1 := autopoieticClearingHandler band orders1
    let H_world0 := parHandler H1_0 (parHandler H2_0 (parHandler H3_0 H4_0))
    let H_world1 := parHandler H1_1 (parHandler H2_1 (parHandler H3_1 H4_1))
    OracleEmulates deprecated qMax H_world0 H_world1 (OracleSim.id _ _) QProb.zero
      [.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1] := by
  intro H1_0 H1_1 H2_0 H2_1 H3_0 H3_1 H4_0 H4_1 H_world0 H_world1
  have hC1 : ConeActive deprecated [.volePrg] := fun t ht => by
    cases List.mem_cons.mp ht with
    | inl h => subst h; exact hCone .volePrg (by decide)
    | inr h => cases h
  have hC3 : ConeActive deprecated [.sha3Qrom] := fun t ht => by
    cases List.mem_cons.mp ht with
    | inl h => subst h; exact hCone .sha3Qrom (by decide)
    | inr h => cases h
  have hC4 : ConeActive deprecated [.rlweRankGe2, .shamirGfQ1] := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | h2
    · exact hCone .rlweRankGe2 (by decide)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hCone .shamirGfQ1 (by decide)
      · cases h3
  have e1 := zku1_layer_emulates_zero ctx codec hTapePos stmt coins w0 w1 hw0 hw1 deprecated qMax hC1
  have e2 := anchor_bucket_emulates_zero ancPol wt0 wt1 hc0 hc1 deprecated qMax
  have e3 := fee_nullifier_emulates_zero feePol act0 act1 hTier deprecated qMax hC3
  have e4 := autopoietic_clearing_emulates_zero band orders0 orders1 clearedTick hClr0 hClr1 deprecated qMax hC4
  let M := band.noiseCap + 1
  have hM2 : 0 < M * M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have e34 := oracleEmulates_par_id
    feePol.nfSpaceCard feePol.nfPos (fun _ _ => Nat.dvd_refl _)
    (M * M) hM2 (fun _ _ => Nat.dvd_refl _)
    e3 e4
  have hP34 : 0 < feePol.nfSpaceCard * (M * M) := Nat.mul_pos feePol.nfPos hM2
  have hDvd34 : ∀ st op, ((parHandler H3_0 H4_0).handle st op).card ∣ feePol.nfSpaceCard * (M * M) := by
    rintro ⟨_, _⟩ (op3 | op4)
    · exact Nat.dvd_mul_right feePol.nfSpaceCard (M * M)
    · exact Nat.dvd_mul_left (M * M) feePol.nfSpaceCard
  have e234 := oracleEmulates_par_id
    ancPol.width ancPol.width_pos (fun _ _ => Nat.dvd_refl _)
    (feePol.nfSpaceCard * (M * M)) hP34 hDvd34
    e2 e34
  have hP234 : 0 < ancPol.width * (feePol.nfSpaceCard * (M * M)) := Nat.mul_pos ancPol.width_pos hP34
  have hDvd234 : ∀ st op,
      ((parHandler H2_0 (parHandler H3_0 H4_0)).handle st op).card ∣
        ancPol.width * (feePol.nfSpaceCard * (M * M)) := by
    rintro ⟨_, _, _⟩ (op2 | op34)
    · exact Nat.dvd_mul_right ancPol.width _
    · cases op34 with
      | inl _ => exact Nat.dvd_trans (Nat.dvd_mul_right feePol.nfSpaceCard (M * M)) (Nat.dvd_mul_left _ _)
      | inr _ => exact Nat.dvd_trans (Nat.dvd_mul_left (M * M) feePol.nfSpaceCard) (Nat.dvd_mul_left _ _)
  have e1234 := oracleEmulates_par_id
    tapeSize hTapePos (fun _ _ => Nat.dvd_refl _)
    (ancPol.width * (feePol.nfSpaceCard * (M * M))) hP234 hDvd234
    e1 e234
  refine ⟨hCone, fun Adv hB => ?_⟩
  have hRaw := e1234.2 Adv hB
  exact hRaw

/-- Direct corollary for an `N = 1` lone human buyer inside `AutopoieticCoverBand`:
two completely distinct lone buyers (`limitTick0, lots0` vs `limitTick1, lots1`, both crossing
the passive ask band) are indistinguishable across all four ledger layers (`TV = 0`), while BOTH
fill 100% immediately in 1 single batch! -/
theorem composable_lone_buyer_instant_fill_and_zero_tv
    {KW Shape PubIo Witness Coins LaterOut : Type} {tapeSize : Nat}
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan)
      tapeSize)
    (hTapePos : 0 < tapeSize)
    (stmt : Dsig.Crypto.UniformZkWholeProofHvzk.PublicStatement Shape PubIo)
    (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1)
    (ancPol : AnchorPolicy) (wt0 wt1 : WalletTimingSecret)
    (hc0 : ancPol.covers wt0) (hc1 : ancPol.covers wt1)
    (feePol : FeeTierPolicy) (act0 act1 : SecretSpendAction feePol)
    (hTier : act0.feeBucket = act1.feeBucket)
    (band : AutopoieticCoverBand)
    (lim0 lim1 : Fin 128) (lots0 lots1 : Nat)
    (hL0 : band.askTick.val ≤ lim0.val) (hP0 : 0 < lots0) (hA0 : lots0 ≤ band.askDepth)
    (hL1 : band.askTick.val ≤ lim1.val) (hP1 : 0 < lots1) (hA1 : lots1 ≤ band.askDepth)
    (deprecated : List CryptoPrimitiveTag) (qMax : Nat)
    (hCone : ConeActive deprecated [.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1]) :
    OracleEmulates deprecated qMax
      (parHandler (zku1ProofHandler ctx codec hTapePos coins w0 w1)
        (parHandler (anchorBucketHandler ancPol wt0)
          (parHandler (feeNullifierHandler feePol act0)
            (autopoieticClearingHandler band [singleBuySchedule lim0 lots0]))))
      (parHandler (zku1ProofHandler ctx codec hTapePos coins w1 w0)
        (parHandler (anchorBucketHandler ancPol wt1)
          (parHandler (feeNullifierHandler feePol act1)
            (autopoieticClearingHandler band [singleBuySchedule lim1 lots1]))))
      (OracleSim.id _ _) QProb.zero [.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1] :=
  composable_ledger_privacy_frame ctx codec hTapePos stmt coins w0 w1 hw0 hw1
    ancPol wt0 wt1 hc0 hc1 feePol act0 act1 hTier band
    [singleBuySchedule lim0 lots0] [singleBuySchedule lim1 lots1] band.askTick
    (fun cBuy cSell _ _ => (autopoietic_lone_trader_instant_cross band cBuy cSell).1 lim0 lots0 hL0 hP0 hA0 |>.1)
    (fun cBuy cSell _ _ => (autopoietic_lone_trader_instant_cross band cBuy cSell).1 lim1 lots1 hL1 hP1 hA1 |>.1)
    deprecated qMax hCone

/-! ## 5. Concrete Inhabited Witnesses & `#tooth` Adversarial Controls -/

namespace Examples

def sampleFloorDg : PanZk.Zkvm.SolanaSquared.Book.Dg :=
  ⟨0x1111222233334444#64, 0x5555666677778888#64, 0x9999aaaabbbbcccc#64, 0xddddeeeeffff0001#64⟩

def legacyDescDg : PanZk.Zkvm.SolanaSquared.Book.Dg :=
  ⟨0x0000000000000100#64, 0#64, 0#64, 0#64⟩

def hardenedDescDg : PanZk.Zkvm.SolanaSquared.Book.Dg :=
  ⟨0x0000000000000101#64, 0#64, 0#64, 0#64⟩

def sampleVenueDg : PanZk.Zkvm.SolanaSquared.Book.Dg := ⟨0x76#64, 1#64, 2#64, 3#64⟩

def sampleSelfDg : PanZk.Zkvm.SolanaSquared.Book.Dg := ⟨0x73#64, 1#64, 2#64, 3#64⟩

def legacyWideDg : PanZk.Zkvm.SolanaSquared.Book.Dg :=
  ⟨0x0000000000000200#64, 0#64, 0#64, 0#64⟩

def hardenedWideDg : PanZk.Zkvm.SolanaSquared.Book.Dg :=
  ⟨0x0000000000000201#64, 0#64, 0#64, 0#64⟩

def sampleKeyDg : PanZk.Zkvm.SolanaSquared.Book.Dg :=
  ⟨0x0123456789abcdef#64, 0x1032547698badcfe#64, 0x2143658709badcfe#64, 0x3254769810cbedf0#64⟩

def sampleUpgradedCode : PanZk.ZkLean.UpgradeFloor.Code :=
  .mk .spendOne .close .spendBatch .refuse

def sampleFloorCode : PanZk.ZkLean.UpgradeFloor.Code :=
  .mk .spendOne .close .spendIter .refuse

def sampleDeadCode : PanZk.ZkLean.UpgradeFloor.Code :=
  .mk .refuse .refuse .refuse .refuse

def legacyPool5Vk : AgilePoolVk where
  vkId        := 1#64
  epoch       := 10
  pool5Desc   := legacyDescDg
  wideDesc    := legacyWideDg
  venue       := sampleVenueDg
  selfDesc    := sampleSelfDg
  assetScope  := 42#64
  key         := sampleKeyDg
  floorDigest := sampleFloorDg
  upgradeCode := sampleFloorCode
  cone        := [.sha3Qrom, .rank1SmoothRingSis]

def migratedPool5Vk : AgilePoolVk where
  vkId        := 2#64
  epoch       := 11
  pool5Desc   := hardenedDescDg
  wideDesc    := hardenedWideDg
  venue       := sampleVenueDg
  selfDesc    := sampleSelfDg
  assetScope  := 42#64
  key         := sampleKeyDg
  floorDigest := sampleFloorDg
  upgradeCode := sampleUpgradedCode
  cone        := [.sha3Qrom, .moduleSisKappaGe2, .volePrg]

def initialPoolState : UnifiedPool5State where
  poolScope   := [30#64, 31#64, 32#64, 33#64]
  noteTree    := []
  anchors     := []
  nullifiers  := []
  activeVks   := [legacyPool5Vk]
  assetScope  := 42#64
  floorDigest := sampleFloorDg
  policies    := []
  curEpoch    := 10
  publicExits := 0

/-- Concrete inhabited witness discharging every hypothesis of `agile_pool5_upgrade_preserves_anonymity_set`
with a 5-epoch grace window retiring `.rank1SmoothRingSis` while migrating to `UpgradeFloor.floor_upgraded`. -/
theorem pool5_grace_migration_witness :
    let st' := migratePool5Vk initialPoolState migratedPool5Vk .rank1SmoothRingSis 5
    st'.noteTree = initialPoolState.noteTree ∧
    st'.publicExits = 0 ∧
    vkValidAt st'.policies 12 legacyPool5Vk = true ∧
    vkValidAt st'.policies 15 legacyPool5Vk = false ∧
    vkValidAt st'.policies 15 migratedPool5Vk = true := by
  have hMig : ValidPool5Migration initialPoolState legacyPool5Vk migratedPool5Vk .rank1SmoothRingSis 5 :=
    { oldRegistered     := .head _
      oldMatchesScope   := ⟨rfl, rfl⟩
      epochAdvances     := by decide
      sameAssetScope    := rfl
      sameFloorDigest   := rfl
      floorAdmitted     := PanZk.ZkLean.UpgradeFloor.floor_upgraded
      purgedCompromised := by decide
      newValidAfterGrace := fun _ _ h => by cases h }
  obtain ⟨hTree, _, _, _, hExits, _, _, _, _, _, _, _, hGrace, hRet, hAdm, _⟩ :=
    agile_pool5_upgrade_preserves_anonymity_set
      initialPoolState legacyPool5Vk migratedPool5Vk .rank1SmoothRingSis 5 hMig (by decide)
  exact ⟨hTree, hExits, hGrace 12 (by decide) (by decide), hRet, hAdm⟩

private theorem vals_eq_singleton_of_card_one {α : Type} (d : SampleDist α) (x : α)
    (hCard : d.card = 1) (hVal : ∀ i, d.sample i = x) : d.vals = [x] := by
  cases d with
  | mk card cardPos sample =>
    dsimp only at hCard hVal
    subst hCard
    simp [SampleDist.vals, finRange, hVal]

/-- Fast closed-form evaluation of any 1-query adversary on a deterministic `pureDist` handler
(avoids unfolding `Nat.gcd` via `rfl`). -/
private theorem evalDist_pure_query1 {I : Type} {O : I → Type} {α : Type}
    (f : (op : I) → O op) (op : I) (g : O op → α) :
    let H : OracleHandler I O :=
      { State := Unit, initDist := pureDist (), handle := fun _ q => pureDist ((), f q) }
    (H.evalDist (.query op (fun r => .pure (g r)))).card = 1 ∧
    (H.evalDist (.query op (fun r => .pure (g r)))).vals = [g (f op)] := by
  intro H
  have hPerPure : ∀ {X Y : Type} (a : X) (k : X → SampleDist Y), (k a).card = 1 →
      distPeriod (pureDist a) k = 1 := by
    intro X Y a k hk
    unfold distPeriod
    change Nat.lcm (k a).card 1 = 1
    rw [hk]
    exact Nat.lcm_one_right 1
  have hInnerCard : (H.evalFrom () (.query op (fun r => .pure (g r)))).card = 1 := by
    change 1 * distPeriod (pureDist ((), f op)) (fun p => pureDist (p.1, g p.2)) = 1
    rw [hPerPure _ _ rfl]
  have hCard : (H.evalDist (.query op (fun r => .pure (g r)))).card = 1 := by
    change 1 * distPeriod (pureDist ()) (fun st => H.evalFrom st (.query op (fun r => .pure (g r)))) = 1
    rw [Nat.one_mul]
    exact hPerPure () (fun st => H.evalFrom st (.query op (fun r => .pure (g r)))) hInnerCard
  refine ⟨hCard, vals_eq_singleton_of_card_one _ (g (f op)) hCard (fun _ => rfl)⟩

/-- Concrete 1-query distinguisher against deterministic latest-anchor selection:
queries anchor index at block `100` and outputs `true` iff the returned anchor age is `0`. -/
def latestAnchorTimingAdv : OracleComp Nat (fun _ => Fin anchorRingSize) Bool :=
  .query 100 fun anc => .pure (anc.val == 0)

def dyadicAnchorPolicy16 : AnchorPolicy where
  minAge     := 8
  bucketLog2 := 4
  logPos     := by decide
  fitsRing   := by decide

/-- **`#tooth` Control 1 — Deterministic Latest-Anchor Leaks Wallet Timing (`TV = 1 > 0`):**
Comparing two wallets with sync lags `0` vs `3` (both synced within `8` blocks, note age `40`):
- Under deterministic `latestAnchorHandler`, `latestAnchorTimingAdv` (1 query!) achieves
  strictly positive total-variation distance (`TV = 1 > 0`), refuting `0`-TV emulation;
- Under quantized uniform `dyadicAnchorPolicy16` (`[8, 24)` in the 256-anchor ring), the exact
  same two wallets achieve exact `TV = 0`! -/
#tooth tooth_latest_anchor_leaks_wallet_timing :
    let w0 : WalletTimingSecret := ⟨0, 40⟩
    let w1 : WalletTimingSecret := ⟨3, 40⟩
    WithinTotalQueries 1 latestAnchorTimingAdv ∧
    0 < (SampleDist.tv
      ((latestAnchorHandler w0).evalDist latestAnchorTimingAdv)
      ((latestAnchorHandler w1).evalDist latestAnchorTimingAdv)).num ∧
    ¬ OracleEmulates [] 1 (latestAnchorHandler w0) (latestAnchorHandler w1)
        (OracleSim.id _ _) QProb.zero [] ∧
    (SampleDist.tv
      ((anchorBucketHandler dyadicAnchorPolicy16 w0).evalDist latestAnchorTimingAdv)
      ((anchorBucketHandler dyadicAnchorPolicy16 w1).evalDist latestAnchorTimingAdv)).num = 0 := by
  intro w0 w1
  have hW : WithinTotalQueries 1 latestAnchorTimingAdv :=
    .query 100 _ (fun _ => .pure 0 _)
  have hTvPos : 0 < (SampleDist.tv
      ((latestAnchorHandler w0).evalDist latestAnchorTimingAdv)
      ((latestAnchorHandler w1).evalDist latestAnchorTimingAdv)).num := by
    have hE0 := evalDist_pure_query1
      (fun _ : Nat => (⟨min w0.syncLag (anchorRingSize - 1), by unfold anchorRingSize; omega⟩ : Fin anchorRingSize))
      100 (fun anc => anc.val == 0)
    have hE1 := evalDist_pure_query1
      (fun _ : Nat => (⟨min w1.syncLag (anchorRingSize - 1), by unfold anchorRingSize; omega⟩ : Fin anchorRingSize))
      100 (fun anc => anc.val == 0)
    unfold SampleDist.tv latestAnchorHandler latestAnchorTimingAdv
    dsimp only
    rw [hE0.1, hE0.2, hE1.1, hE1.2]
    decide
  have hNotEmul : ¬ OracleEmulates [] 1 (latestAnchorHandler w0) (latestAnchorHandler w1)
      (OracleSim.id _ _) QProb.zero [] := by
    intro hEmul
    have hLe := hEmul.2 latestAnchorTimingAdv hW
    have hLeRaw := sampleDist_tv_le_of_zero_right (wrap_id_evalDist_tv_zero _ _) hLe
    unfold QProb.le QProb.zero at hLeRaw
    simp only [Nat.zero_mul, Nat.mul_one, Nat.le_zero] at hLeRaw
    omega
  have hGoodZero : (SampleDist.tv
      ((anchorBucketHandler dyadicAnchorPolicy16 w0).evalDist latestAnchorTimingAdv)
      ((anchorBucketHandler dyadicAnchorPolicy16 w1).evalDist latestAnchorTimingAdv)).num = 0 := by
    have hE := anchor_bucket_emulates_zero dyadicAnchorPolicy16 w0 w1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ [] 1
    have hLe := sampleDist_tv_le_of_zero_right (wrap_id_evalDist_tv_zero _ _) (hE.2 latestAnchorTimingAdv hW)
    unfold QProb.le QProb.zero at hLe
    simp only [Nat.zero_mul, Nat.mul_one, Nat.le_zero] at hLe
    exact hLe
  exact ⟨hW, hTvPos, hNotEmul, hGoodZero⟩

/-- Zero-cover clearing handler (no `AutopoieticCoverBand`, `R_buy = R_sell = 0`): runs
`FlowClearingSearch.first` directly on the lone human order list alone. -/
def zeroCoverClearingHandler (orders : List PanZk.Pool.FlowCurve.FlowStepSchedule) :
    OracleHandler Nat (fun _ => Fin 128) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _batch =>
    let t := PanZk.Pool.FlowClearingSearch.first (PanZk.Pool.FlowCurve.sumSchedules orders)
    pureDist ((), ⟨min t 127, by omega⟩)

/-- Explicit 1-query distinguisher against zero-cover `N = 1` clearing: queries `clearedTick`
and outputs `true` iff `clearedTick == 60`. -/
def zeroCoverTickAdv : OracleComp Nat (fun _ => Fin 128) Bool :=
  .query 1 fun t => .pure (t.val == 60)

def sampleCoverBand : AutopoieticCoverBand where
  bidTick         := ⟨58, by decide⟩
  askTick         := ⟨60, by decide⟩
  spreadPos       := by decide
  bidDepth        := 15
  askDepth        := 15
  baseReserve     := 2000
  quoteReserve    := 436000
  priceAt         := fun t => 100 + 2 * t.val
  pricePos        := fun t => by omega
  priceStrictMono := fun t1 t2 h => by omega
  baseBacked      := by decide
  quoteBacked     := by decide
  xySellSpotOk    := by decide
  xyBuySpotOk     := by decide
  noiseCap        := 3

/-- At the ask the reserve contributes 15 lots, even when cover adds 3. -/
#tooth cover_does_not_extend_reserve :
    PanZk.Pool.FlowCurve.sellSupplyByTick (sampleCoverBand.noiseSchedule 0 3) sampleCoverBand.askTick = 3 ∧
    ¬ ReserveTradeAuthorized sampleCoverBand true sampleCoverBand.askTick 16 ∧
    15 * sampleCoverBand.priceAt sampleCoverBand.bidTick <
      15 * sampleCoverBand.priceAt sampleCoverBand.askTick := by
  refine ⟨by rw [AutopoieticCoverBand.sellSupply_noise]; simp, ?_, ?_⟩
  · unfold ReserveTradeAuthorized
    decide
  · exact (passive_round_trip sampleCoverBand _ _ 15 (by decide)
      (by rw [AutopoieticCoverBand.sellSupply_passive]; decide)
      (by rw [AutopoieticCoverBand.buyDemand_passive]; decide)).1

/-- Helper: a lone buyer with zero cover always clears at its own `limitTick` with `0` matched volume! -/
theorem zeroCover_lone_buyer_reveals_tick_and_stalls (lim : Fin 128) (lots : Nat) (hPos : 0 < lots) :
    let agg := PanZk.Pool.FlowCurve.sumSchedules [singleBuySchedule lim lots]
    PanZk.Pool.FlowClearingSearch.first agg = lim.val ∧
    min (PanZk.Pool.FlowCurve.buyDemandByTick agg lim)
        (PanZk.Pool.FlowCurve.sellSupplyByTick agg lim) = 0 := by
  intro agg
  have hExact := PanZk.Pool.FlowCurve.prefix_sum_excess_demand_exact_and_monotone
    [singleBuySchedule lim lots]
  have hD : ∀ t : Fin 128, PanZk.Pool.FlowCurve.buyDemandByTick agg t =
      if t.val ≤ lim.val then lots else 0 := by
    intro t
    have h1 := hExact.1 t
    simp only [PanZk.Pool.FlowCurve.sumCurveAt, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, buyDemand_singleBuy] at h1
    exact h1
  have hS : ∀ t : Fin 128, PanZk.Pool.FlowCurve.sellSupplyByTick agg t = 0 := by
    intro t
    have h2 := hExact.2.1 t
    simp only [PanZk.Pool.FlowCurve.sumCurveAt, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, sellSupply_singleBuy] at h2
    exact h2
  have hFirst : PanZk.Pool.FlowClearingSearch.first agg = lim.val := by
    apply first_eq_of_gap [singleBuySchedule lim lots] lim.val (by omega)
    · rw [gap_eq_def, hS]
      unfold PanZk.Pool.FlowKeeperSettle.demandPast
      split
      · next hNext =>
        rw [hD]
        have hNotLe : ¬ (min lim.val 127 + 1 ≤ lim.val) := by omega
        simp [hNotLe]
      · omega
    · intro i hi
      rw [gap_eq_def, hS]
      have hNext : min i 127 + 1 < 128 := by omega
      unfold PanZk.Pool.FlowKeeperSettle.demandPast
      rw [dite_eq_left hNext, hD]
      have hLe : min i 127 + 1 ≤ lim.val := by omega
      simp [hLe, hPos]
  refine ⟨hFirst, ?_⟩
  rw [hS lim]
  exact Nat.min_zero _

/-- **`#tooth` Control 2 — Zero-Cover `N = 1` Clearing Stalls (`matched = 0`) & Leaks Private Limit Tick (`TV = 1 > 0`):**
Comparing two `N = 1` lone buyers (`limitTick = 60, lots = 5` vs `limitTick = 65, lots = 12`):
- With **zero cover**, BOTH stall with `matchedLots = 0` (10-minute wait!) AND `zeroCoverTickAdv`
  distinguishes them with strict `TV > 0` (`¬ OracleEmulates` at `ε = 0`);
- With **`sampleCoverBand`** (`AutopoieticCoverBand`), BOTH execute **immediately in 1 batch**
  (`matched = 5 > 0` and `matched = 12 > 0`) at `clearedTick = 60` with **exact `TV = 0`**! -/
#tooth tooth_zero_cover_n1_leaks_limit_and_stalls :
    let o0 := singleBuySchedule ⟨60, by decide⟩ 5
    let o1 := singleBuySchedule ⟨65, by decide⟩ 12
    WithinTotalQueries 1 zeroCoverTickAdv ∧
    min (PanZk.Pool.FlowCurve.buyDemandByTick (PanZk.Pool.FlowCurve.sumSchedules [o0]) ⟨60, by decide⟩)
        (PanZk.Pool.FlowCurve.sellSupplyByTick (PanZk.Pool.FlowCurve.sumSchedules [o0]) ⟨60, by decide⟩) = 0 ∧
    0 < (SampleDist.tv
      ((zeroCoverClearingHandler [o0]).evalDist zeroCoverTickAdv)
      ((zeroCoverClearingHandler [o1]).evalDist zeroCoverTickAdv)).num ∧
    ¬ OracleEmulates [] 1 (zeroCoverClearingHandler [o0]) (zeroCoverClearingHandler [o1])
        (OracleSim.id _ _) QProb.zero [] ∧
    (SampleDist.tv
      ((autopoieticClearingHandler sampleCoverBand [o0]).evalDist zeroCoverTickAdv)
      ((autopoieticClearingHandler sampleCoverBand [o1]).evalDist zeroCoverTickAdv)).num = 0 ∧
    min (PanZk.Pool.FlowCurve.buyDemandByTick
          (PanZk.Pool.FlowCurve.sumSchedules [o0, sampleCoverBand.passiveSchedule, sampleCoverBand.noiseSchedule 0 0])
          sampleCoverBand.askTick)
        (PanZk.Pool.FlowCurve.sellSupplyByTick
          (PanZk.Pool.FlowCurve.sumSchedules [o0, sampleCoverBand.passiveSchedule, sampleCoverBand.noiseSchedule 0 0])
          sampleCoverBand.askTick) = 5 := by
  intro o0 o1
  have hW : WithinTotalQueries 1 zeroCoverTickAdv := .query 1 _ (fun _ => .pure 0 _)
  have hZ0 := zeroCover_lone_buyer_reveals_tick_and_stalls ⟨60, by decide⟩ 5 (by decide)
  have hZ1 := zeroCover_lone_buyer_reveals_tick_and_stalls ⟨65, by decide⟩ 12 (by decide)
  have hE0 := evalDist_pure_query1
    (fun _ : Nat => (⟨min (PanZk.Pool.FlowClearingSearch.first (PanZk.Pool.FlowCurve.sumSchedules [o0])) 127, by omega⟩ : Fin 128))
    1 (fun t => t.val == 60)
  have hE1 := evalDist_pure_query1
    (fun _ : Nat => (⟨min (PanZk.Pool.FlowClearingSearch.first (PanZk.Pool.FlowCurve.sumSchedules [o1])) 127, by omega⟩ : Fin 128))
    1 (fun t => t.val == 60)
  have hEval0 : ((zeroCoverClearingHandler [o0]).evalDist zeroCoverTickAdv).vals = [true] := by
    have hBase : ((zeroCoverClearingHandler [o0]).evalDist zeroCoverTickAdv).vals =
      [min (PanZk.Pool.FlowClearingSearch.first (PanZk.Pool.FlowCurve.sumSchedules [o0])) 127 == 60] := hE0.2
    rw [hBase, hZ0.1]
    rfl
  have hEval1 : ((zeroCoverClearingHandler [o1]).evalDist zeroCoverTickAdv).vals = [false] := by
    have hBase : ((zeroCoverClearingHandler [o1]).evalDist zeroCoverTickAdv).vals =
      [min (PanZk.Pool.FlowClearingSearch.first (PanZk.Pool.FlowCurve.sumSchedules [o1])) 127 == 60] := hE1.2
    rw [hBase, hZ1.1]
    rfl
  have hTvPos : 0 < (SampleDist.tv
      ((zeroCoverClearingHandler [o0]).evalDist zeroCoverTickAdv)
      ((zeroCoverClearingHandler [o1]).evalDist zeroCoverTickAdv)).num := by
    unfold SampleDist.tv
    dsimp only
    rw [hEval0, hEval1]
    have hC0 : ((zeroCoverClearingHandler [o0]).evalDist zeroCoverTickAdv).card = 1 := hE0.1
    have hC1 : ((zeroCoverClearingHandler [o1]).evalDist zeroCoverTickAdv).card = 1 := hE1.1
    rw [hC0, hC1]
    decide
  have hNotEmul : ¬ OracleEmulates [] 1
      (zeroCoverClearingHandler [o0]) (zeroCoverClearingHandler [o1])
      (OracleSim.id _ _) QProb.zero [] := by
    intro hEmul
    have hLe := sampleDist_tv_le_of_zero_right (wrap_id_evalDist_tv_zero _ _) (hEmul.2 zeroCoverTickAdv hW)
    unfold QProb.le QProb.zero at hLe
    simp only [Nat.zero_mul, Nat.mul_one, Nat.le_zero] at hLe
    omega
  have hCoverZero : (SampleDist.tv
      ((autopoieticClearingHandler sampleCoverBand [o0]).evalDist zeroCoverTickAdv)
      ((autopoieticClearingHandler sampleCoverBand [o1]).evalDist zeroCoverTickAdv)).num = 0 := by
    have hE := autopoietic_clearing_emulates_zero sampleCoverBand [o0] [o1] sampleCoverBand.askTick
      (fun cB cS _ _ => (autopoietic_lone_trader_instant_cross sampleCoverBand cB cS).1
        ⟨60, by decide⟩ 5 (by decide) (by decide) (by decide) |>.1)
      (fun cB cS _ _ => (autopoietic_lone_trader_instant_cross sampleCoverBand cB cS).1
        ⟨65, by decide⟩ 12 (by decide) (by decide) (by decide) |>.1)
      [] 1 (fun _ _ h => by cases h)
    have hLe := sampleDist_tv_le_of_zero_right (wrap_id_evalDist_tv_zero _ _) (hE.2 zeroCoverTickAdv hW)
    unfold QProb.le QProb.zero at hLe
    simp only [Nat.zero_mul, Nat.mul_one, Nat.le_zero] at hLe
    exact hLe
  have hFill5 := (autopoietic_lone_trader_instant_cross sampleCoverBand 0 0).1
    ⟨60, by decide⟩ 5 (by decide) (by decide) (by decide) |>.2.1
  exact ⟨hW, hZ0.2, hTvPos, hNotEmul, hCoverZero, hFill5⟩

/-- **`#tooth` Control 3 — Zero-Cover `N = 2` Volume-Subtraction Leak (`TV = 1 > 0`):**
When an observer owns the opposing order (`100` lots) and observes raw cleared volume without
cover noise (`cover = 0`), subtracting their own fill recovers the lone trader's exact size
(`5` vs `12`), yielding a 1-query distinguisher with `TV = 1 > 0`. -/
def rawVolumeHandler (traderLots obsLots : Nat) : OracleHandler Unit (fun _ => Nat) where
  State    := Unit
  initDist := pureDist ()
  handle   := fun _ _ => pureDist ((), min traderLots obsLots)

def volumeSubAdv : OracleComp Unit (fun _ => Nat) Bool :=
  .query () fun vol => .pure (vol == 5)

#tooth tooth_zero_cover_volume_subtraction_leaks_size :
    WithinTotalQueries 1 volumeSubAdv ∧
    0 < (SampleDist.tv
      ((rawVolumeHandler 5 100).evalDist volumeSubAdv)
      ((rawVolumeHandler 12 100).evalDist volumeSubAdv)).num ∧
    ¬ OracleEmulates [] 1 (rawVolumeHandler 5 100) (rawVolumeHandler 12 100)
        (OracleSim.id _ _) QProb.zero [] := by
  have hW : WithinTotalQueries 1 volumeSubAdv := .query () _ (fun _ => .pure 0 _)
  have hPos : 0 < (SampleDist.tv
      ((rawVolumeHandler 5 100).evalDist volumeSubAdv)
      ((rawVolumeHandler 12 100).evalDist volumeSubAdv)).num := by
    have hE0 := evalDist_pure_query1 (fun _ : Unit => min 5 100) () (fun vol => vol == 5)
    have hE1 := evalDist_pure_query1 (fun _ : Unit => min 12 100) () (fun vol => vol == 5)
    unfold SampleDist.tv rawVolumeHandler volumeSubAdv
    dsimp only
    rw [hE0.1, hE0.2, hE1.1, hE1.2]
    decide
  refine ⟨hW, hPos, fun hE => ?_⟩
  have hLe := sampleDist_tv_le_of_zero_right (wrap_id_evalDist_tv_zero _ _) (hE.2 volumeSubAdv hW)
  unfold QProb.le QProb.zero at hLe
  simp only [Nat.zero_mul, Nat.mul_one, Nat.le_zero] at hLe
  omega

/-- **`#tooth` Control 4 — Assumption Deprecation Revokes Composed Privacy & Bricked `UpgradeFloor` Rejected:**
1. Deprecating `.volePrg` revokes any `OracleEmulates` certificate whose cone includes `.volePrg`;
2. Attempting a `Pool5` migration to a dead `UpgradeFloor.Code` (`sampleDeadCode`) is impossible. -/
#tooth tooth_deprecated_cone_revokes_and_dead_upgrade_rejected :
    (∀ {I_A I_B : Type} {O_A : I_A → Type} {O_B : I_B → Type}
      (qMax : Nat) (H₁ : OracleHandler I_A O_A) (H₂ : OracleHandler I_B O_B)
      (S : OracleSim I_A O_A I_B O_B) (ε : QProb),
      ¬ OracleEmulates [.volePrg] qMax H₁ H₂ S ε [.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1]) ∧
    ¬ PanZk.ZkLean.UpgradeFloor.FloorStatement sampleDeadCode := by
  refine ⟨fun qMax H₁ H₂ S ε => ?_, PanZk.ZkLean.UpgradeFloor.dead_not_floor⟩
  exact (deprecateAssumption_revokes_oracleEmulates [] .volePrg qMax H₁ H₂ S ε
    [.volePrg, .sha3Qrom, .rlweRankGe2, .shamirGfQ1]).1 (by decide)

/-- **`#tooth` Control 5 — VK-Scoped Nullifiers Enable Cross-VK Grace-Window Double-Spend:**
If a broken protocol mixed `vk.vkId` into the nullifier (`vkScopedNullifier`), spending the exact
same note once under `legacyPool5Vk` (`vkId = 1`) and once under `migratedPool5Vk` (`vkId = 2`)
inside the grace window would produce distinct nullifiers and BOTH spends would succeed!
Conversely, under `vkIndependentNullifier`, the second spend is unconditionally refused. -/
def vkScopedNullifier (vk : AgilePoolVk) (nf : List (BitVec 64)) : List (BitVec 64) :=
  vk.vkId :: nf

#tooth tooth_vk_scoped_nullifier_enables_double_spend :
    let anchor : List (BitVec 64) := [1#64, 2#64, 3#64, 4#64]
    let sk : List (BitVec 64) := [10#64, 11#64, 12#64, 13#64]
    let cm : List (BitVec 64) := [20#64, 21#64, 22#64, 23#64]
    let scope : List (BitVec 64) := [30#64, 31#64, 32#64, 33#64]
    let baseSt : UnifiedPool5State := { initialPoolState with anchors := [anchor] }
    let st' := { (migratePool5Vk baseSt migratedPool5Vk .rank1SmoothRingSis 5) with curEpoch := 12 }
    let nfIndep := vkIndependentNullifier sk cm 0#64 scope
    let nfOld := vkScopedNullifier legacyPool5Vk nfIndep
    let nfNew := vkScopedNullifier migratedPool5Vk nfIndep
    nfOld ≠ nfNew ∧
    (∃ st1 st2,
      st'.recordUnderVk legacyPool5Vk 12 anchor nfOld = some st1 ∧
      st1.recordUnderVk migratedPool5Vk 12 anchor nfNew = some st2) ∧
    (∀ st1,
      st'.recordUnderVk legacyPool5Vk 12 anchor nfIndep = some st1 →
      st1.recordUnderVk migratedPool5Vk 12 anchor nfIndep = none) := by
  intro anchor sk cm scope baseSt st' nfIndep nfOld nfNew
  have hNe : nfOld ≠ nfNew := fun h =>
    absurd (List.cons.inj h).1 (by decide : (1#64 : BitVec 64) ≠ 2#64)
  have hNeSymm : nfNew ≠ nfOld := fun h => hNe h.symm
  refine ⟨hNe, ?_, fun st1 h1 => (cross_vk_grace_double_spend_rejected st' st1
    legacyPool5Vk migratedPool5Vk 12 12 anchor anchor sk cm scope 0#64 h1).2⟩
  refine ⟨{ st' with nullifiers := nfOld :: st'.nullifiers },
    { st' with nullifiers := nfNew :: nfOld :: st'.nullifiers }, ?_, ?_⟩
  · unfold UnifiedPool5State.recordUnderVk
    apply ite_eq_left
    refine ⟨rfl, by decide, by decide, .head _, ?_⟩
    change nfOld ∉ []
    intro h
    cases h
  · unfold UnifiedPool5State.recordUnderVk
    apply ite_eq_left
    refine ⟨rfl, ?_, ?_, .head _, ?_⟩
    · change vkRegistered st' migratedPool5Vk = true
      decide
    · change vkValidAt st'.policies 12 migratedPool5Vk = true
      decide
    · change nfNew ∉ [nfOld]
      exact fun h => hNeSymm (List.mem_singleton.mp h)

/-- The old key was live at 12. A ledger at 15 rejects a stale claim even for
the still-live successor, and refuses an alias with changed upgrade code. -/
#tooth tooth_retired_vk_cannot_rewind_epoch :
    let migrated := migratePool5Vk initialPoolState migratedPool5Vk .rank1SmoothRingSis 5
    let st := { migrated with curEpoch := 15, anchors := [[1#64]] }
    vkValidAt st.policies 12 legacyPool5Vk = true ∧
    vkValidAt st.policies st.curEpoch legacyPool5Vk = false ∧
    vkValidAt st.policies st.curEpoch migratedPool5Vk = true ∧
    vkRegistered st { migratedPool5Vk with upgradeCode := sampleDeadCode } = false ∧
    st.recordUnderVk legacyPool5Vk 12 [1#64] [2#64] = none ∧
    st.recordUnderVk migratedPool5Vk 12 [1#64] [2#64] = none ∧
    (st.recordUnderVk migratedPool5Vk 15 [1#64] [2#64]).isSome = true := by
  exact ⟨by decide, by decide, by decide, by decide, rfl, rfl, by decide⟩

/-- **`#tooth` Control 6 — Silent Assumption Creep Is Blocked & Hostile Off-Band / Zero-Price Ticks Rejected:**
1. Adding `.moduleSisKappaGe2` to `[.sha3Qrom]` violates the subset law of `.zeroTrustRefinement`;
2. Selling `10` lots from `sampleCoverBand` at a hostile below-spot tick (`t = 50`, price `200 < 218`)
   strictly decreases `base * quote` (`990 * 220000 < 1000 * 218000`) and is rejected by BOTH
   `ReserveTradeAuthorized` and `authorizedXyStep`;
3. A zero-price ladder (`priceAt _ = 0`) is unconditionally rejected by `authorizedXyStep` (`none`),
   preventing zero-proceeds inventory drainage! -/
#tooth tooth_silent_assumption_creep_and_hostile_tick_drain :
    (¬ ∀ t ∈ ([.sha3Qrom, .moduleSisKappaGe2] : List CryptoPrimitiveTag), t ∈ ([.sha3Qrom] : List CryptoPrimitiveTag)) ∧
    ¬ ReserveTradeAuthorized sampleCoverBand true ⟨50, by decide⟩ 10 ∧
    authorizedXyStep sampleCoverBand.priceAt
      ⟨sampleCoverBand.baseReserve, sampleCoverBand.quoteReserve⟩ true ⟨50, by decide⟩ 10 = none ∧
    authorizedXyStep (fun _ => 0) ⟨100, 1000⟩ true ⟨0, by decide⟩ 1 = none ∧
    (sampleCoverBand.baseReserve - 10) * (sampleCoverBand.quoteReserve + 10 * sampleCoverBand.priceAt ⟨50, by decide⟩) <
      sampleCoverBand.baseReserve * sampleCoverBand.quoteReserve := by
  refine ⟨fun h => ?_, fun h => ?_, by decide, by decide, by decide⟩
  · have hIn := h .moduleSisKappaGe2 (by decide)
    cases hIn with
    | tail _ hNil => cases hNil
  · simp only [ReserveTradeAuthorized, ↓reduceIte] at h
    exact absurd h.1 (by decide)

end Examples

end PanZk.Pool.OwlAgileComposablePrivacy

#assert_std_axioms
  PanZk.Pool.OwlAgileComposablePrivacy.passive_fill_authorized
  PanZk.Pool.OwlAgileComposablePrivacy.passive_round_trip
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.cover_does_not_extend_reserve
  PanZk.Pool.OwlAgileComposablePrivacy.listLcmNat_pos
  PanZk.Pool.OwlAgileComposablePrivacy.dvd_listLcmNat
  PanZk.Pool.OwlAgileComposablePrivacy.distMass_eq_of_bijection
  PanZk.Pool.OwlAgileComposablePrivacy.tv_zero_iff_forall_mass
  PanZk.Pool.OwlAgileComposablePrivacy.distBind_assoc_tv_zero
  PanZk.Pool.OwlAgileComposablePrivacy.distBind_comm_tv_zero
  PanZk.Pool.OwlAgileComposablePrivacy.distBind_tv_le_of_pointwise
  PanZk.Pool.OwlAgileComposablePrivacy.deprecateAssumption_minimal_invalidation
  PanZk.Pool.OwlAgileComposablePrivacy.deprecateAssumption_preserves_orthogonal_vk
  PanZk.Pool.OwlAgileComposablePrivacy.agileEpochUpgrade_preserves_assetId_and_floor
  PanZk.Pool.OwlAgileComposablePrivacy.agile_pool5_upgrade_preserves_anonymity_set
  PanZk.Pool.OwlAgileComposablePrivacy.cross_vk_grace_double_spend_rejected
  PanZk.Pool.OwlAgileComposablePrivacy.spendStep_iff
  PanZk.Pool.OwlAgileComposablePrivacy.stale_epoch_spend_rejected
  PanZk.Pool.OwlAgileComposablePrivacy.validInput5_nullifier_vk_independent
  PanZk.Pool.OwlAgileComposablePrivacy.cross_vk_opening_double_spend_rejected
  PanZk.Pool.OwlAgileComposablePrivacy.migratePool5Vk_preserves_nullifiers_mono
  PanZk.Pool.OwlAgileComposablePrivacy.zeroTrustRefinement_no_assumption_creep
  PanZk.Pool.OwlAgileComposablePrivacy.poolGenealogyChain_valid_iff_accumulatedCone_active
  PanZk.Pool.OwlAgileComposablePrivacy.poolGenealogyChain_minimal_invalidation
  PanZk.Pool.OwlAgileComposablePrivacy.oracleEmulates_trans
  PanZk.Pool.OwlAgileComposablePrivacy.oracleEmulates_frame_withinBudget
  PanZk.Pool.OwlAgileComposablePrivacy.oracleEmulates_bunched_frame
  PanZk.Pool.OwlAgileComposablePrivacy.deprecateAssumption_revokes_oracleEmulates
  PanZk.Pool.OwlAgileComposablePrivacy.oracleEmulates_par_id
  PanZk.Pool.OwlAgileComposablePrivacy.zku1_layer_emulates_zero
  PanZk.Pool.OwlAgileComposablePrivacy.anchor_bucket_emulates_zero
  PanZk.Pool.OwlAgileComposablePrivacy.fee_nullifier_emulates_zero
  PanZk.Pool.OwlAgileComposablePrivacy.autopoietic_lone_trader_instant_cross
  PanZk.Pool.OwlAgileComposablePrivacy.autopoietic_cover_conserves_reserves
  PanZk.Pool.OwlAgileComposablePrivacy.authorizedXyStep_conserves_and_xy_monotone
  PanZk.Pool.OwlAgileComposablePrivacy.authorized_reserve_sequence_xy_monotone
  PanZk.Pool.OwlAgileComposablePrivacy.autopoietic_lone_buyer_clears_and_settles_authorized
  PanZk.Pool.OwlAgileComposablePrivacy.autopoietic_cover_xy_nondecreasing
  PanZk.Pool.OwlAgileComposablePrivacy.autopoietic_cover_round_trip_no_drain
  PanZk.Pool.OwlAgileComposablePrivacy.autopoietic_clearing_emulates_zero
  PanZk.Pool.OwlAgileComposablePrivacy.composable_ledger_privacy_frame
  PanZk.Pool.OwlAgileComposablePrivacy.composable_lone_buyer_instant_fill_and_zero_tv
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.pool5_grace_migration_witness
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_latest_anchor_leaks_wallet_timing
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_zero_cover_n1_leaks_limit_and_stalls
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_zero_cover_volume_subtraction_leaks_size
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_deprecated_cone_revokes_and_dead_upgrade_rejected
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_vk_scoped_nullifier_enables_double_spend
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_retired_vk_cannot_rewind_epoch
  PanZk.Pool.OwlAgileComposablePrivacy.Examples.tooth_silent_assumption_creep_and_hostile_tick_drain
