-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# Baldwin–Klemperer Unimodular Clearing & Shielded Multi-Asset Settlement Conservation

Formal mechanization of the core algebraic and protocol obligations underlying `pqois-clearing`:

1. **Legendre–Fenchel Walrasian Equilibrium Certificate Soundness** (`walrasian_certificate_sound`,
   `walrasian_welfare_optimal`):
   Over the unimodular multi-good order language (`SingleGood`, `CompleteSet`, `IntervalBasket`)
   with piecewise-linear concave valuations and an optional complete-set venue mint/merge facility,
   passing the `O(M + K)` primal-dual certificate check implies:
   - universal Fenchel–Young individual utility-minus-payment maximization over every feasible
     integer allocation for every order (even if a 100% corrupt committee produced the certificate),
   - venue profit maximization over `[-maxSets, +maxSets]`,
   - exact per-good market clearing and free-disposal complementary slackness (`p_k * d_k = 0`),
   - strong Lyapunov duality equality and global First Welfare Theorem optimality across all
     feasible integer allocations.

2. **Total Unimodularity of Consecutive-Interval & Complete-Set Demand Types**
   (`interval_complete_set_tu`, `network_incidence_det_tu`, `ann_bo_not_tu`):
   Using exact cofactor determinants over arbitrary `n × n` integer matrices (pure Lean 4 Core),
   proves Poincaré's theorem that every directed network-incidence matrix is totally unimodular
   (`det ∈ {-1, 0, 1}`), deduces via the consecutive-ones row-difference transform (`det = 1`)
   that every `m × m` submatrix drawn from `{SingleGood, CompleteSet, IntervalBasket}` has
   `det ∈ {-1, 0, 1}` for all `K, m : Nat`, and separates this maximal boundary from the
   Baldwin–Klemperer Ann/Bo counterexample (`det = 2`).

3. **Multi-Asset Shielded Settlement Conservation & Audit Refutations (`CS-1..3`)**
   (`settle_refund_conserves_value`, `cs1_no_refund_or_settle_minting`,
   `cs2_squatter_cannot_block_honest_holder`, `cs3_no_dead_batch_lockup`):
   Models the `Shield → Deposit → Resolve | Dead → Settle | Refund` state machine and proves
   exact multi-asset vault conservation across arbitrary runs, ruling out dust-deposit refund
   or corrupt-settle value minting (`CS-1`), holder-unbound slot squatting (`CS-2`), and
   dead-batch or unopenable-result deposit lockup (`CS-3`).

4. **The `> f` Corrupt-Committee Trust Boundary**
   (`corrupt_committee_individual_trader_safe`, `corrupt_committee_exit_always_enabled`,
   `mismatched_deposit_cannot_settle_but_refunds`, `netted_corrupt_run_conserves_value`):
   Replaces the honest resolve by one that accepts any price and any entry list, with `SETTLE`
   computing the fill by the total rule `totalOrderFill`. Every step then leaves an unspent deposit
   in place, refunds exactly its own `(asset, amount)`, or settles it inside `[0, q]` at a fill
   that respects the trader's own limit at the published price, is surplus-optimal and
   individually rational, with exact signed accounting. Every deposit, whatever its collateral,
   has an exit after the deadline: a deposit that never held its worst-case collateral cannot
   settle even when listed, and refunds for exactly its own `(asset, amount)`. Conservation holds
   on corrupt runs exactly when the committee nets, and a concrete run shows it fails otherwise.

5. **Equilibrium Exchange & Canonical Least-Prefix Prices**
   (`equilibrium_exchange`, `tight_demand_interval`, `least_prefix_witness_sound`):
   Equilibrium prices and equilibrium allocations form a product set: the prices of any valid
   certificate support the allocation, venue flow and disposal of any other. Consequently a list
   of tight residual arcs reaching every prefix node from node `0` (the `TightArc` witness checked
   by `verify_least_prefix_witness`) proves that every prefix sum `p_0 + ... + p_{j-1}` of the
   certified prices is at most that of every other equilibrium, for any `K` and with or without a
   venue facility. The mixed buy/sell book carries such a witness at `(27, 5, 12)`, and a second
   equilibrium of the same book at `(35, 5, 12)` provably admits none.
-/

namespace PanZk.Bushel.UnimodularClearing

set_option autoImplicit false

/-! ## Section 1: Finite Index Skipping, Finite Sums & Exact Integer Determinants -/

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping index `k`. -/
def skipIdx {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_val {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    (skipIdx k i).val = if i.val < k.val then i.val else i.val + 1 := by
  unfold skipIdx; split <;> rfl

theorem skipIdx_zero {n : Nat} (i : Fin n) : skipIdx (0 : Fin (n + 1)) i = i.succ := by
  apply Fin.ext; rw [skipIdx_val]; simp

theorem skipIdx_succ_zero {n : Nat} (k : Fin (n + 1)) : skipIdx k.succ (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext; rw [skipIdx_val]; simp

theorem skipIdx_succ_succ {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    skipIdx k.succ i.succ = (skipIdx k i).succ := by
  apply Fin.ext
  simp only [Fin.val_succ, skipIdx_val]
  split <;> split <;> omega

theorem skipIdx_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : skipIdx k i ≠ k := by
  intro eq
  have hv := congrArg Fin.val eq
  rw [skipIdx_val] at hv
  split at hv <;> omega

theorem skipIdx_inj {n : Nat} {k : Fin (n + 1)} {i₁ i₂ : Fin n}
    (h : skipIdx k i₁ = skipIdx k i₂) : i₁ = i₂ := by
  have hv := congrArg Fin.val h
  rw [skipIdx_val, skipIdx_val] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

theorem exists_skipIdx_eq {n : Nat} {k j : Fin (n + 1)} (h : j ≠ k) :
    ∃ i : Fin n, skipIdx k i = j := by
  have hne : j.val ≠ k.val := fun eq => h (Fin.ext eq)
  refine ⟨⟨if j.val < k.val then j.val else j.val - 1, by split <;> omega⟩, ?_⟩
  apply Fin.ext
  rw [skipIdx_val]
  by_cases hlt : j.val < k.val
  · simp [hlt]
  · have hge : ¬(j.val - 1 < k.val) := by omega
    simp only [hlt, ↓reduceIte, hge]
    omega

/-- Exact integer sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, h 0]
    rw [ih (fun i => h i.succ)]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih]; omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih]; omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum, ih, Int.mul_add]

theorem finSum_eq_single : ∀ {n : Nat} (f : Fin n → Int) (k : Fin n),
    (∀ j, j ≠ k → f j = 0) → finSum f = f k
  | 0, _, k, _ => k.elim0
  | m + 1, f, ⟨0, _⟩, h => by
    simp only [finSum]
    have hz : finSum (fun i : Fin m => f i.succ) = 0 := by
      rw [finSum_congr (fun i => h i.succ (Fin.succ_ne_zero i)), finSum_zero]
    change f 0 + finSum (fun i : Fin m => f i.succ) = f 0
    omega
  | m + 1, f, ⟨k' + 1, hk⟩, h => by
    simp only [finSum]
    have hne0 : (0 : Fin (m + 1)) ≠ ⟨k' + 1, hk⟩ := by
      intro eq; have := congrArg Fin.val eq; simp at this
    have h0 : f 0 = 0 := h 0 hne0
    have hrec : finSum (fun i : Fin m => f i.succ) = f (⟨k', by omega⟩ : Fin m).succ :=
      finSum_eq_single (fun i => f i.succ) ⟨k', by omega⟩ fun j hj =>
        h j.succ fun eq => hj (Fin.ext (by have := congrArg Fin.val eq; simp at this; omega))
    have hsucc : f (⟨k', by omega⟩ : Fin m).succ = f ⟨k' + 1, hk⟩ := rfl
    omega

theorem finSum_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => F i j)) = finSum (fun j => finSum (fun i => F i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => F i.succ j), ← finSum_add]

theorem finSum_skew_zero {n : Nat} (F : Fin n → Fin n → Int) (h : ∀ i j, F i j = -F j i) :
    finSum (fun i => finSum (fun j => F i j)) = 0 := by
  have hs : finSum (fun i => finSum (fun j => F i j)) =
      -finSum (fun i => finSum (fun j => F i j)) := by
    calc
      finSum (fun i => finSum (fun j => F i j))
          = finSum (fun j => finSum (fun i => F i j)) := finSum_swap F
      _ = finSum (fun j => finSum (fun i => -F j i)) :=
          finSum_congr fun j => finSum_congr fun i => h i j
      _ = finSum (fun j => -finSum (fun i => F j i)) :=
          finSum_congr fun j => finSum_neg (F j)
      _ = -finSum (fun j => finSum (fun i => F j i)) := finSum_neg _
  omega

theorem finSum_skipIdx : ∀ {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) → Int),
    finSum f = f k + finSum (fun j : Fin n => f (skipIdx k j))
  | 0, ⟨0, _⟩, f => by simp [finSum]
  | m + 1, ⟨0, _⟩, f => by
    have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0]
    conv => lhs; unfold finSum
    congr 1
  | m + 1, ⟨k' + 1, hk⟩, f => by
    let kf : Fin (m + 1) := ⟨k', by omega⟩
    have hk_eq : (⟨k' + 1, hk⟩ : Fin (m + 2)) = kf.succ := rfl
    rw [hk_eq]
    have hsub := finSum_skipIdx kf (fun j => f j.succ)
    have hsucc : finSum (fun j : Fin (m + 1) => f (skipIdx kf.succ j)) =
        f 0 + finSum (fun j : Fin m => f (skipIdx kf j).succ) := by
      conv => lhs; unfold finSum
      dsimp only
      rw [skipIdx_succ_zero]
      congr 1
      exact finSum_congr fun j => by rw [skipIdx_succ_succ]
    conv => lhs; unfold finSum
    omega

/-- Alternating sign `(-1)^k`. -/
def signOf (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem signOf_succ (k : Nat) : signOf (k + 1) = -signOf k := by
  unfold signOf; split <;> split <;> omega

theorem signOf_sq (k : Nat) : signOf k * signOf k = 1 := by
  unfold signOf; split <;> decide

theorem signOf_mul_in_tu {k : Nat} {x : Int} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    signOf k * x = -1 ∨ signOf k * x = 0 ∨ signOf k * x = 1 := by
  unfold signOf; split <;> rcases hx with rfl | rfl | rfl <;> decide

/-- Square integer matrix of dimension `n × n`. -/
abbrev Matrix (n : Nat) := Fin n → Fin n → Int

/-- Delete row `r` and column `c` from an `(n + 1) × (n + 1)` matrix. -/
def minor {n : Nat} (A : Matrix (n + 1)) (r c : Fin (n + 1)) : Matrix n :=
  fun i j => A (skipIdx r i) (skipIdx c j)

/-- Exact integer determinant via row-0 cofactor expansion. -/
def det : {n : Nat} → Matrix n → Int
  | 0, _ => 1
  | _ + 1, A => finSum fun j => signOf j.val * A 0 j * det (minor A 0 j)

/-- Replace row `k` of `A` with `v`. -/
def setRow {n : Nat} (A : Matrix n) (k : Fin n) (v : Fin n → Int) : Matrix n :=
  fun i => if i = k then v else A i

theorem setRow_self {n : Nat} (A : Matrix n) (k : Fin n) : setRow A k (A k) = A := by
  funext i j; simp only [setRow]; split <;> rename_i h <;> (try subst h) <;> rfl

theorem minor_zero_setRow_zero {n : Nat} (A : Matrix (n + 1)) (v : Fin (n + 1) → Int)
    (j : Fin (n + 1)) :
    minor (setRow A 0 v) 0 j = minor A 0 j := by
  funext i c
  simp only [minor, setRow, skipIdx_zero, Fin.succ_ne_zero, ↓reduceIte]

theorem minor_zero_setRow_succ {n : Nat} (A : Matrix (n + 1)) (k : Fin n) (v : Fin (n + 1) → Int)
    (j : Fin (n + 1)) :
    minor (setRow A k.succ v) 0 j = setRow (minor A 0 j) k (fun c => v (skipIdx j c)) := by
  funext i c
  simp only [minor, setRow, skipIdx_zero]
  by_cases h : i = k
  · subst h; simp
  · have hne : i.succ ≠ k.succ := fun eq => h (Fin.succ_inj.mp eq)
    simp [h, hne, minor, skipIdx_zero]

theorem det_setRow_add : ∀ {n : Nat} (A : Matrix n) (k : Fin n) (u v : Fin n → Int),
    det (setRow A k (fun j => u j + v j)) = det (setRow A k u) + det (setRow A k v)
  | 0, _, k, _, _ => k.elim0
  | m + 1, A, ⟨0, _⟩, u, v => by
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0]
    simp only [det, minor_zero_setRow_zero]
    rw [← finSum_add]
    refine finSum_congr fun j => ?_
    simp only [setRow, ↓reduceIte]
    rw [Int.mul_add, Int.add_mul]
  | m + 1, A, ⟨k' + 1, hk⟩, u, v => by
    let kf : Fin m := ⟨k', by omega⟩
    have hk_eq : (⟨k' + 1, hk⟩ : Fin (m + 1)) = kf.succ := rfl
    rw [hk_eq]
    simp only [det, minor_zero_setRow_succ]
    rw [← finSum_add]
    refine finSum_congr fun j => ?_
    simp only [setRow, (Fin.succ_ne_zero kf).symm, ↓reduceIte]
    rw [det_setRow_add (minor A 0 j) kf (fun c => u (skipIdx j c)) (fun c => v (skipIdx j c)),
      Int.mul_add]

theorem det_setRow_smul : ∀ {n : Nat} (A : Matrix n) (k : Fin n) (c : Int) (u : Fin n → Int),
    det (setRow A k (fun j => c * u j)) = c * det (setRow A k u)
  | 0, _, k, _, _ => k.elim0
  | m + 1, A, ⟨0, _⟩, c, u => by
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0]
    simp only [det, minor_zero_setRow_zero]
    rw [← finSum_mul_left]
    refine finSum_congr fun j => ?_
    simp only [setRow, ↓reduceIte]
    rw [Int.mul_left_comm (signOf j.val) c (u j), Int.mul_assoc]
  | m + 1, A, ⟨k' + 1, hk⟩, c, u => by
    let kf : Fin m := ⟨k', by omega⟩
    have hk_eq : (⟨k' + 1, hk⟩ : Fin (m + 1)) = kf.succ := rfl
    rw [hk_eq]
    simp only [det, minor_zero_setRow_succ]
    rw [← finSum_mul_left]
    refine finSum_congr fun j => ?_
    simp only [setRow, (Fin.succ_ne_zero kf).symm, ↓reduceIte]
    rw [det_setRow_smul (minor A 0 j) kf c (fun x => u (skipIdx j x)), Int.mul_left_comm]

theorem det_zero_row {n : Nat} (A : Matrix n) (k : Fin n) (h : ∀ j, A k j = 0) : det A = 0 := by
  have hEq : A = setRow A k (fun j => (0 : Int) * A k j) := by
    funext i j; simp only [setRow]
    split
    · rename_i e; subst e; simp [h j]
    · rfl
  rw [hEq, det_setRow_smul]; simp

theorem det_zero_col : ∀ {n : Nat} (A : Matrix n) (c : Fin n), (∀ i, A i c = 0) → det A = 0
  | 0, _, c, _ => c.elim0
  | m + 1, A, c, h => by
    simp only [det]
    have hterm : ∀ j : Fin (m + 1), signOf j.val * A 0 j * det (minor A 0 j) = 0 := by
      intro j
      by_cases hjc : j = c
      · subst hjc; simp [h 0]
      · obtain ⟨c', hc'⟩ := exists_skipIdx_eq (Ne.symm hjc)
        have hm : det (minor A 0 j) = 0 := det_zero_col (minor A 0 j) c' fun i => by
          simp only [minor, hc', h]
        simp [hm]
    rw [finSum_congr hterm, finSum_zero]

private theorem skipIdx_comm_le {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) (hjk : j.val ≤ k.val) :
    ∀ x : Fin n,
      skipIdx j (skipIdx k x) =
        skipIdx k.succ (skipIdx (⟨j.val, by omega⟩ : Fin (n + 1)) x) := by
  intro x
  apply Fin.ext
  simp only [skipIdx_val, Fin.val_succ]
  by_cases hx1 : x.val < j.val
  · have hx2 : x.val < k.val := by omega
    have hx3 : x.val < k.val + 1 := by omega
    simp [hx1, hx2, hx3]
  · by_cases hx2 : x.val < k.val
    · have hlt : x.val + 1 < k.val + 1 := by omega
      simp [hx1, hx2, hlt]
    · have hnot1 : ¬(x.val + 1 < j.val) := by omega
      have hnot2 : ¬(x.val + 1 < k.val + 1) := by omega
      simp [hx1, hx2, hnot1, hnot2]

/-- Delete rows `0` and `1` and two distinct columns `c₁ ≠ c₂` symmetrically. -/
private def minor01 {n : Nat} (A : Matrix (n + 2)) (c₁ c₂ : Fin (n + 2)) (_h : c₁ ≠ c₂) : Matrix n :=
  if _ : c₁.val < c₂.val then
    minor (minor A 0 c₁) 0 ⟨c₂.val - 1, by omega⟩
  else
    minor (minor A 0 c₂) 0 ⟨c₁.val - 1, by omega⟩

private theorem minor01_symm {n : Nat} (A : Matrix (n + 2)) (c₁ c₂ : Fin (n + 2)) (h : c₁ ≠ c₂) :
    minor01 A c₁ c₂ h = minor01 A c₂ c₁ h.symm := by
  unfold minor01
  have hne : c₁.val ≠ c₂.val := fun eq => h (Fin.ext eq)
  split <;> split <;> first | rfl | omega

private theorem minor_minor_eq_minor01 {n : Nat} (A : Matrix (n + 2)) (j : Fin (n + 2))
    (k : Fin (n + 1)) :
    minor (minor A 0 j) 0 k = minor01 A j (skipIdx j k) (skipIdx_ne j k).symm := by
  by_cases hjk : j.val ≤ k.val
  · have hval : (skipIdx j k).val = k.val + 1 := by
      rw [skipIdx_val]; split <;> omega
    unfold minor01
    have hlt : j.val < (skipIdx j k).val := by omega
    simp only [hlt, ↓reduceDIte]
    have hidx : (⟨(skipIdx j k).val - 1, by omega⟩ : Fin (n + 1)) = k := by
      apply Fin.ext; simp [hval]
    rw [hidx]
  · have hval : (skipIdx j k).val = k.val := by
      rw [skipIdx_val]; split <;> omega
    have hnotlt : ¬(j.val < (skipIdx j k).val) := by omega
    unfold minor01
    simp only [hnotlt, ↓reduceDIte]
    funext i c
    simp only [minor, skipIdx_zero]
    have hle : (skipIdx j k).val ≤ j.val - 1 := by omega
    have hcomm := skipIdx_comm_le (n := n) (skipIdx j k) ⟨j.val - 1, by omega⟩ hle c
    have hpred : (⟨j.val - 1, by omega⟩ : Fin (n + 1)).succ = j := by
      apply Fin.ext; simp; omega
    have hcast : (⟨(skipIdx j k).val, by omega⟩ : Fin (n + 1)) = k := by
      apply Fin.ext; simp [hval]
    rw [hpred, hcast] at hcomm
    rw [hcomm]

/-- A matrix whose first two rows coincide has determinant `0`. -/
theorem det_eq_row0_row1 {n : Nat} (A : Matrix (n + 2)) (h : A 0 = A 1) : det A = 0 := by
  let F : Fin (n + 2) → Fin (n + 2) → Int := fun j c =>
    if hne : j = c then 0
    else (if j.val < c.val then -1 else 1) * signOf j.val * signOf c.val *
      A 0 j * A 0 c * det (minor01 A j c hne)
  have hskew : ∀ j c, F j c = -F c j := by
    intro j c
    dsimp only [F]
    by_cases hne : j = c
    · subst hne; simp
    · have hne' : c ≠ j := Ne.symm hne
      simp only [hne, hne', ↓reduceDIte]
      rw [minor01_symm A j c hne]
      have hval : j.val ≠ c.val := fun eq => hne (Fin.ext eq)
      split <;> split
      · omega
      · simp only [Int.one_mul, Int.neg_mul]
        congr 1
        rw [Int.mul_comm (signOf j.val) (signOf c.val),
            Int.mul_assoc (signOf c.val * signOf j.val) (A 0 j) (A 0 c),
            Int.mul_comm (A 0 j) (A 0 c),
            ← Int.mul_assoc (signOf c.val * signOf j.val) (A 0 c) (A 0 j)]
      · simp only [Int.one_mul, Int.neg_mul, Int.neg_neg]
        congr 1
        rw [Int.mul_comm (signOf j.val) (signOf c.val),
            Int.mul_assoc (signOf c.val * signOf j.val) (A 0 j) (A 0 c),
            Int.mul_comm (A 0 j) (A 0 c),
            ← Int.mul_assoc (signOf c.val * signOf j.val) (A 0 c) (A 0 j)]
      · omega
  have hdet_eq : det A = finSum (fun j => finSum (fun c => F j c)) := by
    simp only [det]
    refine finSum_congr fun j => ?_
    rw [finSum_skipIdx j (F j)]
    have hdiag : F j j = 0 := by simp [F]
    rw [hdiag, Int.zero_add, ← finSum_mul_left]
    refine finSum_congr fun k => ?_
    have hne : j ≠ skipIdx j k := (skipIdx_ne j k).symm
    dsimp only [F]
    simp only [hne, ↓reduceDIte]
    rw [minor_minor_eq_minor01 A j k]
    have hrow : minor A 0 j 0 k = A 0 (skipIdx j k) := by
      simp only [minor, skipIdx_zero]
      exact congrFun h.symm (skipIdx j k)
    rw [hrow]
    by_cases hjk : j.val ≤ k.val
    · have hval : (skipIdx j k).val = k.val + 1 := by rw [skipIdx_val]; split <;> omega
      have hlt : j.val < k.val + 1 := by omega
      rw [hval]; simp only [hlt, ↓reduceIte, signOf_succ]
      simp only [Int.neg_mul, Int.mul_neg, Int.one_mul, Int.neg_neg, Int.mul_assoc]
      rw [Int.mul_left_comm (A 0 j) (signOf k.val)]
    · have hval : (skipIdx j k).val = k.val := by rw [skipIdx_val]; split <;> omega
      have hnotlt : ¬(j.val < k.val) := by omega
      rw [hval]; simp only [hnotlt, ↓reduceIte, Int.one_mul, Int.mul_assoc]
      rw [Int.mul_left_comm (A 0 j) (signOf k.val)]
  rw [hdet_eq]
  exact finSum_skew_zero F hskew

/-- A matrix with two equal adjacent rows has determinant `0`. -/
theorem det_eq_adj_rows : ∀ {n : Nat} (A : Matrix (n + 1)) (r : Fin n),
    A r.castSucc = A r.succ → det A = 0
  | 0, _, r, _ => r.elim0
  | _ + 1, A, ⟨0, _⟩, h => det_eq_row0_row1 A h
  | m + 1, A, ⟨r' + 1, hr⟩, h => by
    let rf : Fin m := ⟨r', by omega⟩
    conv => lhs; unfold det
    have hz : ∀ j : Fin (m + 2), signOf j.val * A 0 j * det (minor A 0 j) = 0 := by
      intro j
      have hm : det (minor A 0 j) = 0 := det_eq_adj_rows (minor A 0 j) rf (by
        funext c
        simp only [minor, skipIdx_zero]
        exact congrFun h (skipIdx j c))
      simp [hm]
    rw [finSum_congr hz, finSum_zero]

/-- Swap adjacent rows `r.castSucc` and `r.succ`. -/
def swapAdj {n : Nat} (A : Matrix (n + 1)) (r : Fin n) : Matrix (n + 1) :=
  fun i => if i = r.castSucc then A r.succ else if i = r.succ then A r.castSucc else A i

theorem det_swapAdj {n : Nat} (A : Matrix (n + 1)) (r : Fin n) :
    det (swapAdj A r) = -det A := by
  let u := A r.castSucc
  let v := A r.succ
  have hne : r.castSucc ≠ r.succ := by
    intro eq; have := congrArg Fin.val eq; simp at this
  have hcomm : ∀ (w₁ w₂ : Fin (n + 1) → Int),
      setRow (setRow A r.castSucc w₁) r.succ w₂ = setRow (setRow A r.succ w₂) r.castSucc w₁ := by
    intro w₁ w₂; funext i j
    simp only [setRow]
    by_cases h1 : i = r.succ
    · subst h1; simp [hne.symm]
    · simp [h1]
  have huu : det (setRow (setRow A r.succ u) r.castSucc u) = 0 :=
    det_eq_adj_rows _ r (by funext j; simp [setRow])
  have hvv : det (setRow (setRow A r.succ v) r.castSucc v) = 0 :=
    det_eq_adj_rows _ r (by funext j; simp [setRow])
  have hvu : setRow (setRow A r.succ u) r.castSucc v = swapAdj A r := by
    funext i j; rfl
  have huv : setRow (setRow A r.succ v) r.castSucc u = A := by
    funext i j
    simp only [setRow, u, v]
    by_cases h1 : i = r.castSucc
    · subst h1; simp
    · by_cases h2 : i = r.succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hB0 : det (setRow (setRow A r.castSucc (fun j => u j + v j)) r.succ (fun j => u j + v j)) = 0 :=
    det_eq_adj_rows _ r (by funext j; simp [setRow, hne])
  have hExpand :
      det (setRow (setRow A r.castSucc (fun j => u j + v j)) r.succ (fun j => u j + v j)) =
        det (swapAdj A r) + det A := by
    calc
      det (setRow (setRow A r.castSucc (fun j => u j + v j)) r.succ (fun j => u j + v j))
          = det (setRow (setRow A r.castSucc (fun j => u j + v j)) r.succ u) +
            det (setRow (setRow A r.castSucc (fun j => u j + v j)) r.succ v) := det_setRow_add _ r.succ u v
      _ = det (setRow (setRow A r.succ u) r.castSucc (fun j => u j + v j)) +
          det (setRow (setRow A r.succ v) r.castSucc (fun j => u j + v j)) := by rw [hcomm, hcomm]
      _ = (det (setRow (setRow A r.succ u) r.castSucc u) +
           det (setRow (setRow A r.succ u) r.castSucc v)) +
          (det (setRow (setRow A r.succ v) r.castSucc u) +
           det (setRow (setRow A r.succ v) r.castSucc v)) := by rw [det_setRow_add, det_setRow_add]
      _ = det (swapAdj A r) + det A := by rw [huu, hvv, hvu, huv]; omega
  omega

/-- Bubble row `k` up to row `0` via `k` adjacent swaps. -/
def moveRowToZeroAux {n : Nat} : (k : Nat) → k < n + 1 → Matrix (n + 1) → Matrix (n + 1)
  | 0, _, A => A
  | k + 1, hk, A => moveRowToZeroAux k (by omega) (swapAdj A ⟨k, by omega⟩)

def moveRowToZero {n : Nat} (A : Matrix (n + 1)) (r : Fin (n + 1)) : Matrix (n + 1) :=
  moveRowToZeroAux r.val r.isLt A

theorem det_moveRowToZeroAux {n : Nat} : ∀ (k : Nat) (hk : k < n + 1) (A : Matrix (n + 1)),
    det (moveRowToZeroAux k hk A) = signOf k * det A
  | 0, _, A => by simp [moveRowToZeroAux, signOf]
  | k + 1, hk, A => by
    simp only [moveRowToZeroAux]
    rw [det_moveRowToZeroAux k (by omega) (swapAdj A ⟨k, by omega⟩), det_swapAdj, signOf_succ]
    simp [Int.mul_neg, Int.neg_mul]

theorem det_moveRowToZero {n : Nat} (A : Matrix (n + 1)) (r : Fin (n + 1)) :
    det (moveRowToZero A r) = signOf r.val * det A :=
  det_moveRowToZeroAux r.val r.isLt A

/-- Row-index permutation performed by `moveRowToZero A r`. -/
def moveRowPerm {n : Nat} (r i : Fin (n + 1)) : Fin (n + 1) :=
  if h0 : i.val = 0 then r
  else if hle : i.val ≤ r.val then ⟨i.val - 1, by omega⟩
  else i

theorem moveRowToZeroAux_row {n : Nat} : ∀ (k : Nat) (hk : k < n + 1) (A : Matrix (n + 1))
    (i : Fin (n + 1)),
    moveRowToZeroAux k hk A i = A (moveRowPerm ⟨k, hk⟩ i)
  | 0, hk, A, i => by
    simp only [moveRowToZeroAux, moveRowPerm]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      have hi : i = ⟨0, hk⟩ := Fin.ext h0
      rw [hi]
    · have hnot : ¬(i.val ≤ 0) := by omega
      simp only [h0, hnot, ↓reduceDIte]
  | k + 1, hk, A, i => by
    simp only [moveRowToZeroAux]
    rw [moveRowToZeroAux_row k (by omega) (swapAdj A ⟨k, by omega⟩) i]
    funext j
    simp only [swapAdj, moveRowPerm]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      have heq : (⟨k, by omega⟩ : Fin (n + 1)) = (⟨k, by omega⟩ : Fin n).castSucc := rfl
      simp only [heq, ↓reduceIte]; rfl
    · simp only [h0, ↓reduceDIte]
      by_cases hle : i.val ≤ k
      · have hle1 : i.val ≤ k + 1 := by omega
        simp only [hle, hle1, ↓reduceDIte]
        have hne1 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ (⟨k, by omega⟩ : Fin n).castSucc := by
          intro eq; have := congrArg Fin.val eq; simp at this; omega
        have hne2 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ (⟨k, by omega⟩ : Fin n).succ := by
          intro eq; have := congrArg Fin.val eq; simp at this; omega
        simp only [hne1, hne2, ↓reduceIte]
      · simp only [hle, ↓reduceDIte]
        by_cases heq : i.val = k + 1
        · have hle1 : i.val ≤ k + 1 := by omega
          simp only [hle1, ↓reduceDIte]
          have heq2 : i = (⟨k, by omega⟩ : Fin n).succ := by
            apply Fin.ext; simp; omega
          have hne_sc : (⟨k, by omega⟩ : Fin n).succ ≠ (⟨k, by omega⟩ : Fin n).castSucc := by
            intro eq; have := congrArg Fin.val eq; simp at this
          rw [heq2]
          simp only [hne_sc, ↓reduceIte]
          have hsub : (⟨(⟨k, by omega⟩ : Fin n).succ.val - 1, by omega⟩ : Fin (n + 1)) =
              (⟨k, by omega⟩ : Fin n).castSucc := by
            apply Fin.ext; simp
          rw [hsub]
        · have hnot1 : ¬(i.val ≤ k + 1) := by omega
          simp only [hnot1, ↓reduceDIte]
          have hne1 : i ≠ (⟨k, by omega⟩ : Fin n).castSucc := by
            intro eq; have := congrArg Fin.val eq; simp at this; omega
          have hne2 : i ≠ (⟨k, by omega⟩ : Fin n).succ := by
            intro eq; have := congrArg Fin.val eq; simp at this; omega
          simp only [hne1, hne2, ↓reduceIte]

theorem moveRowToZero_row {n : Nat} (A : Matrix (n + 1)) (r i : Fin (n + 1)) :
    moveRowToZero A r i = A (moveRowPerm r i) :=
  moveRowToZeroAux_row r.val r.isLt A i

theorem moveRowPerm_inj {n : Nat} (r : Fin (n + 1)) {i₁ i₂ : Fin (n + 1)}
    (h : moveRowPerm r i₁ = moveRowPerm r i₂) : i₁ = i₂ := by
  have hv := congrArg Fin.val h
  simp only [moveRowPerm] at hv
  apply Fin.ext
  by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
  · omega
  · simp only [h1, h2, ↓reduceDIte] at hv
    by_cases hl2 : i₂.val ≤ r.val
    · simp only [hl2, ↓reduceDIte] at hv; omega
    · simp only [hl2, ↓reduceDIte] at hv; omega
  · simp only [h1, h2, ↓reduceDIte] at hv
    by_cases hl1 : i₁.val ≤ r.val
    · simp only [hl1, ↓reduceDIte] at hv; omega
    · simp only [hl1, ↓reduceDIte] at hv; omega
  · simp only [h1, h2, ↓reduceDIte] at hv
    by_cases hl1 : i₁.val ≤ r.val <;> by_cases hl2 : i₂.val ≤ r.val <;>
      simp only [hl1, hl2, ↓reduceDIte] at hv <;> omega

private theorem det_eq_two_rows_lt {m : Nat} (A : Matrix (m + 2)) (r₁ r₂ : Fin (m + 2))
    (hlt : r₁.val < r₂.val) (heq : A r₁ = A r₂) : det A = 0 := by
  let A1 := moveRowToZero A r₁
  have hA1_0 : A1 0 = A r₁ := by dsimp only [A1]; rw [moveRowToZero_row]; simp [moveRowPerm]
  have hA1_r2 : A1 r₂ = A r₂ := by
    dsimp only [A1]; rw [moveRowToZero_row]; simp only [moveRowPerm]
    have h1 : r₂.val ≠ 0 := by omega
    have h2 : ¬(r₂.val ≤ r₁.val) := by omega
    simp only [h1, h2, ↓reduceDIte]
  let A2 := moveRowToZero A1 r₂
  have hA2_0 : A2 0 = A r₂ := by
    dsimp only [A2]; rw [moveRowToZero_row]; simp only [moveRowPerm]; simp [hA1_r2]
  have hA2_1 : A2 1 = A r₁ := by
    dsimp only [A2]; rw [moveRowToZero_row]; simp only [moveRowPerm]
    have h1 : (1 : Fin (m + 2)).val ≠ 0 := by
      have : (1 : Fin (m + 2)).val = 1 := rfl
      omega
    have hle : (1 : Fin (m + 2)).val ≤ r₂.val := by
      have : (1 : Fin (m + 2)).val = 1 := rfl
      omega
    simp only [h1, hle, ↓reduceDIte]
    have h0 : (⟨(1 : Fin (m + 2)).val - 1, by omega⟩ : Fin (m + 2)) = 0 := by
      apply Fin.ext; rfl
    rw [h0, hA1_0]
  have hdet1 : det A1 = signOf r₁.val * det A := det_moveRowToZero A r₁
  have hdet2 : det A2 = signOf r₂.val * det A1 := det_moveRowToZero A1 r₂
  have hz : det A2 = 0 := det_eq_row0_row1 A2 (by rw [hA2_0, hA2_1, heq])
  rw [hdet1] at hdet2
  have hmul : signOf r₂.val * (signOf r₁.val * det A) = 0 := by rw [← hdet2, hz]
  have hmul2 : signOf r₁.val * (signOf r₂.val * (signOf r₂.val * (signOf r₁.val * det A))) = 0 := by
    rw [hmul]; simp
  rw [← Int.mul_assoc (signOf r₂.val) (signOf r₂.val), signOf_sq, Int.one_mul,
      ← Int.mul_assoc (signOf r₁.val) (signOf r₁.val), signOf_sq, Int.one_mul] at hmul2
  exact hmul2

theorem det_eq_two_rows {n : Nat} (A : Matrix n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂)
    (heq : A r₁ = A r₂) : det A = 0 := by
  cases n with
  | zero => exact r₁.elim0
  | succ m =>
    cases m with
    | zero =>
      have : r₁ = r₂ := Fin.ext (by omega)
      exact False.elim (hne this)
    | succ m' =>
      by_cases hlt : r₁.val < r₂.val
      · exact det_eq_two_rows_lt A r₁ r₂ hlt heq
      · have hgt : r₂.val < r₁.val := by
          have : r₁.val ≠ r₂.val := fun eq => hne (Fin.ext eq)
          omega
        exact det_eq_two_rows_lt A r₂ r₁ hgt heq.symm

/-- Elementary row addition `row k := row k + c * row i` (`i ≠ k`) preserves `det`. -/
theorem det_row_add_smul {n : Nat} (A : Matrix n) (k i : Fin n) (hne : i ≠ k) (c : Int) :
    det (setRow A k (fun j => A k j + c * A i j)) = det A := by
  rw [det_setRow_add, setRow_self, det_setRow_smul]
  have hz : det (setRow A k (A i)) = 0 :=
    det_eq_two_rows (setRow A k (A i)) i k hne (by funext j; simp [setRow, hne])
  rw [hz]; omega

/-- Adding rows `1..m` into row `0` preserves `det` (so zero column sums imply `det = 0`). -/
theorem det_zero_col_sums {n : Nat} (A : Matrix (n + 1)) (h : ∀ j, finSum (fun i => A i j) = 0) :
    det A = 0 := by
  suffices aux : ∀ k : Nat, (hk : k ≤ n) →
      det (setRow A 0 (fun j => finSum (fun i : Fin (k + 1) => A ⟨i.val, by omega⟩ j))) = det A by
    have hfull := aux n (Nat.le_refl n)
    have hzero : setRow A 0 (fun j => finSum (fun i : Fin (n + 1) => A ⟨i.val, by omega⟩ j)) =
        setRow A 0 (fun _ => 0) := by
      funext i j; simp only [setRow]; split
      · exact h j
      · rfl
    rw [hzero] at hfull
    have hz : det (setRow A 0 (fun _ => 0)) = 0 := det_zero_row _ 0 (by simp [setRow])
    omega
  intro k hk
  induction k with
  | zero =>
    have h0 : setRow A 0 (fun j => finSum (fun i : Fin 1 => A ⟨i.val, by omega⟩ j)) = A := by
      funext i j; simp only [setRow]; split
      · rename_i e; subst e; simp [finSum]
      · rfl
    rw [h0]
  | succ k ih =>
    let B := setRow A 0 (fun j => finSum (fun i : Fin (k + 1) => A ⟨i.val, by omega⟩ j))
    have hstep := det_row_add_smul B 0 ⟨k + 1, by omega⟩ (by
      intro eq; have := congrArg Fin.val eq; simp at this) 1
    have hB : det B = det A := ih (by omega)
    have hEq : setRow B 0 (fun j => B 0 j + 1 * B ⟨k + 1, by omega⟩ j) =
        setRow A 0 (fun j => finSum (fun i : Fin (k + 2) => A ⟨i.val, by omega⟩ j)) := by
      funext i j
      simp only [setRow, B]
      split
      · rename_i e; subst e
        have hne : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
          intro eq; have := congrArg Fin.val eq; simp at this
        simp only [hne, ↓reduceIte, Int.one_mul]
        rw [finSum_skipIdx ⟨k + 1, by omega⟩ (fun x : Fin (k + 2) => A ⟨x.val, by omega⟩ j)]
        have hsub : finSum (fun x : Fin (k + 1) =>
            A ⟨(skipIdx (⟨k + 1, by omega⟩ : Fin (k + 2)) x).val, by omega⟩ j) =
            finSum (fun x : Fin (k + 1) => A ⟨x.val, by omega⟩ j) := by
          refine finSum_congr fun x => ?_
          congr 1; apply Fin.ext
          rw [skipIdx_val]; have hx : x.val < k + 1 := x.isLt
          simp only [hx, ↓reduceIte]
        have hlast : A ⟨(⟨k + 1, by omega⟩ : Fin (k + 2)).val, by omega⟩ j = A ⟨k + 1, by omega⟩ j := rfl
        rw [hsub, hlast]; omega
      · rfl
    rw [hEq] at hstep
    exact hstep.trans hB

/-! ## Section 2: Poincaré Network-Incidence Total Unimodularity & Consecutive-Interval TU -/

/-- A column is a directed network incidence column if every entry lies in `{-1, 0, 1}`,
at most one row has `+1`, and at most one row has `-1`. -/
def IsNetworkCol {n : Nat} (col : Fin n → Int) : Prop :=
  (∀ i, col i = -1 ∨ col i = 0 ∨ col i = 1) ∧
  (∀ i₁ i₂, col i₁ = 1 → col i₂ = 1 → i₁ = i₂) ∧
  (∀ i₁ i₂, col i₁ = -1 → col i₂ = -1 → i₁ = i₂)

def IsNetworkMatrix {n : Nat} (B : Matrix n) : Prop :=
  ∀ j, IsNetworkCol (fun i => B i j)

theorem isNetworkCol_drop_row {n : Nat} {col : Fin (n + 1) → Int} (h : IsNetworkCol col)
    (r : Fin (n + 1)) : IsNetworkCol (fun i : Fin n => col (skipIdx r i)) := by
  refine ⟨fun i => h.1 _, fun i₁ i₂ h1 h2 => ?_, fun i₁ i₂ h1 h2 => ?_⟩
  · exact skipIdx_inj (h.2.1 _ _ h1 h2)
  · exact skipIdx_inj (h.2.2 _ _ h1 h2)

theorem isNetworkMatrix_moveRowToZero {n : Nat} {B : Matrix (n + 1)} (h : IsNetworkMatrix B)
    (r : Fin (n + 1)) : IsNetworkMatrix (moveRowToZero B r) := by
  intro j
  have hcol := h j
  have hrow : ∀ i, moveRowToZero B r i j = B (moveRowPerm r i) j := fun i =>
    congrFun (moveRowToZero_row B r i) j
  refine ⟨fun i => ?_, fun i₁ i₂ h1 h2 => ?_, fun i₁ i₂ h1 h2 => ?_⟩
  · dsimp only; rw [hrow]; exact hcol.1 _
  · dsimp only at h1 h2; rw [hrow] at h1 h2; exact moveRowPerm_inj r (hcol.2.1 _ _ h1 h2)
  · dsimp only at h1 h2; rw [hrow] at h1 h2; exact moveRowPerm_inj r (hcol.2.2 _ _ h1 h2)

/-- A network column with both a `+1` entry and a `-1` entry sums to `0`. -/
theorem network_col_both_sum_zero {n : Nat} {col : Fin n → Int} (h : IsNetworkCol col)
    {iP iN : Fin n} (hP : col iP = 1) (hN : col iN = -1) :
    finSum col = 0 := by
  cases n with
  | zero => exact iP.elim0
  | succ m =>
    rw [finSum_skipIdx iP col, hP]
    have hne : iN ≠ iP := by intro eq; subst eq; omega
    obtain ⟨iN', hiN'⟩ := exists_skipIdx_eq hne
    have hsingle : finSum (fun k : Fin m => col (skipIdx iP k)) = col (skipIdx iP iN') := by
      refine finSum_eq_single _ iN' fun k hk => ?_
      have hk_ne_P : skipIdx iP k ≠ iP := skipIdx_ne iP k
      have hk_ne_N : skipIdx iP k ≠ iN := by
        rw [← hiN']; intro eq; exact hk (skipIdx_inj eq)
      rcases h.1 (skipIdx iP k) with hneg | hzero | hpos
      · exact False.elim (hk_ne_N (h.2.2 _ _ hneg hN))
      · exact hzero
      · exact False.elim (hk_ne_P (h.2.1 _ _ hpos hP))
    rw [hsingle, hiN', hN]; omega

/-- **Poincaré's Total Unimodularity Theorem** (for all `n : Nat`):
Every `n × n` directed network-incidence matrix has determinant in `{-1, 0, 1}`. -/
theorem network_incidence_det_tu : ∀ (n : Nat) (B : Matrix n), IsNetworkMatrix B →
    det B = -1 ∨ det B = 0 ∨ det B = 1
  | 0, _, _ => Or.inr (Or.inr rfl)
  | m + 1, B, hB => by
    by_cases hAllBoth : ∀ j : Fin (m + 1), (∃ i, B i j = 1) ∧ (∃ i, B i j = -1)
    · -- Case 3: Every column has both `+1` and `-1`, so every column sums to `0` → `det B = 0`.
      right; left
      refine det_zero_col_sums B fun j => ?_
      obtain ⟨⟨iP, hP⟩, ⟨iN, hN⟩⟩ := hAllBoth j
      exact network_col_both_sum_zero (hB j) hP hN
    · -- Some column `j` lacks `+1` or lacks `-1`.
      have hEx : ∃ j : Fin (m + 1), ¬((∃ i, B i j = 1) ∧ (∃ i, B i j = -1)) :=
        Classical.byContradiction fun hno =>
          hAllBoth fun j => Classical.byContradiction fun hj => hno ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hEx
      by_cases hAnyNz : ∃ i : Fin (m + 1), B i j ≠ 0
      · -- Case 2: Column `j` has a UNIQUE nonzero entry at `i₀` (`±1`)!
        obtain ⟨i₀, hi₀⟩ := hAnyNz
        have huniq : ∀ i : Fin (m + 1), i ≠ i₀ → B i j = 0 := by
          intro i hi
          rcases (hB j).1 i with hneg | hzero | hpos
          · rcases (hB j).1 i₀ with hneg0 | hzero0 | hpos0
            · exact False.elim (hi ((hB j).2.2 i i₀ hneg hneg0))
            · exact False.elim (hi₀ hzero0)
            · exact False.elim (hj ⟨⟨i₀, hpos0⟩, ⟨i, hneg⟩⟩)
          · exact hzero
          · rcases (hB j).1 i₀ with hneg0 | hzero0 | hpos0
            · exact False.elim (hj ⟨⟨i, hpos⟩, ⟨i₀, hneg0⟩⟩)
            · exact False.elim (hi₀ hzero0)
            · exact False.elim (hi ((hB j).2.1 i i₀ hpos hpos0))
        let B' := moveRowToZero B i₀
        have hB'_net : IsNetworkMatrix B' := isNetworkMatrix_moveRowToZero hB i₀
        have hB'_0 : B' 0 j = B i₀ j := by
          have := congrFun (moveRowToZero_row B i₀ 0) j; simpa [B', moveRowPerm] using this
        have hB'_rest : ∀ r : Fin m, B' r.succ j = 0 := by
          intro r
          have hm := congrFun (moveRowToZero_row B i₀ r.succ) j
          dsimp only [B']; rw [hm]; simp only [moveRowPerm]
          have hne0 : r.succ.val ≠ 0 := by simp
          simp only [hne0, ↓reduceDIte]
          by_cases hle : r.succ.val ≤ i₀.val
          · simp only [hle, ↓reduceDIte]
            exact huniq ⟨r.succ.val - 1, by omega⟩ (by
              intro eq
              have hv := congrArg Fin.val eq
              have hr : r.succ.val = r.val + 1 := rfl
              simp only at hv
              omega)
          · simp only [hle, ↓reduceDIte]
            exact huniq r.succ (by
              intro eq; have := congrArg Fin.val eq; omega)
        have hdetB' : det B' = signOf j.val * B' 0 j * det (minor B' 0 j) := by
          conv => lhs; unfold det
          refine finSum_eq_single _ j fun k hkj => ?_
          obtain ⟨j', hj'⟩ := exists_skipIdx_eq (Ne.symm hkj)
          have hz : det (minor B' 0 k) = 0 := det_zero_col (minor B' 0 k) j' fun r => by
            simp only [minor, skipIdx_zero, hj', hB'_rest r]
          simp [hz]
        have hminor_net : IsNetworkMatrix (minor B' 0 j) := fun c =>
          isNetworkCol_drop_row (hB'_net (skipIdx j c)) 0
        have hih := network_incidence_det_tu m (minor B' 0 j) hminor_net
        have hdet_rel : det B' = signOf i₀.val * det B := det_moveRowToZero B i₀
        have hB_eq : det B = signOf i₀.val * (signOf j.val * B i₀ j * det (minor B' 0 j)) := by
          rw [← hB'_0, ← hdetB', hdet_rel, ← Int.mul_assoc, signOf_sq, Int.one_mul]
        rw [hB_eq]
        have hval : B i₀ j = -1 ∨ B i₀ j = 1 := by
          rcases (hB j).1 i₀ with h1 | h0 | h1
          · exact Or.inl h1
          · exact False.elim (hi₀ h0)
          · exact Or.inr h1
        have hprod : B i₀ j * det (minor B' 0 j) = -1 ∨
            B i₀ j * det (minor B' 0 j) = 0 ∨ B i₀ j * det (minor B' 0 j) = 1 := by
          rcases hval with hv | hv <;> rcases hih with hd | hd | hd <;> rw [hv, hd] <;> decide
        have hstep1 := signOf_mul_in_tu (k := j.val) hprod
        rw [Int.mul_assoc (signOf j.val)]
        exact signOf_mul_in_tu (k := i₀.val) hstep1
      · -- Case 1: Column `j` is all zeros → `det B = 0`.
        right; left
        exact det_zero_col B j fun i =>
          Classical.byContradiction fun hnz => hAnyNz ⟨i, hnz⟩

/-- Unimodular multi-good basket shapes (`SingleGood`, `CompleteSet`, `IntervalBasket`). -/
inductive BasketShape where
  | singleGood (k : Nat)
  | completeSet
  | intervalBasket (start endIdx : Nat)
  deriving DecidableEq, Repr

/-- Resolve a `BasketShape` over `K` goods into its contiguous `[l, r]` span. -/
def BasketShape.span (K : Nat) : BasketShape → Option (Nat × Nat)
  | .singleGood k => if k < K then some (k, k) else none
  | .completeSet => if 0 < K then some (0, K - 1) else none
  | .intervalBasket l r => if l ≤ r ∧ r < K then some (l, r) else none

/-- Indicator vector entry `v_b[g] ∈ {0, 1}` for good `g`. -/
def BasketShape.indicator (K : Nat) (b : BasketShape) (g : Nat) : Int :=
  match b.span K with
  | some (l, r) => if l ≤ g ∧ g ≤ r then 1 else 0
  | none => 0

/-- Consecutive-ones row-difference transform: row `0` stays `A 0`, row `i + 1` becomes `A (i+1) - A i`. -/
def rowDiff {n : Nat} (A : Matrix n) : Matrix n :=
  fun i j =>
    if _ : i.val = 0 then A i j
    else A i j - A ⟨i.val - 1, by omega⟩ j

/-- `rowDiff A` preserves the exact determinant (`det (rowDiff A) = det A`). -/
theorem det_rowDiff {n : Nat} (A : Matrix n) : det (rowDiff A) = det A := by
  let partialDiff (t : Nat) : Matrix n := fun i j =>
    if _ : t ≤ i.val ∧ i.val ≠ 0 then A i j - A ⟨i.val - 1, by omega⟩ j else A i j
  have hstep : ∀ t : Nat, 1 ≤ t → t < n → det (partialDiff t) = det (partialDiff (t + 1)) := by
    intro t ht htn
    let k : Fin n := ⟨t, htn⟩
    let prev : Fin n := ⟨t - 1, by omega⟩
    have hne : prev ≠ k := by intro eq; have := congrArg Fin.val eq; simp [prev, k] at this; omega
    have hadd := det_row_add_smul (partialDiff (t + 1)) k prev hne (-1)
    have hEq : setRow (partialDiff (t + 1)) k
        (fun j => partialDiff (t + 1) k j + (-1) * partialDiff (t + 1) prev j) = partialDiff t := by
      funext i j
      simp only [setRow, partialDiff]
      by_cases hik : i = k
      · subst hik
        have h1 : ¬(t + 1 ≤ k.val ∧ k.val ≠ 0) := by dsimp only [k]; omega
        have h2 : ¬(t + 1 ≤ prev.val ∧ prev.val ≠ 0) := by dsimp only [prev]; omega
        have hprev_eq : (⟨k.val - 1, by omega⟩ : Fin n) = prev := by apply Fin.ext; simp [k, prev]
        simp only [↓reduceIte, h1, h2, ↓reduceDIte]
        split
        · rw [hprev_eq]; omega
        · rename_i hnot; dsimp only [k] at hnot; omega
      · simp only [hik, ↓reduceIte]
        have hval : i.val ≠ t := fun eq => hik (Fin.ext eq)
        by_cases hle : t ≤ i.val ∧ i.val ≠ 0
        · have hle' : t + 1 ≤ i.val ∧ i.val ≠ 0 := by omega
          simp only [hle, hle']
        · have hle' : ¬(t + 1 ≤ i.val ∧ i.val ≠ 0) := by omega
          simp only [hle, hle', ↓reduceDIte]
    rw [hEq] at hadd
    exact hadd
  suffices aux : ∀ t : Nat, 1 ≤ t → t ≤ n → det (partialDiff t) = det A by
    cases n with
    | zero => rfl
    | succ m =>
      have h1 := aux 1 (by omega) (by omega)
      have heq : partialDiff 1 = rowDiff A := by
        funext i j; simp only [partialDiff, rowDiff]
        by_cases h0 : i.val = 0
        · simp [h0]
        · have hge : 1 ≤ i.val := by omega
          simp [h0, hge]
      rw [← heq]; exact h1
  intro t ht htn
  have hdiff : ∀ d : Nat, t + d = n → det (partialDiff t) = det A := by
    intro d
    induction d generalizing t with
    | zero =>
      intro heq
      have hpn : partialDiff t = A := by
        funext i j; simp only [partialDiff]
        have hlt : ¬(t ≤ i.val ∧ i.val ≠ 0) := by omega
        simp only [hlt, ↓reduceDIte]
      rw [hpn]
    | succ d ih =>
      intro heq
      rw [hstep t ht (by omega)]
      exact ih (t + 1) (by omega) (by omega) (by omega)
  exact hdiff (n - t) (by omega)

/-- Any consecutive-ones column maps under `rowDiff` to a directed network-incidence column. -/
theorem rowDiff_consecutive_ones_is_network {n : Nat} (col : Fin n → Int) (l r : Nat)
    (rows : Fin n → Nat) (hmono : ∀ i₁ i₂ : Fin n, i₁.val < i₂.val → rows i₁ < rows i₂)
    (hcol : ∀ i, col i = if l ≤ rows i ∧ rows i ≤ r then 1 else 0) :
    IsNetworkCol (fun i =>
      if _ : i.val = 0 then col i else col i - col ⟨i.val - 1, by omega⟩) := by
  let d : Fin n → Int := fun i =>
    if _ : i.val = 0 then col i else col i - col ⟨i.val - 1, by omega⟩
  have hval : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 := by
    intro i; dsimp only [d]
    split
    · rw [hcol]; split <;> decide
    · rw [hcol, hcol]; split <;> split <;> decide
  have hpos_uniq : ∀ i₁ i₂ : Fin n, d i₁ = 1 → d i₂ = 1 → i₁ = i₂ := by
    intro i₁ i₂ h1 h2
    have hchar : ∀ i : Fin n, d i = 1 →
        (l ≤ rows i ∧ rows i ≤ r) ∧ (∀ j : Fin n, j.val < i.val → rows j < l) := by
      intro i hi
      dsimp only [d] at hi
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte, hcol] at hi
        split at hi
        · rename_i hin; exact ⟨hin, fun j hj => by omega⟩
        · omega
      · simp only [h0, ↓reduceDIte, hcol] at hi
        split at hi <;> split at hi
        · omega
        · rename_i hin hout
          have hlt : rows ⟨i.val - 1, by omega⟩ < rows i := hmono ⟨i.val - 1, by omega⟩ i (by simp; omega)
          have hprev_lt_l : rows ⟨i.val - 1, by omega⟩ < l := by omega
          refine ⟨hin, fun j hj => ?_⟩
          by_cases hjeq : j.val = i.val - 1
          · have : j = ⟨i.val - 1, by omega⟩ := Fin.ext hjeq
            rw [this]; exact hprev_lt_l
          · have hjl : rows j < rows ⟨i.val - 1, by omega⟩ := hmono j ⟨i.val - 1, by omega⟩ (by simp; omega)
            omega
        · omega
        · omega
    have c1 := hchar i₁ h1
    have c2 := hchar i₂ h2
    apply Fin.ext
    by_cases hlt : i₁.val < i₂.val
    · have := c2.2 i₁ hlt; omega
    · by_cases hgt : i₂.val < i₁.val
      · have := c1.2 i₂ hgt; omega
      · omega
  have hneg_uniq : ∀ i₁ i₂ : Fin n, d i₁ = -1 → d i₂ = -1 → i₁ = i₂ := by
    intro i₁ i₂ h1 h2
    have hchar : ∀ i : Fin n, d i = -1 →
        (r < rows i) ∧ (∀ j : Fin n, j.val < i.val → rows j ≤ r) := by
      intro i hi
      dsimp only [d] at hi
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte, hcol] at hi; split at hi <;> omega
      · simp only [h0, ↓reduceDIte, hcol] at hi
        split at hi <;> split at hi
        · omega
        · omega
        · rename_i hout hin
          have hlt : rows ⟨i.val - 1, by omega⟩ < rows i := hmono ⟨i.val - 1, by omega⟩ i (by simp; omega)
          have hgt_r : r < rows i := by omega
          refine ⟨hgt_r, fun j hj => ?_⟩
          by_cases hjeq : j.val = i.val - 1
          · have : j = ⟨i.val - 1, by omega⟩ := Fin.ext hjeq
            rw [this]; exact hin.2
          · have hjl : rows j < rows ⟨i.val - 1, by omega⟩ := hmono j ⟨i.val - 1, by omega⟩ (by simp; omega)
            omega
        · omega
    have c1 := hchar i₁ h1
    have c2 := hchar i₂ h2
    apply Fin.ext
    by_cases hlt : i₁.val < i₂.val
    · have := c2.2 i₁ hlt; omega
    · by_cases hgt : i₂.val < i₁.val
      · have := c1.2 i₂ hgt; omega
      · omega
  exact ⟨hval, hpos_uniq, hneg_uniq⟩

/-- **Main Theorem 2 (`interval_complete_set_tu`)**:
For ANY number of goods `K`, ANY submatrix dimension `m`, ANY strictly increasing subset of
goods `rows : Fin m → Nat`, and ANY `m` baskets drawn from `{SingleGood, CompleteSet,
IntervalBasket}`, the `m × m` demand submatrix `M i j = (baskets j).indicator K (rows i)`
has exact integer determinant in `{-1, 0, 1}`! -/
theorem interval_complete_set_tu (K m : Nat) (rows : Fin m → Nat)
    (hmono : ∀ i₁ i₂ : Fin m, i₁.val < i₂.val → rows i₁ < rows i₂)
    (baskets : Fin m → BasketShape) :
    let M : Matrix m := fun i j => (baskets j).indicator K (rows i)
    det M = -1 ∨ det M = 0 ∨ det M = 1 := by
  intro M
  rw [← det_rowDiff M]
  refine network_incidence_det_tu m (rowDiff M) fun j => ?_
  cases hsp : (baskets j).span K with
  | none =>
    have hzero : ∀ i : Fin m, rowDiff M i j = 0 := by
      intro i; simp only [rowDiff, M, BasketShape.indicator, hsp]
      split <;> rfl
    refine ⟨fun i => Or.inr (Or.inl (hzero i)),
      fun i₁ _ h1 => by dsimp only at h1; rw [hzero] at h1; omega,
      fun i₁ _ h1 => by dsimp only at h1; rw [hzero] at h1; omega⟩
  | some lr =>
    obtain ⟨l, r⟩ := lr
    exact rowDiff_consecutive_ones_is_network (fun i => M i j) l r rows hmono (fun i => by
      simp only [M, BasketShape.indicator, hsp])

/-- Concrete separation witness: Baldwin–Klemperer's Ann/Bo `2 × 2` demand matrix
(Ann's either-or normal `(1, -1)` + Bo's complete-set normal `(1, 1)`) has `det = 2 ∉ {-1, 0, 1}`. -/
def annBoMatrix : Matrix 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 1

theorem ann_bo_not_tu : det annBoMatrix = 2 ∧
    ¬(det annBoMatrix = -1 ∨ det annBoMatrix = 0 ∨ det annBoMatrix = 1) := by
  decide

/-! ## Section 3: Legendre–Fenchel Walrasian Certificate Soundness -/

inductive OrderSide where
  | buy
  | sell
  deriving DecidableEq, Repr

structure ValuationTier where
  limitPrice : Int
  lots : Nat
  deriving DecidableEq, Repr

/-- Piecewise-linear concave multi-good order on the unimodular boundary. -/
structure UnimodularOrder where
  basket : BasketShape
  side : OrderSide
  tiers : List ValuationTier
  deriving DecidableEq, Repr

/-- Total lot capacity `q_o = ∑_t lots_t`. -/
def tiersLots : List ValuationTier → Nat
  | [] => 0
  | t :: rest => t.lots + tiersLots rest

def UnimodularOrder.totalLots (o : UnimodularOrder) : Nat := tiersLots o.tiers

/-- Concavity invariant: non-negative, non-increasing marginal limits. -/
def ConcaveTiers : List ValuationTier → Prop
  | [] => True
  | [t] => 0 ≤ t.limitPrice
  | t₁ :: t₂ :: rest => 0 ≤ t₁.limitPrice ∧ t₂.limitPrice ≤ t₁.limitPrice ∧ ConcaveTiers (t₂ :: rest)

/-- Exact piecewise-linear primal valuation `u_o(z)` for `z ∈ [0, q_o]`. -/
def primalUtility : List ValuationTier → Nat → Int
  | [], _ => 0
  | t :: rest, z =>
    let take := min z t.lots
    (take : Int) * t.limitPrice + primalUtility rest (z - take)

theorem primalUtility_zero : ∀ tiers : List ValuationTier, primalUtility tiers 0 = 0
  | [] => rfl
  | _ :: rest => by simp [primalUtility, primalUtility_zero rest]

/-- Exact Legendre–Fenchel conjugate (tropical indirect utility)
`f_o(bp) = ∑_t lots_t * max(0, limit_t - bp)`. -/
def indirectUtility : List ValuationTier → Int → Int
  | [], _ => 0
  | t :: rest, bp =>
    (t.lots : Int) * max 0 (t.limitPrice - bp) + indirectUtility rest bp

/-- **Universal Fenchel–Young Weak Duality Inequality**:
For EVERY tier list, EVERY basket price `bp`, and EVERY feasible lot count `z ≤ tiersLots tiers`,
`u_o(z) - z * bp ≤ f_o(bp)`. -/
theorem fenchel_young_le (tiers : List ValuationTier) (bp : Int) :
    ∀ z, z ≤ tiersLots tiers →
      primalUtility tiers z - (z : Int) * bp ≤ indirectUtility tiers bp := by
  induction tiers with
  | nil =>
    intro z hz
    simp only [tiersLots] at hz
    have : z = 0 := by omega
    subst this
    simp [primalUtility, indirectUtility]
  | cons t rest ih =>
    intro z hz
    simp only [tiersLots] at hz
    simp only [primalUtility, indirectUtility]
    have hrem_le : z - min z t.lots ≤ tiersLots rest := by omega
    have hih := ih (z - min z t.lots) hrem_le
    have hz_split : (z : Int) = ((min z t.lots : Nat) : Int) + ((z - min z t.lots : Nat) : Int) := by
      omega
    have htake_le : ((min z t.lots : Nat) : Int) ≤ (t.lots : Int) := by omega
    have htake_nonneg : (0 : Int) ≤ ((min z t.lots : Nat) : Int) := by omega
    have hmargin_le : t.limitPrice - bp ≤ max 0 (t.limitPrice - bp) := Int.le_max_right _ _
    have hmax_nonneg : (0 : Int) ≤ max 0 (t.limitPrice - bp) := Int.le_max_left _ _
    have hstep1 : ((min z t.lots : Nat) : Int) * (t.limitPrice - bp) ≤
        ((min z t.lots : Nat) : Int) * max 0 (t.limitPrice - bp) :=
      Int.mul_le_mul_of_nonneg_left hmargin_le htake_nonneg
    have hstep2 : ((min z t.lots : Nat) : Int) * max 0 (t.limitPrice - bp) ≤
        (t.lots : Int) * max 0 (t.limitPrice - bp) :=
      Int.mul_le_mul_of_nonneg_right htake_le hmax_nonneg
    have hterm : ((min z t.lots : Nat) : Int) * t.limitPrice - ((min z t.lots : Nat) : Int) * bp ≤
        (t.lots : Int) * max 0 (t.limitPrice - bp) := by
      have : ((min z t.lots : Nat) : Int) * t.limitPrice - ((min z t.lots : Nat) : Int) * bp =
          ((min z t.lots : Nat) : Int) * (t.limitPrice - bp) := by rw [Int.mul_sub]
      omega
    have hmul : (z : Int) * bp =
        ((min z t.lots : Nat) : Int) * bp + ((z - min z t.lots : Nat) : Int) * bp := by
      rw [hz_split, Int.add_mul]
    omega

/-- Greedy optimal allocation attaining the Legendre–Fenchel conjugate on concave tiers. -/
def greedyOptAlloc : List ValuationTier → Int → Nat
  | [], _ => 0
  | t :: rest, bp => if bp < t.limitPrice then t.lots + greedyOptAlloc rest bp else 0

theorem greedyOptAlloc_le (tiers : List ValuationTier) (bp : Int) :
    greedyOptAlloc tiers bp ≤ tiersLots tiers := by
  induction tiers with
  | nil => simp [greedyOptAlloc, tiersLots]
  | cons t rest ih => simp only [greedyOptAlloc, tiersLots]; split <;> omega

private theorem indirectUtility_zero_of_all_le :
    ∀ (tiers : List ValuationTier) (bp : Int),
      (∀ t ∈ tiers, t.limitPrice ≤ bp) → indirectUtility tiers bp = 0
  | [], _, _ => rfl
  | t :: rest, bp, h => by
    simp only [indirectUtility]
    have ht : t.limitPrice ≤ bp := h t (List.mem_cons_self ..)
    have hmax : max 0 (t.limitPrice - bp) = 0 := by omega
    have hrest := indirectUtility_zero_of_all_le rest bp (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [hmax, hrest]; simp

private theorem concave_all_le_head :
    ∀ (t : ValuationTier) (rest : List ValuationTier),
      ConcaveTiers (t :: rest) → ∀ x ∈ rest, x.limitPrice ≤ t.limitPrice
  | _, [], _, _, hx => by cases hx
  | _, t₂ :: rest, hc, x, hx => by
    obtain ⟨_, h21, hrest⟩ := hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h21
    · exact Int.le_trans (concave_all_le_head t₂ rest hrest x hx') h21

/-- **Attainability**: on concave tiers, `indirectUtility tiers bp` is literally the maximum
of `u_o(z) - z * bp` over `0 ≤ z ≤ tiersLots tiers`, attained by `greedyOptAlloc`. -/
theorem fenchel_young_tight (tiers : List ValuationTier) (hc : ConcaveTiers tiers) (bp : Int) :
    primalUtility tiers (greedyOptAlloc tiers bp) - (greedyOptAlloc tiers bp : Int) * bp =
      indirectUtility tiers bp := by
  induction tiers with
  | nil => simp [primalUtility, greedyOptAlloc, indirectUtility]
  | cons t rest ih =>
    have hrest_c : ConcaveTiers rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hc.2.2
    simp only [greedyOptAlloc]
    split
    · rename_i hlt
      simp only [primalUtility, indirectUtility]
      have hmin : min (t.lots + greedyOptAlloc rest bp) t.lots = t.lots := by omega
      have hsub : t.lots + greedyOptAlloc rest bp - t.lots = greedyOptAlloc rest bp := by omega
      rw [hmin, hsub]
      have hmax : max 0 (t.limitPrice - bp) = t.limitPrice - bp := by omega
      rw [hmax, ← ih hrest_c]
      have hcast : ((t.lots + greedyOptAlloc rest bp : Nat) : Int) =
          (t.lots : Int) + (greedyOptAlloc rest bp : Int) := by omega
      rw [hcast, Int.add_mul, Int.mul_sub]
      omega
    · rename_i hge
      have hall : ∀ x ∈ (t :: rest), x.limitPrice ≤ bp := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact Int.le_trans (concave_all_le_head t rest hc x hx') (by omega)
      rw [primalUtility_zero, indirectUtility_zero_of_all_le (t :: rest) bp hall]
      simp

/-- Sum of `f 0 + ... + f (K - 1)`. -/
def sumGoods (K : Nat) (f : Nat → Int) : Int :=
  match K with
  | 0 => 0
  | k + 1 => sumGoods k f + f k

theorem sumGoods_zero (K : Nat) : sumGoods K (fun _ => 0) = 0 := by
  induction K with
  | zero => rfl
  | succ k ih => simp [sumGoods, ih]

theorem sumGoods_congr {K : Nat} {f g : Nat → Int} (h : ∀ k < K, f k = g k) :
    sumGoods K f = sumGoods K g := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [sumGoods]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumGoods_add (K : Nat) (f g : Nat → Int) :
    sumGoods K (fun k => f k + g k) = sumGoods K f + sumGoods K g := by
  induction K with
  | zero => rfl
  | succ k ih => simp only [sumGoods, ih]; omega

theorem sumGoods_mul_left (K : Nat) (c : Int) (f : Nat → Int) :
    sumGoods K (fun k => c * f k) = c * sumGoods K f := by
  induction K with
  | zero => simp [sumGoods]
  | succ k ih => simp only [sumGoods, ih, Int.mul_add]

theorem sumGoods_le (K : Nat) (f g : Nat → Int) (h : ∀ k < K, f k ≤ g k) :
    sumGoods K f ≤ sumGoods K g := by
  induction K with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumGoods]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

/-- Basket price `<p, v_b> = ∑_{k < K} p_k * v_b[k]`. -/
def basketPrice (K : Nat) (prices : Nat → Int) (b : BasketShape) : Int :=
  sumGoods K fun k => prices k * b.indicator K k

/-- `O(1)` prefix-sum evaluation matching `pqois-clearing/src/unimodular.rs`. -/
theorem basketPrice_eq_prefix_diff (K : Nat) (prices : Nat → Int) (b : BasketShape)
    (l r : Nat) (hsp : b.span K = some (l, r)) (hlr : l ≤ r) (hrK : r < K) :
    basketPrice K prices b = sumGoods (r + 1) prices - sumGoods l prices := by
  unfold basketPrice
  suffices aux : ∀ n : Nat,
      sumGoods n (fun k => prices k * (if l ≤ k ∧ k ≤ r then 1 else 0)) =
        sumGoods (min n (r + 1)) prices - sumGoods (min n l) prices by
    have hcongr : sumGoods K (fun k => prices k * b.indicator K k) =
        sumGoods K (fun k => prices k * (if l ≤ k ∧ k ≤ r then 1 else 0)) :=
      sumGoods_congr fun k _ => by simp only [BasketShape.indicator, hsp]
    rw [hcongr, aux K, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  intro n
  induction n with
  | zero => simp [sumGoods]
  | succ m ih =>
    simp only [sumGoods, ih]
    by_cases hin : l ≤ m ∧ m ≤ r
    · simp only [hin, and_self, ↓reduceIte, Int.mul_one]
      have h1 : min (m + 1) (r + 1) = m + 1 := by omega
      have h2 : min m (r + 1) = m := by omega
      have h3 : min (m + 1) l = l := by omega
      have h4 : min m l = l := by omega
      rw [h1, h2, h3, h4]; simp only [sumGoods]; omega
    · simp only [hin, ↓reduceIte, Int.mul_zero]
      by_cases hlt : m < l
      · have h1 : min (m + 1) (r + 1) = m + 1 := by omega
        have h2 : min m (r + 1) = m := by omega
        have h3 : min (m + 1) l = m + 1 := by omega
        have h4 : min m l = m := by omega
        rw [h1, h2, h3, h4]; simp only [sumGoods]; omega
      · have h1 : min (m + 1) (r + 1) = r + 1 := by omega
        have h2 : min m (r + 1) = r + 1 := by omega
        have h3 : min (m + 1) l = l := by omega
        have h4 : min m l = l := by omega
        rw [h1, h2, h3, h4]; omega

/-- Optional complete-set mint/merge conversion facility (`VenueSetFacility`). -/
structure VenueFacility where
  setPrice : Int
  maxSets : Nat
  deriving DecidableEq, Repr

def venueProfit (fac : VenueFacility) (K : Nat) (prices : Nat → Int) (y : Int) : Int :=
  y * (sumGoods K prices - fac.setPrice)

def VenueCertOk (fac : VenueFacility) (K : Nat) (prices : Nat → Int) (y : Int) : Prop :=
  0 ≤ fac.setPrice ∧
  -(fac.maxSets : Int) ≤ y ∧ y ≤ (fac.maxSets : Int) ∧
  (y < (fac.maxSets : Int) → sumGoods K prices ≤ fac.setPrice) ∧
  (-(fac.maxSets : Int) < y → fac.setPrice ≤ sumGoods K prices)

theorem venue_maximizes_profit {fac : VenueFacility} {K : Nat} {prices : Nat → Int} {y : Int}
    (hok : VenueCertOk fac K prices y) :
    ∀ y' : Int, -(fac.maxSets : Int) ≤ y' → y' ≤ (fac.maxSets : Int) →
      venueProfit fac K prices y' ≤ venueProfit fac K prices y := by
  intro y' hlo hhi
  obtain ⟨_, hyLo, hyHi, hUpper, hLower⟩ := hok
  unfold venueProfit
  by_cases hpos : 0 < sumGoods K prices - fac.setPrice
  · have hyMax : y = (fac.maxSets : Int) :=
      Classical.byContradiction fun hne => by
        have := hUpper (by omega); omega
    rw [hyMax]
    exact Int.mul_le_mul_of_nonneg_right hhi (by omega)
  · by_cases hneg : sumGoods K prices - fac.setPrice < 0
    · have hyMin : y = -(fac.maxSets : Int) :=
        Classical.byContradiction fun hne => by
          have := hLower (by omega); omega
      rw [hyMin]
      have h1 : 0 ≤ (y' - -(fac.maxSets : Int)) * (-(sumGoods K prices - fac.setPrice)) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : (y' - -(fac.maxSets : Int)) * (-(sumGoods K prices - fac.setPrice)) =
          (-(fac.maxSets : Int)) * (sumGoods K prices - fac.setPrice) -
          y' * (sumGoods K prices - fac.setPrice) := by
        rw [Int.sub_mul, Int.mul_neg, Int.mul_neg]; omega
      omega
    · have h0 : sumGoods K prices - fac.setPrice = 0 := by omega
      simp [h0]

/-- Executable checker for `VenueCertOk`. -/
def checkVenueCert (fac : VenueFacility) (K : Nat) (prices : Nat → Int) (y : Int) : Bool :=
  decide (0 ≤ fac.setPrice) &&
  decide (-(fac.maxSets : Int) ≤ y) &&
  decide (y ≤ (fac.maxSets : Int)) &&
  (!(decide (y < (fac.maxSets : Int))) || decide (sumGoods K prices ≤ fac.setPrice)) &&
  (!(decide (-(fac.maxSets : Int) < y)) || decide (fac.setPrice ≤ sumGoods K prices))

theorem checkVenueCert_ok {fac : VenueFacility} {K : Nat} {prices : Nat → Int} {y : Int}
    (h : checkVenueCert fac K prices y = true) :
    VenueCertOk fac K prices y := by
  simp only [checkVenueCert, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun hlt => ?_, fun hgt => ?_⟩
  · rcases h4 with hn | hle
    · exact False.elim (hn hlt)
    · exact hle
  · rcases h5 with hn | hle
    · exact False.elim (hn hgt)
    · exact hle

theorem venue_maximizes_profit_of_check {fac : VenueFacility} {K : Nat} {prices : Nat → Int} {y : Int}
    (h : checkVenueCert fac K prices y = true) :
    ∀ y' : Int, -(fac.maxSets : Int) ≤ y' → y' ≤ (fac.maxSets : Int) →
      venueProfit fac K prices y' ≤ venueProfit fac K prices y :=
  venue_maximizes_profit (checkVenueCert_ok h)

/-- Succinct primal-dual Walrasian equilibrium certificate. -/
structure WalrasianCert where
  prices : Nat → Int
  alloc : List Nat
  dualWitness : List Int
  venueSets : Int
  disposal : Nat → Nat

/-- Aggregate demand on good `k` across orders and allocations. -/
def aggAlloc (K : Nat) : List UnimodularOrder → List Nat → Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | o :: os, z :: zs, k => (z : Int) * o.basket.indicator K k + aggAlloc K os zs k

/-- Aggregate seller-supplied lots on good `k`. -/
def aggSellSupply (K : Nat) : List UnimodularOrder → Nat → Int
  | [], _ => 0
  | o :: os, k =>
    (if o.side = .sell then (o.totalLots : Int) * o.basket.indicator K k else 0) +
      aggSellSupply K os k

/-- Effective batch supply on good `k`: external supply + seller supply + venue minted sets `y*`. -/
def effectiveSupply (K : Nat) (orders : List UnimodularOrder) (extSupply : Nat → Int)
    (venueSets : Int) (k : Nat) : Int :=
  extSupply k + aggSellSupply K orders k + venueSets

/-- Total primal social welfare `∑_o u_o(z_o)`. -/
def totalPrimalWelfare : List UnimodularOrder → List Nat → Int
  | [], _ => 0
  | _, [] => 0
  | o :: os, z :: zs => primalUtility o.tiers z + totalPrimalWelfare os zs

/-- Sum of exact Legendre–Fenchel indirect utilities `∑_o f_o(<p, v_o>)`. -/
def totalIndirectUtility (K : Nat) (prices : Nat → Int) : List UnimodularOrder → Int
  | [] => 0
  | o :: os => indirectUtility o.tiers (basketPrice K prices o.basket) + totalIndirectUtility K prices os

/-- Sum of claimed dual witnesses in a certificate. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- Exact payment-welfare dot product identity:
`∑_{k < K} p_k * aggAlloc(k) = ∑_o z_o * basketPrice(o)`. -/
def totalOrderPayment (K : Nat) (prices : Nat → Int) : List UnimodularOrder → List Nat → Int
  | [], _ => 0
  | _, [] => 0
  | o :: os, z :: zs => (z : Int) * basketPrice K prices o.basket + totalOrderPayment K prices os zs

theorem innerProd_aggAlloc_eq_payments (K : Nat) (prices : Nat → Int) :
    ∀ (orders : List UnimodularOrder) (alloc : List Nat),
      sumGoods K (fun k => prices k * aggAlloc K orders alloc k) =
        totalOrderPayment K prices orders alloc
  | [], _ => by
    simp only [aggAlloc, totalOrderPayment, Int.mul_zero]
    exact sumGoods_zero K
  | _ :: _, [] => by
    simp only [aggAlloc, totalOrderPayment, Int.mul_zero]
    exact sumGoods_zero K
  | o :: os, z :: zs => by
    simp only [aggAlloc, totalOrderPayment, basketPrice]
    have hsplit : sumGoods K (fun k => prices k * ((z : Int) * o.basket.indicator K k + aggAlloc K os zs k)) =
        sumGoods K (fun k => (z : Int) * (prices k * o.basket.indicator K k)) +
        sumGoods K (fun k => prices k * aggAlloc K os zs k) := by
      rw [← sumGoods_add]
      refine sumGoods_congr fun k _ => ?_
      rw [Int.mul_add, Int.mul_left_comm]
    rw [hsplit, sumGoods_mul_left, innerProd_aggAlloc_eq_payments K prices os zs]

/-- Per-order Fenchel–Young certificate check mirroring `verify_walrasian_certificate`. -/
def OrdersCertOk (K : Nat) (prices : Nat → Int) :
    List UnimodularOrder → List Nat → List Int → Prop
  | [], [], [] => True
  | o :: os, z :: zs, f :: fs =>
    o.basket.span K ≠ none ∧
    z ≤ o.totalLots ∧
    f = indirectUtility o.tiers (basketPrice K prices o.basket) ∧
    primalUtility o.tiers z - (z : Int) * basketPrice K prices o.basket = f ∧
    OrdersCertOk K prices os zs fs
  | _, _, _ => False

/-- Full `O(M + K)` Walrasian equilibrium certificate predicate (`verify_walrasian_certificate`). -/
structure CertValid (K : Nat) (orders : List UnimodularOrder) (extSupply : Nat → Int)
    (fac : Option VenueFacility) (cert : WalrasianCert) : Prop where
  posK : 0 < K
  pricesNonNeg : ∀ k < K, 0 ≤ cert.prices k
  compSlack : ∀ k < K, 0 < cert.disposal k → cert.prices k = 0
  facilityOk : match fac with
    | none => cert.venueSets = 0
    | some f => VenueCertOk f K cert.prices cert.venueSets
  ordersOk : OrdersCertOk K cert.prices orders cert.alloc cert.dualWitness
  marketClears : ∀ k < K,
    0 ≤ effectiveSupply K orders extSupply cert.venueSets k ∧
    aggAlloc K orders cert.alloc k + (cert.disposal k : Int) =
      effectiveSupply K orders extSupply cert.venueSets k

theorem ordersCertOk_individual_opt {K : Nat} {prices : Nat → Int} :
    ∀ {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int},
      OrdersCertOk K prices orders alloc duals →
      ∀ i (hi : i < orders.length),
        ∃ z_i, alloc[i]? = some z_i ∧ z_i ≤ orders[i].totalLots ∧
          ∀ z', z' ≤ orders[i].totalLots →
            primalUtility orders[i].tiers z' - (z' : Int) * basketPrice K prices orders[i].basket ≤
            primalUtility orders[i].tiers z_i - (z_i : Int) * basketPrice K prices orders[i].basket
  | [], _, _, _, i, hi => by simp at hi
  | _ :: _, [], _, h, _, _ => by cases h
  | _ :: _, _ :: _, [], h, _, _ => by cases h
  | o :: os, z :: zs, f :: fs, h, i, hi => by
    obtain ⟨_, hz, hf, hfy, hrest⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, List.getElem_cons_zero]
      refine ⟨z, rfl, hz, fun z' hz' => ?_⟩
      rw [hfy, hf]
      exact fenchel_young_le o.tiers (basketPrice K prices o.basket) z' hz'
    | succ i' =>
      exact ordersCertOk_individual_opt hrest i' (by simpa using hi)

theorem ordersCertOk_welfare_sum {K : Nat} {prices : Nat → Int} :
    ∀ {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int},
      OrdersCertOk K prices orders alloc duals →
      totalPrimalWelfare orders alloc - totalOrderPayment K prices orders alloc = sumList duals ∧
      sumList duals = totalIndirectUtility K prices orders
  | [], [], [], _ => ⟨by simp [totalPrimalWelfare, totalOrderPayment, sumList], rfl⟩
  | o :: os, z :: zs, f :: fs, h => by
    obtain ⟨_, _, hf, hfy, hrest⟩ := h
    obtain ⟨h1, h2⟩ := ordersCertOk_welfare_sum hrest
    simp only [totalPrimalWelfare, totalOrderPayment, sumList, totalIndirectUtility]
    constructor <;> omega

/-- Executable per-order Fenchel–Young certificate checker mirroring `verify_walrasian_certificate`. -/
def checkOrdersCert (K : Nat) (prices : Nat → Int) :
    List UnimodularOrder → List Nat → List Int → Bool
  | [], [], [] => true
  | o :: os, z :: zs, f :: fs =>
    (o.basket.span K).isSome &&
    decide (z ≤ o.totalLots) &&
    decide (f = indirectUtility o.tiers (basketPrice K prices o.basket)) &&
    decide (primalUtility o.tiers z - (z : Int) * basketPrice K prices o.basket = f) &&
    checkOrdersCert K prices os zs fs
  | _, _, _ => false

theorem checkOrdersCert_ok {K : Nat} {prices : Nat → Int} :
    ∀ {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int},
      checkOrdersCert K prices orders alloc duals = true →
      OrdersCertOk K prices orders alloc duals
  | [], [], [], _ => trivial
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [checkOrdersCert] at h
  | o :: os, z :: zs, f :: fs, h => by
    simp only [checkOrdersCert, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hspan, hz⟩, hf⟩, hfy⟩, hrest⟩ := h
    refine ⟨fun hnone => by simp [hnone] at hspan, hz, hf, hfy, checkOrdersCert_ok hrest⟩

theorem ordersCertOk_individual_opt_of_check {K : Nat} {prices : Nat → Int}
    {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int}
    (h : checkOrdersCert K prices orders alloc duals = true) :
    ∀ i (hi : i < orders.length),
      ∃ z_i, alloc[i]? = some z_i ∧ z_i ≤ orders[i].totalLots ∧
        ∀ z', z' ≤ orders[i].totalLots →
          primalUtility orders[i].tiers z' - (z' : Int) * basketPrice K prices orders[i].basket ≤
          primalUtility orders[i].tiers z_i - (z_i : Int) * basketPrice K prices orders[i].basket :=
  ordersCertOk_individual_opt (checkOrdersCert_ok h)

theorem ordersCertOk_welfare_sum_of_check {K : Nat} {prices : Nat → Int}
    {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int}
    (h : checkOrdersCert K prices orders alloc duals = true) :
    totalPrimalWelfare orders alloc - totalOrderPayment K prices orders alloc = sumList duals ∧
    sumList duals = totalIndirectUtility K prices orders :=
  ordersCertOk_welfare_sum (checkOrdersCert_ok h)

/-- Universal weak duality bound for ANY feasible allocation profile `alloc'`. -/
def FeasibleAllocs : List UnimodularOrder → List Nat → Prop
  | [], [] => True
  | o :: os, z :: zs => z ≤ o.totalLots ∧ FeasibleAllocs os zs
  | _, _ => False

theorem orders_weak_duality_le (K : Nat) (prices : Nat → Int) :
    ∀ (orders : List UnimodularOrder) (alloc' : List Nat),
      FeasibleAllocs orders alloc' →
      totalPrimalWelfare orders alloc' - totalOrderPayment K prices orders alloc' ≤
        totalIndirectUtility K prices orders
  | [], [], _ => by simp [totalPrimalWelfare, totalOrderPayment, totalIndirectUtility]
  | o :: os, z :: zs, ⟨hz, hrest⟩ => by
    have h1 := fenchel_young_le o.tiers (basketPrice K prices o.basket) z hz
    have h2 := orders_weak_duality_le K prices os zs hrest
    simp only [totalPrimalWelfare, totalOrderPayment, totalIndirectUtility]
    omega

/-- **Main Theorem 1 (`walrasian_certificate_sound`)**:
Passing `CertValid` (even when generated by an arbitrarily corrupt committee) implies:
1. Every order `i` (`SingleGood`, `CompleteSet`, or `IntervalBasket`) simultaneously maximizes
   `u_i(z) - z * <p*, v_i>` over ALL feasible integer lot counts `z' ∈ [0, q_i]`.
2. Any attached venue complete-set facility maximizes profit over `[-maxSets, +maxSets]`.
3. Every good `k < K` clears supply with exact complementary slackness `p*_k * d_k = 0`.
4. Exact Lyapunov strong duality holds: `∑_o u_o(z_o) = <p*, S_eff> + ∑_o f_o(p*)`. -/
theorem walrasian_certificate_sound {K : Nat} {orders : List UnimodularOrder}
    {extSupply : Nat → Int} {fac : Option VenueFacility} {cert : WalrasianCert}
    (h : CertValid K orders extSupply fac cert) :
    (∀ i (hi : i < orders.length),
      ∃ z_i, cert.alloc[i]? = some z_i ∧ z_i ≤ orders[i].totalLots ∧
        ∀ z', z' ≤ orders[i].totalLots →
          primalUtility orders[i].tiers z' - (z' : Int) * basketPrice K cert.prices orders[i].basket ≤
          primalUtility orders[i].tiers z_i - (z_i : Int) * basketPrice K cert.prices orders[i].basket) ∧
    (∀ f, fac = some f → ∀ y', -(f.maxSets : Int) ≤ y' → y' ≤ (f.maxSets : Int) →
      venueProfit f K cert.prices y' ≤ venueProfit f K cert.prices cert.venueSets) ∧
    (∀ k < K,
      aggAlloc K orders cert.alloc k + (cert.disposal k : Int) =
        effectiveSupply K orders extSupply cert.venueSets k ∧
      cert.prices k * (cert.disposal k : Int) = 0) ∧
    (totalPrimalWelfare orders cert.alloc =
      sumGoods K (fun k => cert.prices k * effectiveSupply K orders extSupply cert.venueSets k) +
      totalIndirectUtility K cert.prices orders) := by
  have hcs : ∀ k < K, cert.prices k * (cert.disposal k : Int) = 0 := by
    intro k hk
    by_cases hd : 0 < cert.disposal k
    · rw [h.compSlack k hk hd]; simp
    · have : cert.disposal k = 0 := by omega
      simp [this]
  have hp_pay : sumGoods K (fun k => cert.prices k * effectiveSupply K orders extSupply cert.venueSets k) =
      totalOrderPayment K cert.prices orders cert.alloc := by
    rw [← innerProd_aggAlloc_eq_payments]
    refine sumGoods_congr fun k hk => ?_
    have hcl := (h.marketClears k hk).2
    have hzero := hcs k hk
    rw [← hcl, Int.mul_add, hzero]; omega
  obtain ⟨hw1, hw2⟩ := ordersCertOk_welfare_sum h.ordersOk
  refine ⟨ordersCertOk_individual_opt h.ordersOk, ?_, ?_, ?_⟩
  · intro f hf y' hlo hhi
    rw [hf] at h
    exact venue_maximizes_profit h.facilityOk y' hlo hhi
  · intro k hk
    exact ⟨(h.marketClears k hk).2, hcs k hk⟩
  · omega

/-- **First Welfare Theorem (`walrasian_welfare_optimal`)**:
Any certified Walrasian allocation maximizes total primal welfare across ALL feasible
integer allocation profiles `alloc'` clearing the same `effectiveSupply`! -/
theorem walrasian_welfare_optimal {K : Nat} {orders : List UnimodularOrder}
    {extSupply : Nat → Int} {fac : Option VenueFacility} {cert : WalrasianCert}
    (h : CertValid K orders extSupply fac cert)
    (alloc' : List Nat) (hfeas : FeasibleAllocs orders alloc')
    (hclear' : ∀ k < K, aggAlloc K orders alloc' k ≤ effectiveSupply K orders extSupply cert.venueSets k) :
    totalPrimalWelfare orders alloc' ≤ totalPrimalWelfare orders cert.alloc := by
  have hstrong := (walrasian_certificate_sound h).2.2.2
  have hweak := orders_weak_duality_le K cert.prices orders alloc' hfeas
  have hpay_le : totalOrderPayment K cert.prices orders alloc' ≤
      sumGoods K (fun k => cert.prices k * effectiveSupply K orders extSupply cert.venueSets k) := by
    rw [← innerProd_aggAlloc_eq_payments]
    refine sumGoods_le K _ _ fun k hk =>
      Int.mul_le_mul_of_nonneg_left (hclear' k hk) (h.pricesNonNeg k hk)
  omega

/-! ### Equilibrium exchange: prices and allocations form a product set -/

theorem sumGoods_nonneg {K : Nat} {f : Nat → Int} (h : ∀ k < K, 0 ≤ f k) :
    0 ≤ sumGoods K f := by
  induction K with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumGoods]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

/-- A sum of non-negative terms that vanishes has every term zero. -/
theorem sumGoods_eq_zero_termwise {K : Nat} {f : Nat → Int} (h : ∀ k < K, 0 ≤ f k)
    (hz : sumGoods K f = 0) : ∀ k < K, f k = 0 := by
  induction K with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [sumGoods] at hz
    have h1 := sumGoods_nonneg (K := n) (f := f) (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    intro k hk
    by_cases hkn : k = n
    · subst hkn; omega
    · exact ih (fun i hi => h i (by omega)) (by omega) k (by omega)

/-- `effectiveSupply` is affine in the venue term: the value of supply at prices `q` is the value
of the venue-free supply plus `y` complete sets at the complete-set price. -/
theorem sumGoods_mul_effectiveSupply (K : Nat) (orders : List UnimodularOrder)
    (extSupply : Nat → Int) (y : Int) (q : Nat → Int) :
    sumGoods K (fun k => q k * effectiveSupply K orders extSupply y k) =
      sumGoods K (fun k => q k * effectiveSupply K orders extSupply 0 k) + y * sumGoods K q := by
  rw [← sumGoods_mul_left, ← sumGoods_add]
  refine sumGoods_congr fun k _ => ?_
  simp only [effectiveSupply, Int.add_zero]
  rw [Int.mul_add, Int.mul_comm y]

/-- Payments of a certified allocation at ARBITRARY prices `q`: what the orders pay plus the value
of the disposed lots is the value of the supply the certificate cleared against. -/
theorem certValid_payment_at {K : Nat} {orders : List UnimodularOrder} {extSupply : Nat → Int}
    {fac : Option VenueFacility} {cert : WalrasianCert}
    (h : CertValid K orders extSupply fac cert) (q : Nat → Int) :
    totalOrderPayment K q orders cert.alloc + sumGoods K (fun k => q k * (cert.disposal k : Int)) =
      sumGoods K (fun k => q k * effectiveSupply K orders extSupply 0 k) +
        cert.venueSets * sumGoods K q := by
  have haff := sumGoods_mul_effectiveSupply K orders extSupply cert.venueSets q
  rw [← haff, ← innerProd_aggAlloc_eq_payments, ← sumGoods_add]
  refine sumGoods_congr fun k hk => ?_
  rw [← Int.mul_add, (h.marketClears k hk).2]

theorem ordersCertOk_feasible {K : Nat} {prices : Nat → Int} :
    ∀ {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int},
      OrdersCertOk K prices orders alloc duals → FeasibleAllocs orders alloc
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨h.2.1, ordersCertOk_feasible h.2.2.2.2⟩

/-- The exact Legendre–Fenchel duals of every order at `prices`, in order. -/
def dualsAt (K : Nat) (prices : Nat → Int) : List UnimodularOrder → List Int
  | [] => []
  | o :: os => indirectUtility o.tiers (basketPrice K prices o.basket) :: dualsAt K prices os

/-- Termwise Fenchel–Young tightness from tightness of the totals: an allocation that is
feasible order by order (here: certified at some prices `q`) and whose total utility minus payment
at `p` reaches the total indirect utility at `p` is certified at `p` order by order. -/
theorem ordersCertOk_of_total_tight {K : Nat} {q p : Nat → Int} :
    ∀ {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int},
      OrdersCertOk K q orders alloc duals →
      totalIndirectUtility K p orders ≤
        totalPrimalWelfare orders alloc - totalOrderPayment K p orders alloc →
      OrdersCertOk K p orders alloc (dualsAt K p orders)
  | [], [], [], _, _ => trivial
  | o :: os, z :: zs, _ :: _, h, ht => by
    obtain ⟨hsp, hz, _, _, hrest⟩ := h
    simp only [totalPrimalWelfare, totalOrderPayment, totalIndirectUtility] at ht
    have h1 := fenchel_young_le o.tiers (basketPrice K p o.basket) z hz
    have h2 := orders_weak_duality_le K p os zs (ordersCertOk_feasible hrest)
    exact ⟨hsp, hz, rfl, by omega, ordersCertOk_of_total_tight hrest (by omega)⟩

/-- **Equilibrium exchange**: equilibrium prices and equilibrium allocations form a product set.
If `cert` and `cert'` are both valid certificates for the same book, supply and facility, then the
prices of `cert` also support the allocation, venue quantity and disposal of `cert'`: with the
duals recomputed at those prices, the mixed certificate is valid. -/
theorem equilibrium_exchange {K : Nat} {orders : List UnimodularOrder} {extSupply : Nat → Int}
    {fac : Option VenueFacility} {cert cert' : WalrasianCert}
    (h : CertValid K orders extSupply fac cert) (h' : CertValid K orders extSupply fac cert') :
    CertValid K orders extSupply fac
      { prices := cert.prices, alloc := cert'.alloc, dualWitness := dualsAt K cert.prices orders,
        venueSets := cert'.venueSets, disposal := cert'.disposal } := by
  have hs := (walrasian_certificate_sound h).2.2.2
  have hs' := (walrasian_certificate_sound h').2.2.2
  rw [sumGoods_mul_effectiveSupply] at hs hs'
  have hpay := certValid_payment_at h' cert.prices
  have hpay' := certValid_payment_at h cert'.prices
  have hterm : ∀ k < K, 0 ≤ cert.prices k * (cert'.disposal k : Int) := fun k hk =>
    Int.mul_nonneg (h.pricesNonNeg k hk) (by omega)
  have hD := sumGoods_nonneg hterm
  have hD' : 0 ≤ sumGoods K (fun k => cert'.prices k * (cert.disposal k : Int)) :=
    sumGoods_nonneg fun k hk => Int.mul_nonneg (h'.pricesNonNeg k hk) (by omega)
  have hweak := orders_weak_duality_le K cert.prices orders cert'.alloc
    (ordersCertOk_feasible h'.ordersOk)
  have hweak' := orders_weak_duality_le K cert'.prices orders cert.alloc
    (ordersCertOk_feasible h.ordersOk)
  have hslack : sumGoods K (fun k => cert.prices k * (cert'.disposal k : Int)) = 0 →
      ∀ k < K, 0 < cert'.disposal k → cert.prices k = 0 := by
    intro hzero k hk hd
    rcases Int.mul_eq_zero.mp (sumGoods_eq_zero_termwise hterm hzero k hk) with h0 | h0
    · exact h0
    · omega
  cases fac with
  | none =>
    have hy : cert.venueSets = 0 := h.facilityOk
    have hy' : cert'.venueSets = 0 := h'.facilityOk
    rw [hy, Int.zero_mul] at hs hpay'
    rw [hy', Int.zero_mul] at hs' hpay
    have htight : totalIndirectUtility K cert.prices orders ≤
        totalPrimalWelfare orders cert'.alloc -
          totalOrderPayment K cert.prices orders cert'.alloc := by omega
    exact
      { posK := h.posK
        pricesNonNeg := h.pricesNonNeg
        compSlack := hslack (by omega)
        facilityOk := hy'
        ordersOk := ordersCertOk_of_total_tight h'.ordersOk htight
        marketClears := h'.marketClears }
  | some f =>
    have hv : VenueCertOk f K cert.prices cert.venueSets := h.facilityOk
    have hv' : VenueCertOk f K cert'.prices cert'.venueSets := h'.facilityOk
    have v1 := venue_maximizes_profit hv cert'.venueSets hv'.2.1 hv'.2.2.1
    have v2 := venue_maximizes_profit hv' cert.venueSets hv.2.1 hv.2.2.1
    simp only [venueProfit, Int.mul_sub] at v1 v2
    have hprofit : (cert'.venueSets - cert.venueSets) *
        (sumGoods K cert.prices - f.setPrice) = 0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have htight : totalIndirectUtility K cert.prices orders ≤
        totalPrimalWelfare orders cert'.alloc -
          totalOrderPayment K cert.prices orders cert'.alloc := by omega
    have hvx : VenueCertOk f K cert.prices cert'.venueSets := by
      refine ⟨hv.1, hv'.2.1, hv'.2.2.1, fun hlt => ?_, fun hgt => ?_⟩
      · rcases Int.mul_eq_zero.mp hprofit with h0 | h0
        · exact hv.2.2.2.1 (by omega)
        · omega
      · rcases Int.mul_eq_zero.mp hprofit with h0 | h0
        · exact hv.2.2.2.2 (by omega)
        · omega
    exact
      { posK := h.posK
        pricesNonNeg := h.pricesNonNeg
        compSlack := hslack (by omega)
        facilityOk := hvx
        ordersOk := ordersCertOk_of_total_tight h'.ordersOk htight
        marketClears := h'.marketClears }

/-! ### The subgradient demand interval -/

/-- Lots an order strictly wants at basket price `bp`: the lots of tiers with `bp < limitPrice`. -/
def zMin : List ValuationTier → Int → Nat
  | [], _ => 0
  | t :: rest, bp => (if bp < t.limitPrice then t.lots else 0) + zMin rest bp

/-- Lots an order accepts at basket price `bp`: the lots of tiers with `bp ≤ limitPrice`. -/
def zMax : List ValuationTier → Int → Nat
  | [], _ => 0
  | t :: rest, bp => (if bp ≤ t.limitPrice then t.lots else 0) + zMax rest bp

/-- Demand is non-increasing in the basket price, strictly across intervals: everything accepted
at `b` is strictly wanted at any lower price `b'`. -/
theorem zMax_le_zMin_of_lt (tiers : List ValuationTier) {b b' : Int} (hlt : b' < b) :
    zMax tiers b ≤ zMin tiers b' := by
  induction tiers with
  | nil => exact Nat.le_refl 0
  | cons t rest ih =>
    simp only [zMax, zMin]
    split <;> split <;> omega

/-- A feasible lot count that attains the Legendre–Fenchel conjugate at basket price `b` lies in
the subgradient demand interval `[zMin, zMax]` at `b`. Tightness of the total forces tightness
tier by tier, so every tier strictly above `b` is filled and no tier strictly below `b` is
touched; no ordering of the tiers is needed. -/
theorem tight_demand_interval (tiers : List ValuationTier) (b : Int) :
    ∀ z, z ≤ tiersLots tiers →
      primalUtility tiers z - (z : Int) * b = indirectUtility tiers b →
      zMin tiers b ≤ z ∧ z ≤ zMax tiers b := by
  induction tiers with
  | nil =>
    intro z hz _
    simp only [tiersLots] at hz
    simp only [zMin, zMax]
    omega
  | cons t rest ih =>
    intro z hz ht
    simp only [tiersLots] at hz
    simp only [primalUtility, indirectUtility] at ht
    have hrem_le : z - min z t.lots ≤ tiersLots rest := by omega
    have hfy := fenchel_young_le rest b (z - min z t.lots) hrem_le
    have hz_split : (z : Int) = ((min z t.lots : Nat) : Int) + ((z - min z t.lots : Nat) : Int) := by
      omega
    have htake_le : ((min z t.lots : Nat) : Int) ≤ (t.lots : Int) := by omega
    have htake_nonneg : (0 : Int) ≤ ((min z t.lots : Nat) : Int) := by omega
    have hstep1 : ((min z t.lots : Nat) : Int) * (t.limitPrice - b) ≤
        ((min z t.lots : Nat) : Int) * max 0 (t.limitPrice - b) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_max_right _ _) htake_nonneg
    have hstep2 : ((min z t.lots : Nat) : Int) * max 0 (t.limitPrice - b) ≤
        (t.lots : Int) * max 0 (t.limitPrice - b) :=
      Int.mul_le_mul_of_nonneg_right htake_le (Int.le_max_left _ _)
    have hmul : (z : Int) * b =
        ((min z t.lots : Nat) : Int) * b + ((z - min z t.lots : Nat) : Int) * b := by
      rw [hz_split, Int.add_mul]
    have hsub : ((min z t.lots : Nat) : Int) * (t.limitPrice - b) =
        ((min z t.lots : Nat) : Int) * t.limitPrice - ((min z t.lots : Nat) : Int) * b := by
      rw [Int.mul_sub]
    have htier : ((min z t.lots : Nat) : Int) * (t.limitPrice - b) =
        (t.lots : Int) * max 0 (t.limitPrice - b) := by omega
    have hrest : primalUtility rest (z - min z t.lots) - ((z - min z t.lots : Nat) : Int) * b =
        indirectUtility rest b := by omega
    obtain ⟨hlo, hhi⟩ := ih (z - min z t.lots) hrem_le hrest
    simp only [zMin, zMax]
    by_cases hlt : b < t.limitPrice
    · have hmax : max 0 (t.limitPrice - b) = t.limitPrice - b := by omega
      rw [hmax] at htier
      have hfull : ((min z t.lots : Nat) : Int) = (t.lots : Int) :=
        Int.eq_of_mul_eq_mul_right (by omega) htier
      have hle : b ≤ t.limitPrice := by omega
      simp only [hlt, hle, ↓reduceIte]
      omega
    · by_cases heq : b = t.limitPrice
      · have hle : b ≤ t.limitPrice := by omega
        simp only [hlt, hle, ↓reduceIte]
        omega
      · have hmax : max 0 (t.limitPrice - b) = 0 := by omega
        rw [hmax, Int.mul_zero] at htier
        have hnone : ((min z t.lots : Nat) : Int) = 0 := by
          rcases Int.mul_eq_zero.mp htier with h0 | h0
          · exact h0
          · omega
        have hle : ¬ b ≤ t.limitPrice := by omega
        simp only [hlt, hle, ↓reduceIte]
        omega

/-! ### The least-prefix tight-arc witness -/

/-- One tight residual arc of the prefix network on nodes `0..K`, where node `j` carries the
cumulative price `sumGoods j prices`. Each arc `tail → head` names a constraint that holds with
equality at the certified prices, so the prefix sum at `head` cannot be lowered while the one at
`tail` stays put. -/
inductive TightArc where
  /-- `good → good + 1`: the price of `good` is zero, and prices are non-negative. -/
  | zeroPrice (good : Nat)
  /-- `good + 1 → good`: positive free disposal on `good` pins its price to zero. -/
  | disposal (good : Nat)
  /-- `l → r + 1`: order `i` holds fewer lots than it accepts at its basket price. -/
  | orderExpand (i : Nat)
  /-- `r + 1 → l`: order `i` holds lots it does not strictly want at its basket price. -/
  | orderRelease (i : Nat)
  /-- `0 → K`: the venue is above its merge bound and the complete-set price equals `setPrice`. -/
  | venueMerge
  deriving DecidableEq, Repr

/-- Order `i`, its allocated lots, and its span `[l, r]`; `none` when the index is out of range
or the basket does not resolve over `K` goods. -/
def orderArc (K : Nat) (orders : List UnimodularOrder) (alloc : List Nat) (i : Nat) :
    Option (UnimodularOrder × Nat × Nat × Nat) :=
  match orders[i]?, alloc[i]? with
  | some o, some z =>
    match o.basket.span K with
    | some (l, r) => some (o, z, l, r)
    | none => none
  | _, _ => none

/-- `(tail, head, tight)` of an arc at a certificate; `none` when the arc is malformed. -/
def TightArc.resolve (K : Nat) (orders : List UnimodularOrder) (fac : Option VenueFacility)
    (cert : WalrasianCert) : TightArc → Option (Nat × Nat × Bool)
  | .zeroPrice g =>
    if g < K then some (g, g + 1, decide (cert.prices g = 0)) else none
  | .disposal g =>
    if g < K then some (g + 1, g, decide (0 < cert.disposal g ∧ cert.prices g = 0)) else none
  | .orderExpand i =>
    match orderArc K orders cert.alloc i with
    | some (o, z, l, r) =>
      some (l, r + 1, decide (z < zMax o.tiers (basketPrice K cert.prices o.basket)))
    | none => none
  | .orderRelease i =>
    match orderArc K orders cert.alloc i with
    | some (o, z, l, r) =>
      some (r + 1, l, decide (zMin o.tiers (basketPrice K cert.prices o.basket) < z))
    | none => none
  | .venueMerge =>
    match fac with
    | some f =>
      some (0, K, decide (-(f.maxSets : Int) < cert.venueSets ∧
        sumGoods K cert.prices = f.setPrice))
    | none => none

/-- Walk the witness from the node set `reached`: every arc must resolve, be tight, and leave a
node already reached; its head is then reached. At the end every node `j ≤ K` must be reached. -/
def witnessReaches (K : Nat) (orders : List UnimodularOrder) (fac : Option VenueFacility)
    (cert : WalrasianCert) : List Nat → List TightArc → Bool
  | reached, [] => decide (∀ j, j ≤ K → j ∈ reached)
  | reached, a :: rest =>
    match a.resolve K orders fac cert with
    | some (tl, hd, tight) =>
      tight && decide (tl ∈ reached) && witnessReaches K orders fac cert (hd :: reached) rest
    | none => false

/-- The least-prefix witness check: starting from node `0`, the tight arcs of `witness` reach
every prefix node `0..K`. Arcs entering an already reached node and witnesses of any length are
accepted; rejecting them would only rule out redundancy. -/
def LeastPrefixWitnessOk (K : Nat) (orders : List UnimodularOrder) (fac : Option VenueFacility)
    (cert : WalrasianCert) (witness : List TightArc) : Prop :=
  witnessReaches K orders fac cert [0] witness = true

instance (K : Nat) (orders : List UnimodularOrder) (fac : Option VenueFacility)
    (cert : WalrasianCert) (witness : List TightArc) :
    Decidable (LeastPrefixWitnessOk K orders fac cert witness) :=
  inferInstanceAs (Decidable (witnessReaches K orders fac cert [0] witness = true))

theorem orderArc_spec {K : Nat} {orders : List UnimodularOrder} {alloc : List Nat} {i : Nat}
    {o : UnimodularOrder} {z l r : Nat} (h : orderArc K orders alloc i = some (o, z, l, r)) :
    orders[i]? = some o ∧ alloc[i]? = some z ∧ o.basket.span K = some (l, r) := by
  unfold orderArc at h
  split at h
  · next o' z' ho hz =>
    split at h
    · next l' r' hsp =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨ho, hz, hsp⟩
    · cases h
  · cases h

theorem span_bounds {K : Nat} {b : BasketShape} {l r : Nat} (h : b.span K = some (l, r)) :
    l ≤ r ∧ r < K := by
  cases b with
  | singleGood k =>
    simp only [BasketShape.span] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · cases h
  | completeSet =>
    simp only [BasketShape.span] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · cases h
  | intervalBasket s e =>
    simp only [BasketShape.span] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · cases h

/-- The certified lot count of order `i` is feasible and Fenchel–Young tight at the certificate
prices. -/
theorem ordersCertOk_tight_at {K : Nat} {prices : Nat → Int} :
    ∀ {orders : List UnimodularOrder} {alloc : List Nat} {duals : List Int},
      OrdersCertOk K prices orders alloc duals →
      ∀ {i : Nat} {o : UnimodularOrder} {z : Nat}, orders[i]? = some o → alloc[i]? = some z →
        z ≤ tiersLots o.tiers ∧
        primalUtility o.tiers z - (z : Int) * basketPrice K prices o.basket =
          indirectUtility o.tiers (basketPrice K prices o.basket)
  | [], [], [], _, _, _, _, ho, _ => by simp at ho
  | _ :: _, _ :: _, _ :: _, h, 0, _, _, ho, hz => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ho hz
    subst ho; subst hz
    exact ⟨h.2.1, by rw [h.2.2.2.1, h.2.2.1]⟩
  | _ :: _, _ :: _, _ :: _, h, i + 1, _, _, ho, hz =>
    ordersCertOk_tight_at h.2.2.2.2 (i := i) (by simpa using ho) (by simpa using hz)

/-- The demand interval of order `i` at prices that support the certified allocation. -/
theorem supported_demand_interval {K : Nat} {prices : Nat → Int} {orders : List UnimodularOrder}
    {alloc : List Nat} {duals : List Int} (hok : OrdersCertOk K prices orders alloc duals)
    {i : Nat} {o : UnimodularOrder} {z : Nat} (ho : orders[i]? = some o) (hz : alloc[i]? = some z) :
    zMin o.tiers (basketPrice K prices o.basket) ≤ z ∧
      z ≤ zMax o.tiers (basketPrice K prices o.basket) :=
  let ⟨hle, htight⟩ := ordersCertOk_tight_at hok ho hz
  tight_demand_interval o.tiers _ z hle htight

/-- One tight arc transports the prefix bound from its tail to its head: if `p'` supports the
allocation, venue quantity and disposal of `cert`, and the prefix sum of `cert.prices` at the tail
is at most that of `p'`, the same holds at the head. -/
theorem tightArc_sound {K : Nat} {orders : List UnimodularOrder} {extSupply : Nat → Int}
    {fac : Option VenueFacility} {cert : WalrasianCert} {p' : Nat → Int}
    (hx : CertValid K orders extSupply fac
      { prices := p', alloc := cert.alloc, dualWitness := dualsAt K p' orders,
        venueSets := cert.venueSets, disposal := cert.disposal })
    {a : TightArc} {tl hd : Nat} (ha : a.resolve K orders fac cert = some (tl, hd, true))
    (htl : sumGoods tl cert.prices ≤ sumGoods tl p') :
    sumGoods hd cert.prices ≤ sumGoods hd p' := by
  cases a with
  | zeroPrice g =>
    simp only [TightArc.resolve] at ha
    split at ha
    · next hg =>
      simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at ha
      obtain ⟨rfl, rfl, hp0⟩ := ha
      have hnn : 0 ≤ p' g := hx.pricesNonNeg g hg
      simp only [sumGoods]
      omega
    · cases ha
  | disposal g =>
    simp only [TightArc.resolve] at ha
    split at ha
    · next hg =>
      simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at ha
      obtain ⟨rfl, rfl, hd0, hp0⟩ := ha
      have hp0' : p' g = 0 := hx.compSlack g hg hd0
      simp only [sumGoods] at htl
      omega
    · cases ha
  | orderExpand i =>
    simp only [TightArc.resolve] at ha
    split at ha
    · next o z l r harc =>
      simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at ha
      obtain ⟨rfl, rfl, hlt⟩ := ha
      obtain ⟨ho, hz, hsp⟩ := orderArc_spec harc
      obtain ⟨hlr, hrK⟩ := span_bounds hsp
      have hint' : zMin o.tiers (basketPrice K p' o.basket) ≤ z ∧
          z ≤ zMax o.tiers (basketPrice K p' o.basket) :=
        supported_demand_interval hx.ordersOk ho hz
      have e := basketPrice_eq_prefix_diff K cert.prices o.basket l r hsp hlr hrK
      have e' := basketPrice_eq_prefix_diff K p' o.basket l r hsp hlr hrK
      have hbp : basketPrice K cert.prices o.basket ≤ basketPrice K p' o.basket := by
        by_cases hb : basketPrice K cert.prices o.basket ≤ basketPrice K p' o.basket
        · exact hb
        · have := zMax_le_zMin_of_lt o.tiers (Int.not_le.mp hb)
          omega
      omega
    · cases ha
  | orderRelease i =>
    simp only [TightArc.resolve] at ha
    split at ha
    · next o z l r harc =>
      simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at ha
      obtain ⟨rfl, rfl, hlt⟩ := ha
      obtain ⟨ho, hz, hsp⟩ := orderArc_spec harc
      obtain ⟨hlr, hrK⟩ := span_bounds hsp
      have hint' : zMin o.tiers (basketPrice K p' o.basket) ≤ z ∧
          z ≤ zMax o.tiers (basketPrice K p' o.basket) :=
        supported_demand_interval hx.ordersOk ho hz
      have e := basketPrice_eq_prefix_diff K cert.prices o.basket l r hsp hlr hrK
      have e' := basketPrice_eq_prefix_diff K p' o.basket l r hsp hlr hrK
      have hbp : basketPrice K p' o.basket ≤ basketPrice K cert.prices o.basket := by
        by_cases hb : basketPrice K p' o.basket ≤ basketPrice K cert.prices o.basket
        · exact hb
        · have := zMax_le_zMin_of_lt o.tiers (Int.not_le.mp hb)
          omega
      omega
    · cases ha
  | venueMerge =>
    cases fac with
    | none => simp only [TightArc.resolve] at ha; cases ha
    | some f =>
      simp only [TightArc.resolve, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at ha
      obtain ⟨_, rfl, hy, hP⟩ := ha
      have hv : VenueCertOk f K p' cert.venueSets := hx.facilityOk
      rw [hP]
      exact hv.2.2.2.2 hy

/-- Soundness of the witness walk at any prices `p'` that support the allocation, venue quantity
and disposal of `cert`: if the prefix bound holds on the starting node set, it holds on `0..K`. -/
theorem witnessReaches_sound {K : Nat} {orders : List UnimodularOrder} {extSupply : Nat → Int}
    {fac : Option VenueFacility} {cert : WalrasianCert} {p' : Nat → Int}
    (hx : CertValid K orders extSupply fac
      { prices := p', alloc := cert.alloc, dualWitness := dualsAt K p' orders,
        venueSets := cert.venueSets, disposal := cert.disposal })
    (witness : List TightArc) :
    ∀ reached : List Nat,
      (∀ j ∈ reached, sumGoods j cert.prices ≤ sumGoods j p') →
      witnessReaches K orders fac cert reached witness = true →
      ∀ j, j ≤ K → sumGoods j cert.prices ≤ sumGoods j p' := by
  induction witness with
  | nil =>
    intro reached hinv hw j hj
    simp only [witnessReaches, decide_eq_true_eq] at hw
    exact hinv j (hw j hj)
  | cons a rest ih =>
    intro reached hinv hw
    simp only [witnessReaches] at hw
    split at hw
    · next tl hd tight hres =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨htight, htl⟩, hrest⟩ := hw
      subst htight
      refine ih (hd :: reached) (fun j hj => ?_) hrest
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact tightArc_sound hx hres (hinv tl htl)
      · exact hinv j hj'
    · cases hw

/-- **Soundness of the least-prefix witness**: if `cert` is a valid certificate carrying a
least-prefix witness, then every prefix sum of its prices is at most the corresponding prefix sum
of the prices of ANY valid certificate `cert'` for the same book, supply and facility. By
`equilibrium_exchange` the prices of `cert'` support the allocation of `cert`, hence satisfy every
residual-arc constraint of that allocation; the witness chains tight ones from node `0`. -/
theorem least_prefix_witness_sound {K : Nat} {orders : List UnimodularOrder}
    {extSupply : Nat → Int} {fac : Option VenueFacility} {cert cert' : WalrasianCert}
    {witness : List TightArc}
    (h : CertValid K orders extSupply fac cert)
    (hw : LeastPrefixWitnessOk K orders fac cert witness)
    (h' : CertValid K orders extSupply fac cert') :
    ∀ j, j ≤ K → sumGoods j cert.prices ≤ sumGoods j cert'.prices :=
  witnessReaches_sound (equilibrium_exchange h' h) witness [0]
    (fun j hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact Int.le_refl 0)
    hw

/-! ## Section 4: Shielded Multi-Asset Settlement Conservation & `CS-1..3` Refutations -/

/-- Market configuration mirroring `pqois-clearing/src/settle.rs` (`MarketParams`). -/
structure Market where
  moneyAsset : Nat
  goodsAsset : Nat
  distinctAssets : moneyAsset ≠ goodsAsset
  priceTable : Nat → Nat
  priceMono : ∀ l₁ l₂, l₁ ≤ l₂ → priceTable l₁ ≤ priceTable l₂
  lotAtoms : Nat
  lotAtomsPos : 0 < lotAtoms
  resultDeadline : Nat
  postWindow : Nat

/-- Worst-case collateral `(asset, amount)` required for an order `(L, q, sideSell)`. -/
def worstCaseCollateral (M : Market) (limitLevel qty : Nat) (sideSell : Bool) : Nat × Nat :=
  if sideSell then (M.goodsAsset, M.lotAtoms * qty)
  else (M.moneyAsset, M.priceTable limitLevel * qty)

/-- Exact settlement deposit terms (`DepositTerms`), explicitly binding `slotHolderPk` (`CS-2`). -/
structure DepositTerms where
  batchId : Nat
  limitLevel : Nat
  quantity : Nat
  sideSell : Bool
  slotHolderPk : Nat
  payoutOwner : Nat
  deriving DecidableEq, Repr

/-- Shielded note in the pool ledger: either an ordinary note (`app_tag = 0`) or a deposit note.
Crucially, `Deposit` stores its OWN `(asset, amount)` independently of `terms`, capturing
the exact `CS-1` dust-deposit attack surface! -/
inductive PoolNote where
  | ordinary (asset amount owner : Nat)
  | deposit (asset amount : Nat) (terms : DepositTerms)
  deriving DecidableEq, Repr

/-- Exact payout `(moneyOut, goodsOut)` for a matched deposit at clearing price `pStar` with fill `fillX`. -/
def payoutAmounts (M : Market) (limitLevel qty : Nat) (sideSell : Bool) (pStar fillX : Nat) : Nat × Nat :=
  if sideSell then
    (M.priceTable pStar * (qty - fillX), M.lotAtoms * fillX)
  else
    (M.priceTable limitLevel * qty - M.priceTable pStar * fillX, M.lotAtoms * fillX)

/-- Signed lot trade `δ_o` (`+fillX` for buyer, `fillX - q` for seller). -/
def signedDelta (qty : Nat) (sideSell : Bool) (fillX : Nat) : Int :=
  if sideSell then (fillX : Int) - (qty : Int) else (fillX : Int)

/-- **Per-Order Exact Accounting Identity**:
For every buyer (`fillX ≤ q`, `fillX = 0 ∨ pStar ≤ L`) and seller (`fillX ≤ q`),
`(moneyOut, goodsOut) = (depMoney - π(p*) * δ, depGoods + u * δ)` with zero underflow! -/
theorem payout_accounting_identity (M : Market) (L q : Nat) (sideSell : Bool) (pStar fillX : Nat)
    (hfill : fillX ≤ q) (hbuy : sideSell = false → fillX = 0 ∨ pStar ≤ L) :
    let (mOut, gOut) := payoutAmounts M L q sideSell pStar fillX
    let δ := signedDelta q sideSell fillX
    let depM : Int := if sideSell then 0 else (M.priceTable L * q : Nat)
    let depG : Int := if sideSell then (M.lotAtoms * q : Nat) else 0
    (mOut : Int) = depM - (M.priceTable pStar : Int) * δ ∧
    (gOut : Int) = depG + (M.lotAtoms : Int) * δ := by
  cases sideSell with
  | true =>
    simp only [payoutAmounts, signedDelta, ↓reduceIte]
    have hsub : ((q - fillX : Nat) : Int) = (q : Int) - (fillX : Int) := by omega
    constructor
    · rw [Int.natCast_mul, hsub, Int.mul_sub, Int.mul_sub]; omega
    · rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub]; omega
  | false =>
    simp only [payoutAmounts, signedDelta, Bool.false_eq_true, ↓reduceIte]
    have hle : M.priceTable pStar * fillX ≤ M.priceTable L * q := by
      rcases hbuy rfl with rfl | hpL
      · simp
      · exact Nat.mul_le_mul (M.priceMono pStar L hpL) hfill
    have hsub : ((M.priceTable L * q - M.priceTable pStar * fillX : Nat) : Int) =
        ((M.priceTable L * q : Nat) : Int) - ((M.priceTable pStar * fillX : Nat) : Int) := by omega
    constructor
    · rw [hsub, Int.natCast_mul, Int.natCast_mul]
    · rw [Int.natCast_mul]; omega

/-- Entry in a resolved batch's explicit live list `M_b` (`LiveSlotEntry`). -/
structure LiveEntry where
  noteId : Nat
  fillX : Nat
  deriving DecidableEq, Repr

/-- Batch lifecycle state (`CS-3`: `Open → Posting → Resolved | Dead`). -/
inductive BatchStatus where
  | openBatch
  | posting (pStar expectedCount expectedHash : Nat)
  | resolved (pStar : Nat) (entries : List LiveEntry)
  | dead
  deriving DecidableEq, Repr

/-- Lookup `noteId` in a live list `entries`. -/
def lookupEntry (noteId : Nat) : List LiveEntry → Option Nat
  | [] => none
  | e :: rest => if e.noteId = noteId then some e.fillX else lookupEntry noteId rest

/-- Slot reservation record for **CS-2** holder-bound admission. -/
structure SlotRec where
  slotId : Nat
  holderPk : Nat
  noteId : Nat
  confirmed : Bool
  deriving DecidableEq, Repr

/-- `BIND` admission rule (`CS-2`): a slot may confirm ONLY when `slot.holderPk = terms.slotHolderPk`
and `(note.asset, note.amount) = worstCaseCollateral M terms`. -/
def BindAdmissible (M : Market) (note : PoolNote) (slot : SlotRec) : Prop :=
  ∃ asset amt terms,
    note = .deposit asset amt terms ∧
    (asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell ∧
    slot.holderPk = terms.slotHolderPk

/-- Consensus slot decision (`decide_live_slots` in `settle.rs`): selects the first confirmed
slot for each `noteId`, ignoring all unconfirmed squatter reservations. -/
def decideLiveSlots : List SlotRec → List Nat → List Nat
  | [], _ => []
  | s :: rest, claimed =>
    if s.confirmed ∧ s.noteId ∉ claimed then
      s.slotId :: decideLiveSlots rest (s.noteId :: claimed)
    else
      decideLiveSlots rest claimed

/-- **CS-2 Refutation (`cs2_squatter_cannot_block_honest_holder`)**:
Even if an attacker front-runs and inserts arbitrarily many squatter reservations naming
`noteId` with `holderPk ≠ terms.slotHolderPk` before the honest holder's slot, NONE of those
squatter slots can satisfy `BindAdmissible`; hence when confirmed slots satisfy `BindAdmissible`,
the honest holder's confirmed slot is selected live by `decideLiveSlots`! -/
theorem cs2_squatter_cannot_block_honest_holder (M : Market) (asset amt : Nat)
    (terms : DepositTerms) (noteId : Nat)
    (squatters : List SlotRec) (honestSlot : SlotRec) (tail : List SlotRec)
    (hSquatPk : ∀ s ∈ squatters, s.noteId = noteId → s.holderPk ≠ terms.slotHolderPk)
    (hBindSound : ∀ s ∈ squatters, s.confirmed = true → s.noteId = noteId →
      BindAdmissible M (.deposit asset amt terms) s)
    (hHonest : honestSlot.noteId = noteId ∧ honestSlot.confirmed = true) :
    honestSlot.slotId ∈ decideLiveSlots (squatters ++ honestSlot :: tail) [] := by
  have hAux : ∀ (pre : List SlotRec) (claimed : List Nat),
      noteId ∉ claimed →
      (∀ s ∈ pre, s.noteId = noteId → s.holderPk ≠ terms.slotHolderPk) →
      (∀ s ∈ pre, s.confirmed = true → s.noteId = noteId →
        BindAdmissible M (.deposit asset amt terms) s) →
      honestSlot.slotId ∈ decideLiveSlots (pre ++ honestSlot :: tail) claimed := by
    intro pre
    induction pre with
    | nil =>
      intro claimed hnot _ _
      simp only [List.nil_append, decideLiveSlots, hHonest.1, hHonest.2, hnot, not_false_eq_true,
        and_self, ↓reduceIte, List.mem_cons, true_or]
    | cons s rest ih =>
      intro claimed hnot hpk hbind
      simp only [List.cons_append, decideLiveSlots]
      have hne : s.confirmed = true → s.noteId ≠ noteId := by
        intro hconf heq
        obtain ⟨_, _, t', hEqNote, _, hPkEq⟩ := hbind s (List.mem_cons_self ..) hconf heq
        cases hEqNote
        exact hpk s (List.mem_cons_self ..) heq hPkEq
      split
      · rename_i hcond
        have hsne : s.noteId ≠ noteId := hne hcond.1
        have hnot' : noteId ∉ s.noteId :: claimed := by
          simp only [List.mem_cons, not_or]; exact ⟨hsne.symm, hnot⟩
        exact List.mem_cons_of_mem _ (ih (s.noteId :: claimed) hnot'
          (fun x hx => hpk x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbind x (List.mem_cons_of_mem _ hx)))
      · exact ih claimed hnot
          (fun x hx => hpk x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbind x (List.mem_cons_of_mem _ hx))
  exact hAux squatters [] (by simp) hSquatPk hBindSound

/-- Executable `BIND` admission checker for `BindAdmissible` (`CS-2`). -/
def checkBindAdmissible (M : Market) (note : PoolNote) (slot : SlotRec) : Bool :=
  match note with
  | .deposit asset amt terms =>
    decide ((asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell) &&
    decide (slot.holderPk = terms.slotHolderPk)
  | .ordinary _ _ _ => false

theorem checkBindAdmissible_ok {M : Market} {note : PoolNote} {slot : SlotRec}
    (h : checkBindAdmissible M note slot = true) :
    BindAdmissible M note slot := by
  cases note with
  | ordinary _ _ _ => simp [checkBindAdmissible] at h
  | deposit asset amt terms =>
    simp only [checkBindAdmissible, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨asset, amt, terms, rfl, h.1, h.2⟩

theorem cs2_squatter_cannot_block_honest_holder_of_check (M : Market) (asset amt : Nat)
    (terms : DepositTerms) (noteId : Nat)
    (squatters : List SlotRec) (honestSlot : SlotRec) (tail : List SlotRec)
    (hSquatPk : ∀ s ∈ squatters, s.noteId = noteId → s.holderPk ≠ terms.slotHolderPk)
    (hBindCheck : ∀ s ∈ squatters, s.confirmed = true → s.noteId = noteId →
      checkBindAdmissible M (.deposit asset amt terms) s = true)
    (hHonest : honestSlot.noteId = noteId ∧ honestSlot.confirmed = true) :
    honestSlot.slotId ∈ decideLiveSlots (squatters ++ honestSlot :: tail) [] :=
  cs2_squatter_cannot_block_honest_holder M asset amt terms noteId squatters honestSlot tail
    hSquatPk (fun s hs hc hn => checkBindAdmissible_ok (hBindCheck s hs hc hn)) hHonest

/-- Settlement ledger state. -/
structure LedgerSt where
  notes : List PoolNote
  spent : List Nat
  batches : Nat → BatchStatus
  vault : Nat → Nat

def initLedger : LedgerSt where
  notes := []
  spent := []
  batches := fun _ => .openBatch
  vault := fun _ => 0

/-- Exercisable claim of a single note in asset `a` (Theorem S2). -/
def noteClaim (M : Market) (batches : Nat → BatchStatus) (noteId : Nat) (n : PoolNote) (a : Nat) : Nat :=
  match n with
  | .ordinary na nv _ => if na = a then nv else 0
  | .deposit na nv terms =>
    match batches terms.batchId with
    | .resolved pStar entries =>
      match lookupEntry noteId entries with
      | some fillX =>
        if (na, nv) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell then
          let p := payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fillX
          (if M.moneyAsset = a then p.1 else 0) + (if M.goodsAsset = a then p.2 else 0)
        else
          if na = a then nv else 0
      | none => if na = a then nv else 0
    | _ => if na = a then nv else 0

/-- Total unspent exercisable claims in asset `a` starting at note index `idx`. -/
def liveClaimsFrom (M : Market) (batches : Nat → BatchStatus) (spent : List Nat) (a : Nat) :
    Nat → List PoolNote → Nat
  | _, [] => 0
  | idx, n :: rest =>
    (if idx ∉ spent then noteClaim M batches idx n a else 0) +
      liveClaimsFrom M batches spent a (idx + 1) rest

def totalExercisableClaims (M : Market) (s : LedgerSt) (a : Nat) : Nat :=
  liveClaimsFrom M s.batches s.spent a 0 s.notes

/-- No-duplicate list predicate in pure Lean 4 Core. -/
def AllDistinct : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

/-- Helper predicate: every listed entry of a newly resolved batch `b` refers to a distinct,
currently unspent, properly collateralized deposit of batch `b` with valid buyer/seller fill,
and their signed lot trades net to `0` (`∑ δ_o = 0`). -/
def ValidNettedEntries (M : Market) (s : LedgerSt) (b pStar : Nat) (entries : List LiveEntry) : Prop :=
  AllDistinct (entries.map (·.noteId)) ∧
  (∀ e ∈ entries,
    ∃ asset amt terms,
      s.notes[e.noteId]? = some (.deposit asset amt terms) ∧
      e.noteId ∉ s.spent ∧
      terms.batchId = b ∧
      (asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell ∧
      e.fillX ≤ terms.quantity ∧
      (terms.sideSell = false → e.fillX = 0 ∨ pStar ≤ terms.limitLevel)) ∧
  (entries.foldl (fun acc e =>
    match s.notes[e.noteId]? with
    | some (.deposit _ _ terms) => acc + signedDelta terms.quantity terms.sideSell e.fillX
    | _ => acc) (0 : Int) = 0)

def updVault (v : Nat → Nat) (a delta : Nat) : Nat → Nat :=
  fun x => if x = a then v x + delta else v x

def updBatch (bs : Nat → BatchStatus) (b : Nat) (st : BatchStatus) : Nat → BatchStatus :=
  fun x => if x = b then st else bs x

/-- Ledger actions covering the complete shielded settlement lifecycle. -/
inductive LedgerAct where
  | shieldOrdinary (asset amount owner : Nat)
  | depositJoinSplit (noteId depositAmt : Nat) (terms : DepositTerms)
  | postResult (batchId pStar expectedCount expectedHash now : Nat)
  | resolveBatch (batchId pStar : Nat) (entries : List LiveEntry) (now : Nat)
  | markDead (batchId now : Nat) (certifiedStop : Bool)
  | settleDeposit (noteId : Nat)
  | refundDeposit (noteId : Nat)

/-- Single-step relation of the repaired shielded settlement ledger (`CS-1`, `CS-2`, `CS-3`). -/
inductive LedgerStep (M : Market) : LedgerSt → LedgerAct → LedgerSt → Prop
  | shield (s : LedgerSt) (asset amount owner : Nat) :
      LedgerStep M s (.shieldOrdinary asset amount owner)
        { s with
          notes := s.notes ++ [.ordinary asset amount owner],
          vault := updVault s.vault asset amount }
  | deposit (s : LedgerSt) (noteId depositAmt asset amt owner : Nat) (terms : DepositTerms)
      (hnote : s.notes[noteId]? = some (.ordinary asset amt owner))
      (hunspent : noteId ∉ s.spent)
      (hle : depositAmt ≤ amt)
      (hopen : s.batches terms.batchId = .openBatch) :
      LedgerStep M s (.depositJoinSplit noteId depositAmt terms)
        { s with
          notes := s.notes ++ [.deposit asset depositAmt terms, .ordinary asset (amt - depositAmt) owner],
          spent := noteId :: s.spent }
  | postResult (s : LedgerSt) (b pStar cnt h now : Nat)
      (hopen : s.batches b = .openBatch)
      (hbefore : now < M.resultDeadline) :
      LedgerStep M s (.postResult b pStar cnt h now)
        { s with batches := updBatch s.batches b (.posting pStar cnt h) }
  | resolve (s : LedgerSt) (b pStar now : Nat) (entries : List LiveEntry)
      (hnotRes : s.batches b = .openBatch ∨ ∃ p c h, s.batches b = .posting p c h)
      (hbefore : now < M.resultDeadline + M.postWindow)
      (hvalid : ValidNettedEntries M s b pStar entries) :
      LedgerStep M s (.resolveBatch b pStar entries now)
        { s with batches := updBatch s.batches b (.resolved pStar entries) }
  | markDead (s : LedgerSt) (b now : Nat) (certifiedStop : Bool)
      (hguard : match s.batches b with
        | .openBatch => certifiedStop = true ∨ M.resultDeadline ≤ now
        | .posting _ _ _ => certifiedStop = true ∨ M.resultDeadline + M.postWindow ≤ now
        | .dead => True
        | .resolved _ _ => False) :
      LedgerStep M s (.markDead b now certifiedStop)
        { s with batches := updBatch s.batches b .dead }
  | settle (s : LedgerSt) (noteId asset amt pStar fillX : Nat) (terms : DepositTerms)
      (entries : List LiveEntry)
      (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
      (hunspent : noteId ∉ s.spent)
      (hres : s.batches terms.batchId = .resolved pStar entries)
      (hlook : lookupEntry noteId entries = some fillX)
      (hcoll : (asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell) :
      LedgerStep M s (.settleDeposit noteId)
        { s with
          notes := s.notes ++
            [.ordinary M.moneyAsset
                (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fillX).1
                terms.payoutOwner,
             .ordinary M.goodsAsset
                (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fillX).2
                terms.payoutOwner],
          spent := noteId :: s.spent }
  | refund (s : LedgerSt) (noteId asset amt : Nat) (terms : DepositTerms)
      (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
      (hunspent : noteId ∉ s.spent)
      (hexit : s.batches terms.batchId = .dead ∨
        (∃ pStar entries, s.batches terms.batchId = .resolved pStar entries ∧
          lookupEntry noteId entries = none) ∨
        (∃ pStar entries, s.batches terms.batchId = .resolved pStar entries ∧
          (asset, amt) ≠
            worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell)) :
      LedgerStep M s (.refundDeposit noteId)
        { s with
          notes := s.notes ++ [.ordinary asset amt terms.payoutOwner],
          spent := noteId :: s.spent }

/-- Multi-step execution of the settlement ledger. -/
inductive LedgerRuns (M : Market) : LedgerSt → LedgerSt → Prop
  | refl (s : LedgerSt) : LedgerRuns M s s
  | step {s t u : LedgerSt} (act : LedgerAct) :
      LedgerStep M s act t → LedgerRuns M t u → LedgerRuns M s u

/-- Structural well-formedness invariant on `spent` indices. -/
def SpentInBounds (s : LedgerSt) : Prop := ∀ j ∈ s.spent, j < s.notes.length

/-! ### Helper Lemmas for `liveClaimsFrom` & `AllDistinct` -/

theorem liveClaimsFrom_skip (M : Market) (bs : Nat → BatchStatus) (spent : List Nat) (a j : Nat) :
    ∀ (l : List PoolNote) (i : Nat), j < i →
      liveClaimsFrom M bs (j :: spent) a i l = liveClaimsFrom M bs spent a i l
  | [], _, _ => rfl
  | _ :: rest, i, h => by
    simp only [liveClaimsFrom, List.mem_cons, not_or]
    rw [liveClaimsFrom_skip M bs spent a j rest (i + 1) (by omega)]
    have hne : i ≠ j := by omega
    simp [hne]

theorem liveClaimsFrom_spend (M : Market) (bs : Nat → BatchStatus) (spent : List Nat) (a : Nat)
    {j : Nat} (hj : j ∉ spent) :
    ∀ (l : List PoolNote) (i : Nat) {n : PoolNote},
      i ≤ j → l[j - i]? = some n →
      liveClaimsFrom M bs (j :: spent) a i l + noteClaim M bs j n a =
        liveClaimsFrom M bs spent a i l
  | [], _, _, _, h => by simp at h
  | m :: rest, i, n, hle, h => by
    simp only [liveClaimsFrom, List.mem_cons, not_or]
    by_cases e : i = j
    · subst e
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [liveClaimsFrom_skip M bs spent a i rest (i + 1) (by omega)]
      simp only [not_true_eq_false, false_and, ↓reduceIte, hj, not_false_eq_true]
      omega
    · have hlt : i < j := by omega
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at h
      have ih := liveClaimsFrom_spend M bs spent a hj rest (i + 1) (by omega) h
      simp only [e, not_false_eq_true, true_and]
      omega

theorem liveClaimsFrom_append (M : Market) (bs : Nat → BatchStatus) (spent : List Nat) (a : Nat) :
    ∀ (l m : List PoolNote) (i : Nat),
      (∀ j ∈ spent, j < i + l.length) →
      liveClaimsFrom M bs spent a i (l ++ m) =
        liveClaimsFrom M bs spent a i l + liveClaimsFrom M bs spent a (i + l.length) m
  | [], _, _, _ => by simp [liveClaimsFrom]
  | _ :: rest, m, i, h => by
    simp only [List.cons_append, liveClaimsFrom, List.length_cons]
    rw [liveClaimsFrom_append M bs spent a rest m (i + 1) (fun j hj => by
      have := h j hj; simp only [List.length_cons] at this; omega)]
    rw [show i + 1 + rest.length = i + (rest.length + 1) by omega]
    omega

theorem liveClaimsFrom_congr_batches (M : Market) (bs₁ bs₂ : Nat → BatchStatus) (spent : List Nat) (a : Nat) :
    ∀ (l : List PoolNote) (i : Nat),
      (∀ idx n, idx ≥ i → l[idx - i]? = some n → idx ∉ spent → noteClaim M bs₁ idx n a = noteClaim M bs₂ idx n a) →
      liveClaimsFrom M bs₁ spent a i l = liveClaimsFrom M bs₂ spent a i l
  | [], _, _ => rfl
  | n :: rest, i, h => by
    simp only [liveClaimsFrom]
    have hhead : (if i ∉ spent then noteClaim M bs₁ i n a else 0) =
        (if i ∉ spent then noteClaim M bs₂ i n a else 0) := by
      split
      · rename_i hni; exact h i n (Nat.le_refl i) (by simp) hni
      · rfl
    have htail := liveClaimsFrom_congr_batches M bs₁ bs₂ spent a rest (i + 1) fun idx m hge hget hni =>
      h idx m (by omega) (by rw [show idx - i = (idx - (i + 1)) + 1 by omega]; exact hget) hni
    omega

private def removeOne (d : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = d then ys else y :: removeOne d ys

private theorem mem_removeOne {d x : Nat} : ∀ (l : List Nat),
    x ∈ removeOne d l → x ∈ l
  | [], h => by cases h
  | y :: ys, h => by
    simp only [removeOne] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_removeOne ys h')

private theorem mem_removeOne_of_ne {d x : Nat} (hne : x ≠ d) : ∀ (l : List Nat),
    x ∈ l → x ∈ removeOne d l
  | [], h => by cases h
  | y :: ys, h => by
    simp only [removeOne]
    split
    · rename_i heq
      rcases List.mem_cons.mp h with rfl | h'
      · exact False.elim (hne heq)
      · exact h'
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_removeOne_of_ne hne ys h')

private theorem allDistinct_removeOne {d : Nat} : ∀ {l : List Nat},
    AllDistinct l → AllDistinct (removeOne d l)
  | [], _ => trivial
  | y :: ys, ⟨hnot, hrest⟩ => by
    simp only [removeOne]
    split
    · exact hrest
    · exact ⟨fun hm => hnot (mem_removeOne ys hm), allDistinct_removeOne hrest⟩

private theorem not_mem_removeOne_of_distinct {d : Nat} : ∀ {l : List Nat},
    AllDistinct l → d ∉ removeOne d l
  | [], _ => by simp [removeOne]
  | y :: ys, ⟨hnot, hrest⟩ => by
    simp only [removeOne]
    split
    · rename_i heq; subst heq; exact hnot
    · rename_i hne
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hne, not_mem_removeOne_of_distinct hrest⟩

private theorem range_succ_eq : ∀ n : Nat,
    List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | m + 1 => by
    conv => rhs; rw [List.range_succ]
    conv => lhs; rw [List.range_succ]
    rw [range_succ_eq m]
    simp [List.map_append]

private theorem lookupEntry_none_of_not_mem (idx : Nat) :
    ∀ (entries : List LiveEntry), idx ∉ entries.map (·.noteId) → lookupEntry idx entries = none
  | [], _ => rfl
  | e :: es, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [lookupEntry, Ne.symm hnot.1, ↓reduceIte]
    exact lookupEntry_none_of_not_mem idx es hnot.2

private theorem allDistinct_range_aux : ∀ (start len : Nat),
    AllDistinct ((List.range len).map (· + start))
  | _, 0 => trivial
  | start, len + 1 => by
    rw [range_succ_eq len, List.map_cons, List.map_map]
    have hmap : ((List.range len).map ((· + start) ∘ (· + 1))) = (List.range len).map (· + (start + 1)) := by
      refine List.map_congr_left fun k _ => ?_; simp only [Function.comp_apply]; omega
    rw [hmap]
    refine ⟨?_, allDistinct_range_aux (start + 1) len⟩
    intro hm
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
    omega

private theorem allDistinct_range (n : Nat) : AllDistinct (List.range n) := by
  have h := allDistinct_range_aux 0 n
  have hmap : (List.range n).map (· + 0) = List.range n := by
    induction (List.range n) with
    | nil => rfl
    | cons _ _ _ => simp
  rwa [hmap] at h

/-- Accounting delta when resolving batch `b`: sum of `(newClaim - oldClaim)` over all unspent
notes equals `0` because every entry in `entries` nets out (`∑ δ_o = 0`) and unlisted notes
are untouched! -/
private theorem resolve_claims_preserved (M : Market) (s : LedgerSt) (b pStar : Nat)
    (entries : List LiveEntry) (a : Nat)
    (hnotRes : s.batches b = .openBatch ∨ ∃ p c h, s.batches b = .posting p c h)
    (hvalid : ValidNettedEntries M s b pStar entries) :
    liveClaimsFrom M (updBatch s.batches b (.resolved pStar entries)) s.spent a 0 s.notes =
      liveClaimsFrom M s.batches s.spent a 0 s.notes := by
  let bsNew := updBatch s.batches b (.resolved pStar entries)
  have hUnlisted : ∀ idx n, idx ∉ s.spent → s.notes[idx]? = some n →
      lookupEntry idx entries = none →
      noteClaim M bsNew idx n a = noteClaim M s.batches idx n a := by
    intro idx n _ _ hnone
    cases n with
    | ordinary _ _ _ => rfl
    | deposit _ _ terms =>
      simp only [noteClaim, bsNew, updBatch]
      by_cases hb : terms.batchId = b
      · subst hb
        simp only [↓reduceIte, hnone]
        rcases hnotRes with hopen | ⟨p, c, h, hpost⟩
        · rw [hopen]
        · rw [hpost]
      · simp [hb]
  let scaleA : Int :=
    (if M.goodsAsset = a then (M.lotAtoms : Int) else 0) -
    (if M.moneyAsset = a then (M.priceTable pStar : Int) else 0)
  have hEntryDiff : ∀ e ∈ entries,
      ∃ n, s.notes[e.noteId]? = some n ∧ e.noteId ∉ s.spent ∧
        (noteClaim M bsNew e.noteId n a : Int) - (noteClaim M s.batches e.noteId n a : Int) =
          scaleA * (match s.notes[e.noteId]? with
            | some (.deposit _ _ terms) => signedDelta terms.quantity terms.sideSell e.fillX
            | _ => 0) := by
    intro e he
    obtain ⟨asset, amt, terms, hget, hunsp, hbatch, hcoll, hfill, hbuy⟩ := hvalid.2.1 e he
    refine ⟨.deposit asset amt terms, hget, hunsp, ?_⟩
    have hlook : lookupEntry e.noteId entries = some e.fillX := by
      have aux : ∀ (l : List LiveEntry), AllDistinct (l.map (·.noteId)) → e ∈ l →
          lookupEntry e.noteId l = some e.fillX := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [List.map_cons, AllDistinct] at hnd
          simp only [lookupEntry]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp
          · have hne : x.noteId ≠ e.noteId := fun eq =>
              hnd.1 (by rw [eq]; exact List.mem_map_of_mem hmem')
            simp only [hne, ↓reduceIte]
            exact ih hnd.2 hmem'
      exact aux entries hvalid.1 he
    have hold : noteClaim M s.batches e.noteId (.deposit asset amt terms) a =
        if asset = a then amt else 0 := by
      simp only [noteClaim, hbatch]
      rcases hnotRes with hopen | ⟨p, c, h, hpost⟩
      · rw [hopen]
      · rw [hpost]
    have hnew : noteClaim M bsNew e.noteId (.deposit asset amt terms) a =
        (if M.moneyAsset = a then
          (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar e.fillX).1
         else 0) +
        (if M.goodsAsset = a then
          (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar e.fillX).2
         else 0) := by
      simp only [noteClaim, bsNew, updBatch, hbatch, ↓reduceIte, hlook, hcoll]
    rw [hget, hold, hnew]
    have hacc := payout_accounting_identity M terms.limitLevel terms.quantity terms.sideSell pStar e.fillX hfill hbuy
    dsimp only at hacc
    have hdistinct := M.distinctAssets
    cases hside : terms.sideSell <;>
      simp only [hside, worstCaseCollateral, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hcoll hacc ⊢
    · obtain ⟨rfl, rfl⟩ := hcoll
      by_cases hm : M.moneyAsset = a
      · subst hm
        have hg : M.goodsAsset ≠ M.moneyAsset := hdistinct.symm
        simp only [↓reduceIte, hg, Nat.add_zero, scaleA, Int.zero_sub, Int.neg_mul]
        omega
      · by_cases hg : M.goodsAsset = a
        · subst hg
          simp only [hm, ↓reduceIte, Nat.zero_add, scaleA, Int.sub_zero]
          omega
        · simp only [hm, hg, ↓reduceIte, Nat.add_zero, scaleA, Int.sub_self, Int.zero_mul]
    · obtain ⟨rfl, rfl⟩ := hcoll
      by_cases hm : M.moneyAsset = a
      · subst hm
        have hg : M.goodsAsset ≠ M.moneyAsset := hdistinct.symm
        simp only [↓reduceIte, hg, Nat.add_zero, scaleA, Int.zero_sub, Int.neg_mul]
        omega
      · by_cases hg : M.goodsAsset = a
        · subst hg
          simp only [hm, ↓reduceIte, Nat.zero_add, scaleA, Int.sub_zero]
          omega
        · simp only [hm, hg, ↓reduceIte, Nat.add_zero, scaleA, Int.sub_self, Int.zero_mul]
  let diffAt (idx : Nat) : Int :=
    match s.notes[idx]? with
    | some n =>
      if idx ∉ s.spent then
        (noteClaim M bsNew idx n a : Int) - (noteClaim M s.batches idx n a : Int)
      else 0
    | none => 0
  have hFoldAdd : ∀ (xs : List Int) (init : Int), xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ihx =>
      intro init; simp only [List.foldl_cons, Int.zero_add]; rw [ihx (init + x), ihx x]; omega
  have hSumNotes : ∀ (l : List PoolNote) (i : Nat),
      (∀ k (hk : k < l.length), s.notes[i + k]? = some l[k]) →
      (liveClaimsFrom M bsNew s.spent a i l : Int) - (liveClaimsFrom M s.batches s.spent a i l : Int) =
        ((List.range l.length).map (fun k => diffAt (i + k))).foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro i _; simp [liveClaimsFrom]
    | cons n rest ih =>
      intro i hget
      simp only [liveClaimsFrom, List.length_cons]
      have hhead := hget 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hhead
      have hih := ih (i + 1) (fun k hk => by
        have := hget (k + 1) (by simp only [List.length_cons]; omega)
        rw [show i + (k + 1) = i + 1 + k by omega] at this
        exact this)
      rw [range_succ_eq rest.length, List.map_cons, List.foldl_cons, Int.zero_add, hFoldAdd]
      have hmap : ((List.range rest.length).map (· + 1)).map (fun k => diffAt (i + k)) =
          (List.range rest.length).map (fun k => diffAt (i + 1 + k)) := by
        rw [List.map_map]
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, show i + (k + 1) = i + 1 + k by omega]
      rw [hmap, ← hih]
      simp only [diffAt, Nat.add_zero, hhead]
      split <;> omega
  have hmain := hSumNotes s.notes 0 (fun k hk => by simp [hk])
  simp only [Nat.zero_add] at hmain
  have hDiffZero : ∀ idx, idx ∉ entries.map (·.noteId) → diffAt idx = 0 := by
    intro idx hnot
    have hnone : lookupEntry idx entries = none := lookupEntry_none_of_not_mem idx entries hnot
    simp only [diffAt]
    cases hget : s.notes[idx]? with
    | none => rfl
    | some n =>
      by_cases hunsp : idx ∉ s.spent
      · simp only [hunsp]
        rw [hUnlisted idx n hunsp hget hnone]; omega
      · simp only [hunsp, ↓reduceIte]
  have hSumFilter : ∀ (dom sub : List Nat), AllDistinct dom → AllDistinct sub →
      (∀ x ∈ sub, x ∈ dom) → (∀ x ∈ dom, x ∉ sub → diffAt x = 0) →
      (dom.map diffAt).foldl (· + ·) 0 = (sub.map diffAt).foldl (· + ·) 0 := by
    intro dom
    induction dom with
    | nil =>
      intro sub _ _ hsub _
      cases sub with
      | nil => rfl
      | cons x _ => exact False.elim (by simpa using hsub x (List.mem_cons_self ..))
    | cons d ds ih =>
      intro sub hndD hndS hsub hzero
      obtain ⟨hdNotIn, hndDs⟩ := hndD
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [hFoldAdd]
      by_cases hd : d ∈ sub
      · let sub' := removeOne d sub
        have hndS' : AllDistinct sub' := allDistinct_removeOne hndS
        have hsub' : ∀ x ∈ sub', x ∈ ds := by
          intro x hx
          have hne : x ≠ d := by
            intro eq; subst eq
            exact not_mem_removeOne_of_distinct hndS hx
          have hxin : x ∈ sub := mem_removeOne sub hx
          rcases List.mem_cons.mp (hsub x hxin) with rfl | hds
          · exact False.elim (hne rfl)
          · exact hds
        have hzero' : ∀ x ∈ ds, x ∉ sub' → diffAt x = 0 := by
          intro x hxds hnot'
          have hne : x ≠ d := fun eq => hdNotIn (eq ▸ hxds)
          have hnotS : x ∉ sub := fun hxs => hnot' (mem_removeOne_of_ne hne sub hxs)
          exact hzero x (List.mem_cons_of_mem _ hxds) hnotS
        rw [ih sub' hndDs hndS' hsub' hzero']
        have hRemSum : ∀ (l : List Nat), d ∈ l →
            (l.map diffAt).foldl (· + ·) 0 = diffAt d + ((removeOne d l).map diffAt).foldl (· + ·) 0 := by
          intro l hmem
          induction l with
          | nil => cases hmem
          | cons y ys ihy =>
            simp only [removeOne, List.map_cons, List.foldl_cons, Int.zero_add]
            rw [hFoldAdd]
            by_cases hyd : y = d
            · subst hyd; simp
            · simp only [hyd, ↓reduceIte, List.map_cons, List.foldl_cons, Int.zero_add]
              rw [hFoldAdd (ys.map diffAt), hFoldAdd ((removeOne d ys).map diffAt)]
              rcases List.mem_cons.mp hmem with rfl | hys
              · exact False.elim (hyd rfl)
              · rw [ihy hys]; omega
        rw [hRemSum sub hd]
      · rw [hzero d (List.mem_cons_self ..) hd, Int.zero_add]
        exact ih sub hndDs hndS (fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hds
          · exact False.elim (hd hx)
          · exact hds) (fun x hx hns => hzero x (List.mem_cons_of_mem _ hx) hns)
  have hInDom : ∀ x ∈ entries.map (·.noteId), x ∈ List.range s.notes.length := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, _, hget, _, _, _, _, _⟩ := hvalid.2.1 e he
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    exact List.mem_range.mpr hlt
  have hRangeEq := hSumFilter (List.range s.notes.length) (entries.map (·.noteId))
    (allDistinct_range s.notes.length) hvalid.1 hInDom (fun x _ hnot => hDiffZero x hnot)
  have hMapFold : ∀ (es : List LiveEntry),
      (∀ e ∈ es, diffAt e.noteId = scaleA * (match s.notes[e.noteId]? with
        | some (.deposit _ _ terms) => signedDelta terms.quantity terms.sideSell e.fillX
        | _ => 0)) →
      ((es.map (·.noteId)).map diffAt).foldl (· + ·) 0 =
        scaleA * es.foldl (fun acc e =>
          match s.notes[e.noteId]? with
          | some (.deposit _ _ terms) => acc + signedDelta terms.quantity terms.sideSell e.fillX
          | _ => acc) 0 := by
    intro es
    induction es with
    | nil => intro _; simp
    | cons e rest ih =>
      intro hpe
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [hFoldAdd]
      have hhead := hpe e (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hpe x (List.mem_cons_of_mem _ hx))
      have hshift : ∀ (l : List LiveEntry) (init : Int),
          l.foldl (fun acc x =>
            match s.notes[x.noteId]? with
            | some (.deposit _ _ terms) => acc + signedDelta terms.quantity terms.sideSell x.fillX
            | _ => acc) init =
          init + l.foldl (fun acc x =>
            match s.notes[x.noteId]? with
            | some (.deposit _ _ terms) => acc + signedDelta terms.quantity terms.sideSell x.fillX
            | _ => acc) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ihx =>
          intro init; simp only [List.foldl_cons]
          cases s.notes[x.noteId]? with
          | none => rw [ihx init]
          | some n =>
            cases n with
            | ordinary _ _ _ => rw [ihx init]
            | deposit _ _ terms =>
              simp only [Int.zero_add]
              rw [ihx (init + signedDelta terms.quantity terms.sideSell x.fillX),
                  ihx (signedDelta terms.quantity terms.sideSell x.fillX)]
              omega
      rw [hhead, hrest]
      cases hne : s.notes[e.noteId]? with
      | none => simp only [Int.mul_zero, Int.zero_add]
      | some n =>
        cases n with
        | ordinary _ _ _ => simp only [Int.mul_zero, Int.zero_add]
        | deposit _ _ terms =>
          dsimp only
          rw [hshift rest (signedDelta terms.quantity terms.sideSell e.fillX), Int.mul_add]
  have hAllDiff : ∀ e ∈ entries, diffAt e.noteId = scaleA * (match s.notes[e.noteId]? with
      | some (.deposit _ _ terms) => signedDelta terms.quantity terms.sideSell e.fillX
      | _ => 0) := by
    intro e he
    obtain ⟨n, hget, hunsp, hdiff⟩ := hEntryDiff e he
    simp only [diffAt, hget, hunsp, not_false_eq_true, ↓reduceIte]
    rw [← hget]
    exact hdiff
  have hZeroDiff : ((entries.map (·.noteId)).map diffAt).foldl (· + ·) 0 = 0 := by
    rw [hMapFold entries hAllDiff, hvalid.2.2]; simp
  change (liveClaimsFrom M bsNew s.spent a 0 s.notes : Int) -
      (liveClaimsFrom M s.batches s.spent a 0 s.notes : Int) =
      ((List.range s.notes.length).map diffAt).foldl (· + ·) 0 at hmain
  rw [hRangeEq, hZeroDiff] at hmain
  dsimp only [bsNew] at hmain
  omega

/-- Single-step preservation of `SpentInBounds` and exact multi-asset vault conservation. -/
theorem ledgerStep_conserves {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : LedgerStep M s act t) (hb : SpentInBounds s)
    (hcons : ∀ a, totalExercisableClaims M s a = s.vault a) :
    SpentInBounds t ∧ (∀ a, totalExercisableClaims M t a = t.vault a) := by
  cases hstep with
  | shield asset amount owner =>
    refine ⟨fun j hj => by have := hb j hj; simp; omega, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [liveClaimsFrom_append M s.batches s.spent a s.notes [.ordinary asset amount owner] 0
      (fun j hj => by have := hb j hj; omega)]
    have hfresh : s.notes.length ∉ s.spent := fun hmem => by have := hb _ hmem; omega
    simp only [Nat.zero_add, liveClaimsFrom, hfresh, not_false_eq_true, ↓reduceIte, noteClaim,
      Nat.add_zero, updVault]
    have ha := hcons a
    by_cases he : a = asset
    · subst he; simp only [↓reduceIte]; omega
    · simp only [he, Ne.symm he, ↓reduceIte]; omega
  | deposit noteId depositAmt asset amt owner terms hnote hunspent hle hopen =>
    have hlt : noteId < s.notes.length := (List.getElem?_eq_some_iff.mp hnote).1
    refine ⟨fun j hj => by
      rcases List.mem_cons.mp hj with rfl | hj'
      · simp; omega
      · have := hb j hj'; simp; omega, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [liveClaimsFrom_append M s.batches (noteId :: s.spent) a s.notes
      [.deposit asset depositAmt terms, .ordinary asset (amt - depositAmt) owner] 0
      (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj'
        · omega
        · have := hb j hj'; omega)]
    have hspend := liveClaimsFrom_spend M s.batches s.spent a hunspent s.notes 0 (Nat.zero_le _)
      (by simpa using hnote)
    have hf1 : s.notes.length ∉ noteId :: s.spent := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · omega
      · have := hb _ hm'; omega
    have hf2 : s.notes.length + 1 ∉ noteId :: s.spent := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · omega
      · have := hb _ hm'; omega
    simp only [Nat.zero_add, liveClaimsFrom, hf1, hf2, not_false_eq_true, ↓reduceIte,
      noteClaim, hopen, Nat.add_zero] at hspend ⊢
    have ha := hcons a
    by_cases he : asset = a
    · subst he; simp only [↓reduceIte] at hspend ⊢; omega
    · simp only [he, ↓reduceIte] at hspend ⊢; omega
  | postResult b pStar cnt h now hopen _ =>
    refine ⟨hb, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [liveClaimsFrom_congr_batches M (updBatch s.batches b (.posting pStar cnt h)) s.batches s.spent a s.notes 0]
    · exact hcons a
    · intro idx n _ _ _
      cases n with
      | ordinary _ _ _ => rfl
      | deposit _ _ terms =>
        simp only [noteClaim, updBatch]
        by_cases he : terms.batchId = b
        · subst he; simp [hopen]
        · simp [he]
  | resolve b pStar now entries hnotRes _ hvalid =>
    refine ⟨hb, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [resolve_claims_preserved M s b pStar entries a hnotRes hvalid]
    exact hcons a
  | markDead b now certifiedStop hguard =>
    refine ⟨hb, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [liveClaimsFrom_congr_batches M (updBatch s.batches b .dead) s.batches s.spent a s.notes 0]
    · exact hcons a
    · intro idx n _ _ _
      cases n with
      | ordinary _ _ _ => rfl
      | deposit _ _ terms =>
        simp only [noteClaim, updBatch]
        by_cases he : terms.batchId = b
        · subst he
          cases hst : s.batches terms.batchId with
          | openBatch => simp
          | posting _ _ _ => simp
          | dead => simp
          | resolved _ _ => rw [hst] at hguard; exact False.elim hguard
        · simp [he]
  | settle noteId asset amt pStar fillX terms entries hnote hunspent hres hlook hcoll =>
    have hlt : noteId < s.notes.length := (List.getElem?_eq_some_iff.mp hnote).1
    refine ⟨fun j hj => by
      rcases List.mem_cons.mp hj with rfl | hj'
      · simp; omega
      · have := hb j hj'; simp; omega, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [liveClaimsFrom_append M s.batches (noteId :: s.spent) a s.notes
      [.ordinary M.moneyAsset
          (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fillX).1
          terms.payoutOwner,
       .ordinary M.goodsAsset
          (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fillX).2
          terms.payoutOwner] 0
      (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj'
        · omega
        · have := hb j hj'; omega)]
    have hspend := liveClaimsFrom_spend M s.batches s.spent a hunspent s.notes 0 (Nat.zero_le _)
      (by simpa using hnote)
    have hf1 : s.notes.length ∉ noteId :: s.spent := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · omega
      · have := hb _ hm'; omega
    have hf2 : s.notes.length + 1 ∉ noteId :: s.spent := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · omega
      · have := hb _ hm'; omega
    simp only [Nat.zero_add, liveClaimsFrom, hf1, hf2, not_false_eq_true, ↓reduceIte,
      noteClaim, hres, hlook, hcoll, Nat.add_zero] at hspend ⊢
    have ha := hcons a
    omega
  | refund noteId asset amt terms hnote hunspent hexit =>
    have hlt : noteId < s.notes.length := (List.getElem?_eq_some_iff.mp hnote).1
    refine ⟨fun j hj => by
      rcases List.mem_cons.mp hj with rfl | hj'
      · simp; omega
      · have := hb j hj'; simp; omega, fun a => ?_⟩
    unfold totalExercisableClaims at hcons ⊢
    rw [liveClaimsFrom_append M s.batches (noteId :: s.spent) a s.notes
      [.ordinary asset amt terms.payoutOwner] 0
      (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj'
        · omega
        · have := hb j hj'; omega)]
    have hspend := liveClaimsFrom_spend M s.batches s.spent a hunspent s.notes 0 (Nat.zero_le _)
      (by simpa using hnote)
    have hf1 : s.notes.length ∉ noteId :: s.spent := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · omega
      · have := hb _ hm'; omega
    have hclaim : noteClaim M s.batches noteId (.deposit asset amt terms) a =
        if asset = a then amt else 0 := by
      rcases hexit with hdead | ⟨pStar, entries, hres, hnone⟩ | ⟨pStar, entries, hres, hmis⟩
      · simp [noteClaim, hdead]
      · simp [noteClaim, hres, hnone]
      · cases hl : lookupEntry noteId entries <;> simp [noteClaim, hres, hl, hmis]
    rw [hclaim] at hspend
    simp only [Nat.zero_add, liveClaimsFrom, hf1, not_false_eq_true, ↓reduceIte,
      noteClaim, Nat.add_zero]
    have ha := hcons a
    omega

/-- **Main Theorem 3 (`settle_refund_conserves_value`)**:
Across ANY arbitrary multi-step run starting from `initLedger` (`Shield → Deposit → Post →
Resolve | Dead → Settle | Refund`), for EVERY asset `a : Nat`, total unspent exercisable claims
equal the pool vault balance `s.vault a` identically! -/
theorem settle_refund_conserves_value (M : Market) {s : LedgerSt} (r : LedgerRuns M initLedger s) :
    ∀ a, totalExercisableClaims M s a = s.vault a := by
  have hInit : SpentInBounds initLedger ∧ (∀ a, totalExercisableClaims M initLedger a = initLedger.vault a) :=
    ⟨fun _ h => (by cases h), fun _ => rfl⟩
  suffices aux : ∀ {u v : LedgerSt}, LedgerRuns M u v →
      SpentInBounds u → (∀ a, totalExercisableClaims M u a = u.vault a) →
      SpentInBounds v ∧ (∀ a, totalExercisableClaims M v a = v.vault a) by
    exact (aux r hInit.1 hInit.2).2
  intro u v run
  induction run with
  | refl => intro hb hc; exact ⟨hb, hc⟩
  | step act hs _ ih =>
    intro hb hc
    obtain ⟨hb', hc'⟩ := ledgerStep_conserves hs hb hc
    exact ih hb' hc'

/-- Executable bounds check on `s.spent` indices. -/
def checkSpentInBounds (s : LedgerSt) : Bool :=
  s.spent.all (fun j => decide (j < s.notes.length))

theorem checkSpentInBounds_ok {s : LedgerSt} (h : checkSpentInBounds s = true) :
    SpentInBounds s := by
  intro j hj
  simp only [checkSpentInBounds, List.all_eq_true, decide_eq_true_eq] at h
  exact h j hj

/-- Every ledger state reachable from `initLedger` satisfies `SpentInBounds`. -/
theorem ledgerRuns_spentInBounds {M : Market} {s : LedgerSt} (r : LedgerRuns M initLedger s) :
    SpentInBounds s := by
  have hInit : SpentInBounds initLedger ∧ (∀ a, totalExercisableClaims M initLedger a = initLedger.vault a) :=
    ⟨fun _ h => (by cases h), fun _ => rfl⟩
  suffices aux : ∀ {u v : LedgerSt}, LedgerRuns M u v →
      SpentInBounds u → (∀ a, totalExercisableClaims M u a = u.vault a) →
      SpentInBounds v ∧ (∀ a, totalExercisableClaims M v a = v.vault a) by
    exact (aux r hInit.1 hInit.2).1
  intro u v run
  induction run with
  | refl => intro hb hc; exact ⟨hb, hc⟩
  | step act hs _ ih =>
    intro hb hc
    obtain ⟨hb', hc'⟩ := ledgerStep_conserves hs hb hc
    exact ih hb' hc'

/-- Single-step conservation applied directly to any reachable state from `initLedger`. -/
theorem ledgerStep_conserves_of_run {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hrun : LedgerRuns M initLedger s) (hstep : LedgerStep M s act t) :
    SpentInBounds t ∧ (∀ a, totalExercisableClaims M t a = t.vault a) :=
  ledgerStep_conserves hstep (ledgerRuns_spentInBounds hrun) (settle_refund_conserves_value M hrun)

/-- **CS-1 Refutation (`cs1_no_refund_or_settle_minting`)**:
1. Any `refundDeposit` on a deposit note `(asset, amt, terms)` appends strictly
   `.ordinary asset amt terms.payoutOwner` (independent of `terms.limitLevel` and `terms.quantity`).
2. Any `settleDeposit` on an under-funded / mismatched deposit
   `(asset, amt) ≠ worstCaseCollateral M terms` is IMPOSSIBLE, even if the batch is `resolved`
   and lists `noteId`! -/
theorem cs1_no_refund_or_settle_minting (M : Market) (s : LedgerSt) (noteId asset amt : Nat)
    (terms : DepositTerms) (hnote : s.notes[noteId]? = some (.deposit asset amt terms)) :
    (∀ t, LedgerStep M s (.refundDeposit noteId) t →
      t.notes = s.notes ++ [.ordinary asset amt terms.payoutOwner]) ∧
    ((asset, amt) ≠ worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell →
      ∀ t, ¬LedgerStep M s (.settleDeposit noteId) t) := by
  constructor
  · intro t hs
    cases hs with
    | refund =>
      rename_i a' v' t' hn' _ _
      rw [hnote] at hn'
      cases hn'
      rfl
  · intro hmis t hs
    cases hs with
    | settle =>
      rename_i a' v' p' f' t' es' _ hc' hn' _ _
      rw [hnote] at hn'
      cases hn'
      exact hmis hc'

/-- **CS-3 Refutation (`cs3_no_dead_batch_lockup`)**:
At any time `now ≥ M.resultDeadline + M.postWindow`, for ANY unspent deposit `(asset, amt, terms)`
at `noteId` in batch `b = terms.batchId`, whatever its collateral:
- Either `b` is `resolved` and `noteId` is listed with matching collateral (so `settleDeposit`
  is immediately enabled), OR
- `b` is `resolved` and `noteId` is listed without its worst-case collateral (so it cannot
  settle and `refundDeposit` is immediately enabled), OR
- `b` is `resolved` and `noteId` is unlisted (so `refundDeposit` is immediately enabled), OR
- `b` is `dead` (so `refundDeposit` is immediately enabled), OR
- `b` is `openBatch`/`posting` (so `markDead b now false` immediately transitions `b` to `dead`,
  after which `refundDeposit` is immediately enabled!).
No deposit can EVER be locked in limbo! -/
theorem cs3_no_dead_batch_lockup (M : Market) (s : LedgerSt) (noteId asset amt : Nat)
    (terms : DepositTerms) (now : Nat)
    (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
    (hunspent : noteId ∉ s.spent)
    (hafter : M.resultDeadline + M.postWindow ≤ now) :
    (∃ t, LedgerStep M s (.settleDeposit noteId) t) ∨
    (∃ t, LedgerStep M s (.refundDeposit noteId) t) ∨
    (∃ s' t, LedgerStep M s (.markDead terms.batchId now false) s' ∧
      LedgerStep M s' (.refundDeposit noteId) t) := by
  cases hst : s.batches terms.batchId with
  | resolved pStar entries =>
    cases hlook : lookupEntry noteId entries with
    | some fillX =>
      by_cases hcoll : (asset, amt) =
          worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell
      · exact Or.inl ⟨_, LedgerStep.settle s noteId asset amt pStar fillX terms entries
          hnote hunspent hst hlook hcoll⟩
      · exact Or.inr (Or.inl ⟨_, LedgerStep.refund s noteId asset amt terms
          hnote hunspent (Or.inr (Or.inr ⟨pStar, entries, hst, hcoll⟩))⟩)
    | none =>
      exact Or.inr (Or.inl ⟨_, LedgerStep.refund s noteId asset amt terms
        hnote hunspent (Or.inr (Or.inl ⟨pStar, entries, hst, hlook⟩))⟩)
  | dead =>
    exact Or.inr (Or.inl ⟨_, LedgerStep.refund s noteId asset amt terms
      hnote hunspent (Or.inl hst)⟩)
  | openBatch =>
    have hdead : LedgerStep M s (.markDead terms.batchId now false)
        { s with batches := updBatch s.batches terms.batchId .dead } :=
      LedgerStep.markDead s terms.batchId now false (by rw [hst]; right; omega)
    have href : LedgerStep M { s with batches := updBatch s.batches terms.batchId .dead }
        (.refundDeposit noteId) _ :=
      LedgerStep.refund _ noteId asset amt terms hnote hunspent (Or.inl (by simp [updBatch]))
    exact Or.inr (Or.inr ⟨_, _, hdead, href⟩)
  | posting _ _ _ =>
    have hdead : LedgerStep M s (.markDead terms.batchId now false)
        { s with batches := updBatch s.batches terms.batchId .dead } :=
      LedgerStep.markDead s terms.batchId now false (by rw [hst]; right; exact hafter)
    have href : LedgerStep M { s with batches := updBatch s.batches terms.batchId .dead }
        (.refundDeposit noteId) _ :=
      LedgerStep.refund _ noteId asset amt terms hnote hunspent (Or.inl (by simp [updBatch]))
    exact Or.inr (Or.inr ⟨_, _, hdead, href⟩)

/-! ## Section 5: The `> f` Corrupt-Committee Trust Boundary

Section 4 resolves a batch only with `ValidNettedEntries` (distinct, collateralised, bounded,
limit-respecting, netted fills): that is what an honest committee posts. Here the committee is
arbitrary. The ledger still enforces its own transitions, and `SETTLE` derives the fill from the
listed value with the total rule `totalOrderFill` instead of trusting it. What survives is each
trader's own limit; what does not survive is pool-wide solvency. -/

/-- Total fill rule (`compute_total_order_fill` in `settle.rs`): everything strictly in the money,
nothing strictly out of it, and at the margin the committee-opened value `opened` when it fits the
order and `0` otherwise. Defined for every `opened`, so a listed deposit can always settle.
For a seller the fill is the retained (bought-back) quantity; `q - fill` lots are sold. -/
def totalOrderFill (L q pStar opened : Nat) : Nat :=
  if pStar < L then q
  else if L < pStar then 0
  else if opened ≤ q then opened else 0

theorem totalOrderFill_le (L q pStar opened : Nat) : totalOrderFill L q pStar opened ≤ q := by
  unfold totalOrderFill
  repeat' split
  all_goals omega

theorem totalOrderFill_in_the_money {L q pStar : Nat} (opened : Nat) (h : pStar < L) :
    totalOrderFill L q pStar opened = q := by
  simp [totalOrderFill, h]

theorem totalOrderFill_out_of_the_money {L q pStar : Nat} (opened : Nat) (h : L < pStar) :
    totalOrderFill L q pStar opened = 0 := by
  have h' : ¬pStar < L := by omega
  simp [totalOrderFill, h, h']

theorem totalOrderFill_marginal {L q opened : Nat} (h : opened ≤ q) :
    totalOrderFill L q L opened = opened := by
  simp [totalOrderFill, h]

/-- A positive fill never happens above the trader's limit level. -/
theorem totalOrderFill_pos_imp {L q pStar opened : Nat}
    (h : 0 < totalOrderFill L q pStar opened) : pStar ≤ L := by
  by_cases h1 : L < pStar
  · rw [totalOrderFill_out_of_the_money _ h1] at h; omega
  · omega

/-- A short fill never happens strictly below the trader's limit level. -/
theorem totalOrderFill_lt_imp {L q pStar opened : Nat}
    (h : totalOrderFill L q pStar opened < q) : L ≤ pStar := by
  by_cases h1 : pStar < L
  · rw [totalOrderFill_in_the_money _ h1] at h; omega
  · omega

/-- The rule is a projection: its own output is a fixpoint. -/
theorem totalOrderFill_idem (L q pStar opened : Nat) :
    totalOrderFill L q pStar (totalOrderFill L q pStar opened) =
      totalOrderFill L q pStar opened := by
  by_cases h1 : pStar < L
  · rw [totalOrderFill_in_the_money _ h1, totalOrderFill_in_the_money _ h1]
  · by_cases h2 : L < pStar
    · rw [totalOrderFill_out_of_the_money _ h2, totalOrderFill_out_of_the_money _ h2]
    · have hle := totalOrderFill_le L q pStar opened
      generalize totalOrderFill L q pStar opened = v at hle ⊢
      simp [totalOrderFill, h1, h2, hle]

/-- Whatever the committee opens, the fill maximises the trader's own surplus
`(π(L) - π(p*)) * x` over every feasible `x ≤ q` at the published price. -/
theorem totalOrderFill_surplus_optimal (M : Market) (L q pStar opened x : Nat) (hx : x ≤ q) :
    ((M.priceTable L : Int) - (M.priceTable pStar : Int)) * (x : Int) ≤
      ((M.priceTable L : Int) - (M.priceTable pStar : Int)) *
        (totalOrderFill L q pStar opened : Int) := by
  by_cases h1 : pStar < L
  · rw [totalOrderFill_in_the_money _ h1]
    have hmono := M.priceMono pStar L (by omega)
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  · by_cases h2 : L < pStar
    · rw [totalOrderFill_out_of_the_money _ h2]
      have hmono := M.priceMono L pStar (by omega)
      have h0 : 0 ≤ ((M.priceTable pStar : Int) - (M.priceTable L : Int)) * (x : Int) :=
        Int.mul_nonneg (by omega) (by omega)
      have e : ((M.priceTable L : Int) - (M.priceTable pStar : Int)) * (x : Int) =
          -(((M.priceTable pStar : Int) - (M.priceTable L : Int)) * (x : Int)) := by
        rw [← Int.neg_mul]; congr 1; omega
      have hz : ((M.priceTable L : Int) - (M.priceTable pStar : Int)) * ((0 : Nat) : Int) = 0 := by
        simp
      rw [hz, e]
      omega
    · have hLp : L = pStar := by omega
      subst hLp
      simp

/-- `payout_accounting_identity` in projection form, from the two limit facts of the fill rule. -/
theorem payout_accounting_exact (M : Market) (L q : Nat) (sideSell : Bool) (pStar fill : Nat)
    (hfill : fill ≤ q) (hpos : 0 < fill → pStar ≤ L) :
    ((payoutAmounts M L q sideSell pStar fill).1 : Int) =
        (if sideSell then 0 else ((M.priceTable L * q : Nat) : Int)) -
          (M.priceTable pStar : Int) * signedDelta q sideSell fill ∧
    ((payoutAmounts M L q sideSell pStar fill).2 : Int) =
        (if sideSell then ((M.lotAtoms * q : Nat) : Int) else 0) +
          (M.lotAtoms : Int) * signedDelta q sideSell fill := by
  have hbuy : sideSell = false → fill = 0 ∨ pStar ≤ L := fun _ => by
    by_cases hz : 0 < fill
    · exact Or.inr (hpos hz)
    · exact Or.inl (by omega)
  have h := payout_accounting_identity M L q sideSell pStar fill hfill hbuy
  cases sideSell <;> exact h

/-- Individual rationality of a limit-respecting fill: valuing a lot at the trader's own
`priceTable L`, the money paid out plus the lots held is worth at least `priceTable L * q`.
For a buyer that is the whole deposit; for a seller it says every sold lot fetched the ask. -/
theorem payout_individually_rational (M : Market) (L q : Nat) (sideSell : Bool) (pStar fill : Nat)
    (hfill : fill ≤ q) (hpos : 0 < fill → pStar ≤ L) (hshort : fill < q → L ≤ pStar) :
    M.priceTable L * q ≤
      (payoutAmounts M L q sideSell pStar fill).1 + M.priceTable L * fill := by
  cases sideSell with
  | true =>
    simp only [payoutAmounts, ↓reduceIte]
    have hsplit : M.priceTable L * q =
        M.priceTable L * (q - fill) + M.priceTable L * fill := by
      rw [← Nat.mul_add]; congr 1; omega
    have hle : M.priceTable L * (q - fill) ≤ M.priceTable pStar * (q - fill) := by
      by_cases hz : fill < q
      · exact Nat.mul_le_mul_right _ (M.priceMono L pStar (hshort hz))
      · have h0 : q - fill = 0 := by omega
        rw [h0]; simp
    omega
  | false =>
    simp only [payoutAmounts, Bool.false_eq_true, ↓reduceIte]
    have h1 : M.priceTable pStar * fill ≤ M.priceTable L * fill := by
      by_cases hz : 0 < fill
      · exact Nat.mul_le_mul_right _ (M.priceMono pStar L (hpos hz))
      · have h0 : fill = 0 := by omega
        rw [h0]; simp
    have h2 : M.priceTable L * fill ≤ M.priceTable L * q := Nat.mul_le_mul_left _ hfill
    omega

/-- One step of the settlement ledger under an arbitrary committee. The ledger's own rules are
those of `LedgerStep`; the committee's contribution is not checked at all: `resolve` accepts any
price and any entry list (no netting, no distinctness, no collateral, no fill bound), and each
entry's `fillX` is read as the opened value fed to `totalOrderFill` at `settle`. -/
inductive CorruptStep (M : Market) : LedgerSt → LedgerAct → LedgerSt → Prop
  | shield (s : LedgerSt) (asset amount owner : Nat) :
      CorruptStep M s (.shieldOrdinary asset amount owner)
        { s with
          notes := s.notes ++ [.ordinary asset amount owner],
          vault := updVault s.vault asset amount }
  | deposit (s : LedgerSt) (noteId depositAmt asset amt owner : Nat) (terms : DepositTerms)
      (hnote : s.notes[noteId]? = some (.ordinary asset amt owner))
      (hunspent : noteId ∉ s.spent)
      (hle : depositAmt ≤ amt)
      (hopen : s.batches terms.batchId = .openBatch) :
      CorruptStep M s (.depositJoinSplit noteId depositAmt terms)
        { s with
          notes := s.notes ++ [.deposit asset depositAmt terms, .ordinary asset (amt - depositAmt) owner],
          spent := noteId :: s.spent }
  | postResult (s : LedgerSt) (b pStar cnt h now : Nat)
      (hopen : s.batches b = .openBatch)
      (hbefore : now < M.resultDeadline) :
      CorruptStep M s (.postResult b pStar cnt h now)
        { s with batches := updBatch s.batches b (.posting pStar cnt h) }
  | resolve (s : LedgerSt) (b pStar now : Nat) (entries : List LiveEntry)
      (hnotRes : s.batches b = .openBatch ∨ ∃ p c h, s.batches b = .posting p c h)
      (hbefore : now < M.resultDeadline + M.postWindow) :
      CorruptStep M s (.resolveBatch b pStar entries now)
        { s with batches := updBatch s.batches b (.resolved pStar entries) }
  | markDead (s : LedgerSt) (b now : Nat) (certifiedStop : Bool)
      (hguard : match s.batches b with
        | .openBatch => certifiedStop = true ∨ M.resultDeadline ≤ now
        | .posting _ _ _ => certifiedStop = true ∨ M.resultDeadline + M.postWindow ≤ now
        | .dead => True
        | .resolved _ _ => False) :
      CorruptStep M s (.markDead b now certifiedStop)
        { s with batches := updBatch s.batches b .dead }
  | settle (s : LedgerSt) (noteId asset amt pStar opened : Nat) (terms : DepositTerms)
      (entries : List LiveEntry)
      (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
      (hunspent : noteId ∉ s.spent)
      (hres : s.batches terms.batchId = .resolved pStar entries)
      (hlook : lookupEntry noteId entries = some opened)
      (hcoll : (asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell) :
      CorruptStep M s (.settleDeposit noteId)
        { s with
          notes := s.notes ++
            [.ordinary M.moneyAsset
                (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar
                  (totalOrderFill terms.limitLevel terms.quantity pStar opened)).1
                terms.payoutOwner,
             .ordinary M.goodsAsset
                (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar
                  (totalOrderFill terms.limitLevel terms.quantity pStar opened)).2
                terms.payoutOwner],
          spent := noteId :: s.spent }
  | refund (s : LedgerSt) (noteId asset amt : Nat) (terms : DepositTerms)
      (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
      (hunspent : noteId ∉ s.spent)
      (hexit : s.batches terms.batchId = .dead ∨
        (∃ pStar entries, s.batches terms.batchId = .resolved pStar entries ∧
          lookupEntry noteId entries = none) ∨
        (∃ pStar entries, s.batches terms.batchId = .resolved pStar entries ∧
          (asset, amt) ≠
            worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell)) :
      CorruptStep M s (.refundDeposit noteId)
        { s with
          notes := s.notes ++ [.ordinary asset amt terms.payoutOwner],
          spent := noteId :: s.spent }

/-- Multi-step execution under an arbitrary committee. -/
inductive CorruptRuns (M : Market) : LedgerSt → LedgerSt → Prop
  | refl (s : LedgerSt) : CorruptRuns M s s
  | step {s t u : LedgerSt} (act : LedgerAct) :
      CorruptStep M s act t → CorruptRuns M t u → CorruptRuns M s u

/-- What a settlement of the deposit `(asset, amt, terms)` at `noteId` guarantees its owner when
the batch was resolved by an arbitrary committee at published price `pStar`. -/
structure LimitSafeSettle (M : Market) (s t : LedgerSt) (noteId asset amt : Nat)
    (terms : DepositTerms) (pStar fill : Nat) : Prop where
  /-- `pStar` is the price on the ledger for the trader's batch and `fill` is the total rule
  applied to the value the committee listed. -/
  published : ∃ entries opened,
    s.batches terms.batchId = .resolved pStar entries ∧
    lookupEntry noteId entries = some opened ∧
    fill = totalOrderFill terms.limitLevel terms.quantity pStar opened
  collateral : (asset, amt) =
    worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell
  fillLe : fill ≤ terms.quantity
  /-- Lots are held only at a price not above the limit (a buyer never pays more than its bid). -/
  heldWithinLimit : 0 < fill → pStar ≤ terms.limitLevel
  /-- Lots are given up only at a price not below the limit (a seller never sells under its ask). -/
  shortOnlyAtLimit : fill < terms.quantity → terms.limitLevel ≤ pStar
  strictlyInMoney : pStar < terms.limitLevel → fill = terms.quantity
  strictlyOutOfMoney : terms.limitLevel < pStar → fill = 0
  /-- No feasible quantity would have served the trader better at the published price. -/
  surplusOptimal : ∀ x, x ≤ terms.quantity →
    ((M.priceTable terms.limitLevel : Int) - (M.priceTable pStar : Int)) * (x : Int) ≤
      ((M.priceTable terms.limitLevel : Int) - (M.priceTable pStar : Int)) * (fill : Int)
  payoutNotes : t.notes = s.notes ++
    [.ordinary M.moneyAsset
        (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fill).1
        terms.payoutOwner,
     .ordinary M.goodsAsset
        (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fill).2
        terms.payoutOwner]
  spentExactly : t.spent = noteId :: s.spent
  /-- Signed money accounting over `Int`: the `Nat` payout is not a truncation. -/
  moneyExact :
    ((payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fill).1 : Int) =
      (if terms.sideSell then 0
        else ((M.priceTable terms.limitLevel * terms.quantity : Nat) : Int)) -
      (M.priceTable pStar : Int) * signedDelta terms.quantity terms.sideSell fill
  goodsExact :
    ((payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fill).2 : Int) =
      (if terms.sideSell then ((M.lotAtoms * terms.quantity : Nat) : Int) else 0) +
      (M.lotAtoms : Int) * signedDelta terms.quantity terms.sideSell fill
  individuallyRational :
    M.priceTable terms.limitLevel * terms.quantity ≤
      (payoutAmounts M terms.limitLevel terms.quantity terms.sideSell pStar fill).1 +
        M.priceTable terms.limitLevel * fill

/-- **Individual trader safety under an arbitrary committee
(`corrupt_committee_individual_trader_safe`)**:
from ANY ledger state, for ANY unspent deposit, EVERY step of the corrupt ledger either leaves
the deposit in place and unspent, or refunds exactly its own `(asset, amt)` to its payout owner,
or settles it at the published price with a fill inside `[0, q]` that respects the trader's own
limit, is surplus-optimal for the trader, pays out exactly `payoutAmounts` with no truncation,
and is individually rational. No hypothesis constrains the committee's price or entry list. -/
theorem corrupt_committee_individual_trader_safe (M : Market) {s t : LedgerSt} {act : LedgerAct}
    (noteId asset amt : Nat) (terms : DepositTerms)
    (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
    (hunspent : noteId ∉ s.spent)
    (hstep : CorruptStep M s act t) :
    (noteId ∉ t.spent ∧ t.notes[noteId]? = some (.deposit asset amt terms)) ∨
    (act = .refundDeposit noteId ∧
      t.notes = s.notes ++ [.ordinary asset amt terms.payoutOwner] ∧
      t.spent = noteId :: s.spent) ∨
    (∃ pStar fill, act = .settleDeposit noteId ∧
      LimitSafeSettle M s t noteId asset amt terms pStar fill) := by
  have hlt : noteId < s.notes.length := (List.getElem?_eq_some_iff.mp hnote).1
  have hkeep : ∀ extra : List PoolNote,
      (s.notes ++ extra)[noteId]? = some (.deposit asset amt terms) := by
    intro extra
    rw [List.getElem?_append_left hlt]
    exact hnote
  cases hstep with
  | shield a v o => exact Or.inl ⟨hunspent, hkeep _⟩
  | deposit n d a v o tm hn hu hle hopen =>
    refine Or.inl ⟨fun hm => ?_, hkeep _⟩
    rcases List.mem_cons.mp hm with heq | hm'
    · subst heq
      rw [hnote] at hn
      cases hn
    · exact hunspent hm'
  | postResult b p c h now hopen hbefore => exact Or.inl ⟨hunspent, hnote⟩
  | resolve b p now es hnotRes hbefore => exact Or.inl ⟨hunspent, hnote⟩
  | markDead b now cs hguard => exact Or.inl ⟨hunspent, hnote⟩
  | settle n a v p o tm es hn hu hres hlook hcoll =>
    by_cases heq : noteId = n
    · subst heq
      rw [hnote] at hn
      cases hn
      have hfill := totalOrderFill_le terms.limitLevel terms.quantity p o
      have hpos : 0 < totalOrderFill terms.limitLevel terms.quantity p o → p ≤ terms.limitLevel :=
        totalOrderFill_pos_imp
      have hshort : totalOrderFill terms.limitLevel terms.quantity p o < terms.quantity →
          terms.limitLevel ≤ p := totalOrderFill_lt_imp
      have hacc := payout_accounting_exact M terms.limitLevel terms.quantity terms.sideSell p
        (totalOrderFill terms.limitLevel terms.quantity p o) hfill hpos
      exact Or.inr (Or.inr ⟨p, totalOrderFill terms.limitLevel terms.quantity p o, rfl,
        { published := ⟨es, o, hres, hlook, rfl⟩
          collateral := hcoll
          fillLe := hfill
          heldWithinLimit := hpos
          shortOnlyAtLimit := hshort
          strictlyInMoney := fun h => totalOrderFill_in_the_money o h
          strictlyOutOfMoney := fun h => totalOrderFill_out_of_the_money o h
          surplusOptimal := fun x hx =>
            totalOrderFill_surplus_optimal M terms.limitLevel terms.quantity p o x hx
          payoutNotes := rfl
          spentExactly := rfl
          moneyExact := hacc.1
          goodsExact := hacc.2
          individuallyRational :=
            payout_individually_rational M terms.limitLevel terms.quantity terms.sideSell p
              (totalOrderFill terms.limitLevel terms.quantity p o) hfill hpos hshort }⟩)
    · refine Or.inl ⟨fun hm => ?_, hkeep _⟩
      rcases List.mem_cons.mp hm with h | h
      · exact heq h
      · exact hunspent h
  | refund n a v tm hn hu hexit =>
    by_cases heq : noteId = n
    · subst heq
      rw [hnote] at hn
      cases hn
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · refine Or.inl ⟨fun hm => ?_, hkeep _⟩
      rcases List.mem_cons.mp hm with h | h
      · exact heq h
      · exact hunspent h

/-- **Exit liveness under an arbitrary committee (`corrupt_committee_exit_always_enabled`)**:
once `now ≥ resultDeadline + postWindow`, every unspent deposit, whatever its collateral, has an
enabled exit on the corrupt ledger: `settle` if the committee listed it and it holds its
worst-case collateral, `refund` if it is listed without that collateral, if the batch resolved
without it, or if the batch died, and otherwise `markDead` followed by `refund`. -/
theorem corrupt_committee_exit_always_enabled (M : Market) (s : LedgerSt) (noteId asset amt : Nat)
    (terms : DepositTerms) (now : Nat)
    (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
    (hunspent : noteId ∉ s.spent)
    (hafter : M.resultDeadline + M.postWindow ≤ now) :
    (∃ t, CorruptStep M s (.settleDeposit noteId) t) ∨
    (∃ t, CorruptStep M s (.refundDeposit noteId) t) ∨
    (∃ s' t, CorruptStep M s (.markDead terms.batchId now false) s' ∧
      CorruptStep M s' (.refundDeposit noteId) t) := by
  cases hst : s.batches terms.batchId with
  | resolved pStar entries =>
    cases hlook : lookupEntry noteId entries with
    | some opened =>
      by_cases hcoll : (asset, amt) =
          worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell
      · exact Or.inl ⟨_, CorruptStep.settle s noteId asset amt pStar opened terms entries
          hnote hunspent hst hlook hcoll⟩
      · exact Or.inr (Or.inl ⟨_, CorruptStep.refund s noteId asset amt terms
          hnote hunspent (Or.inr (Or.inr ⟨pStar, entries, hst, hcoll⟩))⟩)
    | none =>
      exact Or.inr (Or.inl ⟨_, CorruptStep.refund s noteId asset amt terms
        hnote hunspent (Or.inr (Or.inl ⟨pStar, entries, hst, hlook⟩))⟩)
  | dead =>
    exact Or.inr (Or.inl ⟨_, CorruptStep.refund s noteId asset amt terms
      hnote hunspent (Or.inl hst)⟩)
  | openBatch =>
    have hdead : CorruptStep M s (.markDead terms.batchId now false)
        { s with batches := updBatch s.batches terms.batchId .dead } :=
      CorruptStep.markDead s terms.batchId now false (by rw [hst]; right; omega)
    have href : CorruptStep M { s with batches := updBatch s.batches terms.batchId .dead }
        (.refundDeposit noteId) _ :=
      CorruptStep.refund _ noteId asset amt terms hnote hunspent (Or.inl (by simp [updBatch]))
    exact Or.inr (Or.inr ⟨_, _, hdead, href⟩)
  | posting _ _ _ =>
    have hdead : CorruptStep M s (.markDead terms.batchId now false)
        { s with batches := updBatch s.batches terms.batchId .dead } :=
      CorruptStep.markDead s terms.batchId now false (by rw [hst]; right; exact hafter)
    have href : CorruptStep M { s with batches := updBatch s.batches terms.batchId .dead }
        (.refundDeposit noteId) _ :=
      CorruptStep.refund _ noteId asset amt terms hnote hunspent (Or.inl (by simp [updBatch]))
    exact Or.inr (Or.inr ⟨_, _, hdead, href⟩)

/-! ### Nobody is frozen: the exits of a deposit an arbitrary committee lists -/

/-- Inversion of a corrupt `settle`. -/
theorem corruptStep_settle_inv {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) {noteId : Nat} (hact : act = .settleDeposit noteId) :
    ∃ asset amt terms pStar entries opened,
      s.notes[noteId]? = some (.deposit asset amt terms) ∧
      noteId ∉ s.spent ∧
      s.batches terms.batchId = .resolved pStar entries ∧
      lookupEntry noteId entries = some opened ∧
      (asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell := by
  cases hstep with
  | settle n a v p o tm es hn hu hres hlook hcoll =>
    cases hact
    exact ⟨a, v, tm, p, es, o, hn, hu, hres, hlook, hcoll⟩
  | _ => cases hact

/-- Inversion of a corrupt `refund`, including the state it produces. -/
theorem corruptStep_refund_inv {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) {noteId : Nat} (hact : act = .refundDeposit noteId) :
    ∃ asset amt terms,
      s.notes[noteId]? = some (.deposit asset amt terms) ∧
      noteId ∉ s.spent ∧
      (s.batches terms.batchId = .dead ∨
        (∃ pStar entries, s.batches terms.batchId = .resolved pStar entries ∧
          lookupEntry noteId entries = none) ∨
        (∃ pStar entries, s.batches terms.batchId = .resolved pStar entries ∧
          (asset, amt) ≠
            worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell)) ∧
      t = { s with
        notes := s.notes ++ [.ordinary asset amt terms.payoutOwner],
        spent := noteId :: s.spent } := by
  cases hstep with
  | refund n a v tm hn hu hexit =>
    cases hact
    exact ⟨a, v, tm, hn, hu, hexit, rfl⟩
  | _ => cases hact

/-- Notes are append-only and a resolved batch stays resolved with the same price and list. -/
theorem corruptStep_stable {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) :
    (∀ (i : Nat) (n : PoolNote), s.notes[i]? = some n → t.notes[i]? = some n) ∧
    (∀ (b p : Nat) (es : List LiveEntry),
      s.batches b = .resolved p es → t.batches b = .resolved p es) := by
  have happ : ∀ (extra : List PoolNote) (i : Nat) (n : PoolNote), s.notes[i]? = some n →
      (s.notes ++ extra)[i]? = some n := by
    intro extra i n h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  cases hstep with
  | shield a v o => exact ⟨happ _, fun _ _ _ h => h⟩
  | deposit n d a v o tm hn hu hle hopen => exact ⟨happ _, fun _ _ _ h => h⟩
  | postResult b' p' c h' now hopen hbefore =>
    refine ⟨fun _ _ h => h, fun b p es h => ?_⟩
    by_cases hb : b = b'
    · subst hb; rw [hopen] at h; cases h
    · simpa [updBatch, hb] using h
  | resolve b' p' now es' hnotRes hbefore =>
    refine ⟨fun _ _ h => h, fun b p es h => ?_⟩
    by_cases hb : b = b'
    · subst hb
      rcases hnotRes with ho | ⟨_, _, _, hp⟩
      · rw [ho] at h; cases h
      · rw [hp] at h; cases h
    · simpa [updBatch, hb] using h
  | markDead b' now cs hguard =>
    refine ⟨fun _ _ h => h, fun b p es h => ?_⟩
    by_cases hb : b = b'
    · subst hb; rw [h] at hguard; exact False.elim hguard
    · simpa [updBatch, hb] using h
  | settle n a v p' o tm es' hn hu hres hlook hcoll => exact ⟨happ _, fun _ _ _ h => h⟩
  | refund n a v tm hn hu hexit => exact ⟨happ _, fun _ _ _ h => h⟩

/-- **The mismatched-collateral exit (`mismatched_deposit_cannot_settle_but_refunds`)**:
a deposit whose own `(asset, amt)` is not the worst-case collateral of its terms (so it never
passed `BIND`) sits in a batch an arbitrary committee resolved, listed or not. It cannot settle
(the collateral check fails), it can refund, and every refund of it appends exactly its own
`(asset, amt)` to its payout owner. Listing such a deposit therefore neither mints value nor
locks any. -/
theorem mismatched_deposit_cannot_settle_but_refunds (M : Market) (s : LedgerSt)
    (noteId asset amt : Nat) (terms : DepositTerms) (pStar : Nat) (entries : List LiveEntry)
    (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
    (hunspent : noteId ∉ s.spent)
    (hres : s.batches terms.batchId = .resolved pStar entries)
    (hmis : (asset, amt) ≠
      worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell) :
    (∀ t, ¬CorruptStep M s (.settleDeposit noteId) t) ∧
    (∃ t, CorruptStep M s (.refundDeposit noteId) t) ∧
    (∀ t, CorruptStep M s (.refundDeposit noteId) t →
      t.notes = s.notes ++ [.ordinary asset amt terms.payoutOwner] ∧
      t.spent = noteId :: s.spent ∧ t.vault = s.vault ∧ t.batches = s.batches) := by
  refine ⟨fun t hs => ?_, ?_, fun t hs => ?_⟩
  · obtain ⟨a, v, tm, _, _, _, hn, _, _, _, hc⟩ := corruptStep_settle_inv hs rfl
    rw [hnote] at hn
    cases hn
    exact hmis hc
  · exact ⟨_, CorruptStep.refund s noteId asset amt terms hnote hunspent
      (Or.inr (Or.inr ⟨pStar, entries, hres, hmis⟩))⟩
  · obtain ⟨a, v, tm, hn, _, _, ht⟩ := corruptStep_refund_inv hs rfl
    rw [hnote] at hn
    cases hn
    subst ht
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Honest runs are corrupt runs, and netting is exactly what buys solvency -/

/-- Entries whose listed values are fixpoints of the fill rule for the deposits they name: an
honest committee lists the fill itself. -/
def CanonicalEntries (s : LedgerSt) (pStar : Nat) (entries : List LiveEntry) : Prop :=
  ∀ e ∈ entries, ∀ asset amt terms, s.notes[e.noteId]? = some (.deposit asset amt terms) →
    totalOrderFill terms.limitLevel terms.quantity pStar e.fillX = e.fillX

/-- The side condition on a `resolveBatch` action that its entries are canonical. -/
def ResolveCanonical (s : LedgerSt) : LedgerAct → Prop
  | .resolveBatch _ pStar entries _ => CanonicalEntries s pStar entries
  | _ => True

/-- The side condition on a `resolveBatch` action that its entries are valid and netted. -/
def ResolveNetted (M : Market) (s : LedgerSt) : LedgerAct → Prop
  | .resolveBatch b pStar entries _ => ValidNettedEntries M s b pStar entries
  | _ => True

/-- State invariant: every listed value a deposit can settle against is a fixpoint of the rule. -/
def FillCanonical (s : LedgerSt) : Prop :=
  ∀ noteId asset amt terms pStar entries fillX,
    s.notes[noteId]? = some (.deposit asset amt terms) →
    s.batches terms.batchId = .resolved pStar entries →
    lookupEntry noteId entries = some fillX →
    totalOrderFill terms.limitLevel terms.quantity pStar fillX = fillX

theorem fillCanonical_init : FillCanonical initLedger := by
  intro noteId asset amt terms pStar entries fillX hn _ _
  simp [initLedger] at hn

theorem lookupEntry_some_mem {noteId fillX : Nat} : ∀ {entries : List LiveEntry},
    lookupEntry noteId entries = some fillX →
    ∃ e ∈ entries, e.noteId = noteId ∧ e.fillX = fillX
  | [], h => by simp [lookupEntry] at h
  | e :: rest, h => by
    simp only [lookupEntry] at h
    split at h
    · rename_i heq
      exact ⟨e, List.mem_cons_self .., heq, by simpa using h⟩
    · obtain ⟨e', he', h1, h2⟩ := lookupEntry_some_mem h
      exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

private theorem getElem?_append_some {l l' : List PoolNote} {i : Nat} {x : PoolNote}
    (h : (l ++ l')[i]? = some x) : l[i]? = some x ∨ x ∈ l' := by
  by_cases hi : i < l.length
  · left; rwa [List.getElem?_append_left hi] at h
  · right
    rw [List.getElem?_append_right (by omega)] at h
    exact List.mem_of_getElem? h

/-- An honest step from a fill-canonical state is a corrupt step to the same state. -/
theorem honest_step_is_corrupt {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : LedgerStep M s act t) (hfc : FillCanonical s) : CorruptStep M s act t := by
  cases hstep with
  | shield asset amount owner => exact CorruptStep.shield s asset amount owner
  | deposit noteId depositAmt asset amt owner terms hnote hunspent hle hopen =>
    exact CorruptStep.deposit s noteId depositAmt asset amt owner terms hnote hunspent hle hopen
  | postResult b pStar cnt h now hopen hbefore =>
    exact CorruptStep.postResult s b pStar cnt h now hopen hbefore
  | resolve b pStar now entries hnotRes hbefore hvalid =>
    exact CorruptStep.resolve s b pStar now entries hnotRes hbefore
  | markDead b now certifiedStop hguard => exact CorruptStep.markDead s b now certifiedStop hguard
  | settle noteId asset amt pStar fillX terms entries hnote hunspent hres hlook hcoll =>
    have hfix := hfc noteId asset amt terms pStar entries fillX hnote hres hlook
    have hc := CorruptStep.settle (M := M) s noteId asset amt pStar fillX terms entries
      hnote hunspent hres hlook hcoll
    rw [hfix] at hc
    exact hc
  | refund noteId asset amt terms hnote hunspent hexit =>
    exact CorruptStep.refund s noteId asset amt terms hnote hunspent hexit

/-- A corrupt step from a fill-canonical state whose resolve (if it is one) is valid and netted is
an honest step to the same state. -/
theorem corrupt_step_is_honest {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) (hfc : FillCanonical s) (hnet : ResolveNetted M s act) :
    LedgerStep M s act t := by
  cases hstep with
  | shield asset amount owner => exact LedgerStep.shield s asset amount owner
  | deposit noteId depositAmt asset amt owner terms hnote hunspent hle hopen =>
    exact LedgerStep.deposit s noteId depositAmt asset amt owner terms hnote hunspent hle hopen
  | postResult b pStar cnt h now hopen hbefore =>
    exact LedgerStep.postResult s b pStar cnt h now hopen hbefore
  | resolve b pStar now entries hnotRes hbefore =>
    exact LedgerStep.resolve s b pStar now entries hnotRes hbefore hnet
  | markDead b now certifiedStop hguard => exact LedgerStep.markDead s b now certifiedStop hguard
  | settle noteId asset amt pStar opened terms entries hnote hunspent hres hlook hcoll =>
    have hfix := hfc noteId asset amt terms pStar entries opened hnote hres hlook
    rw [hfix]
    exact LedgerStep.settle s noteId asset amt pStar opened terms entries
      hnote hunspent hres hlook hcoll
  | refund noteId asset amt terms hnote hunspent hexit =>
    exact LedgerStep.refund s noteId asset amt terms hnote hunspent hexit

/-- Fill-canonicity is preserved by every corrupt step whose resolve lists canonical entries. -/
theorem corruptStep_preserves_fillCanonical {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) (hfc : FillCanonical s) (hcan : ResolveCanonical s act) :
    FillCanonical t := by
  intro noteId asset amt terms pStar entries fillX hn hr hl
  cases hstep with
  | shield a v o =>
    rcases getElem?_append_some hn with hn' | hmem
    · exact hfc _ _ _ _ _ _ _ hn' hr hl
    · simp at hmem
  | deposit n d a v o tm hnote hu hle hopen =>
    rcases getElem?_append_some hn with hn' | hmem
    · exact hfc _ _ _ _ _ _ _ hn' hr hl
    · simp only [List.mem_cons, PoolNote.deposit.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hmem
      obtain ⟨_, _, rfl⟩ := hmem
      rw [hopen] at hr
      cases hr
  | postResult b p c h now hopen hbefore =>
    by_cases hb : terms.batchId = b
    · simp [updBatch, hb] at hr
    · exact hfc _ _ _ _ _ _ _ hn (by simpa [updBatch, hb] using hr) hl
  | resolve b p now es hnotRes hbefore =>
    by_cases hb : terms.batchId = b
    · have hr' : BatchStatus.resolved p es = .resolved pStar entries := by
        simpa [updBatch, hb] using hr
      cases hr'
      obtain ⟨e, he, hid, hfx⟩ := lookupEntry_some_mem hl
      have hfix := hcan e he asset amt terms (by rw [hid]; exact hn)
      rw [hfx] at hfix
      exact hfix
    · exact hfc _ _ _ _ _ _ _ hn (by simpa [updBatch, hb] using hr) hl
  | markDead b now cs hguard =>
    by_cases hb : terms.batchId = b
    · simp [updBatch, hb] at hr
    · exact hfc _ _ _ _ _ _ _ hn (by simpa [updBatch, hb] using hr) hl
  | settle n a v p o tm es hnote hu hres hlook hcoll =>
    rcases getElem?_append_some hn with hn' | hmem
    · exact hfc _ _ _ _ _ _ _ hn' hr hl
    · simp at hmem
  | refund n a v tm hnote hu hexit =>
    rcases getElem?_append_some hn with hn' | hmem
    · exact hfc _ _ _ _ _ _ _ hn' hr hl
    · simp at hmem

private def containsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || containsNat x ys

private theorem not_mem_of_containsNat_false {x : Nat} :
    ∀ {l : List Nat}, containsNat x l = false → x ∉ l
  | [], _ => fun h => by cases h
  | y :: ys, h => by
    simp only [containsNat, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact h.1 rfl
    · exact not_mem_of_containsNat_false h.2 hrest

/-- Executable check for `AllDistinct`. -/
def checkAllDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(containsNat x xs) && checkAllDistinct xs

theorem checkAllDistinct_ok : ∀ {l : List Nat}, checkAllDistinct l = true → AllDistinct l
  | [], _ => trivial
  | x :: xs, h => by
    simp only [checkAllDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨not_mem_of_containsNat_false h.1, checkAllDistinct_ok h.2⟩

/-- Executable check for `CanonicalEntries`. -/
def checkCanonicalEntries (s : LedgerSt) (pStar : Nat) (entries : List LiveEntry) : Bool :=
  entries.all fun e =>
    match s.notes[e.noteId]? with
    | some (.deposit _ _ terms) => decide (totalOrderFill terms.limitLevel terms.quantity pStar e.fillX = e.fillX)
    | _ => true

/-- Executable check for `ResolveCanonical`. -/
def checkResolveCanonical (s : LedgerSt) : LedgerAct → Bool
  | .resolveBatch _ pStar entries _ => checkCanonicalEntries s pStar entries
  | _ => true

theorem checkResolveCanonical_ok {s : LedgerSt} {act : LedgerAct}
    (h : checkResolveCanonical s act = true) :
    ResolveCanonical s act := by
  cases act with
  | resolveBatch b pStar entries now =>
    intro e he asset amt terms hnote
    simp only [checkResolveCanonical, checkCanonicalEntries, List.all_eq_true] at h
    have hEntry := h e he
    rw [hnote] at hEntry
    exact of_decide_eq_true hEntry
  | _ => trivial

/-- Executable check for `ValidNettedEntries`. -/
def checkValidNettedEntries (M : Market) (s : LedgerSt) (b pStar : Nat) (entries : List LiveEntry) : Bool :=
  checkAllDistinct (entries.map (·.noteId)) &&
  entries.all (fun e =>
    match s.notes[e.noteId]? with
    | some (.deposit asset amt terms) =>
      !(containsNat e.noteId s.spent) &&
      decide (terms.batchId = b) &&
      decide ((asset, amt) = worstCaseCollateral M terms.limitLevel terms.quantity terms.sideSell) &&
      decide (e.fillX ≤ terms.quantity) &&
      (!(decide (terms.sideSell = false)) || decide (e.fillX = 0 ∨ pStar ≤ terms.limitLevel))
    | _ => false) &&
  decide (entries.foldl (fun acc e =>
    match s.notes[e.noteId]? with
    | some (.deposit _ _ terms) => acc + signedDelta terms.quantity terms.sideSell e.fillX
    | _ => acc) (0 : Int) = 0)

/-- Executable check for `ResolveNetted`. -/
def checkResolveNetted (M : Market) (s : LedgerSt) : LedgerAct → Bool
  | .resolveBatch b pStar entries _ => checkValidNettedEntries M s b pStar entries
  | _ => true

theorem checkResolveNetted_ok {M : Market} {s : LedgerSt} {act : LedgerAct}
    (h : checkResolveNetted M s act = true) :
    ResolveNetted M s act := by
  cases act with
  | resolveBatch b pStar entries now =>
    simp only [checkResolveNetted, checkValidNettedEntries, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hdist, hall⟩, hfold⟩ := h
    refine ⟨checkAllDistinct_ok hdist, ?_, hfold⟩
    intro e he
    have hEntry := hall e he
    cases hn : s.notes[e.noteId]? with
    | none => simp [hn] at hEntry
    | some note =>
      cases note with
      | ordinary _ _ _ => simp [hn] at hEntry
      | deposit asset amt terms =>
        rw [hn] at hEntry
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at hEntry
        obtain ⟨⟨⟨⟨hunsp, hbid⟩, hcoll⟩, hle⟩, hbuy⟩ := hEntry
        refine ⟨asset, amt, terms, rfl, not_mem_of_containsNat_false hunsp, hbid, hcoll, hle, fun hs => ?_⟩
        rcases hbuy with hns | hok
        · exact False.elim (hns hs)
        · exact hok
  | _ => trivial

/-- Every honest `LedgerStep` satisfies `ResolveNetted`. -/
theorem ledgerStep_resolveNetted {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : LedgerStep M s act t) : ResolveNetted M s act := by
  cases hstep with
  | resolve _ _ _ _ _ _ hvalid => exact hvalid
  | _ => trivial

theorem corrupt_step_is_honest_of_check {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) (hfc : FillCanonical s)
    (hnet : checkResolveNetted M s act = true) :
    LedgerStep M s act t :=
  corrupt_step_is_honest hstep hfc (checkResolveNetted_ok hnet)

theorem corruptStep_preserves_fillCanonical_of_check {M : Market} {s t : LedgerSt} {act : LedgerAct}
    (hstep : CorruptStep M s act t) (hfc : FillCanonical s)
    (hcan : checkResolveCanonical s act = true) :
    FillCanonical t :=
  corruptStep_preserves_fillCanonical hstep hfc (checkResolveCanonical_ok hcan)

/-- Honest runs every resolve of which lists canonical entries. -/
inductive CanonicalRuns (M : Market) : LedgerSt → LedgerSt → Prop
  | refl (s : LedgerSt) : CanonicalRuns M s s
  | step {s t u : LedgerSt} (act : LedgerAct) :
      LedgerStep M s act t → ResolveCanonical s act → CanonicalRuns M t u → CanonicalRuns M s u

/-- Corrupt-ledger runs in which the committee happened to resolve every batch with canonical,
valid, netted entries. Nothing in the ledger forces this. -/
inductive NettedCorruptRuns (M : Market) : LedgerSt → LedgerSt → Prop
  | refl (s : LedgerSt) : NettedCorruptRuns M s s
  | step {s t u : LedgerSt} (act : LedgerAct) :
      CorruptStep M s act t → ResolveCanonical s act → ResolveNetted M s act →
      NettedCorruptRuns M t u → NettedCorruptRuns M s u

/-- **Honest executions are corrupt-ledger executions (`canonical_honest_run_is_corrupt_run`)**,
so `corrupt_committee_individual_trader_safe` covers every step of an honest run as well. -/
theorem canonical_honest_run_is_corrupt_run {M : Market} {s u : LedgerSt}
    (hrun : CanonicalRuns M s u) (hfc : FillCanonical s) : CorruptRuns M s u := by
  suffices aux : ∀ {v w : LedgerSt}, CanonicalRuns M v w → FillCanonical v → CorruptRuns M v w from
    aux hrun hfc
  intro v w run
  induction run with
  | refl s => intro _; exact CorruptRuns.refl s
  | step act hs hcan _ ih =>
    intro hv
    have hc := honest_step_is_corrupt hs hv
    exact CorruptRuns.step act hc (ih (corruptStep_preserves_fillCanonical hc hv hcan))

theorem netted_corrupt_run_is_honest_run {M : Market} {s u : LedgerSt}
    (hrun : NettedCorruptRuns M s u) (hfc : FillCanonical s) : LedgerRuns M s u := by
  suffices aux : ∀ {v w : LedgerSt}, NettedCorruptRuns M v w → FillCanonical v →
      LedgerRuns M v w from aux hrun hfc
  intro v w run
  induction run with
  | refl s => intro _; exact LedgerRuns.refl s
  | step act hs hcan hnet _ ih =>
    intro hv
    exact LedgerRuns.step act (corrupt_step_is_honest hs hv hnet)
      (ih (corruptStep_preserves_fillCanonical hs hv hcan))

/-- **Netting is what buys solvency (`netted_corrupt_run_conserves_value`)**: on the corrupt
ledger, exact multi-asset conservation holds along every run whose resolves are canonical and
netted. `witness_corrupt_committee_breaks_conservation` shows the netting cannot be dropped. -/
theorem netted_corrupt_run_conserves_value (M : Market) {s : LedgerSt}
    (hrun : NettedCorruptRuns M initLedger s) :
    ∀ a, totalExercisableClaims M s a = s.vault a :=
  settle_refund_conserves_value M (netted_corrupt_run_is_honest_run hrun fillCanonical_init)

/-! ## Section 6: Concrete Non-Vacuous Witnesses -/

/-- Concrete `K = 3` multi-good Walrasian equilibrium with `SingleGood`, `CompleteSet`,
`IntervalBasket`, and a `VenueFacility` (`R_s = 100`, `y* = 3`), proving `CertValid` and
`walrasian_certificate_sound` are non-vacuous. -/
def witnessOrders : List UnimodularOrder :=
  [ ⟨.intervalBasket 0 1, .buy, [⟨70, 5⟩]⟩,
    ⟨.singleGood 2, .buy, [⟨40, 2⟩]⟩,
    ⟨.singleGood 2, .sell, [⟨25, 1⟩]⟩,
    ⟨.completeSet, .buy, [⟨95, 2⟩]⟩,
    ⟨.singleGood 2, .buy, [⟨35, 2⟩]⟩ ]

def witnessPrices : Nat → Int
  | 0 => 35
  | 1 => 35
  | 2 => 30
  | _ => 0

def witnessCert : WalrasianCert where
  prices := witnessPrices
  alloc := [3, 2, 0, 0, 2]
  dualWitness := [0, 20, 0, 0, 10]
  venueSets := 3
  disposal := fun _ => 0

def witnessFacility : VenueFacility := ⟨100, 10⟩

theorem witness_walrasian_k3_equilibrium :
    CertValid 3 witnessOrders (fun _ => 0) (some witnessFacility) witnessCert := by
  refine
    { posK := by omega
      pricesNonNeg := fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ => decide
      compSlack := fun k hk hpos => by simp [witnessCert] at hpos
      facilityOk := by
        refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> intro _ <;> decide
      ordersOk := by
        refine ⟨by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide, trivial⟩
      marketClears := fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ => decide }

/-- Concrete `4 × 4` submatrix drawn from `{SingleGood, CompleteSet, IntervalBasket}` has `det = 1`. -/
def witnessTuBaskets : Fin 4 → BasketShape
  | ⟨0, _⟩ => .singleGood 0
  | ⟨1, _⟩ => .intervalBasket 0 1
  | ⟨2, _⟩ => .intervalBasket 1 2
  | ⟨3, _⟩ => .completeSet

theorem witness_interval_complete_set_4x4 :
    det (fun i j : Fin 4 => (witnessTuBaskets j).indicator 4 i.val) = 1 := by
  decide

/-- Concrete market and end-to-end `Shield → Deposit → Resolve → Settle` + `Dust Deposit → Dead → Refund`
trace proving `settle_refund_conserves_value` is non-vacuous across both assets! -/
def witnessMarket : Market where
  moneyAsset := 10
  goodsAsset := 20
  distinctAssets := by decide
  priceTable := fun l => (l + 1) * 10
  priceMono := fun l₁ l₂ h => Nat.mul_le_mul_right 10 (Nat.add_le_add_right h 1)
  lotAtoms := 5
  lotAtomsPos := by decide
  resultDeadline := 100
  postWindow := 20

theorem witness_settle_refund_run :
    ∃ s, LedgerRuns witnessMarket initLedger s ∧
      s.vault 10 = 121 ∧ s.vault 20 = 20 ∧
      totalExercisableClaims witnessMarket s 10 = 121 ∧
      totalExercisableClaims witnessMarket s 20 = 20 := by
  let s1 : LedgerSt := { initLedger with
    notes := [PoolNote.ordinary 10 120 1], vault := updVault initLedger.vault 10 120 }
  let s2 : LedgerSt := { s1 with
    notes := s1.notes ++ [PoolNote.ordinary 20 20 2], vault := updVault s1.vault 20 20 }
  let s3 : LedgerSt := { s2 with
    notes := s2.notes ++ [PoolNote.ordinary 10 1 9], vault := updVault s2.vault 10 1 }
  let tA : DepositTerms := ⟨1, 2, 4, false, 101, 1⟩
  let s4 : LedgerSt := { s3 with
    notes := s3.notes ++ [PoolNote.deposit 10 120 tA, PoolNote.ordinary 10 0 1], spent := [0] }
  let tB : DepositTerms := ⟨1, 1, 4, true, 102, 2⟩
  let s5 : LedgerSt := { s4 with
    notes := s4.notes ++ [PoolNote.deposit 20 20 tB, PoolNote.ordinary 20 0 2], spent := [1, 0] }
  let tDust : DepositTerms := ⟨2, 3, 200, false, 999, 9⟩
  let s6 : LedgerSt := { s5 with
    notes := s5.notes ++ [PoolNote.deposit 10 1 tDust, PoolNote.ordinary 10 0 9], spent := [2, 1, 0] }
  let entries1 : List LiveEntry := [⟨3, 4⟩, ⟨5, 0⟩]
  let s7 : LedgerSt := { s6 with batches := updBatch s6.batches 1 (.resolved 1 entries1) }
  let s8 : LedgerSt := { s7 with
    notes := s7.notes ++ [PoolNote.ordinary 10 40 1, PoolNote.ordinary 20 20 1], spent := [3, 2, 1, 0] }
  let s9 : LedgerSt := { s8 with
    notes := s8.notes ++ [PoolNote.ordinary 10 80 2, PoolNote.ordinary 20 0 2], spent := [5, 3, 2, 1, 0] }
  let s10 : LedgerSt := { s9 with batches := updBatch s9.batches 2 .dead }
  let s11 : LedgerSt := { s10 with
    notes := s10.notes ++ [PoolNote.ordinary 10 1 9], spent := [7, 5, 3, 2, 1, 0] }
  have hrun : LedgerRuns witnessMarket initLedger s11 := by
    refine LedgerRuns.step _ (LedgerStep.shield initLedger 10 120 1) ?_
    refine LedgerRuns.step _ (LedgerStep.shield s1 20 20 2) ?_
    refine LedgerRuns.step _ (LedgerStep.shield s2 10 1 9) ?_
    refine LedgerRuns.step _ (LedgerStep.deposit s3 0 120 10 120 1 tA rfl (by decide) (by decide) rfl) ?_
    refine LedgerRuns.step _ (LedgerStep.deposit s4 1 20 20 20 2 tB rfl (by decide) (by decide) rfl) ?_
    refine LedgerRuns.step _ (LedgerStep.deposit s5 2 1 10 1 9 tDust rfl (by decide) (by decide) rfl) ?_
    refine LedgerRuns.step _ (LedgerStep.resolve s6 1 1 50 entries1 (Or.inl rfl) (by decide) ?_) ?_
    · refine ⟨by simp [entries1, AllDistinct], ?_, by decide⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨10, 120, tA, rfl, by decide, rfl, by decide, by decide, fun _ => Or.inr (by decide)⟩
      · rcases List.mem_cons.mp he' with rfl | hnil
        · exact ⟨20, 20, tB, rfl, by decide, rfl, by decide, by decide, fun h => by cases h⟩
        · cases hnil
    refine LedgerRuns.step _ (LedgerStep.settle s7 3 10 120 1 4 tA entries1 rfl (by decide) (by simp [s7, updBatch, tA]) (by decide) (by decide)) ?_
    refine LedgerRuns.step _ (LedgerStep.settle s8 5 20 20 1 0 tB entries1 (by simp [s8, s7, s6, s5, s4, s3, s2, s1]) (by decide) (by simp [s8, s7, updBatch, tB]) (by decide) (by decide)) ?_
    refine LedgerRuns.step _ (LedgerStep.markDead s9 2 120 false (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, initLedger, updBatch, witnessMarket])) ?_
    refine LedgerRuns.step _ (LedgerStep.refund s10 7 10 1 tDust (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]) (by decide) (Or.inl (by simp [s10, updBatch, tDust]))) ?_
    exact LedgerRuns.refl s11
  have hcons := settle_refund_conserves_value witnessMarket hrun
  exact ⟨s11, hrun, rfl, rfl, hcons 10, hcons 20⟩

/-- A single buyer, no seller, and a committee that resolves the batch at a price below the bid:
the buyer settles for lots the vault never received. Claims in the goods asset then exceed the
vault, so conservation (`settle_refund_conserves_value`) needs the honest netting hypothesis;
the buyer's own limit is still respected (`corrupt_committee_individual_trader_safe`). -/
theorem witness_corrupt_committee_breaks_conservation :
    ∃ s, CorruptRuns witnessMarket initLedger s ∧
      s.vault 20 = 0 ∧ totalExercisableClaims witnessMarket s 20 = 20 ∧
      s.vault 10 = 120 ∧ totalExercisableClaims witnessMarket s 10 = 80 := by
  let s1 : LedgerSt := { initLedger with
    notes := [PoolNote.ordinary 10 120 1], vault := updVault initLedger.vault 10 120 }
  let tA : DepositTerms := ⟨1, 2, 4, false, 101, 1⟩
  let s2 : LedgerSt := { s1 with
    notes := s1.notes ++ [PoolNote.deposit 10 120 tA, PoolNote.ordinary 10 0 1], spent := [0] }
  let entries1 : List LiveEntry := [⟨1, 4⟩]
  let s3 : LedgerSt := { s2 with batches := updBatch s2.batches 1 (.resolved 0 entries1) }
  let s4 : LedgerSt := { s3 with
    notes := s3.notes ++ [PoolNote.ordinary 10 80 1, PoolNote.ordinary 20 20 1], spent := [1, 0] }
  have hrun : CorruptRuns witnessMarket initLedger s4 := by
    refine CorruptRuns.step _ (CorruptStep.shield initLedger 10 120 1) ?_
    refine CorruptRuns.step _
      (CorruptStep.deposit s1 0 120 10 120 1 tA rfl (by decide) (by decide) rfl) ?_
    refine CorruptRuns.step _ (CorruptStep.resolve s2 1 0 50 entries1 (Or.inl rfl) (by decide)) ?_
    refine CorruptRuns.step _ (CorruptStep.settle s3 1 10 120 0 4 tA entries1 rfl (by decide)
      (by simp [s3, updBatch, tA]) (by decide) (by decide)) ?_
    exact CorruptRuns.refl s4
  exact ⟨s4, hrun, rfl, by decide, rfl, by decide⟩

/-- Terms claiming a 200-lot bid at level 3 (worst-case collateral 8,000) behind a 1-atom note. -/
def witnessDustTerms : DepositTerms := ⟨2, 3, 200, false, 999, 9⟩

/-- A 1-atom deposit that never passed `BIND` is listed by the committee in a resolved batch.
In the reached state it cannot settle; it refunds for exactly its own single atom, and the money
vault and the claims on it agree before and after. -/
theorem witness_corrupt_listed_dust_refunds_exactly :
    ∃ s t, CorruptRuns witnessMarket initLedger s ∧
      s.notes[1]? = some (.deposit 10 1 witnessDustTerms) ∧
      s.batches 2 = .resolved 0 [⟨1, 200⟩] ∧
      (∀ t', ¬CorruptStep witnessMarket s (.settleDeposit 1) t') ∧
      CorruptStep witnessMarket s (.refundDeposit 1) t ∧
      t.notes = s.notes ++ [.ordinary 10 1 9] ∧
      s.vault 10 = 1 ∧ totalExercisableClaims witnessMarket s 10 = 1 ∧
      t.vault 10 = 1 ∧ totalExercisableClaims witnessMarket t 10 = 1 := by
  let s1 : LedgerSt := { initLedger with
    notes := [PoolNote.ordinary 10 1 9], vault := updVault initLedger.vault 10 1 }
  let s2 : LedgerSt := { s1 with
    notes := s1.notes ++ [PoolNote.deposit 10 1 witnessDustTerms, PoolNote.ordinary 10 0 9],
    spent := [0] }
  let entries2 : List LiveEntry := [⟨1, 200⟩]
  let s3 : LedgerSt := { s2 with batches := updBatch s2.batches 2 (.resolved 0 entries2) }
  let s4 : LedgerSt := { s3 with
    notes := s3.notes ++ [PoolNote.ordinary 10 1 9], spent := [1, 0] }
  have hrun : CorruptRuns witnessMarket initLedger s3 := by
    refine CorruptRuns.step _ (CorruptStep.shield initLedger 10 1 9) ?_
    refine CorruptRuns.step _
      (CorruptStep.deposit s1 0 1 10 1 9 witnessDustTerms rfl (by decide) (by decide) rfl) ?_
    refine CorruptRuns.step _ (CorruptStep.resolve s2 2 0 50 entries2 (Or.inl rfl) (by decide)) ?_
    exact CorruptRuns.refl s3
  have hres : s3.batches witnessDustTerms.batchId = .resolved 0 entries2 := by
    simp [s3, updBatch, witnessDustTerms]
  have hmis : (10, 1) ≠ worstCaseCollateral witnessMarket witnessDustTerms.limitLevel
      witnessDustTerms.quantity witnessDustTerms.sideSell := by decide
  have hexits := mismatched_deposit_cannot_settle_but_refunds witnessMarket s3 1 10 1
    witnessDustTerms 0 entries2 rfl (by decide) hres hmis
  have href : CorruptStep witnessMarket s3 (.refundDeposit 1) s4 :=
    CorruptStep.refund s3 1 10 1 witnessDustTerms rfl (by decide)
      (Or.inr (Or.inr ⟨0, entries2, hres, hmis⟩))
  exact ⟨s3, s4, hrun, rfl, by simp [s3, updBatch, entries2], hexits.1, href, rfl,
    rfl, by decide, rfl, by decide⟩

/-- A mixed buy/sell multi-tier book over `IntervalBasket`, `SingleGood` and `CompleteSet` with
sellers in the buy-back reading (`alloc` is the retained quantity, the seller's `totalLots` is
added to supply). The same book, prices, allocation and dual witnesses are pinned in the Rust
solver test `mixed_buy_sell_multitier_interval_book_pins_seller_buy_back_semantics`. -/
def mixedOrders : List UnimodularOrder :=
  [ ⟨.intervalBasket 0 1, .buy, [⟨50, 2⟩, ⟨30, 3⟩]⟩,
    ⟨.intervalBasket 0 1, .sell, [⟨40, 2⟩, ⟨20, 2⟩]⟩,
    ⟨.singleGood 0, .buy, [⟨25, 1⟩]⟩,
    ⟨.singleGood 1, .sell, [⟨5, 3⟩]⟩,
    ⟨.intervalBasket 1 2, .buy, [⟨35, 2⟩]⟩,
    ⟨.singleGood 2, .sell, [⟨12, 2⟩, ⟨8, 1⟩]⟩,
    ⟨.completeSet, .buy, [⟨44, 1⟩]⟩ ]

def mixedPrices : Nat → Int
  | 0 => 27
  | 1 => 5
  | 2 => 12
  | _ => 0

def mixedCert : WalrasianCert where
  prices := mixedPrices
  alloc := [2, 2, 0, 1, 2, 1, 0]
  dualWitness := [36, 16, 0, 0, 36, 0, 0]
  venueSets := 0
  disposal := fun _ => 0

theorem witness_mixed_buy_sell_multitier_equilibrium :
    CertValid 3 mixedOrders (fun _ => 0) none mixedCert := by
  refine
    { posK := by omega
      pricesNonNeg := fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ => decide
      compSlack := fun k hk hpos => by simp [mixedCert] at hpos
      facilityOk := rfl
      ordersOk := by
        refine ⟨by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide, trivial⟩
      marketClears := fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ => decide }

/-- Effective supply of the mixed book is the sellers' lots, `(4, 7, 3)`; aggregate allocation
(buyers' fills plus sellers' retained lots) meets it exactly; welfare and the dual potential
`<p, S> + ∑ f_o` are both `267`. -/
theorem witness_mixed_book_supply_and_welfare :
    effectiveSupply 3 mixedOrders (fun _ => 0) 0 0 = 4 ∧
    effectiveSupply 3 mixedOrders (fun _ => 0) 0 1 = 7 ∧
    effectiveSupply 3 mixedOrders (fun _ => 0) 0 2 = 3 ∧
    aggAlloc 3 mixedOrders mixedCert.alloc 0 = 4 ∧
    aggAlloc 3 mixedOrders mixedCert.alloc 1 = 7 ∧
    aggAlloc 3 mixedOrders mixedCert.alloc 2 = 3 ∧
    totalPrimalWelfare mixedOrders mixedCert.alloc = 267 ∧
    sumGoods 3 (fun k => mixedCert.prices k * effectiveSupply 3 mixedOrders (fun _ => 0) 0 k) = 179 ∧
    totalIndirectUtility 3 mixedCert.prices mixedOrders = 88 := by
  decide

/-! ### The mixed book is at its canonical least-prefix prices -/

/-- Node `3` by the unfilled complete-set buyer, node `2` by the seller of good `2` retaining an
indifferent lot, node `1` by the seller of good `1` retaining an indifferent lot. -/
def mixedLeastPrefixWitness : List TightArc :=
  [.orderExpand 6, .orderRelease 5, .orderRelease 3]

theorem witness_mixed_least_prefix_witness_ok :
    LeastPrefixWitnessOk 3 mixedOrders none mixedCert
      mixedLeastPrefixWitness := by
  decide

theorem witness_mixed_orders_concave : ∀ o ∈ mixedOrders, ConcaveTiers o.tiers := by
  intro o ho
  simp only [mixedOrders, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ConcaveTiers]

/-- The prices `(27, 5, 12)` have prefix sums `(0, 27, 32, 44)`, each at most the
corresponding prefix sum of every valid certificate for the mixed book. -/
theorem witness_mixed_prices_least_prefix {cert' : WalrasianCert}
    (h' : CertValid 3 mixedOrders (fun _ => 0) none cert') :
    27 ≤ sumGoods 1 cert'.prices ∧ 32 ≤ sumGoods 2 cert'.prices ∧
      44 ≤ sumGoods 3 cert'.prices :=
  have hmin := least_prefix_witness_sound witness_mixed_buy_sell_multitier_equilibrium witness_mixed_least_prefix_witness_ok h'
  ⟨hmin 1 (by decide), hmin 2 (by decide), hmin 3 (by decide)⟩

/-- The check rejects a witness that leaves a node unreached, and one whose arc is not tight
(order `0` already holds everything it accepts at its basket price). -/
theorem witness_mixed_bad_witnesses_rejected :
    ¬ LeastPrefixWitnessOk 3 mixedOrders none mixedCert
        [.orderExpand 6, .orderRelease 5] ∧
    ¬ LeastPrefixWitnessOk 3 mixedOrders none mixedCert
        [.orderExpand 0, .orderExpand 6, .orderRelease 5, .orderRelease 3] := by
  decide

/-- A second equilibrium of the same book: the price of good `0` raised from `27` to `35`, same
allocation. Equilibrium prices are not unique here, so being least is a real property. -/
def mixedAltCert : WalrasianCert where
  prices := fun k => if k = 0 then 35 else mixedPrices k
  alloc := [2, 2, 0, 1, 2, 1, 0]
  dualWitness := [20, 0, 0, 0, 36, 0, 0]
  venueSets := 0
  disposal := fun _ => 0

theorem witness_mixed_alt_equilibrium :
    CertValid 3 mixedOrders (fun _ => 0) none mixedAltCert := by
  refine
    { posK := by omega
      pricesNonNeg := fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ => decide
      compSlack := fun k hk hpos => by simp [mixedAltCert] at hpos
      facilityOk := rfl
      ordersOk := by
        refine ⟨by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide,
                by decide, by decide, by decide, by decide, trivial⟩
      marketClears := fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ => decide }

/-- No witness of any shape passes the check at the higher equilibrium: it would force
`35 ≤ 27` on the first prefix sum. -/
theorem witness_mixed_alt_has_no_least_prefix_witness (witness : List TightArc) :
    ¬ LeastPrefixWitnessOk 3 mixedOrders none mixedAltCert witness := by
  intro hw
  have hmin := least_prefix_witness_sound witness_mixed_alt_equilibrium hw
    witness_mixed_buy_sell_multitier_equilibrium 1 (by decide)
  revert hmin
  decide

/-! ## Section 7: Standard Axiom Gate (`0 sorry`, `0 custom axioms`, `0 native_decide`) -/

#assert_std_axioms
  fenchel_young_le
  fenchel_young_tight
  basketPrice_eq_prefix_diff
  venue_maximizes_profit
  walrasian_certificate_sound
  walrasian_welfare_optimal
  network_incidence_det_tu
  interval_complete_set_tu
  ann_bo_not_tu
  payout_accounting_identity
  cs2_squatter_cannot_block_honest_holder
  settle_refund_conserves_value
  cs1_no_refund_or_settle_minting
  cs3_no_dead_batch_lockup
  witness_walrasian_k3_equilibrium
  witness_interval_complete_set_4x4
  witness_settle_refund_run
  totalOrderFill_le
  totalOrderFill_pos_imp
  totalOrderFill_lt_imp
  totalOrderFill_idem
  totalOrderFill_surplus_optimal
  payout_individually_rational
  corrupt_committee_individual_trader_safe
  corrupt_committee_exit_always_enabled
  mismatched_deposit_cannot_settle_but_refunds
  canonical_honest_run_is_corrupt_run
  netted_corrupt_run_is_honest_run
  netted_corrupt_run_conserves_value
  witness_corrupt_committee_breaks_conservation
  witness_corrupt_listed_dust_refunds_exactly
  witness_mixed_buy_sell_multitier_equilibrium
  witness_mixed_book_supply_and_welfare
  equilibrium_exchange
  tight_demand_interval
  least_prefix_witness_sound
  witness_mixed_least_prefix_witness_ok
  witness_mixed_prices_least_prefix
  witness_mixed_bad_witnesses_rejected
  witness_mixed_alt_equilibrium
  witness_mixed_alt_has_no_least_prefix_witness
  checkVenueCert_ok
  venue_maximizes_profit_of_check
  checkOrdersCert_ok
  ordersCertOk_individual_opt_of_check
  ordersCertOk_welfare_sum_of_check
  checkBindAdmissible_ok
  cs2_squatter_cannot_block_honest_holder_of_check
  checkSpentInBounds_ok
  ledgerRuns_spentInBounds
  ledgerStep_conserves_of_run
  checkAllDistinct_ok
  checkResolveCanonical_ok
  checkResolveNetted_ok
  ledgerStep_resolveNetted
  corrupt_step_is_honest_of_check
  corruptStep_preserves_fillCanonical_of_check

end PanZk.Bushel.UnimodularClearing
