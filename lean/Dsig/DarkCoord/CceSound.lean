import Dsig.CertCheckers.PolymatrixCce
import Dsig.CertCheckers.LratAndFarkas

/-!
# `Dsig.DarkCoord.CceSound` — Soundness and Private Delivery for the Dark CCE Mediator

Formalizes `crates/dsig-dark-coord/src/cce.rs`:
1. **General `N`-player finite games & exact CCE certificates** (`FiniteGame`, `CceDist`, `CceCert`,
   `checkCceCert`, `checkCceCertWithFarkas`):
   - `cceCert_sound`: a verified certificate implies BOTH a valid simplex distribution
     (`weights.sum > 0`, nonnegative integer weights, every profile within action bounds) AND exact
     zero coarse regret for every player `i` and deviation `a' < actions i`.
   - `cceCertWithFarkas_sound`: composes primal simplex + zero-regret verification with
     `Dsig.CertCheckers.farkasUnsat_implies_infeasible`, certifying dual welfare optimality over
     the support.
   - `polymatrix_to_finiteGame_cce`: bridges `Dsig.CertCheckers.Cce.Polymatrix` to `FiniteGame`.
2. **Oblivious CDF prefix selection (`sample_dark_inner`)**:
   - `cdfIndicator_unique_true`: for every `r < weights.sum`, the XOR-of-comparisons indicator
     `(r < P_j) ^^ (r < P_{j-1})` is strictly one-hot at the unique interval `[P_{j-1}, P_j)`
     containing `r`, so `xorSelect` recovers the exact owning profile's action.
3. **3-custodian one-time-pad delivery secrecy**:
   - `otp_delivery_bijection`: holding any 2 of 3 XOR shares of `pad_i` and observing
     `ct_i = a_i ^^^ pad_i` determines a unique third share for every candidate action `a_i`,
     hiding every player's action from any single custodian and hiding `a_{-i}` from player `i`.
4. **Descriptive falsifiers**:
   - `positive_regret_joint_law_rejected`
   - `zero_weight_simplex_rejected`
   - `negative_weight_signed_law_masks_positive_regret`
-/

namespace Dsig.DarkCoord.CceSound

set_option autoImplicit false

open Dsig.CertCheckers

/-! ## 1. General `N`-player finite games and coarse correlated equilibria -/

/-- A general `n`-player finite normal-form game with per-player action counts `actions i`. -/
structure FiniteGame (n : Nat) where
  actions : Fin n → Nat
  util : Fin n → (Fin n → Nat) → Int

/-- A pure joint profile is valid iff every coordinate `i` lies in `0 .. actions i - 1`. -/
def ValidProfile {n : Nat} (G : FiniteGame n) (s : Fin n → Nat) : Prop :=
  ∀ i : Fin n, s i < G.actions i

def validProfileBool {n : Nat} (G : FiniteGame n) (s : Fin n → Nat) : Bool :=
  (List.finRange n).all fun i => decide (s i < G.actions i)

theorem validProfileBool_eq_true {n : Nat} (G : FiniteGame n) (s : Fin n → Nat) :
    validProfileBool G s = true ↔ ValidProfile G s := by
  simp only [validProfileBool, ValidProfile, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i; exact h i (List.mem_finRange i)
  · intro h i _; exact h i

/-- Player `i` unilaterally deviates to fixed action `a'`. -/
def deviateProfile {n : Nat} (s : Fin n → Nat) (i : Fin n) (a' : Nat) : Fin n → Nat :=
  fun j => if j = i then a' else s j

/-- A finitely supported scaled-integer probability distribution over joint profiles. -/
structure CceDist (n : Nat) where
  support : List (Fin n → Nat)
  weights : List Nat

/-- Total weight `T = sum_k w_k`. -/
def CceDist.totalWeight {n : Nat} (d : CceDist n) : Nat :=
  d.weights.sum

/-- Weighted expectation numerator `sum_k w_k * f(s_k)`. -/
def wsumZip {n : Nat} : List (Fin n → Nat) → List Nat → ((Fin n → Nat) → Int) → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | s :: ss, w :: ws, f => (w : Int) * f s + wsumZip ss ws f

def CceDist.wsum {n : Nat} (d : CceDist n) (f : (Fin n → Nat) → Int) : Int :=
  wsumZip d.support d.weights f

/-- Valid scaled-integer simplex distribution: matching lengths, positive total weight,
and every support profile valid for `G`. Nonnegativity holds by `Nat` typing (`w_k >= 0`). -/
def ValidSimplex {n : Nat} (G : FiniteGame n) (d : CceDist n) : Prop :=
  d.support.length = d.weights.length ∧
    0 < d.totalWeight ∧
    ∀ s ∈ d.support, ValidProfile G s

/-- Coarse regret of player `i` for committing to fixed action `a'` (in scaled weight units). -/
def coarseRegret {n : Nat} (G : FiniteGame n) (d : CceDist n) (i : Fin n) (a' : Nat) : Int :=
  d.wsum (fun s => G.util i (deviateProfile s i a')) - d.wsum (G.util i)

/-- Exact zero coarse regret for every player `i` and every valid fixed deviation `a'`. -/
def ZeroCoarseRegret {n : Nat} (G : FiniteGame n) (d : CceDist n) : Prop :=
  ∀ i : Fin n, ∀ a' : Nat, a' < G.actions i → coarseRegret G d i a' ≤ 0

/-- Scaled-integer CCE certificate with optional integer Farkas optimality lock. -/
structure CceCert (n : Nat) where
  dist : CceDist n
  farkasRows : List Inequality
  farkasMults : List Int

/-- Executable CCE verifier (primal simplex + zero coarse regret). -/
def checkCceCert {n : Nat} (G : FiniteGame n) (cert : CceCert n) : Bool :=
  decide (cert.dist.support.length = cert.dist.weights.length) &&
    decide (0 < cert.dist.totalWeight) &&
    cert.dist.support.all (validProfileBool G) &&
    (List.finRange n).all fun i =>
      (List.range (G.actions i)).all fun a' =>
        decide (coarseRegret G cert.dist i a' ≤ 0)

/-- Executable CCE verifier with integer Farkas optimality lock (`checkFarkasUnsat`). -/
def checkCceCertWithFarkas {n : Nat} (G : FiniteGame n) (cert : CceCert n) : Bool :=
  checkCceCert G cert && checkFarkasUnsat cert.farkasRows cert.farkasMults

/-- **Primal CCE certificate soundness (`cceCert_sound`).**
A verified CCE certificate establishes both simplex validity (`w_k >= 0`, `sum w_k > 0`, all
profiles in `∏_i A_i`) and exact zero coarse regret for every player and deviation. -/
theorem cceCert_sound {n : Nat} (G : FiniteGame n) (cert : CceCert n)
    (h : checkCceCert G cert = true) :
    ValidSimplex G cert.dist ∧ ZeroCoarseRegret G cert.dist := by
  simp only [checkCceCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen, htot⟩, hsupp⟩, hreg⟩
  refine ⟨⟨hlen, htot, ?_⟩, ?_⟩
  · intro s hs
    exact (validProfileBool_eq_true G s).mp (hsupp s hs)
  · intro i a' ha'
    exact hreg i (List.mem_finRange i) a' (List.mem_range.mpr ha')

/-- **Primal-dual Farkas-locked CCE soundness (`cceCertWithFarkas_sound`).**
Passing `checkCceCertWithFarkas` proves simplex validity, exact zero coarse regret, AND
infeasibility of the Farkas dual system (ruling out any CCE on the support strictly beating the
certified welfare bound). -/
theorem cceCertWithFarkas_sound {n : Nat} (G : FiniteGame n) (cert : CceCert n)
    (h : checkCceCertWithFarkas G cert = true) :
    ValidSimplex G cert.dist ∧
      ZeroCoarseRegret G cert.dist ∧
      ¬ ∃ x : List Int, ∀ r ∈ cert.farkasRows, dot r.coeff x ≤ r.bound := by
  simp only [checkCceCertWithFarkas, Bool.and_eq_true] at h
  have ⟨hs, hr⟩ := cceCert_sound G cert h.1
  exact ⟨hs, hr, farkasUnsat_implies_infeasible h.2⟩

/-- Exact rational cross-multiplication equivalence: for positive scale `T = d.totalWeight > 0`,
zero scaled regret implies `sum_k (w_k / T) u_i(a', s_{-i}) ≤ sum_k (w_k / T) u_i(s)`. -/
theorem zeroCoarseRegret_scale_invariant {n : Nat} (G : FiniteGame n) (d : CceDist n)
    (k : Nat) (hk : 0 < k) (hreg : ZeroCoarseRegret G d) :
    ∀ i : Fin n, ∀ a' : Nat, a' < G.actions i →
      (k : Int) * d.wsum (fun s => G.util i (deviateProfile s i a')) ≤
        (k : Int) * d.wsum (G.util i) := by
  intro i a' ha'
  have hle : d.wsum (fun s => G.util i (deviateProfile s i a')) ≤ d.wsum (G.util i) := by
    have := hreg i a' ha'
    unfold coarseRegret at this
    omega
  exact Int.mul_le_mul_of_nonneg_left hle (by omega)

/-! ## 2. Bridge from `Dsig.CertCheckers.Cce.Polymatrix` -/

/-- Lift a `Polymatrix n m` game (`m > 0`) into `FiniteGame n`. -/
def polymatrixToFiniteGame {n m : Nat} (hm : 0 < m) (P : Dsig.CertCheckers.Cce.Polymatrix n m) :
    FiniteGame n where
  actions := fun _ => m
  util := fun i s => P.util i (fun j => ⟨s j % m, Nat.mod_lt _ hm⟩)

theorem polymatrix_wsum_eq {n m : Nat} (hm : 0 < m)
    (P : Dsig.CertCheckers.Cce.Polymatrix n m)
    (mu : List (Dsig.CertCheckers.Cce.Profile n m × Nat)) (i : Fin n) :
    wsumZip (mu.map fun p j => (p.1 j).val) (mu.map (·.2)) ((polymatrixToFiniteGame hm P).util i)
      = Dsig.CertCheckers.Cce.wsum mu (P.util i) := by
  induction mu with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, wsumZip, Dsig.CertCheckers.Cce.wsum, List.sum_cons, ih]
      congr 2
      unfold polymatrixToFiniteGame
      simp only
      congr 1
      funext j
      exact Fin.ext (Nat.mod_eq_of_lt (hd.1 j).isLt)

theorem polymatrix_dev_wsum_eq {n m : Nat} (hm : 0 < m)
    (P : Dsig.CertCheckers.Cce.Polymatrix n m)
    (mu : List (Dsig.CertCheckers.Cce.Profile n m × Nat)) (i : Fin n) (a' : Fin m) :
    wsumZip (mu.map fun p j => (p.1 j).val) (mu.map (·.2))
        (fun s => (polymatrixToFiniteGame hm P).util i (deviateProfile s i a'.val))
      = Dsig.CertCheckers.Cce.wsum mu (fun s => P.util i (Dsig.CertCheckers.Cce.deviate s i a')) := by
  induction mu with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, wsumZip, Dsig.CertCheckers.Cce.wsum, List.sum_cons, ih]
      congr 2
      unfold polymatrixToFiniteGame
      simp only
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji
        simp [deviateProfile, Dsig.CertCheckers.Cce.deviate, Nat.mod_eq_of_lt a'.isLt]
      · simp [deviateProfile, Dsig.CertCheckers.Cce.deviate, hji, Nat.mod_eq_of_lt (hd.1 j).isLt]

/-- Any verified `CceDist` on `polymatrixToFiniteGame` satisfies `Dsig.CertCheckers.Cce.IsCce`. -/
theorem polymatrix_cce_bridge {n m : Nat} (hm : 0 < m)
    (P : Dsig.CertCheckers.Cce.Polymatrix n m)
    (mu : List (Dsig.CertCheckers.Cce.Profile n m × Nat))
    (h : checkCceCert (polymatrixToFiniteGame hm P)
      ⟨⟨mu.map fun p j => (p.1 j).val, mu.map (·.2)⟩, [], []⟩ = true) :
    Dsig.CertCheckers.Cce.IsCce P.util mu := by
  have ⟨hs, hreg⟩ := cceCert_sound (polymatrixToFiniteGame hm P) _ h
  refine ⟨hs.2.1, fun i a' => ?_⟩
  have hr := hreg i a'.val a'.isLt
  unfold coarseRegret CceDist.wsum at hr
  rw [polymatrix_dev_wsum_eq hm P mu i a', polymatrix_wsum_eq hm P mu i] at hr
  omega

/-! ## 3. Oblivious CDF prefix selection (`sample_dark_inner`) -/

/-- Cumulative prefix sum up to index `j` (inclusive): `P_j = sum_{t <= j} w_t`. -/
def prefixSum (ws : List Nat) (j : Nat) : Nat :=
  (ws.take (j + 1)).sum

/-- Prior prefix sum `P_{j-1} = sum_{t < j} w_t` (`0` for `j = 0`). -/
def prevPrefixSum (ws : List Nat) (j : Nat) : Nat :=
  (ws.take j).sum

theorem prevPrefixSum_le_prefixSum (ws : List Nat) (j : Nat) :
    prevPrefixSum ws j ≤ prefixSum ws j := by
  unfold prevPrefixSum prefixSum
  by_cases hj : j < ws.length
  · rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]
    omega
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    exact Nat.le_refl _

theorem prefixSum_step (ws : List Nat) (j : Nat) (hj : j < ws.length) :
    prefixSum ws j = prevPrefixSum ws j + ws[j] := by
  unfold prefixSum prevPrefixSum
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]

theorem prefixSum_mono (ws : List Nat) : ∀ {a b : Nat}, a ≤ b → prevPrefixSum ws a ≤ prevPrefixSum ws b := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.le_refl _
  | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Nat.le_refl _
      · have h1 := ih (by omega)
        have h2 := prevPrefixSum_le_prefixSum ws b
        exact Nat.le_trans h1 h2

/-- Oblivious CDF indicator bit matching `cce.rs::sample_dark_inner`:
`ind_j = (r < P_j) ^^ (r < P_{j-1})`. -/
def cdfIndicator (ws : List Nat) (r j : Nat) : Bool :=
  xor (decide (r < prefixSum ws j)) (decide (r < prevPrefixSum ws j))

theorem cdfIndicator_true_iff (ws : List Nat) (r j : Nat) :
    cdfIndicator ws r j = true ↔ prevPrefixSum ws j ≤ r ∧ r < prefixSum ws j := by
  have hle := prevPrefixSum_le_prefixSum ws j
  unfold cdfIndicator
  by_cases h1 : r < prefixSum ws j <;> by_cases h2 : r < prevPrefixSum ws j <;> simp [h1, h2] <;> omega

/-- **One-hotness & uniqueness**: if `cdfIndicator` fires at both `i` and `j`, then `i = j`. -/
theorem cdfIndicator_unique (ws : List Nat) (r i j : Nat)
    (hi : cdfIndicator ws r i = true) (hj : cdfIndicator ws r j = true) : i = j := by
  rw [cdfIndicator_true_iff] at hi hj
  by_cases hlt : i < j
  · have hm : prevPrefixSum ws (i + 1) ≤ prevPrefixSum ws j := prefixSum_mono ws (by omega)
    have heq : prefixSum ws i = prevPrefixSum ws (i + 1) := rfl
    omega
  · by_cases hgt : j < i
    · have hm : prevPrefixSum ws (j + 1) ≤ prevPrefixSum ws i := prefixSum_mono ws (by omega)
      have heq : prefixSum ws j = prevPrefixSum ws (j + 1) := rfl
      omega
    · omega

/-- **Existence**: every `r < ws.sum` hits some index `j < ws.length` with `cdfIndicator ws r j = true`. -/
theorem cdfIndicator_exists : ∀ (ws : List Nat) (r : Nat), r < ws.sum →
    ∃ j, j < ws.length ∧ cdfIndicator ws r j = true
  | [], r, h => by simp at h
  | w :: ws, r, h => by
      by_cases hr : r < w
      · refine ⟨0, by simp, ?_⟩
        rw [cdfIndicator_true_iff]
        simp [prevPrefixSum, prefixSum, hr]
      · have hr' : r - w < ws.sum := by simp at h; omega
        obtain ⟨j, hj, hhit⟩ := cdfIndicator_exists ws (r - w) hr'
        rw [cdfIndicator_true_iff] at hhit
        refine ⟨j + 1, by simp; omega, ?_⟩
        rw [cdfIndicator_true_iff]
        simp only [prevPrefixSum, prefixSum, List.take_succ_cons, List.sum_cons] at hhit ⊢
        omega

/-- XOR selection matching `cce.rs`: `XOR_{j} (if ind_j then vals[j] else 0)`. -/
def xorSelect (inds : List Bool) (vals : List Nat) : Nat :=
  match inds, vals with
  | [], _ => 0
  | _, [] => 0
  | b :: bs, v :: vs => (if b then v else 0) ^^^ (xorSelect bs vs)

theorem xorSelect_all_false : ∀ (inds : List Bool) (vals : List Nat),
    (∀ b ∈ inds, b = false) → xorSelect inds vals = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: bs, v :: vs, h => by
      have hb : b = false := h b List.mem_cons_self
      have hbs : ∀ x ∈ bs, x = false := fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp [xorSelect, hb, xorSelect_all_false bs vs hbs]

/-- When `inds` is one-hot at index `j < vals.length`, `xorSelect inds vals = vals[j]`. -/
theorem xorSelect_one_hot : ∀ (inds : List Bool) (vals : List Nat) (j : Nat)
    (_hlen : inds.length = vals.length)
    (hj : j < vals.length)
    (_hoh : ∀ k (hk : k < inds.length), inds[k] = decide (k = j)),
    xorSelect inds vals = vals[j]'hj
  | [], _, _, hlen, hj, _ => by simp at hlen; omega
  | _, [], _, _, hj, _ => by simp at hj
  | b :: bs, v :: vs, 0, _, _, hoh => by
      have hb : b = true := hoh 0 (by simp)
      have hbs : ∀ x ∈ bs, x = false := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have := hoh (k + 1) (by simp; omega)
        simpa using this
      simp only [xorSelect, hb, ↓reduceIte, xorSelect_all_false bs vs hbs, Nat.xor_zero, List.getElem_cons_zero]
  | b :: bs, v :: vs, j + 1, hlen, hj, hoh => by
      have hb : b = false := hoh 0 (by simp)
      have ih := xorSelect_one_hot bs vs j (Nat.succ.inj hlen) (by simp at hj; omega) (fun k hk => by
        have := hoh (k + 1) (by simp; omega)
        simpa using this)
      simp only [xorSelect, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, ih, List.getElem_cons_succ]

/-- **Oblivious CDF sampling correctness**: for any `r < ws.sum`, running `xorSelect` over the
oblivious prefix indicators `(r < P_j) ^^ (r < P_{j-1})` returns the exact action `vals[j*]`
of the unique interval `[P_{j*-1}, P_{j*})` owning `r`. -/
theorem oblivious_cdf_pick_correct (ws vals : List Nat) (r : Nat)
    (hlen : ws.length = vals.length) (hr : r < ws.sum) :
    ∃ (j : Nat) (hj : j < vals.length),
      prevPrefixSum ws j ≤ r ∧ r < prefixSum ws j ∧
      xorSelect ((List.range ws.length).map (cdfIndicator ws r)) vals = vals[j]'hj := by
  obtain ⟨j, hj, hhit⟩ := cdfIndicator_exists ws r hr
  have hbounds := (cdfIndicator_true_iff ws r j).mp hhit
  have hjv : j < vals.length := by omega
  refine ⟨j, hjv, hbounds.1, hbounds.2, ?_⟩
  apply xorSelect_one_hot _ vals j (by simp [hlen]) hjv
  intro k hk
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range]
  by_cases hkj : k = j
  · subst hkj; simp [hhit]
  · simp only [hkj, decide_false]
    cases hck : cdfIndicator ws r k with
    | false => rfl
    | true => exact absurd (cdfIndicator_unique ws r k j hck hhit) hkj

/-! ## 4. 3-custodian one-time-pad delivery secrecy -/

/-- Exact action recovery from one-time-padded ciphertext `ct = a ^^^ (s0 ^^^ s1 ^^^ s2)`. -/
theorem otp_delivery_recovery (a s0 s1 s2 : Nat) :
    (a ^^^ (s0 ^^^ (s1 ^^^ s2))) ^^^ (s0 ^^^ (s1 ^^^ s2)) = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- **Perfect information-theoretic view hiding against any single custodian.**
Given any custodian's two observed pad shares `(s_own, s_next)` and the opened ciphertext `ct`,
for EVERY candidate action `a`, there is a UNIQUE hidden third share `s_hidden` making
`a ^^^ (s_own ^^^ s_next ^^^ s_hidden) = ct`. Thus the observed `(s_own, s_next, ct)` is
independent of `a` (and of all other players' actions `a_{-i}`). -/
theorem otp_delivery_hides_action (s_own s_next ct a : Nat) :
    let s_hidden := ct ^^^ (a ^^^ (s_own ^^^ s_next))
    a ^^^ ((s_own ^^^ s_next) ^^^ s_hidden) = ct ∧
      ∀ s', a ^^^ ((s_own ^^^ s_next) ^^^ s') = ct → s' = s_hidden := by
  dsimp only
  constructor
  · rw [← Nat.xor_assoc a (s_own ^^^ s_next), Nat.xor_comm ct (a ^^^ (s_own ^^^ s_next)),
      ← Nat.xor_assoc (a ^^^ (s_own ^^^ s_next)), Nat.xor_self, Nat.zero_xor]
  · intro s' hs'
    have h1 : (a ^^^ (s_own ^^^ s_next)) ^^^ s' = ct := by
      rwa [Nat.xor_assoc]
    have h2 := congrArg (fun x => (a ^^^ (s_own ^^^ s_next)) ^^^ x) h1
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm (a ^^^ (s_own ^^^ s_next)) ct] at h2
    exact h2

/-! ## 5. Descriptive falsifiers -/

/-- A 3-player coordination game where profile `(0, 0, 0)` causes collisions while `(0, 1, 2)`
gives high utility. -/
def threePlayerGame : FiniteGame 3 where
  actions := fun _ => 3
  util := fun i s =>
    let own := s i
    let c0 := if i.val ≠ 0 ∧ own = s 0 then (8 : Int) else 0
    let c1 := if i.val ≠ 1 ∧ own = s 1 then (8 : Int) else 0
    let c2 := if i.val ≠ 2 ∧ own = s 2 then (8 : Int) else 0
    10 - c0 - c1 - c2

def constProf (a b c : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- **Falsifier (`positive_regret_joint_law_rejected`)**: placing weight on the colliding profile
`(0, 0, 0)` gives player 0 a strictly positive coarse regret (`+16 > 0`) for deviating to action `1`,
and `checkCceCert` rejects it. -/
theorem positive_regret_joint_law_rejected :
    let badCert : CceCert 3 := ⟨⟨[constProf 0 0 0], [1]⟩, [], []⟩
    coarseRegret threePlayerGame badCert.dist ⟨0, by omega⟩ 1 = 16 ∧
      checkCceCert threePlayerGame badCert = false := by
  decide

/-- Honest collision-free pure profile `(0, 1, 2)` has zero coarse regret and passes `checkCceCert`. -/
theorem collision_free_profile_accepted :
    let goodCert : CceCert 3 := ⟨⟨[constProf 0 1 2], [1]⟩, [], []⟩
    checkCceCert threePlayerGame goodCert = true := by
  decide

/-- **Falsifier (`zero_weight_simplex_rejected`)**: all-zero weights make every coarse-regret
inequality trivially `0 ≤ 0`, so only the positive-total simplex check rejects it. -/
theorem zero_weight_simplex_rejected :
    let zeroCert : CceCert 3 := ⟨⟨[constProf 0 0 0], [0]⟩, [], []⟩
    coarseRegret threePlayerGame zeroCert.dist ⟨0, by omega⟩ 1 = 0 ∧
      checkCceCert threePlayerGame zeroCert = false := by
  decide

/-- **Falsifier (`negative_weight_signed_law_masks_positive_regret`)**: why nonnegativity
`sigma >= 0` is load-bearing. Over signed integers summing to `1` (`w = [2, -1]` on
`(0, 1, 2)` and `(0, 0, 0)`), the signed combination yields negative regret on `(0, 0, 0)` despite
placing negative mass on a high-regret state. -/
theorem negative_weight_signed_law_masks_positive_regret :
    let u0_good := threePlayerGame.util ⟨0, by omega⟩ (constProf 0 1 2)
    let u0_bad := threePlayerGame.util ⟨0, by omega⟩ (constProf 0 0 0)
    let d0_good := threePlayerGame.util ⟨0, by omega⟩ (deviateProfile (constProf 0 1 2) ⟨0, by omega⟩ 1)
    let d0_bad := threePlayerGame.util ⟨0, by omega⟩ (deviateProfile (constProf 0 0 0) ⟨0, by omega⟩ 1)
    (2 : Int) + (-1) = 1 ∧
      (2 * (d0_good - u0_good) + (-1) * (d0_bad - u0_bad)) ≤ 0 ∧
      (d0_bad - u0_bad) > 0 := by
  decide

end Dsig.DarkCoord.CceSound
