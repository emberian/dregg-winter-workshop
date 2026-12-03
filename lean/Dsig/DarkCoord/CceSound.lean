import Dsig.CertCheckers.PolymatrixCce
import Dsig.CertCheckers.LratAndFarkas
import Dsig.Tactics.AxiomAudit

/-!
# `Dsig.DarkCoord.CceSound` — Soundness and Private Delivery for the Dark CCE Mediator

Formalizes `crates/dsig-dark-coord/src/cce.rs`:
1. **General `N`-player finite games & exact CCE certificates** (`FiniteGame`, `CceDist`, `CceCert`,
   `buildCceLp`, `checkCceCert`, `checkCceCertWithFarkas`):
   - `cceCert_sound`: a verified certificate implies BOTH a valid simplex distribution
     (`weights.sum > 0`, nonnegative integer weights, every profile within action bounds) AND exact
     zero coarse regret for every player `i` and deviation `a' < actions i`.
   - `cceCertWithFarkas_sound`: requires `cert.farkasRows = buildCceLp G cert.welfareCutNum cert.welfareCutDen`
     over the **full action profile space** `allProfiles G = ∏_i Fin (G.actions i)` (no
     prover-chosen support restriction, rejecting arbitrary unbound rows like `[0·x ≤ -1]`),
     composes primal simplex + zero-regret verification with `farkasUnsat_implies_infeasible_rat`,
     and proves that EVERY valid CCE distribution `d'` on `G` (arbitrary support!) has expected
     social welfare strictly below `cert.welfareCutNum / cert.welfareCutDen`.
   - `polymatrix_cce_bridge`: bridges `Dsig.CertCheckers.Cce.Polymatrix` to `FiniteGame`.
2. **Oblivious CDF prefix selection (`sample_dark_inner`)**:
   - `cdfIndicator_unique_true`: for every `r < weights.sum`, the XOR-of-comparisons indicator
     `(r < P_j) ^^ (r < P_{j-1})` is strictly one-hot at the unique interval `[P_{j-1}, P_j)`
     containing `r`, so `xorSelect` recovers the exact owning profile's action.
3. **3-custodian one-time-pad delivery secrecy**:
   - `otp_delivery_hides_action`: holding any 2 of 3 XOR shares of `pad_i` and observing
     `ct_i = a_i ^^^ pad_i` determines a unique third share for every candidate action `a_i`,
     hiding every player's action from any single custodian and hiding `a_{-i}` from player `i`.
4. **Descriptive falsifiers**:
   - `positive_regret_joint_law_rejected`
   - `zero_weight_simplex_rejected`
   - `negative_weight_signed_law_masks_positive_regret`
   - `forged_arbitrary_farkas_row_rejected`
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

/-- Joint social welfare `W(s) = ∑_i u_i(s)` of pure joint profile `s`. -/
def jointWelfare {n : Nat} (G : FiniteGame n) (s : Fin n → Nat) : Int :=
  ((List.finRange n).map fun i => G.util i s).sum

/-- Coordinate basis row of length `m` with `val` at index `k` and `0` elsewhere. -/
def unitRow (m k : Nat) (val : Int) : List Int :=
  (List.range m).map fun j => if j = k then val else 0

/-- Decidable equality on pure action profiles `Fin n → Nat`. -/
def profileEqBool {n : Nat} (s t : Fin n → Nat) : Bool :=
  (List.finRange n).all fun i => decide (s i = t i)

theorem profileEqBool_eq_true {n : Nat} (s t : Fin n → Nat) :
    profileEqBool s t = true ↔ s = t := by
  simp only [profileEqBool, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h; funext i; exact h i (List.mem_finRange i)
  · intro h i _; rw [h]

/-- Enumerate every pure action profile in `∏_{i : Fin k} Fin (bounds i)`. -/
def enumProfilesAux : ∀ (k : Nat), (Fin k → Nat) → List (Fin k → Nat)
  | 0, _ => [fun i => i.elim0]
  | k + 1, bounds =>
      (List.range (bounds ⟨0, Nat.zero_lt_succ k⟩)).flatMap fun a0 =>
        (enumProfilesAux k (fun i => bounds i.succ)).map fun tail =>
          Fin.cases a0 tail

/-- Complete list of all valid pure action profiles of `G` (`∏_i Fin (G.actions i)`). -/
def allProfiles {n : Nat} (G : FiniteGame n) : List (Fin n → Nat) :=
  enumProfilesAux n G.actions

private theorem enumProfilesAux_complete : ∀ (k : Nat) (bounds : Fin k → Nat) (s : Fin k → Nat),
    (∀ i : Fin k, s i < bounds i) → s ∈ enumProfilesAux k bounds
  | 0, _, s, _ => by
      simp only [enumProfilesAux, List.mem_singleton]
      funext i; exact i.elim0
  | k + 1, bounds, s, hs => by
      simp only [enumProfilesAux, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨s ⟨0, Nat.zero_lt_succ k⟩, hs ⟨0, Nat.zero_lt_succ k⟩, fun i => s i.succ, ?_, ?_⟩
      · exact enumProfilesAux_complete k (fun i => bounds i.succ) (fun i => s i.succ) (fun i => hs i.succ)
      · funext i
        refine Fin.cases rfl (fun _ => rfl) i

private theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_inj f hf h.2⟩
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      exact h.1 (hf y x heq ▸ hy)

private theorem nodup_flatMap_range {α : Type} (f : Nat → List α)
    (hnd : ∀ a, (f a).Nodup)
    (hdisj : ∀ a b x, x ∈ f a → x ∈ f b → a = b) :
    ∀ (xs : List Nat), xs.Nodup → (xs.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
      rw [List.nodup_cons] at h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hnd a, nodup_flatMap_range f hnd hdisj xs h.2, ?_⟩
      intro x hxa y hy hxy
      subst hxy
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      have hab : a = b := hdisj a b x hxa hxb
      subst hab
      exact h.1 hb

private theorem enumProfilesAux_nodup : ∀ (k : Nat) (bounds : Fin k → Nat),
    (enumProfilesAux k bounds).Nodup
  | 0, _ => by simp [enumProfilesAux]
  | k + 1, bounds => by
      unfold enumProfilesAux
      apply nodup_flatMap_range _ _ _ _ List.nodup_range
      · intro a0
        apply nodup_map_inj (fun tail => Fin.cases (motive := fun _ => Nat) a0 tail) _
          (enumProfilesAux_nodup k (fun i => bounds i.succ))
        intro t1 t2 hEq
        funext i
        have := congrFun hEq i.succ
        simpa using this
      · intro a b s hsa hsb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hsa
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp hsb
        have := congrFun hEq ⟨0, Nat.zero_lt_succ k⟩
        simpa using this.symm

theorem allProfiles_complete {n : Nat} (G : FiniteGame n) (s : Fin n → Nat) (hs : ValidProfile G s) :
    s ∈ allProfiles G :=
  enumProfilesAux_complete n G.actions s hs

theorem allProfiles_nodup {n : Nat} (G : FiniteGame n) : (allProfiles G).Nodup :=
  enumProfilesAux_nodup n G.actions

/-- Aggregate weights of a `CceDist` onto a profile `p`. -/
def aggWeightZip {n : Nat} : List (Fin n → Nat) → List Nat → (Fin n → Nat) → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | s :: ss, w :: ws, p => (if profileEqBool s p then w else 0) + aggWeightZip ss ws p

/-- Exact game-bound integer Farkas inequality system over the **full action profile space**
`allProfiles G = ∏_i Fin (G.actions i)` for rational welfare cutoff `cutNum / cutDen` (`cutDen > 0`):
1. Simplex equality `∑_p x_p ≤ 1` and `-∑_p x_p ≤ -1`;
2. Box bounds `x_p ≤ 1` and `-x_p ≤ 0` for each `p ∈ allProfiles G`;
3. Coarse-regret rows `∑_p (u_i(a', p_{-i}) - u_i(p)) x_p ≤ 0` for all `i, a'`;
4. Welfare cutoff row `∑_p (-cutDen * W(p)) x_p ≤ -cutNum` (refuting welfare `≥ cutNum / cutDen`). -/
def buildCceLp {n : Nat} (G : FiniteGame n) (cutNum : Int) (cutDen : Nat) :
    List Inequality :=
  let ps := allProfiles G
  let m := ps.length
  let simplexRows : List Inequality :=
    [⟨List.replicate m 1, 1⟩, ⟨List.replicate m (-1), -1⟩]
  let boxRows : List Inequality :=
    (List.range m).flatMap fun k => [⟨unitRow m k 1, 1⟩, ⟨unitRow m k (-1), 0⟩]
  let regretRows : List Inequality :=
    (List.finRange n).flatMap fun i =>
      (List.range (G.actions i)).map fun a' =>
        ⟨ps.map fun s => G.util i (deviateProfile s i a') - G.util i s, 0⟩
  let welfareRow : Inequality :=
    ⟨ps.map fun s => -(cutDen : Int) * jointWelfare G s, -cutNum⟩
  simplexRows ++ boxRows ++ regretRows ++ [welfareRow]

/-- Scaled-integer CCE certificate with optional full-game integer Farkas optimality lock. -/
structure CceCert (n : Nat) where
  dist : CceDist n
  welfareCutNum : Int := 0
  welfareCutDen : Nat := 1
  farkasRows : List Inequality := []
  farkasMults : List Int := []

/-- Executable CCE verifier (primal simplex + zero coarse regret). -/
def checkCceCert {n : Nat} (G : FiniteGame n) (cert : CceCert n) : Bool :=
  decide (cert.dist.support.length = cert.dist.weights.length) &&
    decide (0 < cert.dist.totalWeight) &&
    cert.dist.support.all (validProfileBool G) &&
    (List.finRange n).all fun i =>
      (List.range (G.actions i)).all fun a' =>
        decide (coarseRegret G cert.dist i a' ≤ 0)

/-- Executable CCE verifier with full-game integer Farkas optimality lock: binds `cert.farkasRows`
directly to `buildCceLp G cert.welfareCutNum cert.welfareCutDen` (quantified over EVERY action
profile in `∏_i Fin (G.actions i)`) before checking `checkFarkasUnsat`, rejecting both arbitrary
unbound rows such as `[0·x ≤ -1]` and prover-chosen support restrictions. -/
def checkCceCertWithFarkas {n : Nat} (G : FiniteGame n) (cert : CceCert n) : Bool :=
  checkCceCert G cert &&
    decide (0 < cert.welfareCutDen) &&
    (cert.farkasRows == buildCceLp G cert.welfareCutNum cert.welfareCutDen) &&
    checkFarkasUnsat cert.farkasRows cert.farkasMults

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

private theorem dot_map_eq_wsumZip {n : Nat} :
    ∀ (ss : List (Fin n → Nat)) (ws : List Nat) (f : (Fin n → Nat) → Int),
      dot (ss.map f) (ws.map Int.ofNat) = wsumZip ss ws f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | s :: ss, w :: ws, f => by
      simp only [List.map_cons, dot, wsumZip, dot_map_eq_wsumZip ss ws f]
      rw [Int.mul_comm]
      rfl

private theorem wsumZip_sub {n : Nat} :
    ∀ (ss : List (Fin n → Nat)) (ws : List Nat) (f g : (Fin n → Nat) → Int),
      wsumZip ss ws (fun s => f s - g s) = wsumZip ss ws f - wsumZip ss ws g
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | s :: ss, w :: ws, f, g => by
      simp only [wsumZip, wsumZip_sub ss ws f g]
      rw [Int.mul_sub]
      omega

private theorem wsumZip_scale {n : Nat} (c : Int) :
    ∀ (ss : List (Fin n → Nat)) (ws : List Nat) (f : (Fin n → Nat) → Int),
      wsumZip ss ws (fun s => c * f s) = c * wsumZip ss ws f
  | [], _, _ => by simp [wsumZip]
  | _ :: _, [], _ => by simp [wsumZip]
  | s :: ss, w :: ws, f => by
      simp only [wsumZip, wsumZip_scale c ss ws f, Int.mul_add]
      ac_rfl

private theorem dot_replicate_const (c : Int) :
    ∀ (ws : List Nat),
      dot (List.replicate ws.length c) (ws.map Int.ofNat) = c * (ws.sum : Int)
  | [] => by simp [dot]
  | w :: ws => by
      simp only [List.length_cons, List.replicate_succ, List.map_cons, dot,
        dot_replicate_const c ws, List.sum_cons, Int.natCast_add, Int.mul_add]
      rfl

private theorem dot_range'_ite (start : Nat) (val : Int) (k : Nat) :
    ∀ (ws : List Nat),
      dot ((List.range' start ws.length).map fun j => if j = k then val else 0) (ws.map Int.ofNat)
        = if h : start ≤ k ∧ k < start + ws.length then val * (ws[k - start]'(by omega) : Int) else 0
  | [] => by
      simp only [List.length_nil, List.range'_zero, List.map_nil, dot]
      split
      · omega
      · rfl
  | w :: ws => by
      simp only [List.length_cons, List.range'_succ, List.map_cons, dot]
      rw [dot_range'_ite (start + 1) val k ws]
      by_cases hEq : start = k
      · subst hEq
        have h1 : ¬ (start + 1 ≤ start ∧ start < start + 1 + ws.length) := by omega
        have h2 : start ≤ start ∧ start < start + (ws.length + 1) := by omega
        simp [h1, h2]
      · by_cases hIn : start + 1 ≤ k ∧ k < start + 1 + ws.length
        · have hIn' : start ≤ k ∧ k < start + (ws.length + 1) := by omega
          have hidx : k - start = (k - (start + 1)) + 1 := by omega
          simp only [hEq, ↓reduceIte, Int.zero_mul, Int.zero_add]
          rw [dite_eq_left hIn, dite_eq_left hIn']
          have hget : (w :: ws)[k - start]'(by simp; omega) = ws[k - (start + 1)]'(by omega) := by
            simp [hidx]
          rw [hget]
        · have hOut : ¬ (start ≤ k ∧ k < start + (ws.length + 1)) := by omega
          simp [hEq, hIn, hOut]

private theorem getElem_le_sum : ∀ (ws : List Nat) (k : Nat) (hk : k < ws.length), ws[k] ≤ ws.sum
  | [], _, hk => by cases hk
  | w :: _, 0, _ => by simp
  | _ :: ws, k + 1, hk => by
      have ih := getElem_le_sum ws k (by simp at hk; omega)
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

private theorem dotRat_div (as : List Int) (ws : List Nat) (T : Rat) :
    dotRat as (ws.map fun (w : Nat) => (w : Rat) / T) = (dot as (ws.map Int.ofNat) : Rat) / T := by
  induction as generalizing ws with
  | nil => cases ws <;> simp [dotRat, dot, Rat.div_def, Rat.zero_mul]
  | cons a as ih =>
    cases ws with
    | nil => simp [dotRat, dot, Rat.div_def, Rat.zero_mul]
    | cons w ws =>
      simp only [List.map_cons, dotRat, dot, ih, Rat.intCast_add, Rat.intCast_mul]
      have hw : ((Int.ofNat w : Int) : Rat) = (w : Rat) := rfl
      rw [hw, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_assoc]

private theorem rat_div_le_of_mul_le (a b : Int) (T : Nat) (hT : 0 < T)
    (hle : a ≤ b * (T : Int)) : (a : Rat) / (T : Rat) ≤ (b : Rat) := by
  have hTpos : (0 : Rat) < (T : Rat) := by exact_mod_cast hT
  have hleR : (a : Rat) ≤ (b : Rat) * (T : Rat) := by exact_mod_cast hle
  have hinv : (0 : Rat) ≤ (T : Rat)⁻¹ := by
    have : (0 : Rat) < (T : Rat)⁻¹ := Rat.inv_pos.mpr hTpos
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hleR hinv
  have hTne : (T : Rat) ≠ 0 := by grind
  rw [Rat.div_def]
  have hcancel : (b : Rat) * (T : Rat) * (T : Rat)⁻¹ = (b : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hTne, Rat.mul_one]
  rwa [hcancel] at hmul

private theorem wsumZip_zero {n : Nat} (f : (Fin n → Nat) → Int) :
    ∀ (ps : List (Fin n → Nat)), wsumZip ps (ps.map fun _ => 0) f = 0
  | [] => rfl
  | p :: ps => by simp [wsumZip, wsumZip_zero f ps]

private theorem wsumZip_add_weights {n : Nat} (a b : (Fin n → Nat) → Nat) (f : (Fin n → Nat) → Int) :
    ∀ (ps : List (Fin n → Nat)),
      wsumZip ps (ps.map fun p => a p + b p) f
        = wsumZip ps (ps.map a) f + wsumZip ps (ps.map b) f
  | [] => rfl
  | p :: ps => by
      simp only [List.map_cons, wsumZip, wsumZip_add_weights a b f ps, Int.natCast_add, Int.add_mul]
      omega

private theorem wsumZip_indicator_not_mem {n : Nat} (s : Fin n → Nat) (w : Nat) (f : (Fin n → Nat) → Int) :
    ∀ (ps : List (Fin n → Nat)), s ∉ ps →
      wsumZip ps (ps.map fun p => if profileEqBool s p then w else 0) f = 0
  | [], _ => rfl
  | p :: ps, hnot => by
      have hne : s ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
      have hbf : profileEqBool s p = false := by
        cases hb : profileEqBool s p
        · rfl
        · exact absurd ((profileEqBool_eq_true s p).mp hb) hne
      simp only [List.map_cons, wsumZip, hbf, Bool.false_eq_true, ↓reduceIte,
        Int.natCast_zero, Int.zero_mul, Int.zero_add]
      exact wsumZip_indicator_not_mem s w f ps (fun hm => hnot (List.mem_cons_of_mem p hm))

private theorem wsumZip_indicator {n : Nat} (s : Fin n → Nat) (w : Nat) (f : (Fin n → Nat) → Int) :
    ∀ (ps : List (Fin n → Nat)), ps.Nodup → s ∈ ps →
      wsumZip ps (ps.map fun p => if profileEqBool s p then w else 0) f = (w : Int) * f s
  | [], _, hmem => by simp at hmem
  | p :: ps, hnd, hmem => by
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hbt : profileEqBool s s = true := (profileEqBool_eq_true s s).mpr rfl
        simp only [List.map_cons, wsumZip, hbt, ↓reduceIte]
        rw [wsumZip_indicator_not_mem s w f ps hnd.1, Int.add_zero]
      · have hne : s ≠ p := fun h => hnd.1 (h ▸ htail)
        have hbf : profileEqBool s p = false := by
          cases hb : profileEqBool s p
          · rfl
          · exact absurd ((profileEqBool_eq_true s p).mp hb) hne
        simp only [List.map_cons, wsumZip, hbf, Bool.false_eq_true, ↓reduceIte,
          Int.natCast_zero, Int.zero_mul, Int.zero_add]
        exact wsumZip_indicator s w f ps hnd.2 htail

private theorem wsumZip_aggWeightZip {n : Nat} (ps : List (Fin n → Nat)) (hnd : ps.Nodup)
    (f : (Fin n → Nat) → Int) :
    ∀ (ss : List (Fin n → Nat)) (ws : List Nat),
      ss.length = ws.length → (∀ s ∈ ss, s ∈ ps) →
      wsumZip ps (ps.map (aggWeightZip ss ws)) f = wsumZip ss ws f
  | [], [], _, _ => by
      show wsumZip ps (ps.map fun _ => 0) f = 0
      exact wsumZip_zero f ps
  | _ :: _, [], hl, _ => by simp at hl
  | [], _ :: _, hl, _ => by simp at hl
  | s :: ss, w :: ws, hl, hmem => by
      have hsplit : wsumZip ps (ps.map (aggWeightZip (s :: ss) (w :: ws))) f
          = wsumZip ps (ps.map fun p => if profileEqBool s p then w else 0) f
            + wsumZip ps (ps.map (aggWeightZip ss ws)) f :=
        wsumZip_add_weights (fun p => if profileEqBool s p then w else 0) (aggWeightZip ss ws) f ps
      rw [hsplit, wsumZip_indicator s w f ps hnd (hmem s List.mem_cons_self),
        wsumZip_aggWeightZip ps hnd f ss ws (by simp at hl; omega) (fun x hx => hmem x (List.mem_cons_of_mem s hx))]
      rfl

private theorem wsumZip_const_one {n : Nat} :
    ∀ (ss : List (Fin n → Nat)) (ws : List Nat), ss.length = ws.length →
      wsumZip ss ws (fun _ => 1) = (ws.sum : Int)
  | [], [], _ => rfl
  | _ :: _, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl
  | s :: ss, w :: ws, hl => by
      simp only [wsumZip, Int.mul_one, List.sum_cons, Int.natCast_add,
        wsumZip_const_one ss ws (by simp at hl; omega)]

/-- **Primal-dual full-game Farkas-locked CCE soundness (`cceCertWithFarkas_sound`).**
Passing `checkCceCertWithFarkas` proves:
1. Primal simplex validity and exact zero coarse regret of `cert.dist`;
2. `cert.farkasRows = buildCceLp G cert.welfareCutNum cert.welfareCutDen` (binding the
   Farkas certificate directly to the full action profile space `allProfiles G = ∏_i A_i`);
3. Rational infeasibility of `buildCceLp G cert.welfareCutNum cert.welfareCutDen`; and
4. **Global dual welfare optimality**: EVERY valid CCE distribution `d'` on `G` (over ANY valid
   support in `∏_i A_i`, with NO support restriction!) has expected social welfare strictly below
   `cert.welfareCutNum / cert.welfareCutDen`. -/
theorem cceCertWithFarkas_sound {n : Nat} (G : FiniteGame n) (cert : CceCert n)
    (h : checkCceCertWithFarkas G cert = true) :
    ValidSimplex G cert.dist ∧
      ZeroCoarseRegret G cert.dist ∧
      0 < cert.welfareCutDen ∧
      cert.farkasRows = buildCceLp G cert.welfareCutNum cert.welfareCutDen ∧
      (¬ ∃ x : List Rat, ∀ r ∈ buildCceLp G cert.welfareCutNum cert.welfareCutDen,
          dotRat r.coeff x ≤ r.bound) ∧
      (∀ d' : CceDist n,
          ValidSimplex G d' → ZeroCoarseRegret G d' →
          (cert.welfareCutDen : Int) * d'.wsum (jointWelfare G) <
            cert.welfareCutNum * (d'.totalWeight : Int)) := by
  simp only [checkCceCertWithFarkas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hcert, hden⟩, hrows⟩, hfarkas⟩ := h
  have ⟨hs, hr⟩ := cceCert_sound G cert hcert
  rw [hrows] at hfarkas
  have hinfeas := farkasUnsat_implies_infeasible_rat hfarkas
  refine ⟨hs, hr, hden, hrows, hinfeas, ?_⟩
  intro d' hsimp' hreg'
  refine Decidable.byContradiction fun hnotlt => ?_
  have hge : cert.welfareCutNum * (d'.totalWeight : Int) ≤
      (cert.welfareCutDen : Int) * d'.wsum (jointWelfare G) := by omega
  let ps := allProfiles G
  have hnd : ps.Nodup := allProfiles_nodup G
  have hmem : ∀ s ∈ d'.support, s ∈ ps := fun s hs' => allProfiles_complete G s (hsimp'.2.2 s hs')
  let wsFull : List Nat := ps.map (aggWeightZip d'.support d'.weights)
  have hlen : ps.length = wsFull.length := (List.length_map _).symm
  have hwsum_eq : ∀ f : (Fin n → Nat) → Int, wsumZip ps wsFull f = d'.wsum f :=
    fun f => wsumZip_aggWeightZip ps hnd f d'.support d'.weights hsimp'.1 hmem
  have htot_eq : wsFull.sum = d'.totalWeight := by
    have h1 := wsumZip_const_one ps wsFull hlen
    have h2 := wsumZip_const_one d'.support d'.weights hsimp'.1
    have h3 := hwsum_eq (fun _ => 1)
    unfold CceDist.wsum at h3
    unfold CceDist.totalWeight
    omega
  let T : Nat := d'.totalWeight
  have hT : 0 < T := hsimp'.2.1
  let x : List Rat := wsFull.map fun (w : Nat) => (w : Rat) / (T : Rat)
  apply hinfeas
  refine ⟨x, ?_⟩
  intro r hrMem
  unfold buildCceLp at hrMem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_map] at hrMem
  rw [dotRat_div]
  rcases hrMem with ((hSimp | hBounds) | hReg) | hWelf
  · rcases hSimp with rfl | rfl
    · apply rat_div_le_of_mul_le _ _ T hT
      rw [hlen, dot_replicate_const 1 wsFull, htot_eq]
      show 1 * (T : Int) ≤ 1 * (T : Int)
      omega
    · apply rat_div_le_of_mul_le _ _ T hT
      rw [hlen, dot_replicate_const (-1) wsFull, htot_eq]
      show (-1 : Int) * (T : Int) ≤ (-1 : Int) * (T : Int)
      omega
  · rcases hBounds with ⟨k, hk, rfl | rfl⟩
    · apply rat_div_le_of_mul_le _ _ T hT
      unfold unitRow
      have hlen' : (allProfiles G).length = wsFull.length := hlen
      rw [hlen', List.range_eq_range', dot_range'_ite 0 1 k wsFull]
      have hk' : 0 ≤ k ∧ k < 0 + wsFull.length := by omega
      rw [dite_eq_left hk']
      simp only [Nat.sub_zero, Int.one_mul]
      have hle := getElem_le_sum wsFull k (by omega)
      rw [htot_eq] at hle
      exact Int.ofNat_le.mpr hle
    · apply rat_div_le_of_mul_le _ _ T hT
      unfold unitRow
      have hlen' : (allProfiles G).length = wsFull.length := hlen
      rw [hlen', List.range_eq_range', dot_range'_ite 0 (-1) k wsFull]
      have hk' : 0 ≤ k ∧ k < 0 + wsFull.length := by omega
      rw [dite_eq_left hk']
      simp only [Nat.sub_zero]
      omega
  · rcases hReg with ⟨i, _, a', ha', rfl⟩
    apply rat_div_le_of_mul_le _ _ T hT
    rw [dot_map_eq_wsumZip, wsumZip_sub, hwsum_eq, hwsum_eq]
    have hri := hreg' i a' ha'
    unfold coarseRegret at hri
    dsimp only
    omega
  · subst hWelf
    apply rat_div_le_of_mul_le _ _ T hT
    rw [dot_map_eq_wsumZip, wsumZip_scale, hwsum_eq]
    show -(cert.welfareCutDen : Int) * d'.wsum (jointWelfare G) ≤ -cert.welfareCutNum * (T : Int)
    rw [Int.neg_mul, Int.neg_mul]
    dsimp only [T]
    omega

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
      { dist := ⟨mu.map fun p j => (p.1 j).val, mu.map (·.2)⟩ } = true) :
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
    let badCert : CceCert 3 := { dist := ⟨[constProf 0 0 0], [1]⟩ }
    coarseRegret threePlayerGame badCert.dist ⟨0, by omega⟩ 1 = 16 ∧
      checkCceCert threePlayerGame badCert = false := by
  decide

/-- Honest collision-free pure profile `(0, 1, 2)` has zero coarse regret and passes `checkCceCert`. -/
theorem collision_free_profile_accepted :
    let goodCert : CceCert 3 := { dist := ⟨[constProf 0 1 2], [1]⟩ }
    checkCceCert threePlayerGame goodCert = true := by
  decide

/-- Honest collision-free profile `(0, 1, 2)` has welfare `30`; supplying valid nonnegative Farkas
multipliers over ALL `27` action profiles of `threePlayerGame` (`30` on `simplex_le`, `30 - W(s)`
on each `-x_s ≤ 0` box row, `1` on `welfare_cut`) passes `checkCceCertWithFarkas`, certifying via
`cceCertWithFarkas_sound` that NO valid CCE distribution on `threePlayerGame` (over ANY support!)
reaches welfare `≥ 31`. -/
theorem collision_free_profile_farkas_locked :
    let goodDist : CceDist 3 := ⟨[constProf 0 1 2], [1]⟩
    let ps := allProfiles threePlayerGame
    let rows := buildCceLp threePlayerGame 31 1
    let boxMults : List Int := ps.flatMap fun s => [0, 30 - jointWelfare threePlayerGame s]
    let regretCount : Nat := 9
    let mults : List Int := [30, 0] ++ boxMults ++ List.replicate regretCount 0 ++ [1]
    let lockedCert : CceCert 3 := {
      dist := goodDist, welfareCutNum := 31, welfareCutDen := 1,
      farkasRows := rows, farkasMults := mults
    }
    checkCceCertWithFarkas threePlayerGame lockedCert = true := by
  decide +kernel

/-- **Falsifier (`forged_arbitrary_farkas_row_rejected`)**: supplying an arbitrary trivially
infeasible Farkas row `[0·x ≤ -1]` with multiplier `[1]` passes bare `checkFarkasUnsat` (`true`),
yet is unconditionally REJECTED by `checkCceCertWithFarkas` (`false`) because `farkasRows` is
bound directly to `buildCceLp G cert.dist cert.welfareCutNum cert.welfareCutDen` (matching
`cce.rs:445-456`). -/
theorem forged_arbitrary_farkas_row_rejected :
    let goodDist : CceDist 3 := ⟨[constProf 0 1 2], [1]⟩
    let forgedCert : CceCert 3 := {
      dist := goodDist, welfareCutNum := 0, welfareCutDen := 1,
      farkasRows := [⟨[0], -1⟩], farkasMults := [1]
    }
    checkCceCert threePlayerGame forgedCert = true ∧
      checkFarkasUnsat forgedCert.farkasRows forgedCert.farkasMults = true ∧
      checkCceCertWithFarkas threePlayerGame forgedCert = false := by
  decide

/-- **Falsifier (`zero_weight_simplex_rejected`)**: all-zero weights make every coarse-regret
inequality trivially `0 ≤ 0`, so only the positive-total simplex check rejects it. -/
theorem zero_weight_simplex_rejected :
    let zeroCert : CceCert 3 := { dist := ⟨[constProf 0 0 0], [0]⟩ }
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

/-! ## 6. Compile-Time IACR Axiom & Vacuity Audit -/

/--
info: [IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.cceCert_sound | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.DarkCoord.CceSound.checkCceCert, struct:Dsig.DarkCoord.CceSound.FiniteGame]
[IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.cceCertWithFarkas_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.DarkCoord.CceSound.checkCceCertWithFarkas, struct:Dsig.DarkCoord.CceSound.FiniteGame]
[IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.polymatrix_cce_bridge | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.DarkCoord.CceSound.checkCceCert, Dsig.DarkCoord.CceSound.polymatrixToFiniteGame, struct:Dsig.CertCheckers.Cce.Polymatrix]
[IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.oblivious_cdf_pick_correct | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.otp_delivery_hides_action | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.collision_free_profile_farkas_locked | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CceSound.forged_arbitrary_farkas_row_rejected | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  cceCert_sound,
  cceCertWithFarkas_sound,
  polymatrix_cce_bridge,
  oblivious_cdf_pick_correct,
  otp_delivery_hides_action,
  collision_free_profile_farkas_locked,
  forged_arbitrary_farkas_row_rejected
]

end Dsig.DarkCoord.CceSound
