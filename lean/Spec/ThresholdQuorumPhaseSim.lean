import Spec.Prelude
import Spec.PreDecryptSketch

/-!
# `(t, N, e)` threshold decryption: exact-phase simulator from `(ct, U)` alone

Model of one NTT slot of the `(t, N, e)` Shamir quorum (`enclave_quorum.rs`). Ring operations on
`R_Q` are slot-wise in the NTT basis and each slot draws its own sharing, mask and pad coins, so a
multi-slot view is the product of slot views. (The slot-wise lift is not formalized here.)

**Real execution** (`realView`), for `q` decryption sessions on ciphertexts `(c0_s, c1_s)`:
* the dealer Shamir-shares `sk` with a degree-`≤ t` polynomial `S(X) = sk + Σ a_k X^{k+1}`;
* session `s` uses a fresh degree-`≤ t` zero-at-0 mask `Z_s(X) = Σ b_{s,k} X^{k+1}`;
* party `j` publishes the partial decryption `d_{s,j} = c1_s · S(α_j) + Z_s(α_j)`;
* `m ≤ e` opened `ShardBlameReceipt` leaves reveal `L_k(sk) + pads(slot k)` for distinct pad slots,
  where `L` is an ARBITRARY function of the secret (`L = 0` covers raw pad openings).

The adversary corrupts `t` parties `cor : Fin t → Fin N`. A smaller coalition's view is a projection
of a size-`t` coalition's view, so it is covered. Its view is the corrupt shares `S(α_C)`, the corrupt
mask shares `Z_s(α_C)`, ALL partial decryptions `d_{s,j}`, and the opened receipts.

**Simulator** (`simView`): its inputs are the public points, the ciphertexts, and the exact
decryption phases `U_s = c0_s + c1_s · sk`. It receives neither `sk` nor `L`. It samples its own
coins `(a', b', pads')`, shares `0` instead of `sk`, interpolates
`D'_s` through `(0, U_s - c0_s)` and `(α_C k, c1_s σ_k + ζ_{s,k})`, and outputs `D'_s(α_j)`.

**Theorem** `threshold_quorum_phase_simulation`: an explicit coin map `simCoinMap` is a two-sided
bijection, and `realView sk cts coins = simView cts (phase sk cts) (simCoinMap sk coins)` for EVERY
ciphertext list and every coin. Uniform coins therefore give identically distributed real and
simulated views. The coin map does not depend on the ciphertexts, so the same identity holds when
the adversary chooses `ct_s` adaptively from the views of sessions `< s`. For every distinguisher
`A`, `reductionB A` plays against single-key decryption: it gets only `(ct, U)` and has exactly
`A`'s advantage.

**Boundary.** `U_s` is the exact phase, which includes the RLWE noise. So the reduction is to
single-key RLWE security with a phase-revealing decryption oracle. That matches the task's
`(public_ct, exact_inner_product U0)` interface (reducing threshold corruption + `≤ e` blame
receipts to single-key phase-revealing RLWE). For full smudged message-only `IND-CPA^D` security via
`(t, N) → (t, t)` share conversion and 12-uniform Irwin–Hall noise flooding (`σ = 2^56`), see
`Dsig.Crypto.GaloisRingRlweFba`.
-/

namespace Spec.ThresholdQuorumPhaseSim

open Spec.Prelude
open Spec.StreamReinsPire
open Spec.PreDecryptSketch

set_option autoImplicit false

section Simulation

variable {F : Type} [K : FieldOps F]

/-- Interpolation nodes `β_0 = 0`, `β_{k+1} = α_{cor k}`. -/
def simNodes {t N : Nat} (α : Fin N → F) (cor : Fin t → Fin N) : Fin (t + 1) → F :=
  fun i => if h : i.val = 0 then K.zero else α (cor ⟨i.val - 1, by omega⟩)

/-- The session's partial-decryption polynomial `c1 · S + Z`. -/
def partialPoly {t : Nat} (sk c1 : F) (a b : Fin t → F) : List F :=
  polyAddList (polyScaleList c1 (shamirPoly sk a)) (shamirPoly K.zero b)

/-- Real coins: Shamir randomness, per-session masks, receipt pads. -/
structure Coins (F : Type) (t q e : Nat) where
  a : Fin t → F
  b : Fin q → Fin t → F
  pads : Fin e → F

/-- Adversary's joint view. -/
structure ThrView (F : Type) (t N q m : Nat) where
  corShares : Fin t → F
  corMasks : Fin q → Fin t → F
  partials : Fin q → Fin N → F
  receipts : Fin m → F

/-- Real execution view. -/
def realView {t N q m e : Nat} (α : Fin N → F) (cor : Fin t → Fin N) (slot : Fin m → Fin e)
    (L : F → Fin m → F) (sk : F) (cts : Fin q → F × F) (ρ : Coins F t q e) : ThrView F t N q m where
  corShares := fun k => shamirEval sk ρ.a (α (cor k))
  corMasks := fun s k => shamirEval K.zero (ρ.b s) (α (cor k))
  partials := fun s j =>
    K.add (K.mul (cts s).2 (shamirEval sk ρ.a (α j))) (shamirEval K.zero (ρ.b s) (α j))
  receipts := maskedLeafReceipts slot (L sk) ρ.pads

/-- Exact decryption phase `U = c0 + c1 · sk`. -/
def phase {q : Nat} (sk : F) (cts : Fin q → F × F) : Fin q → F :=
  fun s => K.add (cts s).1 (K.mul (cts s).2 sk)

/-- Simulator interpolation values for session `s`. -/
def simValues {t : Nat} (c0 c1 u : F) (σ ζ : Fin t → F) : Fin (t + 1) → F :=
  fun i => if h : i.val = 0 then K.sub u c0
    else K.add (K.mul c1 (σ ⟨i.val - 1, by omega⟩)) (ζ ⟨i.val - 1, by omega⟩)

/-- **The simulator.** Inputs: public points, corrupt set, receipt slots, ciphertexts, phases `U`,
    and its own coins. No secret key, no secret leaf values. -/
def simView {t N q m e : Nat} (α : Fin N → F) (cor : Fin t → Fin N) (slot : Fin m → Fin e)
    (cts : Fin q → F × F) (U : Fin q → F) (ρ' : Coins F t q e) : ThrView F t N q m :=
  let σ : Fin t → F := fun k => shamirEval K.zero ρ'.a (α (cor k))
  let ζ : Fin q → Fin t → F := fun s k => shamirEval K.zero (ρ'.b s) (α (cor k))
  { corShares := σ
    corMasks := ζ
    partials := fun s j =>
      evalPoly (lagrangeInterp (simNodes α cor)
        (simValues (cts s).1 (cts s).2 (U s) σ (ζ s))) (α j)
    receipts := maskedLeafReceipts slot (fun _ => K.zero) ρ'.pads }

/-- The explicit coin bijection (depends on `sk` and `L`, not on the ciphertexts). -/
def simCoinMap {t N q m e : Nat} (α : Fin N → F) (cor : Fin t → Fin N) (slot : Fin m → Fin e)
    (L : F → Fin m → F) (sk : F) (ρ : Coins F t q e) : Coins F t q e :=
  ⟨retargetRandomness (Nat.le_refl t) (fun k => α (cor k)) sk K.zero ρ.a, ρ.b,
    padBudgetShift slot (L sk) (fun _ => K.zero) ρ.pads⟩

def simCoinMapInv {t N q m e : Nat} (α : Fin N → F) (cor : Fin t → Fin N) (slot : Fin m → Fin e)
    (L : F → Fin m → F) (sk : F) (ρ : Coins F t q e) : Coins F t q e :=
  ⟨retargetRandomness (Nat.le_refl t) (fun k => α (cor k)) K.zero sk ρ.a, ρ.b,
    padBudgetShift slot (fun _ => K.zero) (L sk) ρ.pads⟩

/-- `reductionB A`: a single-key adversary that sees only `(cts, U)` and runs `A` on the simulation. -/
def reductionB {t N q m e : Nat} (α : Fin N → F) (cor : Fin t → Fin N) (slot : Fin m → Fin e)
    (A : ThrView F t N q m → Bool) (cts : Fin q → F × F) (U : Fin q → F) (ρ' : Coins F t q e) :
    Bool :=
  A (simView α cor slot cts U ρ')

theorem simNodes_injective {t N : Nat} (α : Fin N → F) (hα_nz : ∀ j, α j ≠ K.zero)
    (hα_inj : Function.Injective α) (cor : Fin t → Fin N) (hcor : Function.Injective cor) :
    Function.Injective (simNodes α cor) := by
  intro i j hij
  unfold simNodes at hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (by omega)
  · rw [dite_pos hi, dite_neg hj] at hij; exact absurd hij.symm (hα_nz _)
  · rw [dite_neg hi, dite_pos hj] at hij; exact absurd hij (hα_nz _)
  · rw [dite_neg hi, dite_neg hj] at hij
    have := congrArg Fin.val (hcor (hα_inj hij))
    simp only at this
    exact Fin.ext (by omega)

theorem partialPoly_length {t : Nat} (sk c1 : F) (a b : Fin t → F) :
    (partialPoly sk c1 a b).length ≤ t + 1 := by
  unfold partialPoly shamirPoly
  rw [polyAddList_length, polyScaleList_length]
  simp [vecToList_length]

theorem evalPoly_partialPoly {t : Nat} (sk c1 : F) (a b : Fin t → F) (z : F) :
    evalPoly (partialPoly sk c1 a b) z =
      K.add (K.mul c1 (shamirEval sk a z)) (shamirEval K.zero b z) := by
  unfold partialPoly shamirEval
  rw [evalPoly_add, evalPoly_scale]

theorem add_sub_cancel_left' (x y : F) : K.sub (K.add x y) x = y := by
  rw [K.sub_eq_add_neg, K.add_comm x y, K.add_assoc, K.add_neg_cancel, K.add_zero]

/-- **`threshold_quorum_phase_simulation`.** For `t` corrupt parties at distinct nonzero points,
    `m ≤ e` opened receipts on distinct pad slots, any secret-dependent leaf map `L` and any `sk`:
    1. `simCoinMap` is a two-sided bijection on the coin space;
    2. for EVERY list of ciphertexts and EVERY coin, the real joint view (corrupt shares, corrupt
       mask shares, all partial decryptions, receipts) equals the simulator's view on the mapped
       coins, the simulator seeing only `(cts, U = c0 + c1·sk)`;
    3. hence every distinguisher's output on the real session equals `reductionB`'s output on the
       corresponding single-key coins. -/
theorem threshold_quorum_phase_simulation {t N q m e : Nat}
    (α : Fin N → F) (hα_nz : ∀ j, α j ≠ K.zero) (hα_inj : Function.Injective α)
    (cor : Fin t → Fin N) (hcor : Function.Injective cor)
    (hm : m ≤ e) (slot : Fin m → Fin e) (hslot : Function.Injective slot)
    (L : F → Fin m → F) (sk : F) :
    Function.LeftInverse (simCoinMapInv (q := q) α cor slot L sk) (simCoinMap α cor slot L sk) ∧
    Function.RightInverse (simCoinMapInv (q := q) α cor slot L sk) (simCoinMap α cor slot L sk) ∧
    (∀ (cts : Fin q → F × F) (ρ : Coins F t q e),
      realView α cor slot L sk cts ρ = simView α cor slot cts (phase sk cts) (simCoinMap α cor slot L sk ρ)) ∧
    (∀ (A : ThrView F t N q m → Bool) (cts : Fin q → F × F) (ρ : Coins F t q e),
      A (realView α cor slot L sk cts ρ) =
        reductionB α cor slot A cts (phase sk cts) (simCoinMap α cor slot L sk ρ)) := by
  have hαC_nz : ∀ k : Fin t, α (cor k) ≠ K.zero := fun k => hα_nz _
  have hαC_inj : Function.Injective (fun k => α (cor k)) := fun _ _ h => hcor (hα_inj h)
  rcases shamir_t_collusion_perfect_privacy (fun k => α (cor k)) hαC_nz hαC_inj sk K.zero with
    ⟨-, -, -, hShL, hShR, hShView, -⟩
  rcases shamir_t_collusion_perfect_privacy (fun k => α (cor k)) hαC_nz hαC_inj K.zero sk with
    ⟨-, -, -, hShL', hShR', -, -⟩
  rcases reply_mask_pad_budget_sharp hm slot hslot (L sk) (fun _ => K.zero) (fun _ => K.zero) with
    ⟨hPL, hPR, hPView, -, -⟩
  have hView : ∀ (cts : Fin q → F × F) (ρ : Coins F t q e),
      realView α cor slot L sk cts ρ =
        simView α cor slot cts (phase sk cts) (simCoinMap α cor slot L sk ρ) := by
    intro cts ρ
    have hσ : ∀ k, shamirEval K.zero
        (retargetRandomness (Nat.le_refl t) (fun k => α (cor k)) sk K.zero ρ.a) (α (cor k)) =
        shamirEval sk ρ.a (α (cor k)) := fun k => hShView ρ.a k
    simp only [realView, simView, simCoinMap, ThrView.mk.injEq]
    refine ⟨funext fun k => (hσ k).symm, trivial, ?_, (hPView ρ.pads).symm⟩
    funext s j
    rw [← evalPoly_partialPoly,
      lagrangeInterp_reconstructs_poly_eval (simNodes α cor)
        (simNodes_injective α hα_nz hα_inj cor hcor) _ (partialPoly_length _ _ _ _) (α j)]
    congr 2
    funext i
    rw [evalPoly_partialPoly]
    unfold simValues simNodes phase
    by_cases hi : i.val = 0
    · rw [dite_pos hi, dite_pos hi, shamirEval_at_zero, shamirEval_at_zero, K.add_zero,
        add_sub_cancel_left']
    · rw [dite_neg hi, dite_neg hi]
      dsimp only
      rw [hσ]
  refine ⟨?_, ?_, hView, ?_⟩
  · intro ρ
    simp only [simCoinMap, simCoinMapInv]
    rw [hShL ρ.a, hPL ρ.pads]
  · intro ρ
    simp only [simCoinMap, simCoinMapInv]
    rw [hShR ρ.a, hPR ρ.pads]
  · intro A cts ρ
    unfold reductionB
    rw [hView cts ρ]

end Simulation

/-- Non-vacuity at the shipped modulus: `𝔽_{Q_STREAM}`, `(t, N, e) = (1, 3, 1)`, party points
    `1, 2, 3`, party `0` corrupt, one opened receipt. -/
theorem threshold_quorum_phase_simulation_q_stream_1_3_1 (q : Nat)
    (L : Fin Q_STREAM → Fin 1 → Fin Q_STREAM) (sk : Fin Q_STREAM) :
    let α : Fin 3 → Fin Q_STREAM := fun j => ⟨j.val + 1, by unfold Q_STREAM; omega⟩
    let cor : Fin 1 → Fin 3 := fun _ => 0
    let slot : Fin 1 → Fin 1 := fun _ => 0
    ∀ (cts : Fin q → Fin Q_STREAM × Fin Q_STREAM) (ρ : Coins (Fin Q_STREAM) 1 q 1),
      realView α cor slot L sk cts ρ =
        simView α cor slot cts (phase sk cts) (simCoinMap α cor slot L sk ρ) := by
  intro α cor slot
  refine (threshold_quorum_phase_simulation α ?_ ?_ cor ?_ (Nat.le_refl 1) slot ?_ L sk).2.2.1
  · intro j h
    have := congrArg Fin.val h
    exact absurd this (by simp [α])
  · intro i j h
    have := congrArg Fin.val h
    simp only [α] at this
    exact Fin.ext (by omega)
  · intro i j _; exact Subsingleton.elim i j
  · intro i j _; exact Subsingleton.elim i j

end Spec.ThresholdQuorumPhaseSim
