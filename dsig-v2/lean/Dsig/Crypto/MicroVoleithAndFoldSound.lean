import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.BinField.BinExt
import Dsig.Piop.Core

/-!
# `Dsig.Crypto.MicroVoleithAndFoldSound` — `MicroVoleith` `QuickSilver` over `BinExt320` & Zero-Hash `MicroPaymentFolder` (`Ring71` / `Pikku` `R_{q_49}`) Soundness

Mechanizes the cryptographic soundness, zero-knowledge hiding, and negative boundary teeth of:
* `crates/dsig-slab/src/micro_voleith.rs` (`MicroVoleithProver`: Half-Tree `TurboSHAKE128` GGM +
  64-bit word `QuickSilver` degree-2 AND check over `BinExt320 = GF(2^320)` masked by `(u*, v*)`),
* `crates/dsig-lattice-pcs/src/micro_payment_fold.rs` (`StreamingRing71Accumulator` over `Ring71`
  and `PikkuMicroAccumulator` over `R_{q_49}` zero-hash `K`-fold payment accumulation).

1. **`MicroVoleith` `QuickSilver` over `BinExt320` (`quicksilver_complete`,
   `quicksilver_delta_root_bound_le_two`, `quicksilver_and_batch_soundness`,
   `quicksilver_binext320_soundness`):**
   Proves the exact degree-2 gate identity `B_i(Δ) = v_a v_b + (a v_b + b v_a - v_c) Δ + (a b - c) Δ^2`,
   the `≤ 2` root bound in `Δ` (`error ≤ 2 / 2^320 = 2^{-319}` on `BinExt320`), and full two-stage
   `(χ, Δ)` soundness for `M` power-batched AND gates (`≤ (M + 1) * |S|` accepting pairs).
2. **Perfect One-Time VOLE Mask Hiding & Reused-Mask Leak Tooth (`quicksilver_vole_mask_hiding`,
   `quicksilver_binext320_vole_mask_hiding`, `tooth_reused_vole_mask_leaks_witness_xor`):**
   Proves via `ProbabilisticRelationalHoare.prhl_bijection_zero_loss` that masking `(A_0, A_1)`
   with fresh `(u*, v* = q* - u* · Δ)` yields exact `0` `pRHL` total-variation distance (including
   over `BinExt320` at `N = 2^320`), paired with the negative reused/omitted-mask XOR leak tooth.
3. **Zero-Hash `MicroPaymentFolder` (`Ring71` / `Pikku` `R_{q_49}`) `K`-Fold Soundness & Norm
   Overflow Tooth (`micro_fold_homomorphic`, `micro_fold_additive_inf_bound`,
   `micro_fold_sis_extraction`, `deployed_micro_fold_k64_no_wrap`,
   `tooth_unbounded_k_wraps_modulus_q`):**
   Proves strict additive growth `‖w_acc‖_∞ ≤ B_in + (K - 1) · B_c · B_in`, zero-wraparound
   two-transcript extraction & Module-SIS dichotomy whenever `2 · B_acc < q` (verified at `K = 64`
   for `Ring71` `B_c = 124` and `Pikku` `B_c = 18`), and the out-of-budget modular wraparound tooth
   for `K > q / (2 · B_c · B_in)`.
-/

namespace Dsig.Crypto.MicroVoleithAndFoldSound

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Piop
open Dsig.BinField

/-! ## 1. `MicroVoleith` `QuickSilver` Degree-2 AND-Batch Soundness over `BinExt320` -/

section QuickSilverRing

variable {F : Type} [LawfulIntegralDomain F]

local instance : Std.Associative (CommRingOps.add (R := F)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := F)) := ⟨LawfulCommRing.add_comm⟩

/-- Finite sum `∑_{i < n} f i` over a `LawfulIntegralDomain F`. -/
def qfsum : (n : Nat) → (Fin n → F) → F
  | 0, _ => CommRingOps.zero
  | n + 1, f => CommRingOps.add (qfsum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem qfsum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) : qfsum n f = qfsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qfsum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem qfsum_zero (n : Nat) : qfsum n (fun _ => (CommRingOps.zero : F)) = CommRingOps.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qfsum, ih, LawfulCommRing.add_zero]

theorem qfsum_add (n : Nat) (f g : Fin n → F) :
    qfsum n (fun i => CommRingOps.add (f i) (g i)) = CommRingOps.add (qfsum n f) (qfsum n g) := by
  induction n with
  | zero => simp only [qfsum, LawfulCommRing.add_zero]
  | succ n ih =>
    simp only [qfsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact LawfulCommRing.add_add_add_comm _ _ _ _

theorem qfsum_mul_right (n : Nat) (c : F) (f : Fin n → F) :
    qfsum n (fun i => CommRingOps.mul (f i) c) = CommRingOps.mul (qfsum n f) c := by
  induction n with
  | zero => simp only [qfsum, LawfulCommRing.zero_mul]
  | succ n ih => simp only [qfsum, ih (fun i => f i.castSucc), LawfulCommRing.right_distrib]

/-- One AND gate `(a * b = c)` with prover VOLE MAC tags `(va, vb, vc)`. -/
structure AndGate (F : Type) where
  a : F
  b : F
  c : F
  va : F
  vb : F
  vc : F

/-- Verifier VOLE key `q = v + w · Δ` correlated with prover's `(w, v)` under secret `Δ`. -/
def voleKey (w v delta : F) : F := CommRingOps.add v (CommRingOps.mul w delta)

/-- Verifier's degree-2 QuickSilver check for one AND gate: `q_a · q_b - q_c · Δ`. -/
def qsGateCheck (g : AndGate F) (delta : F) : F :=
  CommRingOps.sub
    (CommRingOps.mul (voleKey g.a g.va delta) (voleKey g.b g.vb delta))
    (CommRingOps.mul (voleKey g.c g.vc delta) delta)

def qsGateA0 (g : AndGate F) : F := CommRingOps.mul g.va g.vb
def qsGateA1 (g : AndGate F) : F :=
  CommRingOps.sub (CommRingOps.add (CommRingOps.mul g.a g.vb) (CommRingOps.mul g.b g.va)) g.vc
def qsGateErr (g : AndGate F) : F := CommRingOps.sub (CommRingOps.mul g.a g.b) g.c

/-- Exact quadratic expansion of `qsGateCheck g Δ` in `Δ`. -/
theorem qsGateCheck_eq_quad (g : AndGate F) (delta : F) :
    qsGateCheck g delta =
      CommRingOps.add
        (CommRingOps.add (qsGateA0 g) (CommRingOps.mul (qsGateA1 g) delta))
        (CommRingOps.mul (qsGateErr g) (CommRingOps.mul delta delta)) := by
  unfold qsGateCheck voleKey qsGateA0 qsGateA1 qsGateErr
  rw [LawfulCommRing.left_distrib, LawfulCommRing.right_distrib, LawfulCommRing.right_distrib,
      LawfulCommRing.right_distrib g.vc (CommRingOps.mul g.c delta) delta,
      LawfulCommRing.sub_mul, LawfulCommRing.right_distrib, LawfulCommRing.sub_mul]
  have h1 : CommRingOps.mul (CommRingOps.mul g.a delta) g.vb =
      CommRingOps.mul (CommRingOps.mul g.a g.vb) delta := by
    rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm delta g.vb, ← LawfulCommRing.mul_assoc]
  have h2 : CommRingOps.mul g.va (CommRingOps.mul g.b delta) =
      CommRingOps.mul (CommRingOps.mul g.b g.va) delta := by
    rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm g.va g.b]
  have h3 : CommRingOps.mul (CommRingOps.mul g.a delta) (CommRingOps.mul g.b delta) =
      CommRingOps.mul (CommRingOps.mul g.a g.b) (CommRingOps.mul delta delta) := by
    rw [LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc delta g.b delta,
        LawfulCommRing.mul_comm delta g.b, LawfulCommRing.mul_assoc g.b delta delta,
        ← LawfulCommRing.mul_assoc]
  have h4 : CommRingOps.mul (CommRingOps.mul g.c delta) delta =
      CommRingOps.mul g.c (CommRingOps.mul delta delta) := LawfulCommRing.mul_assoc _ _ _
  rw [h1, h2, h3, h4]
  simp only [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add]
  ac_rfl

def qsBatchA0 (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F) : F :=
  qfsum M (fun i => CommRingOps.mul (chi i) (qsGateA0 (gates i)))
def qsBatchA1 (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F) : F :=
  qfsum M (fun i => CommRingOps.mul (chi i) (qsGateA1 (gates i)))
def qsBatchErr (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F) : F :=
  qfsum M (fun i => CommRingOps.mul (chi i) (qsGateErr (gates i)))

def qsVerifierB (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F)
    (uStar vStar delta : F) : F :=
  CommRingOps.add
    (qfsum M (fun i => CommRingOps.mul (chi i) (qsGateCheck (gates i) delta)))
    (voleKey uStar vStar delta)

/-- QuickSilver verifier acceptance equation: `b_tilde + a_tilde · Δ = B(Δ)`. -/
abbrev qsAccepts (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F)
    (uStar vStar aTilde bTilde delta : F) : Prop :=
  CommRingOps.add bTilde (CommRingOps.mul aTilde delta) =
    qsVerifierB M gates chi uStar vStar delta

theorem qsVerifierB_eq_quad (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F)
    (uStar vStar delta : F) :
    qsVerifierB M gates chi uStar vStar delta =
      CommRingOps.add
        (CommRingOps.add
          (CommRingOps.add (qsBatchA0 M gates chi) vStar)
          (CommRingOps.mul (CommRingOps.add (qsBatchA1 M gates chi) uStar) delta))
        (CommRingOps.mul (qsBatchErr M gates chi) (CommRingOps.mul delta delta)) := by
  unfold qsVerifierB qsBatchA0 qsBatchA1 qsBatchErr voleKey
  have hterm : ∀ i : Fin M,
      CommRingOps.mul (chi i) (qsGateCheck (gates i) delta) =
      CommRingOps.add
        (CommRingOps.add
          (CommRingOps.mul (chi i) (qsGateA0 (gates i)))
          (CommRingOps.mul (CommRingOps.mul (chi i) (qsGateA1 (gates i))) delta))
        (CommRingOps.mul (CommRingOps.mul (chi i) (qsGateErr (gates i))) (CommRingOps.mul delta delta)) := by
    intro i
    rw [qsGateCheck_eq_quad, LawfulCommRing.left_distrib, LawfulCommRing.left_distrib,
        LawfulCommRing.mul_assoc, LawfulCommRing.mul_assoc]
  rw [qfsum_congr hterm, qfsum_add, qfsum_add, qfsum_mul_right, qfsum_mul_right,
      LawfulCommRing.right_distrib]
  ac_rfl

/-- **QuickSilver Completeness (`quicksilver_complete`).** -/
theorem quicksilver_complete (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F)
    (uStar vStar delta : F)
    (hSat : ∀ i : Fin M, CommRingOps.mul (gates i).a (gates i).b = (gates i).c) :
    qsAccepts M gates chi uStar vStar
      (CommRingOps.add (qsBatchA1 M gates chi) uStar)
      (CommRingOps.add (qsBatchA0 M gates chi) vStar) delta := by
  unfold qsAccepts
  rw [qsVerifierB_eq_quad]
  have hErr0 : qsBatchErr M gates chi = CommRingOps.zero := by
    unfold qsBatchErr qsGateErr
    rw [qfsum_congr (g := fun _ => CommRingOps.zero), qfsum_zero]
    intro i; rw [hSat i, LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
  rw [hErr0, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]

/-- Degree-2 residual polynomial `P(Δ) = E_0 + E_1 Δ + E_2 Δ^2`. -/
def qsResidualPoly (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F)
    (uStar vStar aAdv bAdv : F) : UniPoly F :=
  ⟨[CommRingOps.sub (CommRingOps.add (qsBatchA0 M gates chi) vStar) bAdv,
    CommRingOps.sub (CommRingOps.add (qsBatchA1 M gates chi) uStar) aAdv,
    qsBatchErr M gates chi]⟩

theorem qsAccepts_iff_residual_zero (M : Nat) (gates : Fin M → AndGate F) (chi : Fin M → F)
    (uStar vStar aAdv bAdv delta : F) :
    qsAccepts M gates chi uStar vStar aAdv bAdv delta ↔
      (qsResidualPoly M gates chi uStar vStar aAdv bAdv).eval delta = CommRingOps.zero := by
  simp only [qsAccepts, qsResidualPoly, UniPoly.eval, UniPoly.evalCoeffs,
    LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  rw [qsVerifierB_eq_quad]
  have heval :
      CommRingOps.add
        (CommRingOps.sub (CommRingOps.add (qsBatchA0 M gates chi) vStar) bAdv)
        (CommRingOps.mul delta
          (CommRingOps.add
            (CommRingOps.sub (CommRingOps.add (qsBatchA1 M gates chi) uStar) aAdv)
            (CommRingOps.mul delta (qsBatchErr M gates chi)))) =
      CommRingOps.sub
        (CommRingOps.add
          (CommRingOps.add
            (CommRingOps.add (qsBatchA0 M gates chi) vStar)
            (CommRingOps.mul (CommRingOps.add (qsBatchA1 M gates chi) uStar) delta))
          (CommRingOps.mul (qsBatchErr M gates chi) (CommRingOps.mul delta delta)))
        (CommRingOps.add bAdv (CommRingOps.mul aAdv delta)) := by
    rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_comm delta (CommRingOps.sub _ _),
        LawfulCommRing.sub_mul, ← LawfulCommRing.mul_assoc delta delta,
        LawfulCommRing.mul_comm (CommRingOps.mul delta delta)]
    simp only [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add]
    ac_rfl
  rw [heval, LawfulIntegralDomain.sub_eq_zero_iff, eq_comm]

/-- Power-challenge vector `χ_i = χ^i` for `i < M`. -/
def chiPow (M : Nat) (chi : F) : Fin M → F := fun i => ringPow chi i.val

/-- Univariate batching polynomial `E_2(X) = ∑_{i < M} (a_i b_i - c_i) X^i`. -/
def gateErrCoeffs : (M : Nat) → (Fin M → AndGate F) → List F
  | 0, _ => []
  | m + 1, gates =>
      qsGateErr (gates ⟨0, Nat.zero_lt_succ m⟩) ::
        gateErrCoeffs m (fun i => gates ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem gateErrCoeffs_length : ∀ (M : Nat) (gates : Fin M → AndGate F),
    (gateErrCoeffs M gates).length = M
  | 0, _ => rfl
  | m + 1, gates => by simp [gateErrCoeffs, gateErrCoeffs_length m]

theorem gateErrCoeffs_mem : ∀ (M : Nat) (gates : Fin M → AndGate F) (j : Fin M),
    qsGateErr (gates j) ∈ gateErrCoeffs M gates
  | 0, _, j => nomatch j
  | m + 1, gates, j => by
    cases h : j.val with
    | zero =>
      have hj : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h
      subst hj; exact List.mem_cons_self
    | succ k =>
      have hk : k < m := by have := j.isLt; omega
      have hj : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext h
      subst hj
      exact List.mem_cons_of_mem _ (gateErrCoeffs_mem m (fun i => gates ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, hk⟩)

private theorem qfsum_cons_split (m : Nat) (f : Fin (m + 1) → F) :
    qfsum (m + 1) f =
      CommRingOps.add (f ⟨0, Nat.zero_lt_succ m⟩)
        (qfsum m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction m with
  | zero => simp only [qfsum, LawfulCommRing.zero_add, LawfulCommRing.add_zero]; rfl
  | succ k ih =>
    change CommRingOps.add (qfsum (k + 1) (fun i => f i.castSucc)) (f (Fin.last (k + 1))) =
      CommRingOps.add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
        (CommRingOps.add (qfsum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
          (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
    rw [ih (fun i => f i.castSucc), LawfulCommRing.add_assoc]
    rfl

theorem gateErrCoeffs_eval : ∀ (M : Nat) (gates : Fin M → AndGate F) (chi : F),
    UniPoly.evalCoeffs (gateErrCoeffs M gates) chi = qsBatchErr M gates (chiPow M chi)
  | 0, _, _ => rfl
  | m + 1, gates, chi => by
    unfold qsBatchErr chiPow
    rw [qfsum_cons_split m, gateErrCoeffs, UniPoly.evalCoeffs,
        gateErrCoeffs_eval m (fun i => gates ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) chi]
    unfold qsBatchErr chiPow
    rw [show CommRingOps.mul (ringPow chi 0) (qsGateErr (gates ⟨0, Nat.zero_lt_succ m⟩)) =
          qsGateErr (gates ⟨0, Nat.zero_lt_succ m⟩) from LawfulCommRing.one_mul _]
    congr 1
    rw [LawfulCommRing.mul_comm chi, ← qfsum_mul_right]
    apply qfsum_congr; intro i; simp only [ringPow]
    rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (qsGateErr _) chi,
        ← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (ringPow chi i.val) chi]

end QuickSilverRing

section QuickSilverSound

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **Fixed-`χ` Degree-2 `QuickSilver` Root Bound (`quicksilver_delta_root_bound_le_two`).** -/
theorem quicksilver_delta_root_bound_le_two (M : Nat) (gates : Fin M → AndGate F)
    (chi : Fin M → F) (uStar vStar aAdv bAdv : F) (S : List F) (hS : S.Nodup)
    (hErrNe : qsBatchErr M gates chi ≠ CommRingOps.zero) :
    (S.filter fun delta => decide (qsAccepts M gates chi uStar vStar aAdv bAdv delta)).length ≤ 2 := by
  let P := qsResidualPoly M gates chi uStar vStar aAdv bAdv
  have hFilt :
      S.filter (fun delta => decide (qsAccepts M gates chi uStar vStar aAdv bAdv delta)) =
      S.filter (fun delta => decide (P.eval delta = CommRingOps.zero)) :=
    List.filter_congr fun delta _ =>
      decide_eq_decide.mpr (qsAccepts_iff_residual_zero M gates chi uStar vStar aAdv bAdv delta)
  rw [hFilt]
  exact schwartzZippel_roots_le_deg 2 P S hS (by simp [P, qsResidualPoly])
    ⟨qsBatchErr M gates chi, by simp [P, qsResidualPoly], hErrNe⟩

/-- **Full Two-Stage `QuickSilver` AND-Batch Knowledge/Consistency Soundness
(`quicksilver_and_batch_soundness`):**
If ANY gate `j < M` has `a_j * b_j ≠ c_j`, at most `M - 1` challenges `χ ∈ S` cancel the batch
error, at most `2` secrets `Δ ∈ S` accept for each non-cancelling `χ`, and at most `(M + 1) * |S|`
pairs `(χ, Δ) ∈ S × S` accept overall. -/
theorem quicksilver_and_batch_soundness (M : Nat) (gates : Fin M → AndGate F)
    (j : Fin M) (hFalse : CommRingOps.mul (gates j).a (gates j).b ≠ (gates j).c)
    (uStar vStar : F) (adv : F → F × F) (S : List F) (hS : S.Nodup) :
    (S.filter fun chi => decide (qsBatchErr M gates (chiPow M chi) = CommRingOps.zero)).length ≤ M - 1 ∧
    (∀ chi : F, qsBatchErr M gates (chiPow M chi) ≠ CommRingOps.zero →
      (S.filter fun delta =>
        decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length ≤ 2) ∧
    (S.map fun chi =>
      (S.filter fun delta =>
        decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length).sum ≤
      (M + 1) * S.length := by
  have hMpos : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hErrNz : qsGateErr (gates j) ≠ CommRingOps.zero := fun h =>
    hFalse (LawfulCommRing.eq_of_sub_eq_zero h)
  have hBadChi :
      (S.filter fun chi => decide (qsBatchErr M gates (chiPow M chi) = CommRingOps.zero)).length ≤ M - 1 := by
    let Epoly : UniPoly F := ⟨gateErrCoeffs M gates⟩
    have hFilt :
        S.filter (fun chi => decide (qsBatchErr M gates (chiPow M chi) = CommRingOps.zero)) =
        S.filter (fun chi => decide (Epoly.eval chi = CommRingOps.zero)) :=
      List.filter_congr fun chi _ =>
        decide_eq_decide.mpr (by rw [UniPoly.eval, gateErrCoeffs_eval])
    rw [hFilt]
    exact schwartzZippel_roots_le_deg (M - 1) Epoly S hS
      (by simp [Epoly, gateErrCoeffs_length]; omega)
      ⟨qsGateErr (gates j), gateErrCoeffs_mem M gates j, hErrNz⟩
  have hPerGood : ∀ chi : F, qsBatchErr M gates (chiPow M chi) ≠ CommRingOps.zero →
      (S.filter fun delta =>
        decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length ≤ 2 :=
    fun chi hne => quicksilver_delta_root_bound_le_two M gates (chiPow M chi) uStar vStar
      (adv chi).1 (adv chi).2 S hS hne
  refine ⟨hBadChi, hPerGood, ?_⟩
  let accCnt : F → Nat := fun chi =>
    (S.filter fun delta =>
      decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length
  let isBad : F → Bool := fun chi => decide (qsBatchErr M gates (chiPow M chi) = CommRingOps.zero)
  have hSplitSum : ∀ l : List F, (l.map accCnt).sum ≤ (l.filter isBad).length * S.length + 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      cases hb : isBad x
      · have hne : qsBatchErr M gates (chiPow M x) ≠ CommRingOps.zero := fun heq => by
          have : isBad x = true := decide_eq_true heq; rw [hb] at this; cases this
        have hle2 : accCnt x ≤ 2 := hPerGood x hne
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmul : 2 * (xs.length + 1) = 2 * xs.length + 2 := by omega
        omega
      · have hleS : accCnt x ≤ S.length := List.length_filter_le _ _
        simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
        have hmul : 2 * (xs.length + 1) = 2 * xs.length + 2 := by omega
        omega
  have hTot := hSplitSum S
  have hBmul : (S.filter isBad).length * S.length ≤ (M - 1) * S.length :=
    Nat.mul_le_mul_right S.length hBadChi
  have hAlg : (M - 1) * S.length + 2 * S.length = (M + 1) * S.length := by
    rw [← Nat.add_mul]; congr 1; omega
  change (S.map accCnt).sum ≤ (M + 1) * S.length
  omega

end QuickSilverSound

private theorem two_mul_two_pow (k : Nat) : 2 * 2 ^ k = 2 ^ (k + 1) :=
  (Nat.mul_comm 2 (2 ^ k)).trans (Nat.pow_succ 2 k).symm

set_option exponentiation.threshold 512 in
/-- **Concrete `BinExt320` (`|F| = 2^320`) `QuickSilver` Soundness Theorem (`error ≤ 2^{-319}`).** -/
theorem quicksilver_binext320_soundness (M : Nat) (gates : Fin M → AndGate BinExt320)
    (j : Fin M) (hFalse : CommRingOps.mul (gates j).a (gates j).b ≠ (gates j).c)
    (uStar vStar : BinExt320) (adv : BinExt320 → BinExt320 × BinExt320) :
    (∀ chi : BinExt320, qsBatchErr M gates (chiPow M chi) ≠ CommRingOps.zero →
      (BinExt320.elems.filter fun delta =>
        decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length *
          2 ^ 319 ≤ 2 ^ 320) ∧
    (BinExt320.elems.map fun chi =>
      (BinExt320.elems.filter fun delta =>
        decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length).sum ≤
      (M + 1) * 2 ^ 320 := by
  have h := quicksilver_and_batch_soundness M gates j hFalse uStar vStar adv
    BinExt320.elems BinExt320.nodup_elems
  rw [BinExt320.length_elems] at h
  refine ⟨fun chi hne => ?_, h.2.2⟩
  have hle2 := h.2.1 chi hne
  have hpow : 2 * 2 ^ 319 = 2 ^ 320 := two_mul_two_pow 319
  calc (BinExt320.elems.filter fun delta =>
          decide (qsAccepts M gates (chiPow M chi) uStar vStar (adv chi).1 (adv chi).2 delta)).length * 2 ^ 319
      ≤ 2 * 2 ^ 319 := Nat.mul_le_mul_right (2 ^ 319) hle2
    _ = 2 ^ 320 := hpow

/-! ## 2. Perfect One-Time VOLE Mask Hiding (`pRHL` Bijection) & Reused-Mask Leak Tooth -/

section QuickSilverHiding

variable {F : Type} [LawfulCommRing F]

local instance : Std.Associative (CommRingOps.add (R := F)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := F)) := ⟨LawfulCommRing.add_comm⟩

/-- Finite bijection between `Fin N` and a finite ring `F`. -/
structure FieldCodec (F : Type) (N : Nat) where
  encode : F → Fin N
  decode : Fin N → F
  encode_decode : ∀ i : Fin N, encode (decode i) = i
  decode_encode : ∀ x : F, decode (encode x) = x

/-- Real QuickSilver prover message `(a_tilde, b_tilde)` for fixed `(Δ, q*)` and fresh uniform
mask `u*` (inducing `v* = q* - u* · Δ`, so `v* + u* · Δ = q*`). -/
def qsMaskedMsg (A0 A1 qStar delta uStar : F) : F × F :=
  (CommRingOps.add A1 uStar,
   CommRingOps.add A0 (CommRingOps.sub qStar (CommRingOps.mul uStar delta)))

/-- Witness-independent ideal QuickSilver simulator sampling uniform `r` and setting
`b_sim = (B_gates + q*) - r · Δ`. -/
def qsIdealSim (B_gates qStar delta r : F) : F × F :=
  (r, CommRingOps.sub (CommRingOps.add B_gates qStar) (CommRingOps.mul r delta))

theorem qsMaskedMsg_eq_idealSim (A0 A1 B_gates qStar delta uStar : F)
    (hRel : CommRingOps.add A0 (CommRingOps.mul A1 delta) = B_gates) :
    qsMaskedMsg A0 A1 qStar delta uStar =
      qsIdealSim B_gates qStar delta (CommRingOps.add A1 uStar) := by
  unfold qsMaskedMsg qsIdealSim
  apply Prod.ext
  · rfl
  · rw [← hRel, LawfulCommRing.right_distrib]
    simp only [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add]
    have h1 : CommRingOps.add
        (CommRingOps.add (CommRingOps.add A0 (CommRingOps.mul A1 delta)) qStar)
        (CommRingOps.add (CommRingOps.neg (CommRingOps.mul A1 delta)) (CommRingOps.neg (CommRingOps.mul uStar delta))) =
      CommRingOps.add A0
        (CommRingOps.add qStar
          (CommRingOps.add (CommRingOps.neg (CommRingOps.mul uStar delta))
            (CommRingOps.add (CommRingOps.mul A1 delta) (CommRingOps.neg (CommRingOps.mul A1 delta))))) := by
      ac_rfl
    rw [h1, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]

/-- **Perfect One-Time VOLE Mask Hiding (`quicksilver_vole_mask_hiding`):**
For any fixed `(Δ, q*, B_gates)`, masking `(A_0, A_1)` with fresh uniform `(u*, v* = q* - u* Δ)`
gives exact `0` `pRHL` total-variation distance both against the witness-independent ideal simulator
and between any two valid witnesses `(A_0, A_1)`, `(A_0', A_1')`. -/
theorem quicksilver_vole_mask_hiding {N : Nat} (codec : FieldCodec F N)
    (A0 A1 A0' A1' B_gates qStar delta : F)
    (hRel : CommRingOps.add A0 (CommRingOps.mul A1 delta) = B_gates)
    (hRel' : CommRingOps.add A0' (CommRingOps.mul A1' delta) = B_gates) :
    let real0 : Dist N (F × F) := fun i => qsMaskedMsg A0 A1 qStar delta (codec.decode i)
    let real1 : Dist N (F × F) := fun i => qsMaskedMsg A0' A1' qStar delta (codec.decode i)
    let ideal : Dist N (F × F) := fun i => qsIdealSim B_gates qStar delta (codec.decode i)
    PrhlTriple N real0 ideal Eq 0 ∧
    PrhlTriple N real0 real1 Eq 0 ∧
    PrhlCoupling N N real0 real1 Eq 0 ∧
    (∀ D : F × F → Bool, natAbsDiff (real0.mass D) (real1.mass D) = 0) := by
  intro real0 real1 ideal
  let π_id : Fin N → Fin N := fun i => codec.encode (CommRingOps.add A1 (codec.decode i))
  have hπ_id_inj : Function.Injective π_id := fun i j h => by
    have hdec := congrArg codec.decode h; simp only [π_id, codec.decode_encode] at hdec
    have henc := congrArg codec.encode (LawfulCommRing.add_left_cancel hdec)
    simpa [codec.encode_decode] using henc
  have hRealIdeal : ∀ i : Fin N, real0 i = ideal (π_id i) := fun i => by
    dsimp only [real0, ideal, π_id]; rw [codec.decode_encode]
    exact qsMaskedMsg_eq_idealSim A0 A1 B_gates qStar delta (codec.decode i) hRel
  let shift := CommRingOps.sub A1 A1'
  let π_w : Fin N → Fin N := fun i => codec.encode (CommRingOps.add (codec.decode i) shift)
  have hπ_w_inj : Function.Injective π_w := fun i j h => by
    have hdec := congrArg codec.decode h; simp only [π_w, codec.decode_encode] at hdec
    have henc := congrArg codec.encode (LawfulCommRing.add_right_cancel hdec)
    simpa [codec.encode_decode] using henc
  have hReal01 : ∀ i : Fin N, real0 i = real1 (π_w i) := fun i => by
    dsimp only [real0, real1, π_w]
    rw [codec.decode_encode,
        qsMaskedMsg_eq_idealSim A0 A1 B_gates qStar delta (codec.decode i) hRel,
        qsMaskedMsg_eq_idealSim A0' A1' B_gates qStar delta _ hRel']
    congr 1; dsimp only [shift]
    rw [LawfulCommRing.add_comm (codec.decode i) (CommRingOps.sub A1 A1'),
        ← LawfulCommRing.add_assoc, LawfulCommRing.add_sub_cancel_left]
  refine ⟨prhl_bijection_zero_loss N real0 ideal Eq π_id hπ_id_inj hRealIdeal,
          prhl_bijection_zero_loss N real0 real1 Eq π_w hπ_w_inj hReal01,
          prhl_bijection_coupling_zero_loss N real0 real1 Eq π_w hπ_w_inj hReal01, fun D => ?_⟩
  rw [prhl_bijection_eq_mass N real0 real1 π_w hπ_w_inj hReal01 D, natAbsDiff_self]

/-- **Reused-Mask Algebraic Cancellation Identity.** -/
theorem reused_vole_mask_cancels_to_diff (A0₁ A1₁ A0₂ A1₂ uStar vStar : F) :
    CommRingOps.sub (CommRingOps.add A1₁ uStar) (CommRingOps.add A1₂ uStar) =
      CommRingOps.sub A1₁ A1₂ ∧
    CommRingOps.sub (CommRingOps.add A0₁ vStar) (CommRingOps.add A0₂ vStar) =
      CommRingOps.sub A0₁ A0₂ := by
  constructor
  · simp only [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add]
    have h : CommRingOps.add (CommRingOps.add A1₁ uStar)
        (CommRingOps.add (CommRingOps.neg A1₂) (CommRingOps.neg uStar)) =
      CommRingOps.add (CommRingOps.add A1₁ (CommRingOps.neg A1₂))
        (CommRingOps.add uStar (CommRingOps.neg uStar)) := by ac_rfl
    rw [h, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]
  · simp only [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add]
    have h : CommRingOps.add (CommRingOps.add A0₁ vStar)
        (CommRingOps.add (CommRingOps.neg A0₂) (CommRingOps.neg vStar)) =
      CommRingOps.add (CommRingOps.add A0₁ (CommRingOps.neg A0₂))
        (CommRingOps.add vStar (CommRingOps.neg vStar)) := by ac_rfl
    rw [h, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]

end QuickSilverHiding

private theorem getElem_inj_of_nodup {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    obtain ⟨hmem, _⟩ := List.nodup_cons.mp hnd
    have heq' : a = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
    exact absurd (heq' ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hmem
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    obtain ⟨hmem, _⟩ := List.nodup_cons.mp hnd
    have heq' : a = xs[i]'(Nat.lt_of_succ_lt_succ hi) := heq.symm
    exact absurd (heq' ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hmem
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq =>
    congrArg Nat.succ (getElem_inj_of_nodup (List.nodup_cons.mp hnd).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- Generic finite bijection from any complete nodup enumeration `l : List α`. -/
noncomputable def listFieldCodec {α : Type} (l : List α) (hnd : l.Nodup)
    (hmem : ∀ x : α, x ∈ l) : FieldCodec α l.length := by
  classical
  let dec : Fin l.length → α := fun i => l[i.val]'i.isLt
  have hSurj : ∀ x : α, ∃ i : Fin l.length, dec i = x := fun x => by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hmem x)
    exact ⟨⟨k, hk⟩, hget⟩
  have hInj : Function.Injective dec := fun i j hij =>
    Fin.ext (getElem_inj_of_nodup hnd i.isLt j.isLt hij)
  let enc : α → Fin l.length := fun x => Classical.choose (hSurj x)
  exact {
    encode := enc
    decode := dec
    encode_decode := fun i => hInj (Classical.choose_spec (hSurj (dec i)))
    decode_encode := fun x => Classical.choose_spec (hSurj x)
  }

/-- Finite bijection `BinExt320 ≃ Fin BinExt320.elems.length` (`|BinExt320| = 2^320`). -/
noncomputable def binExt320Codec : FieldCodec BinExt320 BinExt320.elems.length :=
  listFieldCodec BinExt320.elems BinExt320.nodup_elems BinExt320.mem_elems

/-- **Concrete `BinExt320` (`|F| = 2^320`) One-Time VOLE Mask Hiding Instantiation.** -/
theorem quicksilver_binext320_vole_mask_hiding
    (A0 A1 A0' A1' B_gates qStar delta : BinExt320)
    (hRel : CommRingOps.add A0 (CommRingOps.mul A1 delta) = B_gates)
    (hRel' : CommRingOps.add A0' (CommRingOps.mul A1' delta) = B_gates) :
    BinExt320.elems.length = 2 ^ 320 ∧
    let real0 : Dist BinExt320.elems.length (BinExt320 × BinExt320) :=
      fun i => qsMaskedMsg A0 A1 qStar delta (binExt320Codec.decode i)
    let real1 : Dist BinExt320.elems.length (BinExt320 × BinExt320) :=
      fun i => qsMaskedMsg A0' A1' qStar delta (binExt320Codec.decode i)
    let ideal : Dist BinExt320.elems.length (BinExt320 × BinExt320) :=
      fun i => qsIdealSim B_gates qStar delta (binExt320Codec.decode i)
    PrhlTriple BinExt320.elems.length real0 ideal Eq 0 ∧
    PrhlTriple BinExt320.elems.length real0 real1 Eq 0 ∧
    (∀ D : BinExt320 × BinExt320 → Bool, natAbsDiff (real0.mass D) (real1.mass D) = 0) := by
  have h := quicksilver_vole_mask_hiding binExt320Codec A0 A1 A0' A1' B_gates qStar delta hRel hRel'
  exact ⟨BinExt320.length_elems, h.1, h.2.1, h.2.2.2⟩

private theorem binExt320_add_self (x : BinExt320) :
    CommRingOps.add x x = CommRingOps.zero := by
  rcases x with ⟨l, hl⟩; apply K.ext
  change padd l l = List.replicate 5 (CommRingOps.zero : GF2_64)
  match l, hl with
  | [c0, c1, c2, c3, c4], _ =>
    have hz : ∀ c : GF2_64, CommRingOps.add c c = CommRingOps.zero := fun c => GF2_64.ext (Nat.xor_self c.val)
    simp [padd, hz]

/-- **Negative Tooth (`tooth_reused_vole_mask_leaks_witness_xor`):**
Over `BinExt320`, omitting `(u*, v*)` leaks secret witness bit `a ∈ {0, 1}` directly, and reusing
ANY mask `u*` across two sessions leaks the exact witness XOR `a₁ ⊕ a₂` from `a_tilde₁ + a_tilde₂`. -/
theorem tooth_reused_vole_mask_leaks_witness_xor :
    let g0 : AndGate BinExt320 :=
      ⟨CommRingOps.zero, CommRingOps.one, CommRingOps.zero,
       CommRingOps.zero, CommRingOps.one, CommRingOps.zero⟩
    let g1 : AndGate BinExt320 :=
      ⟨CommRingOps.one, CommRingOps.one, CommRingOps.one,
       CommRingOps.zero, CommRingOps.one, CommRingOps.zero⟩
    (CommRingOps.mul g0.a g0.b = g0.c) ∧
    (CommRingOps.mul g1.a g1.b = g1.c) ∧
    (qsGateA1 g0 ≠ qsGateA1 g1) ∧
    (∀ uStar : BinExt320,
      CommRingOps.add (CommRingOps.add (qsGateA1 g0) uStar) (CommRingOps.add (qsGateA1 g0) uStar) =
        CommRingOps.zero ∧
      CommRingOps.add (CommRingOps.add (qsGateA1 g0) uStar) (CommRingOps.add (qsGateA1 g1) uStar) =
        CommRingOps.one ∧
      CommRingOps.add (CommRingOps.add (qsGateA1 g0) uStar) (CommRingOps.add (qsGateA1 g0) uStar) ≠
      CommRingOps.add (CommRingOps.add (qsGateA1 g0) uStar) (CommRingOps.add (qsGateA1 g1) uStar)) := by
  intro g0 g1
  have hA1_0 : qsGateA1 g0 = CommRingOps.zero := by
    unfold qsGateA1; simp only [g0, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero,
      LawfulCommRing.add_zero, LawfulCommRing.sub_zero]
  have hA1_1 : qsGateA1 g1 = CommRingOps.one := by
    unfold qsGateA1; simp only [g1, LawfulCommRing.one_mul, LawfulCommRing.mul_zero,
      LawfulCommRing.add_zero, LawfulCommRing.sub_zero]
  refine ⟨LawfulCommRing.zero_mul _, LawfulCommRing.one_mul _, ?_, fun uStar => ?_⟩
  · rw [hA1_0, hA1_1]; exact LawfulIntegralDomain.zero_ne_one
  · have heq0 : CommRingOps.add (CommRingOps.add (qsGateA1 g0) uStar) (CommRingOps.add (qsGateA1 g0) uStar) =
        CommRingOps.zero := binExt320_add_self _
    have heq1 : CommRingOps.add (CommRingOps.add (qsGateA1 g0) uStar) (CommRingOps.add (qsGateA1 g1) uStar) =
        CommRingOps.one := by
      rw [hA1_0, hA1_1, LawfulCommRing.zero_add,
          LawfulCommRing.add_comm uStar (CommRingOps.add CommRingOps.one uStar),
          LawfulCommRing.add_assoc, binExt320_add_self, LawfulCommRing.add_zero]
    refine ⟨heq0, heq1, ?_⟩
    rw [heq0, heq1]; exact LawfulIntegralDomain.zero_ne_one

/-! ## 3. Zero-Hash Homomorphic `MicroPaymentFolder` (`Ring71` / `Pikku` `R_{q_49}`) `K`-Fold Soundness -/

section MicroPaymentFold

/-- Integer lift ring `Z[X]/(f(X))` of degree `d` equipped with bilinear, commutative,
associative multiplication preserving divisibility by any modulus `q`. -/
structure FoldRing (d : Nat) where
  one : Fin d → Int
  rmul : (Fin d → Int) → (Fin d → Int) → (Fin d → Int)
  rmul_one_left : ∀ v k, rmul one v k = v k
  rmul_comm : ∀ x y k, rmul x y k = rmul y x k
  rmul_assoc : ∀ x y z k, rmul (rmul x y) z k = rmul x (rmul y z) k
  rmul_left_comm : ∀ x y z k, rmul x (rmul y z) k = rmul y (rmul x z) k
  rmul_add_left : ∀ x y z k, rmul (fun i => x i + y i) z k = rmul x z k + rmul y z k
  rmul_add_right : ∀ x y z k, rmul x (fun i => y i + z i) k = rmul x y k + rmul x z k
  rmul_sub_left : ∀ x y z k, rmul (fun i => x i - y i) z k = rmul x z k - rmul y z k
  rmul_sub_right : ∀ x y z k, rmul x (fun i => y i - z i) k = rmul x y k - rmul x z k
  dvd_rmul : ∀ (q : Int) (x v : Fin d → Int), (∀ k, q ∣ v k) → ∀ k, q ∣ rmul x v k

/-- Scalar integer instance `FoldRing 1`. -/
def scalarFoldRing : FoldRing 1 where
  one := fun _ => 1
  rmul := fun x y k => x k * y k
  rmul_one_left := fun v k => Int.one_mul (v k)
  rmul_comm := fun x y k => Int.mul_comm (x k) (y k)
  rmul_assoc := fun x y z k => Int.mul_assoc (x k) (y k) (z k)
  rmul_left_comm := fun x y z k => Int.mul_left_comm (x k) (y k) (z k)
  rmul_add_left := fun x y z k => Int.add_mul (x k) (y k) (z k)
  rmul_add_right := fun x y z k => Int.mul_add (x k) (y k) (z k)
  rmul_sub_left := fun x y z k => Int.sub_mul (x k) (y k) (z k)
  rmul_sub_right := fun x y z k => Int.mul_sub (x k) (y k) (z k)
  dvd_rmul := fun _ _ _ hv k => Int.dvd_mul_of_dvd_right (hv k)

def InfNormLe {d : Nat} (B : Nat) (v : Fin d → Int) : Prop := ∀ k : Fin d, (v k).natAbs ≤ B

def OpNormLe {d : Nat} (R : FoldRing d) (B_c : Nat) (c : Fin d → Int) : Prop :=
  ∀ (B : Nat) (v : Fin d → Int), InfNormLe B v → InfNormLe (B_c * B) (R.rmul c v)

abbrev ModVec (n d : Nat) : Type := Fin n → Fin d → Int

def ModInfNormLe {n d : Nat} (B : Nat) (w : ModVec n d) : Prop := ∀ l : Fin n, InfNormLe B (w l)
def vecSub {d : Nat} (x y : Fin d → Int) : Fin d → Int := fun k => x k - y k
def modZero {n d : Nat} : ModVec n d := fun _ _ => 0
def modSub {n d : Nat} (x y : ModVec n d) : ModVec n d := fun l k => x l k - y l k
def modScale {n d : Nat} (R : FoldRing d) (c : Fin d → Int) (x : ModVec n d) : ModVec n d :=
  fun l => R.rmul c (x l)

def matVec {kappa n d : Nat} (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int) (w : ModVec n d) : ModVec kappa d :=
  fun r k => qsumInt n (fun l => R.rmul (A r l) (w l) k)

def OpensMod {kappa n d : Nat} (q : Nat) (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int) (w : ModVec n d) (t : ModVec kappa d) : Prop :=
  ∀ (r : Fin kappa) (k : Fin d), (q : Int) ∣ (matVec R A w r k - t r k)

def foldModVec {n d : Nat} (R : FoldRing d) (K : Nat)
    (c : Fin K → Fin d → Int) (xs : Fin K → ModVec n d) : ModVec n d :=
  fun l k => qsumInt K (fun i => R.rmul (c i) (xs i l) k)

private theorem qsumInt_sub (n : Nat) (f g : Fin n → Int) :
    qsumInt n (fun i => f i - g i) = qsumInt n f - qsumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qsumInt, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega

private theorem qsumInt_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    qsumInt m (fun i => qsumInt n (fun j => f i j)) = qsumInt n (fun j => qsumInt m (fun i => f i j)) := by
  induction m with
  | zero => simp only [qsumInt]; exact (qsumInt_const n 0).symm.trans (by omega)
  | succ m ih => simp only [qsumInt]; rw [ih (fun i j => f i.castSucc j), ← qsumInt_add]

private theorem dvd_qsumInt (q : Int) (n : Nat) (f : Fin n → Int)
    (h : ∀ i : Fin n, q ∣ f i) : q ∣ qsumInt n f := by
  induction n with
  | zero => exact Int.dvd_zero q
  | succ n ih =>
    simp only [qsumInt]
    exact Int.dvd_add (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

private theorem qsumInt_natAbs_le : ∀ (n : Nat) (f : Fin n → Int),
    (qsumInt n f).natAbs ≤ qsum n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
    simp only [qsumInt, qsum]
    have htri := Int.natAbs_add_le (qsumInt m (fun i => f i.castSucc)) (f (Fin.last m))
    have ih := qsumInt_natAbs_le m (fun i => f i.castSucc)
    omega

private theorem rmul_qsumInt_right {d : Nat} (R : FoldRing d) (m : Nat)
    (x : Fin d → Int) (f : Fin m → Fin d → Int) (k : Fin d) :
    R.rmul x (fun idx => qsumInt m (fun i => f i idx)) k = qsumInt m (fun i => R.rmul x (f i) k) := by
  induction m with
  | zero =>
    have hs := R.rmul_sub_right x (fun _ => 0) (fun _ => 0) k
    have he : (fun _ : Fin d => (0 : Int) - (0 : Int)) = (fun _ => 0) := by funext _; omega
    rw [he] at hs; change R.rmul x (fun _ => 0) k = 0; omega
  | succ m ih =>
    simp only [qsumInt]
    rw [R.rmul_add_right x (fun idx => qsumInt m (fun i => f i.castSucc idx)) (f (Fin.last m)) k,
        ih (fun i => f i.castSucc)]

private theorem matVec_sub {kappa n d : Nat} (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int) (x y : ModVec n d) (r : Fin kappa) (k : Fin d) :
    matVec R A (modSub x y) r k = matVec R A x r k - matVec R A y r k := by
  unfold matVec modSub; rw [← qsumInt_sub]
  exact qsumInt_congr_fn (fun l => R.rmul_sub_right (A r l) (x l) (y l) k)

private theorem matVec_scale {kappa n d : Nat} (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int) (c : Fin d → Int) (w : ModVec n d)
    (r : Fin kappa) (k : Fin d) :
    matVec R A (modScale R c w) r k = R.rmul c (matVec R A w r) k := by
  unfold matVec modScale; rw [rmul_qsumInt_right]
  exact qsumInt_congr_fn (fun l => R.rmul_left_comm (A r l) c (w l) k)

private theorem matVec_foldModVec {kappa n d : Nat} (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int) (K : Nat)
    (c : Fin K → Fin d → Int) (ws : Fin K → ModVec n d) (r : Fin kappa) (k : Fin d) :
    matVec R A (foldModVec R K c ws) r k = foldModVec R K c (fun i => matVec R A (ws i)) r k := by
  unfold matVec foldModVec
  have h1 : qsumInt n (fun l => R.rmul (A r l) (fun idx => qsumInt K (fun i => R.rmul (c i) (ws i l) idx)) k) =
      qsumInt n (fun l => qsumInt K (fun i => R.rmul (c i) (R.rmul (A r l) (ws i l)) k)) := by
    apply qsumInt_congr_fn; intro l; rw [rmul_qsumInt_right]
    exact qsumInt_congr_fn (fun i => R.rmul_left_comm (A r l) (c i) (ws i l) k)
  rw [h1, qsumInt_comm]
  exact qsumInt_congr_fn (fun i => (rmul_qsumInt_right R n (c i) (fun l => R.rmul (A r l) (ws i l)) k).symm)

private theorem qsumInt_single_diff : ∀ {K : Nat} (f g : Fin K → Int) (j : Fin K),
    (∀ i : Fin K, i ≠ j → f i = g i) → qsumInt K f - qsumInt K g = f j - g j
  | 0, _, _, j, _ => nomatch j
  | m + 1, f, g, j, h => by
    simp only [qsumInt]
    by_cases hj : j = Fin.last m
    · subst hj
      have hhead : qsumInt m (fun i => f i.castSucc) = qsumInt m (fun i => g i.castSucc) := by
        apply qsumInt_congr_fn; intro i; apply h i.castSucc
        intro hc; have hv := congrArg Fin.val hc; dsimp [Fin.last] at hv; have := i.isLt; omega
      rw [hhead]; omega
    · have hjlt : j.val < m := by
        have := j.isLt
        by_cases hlt : j.val < m
        · exact hlt
        · exfalso; apply hj; exact Fin.ext (by dsimp [Fin.last]; omega)
      let j₀ : Fin m := ⟨j.val, hjlt⟩
      have hj_eq : j₀.castSucc = j := Fin.ext rfl
      have hlast : f (Fin.last m) = g (Fin.last m) := h (Fin.last m) (fun hc => hj hc.symm)
      have hih := qsumInt_single_diff (fun i => f i.castSucc) (fun i => g i.castSucc) j₀
        (fun i hi => h i.castSucc (fun hc => by
          have hv : i.castSucc.val = j.val := congrArg Fin.val hc
          exact hi (Fin.ext hv)))
      rw [hj_eq] at hih; omega

/-- **Zero-Hash Homomorphic Folding Correctness (`micro_fold_homomorphic`).** -/
theorem micro_fold_homomorphic {kappa n d : Nat} (q : Nat) (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int) (K : Nat)
    (c : Fin K → Fin d → Int) (ws : Fin K → ModVec n d) (ts : Fin K → ModVec kappa d)
    (hOpen : ∀ i : Fin K, OpensMod q R A (ws i) (ts i)) :
    OpensMod q R A (foldModVec R K c ws) (foldModVec R K c ts) := by
  intro r k; rw [matVec_foldModVec]; unfold foldModVec; rw [← qsumInt_sub]
  apply dvd_qsumInt; intro i; rw [← R.rmul_sub_right]
  exact R.dvd_rmul (q : Int) (c i) (fun idx => matVec R A (ws i) r idx - ts i r idx)
    (fun idx => hOpen i r idx) k

private theorem qsum_additive_budget : ∀ (K B_in B_c : Nat), 1 ≤ K →
    qsum K (fun i => if i.val = 0 then B_in else B_c * B_in) = B_in + (K - 1) * B_c * B_in
  | 0, _, _, hK => by omega
  | 1, B_in, _, _ => by simp [qsum]
  | m + 2, B_in, B_c, _ => by
    change qsum (m + 1) (fun i : Fin (m + 1) => if i.castSucc.val = 0 then B_in else B_c * B_in) +
        (if (Fin.last (m + 1)).val = 0 then B_in else B_c * B_in) =
      B_in + (m + 2 - 1) * B_c * B_in
    have hlast : (Fin.last (m + 1)).val ≠ 0 := by dsimp [Fin.last]; omega
    simp only [hlast, ↓reduceIte]
    have hhead : qsum (m + 1) (fun i : Fin (m + 1) => if i.castSucc.val = 0 then B_in else B_c * B_in) =
        qsum (m + 1) (fun i : Fin (m + 1) => if i.val = 0 then B_in else B_c * B_in) :=
      qsum_congr (fun _ => rfl)
    rw [hhead, qsum_additive_budget (m + 1) B_in B_c (by omega)]
    have h1 : (m + 2 - 1) * B_c * B_in = (m + 1 - 1) * B_c * B_in + B_c * B_in := by
      have hs : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hs, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

/-- **Strict Additive Infinity-Norm Triangle Bound (`micro_fold_additive_inf_bound`):**
`‖w_acc‖_∞ ≤ B_in + (K - 1) · B_c · B_in`. -/
theorem micro_fold_additive_inf_bound {n d : Nat} (R : FoldRing d)
    (K B_c B_in : Nat) (hK : 1 ≤ K)
    (c : Fin K → Fin d → Int) (ws : Fin K → ModVec n d)
    (hc0 : c ⟨0, hK⟩ = R.one)
    (hcOp : ∀ i : Fin K, 0 < i.val → OpNormLe R B_c (c i))
    (hwNorm : ∀ i : Fin K, ModInfNormLe B_in (ws i)) :
    ModInfNormLe (B_in + (K - 1) * B_c * B_in) (foldModVec R K c ws) := by
  intro l k; unfold foldModVec
  refine Nat.le_trans (qsumInt_natAbs_le K (fun i => R.rmul (c i) (ws i l) k)) ?_
  rw [← qsum_additive_budget K B_in B_c hK]
  apply qsum_le_qsum; intro i
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hK⟩ := Fin.ext hi; subst hi0
    simp only [↓reduceIte, hc0, R.rmul_one_left]; exact hwNorm ⟨0, hK⟩ l k
  · simp only [hi, ↓reduceIte]; exact hcOp i (by omega) B_in (ws i l) (hwNorm i l) k

private theorem not_dvd_of_natAbs_lt (q : Nat) (x : Int) (hx : x ≠ 0) (hlt : x.natAbs < q) :
    ¬ (q : Int) ∣ x := fun hd => by
  have hdNat : q ∣ x.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hle : q ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdNat
  omega

/-- **Zero-Hash `K`-Fold Two-Transcript Extraction & Module-SIS Soundness
(`micro_fold_sis_extraction`):**
Whenever `2 · (B_in + (K - 1) · B_c · B_in) < q`, two accepting transcripts `(c, z)` and `(c', z')`
differing at slot `j` extract a zero-wraparound relaxed opening, an exact witness opening under
invertible `c_j - c'_j`, and a short nonzero-mod-`q` Module-SIS dichotomy. -/
theorem micro_fold_sis_extraction {kappa n d : Nat} (q : Nat) (R : FoldRing d)
    (A : Fin kappa → Fin n → Fin d → Int)
    (K B_c B_in : Nat) (j : Fin K)
    (t : Fin K → ModVec kappa d) (c c' : Fin K → Fin d → Int) (z z' : ModVec n d)
    (hDiffOnlyJ : ∀ i : Fin K, i ≠ j → c i = c' i)
    (hAcc1 : OpensMod q R A z (foldModVec R K c t))
    (hAcc2 : OpensMod q R A z' (foldModVec R K c' t))
    (hz : ModInfNormLe (B_in + (K - 1) * B_c * B_in) z)
    (hz' : ModInfNormLe (B_in + (K - 1) * B_c * B_in) z')
    (hNoWrap : 2 * (B_in + (K - 1) * B_c * B_in) < q) :
    let B_acc := B_in + (K - 1) * B_c * B_in
    let dC := vecSub (c j) (c' j)
    let dZ := modSub z z'
    OpensMod q R A dZ (modScale R dC (t j)) ∧
    ModInfNormLe (2 * B_acc) dZ ∧
    (∀ l k, dZ l k ≠ 0 → ¬ (q : Int) ∣ dZ l k) ∧
    (∀ invDC : Fin d → Int,
      (∀ k, (q : Int) ∣ (R.rmul invDC dC k - R.one k)) →
      OpensMod q R A (modScale R invDC dZ) (t j)) ∧
    (∀ (wRef : ModVec n d) (B_dC : Nat),
      OpensMod q R A wRef (t j) → ModInfNormLe B_in wRef → OpNormLe R B_dC dC →
      2 * B_acc + B_dC * B_in < q →
      let sSis := modSub dZ (modScale R dC wRef)
      OpensMod q R A sSis modZero ∧
      ModInfNormLe (2 * B_acc + B_dC * B_in) sSis ∧
      ((∀ l k, dZ l k = R.rmul dC (wRef l) k) ∨ (∃ l k, ¬ (q : Int) ∣ sSis l k))) := by
  intro B_acc dC dZ
  have hRelOpen : OpensMod q R A dZ (modScale R dC (t j)) := by
    intro r k; rw [matVec_sub]
    have hDiffFold : foldModVec R K c t r k - foldModVec R K c' t r k = modScale R dC (t j) r k := by
      unfold foldModVec modScale dC vecSub
      rw [qsumInt_single_diff _ _ j (fun i hi => by rw [hDiffOnlyJ i hi]), R.rmul_sub_left]
    have hd := Int.dvd_sub (hAcc1 r k) (hAcc2 r k)
    have halg : matVec R A z r k - matVec R A z' r k - modScale R dC (t j) r k =
        (matVec R A z r k - foldModVec R K c t r k) -
        (matVec R A z' r k - foldModVec R K c' t r k) := by rw [← hDiffFold]; omega
    rw [halg]; exact hd
  have hRelNorm : ModInfNormLe (2 * B_acc) dZ := fun l k => by
    dsimp only [dZ, modSub]; have := hz l k; have := hz' l k
    have := Int.natAbs_sub_le (z l k) (z' l k); omega
  have hNoWrapDZ : ∀ l k, dZ l k ≠ 0 → ¬ (q : Int) ∣ dZ l k := fun l k hne =>
    not_dvd_of_natAbs_lt q (dZ l k) hne (Nat.lt_of_le_of_lt (hRelNorm l k) hNoWrap)
  refine ⟨hRelOpen, hRelNorm, hNoWrapDZ, ?_, ?_⟩
  · intro invDC hInv r k; rw [matVec_scale]
    have h1 : (q : Int) ∣ R.rmul invDC (fun idx => matVec R A dZ r idx - R.rmul dC (t j r) idx) k :=
      R.dvd_rmul (q : Int) invDC _ (fun idx => hRelOpen r idx) k
    rw [R.rmul_sub_right] at h1
    have h2 : (q : Int) ∣ R.rmul (t j r) (fun idx => R.rmul invDC dC idx - R.one idx) k :=
      R.dvd_rmul (q : Int) (t j r) _ hInv k
    rw [R.rmul_sub_right, R.rmul_comm (t j r) R.one, R.rmul_one_left,
        R.rmul_comm (t j r) (R.rmul invDC dC), R.rmul_assoc invDC dC (t j r)] at h2
    have hsum := Int.dvd_add h1 h2
    have halg : R.rmul invDC (matVec R A dZ r) k - t j r k =
        (R.rmul invDC (matVec R A dZ r) k - R.rmul invDC (R.rmul dC (t j r)) k) +
        (R.rmul invDC (R.rmul dC (t j r)) k - t j r k) := by omega
    rw [halg]; exact hsum
  · intro wRef B_dC hRef hwRef hOpDC hSisNoWrap sSis
    have hKer : OpensMod q R A sSis modZero := fun r k => by
      dsimp only [sSis, modZero]; rw [matVec_sub, matVec_scale, Int.sub_zero]
      have h2 : (q : Int) ∣ R.rmul dC (fun idx => matVec R A wRef r idx - t j r idx) k :=
        R.dvd_rmul (q : Int) dC _ (fun idx => hRef r idx) k
      rw [R.rmul_sub_right] at h2
      have halg : matVec R A dZ r k - R.rmul dC (matVec R A wRef r) k =
          (matVec R A dZ r k - modScale R dC (t j) r k) -
          (R.rmul dC (matVec R A wRef r) k - R.rmul dC (t j r) k) := by dsimp only [modScale]; omega
      rw [halg]; exact Int.dvd_sub (hRelOpen r k) h2
    have hSisNorm : ModInfNormLe (2 * B_acc + B_dC * B_in) sSis := fun l k => by
      dsimp only [sSis, modSub, modScale]; have := hRelNorm l k
      have := hOpDC B_in (wRef l) (hwRef l) k
      have := Int.natAbs_sub_le (dZ l k) (R.rmul dC (wRef l) k); omega
    refine ⟨hKer, hSisNorm, ?_⟩
    by_cases hEq : ∀ l k, dZ l k = R.rmul dC (wRef l) k
    · exact Or.inl hEq
    · refine Or.inr (Classical.byContradiction fun hno => hEq fun l k => ?_)
      refine Classical.byContradiction fun hne => hno ⟨l, k, ?_⟩
      exact not_dvd_of_natAbs_lt q (sSis l k) (by dsimp only [sSis, modSub, modScale]; omega)
        (Nat.lt_of_le_of_lt (hSisNorm l k) hSisNoWrap)

def q61Mersenne : Nat := 2 ^ 61 - 1
def p61Ring71 : Nat := 2 ^ 61 - 2 ^ 54 + 1
def q49Pikku : Nat := 2 ^ 49 - 2911
def ring71OpBoundStd128 : Nat := 124
def pikkuOpBound : Nat := 18

/-- **Deployed `K = 64` No-Wraparound Verification (`deployed_micro_fold_k64_no_wrap`).** -/
theorem deployed_micro_fold_k64_no_wrap :
    (70 * 74 ≤ 72 * 72 ∧ 52 + 72 = ring71OpBoundStd128) ∧
    (2 * (10 ^ 9 + (64 - 1) * ring71OpBoundStd128 * 10 ^ 9) < p61Ring71) ∧
    (2 * (10 ^ 9 + (64 - 1) * ring71OpBoundStd128 * 10 ^ 9) < q61Mersenne) ∧
    (2 * (10 ^ 8 + (64 - 1) * pikkuOpBound * 10 ^ 8) < q49Pikku) := by
  decide

private theorem qsumInt_forged_fold (K : Nat) (hK : 1 ≤ K) (w0 B_c B_in : Int) :
    qsumInt K (fun i => (if i.val = 0 then (1 : Int) else B_c) *
                        (if i.val = 0 then w0 else B_in)) =
      w0 + ((K - 1 : Nat) : Int) * (B_c * B_in) := by
  match K, hK with
  | 1, _ =>
    simp only [qsumInt]
    have h0 : (Fin.last 0).val = 0 := rfl
    simp only [h0, ↓reduceIte, Int.one_mul, Int.zero_add]; omega
  | m + 2, _ =>
    change qsumInt (m + 1) (fun i : Fin (m + 1) =>
        (if i.castSucc.val = 0 then (1 : Int) else B_c) *
        (if i.castSucc.val = 0 then w0 else B_in)) +
      (if (Fin.last (m + 1)).val = 0 then (1 : Int) else B_c) *
      (if (Fin.last (m + 1)).val = 0 then w0 else B_in) =
      w0 + ((m + 2 - 1 : Nat) : Int) * (B_c * B_in)
    have hlast : (Fin.last (m + 1)).val ≠ 0 := by dsimp [Fin.last]; omega
    simp only [hlast, ↓reduceIte]
    have hhead : qsumInt (m + 1) (fun i : Fin (m + 1) =>
        (if i.castSucc.val = 0 then (1 : Int) else B_c) *
        (if i.castSucc.val = 0 then w0 else B_in)) =
      qsumInt (m + 1) (fun i : Fin (m + 1) =>
        (if i.val = 0 then (1 : Int) else B_c) *
        (if i.val = 0 then w0 else B_in)) := qsumInt_congr_fn (fun _ => rfl)
    rw [hhead, qsumInt_forged_fold (m + 1) (by omega) w0 B_c B_in]
    have hcast : ((m + 2 - 1 : Nat) : Int) = ((m + 1 - 1 : Nat) : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]; omega

/-- **Negative Norm-Overflow Tooth (`tooth_unbounded_k_wraps_modulus_q`):**
At explicit out-of-budget fold count `K := q / (2 * B_c * B_in) + 2 > q / (2 * B_c * B_in)`,
modular wraparound mod `q` lets a forged out-of-range witness `w_0` (`B_in < |w_0|`) fold with
`K - 1` bounded witnesses into `w_acc = q ≡ 0 (mod q)` (norm `0` mod `q`). -/
theorem tooth_unbounded_k_wraps_modulus_q (q B_c B_in : Nat)
    (hBc : 1 ≤ B_c) (hBin : 1 ≤ B_in) (hRoom : 4 * B_c * B_in + 2 * B_in < q) :
    let K := q / (2 * B_c * B_in) + 2
    let hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.succ_pos _)
    q / (2 * B_c * B_in) < K ∧
    q < 2 * (B_in + (K - 1) * B_c * B_in) ∧
    ∃ (c w : Fin K → Int),
      c ⟨0, hK⟩ = 1 ∧
      (∀ i : Fin K, 0 < i.val → (c i).natAbs ≤ B_c) ∧
      B_in < (w ⟨0, hK⟩).natAbs ∧
      (∀ i : Fin K, 0 < i.val → (w i).natAbs ≤ B_in) ∧
      qsumInt K (fun i => c i * w i) = (q : Int) ∧
      qsumInt K (fun i => c i * w i) % (q : Int) = 0 ∧
      ∀ a : Int, (q : Int) ∣ (a * 0 - qsumInt K (fun i => c i * (a * w i))) := by
  intro K hK
  let S := B_c * B_in
  have hSpos : 1 ≤ S := Nat.mul_le_mul hBc hBin
  have h2S : 2 * B_c * B_in = 2 * S := by dsimp only [S]; rw [Nat.mul_assoc]
  have h4S : 4 * B_c * B_in = 4 * S := by dsimp only [S]; rw [Nat.mul_assoc]
  have h2Spos : 0 < 2 * S := by omega
  have hDivMod := Nat.div_add_mod q (2 * S)
  have hModLt : q % (2 * S) < 2 * S := Nat.mod_lt q h2Spos
  let M := (K - 1) * S
  have hK1 : K - 1 = q / (2 * S) + 1 := by
    dsimp only [K]; rw [h2S]; exact Nat.add_sub_cancel (q / (2 * S) + 1) 1
  have h2M_eq : 2 * M = 2 * S * (q / (2 * S)) + 2 * S := by
    dsimp only [M]
    rw [hK1, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (q / (2 * S)) (2 * S)]
  have h2M_gt : q < 2 * M := by omega
  have h2M_le : 2 * M ≤ q + 2 * S := by omega
  have hMLtQ : M < q := by omega
  have hOverflow : q < 2 * (B_in + (K - 1) * B_c * B_in) := by
    have hEqM : (K - 1) * B_c * B_in = M := by dsimp only [M, S]; rw [Nat.mul_assoc]
    rw [hEqM]; omega
  let w0 : Int := ((q - M : Nat) : Int)
  let c : Fin K → Int := fun i => if i.val = 0 then 1 else (B_c : Int)
  let w : Fin K → Int := fun i => if i.val = 0 then w0 else (B_in : Int)
  have hW0Gt : B_in < w0.natAbs := by dsimp only [w0]; rw [Int.natAbs_natCast]; omega
  have hSumQ : qsumInt K (fun i => c i * w i) = (q : Int) := by
    dsimp only [c, w]; rw [qsumInt_forged_fold K hK w0 (B_c : Int) (B_in : Int)]
    dsimp only [w0]
    have hCastM : ((K - 1 : Nat) : Int) * ((B_c : Int) * (B_in : Int)) = (M : Int) := by
      dsimp only [M, S]; simp only [Int.natCast_mul]
    rw [hCastM]; omega
  refine ⟨Nat.lt_add_of_pos_right (by decide), hOverflow, c, w, rfl, ?_, ?_, ?_, hSumQ, ?_, ?_⟩
  · intro i hi; have hne : i.val ≠ 0 := by omega
    dsimp only [c]; simp only [hne, ↓reduceIte, Int.natAbs_natCast]; exact Nat.le_refl _
  · simpa [w] using hW0Gt
  · intro i hi; have hne : i.val ≠ 0 := by omega
    dsimp only [w]; simp only [hne, ↓reduceIte, Int.natAbs_natCast]; exact Nat.le_refl _
  · rw [hSumQ, Int.emod_self]
  · intro a
    have hlin : qsumInt K (fun i => c i * (a * w i)) = a * qsumInt K (fun i => c i * w i) := by
      rw [← qsumInt_mul_left]; exact qsumInt_congr_fn (fun i => Int.mul_left_comm (c i) a (w i))
    rw [hlin, hSumQ, Int.mul_zero, Int.zero_sub]
    exact ⟨-a, by rw [Int.mul_comm a (q : Int), Int.mul_neg]⟩

/-- Concrete out-of-budget wraparound instantiations on `Pikku` (`q_49`) & `Ring71` (`q_61`, `p_61`). -/
theorem tooth_unbounded_k_wraps_pikku_q49_and_ring71_q61 :
    (q49Pikku / (2 * pikkuOpBound * 10 ^ 9) + 2 = 15639) ∧
    (q61Mersenne / (2 * ring71OpBoundStd128 * 10 ^ 12) + 2 = 9299) ∧
    (p61Ring71 / (2 * ring71OpBoundStd128 * 10 ^ 12) + 2 = 9227) ∧
    (4 * pikkuOpBound * 10 ^ 9 + 2 * 10 ^ 9 < q49Pikku) ∧
    (4 * ring71OpBoundStd128 * 10 ^ 12 + 2 * 10 ^ 12 < q61Mersenne) ∧
    (4 * ring71OpBoundStd128 * 10 ^ 12 + 2 * 10 ^ 12 < p61Ring71) := by
  decide

/-! ### The integer lift of `Ring71`: `Z[X]/Phi_71` as a `FoldRing 70`

`zcycMul n` multiplies coefficient vectors in `Z[X]/(X^n - 1)`. `zphiMul n` is `Z[X]/(1 + X + ... + X^n)`
in the power basis `c_0 .. c_{n-1}`: pad to `n + 1` coefficients, multiply cyclically, and subtract
coefficient `n` from the others (`X^n = -(1 + ... + X^(n-1))`), as `Phi71LnpLiteZk.mulPhi71` and the
Rust `Ring71Coeff` do at `n = 70`. `ring71FoldRing` is that ring at `n = 70`, `Z[X]/Phi_71(X)`.
Its product obeys `‖c v‖_∞ ≤ 2 ‖c‖_1 ‖v‖_∞` (`phi_opNormLe`), so a challenge of
`C_{t1, t2}` (`ring71::sample_chal71_split`) has operator bound `2 (t1 + 2 t2)`: `104 ≤ 124` for
`C_{30, 11}` (`Standard128`) and `92 ≤ 113` for `C_{28, 9}` (`Everyday80`). -/

private theorem qsumInt_ite_val : ∀ (n t : Nat) (f : Fin n → Int) (ht : t < n),
    qsumInt n (fun i => if i.val = t then f i else 0) = f ⟨t, ht⟩
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, t, f, ht => by
    show qsumInt n (fun i => if i.castSucc.val = t then f i.castSucc else 0)
        + (if (Fin.last n).val = t then f (Fin.last n) else 0) = f ⟨t, ht⟩
    rcases Nat.lt_or_ge t n with h | h
    · have ih := qsumInt_ite_val n t (fun i => f i.castSucc) h
      rw [ite_eq_right (show ¬ ((Fin.last n).val = t) by simp only [Fin.val_last]; omega), Int.add_zero]
      exact ih
    · have hz : ∀ i : Fin n, (if i.castSucc.val = t then f i.castSucc else 0) = 0 :=
        fun i => ite_eq_right (show ¬ (i.val = t) by have := i.isLt; omega)
      rw [qsumInt_congr_fn hz, qsumInt_const, Int.mul_zero, Int.zero_add,
        ite_eq_left (show (Fin.last n).val = t by simp only [Fin.val_last]; omega)]
      exact congrArg f (Fin.ext (show n = t by omega))

private theorem qsum_mul_right' (n : Nat) (f : Fin n → Nat) (c : Nat) :
    qsum n (fun i => f i * c) = qsum n f * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [qsum_succ, qsum_succ, ih (fun i => f i.castSucc), Nat.add_mul]

private theorem qsumInt_mul_right' (n : Nat) (f : Fin n → Int) (c : Int) :
    qsumInt n f * c = qsumInt n (fun i => f i * c) := by
  rw [Int.mul_comm, ← qsumInt_mul_left]
  exact qsumInt_congr_fn fun i => Int.mul_comm _ _

private theorem mul_qsumInt' (n : Nat) (c : Int) (f : Fin n → Int) :
    c * qsumInt n f = qsumInt n (fun i => c * f i) := (qsumInt_mul_left c n f).symm

/-- `(i + j) mod n = k` names `j` from `i` and `k`. -/
private theorem cyc_index (n i j k : Nat) (hi : i < n) (hj : j < n) (hk : k < n) :
    (i + j) % n = k ↔ j = (k + n - i) % n := by
  have e1 : (i + j) % n = if i + j < n then i + j else i + j - n := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : (k + n - i) % n = if k + n - i < n then k + n - i else k + n - i - n := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]
  split <;> split <;> (constructor <;> intro <;> omega)

private theorem cyc_idx_swap (n k i c : Nat) (hi : i < n) (hc : c < n) :
    ((k + n - c) % n + n - i) % n = ((k + n - i) % n + n - c) % n := by
  have h1 : (k + n - c) % n + n - i = (k + n - c) % n + (n - i) := by
    generalize (k + n - c) % n = A; omega
  have h2 : (k + n - i) % n + n - c = (k + n - i) % n + (n - c) := by
    generalize (k + n - i) % n = A; omega
  rw [h1, h2, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- The index `(k - i) mod n`. -/
def zcycIdx {n : Nat} (k i : Fin n) : Fin n := ⟨(k.val + n - i.val) % n, Nat.mod_lt _ k.pos⟩

theorem zcycIdx_swap {n : Nat} (k c i : Fin n) : zcycIdx (zcycIdx k c) i = zcycIdx (zcycIdx k i) c :=
  Fin.ext (cyc_idx_swap n k.val i.val c.val i.isLt c.isLt)

/-- Coefficient `k` of the product of `x` and `y` in `Z[X]/(X^n - 1)`. -/
def zcycMul (n : Nat) (x y : Fin n → Int) (k : Fin n) : Int :=
  qsumInt n (fun i => qsumInt n (fun j => if (i.val + j.val) % n = k.val then x i * y j else 0))

private theorem cyc_collapse_right {n : Nat} (i k : Fin n) (g : Fin n → Int) :
    qsumInt n (fun j => if (i.val + j.val) % n = k.val then g j else 0) = g (zcycIdx k i) := by
  have h : ∀ j : Fin n, (if (i.val + j.val) % n = k.val then g j else 0)
      = if j.val = (zcycIdx k i).val then g j else 0 := fun j => by
    have hiff := cyc_index n i.val j.val k.val i.isLt j.isLt k.isLt
    by_cases hj : j.val = (zcycIdx k i).val
    · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
    · rw [ite_eq_right (fun h' => hj (hiff.mp h')), ite_eq_right hj]
  exact (qsumInt_congr_fn h).trans (qsumInt_ite_val n _ g (zcycIdx k i).isLt)

private theorem cyc_collapse_left {n : Nat} (j k : Fin n) (g : Fin n → Int) :
    qsumInt n (fun i => if (i.val + j.val) % n = k.val then g i else 0) = g (zcycIdx k j) := by
  have h : ∀ i : Fin n, (if (i.val + j.val) % n = k.val then g i else 0)
      = if i.val = (zcycIdx k j).val then g i else 0 := fun i => by
    have hiff : (i.val + j.val) % n = k.val ↔ i.val = (zcycIdx k j).val := by
      rw [Nat.add_comm]; exact cyc_index n j.val i.val k.val j.isLt i.isLt k.isLt
    by_cases hi : i.val = (zcycIdx k j).val
    · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
    · rw [ite_eq_right (fun h' => hi (hiff.mp h')), ite_eq_right hi]
  exact (qsumInt_congr_fn h).trans (qsumInt_ite_val n _ g (zcycIdx k j).isLt)

/-- A product coefficient as one sum over the left factor: `(x y)_k = Σ_i x_i y_{k - i}`. -/
theorem zcycMul_eq_right {n : Nat} (x y : Fin n → Int) (k : Fin n) :
    zcycMul n x y k = qsumInt n (fun i => x i * y (zcycIdx k i)) := by
  unfold zcycMul
  exact qsumInt_congr_fn fun i => cyc_collapse_right i k (fun j => x i * y j)

/-- A product coefficient as one sum over the right factor: `(x y)_k = Σ_j x_{k - j} y_j`. -/
theorem zcycMul_eq_left {n : Nat} (x y : Fin n → Int) (k : Fin n) :
    zcycMul n x y k = qsumInt n (fun j => x (zcycIdx k j) * y j) := by
  unfold zcycMul
  rw [qsumInt_comm]
  exact qsumInt_congr_fn fun j => cyc_collapse_left j k (fun i => x i * y j)

theorem zcycMul_comm (n : Nat) (x y : Fin n → Int) (k : Fin n) : zcycMul n x y k = zcycMul n y x k := by
  unfold zcycMul
  rw [qsumInt_comm]
  exact qsumInt_congr_fn fun j => qsumInt_congr_fn fun i => by rw [Nat.add_comm, Int.mul_comm]

theorem zcycMul_assoc (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zcycMul n (zcycMul n x y) z k = zcycMul n x (zcycMul n y z) k := by
  rw [zcycMul_eq_left (zcycMul n x y) z k, zcycMul_eq_right x (zcycMul n y z) k]
  simp only [zcycMul_eq_right x y, zcycMul_eq_left y z, qsumInt_mul_right', mul_qsumInt']
  rw [qsumInt_comm n n (fun c i => x i * y (zcycIdx (zcycIdx k c) i) * z c)]
  exact qsumInt_congr_fn fun i => qsumInt_congr_fn fun c => by
    show x i * y (zcycIdx (zcycIdx k c) i) * z c = x i * (y (zcycIdx (zcycIdx k i) c) * z c)
    rw [zcycIdx_swap k c i, Int.mul_assoc]

theorem zcycMul_add_left (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zcycMul n (fun i => x i + y i) z k = zcycMul n x z k + zcycMul n y z k := by
  simp only [zcycMul_eq_left]
  rw [← qsumInt_add]
  exact qsumInt_congr_fn fun j => Int.add_mul _ _ _

theorem zcycMul_sub_left (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zcycMul n (fun i => x i - y i) z k = zcycMul n x z k - zcycMul n y z k := by
  simp only [zcycMul_eq_left]
  rw [← qsumInt_sub]
  exact qsumInt_congr_fn fun j => Int.sub_mul _ _ _

theorem zcycMul_const_left (n : Nat) (c : Int) (w : Fin n → Int) (k : Fin n) :
    zcycMul n (fun _ => c) w k = c * qsumInt n w := by
  rw [zcycMul_eq_left]
  exact qsumInt_mul_left c n w

theorem zcycMul_one_left (n : Nat) (w : Fin n → Int) (k : Fin n) :
    zcycMul n (fun i => if i.val = 0 then 1 else 0) w k = w k := by
  rw [zcycMul_eq_right]
  have h : ∀ i : Fin n, (if i.val = 0 then (1 : Int) else 0) * w (zcycIdx k i)
      = if i.val = 0 then w (zcycIdx k i) else 0 := fun i => by
    by_cases hi : i.val = 0 <;> simp [hi]
  rw [qsumInt_congr_fn h, qsumInt_ite_val n 0 _ k.pos]
  exact congrArg w (Fin.ext (show (k.val + n - 0) % n = k.val by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]))

/-- `|(x y)_k| ≤ ‖x‖_1 B` when every coefficient of `y` is at most `B` in absolute value. -/
theorem zcycMul_natAbs_le (n : Nat) (x y : Fin n → Int) (B : Nat) (hy : ∀ j, (y j).natAbs ≤ B)
    (k : Fin n) : (zcycMul n x y k).natAbs ≤ qsum n (fun i => (x i).natAbs) * B := by
  rw [zcycMul_eq_right]
  refine Nat.le_trans (qsumInt_natAbs_le n _) ?_
  rw [← qsum_mul_right']
  exact qsum_le_qsum fun i => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hy _)

/-- The coefficients `0 .. n - 1`, padded with a zero coefficient `n`. -/
def zpadTop (n : Nat) (x : Fin n → Int) : Fin (n + 1) → Int :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else 0

/-- Reduction modulo `1 + X + ... + X^n`: coefficient `n` is subtracted from the others. -/
def zredTop (n : Nat) (u : Fin (n + 1) → Int) : Fin n → Int :=
  fun k => u k.castSucc - u (Fin.last n)

/-- The product of `Z[X]/(1 + X + ... + X^n)` in the basis `1, X, ..., X^(n-1)`. -/
def zphiMul (n : Nat) (x y : Fin n → Int) : Fin n → Int :=
  zredTop n (zcycMul (n + 1) (zpadTop n x) (zpadTop n y))

theorem zpadTop_redTop (n : Nat) (u : Fin (n + 1) → Int) :
    zpadTop n (zredTop n u) = fun j => u j - u (Fin.last n) := by
  funext j
  by_cases h : j.val < n
  · show (if h : j.val < n then zredTop n u ⟨j.val, h⟩ else 0) = _
    rw [dite_eq_left h]
    rfl
  · have hj : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst hj
    show (if h : (Fin.last n).val < n then zredTop n u ⟨(Fin.last n).val, h⟩ else 0) = _
    rw [dite_eq_right h, Int.sub_self]

theorem zpadTop_add (n : Nat) (x y : Fin n → Int) :
    zpadTop n (fun i => x i + y i) = fun j => zpadTop n x j + zpadTop n y j := by
  funext j
  by_cases h : j.val < n <;> simp [zpadTop, h]

theorem zpadTop_sub (n : Nat) (x y : Fin n → Int) :
    zpadTop n (fun i => x i - y i) = fun j => zpadTop n x j - zpadTop n y j := by
  funext j
  by_cases h : j.val < n <;> simp [zpadTop, h]

/-- A multiple of `1 + X + ... + X^n` reduces to zero: padding a reduced factor changes nothing
after the next reduction. -/
theorem zredTop_cyc_absorb (n : Nat) (u w : Fin (n + 1) → Int) :
    zredTop n (zcycMul (n + 1) (zpadTop n (zredTop n u)) w) = zredTop n (zcycMul (n + 1) u w) := by
  funext k
  rw [zpadTop_redTop]
  unfold zredTop
  rw [zcycMul_sub_left, zcycMul_sub_left, zcycMul_const_left, zcycMul_const_left]
  omega

theorem zphiMul_comm (n : Nat) (x y : Fin n → Int) : zphiMul n x y = zphiMul n y x := by
  unfold zphiMul
  rw [show zcycMul (n + 1) (zpadTop n x) (zpadTop n y) = zcycMul (n + 1) (zpadTop n y) (zpadTop n x) from
    funext (zcycMul_comm (n + 1) _ _)]

theorem zphiMul_assoc (n : Nat) (x y z : Fin n → Int) :
    zphiMul n (zphiMul n x y) z = zphiMul n x (zphiMul n y z) := by
  have hc : ∀ a b : Fin (n + 1) → Int, zcycMul (n + 1) a b = zcycMul (n + 1) b a :=
    fun a b => funext (zcycMul_comm (n + 1) a b)
  have ha : ∀ a b c : Fin (n + 1) → Int,
      zcycMul (n + 1) (zcycMul (n + 1) a b) c = zcycMul (n + 1) a (zcycMul (n + 1) b c) :=
    fun a b c => funext (zcycMul_assoc (n + 1) a b c)
  unfold zphiMul
  rw [zredTop_cyc_absorb,
    hc (zpadTop n x) (zpadTop n (zredTop n (zcycMul (n + 1) (zpadTop n y) (zpadTop n z)))),
    zredTop_cyc_absorb, ha, hc (zpadTop n x) (zcycMul (n + 1) (zpadTop n y) (zpadTop n z))]

theorem zphiMul_add_left (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zphiMul n (fun i => x i + y i) z k = zphiMul n x z k + zphiMul n y z k := by
  unfold zphiMul zredTop
  rw [zpadTop_add, zcycMul_add_left, zcycMul_add_left]
  omega

theorem zphiMul_sub_left (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zphiMul n (fun i => x i - y i) z k = zphiMul n x z k - zphiMul n y z k := by
  unfold zphiMul zredTop
  rw [zpadTop_sub, zcycMul_sub_left, zcycMul_sub_left]
  omega

theorem zphiMul_add_right (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zphiMul n x (fun i => y i + z i) k = zphiMul n x y k + zphiMul n x z k := by
  rw [zphiMul_comm n x (fun i => y i + z i), zphiMul_add_left, zphiMul_comm n y x, zphiMul_comm n z x]

theorem zphiMul_sub_right (n : Nat) (x y z : Fin n → Int) (k : Fin n) :
    zphiMul n x (fun i => y i - z i) k = zphiMul n x y k - zphiMul n x z k := by
  rw [zphiMul_comm n x (fun i => y i - z i), zphiMul_sub_left, zphiMul_comm n y x, zphiMul_comm n z x]

theorem zphiMul_one_left (n : Nat) (v : Fin n → Int) (k : Fin n) :
    zphiMul n (fun i => if i.val = 0 then 1 else 0) v k = v k := by
  have hpad : zpadTop n (fun i : Fin n => if i.val = 0 then (1 : Int) else 0)
      = fun j => if j.val = 0 then 1 else 0 := by
    funext j
    by_cases h : j.val < n
    · show (if h : j.val < n then (if (⟨j.val, h⟩ : Fin n).val = 0 then (1 : Int) else 0) else 0) = _
      rw [dite_eq_left h]
    · show (if h : j.val < n then (if (⟨j.val, h⟩ : Fin n).val = 0 then (1 : Int) else 0) else 0) = _
      rw [dite_eq_right h, ite_eq_right (show ¬ (j.val = 0) by have := j.isLt; have := k.isLt; omega)]
  show zcycMul (n + 1) (zpadTop n (fun i : Fin n => if i.val = 0 then (1 : Int) else 0)) (zpadTop n v) k.castSucc
      - zcycMul (n + 1) (zpadTop n (fun i : Fin n => if i.val = 0 then (1 : Int) else 0)) (zpadTop n v) (Fin.last n)
      = v k
  rw [hpad, zcycMul_one_left, zcycMul_one_left]
  have h1 : zpadTop n v k.castSucc = v k := dite_eq_left k.isLt
  have h2 : zpadTop n v (Fin.last n) = 0 := dite_eq_right (by simp)
  rw [h1, h2, Int.sub_zero]

theorem zphiMul_dvd (n : Nat) (q : Int) (x v : Fin n → Int) (hv : ∀ k, q ∣ v k) (k : Fin n) :
    q ∣ zphiMul n x v k := by
  have hp : ∀ j, q ∣ zpadTop n v j := fun j => by
    unfold zpadTop
    split
    · exact hv _
    · exact Int.dvd_zero q
  have hc : ∀ m, q ∣ zcycMul (n + 1) (zpadTop n x) (zpadTop n v) m := fun m => by
    rw [zcycMul_eq_right]
    exact dvd_qsumInt q _ _ fun i => Int.dvd_mul_of_dvd_right (hp _)
  exact Int.dvd_sub (hc _) (hc _)

/-- **`Z[X]/(1 + X + ... + X^n)` as a fold ring.** -/
def phiFoldRing (n : Nat) : FoldRing n where
  one := fun i => if i.val = 0 then 1 else 0
  rmul := zphiMul n
  rmul_one_left := zphiMul_one_left n
  rmul_comm := fun x y k => congrFun (zphiMul_comm n x y) k
  rmul_assoc := fun x y z k => congrFun (zphiMul_assoc n x y z) k
  rmul_left_comm := fun x y z k => by
    rw [← zphiMul_assoc n x y z, zphiMul_comm n x y, zphiMul_assoc n y x z]
  rmul_add_left := zphiMul_add_left n
  rmul_add_right := zphiMul_add_right n
  rmul_sub_left := zphiMul_sub_left n
  rmul_sub_right := zphiMul_sub_right n
  dvd_rmul := fun q x v hv k => zphiMul_dvd n q x v hv k

/-- **The integer lift of `Ring71 = Z_p[X]/Phi_71(X)`**, coefficients `c_0 .. c_69`. -/
abbrev ring71FoldRing : FoldRing 70 := phiFoldRing 70

theorem zpadTop_l1 (n : Nat) (c : Fin n → Int) :
    qsum (n + 1) (fun i => (zpadTop n c i).natAbs) = qsum n (fun i => (c i).natAbs) := by
  rw [qsum_succ]
  have hl : zpadTop n c (Fin.last n) = 0 := dite_eq_right (by simp)
  rw [hl, Int.natAbs_zero, Nat.add_zero]
  exact qsum_congr fun i => congrArg Int.natAbs (show zpadTop n c i.castSucc = c i from dite_eq_left i.isLt)

/-- **The expansion factor of `Z[X]/(1 + X + ... + X^n)` is at most `2`**: `‖c v‖_∞ ≤ 2 ‖c‖_1 ‖v‖_∞`.
Each coefficient of the cyclic product is at most `‖c‖_1 ‖v‖_∞`, and the reduction subtracts one
from another. -/
theorem phi_opNormLe (n : Nat) (c : Fin n → Int) :
    OpNormLe (phiFoldRing n) (2 * qsum n (fun i => (c i).natAbs)) c := by
  intro B v hv k
  show (zphiMul n c v k).natAbs ≤ 2 * qsum n (fun i => (c i).natAbs) * B
  have hpv : ∀ j, (zpadTop n v j).natAbs ≤ B := fun j => by
    unfold zpadTop
    split
    · exact hv _
    · simp
  have h1 := zcycMul_natAbs_le (n + 1) (zpadTop n c) (zpadTop n v) B hpv k.castSucc
  have h2 := zcycMul_natAbs_le (n + 1) (zpadTop n c) (zpadTop n v) B hpv (Fin.last n)
  rw [zpadTop_l1] at h1 h2
  have h3 := Int.natAbs_sub_le (zcycMul (n + 1) (zpadTop n c) (zpadTop n v) k.castSucc)
    (zcycMul (n + 1) (zpadTop n c) (zpadTop n v) (Fin.last n))
  show (zcycMul (n + 1) (zpadTop n c) (zpadTop n v) k.castSucc
      - zcycMul (n + 1) (zpadTop n c) (zpadTop n v) (Fin.last n)).natAbs ≤ _
  rw [Nat.mul_assoc]
  omega

theorem OpNormLe.mono {d : Nat} {R : FoldRing d} {B B' : Nat} {c : Fin d → Int}
    (h : OpNormLe R B c) (hle : B ≤ B') : OpNormLe R B' c :=
  fun Bv v hv k => Nat.le_trans (h Bv v hv k) (Nat.mul_le_mul_right _ hle)

/-- **`C_{t1, t2}`** (`ring71::sample_chal71_split`): `t1` coefficients in `{-1, 1}`, `t2` in
`{-2, 2}`, the others `0`. -/
structure InShortChal (t1 t2 : Nat) {d : Nat} (c : Fin d → Int) : Prop where
  small : ∀ i, (c i).natAbs ≤ 2
  ones : qsum d (fun i => if (c i).natAbs = 1 then 1 else 0) = t1
  twos : qsum d (fun i => if (c i).natAbs = 2 then 1 else 0) = t2

theorem InShortChal.l1 {t1 t2 d : Nat} {c : Fin d → Int} (hc : InShortChal t1 t2 c) :
    qsum d (fun i => (c i).natAbs) = t1 + 2 * t2 := by
  rw [← hc.ones, ← hc.twos]
  have h : ∀ i, (c i).natAbs
      = (if (c i).natAbs = 1 then 1 else 0) + (if (c i).natAbs = 2 then 1 else 0) * 2 := fun i => by
    have := hc.small i
    split <;> split <;> omega
  rw [qsum_congr h, qsum_add, qsum_mul_right', Nat.mul_comm _ 2]

/-- A challenge of `C_{t1, t2}` has `OpNormLe ring71FoldRing (2 (t1 + 2 t2))`. -/
theorem ring71_chal_opNormLe (t1 t2 : Nat) (c : Fin 70 → Int) (hc : InShortChal t1 t2 c) :
    OpNormLe ring71FoldRing (2 * (t1 + 2 * t2)) c := by
  have h := phi_opNormLe 70 c
  rwa [hc.l1] at h

/-- `CHAL71_OP2_CEIL`, the `Everyday80` operator bound of `C_{28, 9}`. -/
def ring71OpBoundEveryday80 : Nat := 113

/-- **`C_{30, 11}` (`Standard128`) is within `ring71OpBoundStd128 = 124`**: `2 (30 + 22) = 104`. -/
theorem ring71_chal_30_11_opNormLe (c : Fin 70 → Int) (hc : InShortChal 30 11 c) :
    OpNormLe ring71FoldRing ring71OpBoundStd128 c :=
  (ring71_chal_opNormLe 30 11 c hc).mono (by decide)

/-- **`C_{28, 9}` (`Everyday80`) is within `113`**: `2 (28 + 18) = 92`. -/
theorem ring71_chal_28_9_opNormLe (c : Fin 70 → Int) (hc : InShortChal 28 9 c) :
    OpNormLe ring71FoldRing ring71OpBoundEveryday80 c :=
  (ring71_chal_opNormLe 28 9 c hc).mono (by decide)

/-- A member of `C_{30, 11}`: `+1` on coefficients `0 .. 29`, `-2` on `30 .. 40`. -/
def chal30_11Example : Fin 70 → Int := fun i => if i.val < 30 then 1 else if i.val < 41 then -2 else 0

theorem chal30_11Example_mem : InShortChal 30 11 chal30_11Example :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A member of `C_{28, 9}`: `-1` on coefficients `0 .. 27`, `+2` on `28 .. 36`. -/
def chal28_9Example : Fin 70 → Int := fun i => if i.val < 28 then -1 else if i.val < 37 then 2 else 0

theorem chal28_9Example_mem : InShortChal 28 9 chal28_9Example :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The deployed fold's norm budget over `Z[X]/Phi_71`** (`Standard128`): folding `K` instances
with `c_0 = 1` and `c_1 .. c_{K-1} ∈ C_{30, 11}` keeps `‖w_acc‖_∞ ≤ B_in + (K - 1) 124 B_in`. -/
theorem ring71_fold_inf_bound {n : Nat} (K B_in : Nat) (hK : 1 ≤ K)
    (c : Fin K → Fin 70 → Int) (ws : Fin K → ModVec n 70)
    (hc0 : c ⟨0, hK⟩ = ring71FoldRing.one)
    (hchal : ∀ i : Fin K, 0 < i.val → InShortChal 30 11 (c i))
    (hwNorm : ∀ i : Fin K, ModInfNormLe B_in (ws i)) :
    ModInfNormLe (B_in + (K - 1) * ring71OpBoundStd128 * B_in) (foldModVec ring71FoldRing K c ws) :=
  micro_fold_additive_inf_bound ring71FoldRing K ring71OpBoundStd128 B_in hK c ws hc0
    (fun i hi => ring71_chal_30_11_opNormLe (c i) (hchal i hi)) hwNorm

/-- The same over `C_{28, 9}` (`Everyday80`): `‖w_acc‖_∞ ≤ B_in + (K - 1) 113 B_in`. -/
theorem ring71_fold_inf_bound_everyday80 {n : Nat} (K B_in : Nat) (hK : 1 ≤ K)
    (c : Fin K → Fin 70 → Int) (ws : Fin K → ModVec n 70)
    (hc0 : c ⟨0, hK⟩ = ring71FoldRing.one)
    (hchal : ∀ i : Fin K, 0 < i.val → InShortChal 28 9 (c i))
    (hwNorm : ∀ i : Fin K, ModInfNormLe B_in (ws i)) :
    ModInfNormLe (B_in + (K - 1) * ring71OpBoundEveryday80 * B_in) (foldModVec ring71FoldRing K c ws) :=
  micro_fold_additive_inf_bound ring71FoldRing K ring71OpBoundEveryday80 B_in hK c ws hc0
    (fun i hi => ring71_chal_28_9_opNormLe (c i) (hchal i hi)) hwNorm

end MicroPaymentFold

end Dsig.Crypto.MicroVoleithAndFoldSound

#assert_std_axioms
  Dsig.Crypto.MicroVoleithAndFoldSound.qsGateCheck_eq_quad
  Dsig.Crypto.MicroVoleithAndFoldSound.qsVerifierB_eq_quad
  Dsig.Crypto.MicroVoleithAndFoldSound.quicksilver_complete
  Dsig.Crypto.MicroVoleithAndFoldSound.qsAccepts_iff_residual_zero
  Dsig.Crypto.MicroVoleithAndFoldSound.quicksilver_delta_root_bound_le_two
  Dsig.Crypto.MicroVoleithAndFoldSound.quicksilver_and_batch_soundness
  Dsig.Crypto.MicroVoleithAndFoldSound.quicksilver_binext320_soundness
  Dsig.Crypto.MicroVoleithAndFoldSound.qsMaskedMsg_eq_idealSim
  Dsig.Crypto.MicroVoleithAndFoldSound.quicksilver_vole_mask_hiding
  Dsig.Crypto.MicroVoleithAndFoldSound.reused_vole_mask_cancels_to_diff
  Dsig.Crypto.MicroVoleithAndFoldSound.quicksilver_binext320_vole_mask_hiding
  Dsig.Crypto.MicroVoleithAndFoldSound.tooth_reused_vole_mask_leaks_witness_xor
  Dsig.Crypto.MicroVoleithAndFoldSound.micro_fold_homomorphic
  Dsig.Crypto.MicroVoleithAndFoldSound.micro_fold_additive_inf_bound
  Dsig.Crypto.MicroVoleithAndFoldSound.micro_fold_sis_extraction
  Dsig.Crypto.MicroVoleithAndFoldSound.deployed_micro_fold_k64_no_wrap
  Dsig.Crypto.MicroVoleithAndFoldSound.tooth_unbounded_k_wraps_modulus_q
  Dsig.Crypto.MicroVoleithAndFoldSound.tooth_unbounded_k_wraps_pikku_q49_and_ring71_q61
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycIdx_swap
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_eq_right
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_eq_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_comm
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_assoc
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_add_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_sub_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_const_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_one_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zcycMul_natAbs_le
  Dsig.Crypto.MicroVoleithAndFoldSound.zpadTop_redTop
  Dsig.Crypto.MicroVoleithAndFoldSound.zpadTop_add
  Dsig.Crypto.MicroVoleithAndFoldSound.zpadTop_sub
  Dsig.Crypto.MicroVoleithAndFoldSound.zredTop_cyc_absorb
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_comm
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_assoc
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_add_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_sub_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_add_right
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_sub_right
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_one_left
  Dsig.Crypto.MicroVoleithAndFoldSound.zphiMul_dvd
  Dsig.Crypto.MicroVoleithAndFoldSound.zpadTop_l1
  Dsig.Crypto.MicroVoleithAndFoldSound.phi_opNormLe
  Dsig.Crypto.MicroVoleithAndFoldSound.OpNormLe.mono
  Dsig.Crypto.MicroVoleithAndFoldSound.InShortChal.l1
  Dsig.Crypto.MicroVoleithAndFoldSound.ring71_chal_opNormLe
  Dsig.Crypto.MicroVoleithAndFoldSound.ring71_chal_30_11_opNormLe
  Dsig.Crypto.MicroVoleithAndFoldSound.ring71_chal_28_9_opNormLe
  Dsig.Crypto.MicroVoleithAndFoldSound.chal30_11Example_mem
  Dsig.Crypto.MicroVoleithAndFoldSound.chal28_9Example_mem
  Dsig.Crypto.MicroVoleithAndFoldSound.ring71_fold_inf_bound
  Dsig.Crypto.MicroVoleithAndFoldSound.ring71_fold_inf_bound_everyday80
