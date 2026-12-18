import Dsig.Verifier.ArxCPosVal

/-! # The compiled receiver of `ArxCo` runs its proved reduction, positions phase included

* `positions_model`: when `ArxC.receive` accepts at the model instance over `E`, the whole
  reduction `ArxCPos.fullRed` (the outer zerocheck, then the positions phase) runs on the same
  challenges against the prover's messages (`ArxCPosRun.stratFull`), and its output claim
  (`ArxCPos.posOut`) is `ArxCPosRun.retOk` of the list the receiver returns.
* `receive_sound_full`: the count of `ArxCPos.fullRed_count` with acceptance "`ArxC.receive`
  accepts" and the true claims "the claims the receiver returns hold on the committed slot
  tables".
-/

namespace Dsig.Verifier.ArxCPosSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
  Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun Dsig.Verifier.ArxCPosModel Dsig.Verifier.ArxCPosVal
open Dsig.Compiler.ArxSkipSound (E qAt Rows FinOut Ctx skipZerocheck regOk finOut rv)
open Dsig.Spine.IntMulSound (Strat Red)
open Dsig.Compiler.ArxSkip (skipPoint pinPoint)
open Dsig.BinField (npow)

set_option autoImplicit false

/-- The outer zerocheck reads the prover's messages of tags `1 .. 3` only, where `stratFull` is
`stratOf`. -/
theorem skip_strat (env : Env E) (A B : Nat → Nat → Bool) (tab : Nat → Rows) (rs : List E) :
    (skipZerocheck (nV env.w) (vsOf env.w)).run (stratFull env A B) tab rs =
      (skipZerocheck (nV env.w) (vsOf env.w)).run (stratOf env (nV env.w) (nM env.w)) tab rs := by
  simp only [skipZerocheck, Red.comp, Dsig.Compiler.ArxSkipSound.pinRed, Dsig.Spine.IntMulSound.vzeroRed,
    Dsig.Compiler.ArxSkipSound.alphaRed, Dsig.Compiler.ArxSkipSound.vpowRed, Dsig.Compiler.ArxSkipSound.skipRed,
    Dsig.Compiler.ArxSkipSound.rowsRed, Dsig.Spine.IntMulSound.scRed, Dsig.Compiler.ArxSkipSound.finRed, Red.step]
  simp only [stratFull, show (1 : Nat) ≤ 3 from by decide, show (2 : Nat) ≤ 3 from by decide,
    show (3 : Nat) ≤ 3 from by decide, ite_true]

/-- **The positions phase's run**: on the challenges `γ`, `ρ` after the outer phase's `rs1`, with
the check value `posValS` zero (what `receive_val` gives when the receiver accepts), `posRed`
against `stratFull` ends in the outer claim, `γ`, `ρ` and the values. Hypotheses `hn0`, `hn1`,
`hnd`: the kernel contract of `ax_node`. -/
theorem pos_run (env : Env E) (A B : Nat → Nat → Bool)
    (hn0 : env.node 0 = zero) (hn1 : env.node 1 = one) (hnd : NodesDistinct env.node 4)
    (rs1 rho R : List E) (γ : E) (h1 : rs1.length = nOuter env.w) (h2 : rho.length = PP env.w)
    (hch : env.ch = rs1 ++ γ :: rho ++ R) (hz : posValS env A B = zero) :
    (ArxCPos.posRed (cfgOf env.w A B)).run (fun p => stratFull env A B (rs1 ++ p))
        (outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1) (γ :: rho) =
      some ⟨outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1, γ, rho,
        fun m => (valsL env A B).getD (ArxCPos.per (cfgOf env.w A B) * m) zero,
        fun m => (valsL env A B).getD (ArxCPos.per (cfgOf env.w A B) * m + 1) zero⟩ := by
  have hch' : env.ch = rs1 ++ (γ :: rho ++ R) := by rw [hch, List.append_assoc]
  have htk1 : env.ch.take (nOuter env.w) = rs1 := by rw [hch', ← h1, List.take_left]
  have hfoL : foL env A B = outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1 := by
    unfold foL; rw [htk1]
  have hgam : gamL env = γ := by
    unfold gamL chAt; rw [hch', ← h1]; simp [List.getD_eq_getElem?_getD]
  have hrhoL : rhoL env = rho := by
    apply List.ext_getElem
    · simp [rhoL, h2]
    · intro k hk1 hk2
      simp only [rhoL, List.getElem_map, List.getElem_range, chAt]
      rw [hch', List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show nOuter env.w + 1 + k - rs1.length = k + 1 by omega]
      simp [List.getElem?_append_left hk2, hk2]
  have htk : rho.take ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) = rho :=
    List.take_of_length_le (by rw [h2]; exact Nat.le_refl _)
  have h4 : (fun pref => (⟨stratFull env A B (rs1 ++ (γ :: pref)) 4⟩ : UniPoly E)) =
      coeffStrategy env.node (roundQ env 2 (1 + nV env.w + nM env.w) (rs1 ++ [γ])) (fun _ => 2)
        (ArxCPos.tgtC (cfgOf env.w A B) (outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1) γ) := by
    funext pref
    unfold stratFull
    rw [if_neg (by decide), if_pos rfl]
    have e1 : (rs1 ++ γ :: pref).take (nOuter env.w + 1) = rs1 ++ [γ] := by
      rw [← h1, List.take_length_add_append]; rfl
    have e2 : (rs1 ++ γ :: pref).take (nOuter env.w) = rs1 := by rw [← h1, List.take_left]
    have e3 : (rs1 ++ γ :: pref).getD (nOuter env.w) zero = γ := by rw [← h1]; simp [List.getD_eq_getElem?_getD]
    have e4 : (rs1 ++ γ :: pref).drop (nOuter env.w + 1) = pref := by
      rw [← h1, List.drop_length_add_append]; rfl
    rw [e1, e2, e3, e4]
  have hsc := cl_scRun (env := env) 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w) (by decide)
    (ArxCPos.tgtC (cfgOf env.w A B) (outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1) γ)
    (rs1 ++ [γ]) rho R (by simp [h1]) (by rw [hch]; simp) hn0 hn1 (fun i j hi hj h => hnd i j (by omega) (by omega) h)
  have h5 : stratFull env A B (rs1 ++ γ :: rho) 5 = valsL env A B := by
    unfold stratFull valsL
    rw [if_neg (by decide), if_neg (by decide)]
    have e : env.ch.take (nOuter env.w + 1 + PP env.w) = rs1 ++ γ :: rho := by
      rw [hch, List.append_assoc, show nOuter env.w + 1 + PP env.w = (rs1 ++ γ :: rho).length by simp [h1, h2]; omega,
        ← List.append_assoc, List.take_left]
    rw [e]
    rfl
  simp only [ArxCPos.posRed, Red.comp, ArxCPos.gamRed, Dsig.Compiler.ArxSkipSound.vpowRed, ArxCPos.tgtRed, Red.step,
    ArxCPos.posSc, Dsig.Spine.IntMulSound.scRed, ArxCPos.valRed, List.take_succ_cons, List.take_zero, List.headD_cons,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.singleton_append, List.append_nil, htk, h4, hsc,
    Option.map_some, h5]
  unfold ArxCPos.vCheck
  rw [if_pos]
  refine ⟨by rw [show (cfgOf env.w A B).vs.length = nM env.w from vsOf_length _]; simp [valsL], ?_⟩
  unfold posValS at hz
  rw [hfoL, hgam, hrhoL] at hz
  rw [h2, show (cfgOf env.w A B).vs.length = nM env.w from vsOf_length _]
  exact hz

theorem vec_app (X Y : List E) : vec (X ++ Y) X.length Y.length = Y :=
  vec_eq _ _ _ _ rfl fun k _ => getD_mid X Y k

/-- **The output claim of the run is the receiver's returned claims**: `posOut` of what the
positions phase leaves equals `retOk` of the list `receive_val` describes. -/
theorem posOut_ret (env : Env E) (A B : Nat → Nat → Bool)
    (rs1 rho R : List E) (γ : E) (h1 : rs1.length = nOuter env.w) (h2 : rho.length = PP env.w)
    (hch : env.ch = rs1 ++ γ :: rho ++ R) (pre : List E) :
    ArxCPos.posOut (cfgOf env.w A B) ⟨outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1, γ, rho,
        fun m => (valsL env A B).getD (ArxCPos.per (cfgOf env.w A B) * m) zero,
        fun m => (valsL env A B).getD (ArxCPos.per (cfgOf env.w A B) * m + 1) zero⟩ =
      retOk env.w A B (pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B) := by
  have hch' : env.ch = rs1 ++ (γ :: rho ++ R) := by rw [hch, List.append_assoc]
  have htk1 : env.ch.take (nOuter env.w) = rs1 := by rw [hch', ← h1, List.take_left]
  have hfoL : foL env A B = outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1 := by
    unfold foL; rw [htk1]
  have hrhoL : rhoL env = rho := by
    apply List.ext_getElem
    · simp [rhoL, h2]
    · intro k hk1 hk2
      simp only [rhoL, List.getElem_map, List.getElem_range, chAt]
      rw [hch', List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show nOuter env.w + 1 + k - rs1.length = k + 1 by omega]
      simp [List.getElem?_append_left hk2, hk2]
  obtain ⟨hFr, -, hFt, -⟩ := foL_facts env A B (by rw [hch]; simp; omega)
  rw [hfoL] at hFr hFt
  have hpl : (ptsL env (nV env.w) (min (nV env.w) 8)).length = nV env.w := ptsL_length _ _
  have hvl : (valsL env A B).length = ArxCPos.per (cfgOf env.w A B) * nM env.w := by simp [valsL]
  have hrl : (rhoL env).length = (cfgOf env.w A B).sa + (cfgOf env.w A B).hv := by simp [rhoL]; rfl
  have hokC : ArxCPos.okC (cfgOf env.w A B) (outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1)
      = true := by
    unfold ArxCPos.okC Dsig.Compiler.ArxSkipSound.rowOk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hFt, by rw [hFr, hpl]; rfl⟩, ?_⟩
    simp only [outOf, List.length_take, h1]
    show min (nV env.w - min (nV env.w) 8) (nOuter env.w) = nV env.w - min 8 (nV env.w)
    unfold nOuter; omega
  have hL : (pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B).length =
      pre.length + nV env.w + ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) +
        ArxCPos.per (cfgOf env.w A B) * nM env.w := by
    simp only [List.length_append, hpl, hrl, hvl]
  have hv1 : vec (pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B)
      ((pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B).length -
        ArxCPos.per (cfgOf env.w A B) * nM env.w) (ArxCPos.per (cfgOf env.w A B) * nM env.w) = valsL env A B := by
    rw [hL, ← hvl, show pre.length + nV env.w + ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) + (valsL env A B).length
      - (valsL env A B).length = (pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env).length by
        simp only [List.length_append, hpl, hrl]; omega, vec_app]
  have hv2 : vec (pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B)
      ((pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B).length -
        ArxCPos.per (cfgOf env.w A B) * nM env.w - ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv))
        ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) = rho := by
    rw [hL, show pre.length + nV env.w + ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) +
        ArxCPos.per (cfgOf env.w A B) * nM env.w - ArxCPos.per (cfgOf env.w A B) * nM env.w
        - ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) = (pre ++ ptsL env (nV env.w) (min (nV env.w) 8)).length by
        simp only [List.length_append, hpl]; omega,
      vec_prefix _ _ _ _ (by simp only [List.length_append, hpl, hrl]; omega)]
    have := vec_app (pre ++ ptsL env (nV env.w) (min (nV env.w) 8)) (rhoL env)
    rw [hrl] at this; rw [this, hrhoL]
  have hv3 : vec (pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B)
      ((pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B).length -
        ArxCPos.per (cfgOf env.w A B) * nM env.w - ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) - nV env.w)
        (nV env.w) = (outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf env.w A B)) rs1).r := by
    rw [hL, show pre.length + nV env.w + ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) +
        ArxCPos.per (cfgOf env.w A B) * nM env.w - ArxCPos.per (cfgOf env.w A B) * nM env.w
        - ((cfgOf env.w A B).sa + (cfgOf env.w A B).hv) - nV env.w = pre.length by omega,
      vec_prefix _ _ _ _ (by simp only [List.length_append, hpl, hrl]; omega),
      vec_prefix _ _ _ _ (by simp only [List.length_append, hpl]; omega), hFr]
    have := vec_app pre (ptsL env (nV env.w) (min (nV env.w) 8))
    rwa [hpl] at this
  unfold retOk ArxCPos.posOut
  simp only []
  rw [hv1, hv2, hv3, hokC, show (cfgOf env.w A B).vs.length = nM env.w from vsOf_length _]
  rw [h2, decide_eq_true (show PP env.w = (cfgOf env.w A B).sa + (cfgOf env.w A B).hv from rfl)]
  simp only [Bool.true_and]
  congr 1
  funext m
  congr

/-- **The compiled receiver runs the whole proved reduction.** When `ArxC.receive` accepts at the
model instance over `E`, on the challenges `rs` (then any `R`) and the prover's messages `P`, the
reduction `ArxCPos.fullRed` of the configuration the words give, with the committed slot tables
`A`, `B`, runs on `rs` against `stratFull` (the same messages) from the rows of those tables
(`tabC`) to a claim `q`, and the claim's truth (`posOut`) is `retOk` of the list the receiver
returns: the values it returns are the tables' extensions at the point it returns.

Hypotheses: `hp`, `hn0`, `hn1`, `hnd` are the kernel contract of `ax_pin_pt` and `ax_node` (as in
`ArxCModel.outer_model`; the skip points are `skipPoint` in the environment, the contract of
`ax_skip_pt`); `hok` is the compiled `wordsOk` the Rust caller runs before `receive`; `hrs` says
`rs` holds the reduction's challenges. -/
theorem positions_model (node pin : Nat → E) (w : UInt64 → UInt64) (P : List E → Nat → List E) (rs R : List E)
    (A B : Nat → Nat → Bool)
    (hp : ∀ i, i < 8 → pin i = pinPoint.getD i zero) (hn0 : node 0 = zero) (hn1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hok : ArxC.wordsOk (Wd w) = true)
    (hrs : rs.length = (ArxCPos.fullRed (cfgOf w A B)).N)
    (hacc : (ArxC.receive (H := Model (⟨node, skipPoint, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).ok = true) :
    ∃ q, (ArxCPos.fullRed (cfgOf w A B)).run (stratFull ⟨node, skipPoint, pin, w, P, []⟩ A B)
        (ArxCPos.tabC (cfgOf w A B)) rs = some q ∧
      ArxCPos.posOut (cfgOf w A B) q =
        retOk w A B (ArxC.receive (H := Model (⟨node, skipPoint, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).s := by
  have hN : rs.length = nOuter w + 1 + PP w := by
    rw [hrs, ArxCPos.fullRed_N]
    show (nV w - min 8 (nV w) + 1 + 1 + nV w) + (1 + PP w) = _
    unfold nOuter; omega
  obtain ⟨rs1, γ, rho, rfl, h1, h2⟩ : ∃ rs1 γ rho, rs = rs1 ++ γ :: rho ∧ rs1.length = nOuter w ∧
      rho.length = PP w := by
    refine ⟨rs.take (nOuter w), rs.getD (nOuter w) zero, rs.drop (nOuter w + 1), ?_, by simp; omega, by simp; omega⟩
    have h : nOuter w < rs.length := by omega
    conv => lhs; rw [← List.take_append_drop (nOuter w) rs]
    rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  obtain ⟨hv1, pre, hv2⟩ := receive_val (⟨node, skipPoint, pin, w, P, rs1 ++ γ :: rho ++ R⟩ : Env E) A B hok rfl
    (by show nOuter w + 1 + PP w ≤ (rs1 ++ γ :: rho ++ R).length; simp; omega)
  rw [hv1, Bool.and_eq_true] at hacc
  obtain ⟨hout, hz⟩ := hacc
  replace hz := @of_decide_eq_true _ (Classical.propDecidable _) hz
  have hrs1 : rs1.length = nV w - min (nV w) 8 + 2 + nV w := by rw [h1]; unfold nOuter; omega
  have hrun := (outer_model (⟨node, skipPoint, pin, w, P, rs1 ++ γ :: rho ++ R⟩ : Env E) rfl hp hn0 hn1 hnd hok
    ⟨[], 0, 0, true⟩ ⟨rfl, rfl⟩ rfl (by simp) rs1 (γ :: rho ++ R) hrs1 (by simp) (ArxCPos.tabC (cfgOf w A B))).1 hout
  have hsk : (skipZerocheck (cfgOf w A B).V (cfgOf w A B).vs).run (stratFull ⟨node, skipPoint, pin, w, P, []⟩ A B)
      (ArxCPos.tabC (cfgOf w A B)) rs1 = some (outOf (⟨node, skipPoint, pin, w, P, rs1 ++ γ :: rho ++ R⟩ : Env E)
        (nV w) (nM w) (ArxCPos.tabC (cfgOf w A B)) rs1) :=
    (skip_strat ⟨node, skipPoint, pin, w, P, []⟩ A B _ rs1).trans hrun
  have hNs : (skipZerocheck (cfgOf w A B).V (cfgOf w A B).vs).N = rs1.length := by
    rw [Dsig.Compiler.ArxSkipSound.skipZerocheck_N, h1]; rfl
  refine ⟨_, ?_, (posOut_ret (⟨node, skipPoint, pin, w, P, rs1 ++ γ :: rho ++ R⟩ : Env E) A B rs1 rho R γ h1 h2 rfl
    pre).trans ?_⟩
  · show ((skipZerocheck (cfgOf w A B).V (cfgOf w A B).vs).comp (ArxCPos.posRed (cfgOf w A B))).run _ _ _ = _
    simp only [Red.comp]
    rw [hNs, List.take_left, List.drop_left, hsk]
    exact pos_run (⟨node, skipPoint, pin, w, P, rs1 ++ γ :: rho ++ R⟩ : Env E) A B hn0 hn1 hnd rs1 rho R γ h1 h2
      rfl hz
  · rw [hv2]

/-- **Soundness of the compiled ArxCo receiver, counted, positions phase included.** For
statement words `w` the compiled `ArxC.wordsOk` accepts and committed slot tables `A`, `B`
(sub-slot A and B of each part) whose rows `tabC` do not all satisfy `A ∧ B = C`
(`regOk (vsOf w) (tabC …) = false`), and any prover messages `P`: among the challenge tuples
`rs` of length `N₁ + 1 + (sa + hv)` drawn from a duplicate-free list `S`, those on which
**`ArxC.receive` accepts** at the model (the challenges `rs`, then any `R`) and **the claims it
returns hold on the committed tables** (`retOk` of its result list: each returned value is the
table's extension at the returned point) are at most a
`((V - d) + (M - 1) + 255 + 3V + (3M - 1) + 2 (sa + hv)) / |S|` fraction.

The theorem is about `ArxC.receive`, the definition the native receiver runs, at the model
instance. Hypotheses, and who discharges them: `hp`, `hn0`, `hn1`, `hnd` are the kernel contract
of `ax_pin_pt` and `ax_node` (`arx::lean::tests::the_kernels_return_the_lean_constants`; the
skip points are `skipPoint` in the environment, the contract of `ax_skip_pt`); `hok` is the
compiled `wordsOk` the Rust caller runs before `receive`; `hS` is the challenge set; `ht` is the
case the count is about. Not covered: Fiat–Shamir, the hiding mode, and that the committed
tables are the ones the commitment opens (the caller's claims on `A`, `B`). -/
theorem receive_sound_full (node pin : Nat → E) (w : UInt64 → UInt64) (P : List E → Nat → List E) (R : List E)
    (A B : Nat → Nat → Bool)
    (hp : ∀ i, i < 8 → pin i = pinPoint.getD i zero) (hn0 : node 0 = zero) (hn1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hok : ArxC.wordsOk (Wd w) = true)
    (S : List E) (hS : S.Nodup) (ht : regOk (vsOf w) (ArxCPos.tabC (cfgOf w A B)) = false) :
    ((tuples S (nOuter w + (1 + ((cfgOf w A B).sa + (cfgOf w A B).hv)))).filter (fun rs =>
        (ArxC.receive (H := Model (⟨node, skipPoint, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).ok &&
          retOk w A B (ArxC.receive (H := Model (⟨node, skipPoint, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).s)).length
        * S.length
      ≤ (((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) +
          ((3 * nM w - 1) + 2 * ((cfgOf w A B).sa + (cfgOf w A B).hv)))
        * S.length ^ (nOuter w + (1 + ((cfgOf w A B).sa + (cfgOf w A B).hv))) := by
  have hc := ArxCPos.fullRed_count (cfgOf w A B) (cfg_wf w hok A B) S hS
    (stratFull ⟨node, skipPoint, pin, w, P, []⟩ A B) ht
  have hN : (ArxCPos.fullRed (cfgOf w A B)).N = nOuter w + (1 + ((cfgOf w A B).sa + (cfgOf w A B).hv)) := by
    rw [ArxCPos.fullRed_N]; rfl
  rw [hN, show (cfgOf w A B).vs.length = nM w from vsOf_length w] at hc
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun rs hrs hacc => ?_)) hc
  have hlen := tuples_length S _ rs hrs
  simp only [Bool.and_eq_true] at hacc
  obtain ⟨q, hq, hpo⟩ := positions_model node pin w P rs R A B hp hn0 hn1 hnd hok (by rw [hlen, hN]) hacc.1
  unfold Red.accepts
  rw [hq]
  exact hpo.trans hacc.2

#assert_std_axioms skip_strat pos_run vec_app posOut_ret positions_model receive_sound_full

end Dsig.Verifier.ArxCPosSound
