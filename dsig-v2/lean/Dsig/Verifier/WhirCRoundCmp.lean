-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCRound
import Dsig.Verifier.WhirCCmp
import Dsig.Verifier.WhirCCmpOpen

/-! # The last round of the compiled WHIR verifier's checks, its leaves without their pivot values

`rnd_roundCheck_cmp`: what `roundCheck` establishes and leaves on the scratch lists in the last
round after the first, in the hash mode that sends that round's leaves without their pivot values
(`cmpCheck`).
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)
variable (E : List F) (Wd : List UInt64)

/-- `rnd_tail` in the last round after the first, its leaves without their pivot values: when it
ends live, `cmpCheck` did, and the claim and the weights' sum were pushed. -/
theorem rndc_tail (ra fb i cb qb nq : UInt64) (sigma wacc : V W words claims pf) (t : Tok F Dg S)
    (h1 : ¬ i + 1 < nRounds (V W words claims pf)) (hi0 : i ≠ 0)
    (hcmp : compressed (V W words claims pf) = true)
    (hl : (rnd_tail W words claims pf ra fb i cb qb nq sigma wacc t).err = 0) :
    (cmpCheck (H := V W words claims pf) fb i cb qb nq t).err = 0
      ∧ rnd_tail W words claims pf ra fb i cb qb nq sigma wacc t
        = pushM (pushM (cmpCheck (H := V W words claims pf) fb i cb qb nq t) (toF sigma)) (toF wacc) := by
  have h2 : ¬ (i == 0 || !compressed (V W words claims pf)) = true := by
    rw [hcmp]; simpa using hi0
  unfold rnd_tail at hl ⊢
  rw [ite_eq_right h1, ite_eq_right h2] at hl ⊢
  exact rnd_dead W words claims pf _ _ hl

/-- **The last round's checks, its leaves sent without their pivot values.** As `rnd_roundCheck`,
for the last round after the first in the hash mode that sends the last round's leaves without
their pivot values: the proof-of-work word's low bits are zero, the lists only grew and have room,
and the scratch list ends with the claim after the round's sum-check and mask steps and the old
weights' sum. -/
theorem rnd_roundCheck_cmp (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true)
    (c0 w0 ra fb i : UInt64) (t : Tok F Dg S) (pre xs : List F) (wpre ys : List UInt64) (σ wacc : F)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (hs : t.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc])
    (hws : t.ws = wpre ++ Wd ++ ys) (hwcap : t.ws.length < cap)
    (hc0 : c0.toNat = pre.length) (hw0 : w0.toNat = wpre.length)
    (hra : ra.toNat = pre.length + E.length)
    (hfb : fb.toNat = pre.length + E.length + (rAllOf words E).length)
    (hi : i.toNat < nR words)
    (hlast : ¬ i.toNat + 1 < nR words) (hi0 : i ≠ 0) (hcmp : compressed (V W words claims pf) = true)
    (hl : (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).err = 0) :
    pwOf words Wd i.toNat = 0
      ∧ ∃ (xs' : List F) (ys' : List UInt64),
        (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).s
            = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs'
                ++ [sigmaAfter W words pf E i.toNat σ, wacc]
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws = wpre ++ Wd ++ ys'
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws.length < cap
        ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).s.length < cap
        ∧ (t.ds.length = t.ws.length →
          CmpBindsAt W words claims pf E Wd i (fun j => (qsOf words Wd i.toNat).getD j 0) (qsOf words Wd i.toNat).length
          ∧ (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ds.length
            = (roundCheck (H := V W words claims pf) c0 w0 ra fb i t).ws.length) := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨hpw, he⟩ := rnd_unfold W words claims pf c0 w0 ra fb i t hl
  rw [he] at hl ⊢
  clear he
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨k1, _, _, _, _⟩ := hk i.toNat hi
  have hi54 : i.toNat ≤ 54 := by omega
  have hfitE := rnd_E_fit words E hE i.toNat hi
  have hfitW := rnd_W_fit words Wd hWd i.toNat hi
  have hwl : t.ws.length = wpre.length + Wd.length + ys.length := by
    rw [hws]; simp only [List.length_append]
  have hsl : t.s.length = pre.length + E.length + (rAllOf words E).length + (finOf W words pf).length + xs.length + 2 := by
    rw [hs]; simp only [List.length_append, List.length_cons, List.length_nil]
  have hwb : (wbOf (V W words claims pf) w0 i).toNat = wpre.length + wbN words 0 i.toNat := by
    rw [wbOf_nat W words claims pf hw w0 i (by omega) (by omega), hw0, rnd_wbN]
  have hpw0 : pwOf words Wd i.toNat = 0 := by
    refine rnd_pw words Wd i.toNat _ (fun hg1 => ?_) hpw
    rw [hwb, hws, rnd_getD_mid _ _ _ _ _ (by omega)]
  obtain ⟨hlc, e⟩ := rndc_tail W words claims pf _ _ _ _ _ _ _ _ _
    (mt (lay_next W words claims pf i hi54).1 hlast) hi0 hcmp hl
  rw [e] at hl ⊢
  clear e
  obtain ⟨hl2, _, ⟨xs2, hs3⟩, ⟨ys3, zs3, hws3, hds3, hyz3⟩, hwc3⟩ := cmpCheck_frame W words claims pf _ _ _ _ _ _ hlc
  obtain ⟨hs2, ⟨ys2, hws2⟩, hwc2, hda2, hqb, hnq, hq5, hq⟩ := rnd_queries W words claims pf Wd hw i _ t
    (rnd_t1 W words claims pf w0 i t) (rnd_t2 W words claims pf w0 i t) wpre ys hWd hws hwcap hi hwb rfl rfl hl2
  obtain ⟨hp2, hl1, hcap2⟩ := pushM_pushed hl
  obtain ⟨hp1, _, _⟩ := pushM_pushed hl1
  have hroom := (pushM_live hl1).2.1
  have hcapt : t.s.length < cap := by
    rw [hs3, hs2, List.length_append] at hroom; omega
  have hcb : (cbOf (V W words claims pf) c0 i).toNat = pre.length + eb words i.toNat := by
    rw [cbOf_nat W words claims pf hw c0 i (by omega) (by omega), hc0, rnd_cbN]
  have hsa : t.s = pre ++ E ++ (rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc]) := by
    rw [hs]; simp only [List.append_assoc]
  have hsig : toF (rnd_sig W words claims pf i (cbOf (V W words claims pf) c0 i) t
      (top (H := V W words claims pf) t 2)) = sigmaAfter W words pf E i.toNat σ := by
    rw [rnd_sig_model W words claims pf E i _ t _ pre.length hi54 k1 hcb (by omega) (fun j hj => by
      rw [hsa]
      exact rnd_getD_mid _ _ _ _ _ (by unfold coinsN at hfitE; omega)),
      rnd_top_two W words claims pf t _ σ wacc hs hcapt]
  have hwacc : toF (top (H := V W words claims pf) t 1) = wacc :=
    top_one W words claims pf t (pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs ++ [σ]) wacc
      (by rw [hs]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hcapt
  refine ⟨hpw0, xs ++ [σ, wacc] ++ xs2, ys ++ (ys2 ++ ys3), ?_, ?_, ?_, hcap2, fun hd => ?_⟩
  · rw [hp2.s, hp1.s, hs3, hs2, hs, hsig, hwacc]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [hp2.ws, hp1.ws, hws3, hws2, hws]; simp only [List.append_assoc]
  · rw [hp2.ws, hp1.ws]
    rcases hwc3 with h | h
    · exact h
    · rw [h]; exact hwc2
  · refine ⟨?_, ?_⟩
    · have hfit' : eb words i.toNat + kN words i.toNat ≤ E.length := by unfold coinsN at hfitE; omega
      have hFl := rnd_fin_length W words pf
      have hRl := rnd_rAll_length words E
      have hsb : t.s = pre ++ (E ++ (rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc])) := by
        rw [hs]; simp only [List.append_assoc]
      have hsf : t.s = (pre ++ E ++ rAllOf words E) ++ finOf W words pf ++ (xs ++ [σ, wacc]) := by
        rw [hs]; simp only [List.append_assoc]
      exact cmpCheck_binds W words claims pf E Wd hW hw _ i _ _ _ _ hi
        (by rw [hcb, hs2]; omega)
        (by
          rw [hs2, hcb, hsb, rnd_sl_shift, sl_append_left _ _ _ _ hfit']
          exact (lay_map_getD_sl _ _ _ _ hfit').symm)
        (by rw [hfb, hs2]; omega)
        (by
          rw [hs2, hsf]
          exact sl_mid _ _ _ _ _ (by rw [hfb]; simp only [List.length_append]) hFl.symm)
        hnq (by omega) (by omega) hwc2 (hda2 hd) (fun j hj => hq j (by omega)) hlc
    · have := hda2 hd
      rw [hp2.ds, hp1.ds, hds3, hp2.ws, hp1.ws, hws3]
      simp only [List.length_append]
      omega

end model

#assert_std_axioms rnd_roundCheck_cmp

end Dsig.Verifier.WhirCModel
