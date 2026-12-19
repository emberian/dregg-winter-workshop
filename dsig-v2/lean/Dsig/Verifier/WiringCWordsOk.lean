import Dsig.Verifier.WiringCWords
import Dsig.Tactics.StdAxioms

/-! # The compiled `wordsOk` decides `WordsOk`

`WiringC.wordsOk` (`sw_words_ok`) is the check the receiver runs on a statement's words before the
compiled evaluator reads them; `wordsOk_iff` says it accepts exactly the words that satisfy
`WiringCWords.WordsOk`, the hypothesis every theorem about the compiled wiring code takes
(`WiringCEval.evalAt_weight_eq`, `evalAt_mle`, `WiringCRunSound.receive_sound`,
`WiringCEnd.receive_sound_ops`). The check reads the counts first and the offsets after them, so
each word it reads is at the index `decode` reads (`hdr_offs`). -/

namespace Dsig.Verifier.WiringCWordsOk

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringCWords
open Dsig.Piop

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F] {env : Env F}

/-- The counts the offsets need: the six lists below `2 ^ 32`, the strided copies, strided zeros
and slices each below `2 ^ 16`. -/
def Hdr (w : UInt64 → UInt64) : Prop :=
  (∀ k, k < 6 → cntN w k < 2 ^ 32) ∧ cntN w 6 < 2 ^ 16 ∧ cntN w 7 < 2 ^ 16 ∧ cntN w 8 < 2 ^ 16

theorem hdr_cnt {w : UInt64 → UInt64} (h : Hdr w) (k : Nat) (hk : k < 9) : cntN w k < 2 ^ 32 := by
  obtain ⟨h6, a, b, c⟩ := h
  by_cases hk6 : k < 6
  · exact h6 k hk6
  · rcases (by omega : k = 6 ∨ k = 7 ∨ k = 8) with rfl | rfl | rfl <;> omega

/-- The offsets of the slices' records and of the family count are the words' (`oSlN`, `oFmN`). -/
theorem hdr_offs (h : Hdr env.w) :
    (oSl (Model env)).toNat = oSlN env.w ∧ (oFm (Model env)).toNat = oFmN env.w ∧ oFmN env.w < 2 ^ 40 := by
  have c0 := hdr_cnt h 0 (by decide); have c1 := hdr_cnt h 1 (by decide); have c2 := hdr_cnt h 2 (by decide)
  have c3 := hdr_cnt h 3 (by decide); have c4 := hdr_cnt h 4 (by decide); have c5 := hdr_cnt h 5 (by decide)
  have d6 := hdr_cnt h 6 (by decide); have d7 := hdr_cnt h 7 (by decide); have d8 := hdr_cnt h 8 (by decide)
  obtain ⟨-, c6, c7, c8⟩ := h
  have h1 : (oFx (Model env)).toNat = oFxN env.w := off_step (o := 10) rfl 2 0 (by decide) (by decide) c0
  have h2 : (oWc (Model env)).toNat = oWcN env.w :=
    off_step h1 2 1 (by decide) (by simp only [UInt64.reduceToNat]; unfold oFxN; omega) c1
  have h3 : (oFw (Model env)).toNat = oFwN env.w :=
    off_step h2 2 2 (by decide) (by simp only [UInt64.reduceToNat]; unfold oWcN oFxN; omega) c2
  have h4 : (oSc (Model env)).toNat = oScN env.w :=
    off_step h3 2 3 (by decide) (by simp only [UInt64.reduceToNat]; unfold oFwN oWcN oFxN; omega) c3
  have h5 : (oSf (Model env)).toNat = oSfN env.w :=
    off_step h4 3 4 (by decide) (by simp only [UInt64.reduceToNat]; unfold oScN oFwN oWcN oFxN; omega) c4
  have h6 : (oSt (Model env)).toNat = oStN env.w :=
    off_step h5 3 5 (by decide) (by simp only [UInt64.reduceToNat]; unfold oSfN oScN oFwN oWcN oFxN; omega) c5
  have h7 : (oSz (Model env)).toNat = oSzN env.w :=
    off_step h6 6 6 (by decide) (by simp only [UInt64.reduceToNat]; unfold oStN oSfN oScN oFwN oWcN oFxN; omega)
      d6
  have h8 : (oSl (Model env)).toNat = oSlN env.w :=
    off_step h7 4 7 (by decide) (by simp only [UInt64.reduceToNat]; unfold oSzN oStN oSfN oScN oFwN oWcN oFxN; omega)
      d7
  have h9 : (oFm (Model env)).toNat = oFmN env.w :=
    off_step h8 4 8 (by decide)
      (by simp only [UInt64.reduceToNat]; unfold oSlN oSzN oStN oSfN oScN oFwN oWcN oFxN; omega) d8
  refine ⟨h8, h9, ?_⟩
  unfold oFmN oSlN oSzN oStN oSfN oScN oFwN oWcN oFxN cntN at *; omega

theorem famCount_hdr (h : Hdr env.w) : (famCount (Model env)).toNat = famN env.w :=
  rd_toNat _ _ (hdr_offs h).2.1

theorem nTab_hdr (h : Hdr env.w) : (nTab (Model env)).toNat = nTabN env.w := by
  obtain ⟨-, e, b⟩ := hdr_offs h
  exact rd_toNat _ _ (by rw [u_add (by rw [e]; simp only [UInt64.reduceToNat]; omega), e]; rfl)

theorem oFr_hdr (h : Hdr env.w) (hn : nTabN env.w < 2 ^ 10) :
    (oFr (Model env)).toNat = oFrN env.w ∧ oFrN env.w < 2 ^ 41 := by
  obtain ⟨-, e, b⟩ := hdr_offs h
  have hN := nTab_hdr h
  have h2 : (2 * nTab (Model env)).toNat = 2 * nTabN env.w := by
    rw [u_mul (by rw [hN]; simp only [UInt64.reduceToNat]; omega), hN]; rfl
  have h3 : (oFm (Model env) + 2).toNat = oFmN env.w + 2 := by
    rw [u_add (by rw [e]; simp only [UInt64.reduceToNat]; omega), e]; rfl
  refine ⟨?_, by unfold oFrN; omega⟩
  unfold oFr oFrN
  rw [u_add (by rw [h3, h2]; omega), h3, h2]

/-! ## The two loops -/

/-- A slice's condition: `at + count < 2 ^ 63`, read without wrap. -/
theorem cond_slice (a b : UInt64) :
    (a < 0x8000000000000000 && b < 0x8000000000000000 && a + b < 0x8000000000000000) = true ↔
      a.toNat + b.toNat < 2 ^ 63 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat]
  have := a.toNat_lt; have := b.toNat_lt
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
  · intro h; exact ⟨⟨by omega, by omega⟩, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩

/-- A family's condition: instances and ports below `2 ^ 32`, `at + 2 P < 2 ^ 63`, read without
wrap. -/
theorem cond_fam (n P a : UInt64) :
    (n < 0x100000000 && P < 0x100000000 && a < 0x8000000000000000 && a + 2 * P < 0x8000000000000000) = true ↔
      n.toNat < 2 ^ 32 ∧ P.toNat < 2 ^ 32 ∧ a.toNat + 2 * P.toNat < 2 ^ 63 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.reduceToNat]
  have := a.toNat_lt; have := P.toNat_lt
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    rw [Nat.mod_eq_of_lt (a := 2 * P.toNat) (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨⟨⟨h1, h2⟩, by omega⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (a := 2 * P.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]; exact h4

/-- `slicesOk` from slice `k` checks every slice from `k` on. -/
theorem slicesOk_iff (o c : UInt64) (oN : Nat) (ho : o.toNat = oN) (hb : oN + 4 * c.toNat + 3 < 2 ^ 64) :
    ∀ (m : Nat) (k : UInt64), c.toNat - k.toNat = m →
      (slicesOk (Model env) o c k = true ↔
        ∀ j, k.toNat ≤ j → j < c.toNat → wd env.w (oN + 4 * j + 3) + wd env.w (oN + 4 * j + 2) < 2 ^ 63) := by
  intro m
  induction m with
  | zero =>
    intro k hm
    have hn : ¬ k < c := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [slicesOk, dite_eq_right hn]
    exact ⟨fun _ j h1 h2 => absurd h2 (by omega), fun _ => rfl⟩
  | succ m ih =>
    intro k hm
    have hlt : k < c := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hkc : k.toNat < c.toNat := by omega
    rw [slicesOk, dite_eq_left hlt]
    dsimp only
    have i3 := lin o k 4 3 oN k.toNat ho rfl (by simp only [UInt64.reduceToNat]; omega)
    have i2 := lin o k 4 2 oN k.toNat ho rfl (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at i2 i3
    have e3 := rd_toNat (env := env) _ _ i3
    have e2 := rd_toNat (env := env) _ _ i2
    have hk1 : (k + 1).toNat = k.toNat + 1 := u_add (by simp only [UInt64.reduceToNat]; omega)
    have ih' := ih (k + 1) (by omega)
    rw [hk1] at ih'
    by_cases hcnd : (rd (Model env) (o + 4 * k + 3) < 0x8000000000000000 && rd (Model env) (o + 4 * k + 2) < 0x8000000000000000
        && rd (Model env) (o + 4 * k + 3) + rd (Model env) (o + 4 * k + 2) < 0x8000000000000000) = true
    · rw [ite_eq_left_of hcnd, ih']
      have hk := (cond_slice _ _).1 hcnd
      rw [e3, e2] at hk
      constructor
      · intro H j h1 h2
        rcases Nat.lt_or_ge k.toNat j with hj | hj
        · exact H j hj h2
        · rw [show j = k.toNat by omega]; exact hk
      · intro H j h1 h2; exact H j (by omega) h2
    · rw [ite_eq_right_of_not hcnd]
      refine ⟨fun h => absurd h (by decide), fun H => absurd ((cond_slice _ _).2 ?_) hcnd⟩
      rw [e3, e2]; exact H k.toNat (Nat.le_refl _) hkc

/-- `famsOk` from family `k` checks every family from `k` on. -/
theorem famsOk_iff (o c : UInt64) (oN : Nat) (ho : o.toNat = oN) (hb : oN + 8 * c.toNat + 7 < 2 ^ 64) :
    ∀ (m : Nat) (k : UInt64), c.toNat - k.toNat = m →
      (famsOk (Model env) o c k = true ↔
        ∀ j, k.toNat ≤ j → j < c.toNat → wd env.w (oN + 8 * j) < 2 ^ 32 ∧ wd env.w (oN + 8 * j + 6) < 2 ^ 32 ∧
          wd env.w (oN + 8 * j + 7) + 2 * wd env.w (oN + 8 * j + 6) < 2 ^ 63) := by
  intro m
  induction m with
  | zero =>
    intro k hm
    have hn : ¬ k < c := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [famsOk, dite_eq_right hn]
    exact ⟨fun _ j h1 h2 => absurd h2 (by omega), fun _ => rfl⟩
  | succ m ih =>
    intro k hm
    have hlt : k < c := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hkc : k.toNat < c.toNat := by omega
    rw [famsOk, dite_eq_left hlt]
    dsimp only
    have i0 := lin o k 8 0 oN k.toNat ho rfl (by simp only [UInt64.reduceToNat]; omega)
    have i6 := lin o k 8 6 oN k.toNat ho rfl (by simp only [UInt64.reduceToNat]; omega)
    have i7 := lin o k 8 7 oN k.toNat ho rfl (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat, UInt64.add_zero, Nat.add_zero] at i0 i6 i7
    have e0 := rd_toNat (env := env) _ _ i0
    have e6 := rd_toNat (env := env) _ _ i6
    have e7 := rd_toNat (env := env) _ _ i7
    have hk1 : (k + 1).toNat = k.toNat + 1 := u_add (by simp only [UInt64.reduceToNat]; omega)
    have ih' := ih (k + 1) (by omega)
    rw [hk1] at ih'
    by_cases hcnd : (rd (Model env) (o + 8 * k) < 0x100000000 && rd (Model env) (o + 8 * k + 6) < 0x100000000
        && rd (Model env) (o + 8 * k + 7) < 0x8000000000000000
        && rd (Model env) (o + 8 * k + 7) + 2 * rd (Model env) (o + 8 * k + 6) < 0x8000000000000000) = true
    · rw [ite_eq_left_of hcnd, ih']
      have hk := (cond_fam _ _ _).1 hcnd
      rw [e0, e6, e7] at hk
      constructor
      · intro H j h1 h2
        rcases Nat.lt_or_ge k.toNat j with hj | hj
        · exact H j hj h2
        · rw [show j = k.toNat by omega]; exact hk
      · intro H j h1 h2; exact H j (by omega) h2
    · rw [ite_eq_right_of_not hcnd]
      refine ⟨fun h => absurd h (by decide), fun H => absurd ((cond_fam _ _ _).2 ?_) hcnd⟩
      rw [e0, e6, e7]; exact H k.toNat (Nat.le_refl _) hkc

/-! ## The check -/

theorem add4 (a b c d : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) (hc : c.toNat < 2 ^ 16)
    (hd : d.toNat < 2 ^ 16) : (a + b + c + d).toNat = a.toNat + b.toNat + c.toNat + d.toNat := by
  simp only [UInt64.toNat_add]; omega

/-- **The compiled check is `WordsOk`.** At the model instance (whose words are `env.w`),
`WiringC.wordsOk` accepts exactly the words that satisfy `WiringCWords.WordsOk`. No hypothesis:
the check reads the counts before the offsets they place, and `hdr_offs` makes each later read
exact once the counts before it are bounded. `dsig-slab` runs it as `sw_words_ok` on the words
`wiring_lean::words` writes (`Wiring::check_evaluable`) and on a statement's words before
evaluating its weight (`wiring_lean::WiringWeight::new`). -/
theorem wordsOk_iff : wordsOk (Model env) = true ↔ WordsOk env.w := by
  have r0 : (rd (Model env) 0).toNat = wd env.w 0 := rd_toNat _ _ rfl
  have k0 := cnt_toNat (env := env) 0 (by decide); have k1 := cnt_toNat (env := env) 1 (by decide)
  have k2 := cnt_toNat (env := env) 2 (by decide); have k3 := cnt_toNat (env := env) 3 (by decide)
  have k4 := cnt_toNat (env := env) 4 (by decide); have k5 := cnt_toNat (env := env) 5 (by decide)
  have k6 := cnt_toNat (env := env) 6 (by decide); have k7 := cnt_toNat (env := env) 7 (by decide)
  have k8 := cnt_toNat (env := env) 8 (by decide)
  simp only [UInt64.reduceToNat] at k0 k1 k2 k3 k4 k5 k6 k7 k8
  simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, r0, k0, k1, k2, k3, k4, k5, k6, k7, k8]
  have hsum : ∀ (H : Hdr env.w), famN env.w < 2 ^ 16 →
      (cnt (Model env) 6 + cnt (Model env) 7 + cnt (Model env) 8 + famCount (Model env)).toNat =
        cntN env.w 6 + cntN env.w 7 + cntN env.w 8 + famN env.w := fun H hf => by
    have fE := famCount_hdr H
    obtain ⟨-, c6, c7, c8⟩ := H
    rw [add4 _ _ _ _ (by rw [k6]; exact c6) (by rw [k7]; exact c7) (by rw [k8]; exact c8) (by rw [fE]; exact hf),
      k6, k7, k8, fE]
  constructor
  · rintro ⟨h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, hf, hs, hn, hsl, hfm⟩
    have H : Hdr env.w := ⟨fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        omega, by omega, by omega, by omega⟩
    obtain ⟨oSlE, -, oFmB⟩ := hdr_offs H
    rw [famCount_hdr H] at hf
    have hf' : famN env.w < 2 ^ 16 := by omega
    rw [hsum H hf'] at hs
    rw [nTab_hdr H] at hn
    have hn' : nTabN env.w < 2 ^ 10 := by omega
    obtain ⟨oFrE, oFrB⟩ := oFr_hdr H hn'
    have hS := (slicesOk_iff (env := env) (oSl (Model env)) (cnt (Model env) 8) (oSlN env.w) oSlE
      (by rw [k8]; unfold oFmN at oFmB; omega) _ 0 rfl).1 hsl
    have hF := (famsOk_iff (env := env) (oFr (Model env)) (famCount (Model env)) (oFrN env.w) oFrE
      (by rw [famCount_hdr H]; omega) _ 0 rfl).1 hfm
    rw [k8] at hS; rw [famCount_hdr H] at hF
    exact ⟨h0, H.1, by omega, fun k hk => hS k (Nat.zero_le _) hk, hn', fun k hk => hF k (Nat.zero_le _) hk⟩
  · intro hw
    have H : Hdr env.w := ⟨fun k hk => cnt_lt hw k (by omega), by have := hw.2.2.1; omega,
      by have := hw.2.2.1; omega, by have := hw.2.2.1; omega⟩
    have hf : famN env.w < 2 ^ 16 := by have := hw.2.2.1; omega
    obtain ⟨oSlE, -, oFmB⟩ := hdr_offs H
    obtain ⟨oFrE, oFrB⟩ := oFr_hdr H hw.2.2.2.2.1
    obtain ⟨hb0, hc, hs, hsl, hn, hfm⟩ := hw
    have c0 := hc 0 (by decide); have c1 := hc 1 (by decide); have c2 := hc 2 (by decide)
    have c3 := hc 3 (by decide); have c4 := hc 4 (by decide); have c5 := hc 5 (by decide)
    have c6 := H.2.1; have c7 := H.2.2.1; have c8 := H.2.2.2
    refine ⟨hb0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [famCount_hdr H]; omega, by rw [hsum H hf]; omega, by rw [nTab_hdr H]; omega, ?_, ?_⟩
    · exact (slicesOk_iff (env := env) (oSl (Model env)) (cnt (Model env) 8) (oSlN env.w) oSlE
        (by rw [k8]; unfold oFmN at oFmB; omega) _ 0 rfl).2 fun j _ hj => hsl j (by rw [k8] at hj; exact hj)
    · exact (famsOk_iff (env := env) (oFr (Model env)) (famCount (Model env)) (oFrN env.w) oFrE
        (by rw [famCount_hdr H]; omega) _ 0 rfl).2 fun j _ hj => hfm j (by rw [famCount_hdr H] at hj; exact hj)

#assert_std_axioms wordsOk_iff

end Dsig.Verifier.WiringCWordsOk
