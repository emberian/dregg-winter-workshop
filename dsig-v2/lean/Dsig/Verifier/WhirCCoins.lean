-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCLayout

/-! # Where the compiled WHIR verifier keeps its coins

* `wordsOk_nat`: the bounds `wordsOk` decides, as numbers.
* `kOf_nat`, `dOf_nat`, `tOf_nat`, `sOf_nat`, `maskOf_nat`, `grinds_nat`, `nRounds_nat`, `mVars_nat`,
  `finalVars_nat`, `finalDim_nat`, `ood0_nat`: the statement's accessors are the numbers of
  `WhirCLayout`.
* `offOf_nat`, `cbOf_nat`, `wbOf_nat`: the layout functions are the sums `offN`, `cbN`, `wbN`.
* `coins_shape`: the transcript's replay, when it ends live, appended to the scratch list one
  element per challenge drawn, and to the word list one word per word drawn with a digest beside it.
* `sumcheckCopy_pushed`, `finalCopy_pushed`: the first two loops of `checks`, when they end live,
  pushed the rounds' sum-check challenges in order, and the proof's final coefficients.

`lay_Grew a b t t'` is the relation the replay is followed with: `t'` is the live token `t` with `a`
elements, `b` words and `b` digests appended.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

/-! ## Sums over the rounds -/

theorem lay_sum_succ (g : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map g).sum = ((List.range n).map g).sum + g n := by
  rw [List.range_succ, List.map_append, List.sum_append]; simp

theorem lay_sum_le (g : Nat → Nat) (B : Nat) : ∀ n : Nat, (∀ j, j < n → g j ≤ B) →
    ((List.range n).map g).sum ≤ n * B
  | 0, _ => by simp
  | n + 1, h => by
    have h1 := lay_sum_le g B n (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [lay_sum_succ, Nat.succ_mul]; omega

theorem lay_sum_mono (g : Nat → Nat) (i : Nat) : ∀ n : Nat, i ≤ n →
    ((List.range i).map g).sum ≤ ((List.range n).map g).sum
  | 0, h => by have : i = 0 := by omega
               subst this; exact Nat.le_refl _
  | n + 1, h => by
    by_cases hi : i = n + 1
    · subst hi; exact Nat.le_refl _
    · have := lay_sum_mono g i n (by omega)
      rw [lay_sum_succ]; omega

theorem lay_toNat_ofNat (n : UInt64) (j : Nat) (h : j ≤ n.toNat) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (by have := n.toNat_lt; simp [UInt64.size]; omega)

/-- A loop that adds the words `g j` to an accumulator adds their numbers when the sum fits. -/
theorem lay_forN_sum (g : UInt64 → UInt64) (gn : Nat → Nat) (c i : UInt64)
    (hg : ∀ j : UInt64, j.toNat < i.toNat → (g j).toNat = gn j.toNat)
    (hb : c.toNat + ((List.range i.toNat).map gn).sum < 2 ^ 64) :
    (forN (fun j (acc : UInt64) => acc + g j) 0 i c).toNat
      = c.toNat + ((List.range i.toNat).map gn).sum := by
  generalize hk : i.toNat = k at hg hb
  induction k generalizing i with
  | zero => rw [forN_zero _ _ _ _ hk]; simp
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k := lay_toNat_ofNat i k (by omega)
    rw [lay_sum_succ] at hb ⊢
    rw [forN_snoc _ _ _ _ k hk, UInt64.zero_add]
    have h1 := ih (UInt64.ofNat k) hk2 (fun j hj => hg j (by omega)) (by omega)
    have h2 := hg (UInt64.ofNat k) (by omega)
    rw [hk2] at h2
    rw [toNat_add_lt _ _ (by rw [h1, h2]; omega), h1, h2]; omega

theorem lay_idx (c i : UInt64) (hc : c.toNat ≤ 12) (hi : i.toNat ≤ 54) :
    (c + 4 * i).toNat = c.toNat + 4 * i.toNat := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hm : (4 * i).toNat = 4 * i.toNat := by
    rw [UInt64.toNat_mul, h4, Nat.mod_eq_of_lt (by omega)]
  rw [toNat_add_lt _ _ (by omega), hm]

/-- `n` entries of a list from `p`, read one by one. -/
theorem lay_map_getD_sl {α : Type} (l : List α) (z : α) (p n : Nat) (h : p + n ≤ l.length) :
    (List.range n).map (fun j => l.getD (p + j) z) = sl l p n := by
  induction n with
  | zero => rw [sl_zero]; rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih (by omega), sl_add, sl_succ _ _ 0 (by omega), sl_zero]
    simp only [List.map_cons, List.map_nil]
    rw [getD_lt _ _ _ (by omega)]

/-! ## Tokens that grew -/

section tok

variable {F Dg S : Type}

/-- `t'` is live, `t` was, and `t'`'s lists are `t`'s with `a` elements, `b` words and `b` digests
appended. -/
def lay_Grew (a b : Nat) (t t' : Tok F Dg S) : Prop :=
  t.err = 0 ∧ ∃ (E : List F) (Wd : List UInt64) (Zd : List Dg),
    t'.s = t.s ++ E ∧ t'.ws = t.ws ++ Wd ∧ t'.ds = t.ds ++ Zd
      ∧ Zd.length = Wd.length ∧ E.length = a ∧ Wd.length = b

theorem lay_Grew.refl {t : Tok F Dg S} (h : t.err = 0) : lay_Grew 0 0 t t :=
  ⟨h, [], [], [], by simp, by simp, by simp, rfl, rfl, rfl⟩

theorem lay_Grew.trans {a b a' b' : Nat} {t t' t'' : Tok F Dg S} (h1 : lay_Grew a b t t')
    (h2 : lay_Grew a' b' t' t'') : lay_Grew (a + a') (b + b') t t'' := by
  obtain ⟨h0, E, Wd, Zd, hs, hw, hd, hz, ha, hb⟩ := h1
  obtain ⟨_, E', Wd', Zd', hs', hw', hd', hz', ha', hb'⟩ := h2
  exact ⟨h0, E ++ E', Wd ++ Wd', Zd ++ Zd', by rw [hs', hs, List.append_assoc],
    by rw [hw', hw, List.append_assoc], by rw [hd', hd, List.append_assoc],
    by simp [hz, hz'], by simp [ha, ha'], by simp [hb, hb']⟩

theorem lay_Grew.cast {a b a' b' : Nat} {t t' : Tok F Dg S} (h : lay_Grew a b t t')
    (ha : a = a') (hb : b = b') : lay_Grew a' b' t t' := by subst ha hb; exact h

/-- A step that leaves a refused token as it is, when it ends live, was taken from a live one. -/
theorem lay_ite {t u : Tok F Dg S} (hl : (if t.err = 0 then u else t).err = 0) :
    t.err = 0 ∧ (if t.err = 0 then u else t) = u := by
  by_cases h0 : t.err = 0
  · exact ⟨h0, ite_eq_left h0⟩
  · rw [ite_eq_right h0] at hl; exact absurd hl h0

/-- **A loop whose step `j` appends `a j` elements and `b j` words** appends their sums. -/
theorem lay_forN_grew (f : UInt64 → Tok F Dg S → Tok F Dg S) (a b : Nat → Nat) (n : UInt64)
    (t : Tok F Dg S)
    (hf : ∀ (j : UInt64) t', j.toNat < n.toNat → (f j t').err = 0 →
      lay_Grew (a j.toNat) (b j.toNat) t' (f j t'))
    (hl : (forN f 0 n t).err = 0) :
    lay_Grew ((List.range n.toNat).map a).sum ((List.range n.toNat).map b).sum t (forN f 0 n t) := by
  generalize hk : n.toNat = k at hf
  induction k generalizing n with
  | zero => rw [forN_zero _ _ _ _ hk] at hl ⊢; exact lay_Grew.refl hl
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k := lay_toNat_ofNat n k (by omega)
    rw [forN_snoc _ _ _ _ k hk, UInt64.zero_add] at hl ⊢
    have h2 := hf (UInt64.ofNat k) _ (by omega) hl
    rw [hk2] at h2
    rw [lay_sum_succ, lay_sum_succ]
    exact (ih (UInt64.ofNat k) h2.1 hk2 (fun j t' hj => hf j t' (by omega))).trans h2

theorem lay_sum_const (c n : Nat) : ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [lay_sum_succ, ih, Nat.succ_mul]

/-- A loop whose every step appends `a` elements and `b` words. -/
theorem lay_forN_const (f : UInt64 → Tok F Dg S → Tok F Dg S) (a b : Nat) (n : UInt64) (t : Tok F Dg S)
    (hf : ∀ (j : UInt64) t', (f j t').err = 0 → lay_Grew a b t' (f j t'))
    (hl : (forN f 0 n t).err = 0) : lay_Grew (n.toNat * a) (n.toNat * b) t (forN f 0 n t) :=
  (lay_forN_grew f (fun _ => a) (fun _ => b) n t (fun j t' _ h => hf j t' h) hl).cast
    (lay_sum_const _ _) (lay_sum_const _ _)

/-- **A loop whose step `j` pushes the elements `g j`**, whatever was pushed before it, pushed them
all in order. -/
theorem lay_forN_pushed (f : UInt64 → Tok F Dg S → Tok F Dg S) (g : Nat → List F) (n : UInt64)
    (t : Tok F Dg S)
    (hf : ∀ (j : UInt64) t' xs, j.toNat < n.toNat → Pushed t t' xs → (f j t').err = 0 →
      Pushed t' (f j t') (g j.toNat))
    (hlv : ∀ j t', (f j t').err = 0 → t'.err = 0)
    (hl : (forN f 0 n t).err = 0) :
    Pushed t (forN f 0 n t) ((List.range n.toNat).flatMap g) ∧ t.err = 0 := by
  generalize hk : n.toNat = k at hf
  induction k generalizing n with
  | zero => rw [forN_zero _ _ _ _ hk] at hl ⊢; exact ⟨Pushed.refl t, hl⟩
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k := lay_toNat_ofNat n k (by omega)
    rw [forN_snoc _ _ _ _ k hk, UInt64.zero_add] at hl ⊢
    obtain ⟨h1, h0⟩ := ih (UInt64.ofNat k) (hlv _ _ hl) hk2 (fun j t' xs hj => hf j t' xs (by omega))
    have h2 := hf (UInt64.ofNat k) _ _ (by omega) h1 hl
    rw [hk2] at h2
    refine ⟨?_, h0⟩
    rw [List.range_succ, List.flatMap_append]
    simpa using h1.trans h2

end tok

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-! ## The statement's words -/

/-- **A round's `fold_vars` as a number**, for a round index that is not huge. -/
theorem kOf_nat (i : UInt64) (hi : i.toNat ≤ 54) : (kOf (V W words claims pf) i).toNat = kN words i.toNat := by
  show (words.getD (9 + 4 * i).toNat 0).toNat = _
  rw [lay_idx 9 i (by decide) hi]; rfl

theorem dOf_nat (i : UInt64) (hi : i.toNat ≤ 54) : (dOf (V W words claims pf) i).toNat = dN words i.toNat := by
  show (words.getD (10 + 4 * i).toNat 0).toNat = _
  rw [lay_idx 10 i (by decide) hi]; rfl

theorem tOf_nat (i : UInt64) (hi : i.toNat ≤ 54) : (tOf (V W words claims pf) i).toNat = tN words i.toNat := by
  show (words.getD (11 + 4 * i).toNat 0).toNat = _
  rw [lay_idx 11 i (by decide) hi]; rfl

theorem sOf_nat (i : UInt64) (hi : i.toNat ≤ 54) : (sOf (V W words claims pf) i).toNat = sN words i.toNat := by
  show (words.getD (12 + 4 * i).toNat 0).toNat = _
  rw [lay_idx 12 i (by decide) hi]; rfl

theorem maskOf_nat (i : UInt64) : (maskOf (V W words claims pf) i).toNat = maskN words i.toNat := by
  have hz : i = 0 ↔ i.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  show (if (words.getD 1 0 == 1 && i == 0) = true then (1 : UInt64) else 0).toNat = _
  unfold maskN
  simp only [Bool.and_eq_true, beq_iff_eq, hz]
  split <;> rfl

theorem grinds_nat : (grinds (V W words claims pf)).toNat = grindsN words := by
  show (if (words.getD 7 0 == 0) = true then (0 : UInt64) else 1).toNat = _
  unfold grindsN
  simp only [beq_iff_eq]
  split <;> rfl

theorem nRounds_nat : (nRounds (V W words claims pf)).toNat = nR words := rfl
theorem mVars_nat : (mVars (V W words claims pf)).toNat = mV words := rfl
theorem finalVars_nat : (finalVars (V W words claims pf)).toNat = fV words := rfl
theorem finalDim_nat : (finalDim (V W words claims pf)).toNat = fD words := rfl
theorem ood0_nat : (WhirC.ood0 (V W words claims pf)).toNat = od0 words := rfl

/-- The bounds of `wordsOk`, its last equation still on words. -/
theorem lay_bounds (hw : wordsOk (V W words claims pf) = true) :
    (1 ≤ nR words ∧ nR words ≤ 54 ∧ nV words ≤ mV words ∧ mV words ≤ 64 ∧ fV words ≤ 16
      ∧ 1 ≤ fD words ∧ fD words ≤ 2 ^ fV words ∧ grN words ≤ 30 ∧ od0 words ≤ 65535
      ∧ words.getD 1 0 ≤ 1
      ∧ (∀ i, i < nR words → kN words i ≤ 16 ∧ kN words i ≤ dN words i ∧ dN words i ≤ 54
          ∧ tN words i ≤ 1048575 ∧ sN words i ≤ 65535))
      ∧ offOf (V W words claims pf) (nRounds (V W words claims pf)) + finalVars (V W words claims pf)
          = mVars (V W words claims pf) := by
  simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allN_eq_all, List.all_eq_true,
    List.mem_range, UInt64.zero_add] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩, h12⟩, h13⟩ := hw
  have n2 : nR words ≤ 54 := UInt64.le_iff_toNat_le.1 h2
  have n6 : fV words ≤ 16 := UInt64.le_iff_toNat_le.1 h6
  refine ⟨⟨UInt64.le_iff_toNat_le.1 h1, n2, UInt64.le_iff_toNat_le.1 h4, UInt64.le_iff_toNat_le.1 h5, n6,
    UInt64.le_iff_toNat_le.1 h7, ?_, UInt64.le_iff_toNat_le.1 h9, UInt64.le_iff_toNat_le.1 h10, h3, ?_⟩, h13⟩
  · have h := UInt64.le_iff_toNat_le.1 h8
    rw [UInt64.toNat_shiftLeft, finalVars_nat, finalDim_nat, Nat.mod_eq_of_lt (by omega : fV words < 64),
      toNat_one, Nat.shiftLeft_eq, Nat.one_mul] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  · intro i hi
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h12 i hi
    have hin : (UInt64.ofNat i).toNat = i :=
      lay_toNat_ofNat (nRounds (V W words claims pf)) i (by rw [nRounds_nat]; omega)
    have hi54 : (UInt64.ofNat i).toNat ≤ 54 := by omega
    have a := UInt64.le_iff_toNat_le.1 a
    have b := UInt64.le_iff_toNat_le.1 b
    have c := UInt64.le_iff_toNat_le.1 c
    have d := UInt64.le_iff_toNat_le.1 d
    have e := UInt64.le_iff_toNat_le.1 e
    rw [kOf_nat _ _ _ _ _ hi54, hin] at a b
    rw [dOf_nat _ _ _ _ _ hi54, hin] at b c
    rw [tOf_nat _ _ _ _ _ hi54, hin] at d
    rw [sOf_nat _ _ _ _ _ hi54, hin] at e
    exact ⟨a, b, c, d, e⟩

/-! ## The layout as sums -/

/-- **The folded variables before a round are `offN`.** -/
theorem offOf_nat (hw : wordsOk (V W words claims pf) = true) (i : UInt64) (hi : i.toNat ≤ nR words) :
    (offOf (V W words claims pf) i).toNat = offN words i.toNat := by
  obtain ⟨⟨_, hr, _, _, _, _, _, _, _, _, hk⟩, _⟩ := lay_bounds W words claims pf hw
  have hs := lay_sum_le (kN words) 16 i.toNat (fun j hj => (hk j (by omega)).1)
  have h0 : (0 : UInt64).toNat = 0 := rfl
  unfold offOf
  rw [lay_forN_sum _ (kN words) 0 i (fun j hj => kOf_nat W words claims pf j (by omega)) (by omega), h0,
    Nat.zero_add]
  rfl

theorem lay_mask_le (i : Nat) : maskN words i ≤ 1 := by unfold maskN; split <;> omega

theorem lay_grinds_le : grindsN words ≤ 1 := by unfold grindsN; split <;> omega

theorem lay_next (i : UInt64) (hi : i.toNat ≤ 54) :
    i + 1 < nRounds (V W words claims pf) ↔ i.toNat + 1 < nR words := by
  rw [UInt64.lt_iff_toNat_lt, nRounds_nat, toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]

theorem lay_coinsOf_nat (hw : wordsOk (V W words claims pf) = true) (i : UInt64) (hi : i.toNat < nR words) :
    (coinsOf (V W words claims pf) i).toNat = coinsN words i.toNat ∧ coinsN words i.toNat ≤ 65553 := by
  obtain ⟨⟨_, hr, _, _, _, _, _, _, _, _, hk⟩, _⟩ := lay_bounds W words claims pf hw
  obtain ⟨k1, _, _, _, k5⟩ := hk _ hi
  have hm := lay_mask_le words i.toNat
  have ek := kOf_nat W words claims pf i (by omega)
  have em := maskOf_nat W words claims pf i
  have es := sOf_nat W words claims pf i (by omega)
  have ekm : (kOf (V W words claims pf) i + maskOf (V W words claims pf) i).toNat
      = kN words i.toNat + maskN words i.toNat := by rw [toNat_add_lt _ _ (by omega), ek, em]
  have es1 : (sOf (V W words claims pf) i + 1).toNat = sN words i.toNat + 1 := by
    rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), es, toNat_one]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  unfold coinsOf coinsN
  by_cases h : i.toNat + 1 < nR words
  · rw [ite_eq_left ((lay_next W words claims pf i (by omega)).2 h), ite_eq_left h,
      toNat_add_lt _ _ (by omega), ekm, es1]
    omega
  · rw [ite_eq_right (fun h' => h ((lay_next W words claims pf i (by omega)).1 h')), ite_eq_right h,
      toNat_add_lt _ _ (by omega), ekm, h0]
    omega

/-- **Where a round's drawn elements start is `cbN`.** -/
theorem cbOf_nat (hw : wordsOk (V W words claims pf) = true) (c0 i : UInt64) (hi : i.toNat ≤ nR words)
    (hc : c0.toNat < 2 ^ 33) : (cbOf (V W words claims pf) c0 i).toNat = cbN words c0.toNat i.toNat := by
  obtain ⟨⟨_, hr, _, _, _, _, _, _, ho, _, _⟩, _⟩ := lay_bounds W words claims pf hw
  have hcn : ∀ j, j < i.toNat → coinsN words j ≤ 65553 := fun j hj => by
    have hjn : (UInt64.ofNat j).toNat = j := lay_toNat_ofNat i j (by omega)
    have := (lay_coinsOf_nat W words claims pf hw (UInt64.ofNat j) (by omega)).2
    rwa [hjn] at this
  have hs := lay_sum_le (coinsN words) 65553 i.toNat hcn
  have eo := ood0_nat W words claims pf
  have e1 : (c0 + WhirC.ood0 (V W words claims pf)).toNat = c0.toNat + od0 words := by
    rw [toNat_add_lt _ _ (by omega), eo]
  have e2 : (c0 + WhirC.ood0 (V W words claims pf) + 1).toNat = c0.toNat + od0 words + 1 := by
    rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), e1, toNat_one]
  unfold cbOf
  rw [lay_forN_sum _ (coinsN words) _ i (fun j hj => (lay_coinsOf_nat W words claims pf hw j (by omega)).1)
    (by omega), e2]
  rfl

/-- **Where a round's drawn words start is `wbN`.** -/
theorem wbOf_nat (hw : wordsOk (V W words claims pf) = true) (w0 i : UInt64) (hi : i.toNat ≤ nR words)
    (hc : w0.toNat < 2 ^ 33) : (wbOf (V W words claims pf) w0 i).toNat = wbN words w0.toNat i.toNat := by
  obtain ⟨⟨_, hr, _, _, _, _, _, _, _, _, hk⟩, _⟩ := lay_bounds W words claims pf hw
  have hg := lay_grinds_le words
  have hs := lay_sum_le (fun j => grindsN words + tN words j) 1048576 i.toNat
    (fun j hj => by have := (hk j (by omega)).2.2.2.1; show grindsN words + tN words j ≤ _; omega)
  unfold wbOf
  simp only [UInt64.add_assoc]
  rw [lay_forN_sum (fun j => grinds (V W words claims pf) + tOf (V W words claims pf) j)
    (fun j => grindsN words + tN words j) w0 i ?_ (by omega)]
  · rfl
  · intro j hj
    have := (hk j.toNat (by omega)).2.2.2.1
    have e1 := grinds_nat W words claims pf
    have e2 := tOf_nat W words claims pf j (by omega)
    show (grinds (V W words claims pf) + tOf (V W words claims pf) j).toNat = _
    rw [toNat_add_lt _ _ (by omega), e1, e2]

/-- **What `wordsOk` decides, as numbers.** -/
theorem wordsOk_nat (hw : wordsOk (V W words claims pf) = true) :
    1 ≤ nR words ∧ nR words ≤ 54 ∧ nV words ≤ mV words ∧ mV words ≤ 64 ∧ fV words ≤ 16
      ∧ 1 ≤ fD words ∧ fD words ≤ 2 ^ fV words ∧ grN words ≤ 30 ∧ od0 words ≤ 65535
      ∧ words.getD 1 0 ≤ 1
      ∧ (∀ i, i < nR words → kN words i ≤ 16 ∧ kN words i ≤ dN words i ∧ dN words i ≤ 54
          ∧ tN words i ≤ 1048575 ∧ sN words i ≤ 65535)
      ∧ offN words (nR words) + fV words = mV words := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hk⟩, he⟩ := lay_bounds W words claims pf hw
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hk, ?_⟩
  have ho := offOf_nat W words claims pf hw (nRounds (V W words claims pf)) (Nat.le_refl _)
  rw [nRounds_nat] at ho
  have hs : offN words (nR words) ≤ nR words * 16 := lay_sum_le (kN words) 16 _ (fun j hj => (hk j hj).1)
  have ef := finalVars_nat W words claims pf
  have h := congrArg UInt64.toNat he
  rw [toNat_add_lt _ _ (by omega), ho, ef, mVars_nat] at h
  exact h

/-! ## The transcript's replay -/

theorem coins_msgWord (t : Tok F Dg S) (w : UInt64)
    (hl : (Ops.msgWord (H := V W words claims pf) t w).err = 0) :
    lay_Grew 0 0 t (Ops.msgWord (H := V W words claims pf) t w) := by
  obtain ⟨h0, e⟩ := lay_ite hl
  exact ⟨h0, [], [], [], by simp [Ops.msgWord, h0], by simp [Ops.msgWord, h0], by simp [Ops.msgWord, h0],
    rfl, rfl, rfl⟩

theorem coins_msgExt (t : Tok F Dg S) (h : V W words claims pf)
    (hl : (Ops.msgExt (H := V W words claims pf) t h).err = 0) :
    lay_Grew 0 0 t (Ops.msgExt (H := V W words claims pf) t h) := by
  obtain ⟨h0, e⟩ := lay_ite hl
  exact ⟨h0, [], [], [], by simp [Ops.msgExt, h0], by simp [Ops.msgExt, h0], by simp [Ops.msgExt, h0],
    rfl, rfl, rfl⟩

theorem coins_absorb (t : Tok F Dg S) (l : UInt64)
    (hl : (Ops.absorb (H := V W words claims pf) t l).err = 0) :
    lay_Grew 0 0 t (Ops.absorb (H := V W words claims pf) t l) := by
  obtain ⟨h0, e⟩ := lay_ite hl
  exact ⟨h0, [], [], [], by simp [Ops.absorb, h0], by simp [Ops.absorb, h0], by simp [Ops.absorb, h0],
    rfl, rfl, rfl⟩

theorem coins_absorbRoot (t : Tok F Dg S) (r : UInt64)
    (hl : (Ops.absorbRoot (H := V W words claims pf) t r).err = 0) :
    lay_Grew 0 0 t (Ops.absorbRoot (H := V W words claims pf) t r) := by
  obtain ⟨h0, e⟩ := lay_ite hl
  exact ⟨h0, [], [], [], by simp [Ops.absorbRoot, h0], by simp [Ops.absorbRoot, h0],
    by simp [Ops.absorbRoot, h0], rfl, rfl, rfl⟩

theorem coins_drawExt (t : Tok F Dg S) (hl : (Ops.drawExt (H := V W words claims pf) t).err = 0) :
    lay_Grew 1 0 t (Ops.drawExt (H := V W words claims pf) t) := by
  obtain ⟨h0, e⟩ := lay_ite hl
  have e' : Ops.drawExt (H := V W words claims pf) t
    = pushM { t with tr := (W.drawE t.tr).2 } (W.drawE t.tr).1 := e
  rw [e'] at hl ⊢
  obtain ⟨_, _, e2⟩ := pushM_live hl
  rw [e2]
  exact ⟨h0, [_], [], [], rfl, by simp, by simp, rfl, rfl, rfl⟩

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem coins_pushDM (t : Tok F Dg S) (w : UInt64) (d : Dg) (hl : (pushDM t w d).err = 0) :
    lay_Grew 0 1 t (pushDM t w d) := by
  obtain ⟨h0, _, e⟩ := pushDM_live hl
  rw [e]
  exact ⟨h0, [], [_], [_], by simp, rfl, rfl, rfl, rfl, rfl⟩

theorem coins_drawWord (t : Tok F Dg S) (hl : (Ops.drawWord (H := V W words claims pf) t).err = 0) :
    lay_Grew 0 1 t (Ops.drawWord (H := V W words claims pf) t) := by
  obtain ⟨h0, e⟩ := lay_ite hl
  have e' : Ops.drawWord (H := V W words claims pf) t
    = pushDM { t with tr := (W.drawW t.tr).2 } (W.drawW t.tr).1 W.noDg := e
  rw [e'] at hl ⊢
  obtain ⟨_, h⟩ := coins_pushDM _ _ _ hl
  exact ⟨h0, h⟩

/-- A loop of messages appends nothing to the scratch lists. -/
theorem coins_msgLoop (g : UInt64 → V W words claims pf) (n : UInt64) (t : Tok F Dg S)
    (hl : (forN (fun j t => Ops.msgExt (H := V W words claims pf) t (g j)) 0 n t).err = 0) :
    lay_Grew 0 0 t (forN (fun j t => Ops.msgExt (H := V W words claims pf) t (g j)) 0 n t) :=
  (lay_forN_const _ 0 0 n t (fun j t' h => coins_msgExt W words claims pf t' (g j) h) hl).cast
    (Nat.mul_zero _) (Nat.mul_zero _)

theorem coins_absorbExts (lab k r n : UInt64) (t : Tok F Dg S)
    (hl : (absorbExts (H := V W words claims pf) lab k r 0 n t).err = 0) :
    lay_Grew 0 0 t (absorbExts (H := V W words claims pf) lab k r 0 n t) := by
  unfold absorbExts at hl ⊢
  have h2 := coins_absorb W words claims pf _ _ hl
  exact (coins_msgLoop W words claims pf _ _ _ h2.1).trans h2

theorem coins_drawN (n : UInt64) (t : Tok F Dg S)
    (hl : (drawN (H := V W words claims pf) n t).err = 0) :
    lay_Grew n.toNat 0 t (drawN (H := V W words claims pf) n t) := by
  unfold drawN at hl ⊢
  exact (lay_forN_const _ 1 0 n t (fun _ t' h => coins_drawExt W words claims pf t' h) hl).cast
    (Nat.mul_one _) (Nat.mul_zero _)

theorem coins_absorbClaims (t : Tok F Dg S)
    (hl : (absorbClaims (H := V W words claims pf) t).err = 0) :
    lay_Grew 0 0 t (absorbClaims (H := V W words claims pf) t) := by
  unfold absorbClaims at hl ⊢
  dsimp only at hl ⊢
  have h3 := lay_forN_const _ 0 0 _ _ (fun i t' h => by
    have h4 := coins_absorb W words claims pf _ _ h
    have h3 := coins_msgExt W words claims pf _ _ h4.1
    have h2 := coins_absorb W words claims pf _ _ h3.1
    exact (((coins_msgLoop W words claims pf _ _ _ h2.1).trans h2).trans h3).trans h4) hl
  have h2 := coins_absorb W words claims pf _ _ h3.1
  exact (((coins_msgWord W words claims pf _ _ h2.1).trans h2).trans h3).cast (by simp) (by simp)

theorem coins_grindCoins (i : UInt64) (t : Tok F Dg S)
    (hl : (grindCoins (H := V W words claims pf) i t).err = 0) :
    lay_Grew 0 (grindsN words) t (grindCoins (H := V W words claims pf) i t) := by
  unfold grindCoins at hl ⊢
  by_cases hg : words.getD 7 0 = 0
  · have hg' : (grind (V W words claims pf) == 0) = true := beq_iff_eq.2 hg
    have e : grindsN words = 0 := ite_eq_left hg
    rw [ite_eq_left hg'] at hl ⊢
    rw [e]; exact lay_Grew.refl hl
  · have hg' : ¬ (grind (V W words claims pf) == 0) = true := fun h => hg (beq_iff_eq.1 h)
    have e : grindsN words = 1 := ite_eq_right hg
    rw [ite_eq_right hg'] at hl ⊢
    rw [e]
    have h3 := coins_drawWord W words claims pf _ hl
    have h2 := coins_absorb W words claims pf _ _ h3.1
    exact ((coins_msgWord W words claims pf _ _ h2.1).trans h2).trans h3

theorem coins_queryCoins (i : UInt64) (hi : i.toNat ≤ 54) (t : Tok F Dg S)
    (hl : (queryCoins (H := V W words claims pf) i t).err = 0) :
    lay_Grew 0 (tN words i.toNat) t (queryCoins (H := V W words claims pf) i t) := by
  unfold queryCoins at hl ⊢
  dsimp only at hl ⊢
  refine (lay_forN_const _ 0 1 _ _ (fun _ t' h => ?_) hl).cast (Nat.mul_zero _)
    (by rw [Nat.mul_one, tOf_nat _ _ _ _ _ hi])
  split at h
  · rename_i hb
    rw [ite_eq_left hb]; exact coins_pushDM _ _ _ h
  · rename_i hb
    rw [ite_eq_right hb]; exact coins_drawWord W words claims pf _ h

theorem coins_mask (i : UInt64) (t : Tok F Dg S)
    (hl : (if maskOf (V W words claims pf) i == 1 then
        Ops.drawExt (H := V W words claims pf) (Ops.absorb (H := V W words claims pf)
          (Ops.msgExt t (Ops.pext (H := V W words claims pf) 3 i 0)) 5) else t).err = 0) :
    lay_Grew (maskN words i.toNat) 0 t (if maskOf (V W words claims pf) i == 1 then
        Ops.drawExt (H := V W words claims pf) (Ops.absorb (H := V W words claims pf)
          (Ops.msgExt t (Ops.pext (H := V W words claims pf) 3 i 0)) 5) else t) := by
  have em := maskOf_nat W words claims pf i
  by_cases hm : maskOf (V W words claims pf) i = 1
  · rw [hm, toNat_one] at em
    rw [ite_eq_left (beq_iff_eq.2 hm)] at hl ⊢
    rw [← em]
    have h3 := coins_drawExt W words claims pf _ hl
    have h2 := coins_absorb W words claims pf _ _ h3.1
    exact ((coins_msgExt W words claims pf _ _ h2.1).trans h2).trans h3
  · have hle := lay_mask_le words i.toNat
    have h1 : maskN words i.toNat ≠ 1 := fun h => hm (UInt64.toNat_inj.1 (by rw [em, h]; rfl))
    have h0 : maskN words i.toNat = 0 := by omega
    rw [ite_eq_right (fun h => hm (beq_iff_eq.1 h))] at hl ⊢
    rw [h0]; exact lay_Grew.refl hl

/-- **A round's transcript** appends `coinsN` elements, and the grinding word and the queries. -/
theorem coins_roundCoins (i : UInt64) (hi : i.toNat ≤ 54) (t : Tok F Dg S)
    (hl : (roundCoins (H := V W words claims pf) i t).err = 0) :
    lay_Grew (coinsN words i.toNat) (grindsN words + tN words i.toNat) t
      (roundCoins (H := V W words claims pf) i t) := by
  have hsum : ∀ t : Tok F Dg S, (forN (fun j t =>
      Ops.drawExt (H := V W words claims pf) (Ops.absorb (H := V W words claims pf)
        (Ops.msgExt (Ops.msgExt t (Ops.pext (H := V W words claims pf) 2 i (2 * j)))
          (Ops.pext (H := V W words claims pf) 2 i (2 * j + 1))) 4))
      0 (kOf (V W words claims pf) i) t).err = 0 → lay_Grew (kN words i.toNat) 0 t (forN (fun j t =>
      Ops.drawExt (H := V W words claims pf) (Ops.absorb (H := V W words claims pf)
        (Ops.msgExt (Ops.msgExt t (Ops.pext (H := V W words claims pf) 2 i (2 * j)))
          (Ops.pext (H := V W words claims pf) 2 i (2 * j + 1))) 4))
      0 (kOf (V W words claims pf) i) t) := fun t hl =>
    (lay_forN_const _ 1 0 _ t (fun j t' h => by
      have h4 := coins_drawExt W words claims pf _ h
      have h3 := coins_absorb W words claims pf _ _ h4.1
      have h2 := coins_msgExt W words claims pf _ _ h3.1
      exact (((coins_msgExt W words claims pf _ _ h2.1).trans h2).trans h3).trans h4) hl).cast
      (by rw [Nat.mul_one, kOf_nat _ _ _ _ _ hi]) (Nat.mul_zero _)
  unfold roundCoins at hl ⊢
  dsimp only at hl ⊢
  unfold coinsN
  by_cases h : i.toNat + 1 < nR words
  · have h' := (lay_next W words claims pf i hi).2 h
    rw [ite_eq_left h'] at hl ⊢
    rw [ite_eq_left h]
    have g8 := coins_drawExt W words claims pf _ hl
    have g7 := coins_queryCoins W words claims pf i hi _ g8.1
    have g6 := coins_grindCoins W words claims pf i _ g7.1
    have g5 := coins_absorbExts W words claims pf _ _ _ _ _ g6.1
    have g4 := coins_drawN W words claims pf _ _ g5.1
    have g3 := coins_absorbRoot W words claims pf _ _ g4.1
    have g2 := coins_mask W words claims pf i _ g3.1
    have g1 := hsum _ g2.1
    rw [sOf_nat _ _ _ _ _ hi] at g4
    exact (((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).cast
      (by omega) (by omega)
  · have h' := fun h' => h ((lay_next W words claims pf i hi).1 h')
    rw [ite_eq_right h'] at hl ⊢
    rw [ite_eq_right h]
    have g7 := coins_queryCoins W words claims pf i hi _ hl
    have g6 := coins_grindCoins W words claims pf i _ g7.1
    have g5 := coins_absorbExts W words claims pf _ _ _ _ _ g6.1
    have g2 := coins_mask W words claims pf i _ g5.1
    have g1 := hsum _ g2.1
    exact ((((g1.trans g2).trans g5).trans g6).trans g7).cast (by omega) (by omega)

/-- **The transcript's replay only appends its draws.** When `coins` ends live under `wordsOk`,
it started live, the scratch list grew by one element per challenge drawn (the committed word's
out-of-domain points, `γ`, then every round's `coinsN`) and the word list by one word per word
drawn (per round the grinding word when the schedule grinds, then its queries), a digest beside
each; nothing was removed or changed. -/
theorem coins_shape (hw : wordsOk (V W words claims pf) = true) (t : Tok F Dg S)
    (hl : (coins (H := V W words claims pf) t).err = 0) :
    t.err = 0 ∧ ∃ (E : List F) (Wd : List UInt64) (Zd : List Dg),
      (coins (H := V W words claims pf) t).s = t.s ++ E
      ∧ (coins (H := V W words claims pf) t).ws = t.ws ++ Wd
      ∧ (coins (H := V W words claims pf) t).ds = t.ds ++ Zd
      ∧ Zd.length = Wd.length
      ∧ E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum
      ∧ Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum := by
  have hr := (wordsOk_nat W words claims pf hw).2.1
  show lay_Grew _ _ t _
  unfold coins at hl ⊢
  dsimp only at hl ⊢
  have g5 := lay_forN_grew _ (coinsN words) (fun j => grindsN words + tN words j) _ _
    (fun j t' hj h => coins_roundCoins W words claims pf j (by rw [nRounds_nat] at hj; omega) t' h) hl
  have g4 := coins_drawExt W words claims pf _ g5.1
  have g3 := coins_absorbExts W words claims pf _ _ _ _ _ g4.1
  have g2 := coins_drawN W words claims pf _ _ g3.1
  have g1 : lay_Grew 0 0 t (if absorbsClaims (V W words claims pf) then
      absorbClaims (H := V W words claims pf) t else t) := by
    have h1 := g2.1
    by_cases ha : absorbsClaims (V W words claims pf) = true
    · rw [ite_eq_left ha] at h1 ⊢; exact coins_absorbClaims W words claims pf t h1
    · rw [ite_eq_right ha] at h1 ⊢; exact lay_Grew.refl h1
  rw [nRounds_nat] at g5
  rw [ood0_nat] at g2
  exact ((((g1.trans g2).trans g3).trans g4).trans g5).cast (by omega) (by omega)

/-! ## The first loops of `checks` -/

/-- **`checks` first pushes every sum-check challenge again, in order.** For a token whose scratch
list holds the opening's coins from `c0`, the loop that copies each round's `kOf` challenges from
`cbOf c0 i`, when it ends live, started live and pushed the rounds' challenges in order. -/
theorem sumcheckCopy_pushed (hw : wordsOk (V W words claims pf) = true) (c0 : UInt64) (t : Tok F Dg S)
    (hc0 : c0.toNat + (od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum) ≤ t.s.length)
    (hl : (forN (fun i t => forN (fun j t => Ops.push t (Ops.get (H := V W words claims pf) t
        (cbOf (V W words claims pf) c0 i + j))) 0 (kOf (V W words claims pf) i) t) 0
        (nRounds (V W words claims pf)) t).err = 0) :
    Pushed t (forN (fun i t => forN (fun j t => Ops.push t (Ops.get (H := V W words claims pf) t
        (cbOf (V W words claims pf) c0 i + j))) 0 (kOf (V W words claims pf) i) t) 0
        (nRounds (V W words claims pf)) t)
      ((List.range (nR words)).flatMap fun i => sl t.s (cbN words c0.toNat i) (kN words i))
    ∧ t.err = 0 := by
  have hc : cap < 2 ^ 32 := by decide
  have hr := (wordsOk_nat W words claims pf hw).2.1
  refine lay_forN_pushed _ (fun i => sl t.s (cbN words c0.toNat i) (kN words i)) _ t ?_
    (fun i t' h => forN_live _ (fun _ _ h => (pushM_live h).1) _ _ _ h) hl
  intro i t' xs hi hp h
  rw [nRounds_nat] at hi
  have hk := kOf_nat W words claims pf i (by omega)
  have hm := lay_sum_mono (coinsN words) (i.toNat + 1) (nR words) hi
  rw [lay_sum_succ] at hm
  have hkc : kN words i.toNat ≤ coinsN words i.toNat := by unfold coinsN; omega
  have hfit : cbN words c0.toNat i.toNat + kN words i.toNat ≤ t.s.length := by unfold cbN; omega
  obtain ⟨h2, _⟩ := lay_forN_pushed _
    (fun j => [t.s.getD (cbN words c0.toNat i.toNat + j) zero]) _ t' (by
      intro j t'' ys hj hq h
      obtain ⟨hpush, _, _⟩ := pushM_pushed h
      have hroom := (pushM_live h).2.1
      rw [(hp.trans hq).s, List.length_append] at hroom
      rw [hk] at hj
      have hcb := cbOf_nat W words claims pf hw c0 i (by omega) (by omega)
      have hidx : (cbOf (V W words claims pf) c0 i + j).toNat = cbN words c0.toNat i.toNat + j.toNat := by
        rw [toNat_add_lt _ _ (by omega), hcb]
      have hv : getM t'' (cbOf (V W words claims pf) c0 i + j)
          = t.s.getD (cbN words c0.toNat i.toNat + j.toNat) zero := by
        rw [getM_pushed (hp.trans hq) (by omega)]
        unfold getM; rw [hidx]
      rw [← hv]
      exact hpush) (fun _ _ h => (pushM_live h).1) h
  rw [hk, ← List.map_eq_flatMap, lay_map_getD_sl _ _ _ _ hfit] at h2
  exact h2

/-- **Then the final polynomial**: the loop over the final coefficients, when it ends live, started
live and pushed what the proof holds. -/
theorem finalCopy_pushed (t : Tok F Dg S)
    (hl : (forN (fun j t => Ops.push t (Ops.pext (H := V W words claims pf) 1 0 j)) 0
        (finalDim (V W words claims pf)) t).err = 0) :
    Pushed t (forN (fun j t => Ops.push t (Ops.pext (H := V W words claims pf) 1 0 j)) 0
        (finalDim (V W words claims pf)) t)
      ((List.range (fD words)).map fun j => pextM W pf 1 0 (UInt64.ofNat j))
    ∧ t.err = 0 := by
  have h := forN_pushed (fun j => pextM W pf 1 0 j) _ (fun _ _ => rfl) 0 (finalDim (V W words claims pf)) t hl
  simp only [UInt64.zero_add] at h
  exact h

end model

#assert_std_axioms wordsOk_nat offOf_nat cbOf_nat wbOf_nat coins_shape sumcheckCopy_pushed finalCopy_pushed

end Dsig.Verifier.WhirCModel
