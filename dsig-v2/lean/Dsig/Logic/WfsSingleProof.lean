import Dsig.Logic.WfsSingleSpec
import Dsig.Logic.WfsCompress
import Dsig.Tactics.StdAxioms

/-!
# One order for well-founded certificates

The same order can serve both roles in the dual certificate. To go the
other way, concatenate the order on decided atoms with the reduct order
on undefined atoms. Compressing this order must preserve ties, since a
false positive premise can block a rule at the very rank of its head.
-/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

variable {P : GroundProgram} {t f : AtomSet} {rank : Nat → Nat}
  {sigma ellS : Nat → BitVec 64}

/-- Every rule of the positive reduct with nonfalse positive premises has
a nonfalse head. Otherwise the required blocker would be absent. -/
theorem DecidedCert.closed_s (h : DecidedCert P t f rank) (r : GroundRule) (hr : r ∈ P.rules)
    (hp : ∀ b ∈ r.pos, f b = false) (hn : ∀ c ∈ r.neg, t c = false) : f r.head = false := by
  cases ha : f r.head with
  | false => rfl
  | true =>
    rcases h.f_unfounded r.head ha r hr rfl with ⟨b, hb, hfb, _⟩ | ⟨c, hc, htc, _⟩
    · exact hfb.symm.trans (hp b hb)
    · exact htc.symm.trans (hn c hc)

/-- Nonfalse heads have descending positive support in the reduct.
True heads already have stronger support in the first test. -/
theorem SingleRankCert.s_rank (h : SingleRankCert P t f rank)
    (a : Nat) (ha : a < P.numAtoms) (hfa : f a = false) :
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ c ∈ r.neg, t c = false) ∧
      (∀ b ∈ r.pos, f b = false ∧ rank b < rank a) := by
  cases hta : t a with
  | false => exact h.u_rank a ha hta hfa
  | true =>
    obtain ⟨r, hr, he, hp, hn⟩ := h.t_rank a hta
    refine ⟨r, hr, he, ?_, ?_⟩
    · intro c hc
      have hfc := (hn c hc).1
      cases htc : t c with
      | false => rfl
      | true => exact False.elim (h.disjoint c (h.bounded_f c hfc) ⟨htc, hfc⟩)
    · intro b hb
      obtain ⟨htb, hlt⟩ := hp b hb
      refine ⟨?_, hlt⟩
      cases hfb : f b with
      | false => rfl
      | true => exact False.elim (h.disjoint b (h.bounded_t b htb) ⟨htb, hfb⟩)

/-- A single bounded rank fits both unsigned columns, including every
borrow witness needed to compare them. -/
theorem SingleRankCert.toDual (h : SingleRankCert P t f rank) (wf : P.WF) :
    DualRankCert P t f (fun a => BitVec.ofNat 64 (rank a)) (fun a => BitVec.ofNat 64 (rank a)) := by
  let word := fun a => BitVec.ofNat 64 (rank a)
  have read (a : Nat) (ha : a < P.numAtoms) : (word a).toNat = rank a := by
    have := h.bounded_rank a ha
    have := wf.2.1
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rank a < 2^64 by omega)]
  have lt {a b : Nat} (ha : a < P.numAtoms) (hb : b < P.numAtoms) (hlt : rank a < rank b) :
      ∃ d, borrow64Eq (word a) (word b) d ∧ d >>> 63 = 1#64 := by
    have hd := computeBorrow64_spec (word a) (word b)
    refine ⟨_, hd, (borrow64Eq_lt_iff hd).mpr ?_⟩
    rwa [read a ha, read b hb]
  refine ⟨h.bounded_t, h.bounded_f, h.disjoint, ?_, ?_, h.closed_t, h.closed_s, ?_⟩
  · intro a hta
    obtain ⟨r, hr, he, hp, hn⟩ := h.t_rank a hta
    refine ⟨r, hr, he, ?_, ?_⟩
    · intro b hb
      obtain ⟨htb, hlt⟩ := hp b hb
      exact ⟨htb, lt (h.bounded_t b htb) (h.bounded_t a hta) hlt⟩
    · intro c hc
      obtain ⟨hfc, hlt⟩ := hn c hc
      exact ⟨hfc, lt (h.bounded_f c hfc) (h.bounded_t a hta) hlt⟩
  · intro a hfa r hr he
    rcases h.f_unfounded a hfa r hr he with ⟨b, hb, hfb, hle⟩ | ⟨c, hc, htc, hlt⟩
    · have hd := computeBorrow64_spec (word a) (word b)
      refine Or.inl ⟨b, hb, hfb, _, hd, (borrow64Eq_le_iff hd).mpr ?_⟩
      rwa [read a (h.bounded_f a hfa), read b (h.bounded_f b hfb)]
    · exact Or.inr ⟨c, hc, htc, lt (h.bounded_t c htc) (h.bounded_f a hfa) hlt⟩
  · intro a ha hfa
    obtain ⟨r, hr, he, hn, hp⟩ := h.s_rank a ha hfa
    refine ⟨r, hr, he, hn, ?_⟩
    intro b hb
    obtain ⟨hfb, hlt⟩ := hp b hb
    exact ⟨hfb, lt ((wf.2.2 r hr).2.1 b hb) ha hlt⟩

/-- Decode the very rank supplied in an assignment with equal rank words.
No renumbering or change of witness is needed. -/
theorem ofDual (wf : P.WF) (h : DualRankCert P t f sigma ellS)
    (he : ∀ a, a < P.numAtoms → ellS a = sigma a)
    (hb : ∀ a, a < P.numAtoms → (sigma a).toNat < P.numAtoms) :
    SingleRankCert P t f (fun a => (sigma a).toNat) := by
  refine ⟨⟨h.bounded_t, h.bounded_f, h.disjoint, hb, h.closed_t, ?_, ?_⟩, ?_⟩
  · intro a hta
    obtain ⟨r, hr, head, hp, hn⟩ := h.t_rank a hta
    refine ⟨r, hr, head, ?_, ?_⟩
    · intro b hpos
      obtain ⟨htb, _, hd, hs⟩ := hp b hpos
      exact ⟨htb, (borrow64Eq_lt_iff hd).mp hs⟩
    · intro c hneg
      obtain ⟨hfc, _, hd, hs⟩ := hn c hneg
      exact ⟨hfc, (borrow64Eq_lt_iff hd).mp hs⟩
  · intro a hfa r hr head
    rcases h.f_unfounded a hfa r hr head with
      ⟨b, hpos, hfb, _, hd, hs⟩ | ⟨c, hneg, htc, _, hd, hs⟩
    · exact Or.inl ⟨b, hpos, hfb, (borrow64Eq_le_iff hd).mp hs⟩
    · exact Or.inr ⟨c, hneg, htc, (borrow64Eq_lt_iff hd).mp hs⟩
  · intro a ha _ hfa
    obtain ⟨r, hr, head, hn, hp⟩ := h.s_rank a ha hfa
    refine ⟨r, hr, head, hn, ?_⟩
    intro b hpos
    obtain ⟨hfb, _, hd, hs⟩ := hp b hpos
    rw [he b ((wf.2.2 r hr).2.1 b hpos), he a ha] at hd
    exact ⟨hfb, (borrow64Eq_lt_iff hd).mp hs⟩

/-- The extra high bit separates undefined atoms from all decided atoms. -/
def jointKey (t f : AtomSet) (sigma ellS : Nat → BitVec 64) (a : Nat) : Nat :=
  if t a || f a then (sigma a).toNat else 2^64 + (ellS a).toNat

/-- Construct a rank array from the solver's two level mappings.
Each key lookup reads at most two status bits and one level. -/
def generate (n : Nat) (t f : AtomSet) (sigma ellS : Nat → BitVec 64) : Array Nat :=
  compress n (jointKey t f sigma ellS)

/-- For any valid pair of level mappings, the generated array has one
entry per atom and passes the three tests. -/
theorem generate_spec (wf : P.WF) (h : DualRankCert P t f sigma ellS) :
    (generate P.numAtoms t f sigma ellS).size = P.numAtoms ∧
    SingleRankCert P t f (fun a => (generate P.numAtoms t f sigma ellS).getD a 0) := by
  have bounds (a : Nat) (_ : a < P.numAtoms) : jointKey t f sigma ellS a < 2^65 := by
    unfold jointKey
    have := (sigma a).isLt
    have := (ellS a).isLt
    split <;> omega
  obtain ⟨size, bound, ord⟩ := compress_spec P.numAtoms (jointKey t f sigma ellS) bounds
  refine ⟨size, ⟨h.bounded_t, h.bounded_f, h.disjoint, bound, h.closed_t, ?_, ?_⟩, ?_⟩
  · intro a hta
    obtain ⟨r, hr, he, hp, hn⟩ := h.t_rank a hta
    refine ⟨r, hr, he, ?_, ?_⟩
    · intro b hb
      obtain ⟨htb, d, hd, hs⟩ := hp b hb
      refine ⟨htb, (ord b (h.bounded_t b htb) a (h.bounded_t a hta)).mpr ?_⟩
      simpa [jointKey, htb, hta] using (borrow64Eq_lt_iff hd).mp hs
    · intro c hc
      obtain ⟨hfc, d, hd, hs⟩ := hn c hc
      refine ⟨hfc, (ord c (h.bounded_f c hfc) a (h.bounded_t a hta)).mpr ?_⟩
      simpa [jointKey, hfc, hta] using (borrow64Eq_lt_iff hd).mp hs
  · intro a hfa r hr he
    rcases h.f_unfounded a hfa r hr he with
      ⟨b, hb, hfb, d, hd, hs⟩ | ⟨c, hc, htc, d, hd, hs⟩
    · refine Or.inl ⟨b, hb, hfb, Nat.le_of_not_lt ?_⟩
      intro hlt
      have hk := (ord a (h.bounded_f a hfa) b (h.bounded_f b hfb)).mp hlt
      exact Nat.not_lt_of_ge ((borrow64Eq_le_iff hd).mp hs) (by simpa [jointKey, hfa, hfb] using hk)
    · refine Or.inr ⟨c, hc, htc, (ord c (h.bounded_t c htc) a (h.bounded_f a hfa)).mpr ?_⟩
      simpa [jointKey, htc, hfa] using (borrow64Eq_lt_iff hd).mp hs
  · intro a ha hta hfa
    obtain ⟨r, hr, he, hn, hp⟩ := h.s_rank a ha hfa
    refine ⟨r, hr, he, hn, ?_⟩
    intro b hb
    obtain ⟨hfb, d, hd, hs⟩ := hp b hb
    refine ⟨hfb, (ord b ((wf.2.2 r hr).2.1 b hb) a ha).mpr ?_⟩
    cases htb : t b with
    | false => simpa [jointKey, hta, hfa, htb, hfb] using (borrow64Eq_lt_iff hd).mp hs
    | true =>
      simp only [jointKey, hta, hfa, htb, Bool.true_or, Bool.or_false, ↓reduceIte, Bool.false_eq_true]
      have := (sigma b).isLt
      omega

/-- End-to-end reference generator. Computing the model and its stage
numbers is separate from the linear conversion in `generate`. -/
def canonicalRanks (P : GroundProgram) : Array Nat :=
  generate P.numAtoms (wfsT P) (wfsF P) (canonicalSigma P) (canonicalEllS P)

theorem canonicalRanks_spec (wf : P.WF) :
    (canonicalRanks P).size = P.numAtoms ∧
    SingleRankCert P (wfsT P) (wfsF P) (fun a => (canonicalRanks P).getD a 0) :=
  generate_spec wf (dualRank_complete wf)

/-! ## Exactness

The direct argument, on ranks and levels that are natural numbers. Nothing
here is encoded in words, so the number of atoms is not bounded.
-/

/-- An unfounded set lies outside the least model of the reduct. -/
private theorem unfounded_sub {T X : AtomSet}
    (hX : ∀ a, X a = true → a < P.numAtoms ∧ ∀ r ∈ P.rules, r.head = a →
      (∃ b ∈ r.pos, X b = true) ∨ (∃ c ∈ r.neg, T c = true)) :
    SubSet X (complGamma P T) := by
  intro a ha
  refine complGamma_iff.mpr ⟨(hX a ha).1, ?_⟩
  have sub : SubSet (gamma P T) (fun x => gamma P T x && !X x) := by
    apply gamma_least
    intro y hy
    obtain ⟨bound, r, hr, he, hp, hn⟩ := reductTp_iff.mp hy
    have inG : gamma P T y = true := by
      rw [← gamma_fix P T y]
      exact reductTp_iff.mpr ⟨bound, r, hr, he, fun b hb => ((Bool.and_eq_true _ _).mp (hp b hb)).1, hn⟩
    cases hxy : X y with
    | false => simp [inG, hxy]
    | true =>
      rcases (hX y hxy).2 r hr he with ⟨b, hb, h⟩ | ⟨c, hc, h⟩
      · have := ((Bool.and_eq_true _ _).mp (hp b hb)).2
        simp [h] at this
      · exact Bool.noConfusion ((hn c hc).symm.trans h)
  cases hg : gamma P T a with
  | false => rfl
  | true => simpa [ha] using sub a hg

/-- True atoms of rank at most `k` and false atoms of rank at most `k` are
true and false in the model. -/
private theorem DecidedCert.below (h : DecidedCert P t f rank) (k : Nat) :
    (∀ a, t a = true → rank a ≤ k → wfsT P a = true) ∧
    (∀ a, f a = true → rank a ≤ k → wfsF P a = true) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hf : ∀ a, f a = true → rank a ≤ k → wfsF P a = true := by
      have sub : SubSet (fun x => f x && decide (rank x ≤ k)) (complGamma P (wfsT P)) := by
        apply unfounded_sub
        intro a ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        refine ⟨h.bounded_f a ha.1, ?_⟩
        intro r hr he
        rcases h.f_unfounded a ha.1 r hr he with ⟨b, hb, hfb, hle⟩ | ⟨c, hc, htc, hlt⟩
        · refine Or.inl ⟨b, hb, ?_⟩
          simp only [hfb, Bool.true_and, decide_eq_true_eq]
          omega
        · exact Or.inr ⟨c, hc, (ih (rank c) (by omega)).1 c htc (Nat.le_refl _)⟩
      intro a ha hk
      rw [← wfs_fix_F P a]
      exact sub a (by simp [ha, hk])
    refine ⟨?_, hf⟩
    intro a ha hk
    obtain ⟨r, hr, he, hp, hn⟩ := h.t_rank a ha
    rw [← wfs_fix_T P a]
    refine tpOp_iff.mpr ⟨h.bounded_t a ha, r, hr, he, ?_, ?_⟩
    · intro b hb
      obtain ⟨htb, hlt⟩ := hp b hb
      exact (ih (rank b) (by omega)).1 b htb (Nat.le_refl _)
    · intro c hc
      obtain ⟨hfc, hlt⟩ := hn c hc
      exact hf c hfc (by omega)

/-- The atoms that are not false are the least model of the reduct. -/
private theorem SingleRankCert.upper (h : SingleRankCert P t f rank) (hr : InRange P) (a : Nat) :
    complGamma P t a = f a := by
  have sub : SubSet f (complGamma P t) := by
    apply unfounded_sub
    intro a ha
    refine ⟨h.bounded_f a ha, ?_⟩
    intro r hr he
    rcases h.f_unfounded a ha r hr he with ⟨b, hb, hfb, _⟩ | ⟨c, hc, htc, _⟩
    · exact Or.inl ⟨b, hb, hfb⟩
    · exact Or.inr ⟨c, hc, htc⟩
  have derived (k : Nat) : ∀ a, a < P.numAtoms → f a = false → rank a = k → gamma P t a = true := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a ha hfa hk
      obtain ⟨r, hmem, he, hn, hp⟩ := h.s_rank a ha hfa
      rw [← gamma_fix P t a]
      refine reductTp_iff.mpr ⟨ha, r, hmem, he, ?_, hn⟩
      intro b hb
      obtain ⟨hfb, hlt⟩ := hp b hb
      exact ih (rank b) (by omega) b ((hr r hmem).2.1 b hb) hfb rfl
  cases hfa : f a with
  | true => exact sub a hfa
  | false =>
    cases hc : complGamma P t a with
    | false => rfl
    | true =>
      obtain ⟨ha, hg⟩ := complGamma_iff.mp hc
      exact Bool.noConfusion (hg.symm.trans (derived (rank a) a ha hfa rfl))

/-- The iteration of the well-founded operator stays inside a certificate. -/
private theorem SingleRankCert.stages (h : SingleRankCert P t f rank) (hr : InRange P) (k : Nat) :
    SubSet (wfsIter P k).1 t ∧ SubSet (wfsIter P k).2 f := by
  induction k with
  | zero => exact ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
  | succ k ih =>
    constructor
    · intro a ha
      obtain ⟨_, r, hmem, rfl, hp, hn⟩ := tpOp_iff.mp ha
      exact h.closed_t r hmem (fun b hb => ih.1 b (hp b hb)) (fun c hc => ih.2 c (hn c hc))
    · intro a ha
      obtain ⟨bound, hneg⟩ := complGamma_iff.mp ha
      rw [← h.upper hr a]
      refine complGamma_iff.mpr ⟨bound, ?_⟩
      cases hg : gamma P t a with
      | false => rfl
      | true => exact (gamma_anti P ih.1 a hg).symm.trans hneg

/-- Decided atoms by the stage at which the iteration decides them, then the
undefined atoms by the step at which the reduct derives them. -/
def modelKey (P : GroundProgram) (a : Nat) : Nat :=
  if wfsT P a || wfsF P a then canonicalSigmaNat P a else P.numAtoms + 1 + canonicalEllSNat P a

/-- The rank of an atom is the number of atoms with a smaller key. -/
def modelRank (P : GroundProgram) (a : Nat) : Nat :=
  ((List.range P.numAtoms).filter fun b => decide (modelKey P b < modelKey P a)).length

private theorem modelRank_le {a b : Nat} (h : modelKey P b ≤ modelKey P a) :
    modelRank P b ≤ modelRank P a := by
  apply filter_len_le
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

private theorem modelRank_lt {a b : Nat} (hb : b < P.numAtoms) (h : modelKey P b < modelKey P a) :
    modelRank P b < modelRank P a := by
  apply filter_len_lt
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega
  · exact ⟨b, List.mem_range.mpr hb, by simp, by simpa using h⟩

private theorem modelRank_bound {a : Nat} (ha : a < P.numAtoms) : modelRank P a < P.numAtoms := by
  have := filter_len_lt (List.range P.numAtoms) (fun b => decide (modelKey P b < modelKey P a))
    (fun _ => true) (fun _ _ _ => rfl) ⟨a, List.mem_range.mpr ha, by simp, rfl⟩
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range] at this

private theorem key_decided {a : Nat} (h : wfsT P a = true ∨ wfsF P a = true) :
    modelKey P a = canonicalSigmaNat P a := by
  rcases h with h | h <;> simp [modelKey, h]

/-- The well-founded model passes the three tests with `modelRank`. -/
theorem modelRank_spec (hr : InRange P) : SingleRankCert P (wfsT P) (wfsF P) (modelRank P) := by
  refine ⟨⟨fun _ => wfs_bounded_T P, fun _ => wfs_bounded_F P, fun a _ => wfs_disjoint P a,
    fun _ => modelRank_bound, ?_, ?_, ?_⟩, ?_⟩
  · intro r hmem hp hn
    rw [← wfs_fix_T P r.head]
    exact tpOp_iff.mpr ⟨(hr r hmem).1, r, hmem, rfl, hp, hn⟩
  · intro a ha
    obtain ⟨pos, le, now, _⟩ := canonicalSigmaNat_spec_T ha
    obtain ⟨j, hj⟩ : ∃ j, canonicalSigmaNat P a = j + 1 := ⟨canonicalSigmaNat P a - 1, by omega⟩
    rw [hj] at now le
    obtain ⟨_, r, hmem, he, hp, hn⟩ := tpOp_iff.mp now
    refine ⟨r, hmem, he, ?_, ?_⟩
    · intro b hb
      have htb : wfsT P b = true := (wfsIter_mono_le P (show j ≤ P.numAtoms by omega)).1 b (hp b hb)
      have := canonicalSigmaNat_le_of_T (show j ≤ P.numAtoms by omega) (hp b hb)
      refine ⟨htb, modelRank_lt (wfs_bounded_T P htb) ?_⟩
      rw [key_decided (Or.inl htb), key_decided (Or.inl ha)]
      omega
    · intro c hc
      have hfc : wfsF P c = true := (wfsIter_mono_le P (show j ≤ P.numAtoms by omega)).2 c (hn c hc)
      have := canonicalSigmaNat_le_of_F (show j ≤ P.numAtoms by omega) (hn c hc)
      refine ⟨hfc, modelRank_lt (wfs_bounded_F P hfc) ?_⟩
      rw [key_decided (Or.inr hfc), key_decided (Or.inl ha)]
      omega
  · intro a ha r hmem he
    obtain ⟨pos, le, now, _⟩ := canonicalSigmaNat_spec_F ha
    obtain ⟨j, hj⟩ : ∃ j, canonicalSigmaNat P a = j + 1 := ⟨canonicalSigmaNat P a - 1, by omega⟩
    rw [hj] at now le
    obtain ⟨bound, hneg⟩ := complGamma_iff.mp now
    apply Classical.byContradiction
    intro no
    have negFree : ∀ c ∈ r.neg, (wfsIter P j).1 c = false := by
      intro c hc
      cases htc : (wfsIter P j).1 c with
      | false => rfl
      | true =>
        have hc' : wfsT P c = true := (wfsIter_mono_le P (show j ≤ P.numAtoms by omega)).1 c htc
        have := canonicalSigmaNat_le_of_T (show j ≤ P.numAtoms by omega) htc
        refine False.elim (no (Or.inr ⟨c, hc, hc', modelRank_lt (wfs_bounded_T P hc') ?_⟩))
        rw [key_decided (Or.inl hc'), key_decided (Or.inr ha)]
        omega
    have posIn : ∀ b ∈ r.pos, gamma P (wfsIter P j).1 b = true := by
      intro b hb
      cases hg : gamma P (wfsIter P j).1 b with
      | true => rfl
      | false =>
        have hb1 : (wfsIter P (j+1)).2 b = true := complGamma_iff.mpr ⟨(hr r hmem).2.1 b hb, hg⟩
        have hb' : wfsF P b = true := (wfsIter_mono_le P le).2 b hb1
        have := canonicalSigmaNat_le_of_F le hb1
        refine False.elim (no (Or.inl ⟨b, hb, hb', modelRank_le ?_⟩))
        rw [key_decided (Or.inr hb'), key_decided (Or.inr ha)]
        omega
    have : gamma P (wfsIter P j).1 a = true := by
      rw [← gamma_fix P (wfsIter P j).1 a]
      exact reductTp_iff.mpr ⟨bound, r, hmem, he, posIn, negFree⟩
    exact Bool.noConfusion (hneg.symm.trans this)
  · intro a ha hta hfa
    have hg : gamma P (wfsT P) a = true := by
      cases hg : gamma P (wfsT P) a with
      | true => rfl
      | false =>
        have := complGamma_iff.mpr ⟨ha, hg⟩
        rw [wfs_fix_F P a] at this
        exact Bool.noConfusion (hfa.symm.trans this)
    obtain ⟨pos, le, now, _⟩ := canonicalEllSNat_spec hg
    obtain ⟨j, hj⟩ : ∃ j, canonicalEllSNat P a = j + 1 := ⟨canonicalEllSNat P a - 1, by omega⟩
    rw [hj] at now le
    obtain ⟨_, r, hmem, he, hp, hn⟩ := reductTp_iff.mp now
    refine ⟨r, hmem, he, hn, ?_⟩
    intro b hb
    have hbn := (hr r hmem).2.1 b hb
    have hfb : wfsF P b = false := by
      cases hfb : wfsF P b with
      | false => rfl
      | true =>
        rw [← wfs_fix_F P b] at hfb
        exact Bool.noConfusion ((complGamma_iff.mp hfb).2.symm.trans
          (reductStage_sub_gamma P (wfsT P) j b (hp b hb)))
    refine ⟨hfb, modelRank_lt hbn ?_⟩
    have key : modelKey P a = P.numAtoms + 1 + (j + 1) := by simp [modelKey, hta, hfa, hj]
    rw [key]
    cases htb : wfsT P b with
    | true =>
      rw [key_decided (Or.inl htb)]
      have := (canonicalSigmaNat_spec_T htb).2.1
      omega
    | false =>
      have := canonicalEllSNat_le_of_stage (show j ≤ P.numAtoms by omega) (hp b hb)
      simp only [modelKey, htb, hfb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Exact classification for arbitrary claimed true and false sets, on any
finite number of atoms. -/
theorem wfsSingleRank_iff (hr : InRange P) (t f : AtomSet) :
    (∃ rank, SingleRankCert P t f rank) ↔ SameSet t (wfsT P) ∧ SameSet f (wfsF P) := by
  constructor
  · rintro ⟨rank, h⟩
    have sub := h.stages hr P.numAtoms
    exact ⟨fun a => Bool.eq_iff_iff.mpr ⟨fun ha => (h.below _).1 a ha (Nat.le_refl _), sub.1 a⟩,
      fun a => Bool.eq_iff_iff.mpr ⟨fun ha => (h.below _).2 a ha (Nat.le_refl _), sub.2 a⟩⟩
  · rintro ⟨ht, hf⟩
    rw [show t = wfsT P from funext ht, show f = wfsF P from funext hf]
    exact ⟨_, modelRank_spec hr⟩

#assert_std_axioms SingleRankCert.toDual ofDual generate_spec canonicalRanks_spec modelRank_spec
  wfsSingleRank_iff

/-! ## Alternating characterization

The imported iteration takes a single immediate-consequence step for the
true set at a time. The alternating operator instead saturates the reduct
at each step. Compare their limits by the least prefixed point property.
-/

private theorem wfsT_least (u : AtomSet) (hu : SubSet (gamma P (gamma P u)) u) :
    SubSet (wfsT P) u := by
  have stage (k : Nat) :
      SubSet (wfsIter P k).1 (gamma P (gamma P u)) ∧
      SubSet (wfsIter P k).2 (complGamma P u) := by
    induction k with
    | zero => exact ⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
    | succ k ih =>
      constructor
      · intro a ha
        obtain ⟨bound, r, hr, he, hp, hn⟩ := tpOp_iff.mp ha
        rw [← gamma_fix P (gamma P u) a]
        exact reductTp_iff.mpr ⟨bound, r, hr, he, fun b hb => ih.1 b (hp b hb),
          fun c hc => (complGamma_iff.mp (ih.2 c (hn c hc))).2⟩
      · intro a ha
        obtain ⟨bound, hneg⟩ := complGamma_iff.mp ha
        refine complGamma_iff.mpr ⟨bound, ?_⟩
        cases ha' : gamma P u a with
        | false => rfl
        | true =>
          have hpos := gamma_anti P (fun b hb => hu b (ih.1 b hb)) a ha'
          exact hpos.symm.trans hneg
  exact fun a ha => hu a ((stage P.numAtoms).1 a ha)

private theorem gammaSquared_sub (range : InRange P) :
    SubSet (gamma P (gamma P (wfsT P))) (wfsT P) := by
  apply gamma_least
  intro a ha
  obtain ⟨bound, r, hr, he, hp, hn⟩ := reductTp_iff.mp ha
  rw [← wfs_fix_T P a]
  refine tpOp_iff.mpr ⟨bound, r, hr, he, hp, ?_⟩
  intro c hc
  rw [← wfs_fix_F P c]
  exact complGamma_iff.mpr ⟨(range r hr).2.2 c hc, hn c hc⟩

/-- The true set is the least fixed point of Γ² and its upper partner
Γ(t) is the complement of the false set inside the program. -/
theorem wfsSingleRank_gamma_iff (hr : InRange P) (t f : AtomSet) :
    (∃ rank, SingleRankCert P t f rank) ↔
      SameSet t (gamma P (gamma P t)) ∧
      (∀ u, SubSet (gamma P (gamma P u)) u → SubSet t u) ∧
      SameSet f (complGamma P t) := by
  rw [wfsSingleRank_iff hr t f]
  have sub := gammaSquared_sub hr
  constructor
  · rintro ⟨ht, hf⟩
    rw [show t = wfsT P from funext ht, show f = wfsF P from funext hf]
    refine ⟨?_, wfsT_least, fun a => (wfs_fix_F P a).symm⟩
    have rev := wfsT_least _ (gamma_anti P (gamma_anti P sub))
    exact fun a => Bool.eq_iff_iff.mpr ⟨rev a, sub a⟩
  · rintro ⟨fix, least, upper⟩
    have le := least _ sub
    have ge := wfsT_least t (P := P) (fun a h => (fix a).trans h)
    have eq : SameSet t (wfsT P) := fun a => Bool.eq_iff_iff.mpr ⟨le a, ge a⟩
    rw [show t = wfsT P from funext eq] at upper
    exact ⟨eq, fun a => (upper a).trans (wfs_fix_F P a)⟩

#assert_std_axioms wfsSingleRank_gamma_iff

end Dsig.Logic.WfsSingleRank
