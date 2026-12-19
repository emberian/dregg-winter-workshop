import PanZk.Zkvm.KeyWeightCMain

/-! # The compiled bounds decision

`Dsig.Sheetpan.KeyWeightC.small`, the scalar decision `sp_small` exports,
implies `KeySmall` of the key it reads (`small_sound`), so a key it admits
meets `KeyWeightCMain.compiled_eq`'s hypothesis: the compiled weight and
correction of an admitted key are `KeyWeight`'s.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.KeyWeight (Key)

set_option autoImplicit false

theorem loop_and (n : UInt64) (q : UInt64 → Bool) :
    loop n (fun acc k => acc && q k) 0 true = true ↔ ∀ k < n.toNat, q (UInt64.ofNat k) = true := by
  rw [loop_eq]
  have : ∀ (xs : List Nat) (b : Bool),
      xs.foldl (fun acc k => acc && q (UInt64.ofNat k)) b = (b && xs.all fun k => q (UInt64.ofNat k)) := by
    intro xs; induction xs with
    | nil => intro b; simp
    | cons x xs ih => intro b; rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  rw [this, Bool.true_and, List.all_eq_true]
  simp

theorem all_iff (n : UInt64) (p : UInt64 → Bool) :
    all n p = true ↔ ∀ k < n.toNat, p (UInt64.ofNat k) = true := loop_and n p

theorem lt28_iff (x : UInt64) : lt28 x = true ↔ x.toNat < 2 ^ 28 := by
  simp [lt28, UInt64.lt_iff_toNat_lt]

theorem forall_recs {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) (P : α → Prop) :
    (∀ r ∈ recs w c o size f, P r) ↔ ∀ k < (w c).toNat, P (f (w o + size * UInt64.ofNat k)) := by
  constructor
  · intro h k hk; exact h _ (mem_recs.2 ⟨k, hk, rfl⟩)
  · intro h r hr; obtain ⟨k, hk, rfl⟩ := mem_recs.1 hr; exact h k hk

section small

variable {env : Env}

theorem laneOk_mag (o : UInt64) (h : laneOk (Model env) o = true) : laneMag (decLane env.w o) < 2 ^ 28 := by
  unfold laneOk at h
  simp only [rd_eq] at h
  by_cases ht : (env.w o == 1 || env.w o == 2 || env.w o == 3) = true
  · rw [laneMag_decLane env.w o ht]
    simp only [ht, Bool.not_true, Bool.false_or] at h
    exact (lt28_iff _).1 h
  · have h1 : (env.w o == 1) = false := by simp_all
    have h2 : (env.w o == 2) = false := by simp_all
    have h3 : (env.w o == 3) = false := by simp_all
    unfold decLane
    simp only [h1, h2, h3, Bool.false_eq_true, ite_false]
    split <;> simp [laneMag]

theorem termsOk_mag (s size : UInt64) (h : termsOk (Model env) s size = true) :
    ∀ k < (env.w s).toNat, laneMag (decLane env.w (env.w (s + 1) + size * UInt64.ofNat k + 2)) < 2 ^ 28 := by
  unfold termsOk at h
  simp only [rd_eq] at h
  intro k hk
  exact laneOk_mag _ ((all_iff _ _).1 h k hk)

theorem wRowOk_small (r : UInt64) (h : wRowOk (Model env) r = true) : wRowSmall (decWRow env.w r) := by
  unfold wRowOk at h
  simp only [rd_eq, Bool.and_eq_true, Bool.or_eq_true, lt28_iff] at h
  obtain ⟨⟨⟨⟨⟨hs, hc⟩, ha⟩, hb⟩, hcc⟩, hx⟩ := h
  refine ⟨hs, hc, ?_, ?_⟩
  · intro t ht
    simp only [decWRow, decWLin, List.mem_append] at ht
    rcases ht with (ht | ht) | ht <;> obtain ⟨k, hk, rfl⟩ := mem_recs.1 ht
    · exact termsOk_mag _ _ ha k hk
    · exact termsOk_mag _ _ hb k hk
    · exact termsOk_mag _ _ hcc k hk
  · intro bc hbc
    simp only [decWRow] at hbc
    split at hbc
    · simp at hbc
    · rename_i hne
      rcases hx with hx | hx
      · exact absurd hx hne
      · obtain ⟨⟨h16, h14⟩, h15⟩ := hx
        cases hbc
        exact ⟨h16, h14, h15⟩

theorem eRowOk_small (r : UInt64) (h : eRowOk (Model env) r = true) : rowSmall (decRow env.w r) := by
  unfold eRowOk at h
  simp only [rd_eq, Bool.and_eq_true, lt28_iff] at h
  obtain ⟨⟨⟨⟨hs, hc⟩, ha⟩, hb⟩, hcc⟩ := h
  refine ⟨hs, hc, ?_⟩
  intro t ht
  simp only [decRow, decLin, List.mem_append] at ht
  rcases ht with (ht | ht) | ht <;> obtain ⟨k, hk, rfl⟩ := mem_recs.1 ht
  · exact termsOk_mag _ _ ha k hk
  · exact termsOk_mag _ _ hb k hk
  · exact termsOk_mag _ _ hcc k hk

theorem words_small (h : all (env.w 3) (fun m => wRegOk (Model env) (env.w 4 + 6 * m)) = true) :
    ∀ r ∈ (decKey env.w).words, (∀ row ∈ r.region.rows, wRowSmall row) ∧ r.region.wordVars < 2 ^ 28 ∧
      r.region.laneVars < 32 ∧ r.minRowVars < 32 := by
  simp only [decKey]
  rw [forall_recs]
  intro k hk
  have h := (all_iff _ _).1 h k hk
  unfold wRegOk at h
  simp only [rd_eq, Bool.and_eq_true, lt28_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
  obtain ⟨⟨⟨hrows, hwv⟩, hlv⟩, hmr⟩ := h
  refine ⟨?_, hwv, hlv, hmr⟩
  simp only [decWRegion]
  rw [forall_recs]
  intro i hi
  exact wRowOk_small _ ((all_iff _ _).1 hrows i hi)

theorem exts_small (h : all (env.w 5) (fun m => eRegOk (Model env) (env.w 6 + 10 * m)) = true) :
    ∀ r ∈ (decKey env.w).exts, (∀ row ∈ r.rows, rowSmall row) ∧ r.laneVars < 32 ∧ r.slotVars < 2 ^ 28 ∧
      r.minRowVars < 32 := by
  simp only [decKey]
  rw [forall_recs]
  intro k hk
  have h := (all_iff _ _).1 h k hk
  unfold eRegOk at h
  simp only [rd_eq, Bool.and_eq_true, lt28_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
  obtain ⟨⟨⟨hrows, hlv⟩, hsv⟩, hmr⟩ := h
  refine ⟨?_, hlv, hsv, hmr⟩
  simp only [decRegion]
  rw [forall_recs]
  intro i hi
  exact eRowOk_small _ ((all_iff _ _).1 hrows i hi)

theorem link_small (h : linkOk (Model env) = true) : LinkSmall env.w := by
  unfold linkOk at h
  simp only [rd_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hsegs, hr⟩, ht⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have := (all_iff _ _).1 hsegs s.toNat (UInt64.lt_iff_toNat_lt.1 hs)
    simp only [UInt64.ofNat_toNat, Bool.and_eq_true, lt28_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at this
    exact ⟨by simpa using this.1, this.2⟩
  · simp only [decKey]
    rw [forall_recs]
    intro k hk
    have h := (all_iff _ _).1 hr k hk
    simp only [Bool.and_eq_true, lt28_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
    obtain ⟨⟨⟨⟨⟨h1, h4⟩, h2⟩, h5⟩, h6⟩, hp⟩ := h
    refine ⟨h1, h4, h2, h5, h6, ?_⟩
    simp only [decLink]
    rw [forall_recs]
    intro j hj
    have := (all_iff _ _).1 hp j hj
    simp only [Bool.and_eq_true, lt28_iff] at this
    exact this
  · simp only [decKey]
    rw [forall_recs]
    intro k hk
    have h := (all_iff _ _).1 ht k hk
    simp only [Bool.and_eq_true, lt28_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h2⟩, h5⟩, h8⟩, h9⟩, hp⟩ := h
    refine ⟨ha, hb, hc, h2, h5, h8, h9, ?_⟩
    simp only [decTriple]
    rw [forall_recs]
    intro j hj
    have := (all_iff _ _).1 hp j hj
    simp only [Bool.and_eq_true, lt28_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

theorem recLt_field (c o size : UInt64) (idx : UInt64 → Bool) (h : recLt (Model env) c o size idx = true)
    (i : Nat) (hi : i < (env.w c).toNat) (j : Nat) (hj : j < size.toNat) (hx : idx (UInt64.ofNat j) = true) :
    (env.w (env.w o + size * UInt64.ofNat i + UInt64.ofNat j)).toNat < 2 ^ 28 := by
  unfold recLt at h
  simp only [rd_eq] at h
  have h := (loop_and _ _).1 ((all_iff _ _).1 h i hi) j hj
  simp only [hx, Bool.not_true, Bool.false_or, lt28_iff] at h
  exact h

theorem add_ofNat0 (r : UInt64) : r + UInt64.ofNat 0 = r := by
  show r + 0 = r; exact UInt64.add_zero r

theorem tr_small (h : trOk (Model env) = true) : TrSmall env.w := by
  unfold trOk at h
  simp only [rd_eq, Bool.and_eq_true, Bool.or_eq_true, lt28_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h24, hpad⟩, hcon⟩, h31⟩, htab⟩, hspan⟩, hrun⟩, hlen⟩, hdst⟩ := h
  have F := fun {c o size idx} (hc : recLt (Model env) c o size idx = true) i hi j hj hx =>
    recLt_field (env := env) c o size idx hc i hi j hj hx
  refine ⟨h24, ?_, ?_, h31, ?_, ?_, ?_, UInt64.lt_iff_toNat_lt.1 hlen, ?_⟩
  · simp only [decTranscript]; rw [forall_recs]; intro i hi
    have f0 := F hpad i hi 0 (by decide) rfl; rw [add_ofNat0] at f0
    exact ⟨f0, F hpad i hi 1 (by decide) rfl, F hpad i hi 2 (by decide) rfl, F hpad i hi 3 (by decide) rfl⟩
  · simp only [decTranscript]; rw [forall_recs]; intro i hi
    have f0 := F hcon i hi 0 (by decide) rfl; rw [add_ofNat0] at f0
    refine ⟨f0, ?_⟩
    simp only [recs_length]; exact F hcon i hi 1 (by decide) rfl
  · intro t ht
    simp only [decTranscript] at ht
    split at ht
    · simp at ht
    · rename_i h29
      cases ht
      rcases htab with htab | htab
      · exact absurd htab h29
      intro e he
      obtain ⟨k, hk, rfl⟩ := mem_recs.1 he
      have := (all_iff _ _).1 htab k hk
      simp only [Bool.and_eq_true, lt28_iff] at this
      obtain ⟨⟨h0, h1⟩, hocc⟩ := this
      refine ⟨h0, h1, ?_⟩
      simp only [decEntry]; rw [forall_recs]; intro i hi
      have f0 := F hocc i hi 0 (by decide) rfl; rw [add_ofNat0] at f0
      exact ⟨f0, F hocc i hi 1 (by decide) rfl, F hocc i hi 2 (by decide) rfl⟩
  · simp only [decTranscript]; rw [forall_recs]; intro i hi
    have f0 := F hspan i hi 0 (by decide) rfl; rw [add_ofNat0] at f0
    exact ⟨f0, F hspan i hi 2 (by decide) rfl, F hspan i hi 3 (by decide) rfl, F hspan i hi 4 (by decide) rfl,
      F hspan i hi 5 (by decide) rfl, F hspan i hi 7 (by decide) rfl⟩
  · simp only [decSqueeze]; rw [forall_recs]; intro i hi
    have f0 := F hrun i hi 0 (by decide) rfl; rw [add_ofNat0] at f0
    exact ⟨f0, F hrun i hi 1 (by decide) rfl, F hrun i hi 2 (by decide) rfl, F hrun i hi 3 (by decide) rfl,
      F hrun i hi 4 (by decide) rfl⟩
  · simp only [decSqueeze]; rw [forall_recs]; intro i hi
    have f0 := F hdst i hi 0 (by decide) rfl; rw [add_ofNat0] at f0
    exact ⟨f0, F hdst i hi 1 (by decide) rfl, F hdst i hi 3 (by decide) rfl, F hdst i hi 4 (by decide) rfl,
      F hdst i hi 5 (by decide) rfl, F hdst i hi 6 (by decide) rfl⟩

/-- **A key `sp_small` admits meets `KeySmall`**, so `compiled_eq` holds for it. -/
theorem small_sound (h : small (Model env) = true) : KeySmall env.w := by
  unfold small at h
  simp only [rd_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hnw⟩, hne⟩, hw⟩, he⟩, hlk⟩, htr⟩, h19⟩, h17⟩, h18⟩, hmo⟩, hr⟩, hl⟩, hp⟩,
    h7⟩, h9⟩, h11⟩, hsl⟩, hla⟩, h43⟩ := h
  simp only [lt28_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *
  have hws := words_small hw
  have hes := exts_small he
  refine ⟨⟨hb0, hb1⟩, hnw, hne, hws, hes, link_small hlk, tr_small htr, ⟨h19, h17, h18⟩, ?_, ?_, ⟨h7, h9, h11⟩, ?_, ?_, ?_⟩
  · rw [← maxOuter_eq' (fun r hr => ⟨(hws r hr).2.2.1, (hws r hr).2.2.2⟩)
      (fun r hr => ⟨(hes r hr).2.1, (hes r hr).2.2.2⟩)]
    exact hmo
  · rw [← linkR_eq, ← linkL_eq, ← linkP_eq]; exact ⟨hr, hl, hp⟩
  · rw [← maxSlot_eq]; exact hsl
  · rw [← maxLane_eq]; exact hla
  · exact h43

end small

#assert_std_axioms small_sound

end PanZk.Zkvm.KeyWeightCSound
