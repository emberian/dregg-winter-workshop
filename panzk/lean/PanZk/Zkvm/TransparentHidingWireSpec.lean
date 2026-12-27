-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHidingSpec

/-! # What a hiding slab's receiver checks before its opening

The bound fragment's wiring has two lists: single public words (`fixedWords`) and slices of them. `weightAt_spec` gives the weight of the committed table that the receiver computes at a block's point (`wireWeight`), and
`wireRun_spec` the whole run of the public wiring, with the public target from the bits of the public words (`wireTarget`).

* `checksRun_spec`: the run up to the opening accepts exactly the streams whose clear words are in place, and leaves the batch's point and value and one query on the bank.
* `accepted_of_zero`: queries that are zero at the committed pads are the transparent verifier's checks (`Accepted`).
* `fold_hides_few`: at most `n - 1` values of the last challenge fold `n` queries to zero that are not all zero.

That the bank's query is zero at the committed pads is what the opening shows, and is not here. -/

namespace PanZk.Zkvm.TransparentHidingSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling PanZk.Zkvm.TransparentTables PanZk.Zkvm.TransparentHiding
open PanZk.Zkvm.TransparentWiring (Wiring Placed)
open Dsig.BinField Dsig.Spine

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-- A wiring of public words alone. -/
structure Explicit (W : Wiring) : Prop where
  equal : W.equal = []
  fixed : W.fixed = []
  wordCopies : W.wordCopies = []
  subwordCopies : W.subwordCopies = []
  subwordFixed : W.subwordFixed = []
  stridedCopies : W.stridedCopies = []
  stridedZeros : W.stridedZeros = []

/-- `eq` of a point's high coordinates and the word `w`. -/
def wordEq (ρ : List F.E) (w : Nat) : F.E := prodL (facs w (ρ.drop 6) 0)

/-- The factor of a placed block, and the table of its instances. -/
def hiVal (r : List F.E) (b : Placed) : F.E := eqKj (b.base >>> b.vars) (r.drop b.vars) 0
def ekVal (r : List F.E) (b : Placed) : List F.E := eqTabL ((r.drop b.bVars).take (b.vars - b.bVars))

/-- The weight of a block at `ρ`, without its factor. -/
def kindWeight (W : Wiring) (ρ ek : List F.E) : TransparentWiring.Kind → F.E
  | .fixedWords => wsum (W.fixedWords.zipIdx.map fun x => ek.getD x.2 0) (W.fixedWords.map fun x => wordEq ρ x.1)
  | .slice i =>
    let s := W.slices.getD i { start := 0, strideWords := 0, values := [] }
    wsum ((List.range s.values.length).map fun k => ek.getD k 0) ((List.range s.values.length).map fun k => wordEq ρ (s.start / 64 + k * s.strideWords))
  | _ => 0

/-- **The wiring's weight** at the drawn point `r` and the table's point `ρ`. -/
def wireWeight (W : Wiring) (r ρ : List F.E) : F.E :=
  sumL (W.place.1.map fun b => hiVal r b * (prodL (List.zipWith (fun a b => 1 + a + b) (r.take 6) (ρ.take 6)) * kindWeight W ρ (ekVal r b) b.kind))

/-- What the registers of the wiring's challenges hold. -/
structure Drawn (S : Streams) (s : St F) (W : Wiring) (ch : TransparentWiring.Challenges) (r : List F.E) : Prop where
  point : HoldsL S s ch.r r
  blocks : All₂ (fun (x : Placed × V × List V) b => x.1 = b ∧ Holds S s x.2.1 (hiVal r b) ∧ HoldsL S s x.2.2 (ekVal r b)) ch.blocks W.place.1

theorem Drawn.mono {s s' : St F} {c : Prop} {W : Wiring} {ch : TransparentWiring.Challenges} {r : List F.E} (hE : Ext S s s' c) (h : Drawn S s W ch r) : Drawn S s' W ch r :=
  ⟨HoldsL.mono hE h.point, h.blocks.imp fun _ _ h => ⟨h.1, h.2.1.mono hE, HoldsL.mono hE h.2.2⟩⟩

/-- A block of public words is of one of the two lists, and has as many instances as its list has words. -/
def Placed.Public (W : Wiring) (b : Placed) : Prop :=
  b.bVars = 6 ∧ ((b.kind = .fixedWords ∧ W.fixedWords.length ≤ 2 ^ (b.vars - 6)) ∨ ∃ i, i < W.slices.length ∧ b.kind = .slice i ∧ (W.slices.getD i { start := 0, strideWords := 0, values := [] }).values.length ≤ 2 ^ (b.vars - 6))

theorem le_ceilLog2 (n : Nat) : n ≤ 2 ^ TransparentLinks.ceilLog2 n := by
  unfold TransparentLinks.ceilLog2
  split
  · simpa using ‹n ≤ 1›
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- What the placing keeps of an item. -/
theorem placed_mem : ∀ (items : List (TransparentWiring.Kind × Nat × Nat)) (acc : Nat × List Placed),
    ∀ b ∈ (items.foldl (fun (acc : Nat × List Placed) (x : TransparentWiring.Kind × Nat × Nat) =>
      (acc.1 + 2 ^ x.2.2, acc.2 ++ [{ kind := x.1, bVars := x.2.1, vars := x.2.2, base := acc.1 }])) acc).2, b ∈ acc.2 ∨ (b.kind, b.bVars, b.vars) ∈ items
  | [], _, _, h => .inl h
  | x :: items, acc, b, h => by
    rcases placed_mem items _ b h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · rw [List.mem_singleton.1 h]; exact .inr (List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem place_public (W : Wiring) (he : Explicit W) : ∀ b ∈ W.place.1, Placed.Public W b := by
  intro b hb
  unfold Wiring.place at hb
  rw [he.equal, he.fixed, he.wordCopies, he.subwordCopies, he.subwordFixed, he.stridedCopies, he.stridedZeros] at hb
  have h := (placed_mem _ _ b hb).resolve_left List.not_mem_nil
  rw [List.mem_mergeSort] at h
  simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append, List.zipIdx_nil, List.filterMap_nil, List.append_nil, List.mem_append] at h
  rcases h with h | h
  · split at h
    · exact (List.not_mem_nil h).elim
    · have h := List.mem_singleton.1 h
      simp only [Prod.mk.injEq] at h
      refine ⟨h.2.1, .inl ⟨h.1, ?_⟩⟩
      rw [h.2.2, Nat.add_sub_cancel_left]; exact le_ceilLog2 _
  · obtain ⟨⟨s, i⟩, hm, h⟩ := List.mem_filterMap.1 h
    dsimp only at h
    split at h
    · exact (nomatch h)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hi, hs⟩ := List.mem_zipIdx' hm
      refine ⟨h.2.1.symm, .inr ⟨i, hi, h.1.symm, ?_⟩⟩
      rw [← h.2.2, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← hs]
      exact le_ceilLog2 _

theorem eqTable_same (pt : List V) : (TransparentLinks.eqTableSteps pt : VM F (List V)) = TransparentMults.eqTable pt := by
  cases pt <;> rfl

theorem linksTable_spec {s : St F} (h : TransparentVmSpec.Inv S s) {pt : List V} {ρ : List F.E} (hp : HoldsL S s pt ρ) :
    Spec S s (TransparentLinks.eqTable pt) True fun t s' => HoldsL S s' t (eqTabL ρ) ∧ Same s s' :=
  marked_spec _ _ _ _ (by rw [eqTable_same]; exact eqTable_spec h hp) fun _ _ _ h => h

theorem wordEq_table {ρ : List F.E} {w : Nat} (h : w < 2 ^ (ρ.length - 6)) : (eqTabL (ρ.drop 6)).getD w 0 = wordEq ρ w :=
  (eqTabL_getD (ρ.drop 6)).2 w (by rwa [List.length_drop])

/-- The registers of the words' `eq`, by word. -/
theorem wordEqs_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {hi : List V} {ρ : List F.E} (h : HoldsL S s hi (ρ.drop 6)) (used : List Nat) (hu : ∀ w ∈ used, w < 2 ^ (ρ.length - 6)) :
    Spec S s (TransparentFlow.wordEqs hi used) True fun l s' => (∀ w ∈ used, Holds S s' ((l.lookup w).getD 0) (wordEq ρ w)) ∧ Same s s' := by
  unfold TransparentFlow.wordEqs
  split
  · rename_i hc
    clear hc
    refine (marked_spec _ _ _ _ (Q := fun l s' => All₂ (fun (g : Nat × V) w => g.1 = w ∧ Holds S s' g.2 (wordEq ρ w)) l used ∧ Same s s') ?_ fun _ _ _ h => h).conseq Iff.rfl ?_
    · refine mapM_all _ (fun (g : Nat × V) w s => g.1 = w ∧ Holds S s g.2 (wordEq ρ w)) (fun s => HoldsL S s hi (ρ.drop 6)) (fun _ _ _ _ _ hE h => ⟨h.1, h.2.mono hE⟩) (fun _ _ _ hE h => HoldsL.mono hE h) ?_ used s hs h
      intro w s1 h1 hp
      refine Spec.bindT (idxFactors_loop w _ ?_ hi (ρ.drop 6) 0 s1 h1 hp) ?_
      · intro r i x s' h' hr
        by_cases hb : w.testBit i = true
        · simp only [hb, ↓reduceIte]; exact Spec.pure h' r ⟨hr, rfl, rfl⟩
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact lin1_spec h' 1 hr
      · rintro fs s2 hE2 ⟨hfs, c2, e2⟩
        refine Spec.bindT (prod_spec hE2.inv hfs) ?_
        rintro v s3 hE3 ⟨hv, c3, e3⟩
        exact Spec.pure hE3.inv _ ⟨⟨rfl, hv⟩, c3.trans c2, e3.trans e2⟩
    · rintro l s' _ ⟨hl, hs'⟩
      have e : l.map Prod.fst = used ∧ ∀ q ∈ l, Holds S s' q.2 (wordEq ρ q.1) := by
        clear hu hs' h hs
        induction hl with
        | nil => exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩
        | cons h1 _ ih =>
          refine ⟨by rw [List.map_cons, h1.1, ih.1], fun q hq => ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · rw [h1.1]; exact h1.2
          · exact ih.2 q hq
      exact ⟨fun w hw => lookup_holds (wordEq ρ) l e.2 w (e.1 ▸ hw), hs'⟩
  · refine Spec.bindT (linksTable_spec hs h) ?_
    rintro t s1 hE ⟨ht, hc⟩
    refine Spec.pure hE.inv _ ⟨fun w hw => lookup_holds (wordEq ρ) _ ?_ w (by rw [List.map_map]; exact List.mem_map.2 ⟨w, hw, rfl⟩), hc⟩
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    have hl := (eqTabL_getD (ρ.drop 6)).1
    rw [List.length_drop] at hl
    have := All₂.getD ht 0 0 w (by rw [All₂.length ht, hl]; exact hu w hw)
    rwa [wordEq_table (hu w hw)] at this

/-- A loop that adds a term for each item. -/
theorem terms_loop {β δ : Type} (f : β → List V → VM F (ForInStep (List V))) (R : β → δ → St F → Prop) (P : St F → Prop) (val : δ → F.E)
    (hR : ∀ x b s s' c, Ext S s s' c → R x b s → R x b s') (hP : ∀ s s' c, Ext S s s' c → P s → P s')
    (hf : ∀ x b ts s, TransparentVmSpec.Inv S s → R x b s → P s → Spec S s (f x ts) True fun o s' => ∃ t, o = .yield (ts ++ [t]) ∧ Holds S s' t (val b) ∧ Same s s') :
    ∀ (xs : List β) (bs : List δ) (ts : List V) (vs : List F.E) (s : St F), TransparentVmSpec.Inv S s → All₂ (fun x b => R x b s) xs bs → P s → HoldsL S s ts vs →
      Spec S s (forIn xs ts f) True fun o s' => HoldsL S s' o (vs ++ bs.map val) ∧ Same s s'
  | [], _, ts, vs, s, hs, h, _, ht => by
    cases h
    rw [List.forIn_nil]
    exact Spec.pure hs ts ⟨by rw [List.map_nil, List.append_nil]; exact ht, rfl, rfl⟩
  | x :: xs, _, ts, vs, s, hs, h, hp, ht => by
    cases h with
    | cons h1 hxs =>
    rename_i b bs
    rw [List.forIn_cons]
    refine Spec.bindT (hf x b ts s hs h1 hp) ?_
    rintro _ s1 hE ⟨t, rfl, hv, hc, he⟩
    refine (terms_loop f R P val hR hP hf xs bs _ (vs ++ [val b]) s1 hE.inv (hxs.imp fun _ _ h => hR _ _ _ _ _ hE h) (hP _ _ _ hE hp) ((HoldsL.mono hE ht).snoc hv)).conseq Iff.rfl ?_
    rintro o s2 _ ⟨ho, hc2, he2⟩
    exact ⟨by rw [List.map_cons]; rwa [List.append_assoc] at ho, hc2.trans hc, he2.trans he⟩

theorem holdsL_map {β : Type} {s : St F} (f : β → V) (val : β → F.E) : ∀ l : List β, (∀ b ∈ l, Holds S s (f b) (val b)) → HoldsL S s (l.map f) (l.map val)
  | [], _ => .nil
  | b :: l, h => .cons (h b (List.mem_cons_self ..)) (holdsL_map f val l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_spec {s : St F} (h : TransparentVmSpec.Inv S s) {vs : List V} {xs : List F.E} (hv : HoldsL S s vs xs) : Spec S s (TransparentVm.sum vs) True (Val S s (sumL xs)) := by
  refine (lin_spec' h 0 (ts := vs.map fun x => (x, 1)) (xs := xs) (pairs_holds hv)).conseq Iff.rfl ?_
  rintro v s1 - ⟨hv1, c1, e1⟩
  refine ⟨?_, c1, e1⟩
  rw [sum_val hv, show ∀ y : F.E, (0 : F.E) + y = y from fun y => by grind] at hv1
  exact hv1

theorem ldot_spec {s : St F} (h : TransparentVmSpec.Inv S s) {ps xs : List V} {as bs : List F.E} (hp : HoldsL S s ps as) (hx : HoldsL S s xs bs) :
    Spec S s (TransparentLinks.dot ps xs) True (Val S s (wsum as bs)) := marked_spec _ _ _ _ (dot_spec h hp hx) fun _ _ _ h => h

theorem All₂.with {α β : Type} {R : α → β → Prop} {p : β → Prop} {as : List α} {bs : List β} (h : All₂ R as bs) (hp : ∀ b ∈ bs, p b) : All₂ (fun a b => R a b ∧ p b) as bs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons ⟨h1, hp _ (List.mem_cons_self ..)⟩ (ih fun b hb => hp b (List.mem_cons_of_mem _ hb))

/-- The words that the wiring reads are words of the table. -/
def InTable (W : Wiring) (n : Nat) : Prop := ∀ w ∈ W.usedWords, w < 2 ^ (n - 6)

/-- **The receiver reads no word past the table** in any wiring that `Wiring.ok` takes, and the emitter parses no other (`TransparentHidingOpening.parseCircuitFor`). -/
theorem inTable_of_ok {W : Wiring} (he : Explicit W) (h : W.ok = true) : InTable W W.bitVars := by
  unfold Wiring.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hf⟩, _⟩, _⟩, _⟩, _⟩, hs⟩ := h
  intro w hw
  unfold Wiring.usedWords at hw
  simp only [he.wordCopies, he.subwordCopies, he.subwordFixed, List.flatMap_nil, List.nil_append, List.append_nil] at hw
  rw [List.mem_eraseDups, List.mem_append] at hw
  rcases hw with hw | hw
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    have := List.all_eq_true.1 hf x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · obtain ⟨s, m, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    have := List.all_eq_true.1 hs s m
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    have hk := List.mem_range.1 hk
    obtain ⟨⟨_, e | b⟩, _⟩ := this
    · rw [e] at hk; exact absurd hk (Nat.not_lt_zero _)
    · have := Nat.mul_le_mul_right s.strideWords (show k ≤ s.values.length - 1 by omega)
      omega

theorem used_fixed (W : Wiring) {x : Nat × Nat} (h : x ∈ W.fixedWords) : x.1 ∈ W.usedWords := by
  refine mem_eraseDups ?_
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨x, h, rfl⟩)))

theorem used_slice (W : Wiring) {i : Nat} (hi : i < W.slices.length) {k : Nat} (hk : k < (W.slices.getD i { start := 0, strideWords := 0, values := [] }).values.length) :
    (W.slices.getD i { start := 0, strideWords := 0, values := [] }).start / 64 + k * (W.slices.getD i { start := 0, strideWords := 0, values := [] }).strideWords ∈ W.usedWords := by
  refine mem_eraseDups (List.mem_append_right _ (List.mem_flatMap.2 ⟨W.slices.getD i _, ?_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

/-- The registers of a block's instances. -/
theorem ek_at {s : St F} {ek : List V} {r : List F.E} {b : Placed} (h : HoldsL S s ek (ekVal r b)) (hr : b.vars ≤ r.length) (hb : b.bVars = 6) {k n : Nat} (hk : k < n) (hn : n ≤ 2 ^ (b.vars - 6)) :
    Holds S s (ek.getD k 0) ((ekVal r b).getD k 0) := by
  refine All₂.getD h 0 0 k ?_
  have hl := (eqTabL_getD ((r.drop b.bVars).take (b.vars - b.bVars))).1
  rw [List.length_take, List.length_drop, hb, show min (b.vars - 6) (r.length - 6) = b.vars - 6 by omega] at hl
  rw [All₂.length h, ekVal, hb, hl]; omega

set_option maxHeartbeats 1000000 in
/-- **`weightAt`** holds the wiring's weight, for a wiring of public words. It checks nothing. -/
theorem weightAt_spec {s : St F} (hs : TransparentVmSpec.Inv S s) {W : Wiring} (he : Explicit W) (hl : W.legacyFlat = false) {ch : TransparentWiring.Challenges} {r : List F.E} (hd : Drawn S s W ch r)
    (hr : ∀ b ∈ W.place.1, b.vars ≤ r.length) {rho : List V} {ρ : List F.E} (hρ : HoldsL S s rho ρ) (hw : InTable W ρ.length) :
    Spec S s (TransparentWiring.weightAt W ch rho) True (Val S s (wireWeight W r ρ)) := by
  have need : (!W.fixedWords.isEmpty || !W.slices.isEmpty) = true := by
    unfold Wiring.legacyFlat at hl
    rw [he.wordCopies, he.subwordCopies, he.subwordFixed, he.stridedCopies, he.stridedZeros] at hl
    cases h1 : W.fixedWords.isEmpty <;> cases h2 : W.slices.isEmpty <;> simp_all
  unfold TransparentWiring.weightAt
  rw [hl, he.equal, he.fixed, he.wordCopies, he.subwordCopies, he.subwordFixed, he.stridedCopies, he.stridedZeros]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.or_false, need, Bool.false_eq_true, ↓reduceIte, pure_bind, List.flatMap_nil, List.map_nil, List.append_nil, List.eraseDups_nil, List.mapM_nil]
  refine Spec.bindT (wordEqs_spec hs (All₂.dropN 6 hρ) W.usedWords hw) ?_
  rintro words s1 hE1 ⟨hwords, c1, e1⟩
  refine Spec.bindT (eqFactors_spec _ _ _ _ hE1.inv (All₂.takeN 6 (HoldsL.mono hE1 hd.point)) (All₂.takeN 6 (HoldsL.mono hE1 hρ))) ?_
  rintro fs s2 hE2 ⟨hfs, c2, e2⟩
  refine Spec.bindT (prod_spec hE2.inv hfs) ?_
  rintro low s3 hE3 ⟨hlow, c3, e3⟩
  have h13 := hE2.trans hE3
  refine Spec.bindT (terms_loop _ (fun (x : Placed × V × List V) b s => (x.1 = b ∧ Holds S s x.2.1 (hiVal r b) ∧ HoldsL S s x.2.2 (ekVal r b)) ∧ Placed.Public W b ∧ b.vars ≤ r.length)
    (fun s => (∀ w ∈ W.usedWords, Holds S s ((words.lookup w).getD 0) (wordEq ρ w)) ∧ Holds S s low _)
    (fun b => hiVal r b * (prodL (List.zipWith (fun a b => 1 + a + b) (r.take 6) (ρ.take 6)) * kindWeight W ρ (ekVal r b) b.kind))
    (fun _ _ _ _ _ hE h => ⟨⟨h.1.1, h.1.2.1.mono hE, HoldsL.mono hE h.1.2.2⟩, h.2⟩) (fun _ _ _ hE h => ⟨fun w hw => (h.1 w hw).mono hE, h.2.mono hE⟩) ?step
    ch.blocks W.place.1 [] [] s3 hE3.inv (All₂.with ((hd.mono hE1).mono h13).blocks fun b hb => ⟨place_public W he b hb, hr b hb⟩) ⟨fun w hw => (hwords w hw).mono h13, hlow⟩ .nil) ?fin
  case fin =>
    rintro ts s4 hE4 ⟨hts, c4, e4⟩
    refine (sum_spec hE4.inv hts).conseq Iff.rfl ?_
    rintro v s5 _ ⟨hv, c5, e5⟩
    exact ⟨hv, by rw [c5, c4, c3, c2, c1], by rw [e5, e4, e3, e2, e1]⟩
  case step =>
    rintro ⟨b', hi, ek⟩ b ts s4 h4 ⟨⟨hb, hhi, hek⟩, ⟨hbv, hk⟩, hvars⟩ ⟨hwd, hlo⟩
    dsimp only at hb hhi hek ⊢
    subst hb
    have fin : ∀ {d : V} {x : F.E} {s5 : St F}, Ext S s4 s5 True → Holds S s5 d x → Same s4 s5 →
        Spec S s5 (do let c ← mul low d; let t ← mul hi c; pure (ForInStep.yield (ts ++ [t]))) True fun o s' => ∃ t, o = .yield (ts ++ [t]) ∧
          Holds S s' t (hiVal r b' * (prodL (List.zipWith (fun a b => 1 + a + b) (r.take 6) (ρ.take 6)) * x)) ∧ Same s4 s' := by
      intro d x s5 hE hd' ⟨hc, he⟩
      refine Spec.bindT (mul_spec hE.inv (hlo.mono hE) hd') ?_
      rintro c s6 hE6 ⟨hcv, c6, e6⟩
      refine Spec.bindT (mul_spec hE6.inv ((hhi.mono hE).mono hE6) hcv) ?_
      rintro t s7 hE7 ⟨htv, c7, e7⟩
      exact Spec.pure hE7.inv _ ⟨t, rfl, htv, by rw [c7, c6, hc], by rw [e7, e6, he]⟩
    rcases hk with ⟨hk, hn⟩ | ⟨i, hi', hk, hn⟩
    · rw [hk]
      dsimp only
      refine Spec.bindT (ldot_spec h4 (holdsL_map _ (fun x => (ekVal r b').getD x.2 0) _ fun x hx => ek_at hek hvars hbv (List.snd_lt_of_mem_zipIdx hx) (by simpa using hn))
        (holdsL_map _ (fun x => wordEq ρ x.1) _ fun x hx => hwd _ (used_fixed W hx))) ?_
      rintro d s5 hE5 ⟨hd5, hs5⟩
      exact fin hE5 hd5 hs5
    · rw [hk]
      dsimp only
      refine Spec.bindT (ldot_spec h4 (holdsL_map _ (fun k => (ekVal r b').getD k 0) _ fun k hx => ek_at hek hvars hbv (List.mem_range.1 hx) hn)
        (holdsL_map _ (fun k => wordEq ρ _) _ fun k hx => hwd _ (used_slice W hi' (List.mem_range.1 hx)))) ?_
      rintro d s5 hE5 ⟨hd5, hs5⟩
      exact fin hE5 hd5 hs5

/-- The index space has every block's coordinates. -/
theorem place_vars (W : Wiring) : ∀ b ∈ W.place.1, b.vars ≤ W.place.2 := by
  have key : ∀ (items : List (TransparentWiring.Kind × Nat × Nat)) (acc : Nat × List Placed), (∀ b ∈ acc.2, 2 ^ b.vars ≤ acc.1) →
      ∀ b ∈ (items.foldl (fun (acc : Nat × List Placed) (x : TransparentWiring.Kind × Nat × Nat) =>
        (acc.1 + 2 ^ x.2.2, acc.2 ++ [{ kind := x.1, bVars := x.2.1, vars := x.2.2, base := acc.1 }])) acc).2,
        2 ^ b.vars ≤ (items.foldl (fun (acc : Nat × List Placed) (x : TransparentWiring.Kind × Nat × Nat) =>
        (acc.1 + 2 ^ x.2.2, acc.2 ++ [{ kind := x.1, bVars := x.2.1, vars := x.2.2, base := acc.1 }])) acc).1 := by
    intro items
    induction items with
    | nil => exact fun _ h => h
    | cons x items ih =>
      intro acc h
      refine ih _ fun b hb => ?_
      rcases List.mem_append.1 hb with hb | hb
      · exact Nat.le_trans (h b hb) (Nat.le_add_right ..)
      · rw [List.mem_singleton.1 hb]; exact Nat.le_add_left ..
  intro b hb
  have h := key _ (0, []) (fun _ h => (List.not_mem_nil h).elim) b hb
  exact (Nat.pow_le_pow_iff_right (by decide)).1 (Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ 1) (le_ceilLog2 _)))

/-! ## The run -/

/-- The words of a header from absorbed word `a`, but the free ones. -/
def HeaderIs (S : Streams) (a : Nat) (free : Nat → Bool) (ws : List Nat) (j : Nat) : Prop := ∀ i (h : i < ws.length), free (j + i) = false → S 0 (a + i) = BitVec.ofNat 64 ws[i]

theorem headerWords_spec (free : Nat → Bool) (f : Nat × Nat → PUnit → VM F (ForInStep PUnit)) (hf : ∀ w i u, f (w, i) u = if free i then (do let _ ← absorbFree 1; pure (.yield PUnit.unit)) else (do absorbConst (BitVec.ofNat 64 w); pure (.yield PUnit.unit))) :
    ∀ (ws : List Nat) (j : Nat) (s : St F), TransparentVmSpec.Inv S s → s.cur.squeezing = false →
      Spec S s (forIn (ws.zipIdx j) PUnit.unit f) (HeaderIs S s.cur.apos free ws j) fun _ s' => Moved s ws.length 0 s' ∧ s'.cur.squeezing = false
  | [], j, s, hs, hq => by
    rw [List.zipIdx_nil, List.forIn_nil]
    exact (Spec.pure hs PUnit.unit (Q := fun _ s' => Moved s 0 0 s' ∧ s'.cur.squeezing = false) ⟨⟨rfl, rfl, rfl⟩, hq⟩).conseq
      ⟨fun _ i h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩ fun _ _ _ h => h
  | w :: ws, j, s, hs, hq => by
    rw [List.zipIdx_cons, List.forIn_cons, hf]
    refine (Spec.bind (c₁ := free j = false → S 0 s.cur.apos = BitVec.ofNat 64 w) (Q₁ := fun o s' => o = .yield PUnit.unit ∧ Moved s 1 0 s' ∧ s'.cur.squeezing = false) ?_
      (c₂ := HeaderIs S (s.cur.apos + 1) free ws (j + 1)) (Q := fun _ s' => Moved s (ws.length + 1) 0 s' ∧ s'.cur.squeezing = false) ?_).conseq ?_ fun _ _ _ h => h
    · by_cases hj : free j = true
      · rw [ite_eq_left hj]
        refine (Spec.bindT (absorbFree_spec hs 1) ?_ : Spec S s _ True _).conseq ⟨fun _ h => absurd h (by rw [hj]; exact Bool.noConfusion), fun _ => trivial⟩ fun _ _ _ h => h
        rintro _ s1 hE ⟨-, hc, he⟩
        exact Spec.pure hE.inv _ ⟨rfl, ⟨by rw [hc, absorbN_apos], by rw [hc, absorbN_sblocks]; rfl, he⟩, by rw [hc]; exact absorbN_squeezing 0 _⟩
      · have hj : free j = false := by simpa using hj
        rw [hj, ite_eq_right Bool.false_ne_true]
        refine (Spec.bind_T (absorb0 hs _) ?_).conseq ⟨fun h _ => h, fun h => h rfl⟩ fun _ _ _ h => h
        rintro _ s1 hE h
        exact Spec.pure hE.inv _ ⟨rfl, h⟩
    · rintro _ s1 hE ⟨rfl, ⟨a1, b1, e1⟩, q1⟩
      refine (headerWords_spec free f hf ws (j + 1) s1 hE.inv q1).conseq (by rw [a1]) ?_
      rintro _ s2 _ ⟨⟨a2, b2, e2⟩, q2⟩
      exact ⟨⟨by rw [a2, a1]; omega, by rw [b2, b1], e2.trans e1⟩, q2⟩
    · constructor
      · rintro ⟨h0, h⟩ i hi hfree
        cases i with
        | zero => exact h0 hfree
        | succ i => rw [show s.cur.apos + (i + 1) = s.cur.apos + 1 + i by omega]; exact h i (Nat.lt_of_succ_lt_succ hi) (by rw [show j + 1 + i = j + (i + 1) by omega]; exact hfree)
      · intro h
        exact ⟨fun h0 => h 0 (Nat.succ_pos _) h0, fun i hi hfree => by rw [show s.cur.apos + 1 + i = s.cur.apos + (i + 1) by omega]; exact h (i + 1) (Nat.succ_lt_succ hi) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hfree)⟩

/-- **The header**: its length and each of its words that is not free. -/
theorem absorbHeader_spec {s : St F} (hs : TransparentVmSpec.Inv S s) (bytes : List Nat) (free : Nat → Bool) :
    Spec S s (TransparentWiring.absorbHeader bytes free) (S 0 s.cur.apos = BitVec.ofNat 64 bytes.length ∧ HeaderIs S (s.cur.apos + 1) free (TransparentWiring.leWords bytes) 0) fun _ s' =>
      Moved s (1 + (TransparentWiring.leWords bytes).length) 0 s' ∧ s'.cur.squeezing = false := by
  unfold TransparentWiring.absorbHeader
  refine Spec.bind (absorb0 hs _) ?_
  rintro _ s1 hE ⟨⟨a1, b1, e1⟩, q1⟩
  refine (headerWords_spec free _ ?_ _ 0 s1 hE.inv q1).conseq (by rw [a1]) ?_
  · intro w i u
    by_cases h : free i <;> simp [h]
  · rintro _ s2 _ ⟨⟨a2, b2, e2⟩, q2⟩
    exact ⟨⟨by rw [a2, a1]; omega, by rw [b2, b1], e2.trans e1⟩, q2⟩

/-- The claims and the queries of the touched blocks, each from its share: from absorbed word `a`, drawn-from call `b` and slot `o`. -/
def blockOut (S : Streams) (W : Wiring) (r : List F.E) : List ((Nat × Nat) × (Pads F → F.E)) → Nat → Nat → Nat → List ((List F.E × (Pads F → F.E)) × (Pads F → F.E))
  | [], _, _, _ => []
  | ((idx, n), f) :: rest, a, b, o =>
    let ρ := (List.range n).map (roundCh S b) ++ bitsV (idx >>> n) (W.bitVars - n)
    let v := fun m => extAt S 0 (a + 2 * F.words * n) + m (o + 2 * n)
    ((ρ, v), fun m => Sumcheck.quadRounds (roundCh S b) 0 (f m) (quadPadded S a o n m) + v m * wireWeight W r ρ) :: blockOut S W r rest (a + 2 * F.words * n + F.words) (b + n) (o + 2 * n + 1)

/-- The public words of a placed block, by their places in the statement. -/
def publicOf (runs : List Nat) : TransparentWiring.Kind → List Nat
  | .fixedWords => (places runs).1
  | .slice i => (places runs).2.getD i []
  | _ => []

/-- **The public target** at the drawn point `r`, from the bits `bv` of the public words. -/
def wireTarget (W : Wiring) (runs : List Nat) (r : List F.E) (bv : List (List F.E)) : F.E :=
  sumL (W.place.1.map fun b => hiVal r b * wsum ((ekVal r b).take (publicOf runs b.kind).length) ((publicOf runs b.kind).map fun j => wsum (eqTabL (r.take 6)) (bv.getD j [])))

theorem get_spec {s : St F} (h : TransparentVmSpec.Inv S s) : Spec S s (get : VM F (St F)) True fun a s' => a = s ∧ s' = s := ⟨Ext.refl h, rfl, rfl⟩

/-- `mapM` over a list each of whose items has a value. -/
theorem mapM_values {β : Type} (f : β → VM F V) (val : β → F.E) (P : St F → Prop) (hP : ∀ s s' c, Ext S s s' c → P s → P s')
    (hf : ∀ b s, TransparentVmSpec.Inv S s → P s → Spec S s (f b) True (Val S s (val b))) (l : List β) {s : St F} (hs : TransparentVmSpec.Inv S s) (hp : P s) :
    Spec S s (l.mapM f) True fun vs s' => HoldsL S s' vs (l.map val) ∧ Same s s' := by
  refine (mapM_all f (fun v b s => Holds S s v (val b)) P (fun _ _ _ _ _ hE h => h.mono hE) hP hf l s hs hp).conseq Iff.rfl ?_
  rintro vs s' _ ⟨h, hs'⟩
  refine ⟨?_, hs'⟩
  clear hs'
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

/-- A run of padded values, at consecutive slots. -/
theorem takes_spec (base : Nat) (n : Nat) {s : St F} (hs : TransparentVmSpec.Inv S s) :
    Spec S s ((List.range n).mapM fun i => takeH (base + i)) True fun gs s' =>
      All₂ (fun h f => Hid S s' h f) gs ((List.range n).map fun i => fun m => extAt S 0 (s.cur.apos + F.words * i) + m (base + i)) ∧ gs.length = n ∧ Moved s (F.words * n) 0 s' := by
  refine (Spec.mapM _ (List.range n) (fun i g s' => Hid S s' g fun m => extAt S 0 (s.cur.apos + F.words * i) + m (base + i)) (fun i s' => Moved s (F.words * i) 0 s') (fun _ => True)
    (fun _ _ _ _ _ hE h => h.mono hE) ?_ s hs ⟨rfl, rfl, rfl⟩).conseq (by simp) ?_
  · rintro i hi s1 h1 ⟨a1, b1, e1⟩
    rw [List.getElem_range]
    refine (takeH_spec h1 _).conseq Iff.rfl ?_
    rintro h s2 _ ⟨hh, ⟨a2, b2, e2⟩, -⟩
    exact ⟨by rw [a1] at hh; exact hh, by rw [a2, a1, Nat.mul_succ, Nat.add_assoc], by rw [b2, b1], e2.trans e1⟩
  · rintro gs s' _ ⟨hl, hP, hI⟩
    rw [List.length_range] at hl hI
    exact ⟨hl ▸ All₂.of_index gs _ hP, hl, hI⟩

/-- Adding claims up. -/
theorem plus_foldlM : ∀ (hs' : List H) (fs : List (Pads F → F.E)) (acc : H) (g : Pads F → F.E) (s : St F), TransparentVmSpec.Inv S s → All₂ (fun h f => Hid S s h f) hs' fs → Hid S s acc g →
    Spec S s (hs'.foldlM H.plus acc) True (HVal S s fun m => fs.foldl (fun a f => a + f m) (g m))
  | [], _, acc, g, s, hs, h, ha => by cases h; exact Spec.pure hs acc ⟨ha, rfl, rfl⟩
  | h :: hs', _, acc, g, s, hs, hh, ha => by
    cases hh with
    | cons h1 hhs =>
    rename_i f fs
    rw [List.foldlM_cons]
    refine Spec.bindT (plus_spec hs ha h1) ?_
    rintro a s1 hE ⟨ha1, hc, he⟩
    refine (plus_foldlM hs' fs a _ s1 hE.inv (hhs.imp fun _ _ h => h.mono hE) ha1).conseq Iff.rfl ?_
    rintro o s2 _ ⟨ho, hc2, he2⟩
    exact ⟨ho, hc2.trans hc, he2.trans he⟩

/-- The wire run's places and values. -/
structure WireAt (F : ChallengeField) where
  a : Nat
  b : Nat
  /-- The words of the header, and the index space's coordinates. -/
  header : Nat
  mu : Nat
  blocks : Nat
  base : Nat

namespace WireAt
variable (W : WireAt F) (S : Streams)
def r : List F.E := (List.range W.mu).map fun j => extAt S 1 (17 * W.b + (0 + F.words * j))
def sums : Nat := W.a + 2 + W.header
def b1 : Nat := W.b + (0 + F.words * W.mu + 16) / 17
def shares : List (Pads F → F.E) := (List.range W.blocks).map fun i => fun m => extAt S 0 (W.sums + F.words * i) + m (W.base + i)
def out (w : Wiring) : List ((List F.E × (Pads F → F.E)) × (Pads F → F.E)) :=
  blockOut S w (W.r S) (w.blocks.zip (W.shares S)) (W.sums + F.words * W.blocks) W.b1 (W.base + W.blocks)
end WireAt

def wireAt (s : St F) (W : Wiring) (base : Nat) : WireAt F :=
  { a := s.cur.apos, b := s.cur.sblocks, header := (TransparentWiring.leWords W.compactBytes).length, mu := W.place.2, blocks := W.blocks.length, base }

/-- `mapM` over items that stand for others, each with a value. -/
theorem mapM_related {β δ : Type} (f : β → VM F V) (R : β → δ → St F → Prop) (P : St F → Prop) (val : δ → F.E) (hR : ∀ x b s s' c, Ext S s s' c → R x b s → R x b s') (hP : ∀ s s' c, Ext S s s' c → P s → P s')
    (hf : ∀ x b s, TransparentVmSpec.Inv S s → R x b s → P s → Spec S s (f x) True (Val S s (val b))) :
    ∀ (xs : List β) (bs : List δ) (s : St F), TransparentVmSpec.Inv S s → All₂ (fun x b => R x b s) xs bs → P s → Spec S s (xs.mapM f) True fun vs s' => HoldsL S s' vs (bs.map val) ∧ Same s s'
  | [], _, s, hs, h, _ => by cases h; rw [List.mapM_nil]; exact Spec.pure hs [] ⟨.nil, rfl, rfl⟩
  | x :: xs, _, s, hs, h, hp => by
    cases h with
    | cons h1 hxs =>
    rename_i b bs
    rw [List.mapM_cons]
    refine Spec.bindT (hf x b s hs h1 hp) ?_
    rintro v s1 hE ⟨hv, hc, he⟩
    refine Spec.bindT (mapM_related f R P val hR hP hf xs bs s1 hE.inv (hxs.imp fun _ _ h => hR _ _ _ _ _ hE h) (hP _ _ _ hE hp)) ?_
    rintro vs s2 hE2 ⟨hvs, hc2, he2⟩
    exact Spec.pure hE2.inv (v :: vs) ⟨.cons (hv.mono hE2) hvs, hc2.trans hc, he2.trans he⟩

/-- The bits of a public word, or of none past their end. -/
theorem bits_at {s : St F} {bits : List (List V)} {bv : List (List F.E)} (h : All₂ (HoldsL S s) bits bv) (j : Nat) : HoldsL S s (bits.getD j []) (bv.getD j []) := by
  by_cases hj : j < bits.length
  · exact All₂.getD h [] [] j hj
  · have hl := All₂.length h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact .nil

theorem bitsV_length (v k : Nat) : (bitsV v k : List F.E).length = k := by simp [bitsV]

/-- The absorbed words, the draws and the slots of the blocks' rounds. -/
def blockWords (F : ChallengeField) (l : List (Nat × Nat)) : Nat := (l.map fun x => 2 * F.words * x.2 + F.words).sum
def blockDraws (l : List (Nat × Nat)) : Nat := (l.map (·.2)).sum
def blockSlots (l : List (Nat × Nat)) : Nat := (l.map fun x => 2 * x.2 + 1).sum

set_option maxHeartbeats 1000000 in
/-- The loop over the touched blocks: each block's rounds from its share, its value, and its query. -/
theorem blocks_loop [OneBlock F] {W : Wiring} (he : Explicit W) (hl : W.legacyFlat = false) (hin : InTable W W.bitVars) {ch : TransparentWiring.Challenges} {r : List F.E} (hr : ∀ b ∈ W.place.1, b.vars ≤ r.length)
    (f : (Nat × Nat) × H → List H × List TransparentHiding.Claim × Nat → VM F (ForInStep (List H × List TransparentHiding.Claim × Nat)))
    (hf : ∀ (x : (Nat × Nat) × H) (g : List H × List TransparentHiding.Claim × Nat), f x g = do
      let y ← quads x.2 g.2.2 x.1.2
      let v ← takeH (g.2.2 + 2 * x.1.2)
      let full ← TransparentLinks.lift W.bitVars { vars := x.1.2, sel := x.1.1 >>> x.1.2 } y.1
      let w ← TransparentWiring.weightAt W ch full
      let t ← v.times w
      let q ← y.2.plus t
      pure (.yield (g.1 ++ [q], g.2.1 ++ [(full, v)], g.2.2 + 2 * x.1.2 + 1))) :
    ∀ (xs : List ((Nat × Nat) × H)) (ys : List ((Nat × Nat) × (Pads F → F.E))) (qs : List H) (cs : List TransparentHiding.Claim) (o : Nat) (qv : List (Pads F → F.E)) (cv : List (List F.E × (Pads F → F.E))) (s : St F),
      TransparentVmSpec.Inv S s → Drawn S s W ch r → All₂ (fun x y => x.1 = y.1 ∧ x.1.2 ≤ W.bitVars ∧ Hid S s x.2 y.2) xs ys → All₂ (fun q f => Hid S s q f) qs qv → All₂ (IsClaim S s) cs cv →
      Spec S s (forIn xs (qs, cs, o) f) True fun g s' =>
        All₂ (fun q f => Hid S s' q f) g.1 (qv ++ (blockOut S W r ys s.cur.apos s.cur.sblocks o).map Prod.snd) ∧ All₂ (IsClaim S s') g.2.1 (cv ++ (blockOut S W r ys s.cur.apos s.cur.sblocks o).map Prod.fst) ∧
          g.2.2 = o + blockSlots (xs.map Prod.fst) ∧ Moved s (blockWords F (xs.map Prod.fst)) (blockDraws (xs.map Prod.fst)) s'
  | [], _, qs, cs, o, qv, cv, s, hs, _, h, hq, hc => by
    cases h
    rw [List.forIn_nil]
    exact Spec.pure hs _ ⟨by simpa [blockOut] using hq, by simpa [blockOut] using hc, rfl, rfl, rfl, rfl⟩
  | x :: xs, _, qs, cs, o, qv, cv, s, hs, hd, h, hq, hc => by
    cases h with
    | cons h1 hxs =>
    rename_i y ys
    obtain ⟨⟨idx, n⟩, share⟩ := x
    obtain ⟨⟨idx', n'⟩, g⟩ := y
    obtain ⟨hidx, hn, hsh⟩ := h1
    dsimp only at hidx hn hsh
    cases hidx
    rw [List.forIn_cons, hf]
    dsimp only
    refine Spec.bindT (Q₁ := fun z s' => ∃ q full v, z = .yield (qs ++ [q], cs ++ [(full, v)], o + 2 * n + 1) ∧
      IsClaim S s' (full, v) ((List.range n).map (roundCh S s.cur.sblocks) ++ bitsV (idx >>> n) (W.bitVars - n), fun m => extAt S 0 (s.cur.apos + 2 * F.words * n) + m (o + 2 * n)) ∧
      Hid S s' q (fun m => Sumcheck.quadRounds (roundCh S s.cur.sblocks) 0 (g m) (quadPadded S s.cur.apos o n m) +
        (extAt S 0 (s.cur.apos + 2 * F.words * n) + m (o + 2 * n)) * wireWeight W r ((List.range n).map (roundCh S s.cur.sblocks) ++ bitsV (idx >>> n) (W.bitVars - n))) ∧
      Moved s (2 * F.words * n + F.words) n s') ?_ ?_
    · refine Spec.bindT (quads_spec hs hsh o n) ?_
      rintro ⟨rho, cl⟩ s1 hE1 ⟨hrho, hcl, a1, b1, e1⟩
      dsimp only at hrho hcl ⊢
      refine Spec.bindT (takeH_spec hE1.inv _) ?_
      rintro v s2 hE2 ⟨hv, ⟨a2, b2, e2⟩, -⟩
      rw [a1] at hv
      refine Spec.bindT (lift_spec hE2.inv W.bitVars { vars := n, sel := idx >>> n } (HoldsL.mono hE2 hrho)) ?_
      rintro full s3 hE3 ⟨hfull, c3, e3⟩
      have hlen : ((List.range n).map (roundCh S s.cur.sblocks) ++ bitsV (idx >>> n) (W.bitVars - n) : List F.E).length = W.bitVars := by
        rw [List.length_append, List.length_map, List.length_range, bitsV_length]; omega
      refine Spec.bindT (weightAt_spec hE3.inv he hl (((hd.mono hE1).mono hE2).mono hE3) hr hfull (by rw [hlen]; exact hin)) ?_
      rintro w s4 hE4 ⟨hw, c4, e4⟩
      refine Spec.bindT (times_spec (h := v) hE4.inv (by up) hw) ?_
      rintro t s5 hE5 ⟨ht, c5, e5⟩
      refine Spec.bindT (plus_spec (h := cl) hE5.inv (by up) ht) ?_
      rintro q s6 hE6 ⟨hq6, c6, e6⟩
      have cc : s6.cur = s2.cur := by rw [c6, c5, c4, c3]
      exact Spec.pure hE6.inv _ ⟨q, full, v, rfl, ⟨by up, by up⟩, hq6, by rw [cc, a2, a1, Nat.add_assoc], by rw [cc, b2, b1]; rfl, by rw [e6, e5, e4, e3, e2, e1]⟩
    · rintro _ s1 hE ⟨q, full, v, rfl, hcl, hq1, a1, b1, e1⟩
      refine (blocks_loop he hl hin hr f hf xs ys _ _ _ (qv ++ [_]) (cv ++ [_]) s1 hE.inv (hd.mono hE) (hxs.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.mono hE⟩) ((hq.imp fun _ _ h => h.mono hE).snoc hq1) ((hc.imp fun _ _ h => h.mono hE).snoc hcl)).conseq Iff.rfl ?_
      rintro g' s2 _ ⟨h1, h2, h3, a2, b2, e2⟩
      rw [a1, b1, List.append_assoc] at h1 h2
      rw [← Nat.add_assoc] at h1 h2
      refine ⟨h1, h2, ?_, ?_, ?_, e2.trans e1⟩
      · rw [h3]; simp only [blockSlots, List.map_cons, List.sum_cons]; omega
      · rw [a2, a1]; simp only [blockWords, List.map_cons, List.sum_cons]; omega
      · rw [b2, b1]; simp only [blockDraws, List.map_cons, List.sum_cons]; omega

set_option maxHeartbeats 2000000 in
/-- **The public wiring as the receiver runs it.** -/
theorem wireRun_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) {W : Wiring} (he : Explicit W) (hl : W.legacyFlat = false) (hne : W.blocks ≠ []) (hin : InTable W W.bitVars) (hv : ∀ b ∈ W.blocks, b.2 ≤ W.bitVars)
    (runs : List Nat) {bits : List (List V)} {bv : List (List F.E)} (hb : All₂ (HoldsL S s) bits bv) (base start : Nat) :
    let T := wireAt s W base
    Spec S s (wireRun W runs bits base start)
      (S 0 s.cur.apos = 1 ∧ S 0 (s.cur.apos + 1) = BitVec.ofNat 64 W.compactBytes.length ∧
        HeaderIs S (s.cur.apos + 1 + 1) (fun i => (wireTies runs start (s.cur.apos + 1)).any fun p => p.2 == s.cur.apos + 1 + 1 + i) (TransparentWiring.leWords W.compactBytes) 0) fun o s' =>
      All₂ (IsClaim S s') o.1 ((T.out S W).map Prod.fst) ∧
      All₂ (fun q f => Hid S s' q f) o.2.1 ((fun m => (T.shares S).foldl (fun a f => a + f m) (wireTarget W runs (T.r S) bv)) :: (T.out S W).map Prod.snd) ∧
      o.2.2.2 = wireTies runs start (s.cur.apos + 1) ∧ o.2.2.1 = max (base + 1) (base + W.blocks.length + blockSlots W.blocks) ∧
      s'.cur.apos = T.sums + F.words * W.blocks.length + blockWords F W.blocks ∧ s'.cur.sblocks = T.b1 + blockDraws W.blocks ∧ s'.epos = s.epos := by
  intro T
  unfold wireRun
  refine Spec.bind (absorb0 hs 1) ?_
  rintro _ s1 hE1 ⟨⟨a1, b1, e1⟩, q1⟩
  refine Spec.bindT (get_spec hE1.inv) ?_
  rintro _ _ hE1' ⟨rfl, rfl⟩
  dsimp only
  rw [hl, ite_eq_right Bool.false_ne_true, a1]
  refine Spec.bind_T ((absorbHeader_spec hE1.inv _ _).conseq (by rw [a1]) fun _ _ _ h => h) ?_
  rintro _ s2 hE2 ⟨⟨a2, b2, e2⟩, q2⟩
  refine Spec.bindT (challenges_dr hE2.inv (drawAt_start q2) _) ?_
  rintro r s3 hE3 ⟨hr, d3, a3, e3⟩
  have b3 := d3.sblocks
  refine Spec.bindT (eqTable_spec hE3.inv (All₂.takeN 6 hr)) ?_
  rintro eq6 s4 hE4 ⟨h6, c4, e4⟩
  have pr : HoldsL S s3 r (T.r S) := by rw [b2, b1] at hr; exact hr
  have pa3 : s3.cur.apos = T.sums := by
    rw [a3, a2, a1]
    show s.cur.apos + 1 + (1 + (TransparentWiring.leWords W.compactBytes).length) = s.cur.apos + 2 + (TransparentWiring.leWords W.compactBytes).length
    omega
  have pb3 : s3.cur.sblocks = T.b1 := by rw [b3, b2, b1]; rfl
  have lr : (T.r S).length = W.place.2 := by simp [WireAt.r, T, wireAt]
  refine Spec.bindT (mapM_all _ (fun (x : Placed × V × List V) b s => x.1 = b ∧ Holds S s x.2.1 (hiVal (T.r S) b) ∧ HoldsL S s x.2.2 (ekVal (T.r S) b)) (fun s => HoldsL S s r (T.r S))
    (fun _ _ _ _ _ hE h => ⟨h.1, h.2.1.mono hE, HoldsL.mono hE h.2.2⟩) (fun _ _ _ hE h => HoldsL.mono hE h) ?placed W.place.1 s4 hE4.inv (HoldsL.mono hE4 pr)) ?_
  case placed =>
    intro b s' h' hp
    refine Spec.bindT (idxFactors_loop (b.base >>> b.vars) _ ?_ (r.drop b.vars) _ 0 s' h' (All₂.dropN b.vars hp)) ?_
    · intro x i v u hu hx
      by_cases hb : (b.base >>> b.vars).testBit i = true
      · simp only [hb, ↓reduceIte]; exact Spec.pure hu x ⟨hx, rfl, rfl⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact lin1_spec hu 1 hx
    rintro fs u1 hU1 ⟨hfs, m1, n1⟩
    refine Spec.bindT (prod_spec hU1.inv hfs) ?_
    rintro hi u2 hU2 ⟨hhi, m2, n2⟩
    refine Spec.bindT (eqTable_spec hU2.inv (All₂.takeN (b.vars - b.bVars) (All₂.dropN b.bVars (HoldsL.mono hU2 (HoldsL.mono hU1 hp))))) ?_
    rintro ek u3 hU3 ⟨hek, m3, n3⟩
    exact Spec.pure hU3.inv _ ⟨⟨rfl, by rw [prodL_facs] at hhi; exact hhi.mono hU3, hek⟩, by rw [m3, m2, m1], by rw [n3, n2, n1]⟩
  rintro blocks s5 hE5 ⟨hblocks, c5, e5⟩
  refine Spec.bindT (Q₁ := fun ps s' => HoldsL S s' ps (W.place.1.map fun b => hiVal (T.r S) b * wsum ((ekVal (T.r S) b).take (publicOf runs b.kind).length) ((publicOf runs b.kind).map fun j => wsum (eqTabL ((T.r S).take 6)) (bv.getD j []))) ∧ Same s5 s') ?_ ?_
  · refine mapM_related _ (fun (x : Placed × V × List V) b s => x.1 = b ∧ Holds S s x.2.1 (hiVal (T.r S) b) ∧ HoldsL S s x.2.2 (ekVal (T.r S) b))
      (fun s => HoldsL S s eq6 (eqTabL ((T.r S).take 6)) ∧ All₂ (HoldsL S s) bits bv) _ (fun _ _ _ _ _ hE h => ⟨h.1, h.2.1.mono hE, HoldsL.mono hE h.2.2⟩)
      (fun _ _ _ hE h => ⟨HoldsL.mono hE h.1, h.2.imp fun _ _ h => HoldsL.mono hE h⟩) ?_ blocks W.place.1 s5 hE5.inv hblocks
      ⟨by have h := HoldsL.mono hE5 h6; rw [b2, b1] at h; exact h, ?_⟩
    · rintro ⟨b', hi, ek⟩ b u hu ⟨hb', hhi, hek⟩ ⟨h6', hb6⟩
      dsimp only at hb' hhi hek ⊢
      subst hb'
      change Spec S u (do
        let vs ← (publicOf runs b'.kind).mapM fun j => TransparentClosing.dot eq6 (bits.getD j [])
        let d ← TransparentClosing.dot (ek.take (publicOf runs b'.kind).length) vs
        mul hi d) True _
      refine Spec.bindT (mapM_values _ (fun j => wsum (eqTabL ((T.r S).take 6)) (bv.getD j [])) (fun s => HoldsL S s eq6 (eqTabL ((T.r S).take 6)) ∧ All₂ (HoldsL S s) bits bv)
        (fun _ _ _ hE h => ⟨HoldsL.mono hE h.1, h.2.imp fun _ _ h => HoldsL.mono hE h⟩) (fun j v hv hp => dot_spec hv hp.1 (bits_at hp.2 j)) (publicOf runs b'.kind) hu ⟨h6', hb6⟩) ?_
      rintro vs u1 hU1 ⟨hvs, m1, n1⟩
      refine Spec.bindT (dot_spec hU1.inv (All₂.takeN _ (HoldsL.mono hU1 hek)) hvs) ?_
      rintro d u2 hU2 ⟨hd, m2, n2⟩
      refine (mul_spec hU2.inv ((hhi.mono hU1).mono hU2) hd).conseq Iff.rfl ?_
      rintro v u3 _ ⟨hv, m3, n3⟩
      exact ⟨hv, by rw [m3, m2, m1], by rw [n3, n2, n1]⟩
    · exact hb.imp fun _ _ h => by have := HoldsL.mono (((((hE1.trans hE2).trans hE3).trans hE4).trans hE5)) h; exact this
  rintro parts s6 hE6 ⟨hparts, c6, e6⟩
  refine Spec.bindT (sum_spec hE6.inv hparts) ?_
  rintro tgt s7 hE7 ⟨htgt, c7, e7⟩
  rw [pure_bind]
  refine Spec.bindT (takes_spec base W.blocks.length hE7.inv) ?_
  rintro shares s8 hE8 ⟨hshares, lsh, a8, b8, e8⟩
  have cc : s7.cur = s3.cur := by rw [c7, c6, c5, c4]
  rw [cc, pa3] at hshares
  have pa8 : s8.cur.apos = T.sums + F.words * T.blocks := by rw [a8, cc, pa3]; rfl
  have pb8 : s8.cur.sblocks = T.b1 := by rw [b8, cc, pb3]; rfl
  have hs0 : (!shares.isEmpty) = true := by
    cases shares with
    | nil => exact absurd (List.length_eq_zero_iff.1 lsh.symm) hne
    | cons _ _ => rfl
  rw [ite_eq_left hs0]
  refine Spec.bindT (const_spec hE8.inv 0) ?_
  rintro o s9 hE9 ⟨-, c9, e9⟩
  refine Spec.bindT (plus_foldlM shares (T.shares S) _ (fun _ => wireTarget W runs (T.r S) bv) s9 hE9.inv (hshares.imp fun _ _ h => h.mono hE9) (Hid.public ((htgt.mono hE8).mono hE9))) ?_
  rintro target s10 hE10 ⟨htarget, c10, e10⟩
  have h48 := (((hE6.trans hE7).trans hE8).trans hE9).trans hE10
  have hd : Drawn S s10 W { r := r, blocks := blocks } (T.r S) :=
    ⟨HoldsL.mono h48 (HoldsL.mono hE5 (HoldsL.mono hE4 pr)), hblocks.imp fun _ _ h => ⟨h.1, h.2.1.mono h48, HoldsL.mono h48 h.2.2⟩⟩
  have hz : All₂ (fun (x : (Nat × Nat) × H) y => x.1 = y.1 ∧ x.1.2 ≤ W.bitVars ∧ Hid S s10 x.2 y.2) (W.blocks.zip shares) (W.blocks.zip (T.shares S)) := by
    have hh : All₂ (fun h f => Hid S s10 h f) shares (T.shares S) := hshares.imp fun _ _ h => (h.mono hE9).mono hE10
    clear hshares hs0 hne lsh pa8 a8
    generalize W.blocks = bs at hv ⊢
    generalize T.shares S = fs at hh ⊢
    induction hh generalizing bs with
    | nil => rw [List.zip_nil_right, List.zip_nil_right]; exact .nil
    | cons h1 _ ih =>
      cases bs with
      | nil => exact .nil
      | cons b bs => exact .cons ⟨rfl, hv b (List.mem_cons_self ..), h1⟩ (ih bs fun b hb => hv b (List.mem_cons_of_mem _ hb))
  have pc : s10.cur = s8.cur := by rw [c10, c9]
  refine Spec.bindT (blocks_loop he hl hin (fun b hb => by rw [lr]; exact place_vars W b hb) _ (fun _ _ => rfl) _ _ [target] [] _ [_] [] s10 hE10.inv hd hz (.cons htarget .nil) .nil) ?_
  rintro ⟨qs, cs, off⟩ s11 hE11 ⟨hqs, hcs, hoff, a11, b11, e11⟩
  rw [pc, pa8, pb8, lsh] at hqs hcs
  have hz' : (W.blocks.zip shares).map Prod.fst = W.blocks := List.map_fst_zip (by rw [lsh]; exact Nat.le_refl _)
  rw [hz', lsh] at hoff
  rw [hz', pc, pa8] at a11
  rw [hz', pc, pb8] at b11
  exact Spec.pure hE11.inv _ ⟨hcs, hqs, rfl, by rw [← hoff], a11, b11, by rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]⟩

/-! ## The whole run -/

/-- The program between the public words and the opening: the word system, the wiring, the batch of their claims, and the bank's query. -/
def checksRun (prod linear : TransparentHiding.Rows) (W : Wiring) (runs : List Nat) (bits : List (List V)) (start nc : Nat) (tiling : List TransparentClosing.TSeg) : VM F (List V × V × H) := do
  let (word, qs, base) ← wordRun prod linear W.bitVars
  let (wires, checks, batchBase, _) ← wireRun W runs bits base start
  let (r, v, residual) ← batch (word :: wires) batchBase nc tiling
  let bank ← foldBank (qs ++ checks ++ [residual])
  return (r, v, bank)

/-- What the run reads: the places of its parts, one after another. -/
structure RunAt (F : ChallengeField) where
  word : WordAt F
  wire : WireAt F
  /-- The batch: its first absorbed word, its first drawn-from call, its slots, and its coordinates. -/
  a : Nat
  b : Nat
  o : Nat
  nc : Nat

namespace RunAt
variable (R : RunAt F) (S : Streams) (prod linear : TransparentHiding.Rows) (W : Wiring) (runs : List Nat) (bv : List (List F.E)) (tiling : List TransparentClosing.TSeg)

/-- The claims of the runs, each a point and a value at the pads. -/
def claims : List (List F.E × (Pads F → F.E)) := (R.word.rho S, R.word.v S) :: (R.wire.out S W).map Prod.fst
def gamma : F.E := extAt S 1 (17 * R.b)
def point : List F.E := (List.range R.nc).map (roundCh S (R.b + 1))
def msgs : Nat := R.a + 1 + F.words * (W.blocks.length + 1)
/-- The value that the opening is asked for, in the clear. -/
def value : F.E := extAt S 0 (R.msgs W + 2 * F.words * R.nc)
def lambda : F.E := extAt S 1 (17 * (R.b + 1 + R.nc))

/-- The batch's query. -/
def residual (m : Pads F) : F.E :=
  Sumcheck.quadRounds (roundCh S (R.b + 1)) 0 (foldQ (R.gamma S) ((R.claims S W).map fun x => x.2 m)) (quadPadded S (R.msgs W) R.o R.nc m) +
    foldQ (R.gamma S) ((R.claims S W).map fun x => twVal x.1 (R.point S) (some tiling)) * R.value S W

/-- Every query of the run, as a function of the pads. -/
def queries : List (Pads F → F.E) :=
  R.word.queries S prod linear ++ ((fun m => (R.wire.shares S).foldl (fun a f => a + f m) (wireTarget W runs (R.wire.r S) bv)) :: (R.wire.out S W).map Prod.snd) ++ [R.residual S W tiling]
end RunAt

/-- The run's places, from the state it starts in. -/
def runAt (s : St F) (prod linear : TransparentHiding.Rows) (W : Wiring) (nc : Nat) : RunAt F :=
  let word := wordAt s prod linear W.bitVars
  let wire : WireAt F := { a := word.last + F.words * 4, b := word.b4 + 1, header := (TransparentWiring.leWords W.compactBytes).length, mu := W.place.2, blocks := W.blocks.length, base := word.sends + 3 }
  { word, wire, a := wire.sums + F.words * W.blocks.length + blockWords F W.blocks, b := wire.b1 + blockDraws W.blocks,
    o := max (wire.base + 1) (wire.base + W.blocks.length + blockSlots W.blocks), nc }

theorem blockOut_length (W : Wiring) (r : List F.E) : ∀ (l : List ((Nat × Nat) × (Pads F → F.E))) (a b o : Nat), (blockOut S W r l a b o).length = l.length
  | [], _, _, _ => rfl
  | _ :: l, _, _, _ => congrArg Nat.succ (blockOut_length W r l _ _ _)

/-- What the run checks in the clear: the headers of its three parts, the number of the claims, and that the batch absorbed the claims' public parts. -/
structure Heads (S : Streams) (R : RunAt F) (W : Wiring) (runs : List Nat) (start : Nat) : Prop where
  word : S 0 R.word.a = 0 ∧ S 0 (R.word.a + 1) = 0
  wire : S 0 R.wire.a = 1 ∧ S 0 (R.wire.a + 1) = BitVec.ofNat 64 W.compactBytes.length ∧
    HeaderIs S (R.wire.a + 1 + 1) (fun i => (wireTies runs start (R.wire.a + 1)).any fun p => p.2 == R.wire.a + 1 + 1 + i) (TransparentWiring.leWords W.compactBytes) 0
  batch : S 0 R.a = BitVec.ofNat 64 (W.blocks.length + 1) ∧ ∀ k (hk : k < (R.claims S W).length), extAt S 0 (R.a + 1 + F.words * k) = (R.claims S W)[k].2 fun _ => 0

/-- **The run up to the opening.** It accepts exactly the streams whose clear words are in place, and leaves the batch's point and value and one query on the bank: the fold, at a `λ` drawn after everything else, of the
defects of all the masked checks. -/
theorem checksRun_spec [OneBlock F] {s : St F} (hs : TransparentVmSpec.Inv S s) {prod linear : TransparentHiding.Rows} {W : Wiring} (he : Explicit W) (hl : W.legacyFlat = false) (hne : W.blocks ≠ [])
    (hin : InTable W W.bitVars) (hv : ∀ b ∈ W.blocks, b.2 ≤ W.bitVars) (hn : 6 ≤ W.bitVars) (okp : RowsOk prod (2 ^ (W.bitVars - 6))) (okl : linear.count ≠ 0 → RowsOk linear (2 ^ (W.bitVars - 6)))
    (runs : List Nat) {bits : List (List V)} {bv : List (List F.E)} (hb : All₂ (HoldsL S s) bits bv) (start nc : Nat) (tiling : List TransparentClosing.TSeg) :
    let R := runAt s prod linear W nc
    Spec S s (checksRun prod linear W runs bits start nc tiling) (Heads S R W runs start) fun o s' =>
      HoldsL S s' o.1 (R.point S) ∧ Holds S s' o.2.1 (R.value S W) ∧ Hid S s' o.2.2 (fun m => foldQ (R.lambda S) ((R.queries S prod linear W runs bv tiling).map (· m))) ∧ s'.epos = s.epos := by
  intro R
  unfold checksRun
  refine (Spec.bind (wordRun_spec hs prod linear W.bitVars hn okp okl) (c₂ := (S 0 R.wire.a = 1 ∧ S 0 (R.wire.a + 1) = BitVec.ofNat 64 W.compactBytes.length ∧
      HeaderIs S (R.wire.a + 1 + 1) (fun i => (wireTies runs start (R.wire.a + 1)).any fun p => p.2 == R.wire.a + 1 + 1 + i) (TransparentWiring.leWords W.compactBytes) 0) ∧
      (S 0 R.a = BitVec.ofNat 64 (W.blocks.length + 1) ∧ ∀ k (hk : k < (R.claims S W).length), extAt S 0 (R.a + 1 + F.words * k) = (R.claims S W)[k].2 fun _ => 0)) ?_).conseq
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.word, h.wire, h.batch⟩⟩ fun _ _ _ h => h
  rintro ⟨word, qs, base⟩ s1 hE1 ⟨hpt, hval, hqs, hbase, a1, b1, e1⟩
  dsimp only at hpt hval hqs hbase ⊢
  subst hbase
  have ew : wireAt s1 W (R.word.sends + 3) = R.wire := by show WireAt.mk _ _ _ _ _ _ = WireAt.mk _ _ _ _ _ _; rw [a1, b1]; rfl
  have hw := wireRun_spec hE1.inv he hl hne hin hv runs (hb.imp fun _ _ h => HoldsL.mono hE1 h) (R.word.sends + 3) start
  dsimp only at hw
  rw [ew, a1] at hw
  refine Spec.bind hw ?_
  rintro ⟨wires, checks, bb, ties⟩ s2 hE2 ⟨hcl, hch, -, hbb, a2, b2, e2⟩
  dsimp only at hcl hch hbb ⊢
  have hbb : bb = R.o := hbb
  subst hbb
  have hclaims : All₂ (IsClaim S s2) (word :: wires) (R.claims S W) := .cons ⟨HoldsL.mono hE2 hpt, hval.mono hE2⟩ hcl
  have hlen : (word :: wires).length = W.blocks.length + 1 := by
    rw [List.length_cons, All₂.length hcl, List.length_map, WireAt.out, blockOut_length, List.length_zip, WireAt.shares, List.length_map, List.length_range]
    show min W.blocks.length W.blocks.length + 1 = _
    rw [Nat.min_self]
  have pa : s2.cur.apos = R.a := a2
  have pb : s2.cur.sblocks = R.b := b2
  have hbt := batch_spec hE2.inv hclaims R.o nc tiling
  dsimp only at hbt
  rw [hlen, pa, pb] at hbt
  refine Spec.bind_T hbt ?_
  rintro ⟨r, v, residual⟩ s3 hE3 ⟨hr, hv3, hres, ⟨a3, b3, e3⟩, q3⟩
  dsimp only at hr hv3 hres ⊢
  have hall : All₂ (fun q f => Hid S s3 q f) (qs ++ checks ++ [residual]) (R.queries S prod linear W runs bv tiling) :=
    All₂.append (All₂.append (hqs.imp fun _ _ h => (h.mono hE2).mono hE3) (hch.imp fun _ _ h => h.mono hE3)) (.cons hres .nil)
  refine Spec.bindT (foldBank_spec hE3.inv q3 hall) ?_
  rintro bank s4 hE4 ⟨hbank, e4⟩
  refine Spec.pure hE4.inv _ ⟨HoldsL.mono hE4 hr, hv3.mono hE4, ?_, by rw [e4, e3, e2, e1]⟩
  rw [b3, pb, ← Nat.add_assoc] at hbank
  exact hbank

/-! ## What the bank's query says -/

theorem foldQ_rlc (l : F.E) : ∀ qs : List F.E, foldQ l qs = rlc l qs
  | [] => rfl
  | q :: qs => by
    show foldQ l qs * l + q = q + l * rlc l qs
    rw [foldQ_rlc l qs]; grind

/-- **At most `n - 1` values of `λ` fold `n` queries to zero that are not all zero.** The pads and all the messages are committed before `λ` is drawn. -/
theorem fold_hides_few (qs : List F.E) (hne : ∃ q ∈ qs, q ≠ 0) (ls : List F.E) (hn : ls.Nodup) : (ls.filter fun l => decide (foldQ l qs = 0)).length ≤ qs.length - 1 := by
  have hz : ∀ (n : Nat) (l : F.E), rlc l (List.replicate n (0 : F.E)) = 0 := fun n l => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; show 0 + l * rlc l _ = 0; rw [ih]; grind
  have h := batch_bad_challenges_le qs (List.replicate qs.length (0 : F.E)) (by simp) (fun e => by
    obtain ⟨q, hq, h0⟩ := hne
    exact h0 (List.eq_of_mem_replicate (e ▸ hq))) ls hn
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun l _ => ?_))) h
  rw [hz, foldQ_rlc]; exact decide_eq_decide.2 eq_comm

/-- **The transparent verifier's checks on the padded transcript** at the pads `m`: the outer rounds end at the zero-check of the product and `C`; the committed product is `A B` as far as the drawn `e` tells
(`product_or_guess`); the inner rounds end at the rows' weight of the segment's value; the shares of the wiring's blocks add up to the public target; each block's rounds end at the wiring's weight of its value; and the
batch's rounds end at the claims' weight of the value that the opening is asked for. -/
structure Accepted (R : RunAt F) (S : Streams) (prod linear : TransparentHiding.Rows) (W : Wiring) (runs : List Nat) (bv : List (List F.E)) (tiling : List TransparentClosing.TSeg) (m : Pads F) : Prop where
  outer : R.word.outerClaim S m = Sumcheck.eqEval (R.word.tau S) (R.word.r S) * (R.word.ab S m + R.word.cv S m)
  product : R.word.e S * (R.word.av S m * R.word.bv S m + R.word.ab S m) = R.word.bv S m * m (R.word.sends + 1) + R.word.cross S m
  inner : R.word.innerClaim S m + R.word.konst S prod linear * prodL (R.word.rho S) = R.word.v S m * R.word.weight S prod linear
  shares : (R.wire.shares S).foldl (fun a f => a + f m) (wireTarget W runs (R.wire.r S) bv) = 0
  blocks : ∀ x ∈ R.wire.out S W, x.2 m = 0
  batch : Sumcheck.quadRounds (roundCh S (R.b + 1)) 0 (foldQ (R.gamma S) ((R.claims S W).map fun x => x.2 m)) (quadPadded S (R.msgs W) R.o R.nc m) =
    foldQ (R.gamma S) ((R.claims S W).map fun x => twVal x.1 (R.point S) (some tiling)) * R.value S W

/-- **Queries that are zero at the committed pads are the transparent verifier's checks.** -/
theorem accepted_of_zero (R : RunAt F) (S : Streams) (prod linear : TransparentHiding.Rows) (W : Wiring) (runs : List Nat) (bv : List (List F.E)) (tiling : List TransparentClosing.TSeg) (m : Pads F)
    (h : ∀ q ∈ R.queries S prod linear W runs bv tiling, q m = 0) : Accepted R S prod linear W runs bv tiling m := by
  have word : ∀ q ∈ R.word.queries S prod linear, q m = 0 := fun q hq => h q (List.mem_append_left _ (List.mem_append_left _ hq))
  have h1 := word _ (List.mem_cons_self ..)
  have h2 := word _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := word _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := word _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  obtain ⟨o, i, e⟩ := word_queries h1 h2 h3 h4
  have hb := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨o, e, i, h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))), fun x hx => ?_, ?_⟩
  · exact h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))))
  · have hb : _ + _ = (0 : F.E) := hb
    have h2 : ∀ a b : F.E, a + b = 0 → a = b := fun a b h => by grind
    exact h2 _ _ hb

#assert_std_axioms inTable_of_ok weightAt_spec absorbHeader_spec place_vars place_public blocks_loop wireRun_spec checksRun_spec fold_hides_few accepted_of_zero

end PanZk.Zkvm.TransparentHidingSpec
