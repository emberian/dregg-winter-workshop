-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowInsert
import PanZk.Zkvm.SolanaSquaredPool5FlowCollectSound
import Dsig.Tooth

/-!
# Soundness & Sorted-Insertion Theorems for `Pool5FlowInsert` (Lane-18 `SemBook`)

Proves the pure algebraic and ordering guarantees underlying `SolanaSquaredPool5FlowInsert`:

1. **Strict `[u8; 32]` byte-lexicographic order (`bswap64`, `ltBytes32`)**:
   - `bswap64_involutive`, `bswap64_inj`: 64-bit byte-swap is an involution.
   - `ltBytes32_irrefl`, `ltBytes32_asymm`, `ltBytes32_trans`: `ltBytes32` is a strict order on `Dg`
     matching Rust's `[u8; 32]::cmp` (`BTreeMap<Hash, FlowClear>`).
2. **Sorted `Nodup` insertion invariant (`sorted_insert_preserves_sorted_and_nodup`)**:
   - Given a strictly `ltBytes32`-sorted key list `pfx ++ sfx`, if every boundary check holds
     (`pfx.getLast? = some p → ltBytes32 p k = true` and `sfx.head? = some n → ltBytes32 k n = true`),
     then `k ∉ pfx ++ sfx`, `pfx ++ k :: sfx` is strictly `ltBytes32`-sorted, and `(pfx ++ k :: sfx).Nodup`.
3. **Dual packed `Pending` insertion equivalence (`pending_insert_pair_exact`)**:
   - Calling `pendingPush` + `pendingSuffix` in dual orientation `(postFp1, preFp0)` proves
     `prePending = treeRoot P d (pfx ++ sfx)` and `postPending = treeRoot P d (pfx ++ leafNew :: sfx)`.
4. **Collision-resistant `FlowInsertTerms` binding & negative `#tooth` controls**:
   - Distinct `asset`, `venue`, `pool5Desc`, or `wideDesc` produce distinct `FlowInsertTerms.commit`
     unless `H` is broken.
   - Duplicate key insertion (`prevCm = escrowCm` or `nextCm = escrowCm`) is refused by `ltBytes32_irrefl`.
   - Kernel-checked structural well-formedness (`tooth_flow_insert_book_wf`) of the 14-region `insertBook`.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowInsert

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

set_option autoImplicit false

/-! ## 1. `bswap64` Involution & Strict Order `ltBytes32` -/

private theorem bswap64_getLsbD_involutive (w : Word) :
    ∀ k : Nat, k < 64 → (bswap64 (bswap64 w)).getLsbD k = w.getLsbD k := by
  intro k hk
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
  | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
  | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
  | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55
  | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 =>
    simp [bswap64]
  | _ + 64 => omega

theorem bswap64_involutive (w : Word) : bswap64 (bswap64 w) = w :=
  BitVec.eq_of_getLsbD_eq (bswap64_getLsbD_involutive w)

theorem bswap64_inj {a b : Word} (h : bswap64 a = bswap64 b) : a = b := by
  have := congrArg bswap64 h
  rwa [bswap64_involutive, bswap64_involutive] at this

theorem ltBytes32_irrefl (a : Dg) : ltBytes32 a a = false := by
  simp [ltBytes32]

private theorem word_lt_asymm {x y : Word} (h : decide (x < y) = true) : decide (y < x) = false := by
  rw [decide_eq_true_iff, BitVec.lt_def] at h
  rw [decide_eq_false_iff_not, BitVec.lt_def]
  omega

private theorem word_lt_trans {x y z : Word} (h1 : decide (x < y) = true) (h2 : decide (y < z) = true) :
    decide (x < z) = true := by
  rw [decide_eq_true_iff, BitVec.lt_def] at h1 h2 ⊢
  omega

private theorem word_ne_of_lt {x y : Word} (h : decide (x < y) = true) : x ≠ y := by
  rw [decide_eq_true_iff, BitVec.lt_def] at h
  intro heq; subst heq; omega

theorem ltBytes32_asymm {a b : Dg} (h : ltBytes32 a b = true) : ltBytes32 b a = false := by
  unfold ltBytes32 at h ⊢
  by_cases ha : bswap64 a.a = bswap64 b.a
  · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hb : bswap64 a.b = bswap64 b.b
    · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hc : bswap64 a.c = bswap64 b.c
      · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact word_lt_asymm h
      · have hcb : (bswap64 b.c != bswap64 a.c) = true := bne_iff_ne.mpr (Ne.symm hc)
        have hca : (bswap64 a.c != bswap64 b.c) = true := bne_iff_ne.mpr hc
        simp only [hca, ↓reduceIte] at h
        simp only [hcb, ↓reduceIte]
        exact word_lt_asymm h
    · have hbb : (bswap64 b.b != bswap64 a.b) = true := bne_iff_ne.mpr (Ne.symm hb)
      have hba : (bswap64 a.b != bswap64 b.b) = true := bne_iff_ne.mpr hb
      simp only [hba, ↓reduceIte] at h
      simp only [hbb, ↓reduceIte]
      exact word_lt_asymm h
  · have hab : (bswap64 b.a != bswap64 a.a) = true := bne_iff_ne.mpr (Ne.symm ha)
    have haa : (bswap64 a.a != bswap64 b.a) = true := bne_iff_ne.mpr ha
    simp only [haa, ↓reduceIte] at h
    simp only [hab, ↓reduceIte]
    exact word_lt_asymm h

theorem ltBytes32_trans {a b c : Dg} (hab : ltBytes32 a b = true) (hbc : ltBytes32 b c = true) :
    ltBytes32 a c = true := by
  unfold ltBytes32 at hab hbc ⊢
  by_cases ha1 : bswap64 a.a = bswap64 b.a
  · simp only [ha1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab
    by_cases ha2 : bswap64 b.a = bswap64 c.a
    · have ha3 : bswap64 a.a = bswap64 c.a := ha1.trans ha2
      simp only [ha2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbc
      simp only [ha3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hb1 : bswap64 a.b = bswap64 b.b
      · simp only [hb1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab
        by_cases hb2 : bswap64 b.b = bswap64 c.b
        · have hb3 : bswap64 a.b = bswap64 c.b := hb1.trans hb2
          simp only [hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbc
          simp only [hb3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : bswap64 a.c = bswap64 b.c
          · simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab
            by_cases hc2 : bswap64 b.c = bswap64 c.c
            · have hc3 : bswap64 a.c = bswap64 c.c := hc1.trans hc2
              simp only [hc2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbc
              simp only [hc3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact word_lt_trans hab hbc
            · have hc3 : (bswap64 a.c != bswap64 c.c) = true := bne_iff_ne.mpr (by rw [hc1]; exact hc2)
              simp only [bne_iff_ne.mpr hc2, ↓reduceIte] at hbc
              simp only [hc3, ↓reduceIte]; rwa [hc1]
          · simp only [bne_iff_ne.mpr hc1, ↓reduceIte] at hab
            by_cases hc2 : bswap64 b.c = bswap64 c.c
            · have hc3 : (bswap64 a.c != bswap64 c.c) = true := bne_iff_ne.mpr (by rw [← hc2]; exact hc1)
              simp only [hc3, ↓reduceIte]; rwa [← hc2]
            · simp only [bne_iff_ne.mpr hc2, ↓reduceIte] at hbc
              have hlt := word_lt_trans hab hbc
              have hc3 : (bswap64 a.c != bswap64 c.c) = true := bne_iff_ne.mpr (word_ne_of_lt hlt)
              simp only [hc3, ↓reduceIte]; exact hlt
        · have hb3 : (bswap64 a.b != bswap64 c.b) = true := bne_iff_ne.mpr (by rw [hb1]; exact hb2)
          simp only [bne_iff_ne.mpr hb2, ↓reduceIte] at hbc
          simp only [hb3, ↓reduceIte]; rwa [hb1]
      · simp only [bne_iff_ne.mpr hb1, ↓reduceIte] at hab
        by_cases hb2 : bswap64 b.b = bswap64 c.b
        · have hb3 : (bswap64 a.b != bswap64 c.b) = true := bne_iff_ne.mpr (by rw [← hb2]; exact hb1)
          simp only [hb3, ↓reduceIte]; rwa [← hb2]
        · simp only [bne_iff_ne.mpr hb2, ↓reduceIte] at hbc
          have hlt := word_lt_trans hab hbc
          have hb3 : (bswap64 a.b != bswap64 c.b) = true := bne_iff_ne.mpr (word_ne_of_lt hlt)
          simp only [hb3, ↓reduceIte]; exact hlt
    · have ha3 : (bswap64 a.a != bswap64 c.a) = true := bne_iff_ne.mpr (by rw [ha1]; exact ha2)
      simp only [bne_iff_ne.mpr ha2, ↓reduceIte] at hbc
      simp only [ha3, ↓reduceIte]; rwa [ha1]
  · simp only [bne_iff_ne.mpr ha1, ↓reduceIte] at hab
    by_cases ha2 : bswap64 b.a = bswap64 c.a
    · have ha3 : (bswap64 a.a != bswap64 c.a) = true := bne_iff_ne.mpr (by rw [← ha2]; exact ha1)
      simp only [ha3, ↓reduceIte]; rwa [← ha2]
    · simp only [bne_iff_ne.mpr ha2, ↓reduceIte] at hbc
      have hlt := word_lt_trans hab hbc
      have ha3 : (bswap64 a.a != bswap64 c.a) = true := bne_iff_ne.mpr (word_ne_of_lt hlt)
      simp only [ha3, ↓reduceIte]; exact hlt

theorem ltBytes32_ne {a b : Dg} (h : ltBytes32 a b = true) : a ≠ b := by
  intro heq; subst heq; rw [ltBytes32_irrefl] at h; cases h

/-! ## 2. Strictly Sorted `Nodup` Insertion Preservation -/

/-- Strict `ltBytes32`-sortedness of a key list (`BTreeMap<Hash, FlowClear>` invariant). -/
def StrictlySorted : List Dg → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ltBytes32 a b = true ∧ StrictlySorted (b :: rest)

theorem strictlySorted_head_lt_all : ∀ {a : Dg} {xs : List Dg},
    StrictlySorted (a :: xs) → ∀ x ∈ xs, ltBytes32 a x = true
  | _, [], _, _, h => nomatch h
  | a, b :: rest, ⟨hab, hrest⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab
    · exact ltBytes32_trans hab (strictlySorted_head_lt_all hrest x hx')

theorem strictlySorted_nodup : ∀ {xs : List Dg}, StrictlySorted xs → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
    refine List.nodup_cons.mpr ⟨?_, strictlySorted_nodup h.2⟩
    intro hmem
    exact ltBytes32_ne (strictlySorted_head_lt_all h a hmem) rfl

theorem strictlySorted_append_split : ∀ {pfx sfx : List Dg},
    StrictlySorted (pfx ++ sfx) → StrictlySorted pfx ∧ StrictlySorted sfx
  | [], _, h => ⟨trivial, h⟩
  | [a], [], _ => ⟨trivial, trivial⟩
  | [a], _ :: _, h => ⟨trivial, h.2⟩
  | a :: b :: rest, sfx, ⟨hab, hrest⟩ => by
    have ⟨hp, hs⟩ := strictlySorted_append_split (pfx := b :: rest) (sfx := sfx) hrest
    exact ⟨⟨hab, hp⟩, hs⟩

/-- **Boundary-checked insertion preserves strict sortedness and `Nodup`** (`View::add_pending`):
inserting `k` between `pfx` and `sfx` with `pfx.getLast? < k` and `k < sfx.head?` guarantees
`StrictlySorted (pfx ++ k :: sfx)` and `(pfx ++ k :: sfx).Nodup` (and hence `k ∉ pfx ++ sfx`). -/
theorem sorted_insert_preserves_sorted_and_nodup :
    ∀ (pfx sfx : List Dg) (k : Dg),
      StrictlySorted (pfx ++ sfx) →
      (∀ p, pfx.getLast? = some p → ltBytes32 p k = true) →
      (∀ n, sfx.head? = some n → ltBytes32 k n = true) →
      StrictlySorted (pfx ++ k :: sfx) ∧ (pfx ++ k :: sfx).Nodup
  | [], [], _, _, _, _ => ⟨trivial, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  | [], n :: rest, k, hs, _, hn => by
    have hkn : ltBytes32 k n = true := hn n rfl
    have hss : StrictlySorted (k :: n :: rest) := ⟨hkn, hs⟩
    exact ⟨hss, strictlySorted_nodup hss⟩
  | [p], [], k, _, hp, _ => by
    have hpk : ltBytes32 p k = true := hp p rfl
    have hss : StrictlySorted [p, k] := ⟨hpk, trivial⟩
    exact ⟨hss, strictlySorted_nodup hss⟩
  | [p], n :: rest, k, hs, hp, hn => by
    have hpk : ltBytes32 p k = true := hp p rfl
    have hkn : ltBytes32 k n = true := hn n rfl
    have hss : StrictlySorted (p :: k :: n :: rest) := ⟨hpk, hkn, hs.2⟩
    exact ⟨hss, strictlySorted_nodup hss⟩
  | a :: b :: rest, sfx, k, ⟨hab, hrest⟩, hp, hn => by
    have hp' : ∀ p, (b :: rest).getLast? = some p → ltBytes32 p k = true := by
      intro p hlast
      exact hp p (by simpa [List.getLast?_cons_cons] using hlast)
    have ⟨hsub, _⟩ := sorted_insert_preserves_sorted_and_nodup (b :: rest) sfx k hrest hp' hn
    have hss : StrictlySorted (a :: (b :: rest ++ k :: sfx)) := ⟨hab, hsub⟩
    exact ⟨hss, strictlySorted_nodup hss⟩

/-! ## 3. Dual Packed `Pending` Insertion Equivalence -/

/-- **Dual packed `Pending` insertion theorem**:
Calling `pendingPush` + `pendingSuffix` with `(postFp1, preFp0)` proves:
1. Pre-branch finalizes to `treeRoot P d (pfx ++ sfx)`.
2. Post-branch finalizes to `treeRoot P d (pfx ++ leafNew :: sfx)`. -/
theorem pending_insert_pair_exact (P : Permutation) (d : Nat) (pfx : List D50) (leafNew : D50)
    (sfx : List D50) (h : pfx.length + 1 + sfx.length < 2 ^ d) :
    let preFp0 := frontierOf P d pfx
    let postFp1 := binPush P d pfx.length leafNew preFp0
    let finalPost := pushSuffix P d (pfx.length + 1) sfx postFp1
    let finalPre := pushSuffix P d pfx.length sfx preFp0
    binFinalize P d (pfx.length + sfx.length) finalPre = treeRoot P d (pfx ++ sfx) ∧
    binFinalize P d (pfx.length + 1 + sfx.length) finalPost = treeRoot P d (pfx ++ leafNew :: sfx) := by
  have he := pending_take_pair_exact P d pfx leafNew sfx h
  exact ⟨he.2.1, he.1⟩

/-! ## 4. `FlowInsertTerms` Binding & Negative `#tooth` Controls -/

theorem flowInsertTerms_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {t1 t2 : FlowInsertTerms}
    (h1 : ChainIn H Q Dg.zero [⟨tagPool5FlowInsert, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
      t1.key, t1.venue, t1.pool5Desc, t1.wideDesc])
    (h2 : ChainIn H Q Dg.zero [⟨tagPool5FlowInsert, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
      t2.key, t2.venue, t2.pool5Desc, t2.wideDesc])
    (heq : t1.commit H = t2.commit H) : t1 = t2 := by
  have hc := chain_eq nb h1 h2 heq
  simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at hc
  cases t1; cases t2
  simp only [FlowInsertTerms.mk.injEq]
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

#tooth tooth_flow_insert_terms_venue_bound :
    ∀ {H : Comp} {Q : Asked} {t1 t2 : FlowInsertTerms}, ¬ Book.Broken H Q → t1.venue ≠ t2.venue →
      ChainIn H Q Dg.zero [⟨tagPool5FlowInsert, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
        t1.key, t1.venue, t1.pool5Desc, t1.wideDesc] →
      ChainIn H Q Dg.zero [⟨tagPool5FlowInsert, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
        t2.key, t2.venue, t2.pool5Desc, t2.wideDesc] →
      t1.commit H ≠ t2.commit H := by
  intro H Q t1 t2 nb hne h1 h2 heq
  exact hne (congrArg FlowInsertTerms.venue (flowInsertTerms_inj nb h1 h2 heq))

#tooth tooth_flow_insert_terms_desc_bound :
    ∀ {H : Comp} {Q : Asked} {t1 t2 : FlowInsertTerms}, ¬ Book.Broken H Q → t1.pool5Desc ≠ t2.pool5Desc →
      ChainIn H Q Dg.zero [⟨tagPool5FlowInsert, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
        t1.key, t1.venue, t1.pool5Desc, t1.wideDesc] →
      ChainIn H Q Dg.zero [⟨tagPool5FlowInsert, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
        t2.key, t2.venue, t2.pool5Desc, t2.wideDesc] →
      t1.commit H ≠ t2.commit H := by
  intro H Q t1 t2 nb hne h1 h2 heq
  exact hne (congrArg FlowInsertTerms.pool5Desc (flowInsertTerms_inj nb h1 h2 heq))

/-- Duplicate escrow key insertion is refused by `ltBytes32_irrefl` (preserving `Nodup`). -/
#tooth tooth_flow_insert_duplicate_key_refused :
    ∀ (cm : Dg), ltBytes32 cm cm = false := ltBytes32_irrefl

private theorem spRegionC_id' (rid : Nat) (nm : String) (c nc : Nat) (p : SP Nat) :
    (SP.regionC rid nm c nc p).regionId = rid := by
  unfold SP.regionC; dsimp only; split <;> rfl

private theorem spRegionC_cost' (rid : Nat) (nm : String) (c nc : Nat) (p : SP Nat) :
    (SP.regionC rid nm c nc p).cost = c := by
  unfold SP.regionC; dsimp only; split <;> rfl

private theorem spRegion_id' (rid : Nat) (nm : String) (c : Nat) (p : SP Nat) :
    (SP.region rid nm c p).regionId = rid := spRegionC_id' rid nm c 0 p

private theorem spRegion_cost' (rid : Nat) (nm : String) (c : Nat) (p : SP Nat) :
    (SP.region rid nm c p).cost = c := spRegionC_cost' rid nm c 0 p

private theorem semRegionC_id' {α : SemDsl.SemTy} (rid : Nat) (nm : String) (c nc : Nat)
    (p : SemDsl.SemM (SemDsl.W α)) : (SemDsl.SemM.regionC rid nm c nc p).regionId = rid :=
  spRegionC_id' rid nm c nc (SemDsl.SemM.toSP p)

private theorem semRegionC_cost' {α : SemDsl.SemTy} (rid : Nat) (nm : String) (c nc : Nat)
    (p : SemDsl.SemM (SemDsl.W α)) : (SemDsl.SemM.regionC rid nm c nc p).cost = c :=
  spRegionC_cost' rid nm c nc (SemDsl.SemM.toSP p)

/-- Kernel-checked structural well-formedness of the 14-region `Pool5FlowInsert` `SemBook`. -/
#tooth tooth_flow_insert_book_wf :
    checkBookCosts insertBook = true ∧
    checkUniqueRegionIds insertBook = true ∧
    insertBook.srcs.length = 14 ∧
    insertBook.srcs.any (fun src => src.regionId == Pool5FlowCollect.entryId) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [insertBook, TransparentMachine.machineBook,
      TransparentMachine.entrySrc, TransparentMachine.entrySrcOf,
      TransparentMachine.digestSrc, TransparentMachine.digestSrcOf,
      TransparentMachine.replaySrc, TransparentMachine.treesSrc,
      TransparentMachine.segsSrc, TransparentMachine.loadsSrc,
      TransparentMachine.gatesSrc, TransparentMachine.wordsSrc,
      TransparentMachine.columnsSrc, TransparentMachine.columnsSrcOf,
      checkBookCosts, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      spRegion_cost', spRegionC_cost', semRegionC_cost']
    decide
  · simp only [insertBook, TransparentMachine.machineBook,
      TransparentMachine.entrySrc, TransparentMachine.entrySrcOf,
      TransparentMachine.digestSrc, TransparentMachine.digestSrcOf,
      TransparentMachine.replaySrc, TransparentMachine.treesSrc,
      TransparentMachine.segsSrc, TransparentMachine.loadsSrc,
      TransparentMachine.gatesSrc, TransparentMachine.wordsSrc,
      TransparentMachine.columnsSrc, TransparentMachine.columnsSrcOf,
      checkUniqueRegionIds, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      List.map_append, List.map_cons, List.map_nil,
      spRegion_id', spRegionC_id', semRegionC_id',
      TransparentMachine.digestId, TransparentMachine.replayId, TransparentMachine.treesId,
      TransparentMachine.segsId, TransparentMachine.loadsId, TransparentMachine.gatesId,
      TransparentMachine.wordsId, TransparentMachine.columnsId,
      Pool5FlowCollect.entryId, pendingSuffixId, pendingPushId, pendingFinalizeId, nfPathId]
    decide
  · simp only [insertBook, TransparentMachine.machineBook, List.length_append, List.length_cons, List.length_nil]
  · change (TransparentMachine.machineBook.srcs ++
        [SemDsl.SemM.regionC Pool5FlowCollect.entryId "flow_insert_entry" 1 8 insertEntryProg,
         SemDsl.SemM.regionC pendingSuffixId "flow_insert_suffix" 1 3 pendingSuffixProg,
         SemDsl.SemM.regionC pendingPushId "flow_insert_push" 1 10 pendingPushProg,
         SemDsl.SemM.regionC pendingFinalizeId "flow_insert_finalize" 1 15 pendingFinalizeProg,
         SemDsl.SemM.regionC nfPathId "flow_insert_nf_path" 1 22 nfPathProg]).any
        (fun src => src.regionId == Pool5FlowCollect.entryId) = true
    rw [List.any_append, List.any_cons, semRegionC_id', beq_self_eq_true, Bool.true_or, Bool.or_true]

#assert_std_axioms bswap64_involutive bswap64_inj ltBytes32_irrefl ltBytes32_asymm ltBytes32_trans
  strictlySorted_nodup sorted_insert_preserves_sorted_and_nodup pending_insert_pair_exact
  flowInsertTerms_inj tooth_flow_insert_terms_venue_bound tooth_flow_insert_terms_desc_bound
  tooth_flow_insert_duplicate_key_refused tooth_flow_insert_book_wf

end PanZk.Zkvm.SolanaSquared.Pool5FlowInsert
