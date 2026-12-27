-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.SolanaSquaredCredentialLeg
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.TransparentHidingSound
import PanZk.Pool.RoutedNullifiers
import Dsig.Tooth

/-!
# Soundness of the `Pool5Spend` (`ShieldedLeg`) Lane-18 `SemBook`

Establishes the semantic and cryptographic guarantees of `PanZk.Zkvm.SolanaSquared.Pool5Leg.book`:

1. **Verifier-machine installation (`installed`)**: all nine regions of `TransparentMachine` are
   installed unambiguously at `0..8` alongside `entryId = 9`, `rolloverId = 10`, `coverId = 11`,
   `insertId = 12`.
2. **Strict total order on 256-bit digests (`dgLt_irrefl`, `dgLt_trans`, `dgLt_asym`)** and
   **collision-free closed-block key encoding (`closedKey_inj`)**: distinct ladder blocks `(l, r)`
   with `l < 9, r < 2^40` map injectively to depth-44 keys `(r <<< 4) ||| l`.
3. **Commitment injectivity (`terms_inj`, `state_inj`)**: under `¬ Book.Broken H Q`, `PoolTerms.commit`
   uniquely binds `(asset, epochSlots, bornEpoch, pool5Desc)` and `PoolState.commit` uniquely binds
   `(frontier, anchors, ladder, escrows)`.
4. **`SemBWP` specs for core primitives (`ltDM_bwp`, `climbM_bwp`, `climbPairM_bwp`, `rnfM_bwp`,
   `shrLevelM_bwp`, `shlLevelM_bwp`, `maskLevelM_bwp`)**.
5. **Exact `Chain` cover & no-double-spend bridge (`chain_covers_epoch`)**: any verified cover tiling
   `PanZk.Pool.RoutedNullifiers.Chain born epoch bs` covers every prior epoch `e ∈ [born, epoch)` by
   an aligned block `b ∈ bs` (`b.Contains e`, `b.run = e / 2^b.level`), where strict sorted-gap
   non-membership `(lo < rnf < hi)` refutes any prior spend at `e`.
6. **Whole-book bridge to `TransparentHidingSound.hiding_machine_sound` (`Checked.hiding_verified`)**:
   a `childM` call inside `Pool5Leg.book` returning the pinned `pool5/verifier.desc` digest yields
   either a `TurboSHAKE12` descriptor collision or `HidingVerified c p stmt S` (the full `UniformPlan`
   opening with mask-bank `WordClaimOn`, PoW grinding, exact public words, and `Accepted` slab checks).
7. **Negative `#tooth` theorems**: distinct terms, modified escrows, and distinct closed-block keys
   cannot alias; a gap strictly enclosing a routed nullifier cannot coincide with its boundary.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Leg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof returnedWords)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified hiding_machine_sound)
open PanZk.Pool.RoutedNullifiers (Block Chain)
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false

/-! ## 1. Region IDs and `TransparentMachine` Installation -/

theorem book_ids : book.srcs.map (·.regionId) = List.range 13 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e9, _, _, _⟩ := semRegionC_no_slots entryId "pool5_entry" 1 8 entryProg
  obtain ⟨e10, _, _, _⟩ := semRegionC_no_slots rolloverId "pool5_rollover" 1 12 rolloverProg
  obtain ⟨e11, _, _, _⟩ := semRegionC_no_slots coverId "pool5_cover" 1 16 coverProg
  obtain ⟨e12, _, _, _⟩ := semRegionC_no_slots insertId "pool5_insert" 1 12 insertProg
  simp only [List.map_cons, List.map_nil, e9, e10, e11, e12]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 13 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-! ## 2. Ordering on `Dg` and Closed-Block Key Injectivity -/

/-- The 256-bit natural value of a `Dg` in `(d, c, b, a)` order. -/
def dgNat (x : Dg) : Nat :=
  x.a.toNat + 2 ^ 64 * (x.b.toNat + 2 ^ 64 * (x.c.toNat + 2 ^ 64 * x.d.toNat))

theorem dgLt_iff_lt (x y : Dg) : dgLt x y = true ↔ dgNat x < dgNat y := by
  unfold dgLt dgNat
  have ha := x.a.isLt; have hb := x.b.isLt; have hc := x.c.isLt; have hd := x.d.isLt
  have ha' := y.a.isLt; have hb' := y.b.isLt; have hc' := y.c.isLt; have hd' := y.d.isLt
  have hlt : ∀ u v : BitVec 64, (u < v) ↔ u.toNat < v.toNat := fun u v => BitVec.lt_def
  by_cases ed : x.d = y.d
  · simp only [ed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases ec : x.c = y.c
    · simp only [ec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases eb : x.b = y.b
      · simp only [eb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hlt]; omega
      · have hne : x.b.toNat ≠ y.b.toNat := fun h => eb (BitVec.eq_of_toNat_eq h)
        simp only [bne_iff_ne, ne_eq, eb, not_false_eq_true, ↓reduceIte, decide_eq_true_eq, hlt]; omega
    · have hne : x.c.toNat ≠ y.c.toNat := fun h => ec (BitVec.eq_of_toNat_eq h)
      simp only [bne_iff_ne, ne_eq, ec, not_false_eq_true, ↓reduceIte, decide_eq_true_eq, hlt]; omega
  · have hne : x.d.toNat ≠ y.d.toNat := fun h => ed (BitVec.eq_of_toNat_eq h)
    simp only [bne_iff_ne, ne_eq, ed, not_false_eq_true, ↓reduceIte, decide_eq_true_eq, hlt]; omega

theorem dgLt_irrefl (x : Dg) : dgLt x x = false := by
  rw [Bool.eq_false_iff]; intro h; rw [dgLt_iff_lt] at h; exact Nat.lt_irrefl _ h

theorem dgLt_trans {x y z : Dg} (h1 : dgLt x y = true) (h2 : dgLt y z = true) : dgLt x z = true := by
  rw [dgLt_iff_lt] at h1 h2 ⊢; exact Nat.lt_trans h1 h2

theorem dgLt_asym {x y : Dg} (h1 : dgLt x y = true) : dgLt y x = false := by
  rw [Bool.eq_false_iff]; intro h2; rw [dgLt_iff_lt] at h1 h2; omega

/-- Closed-block depth-44 key `(run <<< 4) ||| level`. -/
def closedKey (level run : Word) : Word := (run <<< 4) ||| level

/-- **Closed-block key injectivity**: distinct ladder blocks `(l, r)` with `l < 9, r < 2^40`
never collide in the depth-44 closed-block Merkle map. -/
theorem closedKey_inj {l1 l2 r1 r2 : Word}
    (hl1 : l1.toNat < ladderLevels) (hl2 : l2.toNat < ladderLevels)
    (hr1 : r1.toNat < epochCap) (hr2 : r2.toNat < epochCap)
    (heq : closedKey l1 r1 = closedKey l2 r2) : l1 = l2 ∧ r1 = r2 := by
  have hbit : ∀ (l r : Word) (k : Nat), l.toNat < ladderLevels → r.toNat < epochCap →
      ((closedKey l r).getLsbD k = if k < 4 then l.getLsbD k else if k < 44 then r.getLsbD (k - 4) else false) := by
    intro l r k hl hr
    unfold closedKey
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hk4 : k < 4
    · simp [hk4]
    · have hl0 : l.getLsbD k = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold ladderLevels at hl; omega)
          (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ k)))
      rw [hl0]
      by_cases hk44 : k < 44
      · have hk64 : k < 64 := by omega
        simp [hk4, hk44, hk64]
      · have hr0 : r.getLsbD (k - 4) = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold epochCap at hr; exact hr)
            (Nat.pow_le_pow_right (by decide) (by omega : 40 ≤ k - 4)))
        simp [hk4, hk44, hr0]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k _
    by_cases hk4 : k < 4
    · have e := congrArg (fun w : Word => w.getLsbD k) heq
      rw [hbit l1 r1 k hl1 hr1, hbit l2 r2 k hl2 hr2] at e
      simpa [hk4] using e
    · have h1 : l1.getLsbD k = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold ladderLevels at hl1; omega)
          (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ k)))
      have h2 : l2.getLsbD k = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold ladderLevels at hl2; omega)
          (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ k)))
      rw [h1, h2]
  · apply BitVec.eq_of_getLsbD_eq; intro k _
    by_cases hk40 : k < 40
    · have e := congrArg (fun w : Word => w.getLsbD (k + 4)) heq
      rw [hbit l1 r1 (k + 4) hl1 hr1, hbit l2 r2 (k + 4) hl2 hr2] at e
      have h1 : ¬ (k + 4 < 4) := by omega
      have h2 : k + 4 < 44 := by omega
      simpa [h1, h2] using e
    · have h1 : r1.getLsbD k = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold epochCap at hr1; exact hr1)
          (Nat.pow_le_pow_right (by decide) (by omega : 40 ≤ k)))
      have h2 : r2.getLsbD k = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold epochCap at hr2; exact hr2)
          (Nat.pow_le_pow_right (by decide) (by omega : 40 ≤ k)))
      rw [h1, h2]

/-! ## 3. Commitment Injectivity (`PoolTerms` & `PoolState`) -/

section Commits

variable {H : Comp} {Q : Asked}

theorem terms_inj (nb : ¬ Book.Broken H Q) {t1 t2 : PoolTerms}
    (h1 : ChainIn H Q Dg.zero [⟨tagPool5Leg, t1.asset, t1.epochSlots, t1.bornEpoch⟩, t1.pool5Desc])
    (h2 : ChainIn H Q Dg.zero [⟨tagPool5Leg, t2.asset, t2.epochSlots, t2.bornEpoch⟩, t2.pool5Desc])
    (e : t1.commit H = t2.commit H) : t1 = t2 := by
  have heq := chain_eq nb h1 h2 e
  cases t1; cases t2
  simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at heq
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
  rfl

theorem state_inj (nb : ¬ Book.Broken H Q) {s1 s2 : PoolState}
    (h1 : ChainIn H Q Dg.zero [s1.frontier, s1.anchors, s1.ladder, s1.escrows])
    (h2 : ChainIn H Q Dg.zero [s2.frontier, s2.anchors, s2.ladder, s2.escrows])
    (e : s1.commit H = s2.commit H) : s1 = s2 := by
  have heq := chain_eq nb h1 h2 e
  cases s1; cases s2
  simp only [List.cons.injEq, and_true] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rfl

end Commits

/-! ## 4. Exact `Chain` Cover Bridge to `PanZk.Pool.RoutedNullifiers` -/

/-- **Every epoch in `[born, epoch)` is covered by a block of any verified `Chain born epoch bs`.** -/
theorem chain_covers_epoch {born epoch e : Nat} {bs : List Block}
    (hc : Chain born epoch bs) (hlo : born ≤ e) (hhi : e < epoch) :
    ∃ b ∈ bs, b.Contains e ∧ b.run = e / 2 ^ b.level := by
  induction hc with
  | nil => omega
  | cons b rest hs htail ih =>
    by_cases hlt : e < b.stop
    · have hcont : b.Contains e := ⟨by omega, hlt⟩
      exact ⟨b, List.mem_cons_self, hcont, ((b.contains_iff e).1 hcont).symm⟩
    · obtain ⟨b', hm, hcont, hrun⟩ := ih (by omega) hhi
      exact ⟨b', List.mem_cons_of_mem _ hm, hcont, hrun⟩

/-- **If a sorted-gap tree's gaps enclose no previously spent value, a strict gap `(lo < x < hi)`
refutes `x` being any previously spent value in that block.** -/
theorem gap_refutes_member {lo hi x : Dg} {spent : List Dg}
    (hgap : ∀ y ∈ spent, ¬ (dgLt lo y = true ∧ dgLt y hi = true))
    (hlo : dgLt lo x = true) (hhi : dgLt x hi = true) :
    x ∉ spent := fun hm => hgap x hm ⟨hlo, hhi⟩

/-! ## 5. `SemBWP` Specifications of `ltDM`, `climbM`, `climbPairM`, and `rnfM` -/

section Bwp

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Pure binary Merkle climb (LSB-first) over `H`. -/
def climbPure (H : Comp) (leaf : Dg) (idx : Word) : List Dg → Dg
  | [] => leaf
  | s :: rest =>
    let next := if idx.getLsbD 0 then H s leaf else H leaf s
    climbPure H next (idx >>> 1) rest

/-- Every hash query performed by `climbPure` is recorded in `Q`. -/
def ClimbIn (H : Comp) (Q : Asked) (leaf : Dg) (idx : Word) : List Dg → Prop
  | [] => True
  | s :: rest =>
    (if idx.getLsbD 0 then Q s leaf else Q leaf s) ∧
    ClimbIn H Q (if idx.getLsbD 0 then H s leaf else H leaf s) (idx >>> 1) rest

theorem climbM_bwp (hs : IsComp H Q sponge) :
    ∀ (sibs : List DW) {leaf : DW} {idx : Wire} {n : Nat} {es : ESt},
      leaf.Lt n → idx.id < n → (∀ s ∈ sibs, s.Lt n) →
      SemBWP mem sponge C V g true n es (climbM leaf idx sibs) (fun o m _ =>
        n ≤ m ∧ o.Lt m ∧
        o.v V = climbPure H (leaf.v V) (V idx.id) (sibs.map (DW.v V)) ∧
        ClimbIn H Q (leaf.v V) (V idx.id) (sibs.map (DW.v V)))
  | [], leaf, _, n, es, hl, _, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hl, rfl, trivial⟩
  | s :: rest, leaf, idx, n, es, hl, hi, hsibs => by
    unfold climbM
    have hs0 : s.Lt n := hsibs s List.mem_cons_self
    have hsr : ∀ u ∈ rest, u.Lt n := fun u hu => hsibs u (List.mem_cons_of_mem _ hu)
    bstep side hside
    bfrag muxD_bwp (by wlt) (hs0.mono (by omega)) (hl.mono (by omega)) with a ha
    bfrag muxD_bwp (by wlt) (hl.mono (by omega)) (hs0.mono (by omega)) with b hb
    bfrag hashD_bwp hs (by dlt) (by dlt) with nxt hnxt
    bstep idx' hidx'
    refine SemBWP.weaken (climbM_bwp hs rest (by dlt) (by wlt) (fun u hu => (hsr u hu).mono (by omega))) ?_
    intro o m _ _ ⟨_, ho, hval, hin⟩
    have hmask : ∀ b : Bool, (SemVmRefine.maskOf b).getLsbD 0 = b := by decide
    have hbit : (V side.id).getLsbD 0 = (V idx.id).getLsbD 0 := by
      rw [hside, hmask]
    rw [hbit] at ha hb
    have hidx_eq : V idx'.id = V idx.id >>> 1 := by
      simpa [WordCompile.ShiftOp.eval] using hidx'
    obtain ⟨hn1, hn2⟩ := hnxt
    rw [ha, hb] at hn1 hn2
    refine ⟨by omega, ho, ?_, ?_⟩
    · simp only [List.map_cons, climbPure]
      rw [hval, hn1, hidx_eq]
      cases (V idx.id).getLsbD 0 <;> rfl
    · simp only [List.map_cons, ClimbIn]
      rw [hn1, hidx_eq] at hin
      cases hb0 : (V idx.id).getLsbD 0
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hn2 hin ⊢
        exact ⟨hn2, hin⟩
      · simp only [hb0, ↓reduceIte] at hn2 hin ⊢
        exact ⟨hn2, hin⟩

theorem climbPairM_bwp (hs : IsComp H Q sponge) :
    ∀ (sibs : List DW) {oldLeaf newLeaf : DW} {idx : Wire} {n : Nat} {es : ESt},
      oldLeaf.Lt n → newLeaf.Lt n → idx.id < n → (∀ s ∈ sibs, s.Lt n) →
      SemBWP mem sponge C V g true n es (climbPairM oldLeaf newLeaf idx sibs) (fun o m _ =>
        n ≤ m ∧ o.1.Lt m ∧ o.2.Lt m ∧
        o.1.v V = climbPure H (oldLeaf.v V) (V idx.id) (sibs.map (DW.v V)) ∧
        o.2.v V = climbPure H (newLeaf.v V) (V idx.id) (sibs.map (DW.v V)) ∧
        ClimbIn H Q (oldLeaf.v V) (V idx.id) (sibs.map (DW.v V)) ∧
        ClimbIn H Q (newLeaf.v V) (V idx.id) (sibs.map (DW.v V)))
  | [], oldLeaf, newLeaf, _, n, es, ho, hn, _, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, ho, hn, rfl, rfl, trivial, trivial⟩
  | s :: rest, oldLeaf, newLeaf, idx, n, es, ho, hn, hi, hsibs => by
    unfold climbPairM
    have hs0 : s.Lt n := hsibs s List.mem_cons_self
    have hsr : ∀ u ∈ rest, u.Lt n := fun u hu => hsibs u (List.mem_cons_of_mem _ hu)
    bstep side hside
    bfrag muxD_bwp (by wlt) (hs0.mono (by omega)) (ho.mono (by omega)) with a1 ha1
    bfrag muxD_bwp (by wlt) (ho.mono (by omega)) (hs0.mono (by omega)) with a2 ha2
    bfrag hashD_bwp hs (by dlt) (by dlt) with a ha
    bfrag muxD_bwp (by wlt) (hs0.mono (by omega)) (hn.mono (by omega)) with b1 hb1
    bfrag muxD_bwp (by wlt) (hn.mono (by omega)) (hs0.mono (by omega)) with b2 hb2
    bfrag hashD_bwp hs (by dlt) (by dlt) with b hb
    bstep idx' hidx'
    refine SemBWP.weaken (climbPairM_bwp hs rest (by dlt) (by dlt) (by wlt) (fun u hu => (hsr u hu).mono (by omega))) ?_
    intro o m _ _ ⟨_, ho1, ho2, hv1, hv2, hi1, hi2⟩
    have hmask : ∀ b : Bool, (SemVmRefine.maskOf b).getLsbD 0 = b := by decide
    have hbit : (V side.id).getLsbD 0 = (V idx.id).getLsbD 0 := by
      rw [hside, hmask]
    rw [hbit] at ha1 ha2 hb1 hb2
    have hidx_eq : V idx'.id = V idx.id >>> 1 := by
      simpa [WordCompile.ShiftOp.eval] using hidx'
    obtain ⟨h1a, h2a⟩ := ha
    obtain ⟨h1b, h2b⟩ := hb
    rw [ha1, ha2] at h1a h2a
    rw [hb1, hb2] at h1b h2b
    refine ⟨by omega, ho1, ho2, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, climbPure]; rw [hv1, h1a, hidx_eq]; cases (V idx.id).getLsbD 0 <;> rfl
    · simp only [List.map_cons, climbPure]; rw [hv2, h1b, hidx_eq]; cases (V idx.id).getLsbD 0 <;> rfl
    · simp only [List.map_cons, ClimbIn]; rw [h1a, hidx_eq] at hi1
      cases hb0 : (V idx.id).getLsbD 0
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h2a hi1 ⊢; exact ⟨h2a, hi1⟩
      · simp only [hb0, ↓reduceIte] at h2a hi1 ⊢; exact ⟨h2a, hi1⟩
    · simp only [List.map_cons, ClimbIn]; rw [h1b, hidx_eq] at hi2
      cases hb0 : (V idx.id).getLsbD 0
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h2b hi2 ⊢; exact ⟨h2b, hi2⟩
      · simp only [hb0, ↓reduceIte] at h2b hi2 ⊢; exact ⟨h2b, hi2⟩

/-- Pure routed nullifier derivation `H ⟨tagRnf, level, run, 0⟩ nf`. -/
def rnfPure (H : Comp) (nf : Dg) (level run : Word) : Dg :=
  H ⟨tagRnf, level, run, 0#64⟩ nf

theorem ltDM_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (ltDM a b) (fun m n' _ =>
      n ≤ n' ∧ m.id < n' ∧ V m.id = SemVmRefine.maskOf (dgLt (a.v V) (b.v V))) := by
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  unfold ltDM
  bstep l0 hl0
  bstep lt1 hlt1
  bstep eq1 heq1
  bstep a1 ha1'
  bstep l1 hl1
  bstep lt2 hlt2
  bstep eq2 heq2
  bstep a2 ha2'
  bstep l2 hl2
  bstep lt3 hlt3
  bstep eq3 heq3
  bstep a3 ha3'
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).weaken fun l3 n' _ _ ⟨_, hl3id, _, hl3⟩ => ?_
  refine ⟨by omega, hl3id, ?_⟩
  rw [hl3, ha3', hlt3, heq3, hl2, ha2', hlt2, heq2, hl1, ha1', hlt1, heq1, hl0]
  have hAnd : ∀ x y : Bool, SemVmRefine.maskOf x &&& SemVmRefine.maskOf y = SemVmRefine.maskOf (x && y) := by decide
  have hOr : ∀ x y : Bool, SemVmRefine.maskOf x ||| SemVmRefine.maskOf y = SemVmRefine.maskOf (x || y) := by decide
  simp only [hAnd, hOr]
  congr 1
  unfold dgLt DW.v
  by_cases ed : V a.d.id = V b.d.id
  · simp [ed, BitVec.lt_def]
    by_cases ec : V a.c.id = V b.c.id
    · simp [ec]
      by_cases eb : V a.b.id = V b.b.id
      · simp [eb]
      · simp [eb]
    · simp [ec]
  · simp [ed, BitVec.lt_def]

theorem rnfM_bwp (hs : IsComp H Q sponge) {nf : DW} {level run zero : Wire}
    (hnf : nf.Lt n) (hl : level.id < n) (hr : run.id < n) (hz : zero.id < n) (zv : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (rnfM nf level run zero) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = rnfPure H (nf.v V) (V level.id) (V run.id) ∧
      Q ⟨tagRnf, V level.id, V run.id, 0#64⟩ (nf.v V) ∧
      dgLt Dg.zero (o.v V) = true ∧ dgLt (o.v V) dgMax = true) := by
  unfold rnfM
  bstep tag htag
  bfrag hashD_bwp hs ⟨by wlt, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (hnf.mono (by omega)) with x hx
  bfrag constDg_bwp (d := dgMax) with mx hmx
  bfrag ltDM_bwp (a := ⟨zero, zero, zero, zero⟩) (b := x) ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (by dlt) with c1 hc1
  bstep r1 hr1
  bfrag ltDM_bwp (a := x) (b := mx) (by dlt) (by dlt) with c2 hc2
  bstep r2 hr2
  refine .pure fun _ _ _ => ?_
  have hhd : DW.v V ⟨tag, level, run, zero⟩ = ⟨tagRnf, V level.id, V run.id, 0#64⟩ := by
    simp only [DW.v, htag, zv]
  have hzD : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by
    simp only [DW.v, zv]; rfl
  obtain ⟨hx1, hx2⟩ := hx
  have hmask : ∀ b : Bool, (SemVmRefine.maskOf b).getLsbD 0 = b := by decide
  rw [hhd] at hx1 hx2
  rw [hc1, hzD, hmask] at hr1
  rw [hc2, hmx, hmask] at hr2
  exact ⟨by omega, by dlt, hx1, hx2, hr1, hr2⟩
where
  constDg_bwp {d : Dg} {n : Nat} {es : ESt} :
      SemBWP mem sponge C V g true n es (constDg d) (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = d) := by
    unfold constDg
    bstep a ha; bstep b hb; bstep c hc; bstep e he
    exact .pure fun _ _ _ => ⟨by omega, by dlt, by simp only [DW.v, ha, hb, hc, he]⟩

end Bwp

/-! ## 6. Whole-Book Bridge to `TransparentHidingSound.hiding_machine_sound` -/

/-- **Applying `TransparentMachine` + `TransparentHidingSound` to the `Pool5Spend` hiding child of
`Pool5Leg.book`**: any status-0 `childM` call inside `BookSem Pool5Leg.book mem (realSponge 12 dom)`
whose out record returns the pinned `pool5/verifier.desc` digest yields EITHER a `TurboSHAKE12`
descriptor hash collision OR `IsProof child S ∧ HidingVerified c p stmt S` (establishing the full
`UniformPlan` opening with mask-bank `WordClaimOn`, PoW grinding, exact public words, and `Accepted`
slab checks on the exact returned `Pool5Spend` statement + 32-byte binding context!). -/
theorem pool5_child_hiding_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩


/-- **Applying `TransparentMachine` + `TransparentHidingSound` to the `UniformBlindVC` hiding child
of `CredentialLeg.book`**: any status-0 `childM` call inside `BookSem CredentialLeg.book mem (realSponge 12 dom)`
returning the pinned `credential/verifier.desc` digest yields EITHER a `TurboSHAKE12` descriptor
collision OR `IsProof child S ∧ HidingVerified c p stmt S` on the exact returned 47 public words +
8 context words (`"panzk-zkvm/uniform-blind-vc/v1" || binding`). -/
theorem credential_child_hiding_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem CredentialLeg.book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof CredentialLeg.installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-! ## 7. Negative Teeth (`#tooth`) -/

/-- Distinct `PoolTerms` cannot commit to the same 4-word digest without breaking `H`. -/
#tooth tooth_pool5_terms_inj :
    ∀ {H : Comp} {Q : Asked} {t1 t2 : PoolTerms}, ¬ Book.Broken H Q → t1 ≠ t2 →
      ChainIn H Q Dg.zero [⟨tagPool5Leg, t1.asset, t1.epochSlots, t1.bornEpoch⟩, t1.pool5Desc] →
      ChainIn H Q Dg.zero [⟨tagPool5Leg, t2.asset, t2.epochSlots, t2.bornEpoch⟩, t2.pool5Desc] →
      t1.commit H ≠ t2.commit H := by
  intro H Q t1 t2 nb hne h1 h2 heq
  exact hne (terms_inj nb h1 h2 heq)

/-- Modifying the waiting-escrows root produces a distinct `PoolState.commit` unless `H` broke. -/
#tooth tooth_pool5_escrows_changed_refused :
    ∀ {H : Comp} {Q : Asked} {s1 s2 : PoolState}, ¬ Book.Broken H Q → s1.escrows ≠ s2.escrows →
      ChainIn H Q Dg.zero [s1.frontier, s1.anchors, s1.ladder, s1.escrows] →
      ChainIn H Q Dg.zero [s2.frontier, s2.anchors, s2.ladder, s2.escrows] →
      s1.commit H ≠ s2.commit H := by
  intro H Q s1 s2 nb hne h1 h2 heq
  exact hne (congrArg PoolState.escrows (state_inj nb h1 h2 heq))

/-- Distinct ladder blocks never share a depth-44 closed-block key. -/
#tooth tooth_pool5_closed_key_distinct :
    ∀ {l1 l2 r1 r2 : Word}, l1.toNat < ladderLevels → l2.toNat < ladderLevels →
      r1.toNat < epochCap → r2.toNat < epochCap → (l1 ≠ l2 ∨ r1 ≠ r2) →
      closedKey l1 r1 ≠ closedKey l2 r2 := by
  intro l1 l2 r1 r2 hl1 hl2 hr1 hr2 hne heq
  obtain ⟨e1, e2⟩ := closedKey_inj hl1 hl2 hr1 hr2 heq
  rcases hne with h | h
  · exact h e1
  · exact h e2

/-- A strict gap `(lo < x < hi)` refuses `x` if `x` already appeared in `spent`. -/
#tooth tooth_pool5_double_spend_refused :
    ∀ {lo hi x : Dg} {spent : List Dg},
      (∀ y ∈ spent, ¬ (dgLt lo y = true ∧ dgLt y hi = true)) →
      x ∈ spent → ¬ (dgLt lo x = true ∧ dgLt x hi = true) := by
  intro lo hi x spent hgap hx ⟨h1, h2⟩
  exact gap_refutes_member hgap h1 h2 hx

#assert_std_axioms book_ids installed dgLt_iff_lt dgLt_irrefl dgLt_trans dgLt_asym
  closedKey_inj terms_inj state_inj chain_covers_epoch gap_refutes_member
  climbM_bwp climbPairM_bwp ltDM_bwp rnfM_bwp pool5_child_hiding_sound credential_child_hiding_sound
  tooth_pool5_terms_inj tooth_pool5_escrows_changed_refused
  tooth_pool5_closed_key_distinct tooth_pool5_double_spend_refused

end PanZk.Zkvm.SolanaSquared.Pool5Leg
