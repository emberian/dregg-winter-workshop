import Dsig.Digest50
import Dsig.Tooth
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.Authmesh
import PanZk.Bushel.Modality
import PanZk.Bushel.Meta

/-! # `PanZk.Bushel.UmemPcm` — Iris-Style Semantic PCM over `PrefixUmem` and Modal BI Logic

Semantic Partial Commutative Monoid (PCM / discrete Camera) model of prefix-radix spatial `Umem`
state (`UmemTree`), avoiding a giant syntactic type-system AST so that every typing rule, framing
law, persistent sensory projection, epistemic `Says` combination rule, and spatial upgrade exit
guarantee is proved directly as a semantic lemma over the model — exposing exact side-conditions
immediately in Lean's kernel.

## Contents

1. **The `UmemTree` Partial Commutative Monoid (`pcmOp`, `pcmLe`):**
   - `blindSibling h` composes with any subtree `t` whose `t.root H = h` to yield `some t`
     (knowledge refinement / frame combination);
   - `leaf (.roShoutPage lw c)` (and `empty`) is **duplicable** (`op x x = some x`);
   - `leaf (.rwTwistPage lw c)` (and `saltedSparseMap`, `confluentJoin`, `sealedRegion`) is
     **strictly exclusive** (`op x x = none`, while `op x (blindSibling (leafHash x)) = some x`);
   - `branch l1 r1` and `branch l2 r2` compose componentwise.
   - Fully mechanized: `pcmOp_comm`, `pcmOp_assoc`, `pcmOp_root_preserved`, and antisymmetry
     of the extension order `pcmLe` (`pcmLe_refl`, `pcmLe_trans`, `pcmLe_antisymm`).

2. **Iris Persistent Core (`pcmCore` = `!` Comonad = KeyKOS Transitive `Sensory`):**
   - Keeps `roShoutPage`, `blindSibling`, and `empty` verbatim while folding every exclusive /
     mutable leaf (`rwTwistPage`, `saltedSparseMap`, `confluentJoin`, `sealedRegion`) down to its
     `50 B` `blindSibling (H.leafHash s)`.
   - Proved: `pcmCore_idempotent`, `pcmCore_root_eq`, `pcmOp_core_self`, `pcmCore_mono`,
     `pcmCore_eq_self_iff_no_exclusive`, `persistent_has_no_exclusive_rw`,
     `persistent_has_no_exclusive_cap`, `persistent_refuses_all_rwTwist_steps`, and
     `pcmCore_preserves_roShout`.

3. **Semantic BI Logic (`UPred H`), Frame-Preserving Updates, and the Semantic Frame Rule:**
   - Upward-closed predicates `UPred H` with `sep` (`P * Q`), `wand` (`P -* Q`), `pers` (`!P` / `□P`),
     `atPrefix`, `ownsRwTwist`, `holdsRoShout`, plus all BI laws (`sep_comm`, `sep_assoc`,
     `sep_wand_adj`, `pers_elim`, `pers_idem`, `pers_dup`, `pers_and_sep`).
   - **Exposed Metatheoretic Discovery (`tooth_strict_fpu_forces_root_eq` &
     `tooth_unrestricted_frame_rule_refuted_by_root_pinning`):** Because `blindSibling h` embeds
     the Merkle root `h`, strict unmodified-frame `FramePreservingUpdate H a a'` implies
     `a'.root H = a.root H` (satisfied by witness blinding `blindAt_strict_fpu`, refuted by any
     root-changing mutation), and an unrestricted Frame Rule fails for root-pinning predicates.
   - **Exact Resolution (Two Bridges):**
     * **Merkle-Reanchored FPU (`ReanchoredFPU H pActive a a'`)** via `reanchorFrame`, proved for
       every exclusive leaf update (`exclusive_leaf_update_reanchored`,
       `applyRwTwistStep_reanchored_fpu`, `confluentJoin_update_reanchored_fpu`) and inducing the
       semantic Frame Rule (`htriple_frame_rule`) for all `FrameSafeAt H pActive R` predicates
       (automatically satisfied by every `SpatialOnly` predicate, closed under `sep`/`pers`/`and`/`or`).
     * **Hash-Erased Spatial View PCM (`UmemView`, `viewOp`, `eraseBlinds`):** erasing `blindSibling`
       digests to pure `.hole` turns `applyRwTwistStep` into a **literal unmodified-frame**
       `ViewFPU` (`applyRwTwistStep_view_strict_fpu`), with `eraseBlinds` a PCM homomorphism
       invariant under `reanchorFrame` (`eraseBlinds_reanchorFrame`).
     * **`#tooth tooth_roShout_mutation_not_frame_preserving`:** `roShoutPage` is mathematically
       immutable under both `pcmOp` and `viewOp`.

4. **`Says` Under `*`, Locus Coercion, and `PreservesFloorReserve`:**
   - Semantic `SaysAt H locus g P : UPred H` binding `g.root`, `g.holder`, `g.scope`, `locus.prefixScope`,
     budget slice `[g.offset, g.offset + g.cap)`, `g.expiryEra`, and third-party caveats.
   - **Exact Side-Condition Theorem (`says_sep_combine` & `says_sep_combine_common_era`):**
     `(SaysAt H locus g1 P) * (SaysAt H locus g2 Q) ⊢ SaysAt H locus (combineGrant g1 g2) (P * Q)`
     under same root, same holder, adjacent disjoint non-wrapping budget slices, and common live era,
     preserving parent attenuation (`combineGrant_attenuates_parent`) and exact unit conservation
     (`combineGrant_unitIn_exact`).
   - **`#tooth tooth_says_sep_overlapping_slice_unsound`:** constructs an inhabited `roShoutPage`
     state satisfying `(SaysAt g1 P) * (SaysAt g2 P)` for two `[0..50)` slices from a `50`-cap
     parent where naive combination overspends `100 > 50`, blocked by `SliceDisjoint`/`SlicesAdjacent`.
   - **`#tooth tooth_gapped_slice_hull_forges_units`** and locus-coercion laws
     (`says_locus_narrow`, `says_sep_common_ancestor`, `tooth_locus_coercion_across_disjoint_prefix_refused`).
   - **Closing the Empty-Floor-Vault Upgrade Attack (`spatial_upgrade_preserves_floor_exit_value`):**
     pairing `PrefixUmem.spatial_floor_exit_layout_free` with semantic
     `PreservesFloorReserve H pFloor reservePred` guarantees that in every reachable state of
     `S_new = S_floor * S_ext`, the genesis floor exit executes layout-free via a `50 B`
     `blindSibling` AND `sFloor` still satisfies `reservePred` so the exiting user recovers full
     protected value — paired with `#tooth tooth_spatial_upgrade_without_reserve_drains_exit_value`. -/

namespace PanZk.Bushel.UmemPcm

open Dsig
open PanZk.Bushel
open PanZk.Bushel.PrefixUmem

set_option autoImplicit false

/-! ## 1. The `UmemTree` Partial Commutative Monoid (`pcmOp`, `pcmLe`) -/

/-- Whether a `UmemLeaf` is persistently duplicable under `pcmOp`.
Only read-only `Shout` ROM pages (`roShoutPage`) may be shared across concurrent frames; every
mutable / exclusive region (`rwTwistPage`, `saltedSparseMap`, `confluentJoin`, `sealedRegion`)
is strictly linear (non-duplicable). -/
def isDuplicableLeaf : UmemLeaf → Bool
  | .roShoutPage _ _ => true
  | .rwTwistPage _ _ => false
  | .confluentJoin _ => false
  | .saltedSparseMap _ => false
  | .sealedRegion _ _ => false

/-- Partial Commutative Monoid composition `pcmOp H a b` on `UmemTree`:
- `blindSibling h` composes with any subtree `t` whose `t.root H = h` to yield `some t`;
- `empty` composes with `empty` to yield `some empty`;
- `leaf (.roShoutPage lw c)` is duplicable (`op x x = some x`);
- `leaf (.rwTwistPage lw c)` (and all other non-`roShoutPage` leaves) is strictly exclusive (`none`);
- `branch l1 r1` and `branch l2 r2` compose componentwise. -/
def pcmOp (H : UmemHash) : UmemTree → UmemTree → Option UmemTree
  | .blindSibling h, .blindSibling h2 => if h2 = h then some (.blindSibling h2) else none
  | .blindSibling h, .empty => if H.emptyHash = h then some .empty else none
  | .blindSibling h, .leaf s => if H.leafHash s = h then some (.leaf s) else none
  | .blindSibling h, .branch l r =>
    if H.branchHash (l.root H) (r.root H) = h then some (.branch l r) else none
  | .empty, .blindSibling h => if H.emptyHash = h then some .empty else none
  | .empty, .empty => some .empty
  | .empty, .leaf _ => none
  | .empty, .branch _ _ => none
  | .leaf s, .blindSibling h => if H.leafHash s = h then some (.leaf s) else none
  | .leaf _, .empty => none
  | .leaf s1, .leaf s2 =>
    if s1 = s2 ∧ isDuplicableLeaf s1 = true then some (.leaf s1) else none
  | .leaf _, .branch _ _ => none
  | .branch l r, .blindSibling h =>
    if H.branchHash (l.root H) (r.root H) = h then some (.branch l r) else none
  | .branch _ _, .empty => none
  | .branch _ _, .leaf _ => none
  | .branch l1 r1, .branch l2 r2 =>
    match pcmOp H l1 l2, pcmOp H r1 r2 with
    | some l, some r => some (.branch l r)
    | _, _ => none

/-- **PCM Law 1 (`pcmOp_root_preserved`):** whenever two partial trees compose, the composite
preserves the exact `Digest50` root of both inputs. -/
theorem pcmOp_root_preserved (H : UmemHash) :
    ∀ {a b ab : UmemTree}, pcmOp H a b = some ab →
      ab.root H = a.root H ∧ ab.root H = b.root H
  | .blindSibling h, b, ab, hop => by
    cases b <;> simp only [pcmOp] at hop <;> split at hop <;>
      first | (rename_i hr; cases hop; exact ⟨hr, rfl⟩) | cases hop
  | .empty, .blindSibling h, ab, hop
  | .leaf _, .blindSibling h, ab, hop
  | .branch _ _, .blindSibling h, ab, hop => by
    simp only [pcmOp] at hop
    split at hop
    · rename_i hr; cases hop; exact ⟨rfl, hr⟩
    · cases hop
  | .empty, .empty, ab, hop => by
    simp only [pcmOp, Option.some.injEq] at hop
    subst hop
    exact ⟨rfl, rfl⟩
  | .leaf s1, .leaf s2, ab, hop => by
    simp only [pcmOp] at hop
    split at hop
    · rename_i h
      cases hop
      rw [h.1]
      exact ⟨rfl, rfl⟩
    · cases hop
  | .branch l1 r1, .branch l2 r2, ab, hop => by
    simp only [pcmOp] at hop
    cases hl : pcmOp H l1 l2 with
    | none => simp [hl] at hop
    | some l =>
      cases hr : pcmOp H r1 r2 with
      | none => simp [hl, hr] at hop
      | some r =>
        simp only [hl, hr, Option.some.injEq] at hop
        subst hop
        obtain ⟨hl1, hl2⟩ := pcmOp_root_preserved H hl
        obtain ⟨hr1, hr2⟩ := pcmOp_root_preserved H hr
        exact ⟨by simp [UmemTree.root, hl1, hr1], by simp [UmemTree.root, hl2, hr2]⟩
  | .empty, .leaf _, _, hop | .empty, .branch _ _, _, hop
  | .leaf _, .empty, _, hop | .leaf _, .branch _ _, _, hop
  | .branch _ _, .empty, _, hop | .branch _ _, .leaf _, _, hop => by
    simp [pcmOp] at hop

/-- **PCM Law 2 (`pcmOp_comm`):** `pcmOp` is strictly commutative. -/
theorem pcmOp_comm (H : UmemHash) : ∀ (a b : UmemTree), pcmOp H a b = pcmOp H b a
  | .blindSibling h1, .blindSibling h2 => by
    simp only [pcmOp]
    by_cases h : h1 = h2
    · subst h; simp
    · have h' : h2 ≠ h1 := fun e => h e.symm
      simp [h, h']
  | .blindSibling _, .empty => by simp [pcmOp]
  | .blindSibling _, .leaf _ => by simp [pcmOp]
  | .blindSibling _, .branch _ _ => by simp [pcmOp]
  | .empty, .blindSibling _ => by simp [pcmOp]
  | .leaf _, .blindSibling _ => by simp [pcmOp]
  | .branch _ _, .blindSibling _ => by simp [pcmOp]
  | .empty, .empty => rfl
  | .leaf s1, .leaf s2 => by
    simp only [pcmOp]
    by_cases h : s1 = s2
    · subst h; simp
    · have h' : s2 ≠ s1 := fun e => h e.symm
      simp [h, h']
  | .branch l1 r1, .branch l2 r2 => by
    simp only [pcmOp, pcmOp_comm H l1 l2, pcmOp_comm H r1 r2]
  | .empty, .leaf _ | .empty, .branch _ _
  | .leaf _, .empty | .leaf _, .branch _ _
  | .branch _ _, .empty | .branch _ _, .leaf _ => rfl

@[simp] theorem pcmOp_blind_left (H : UmemHash) (h : Digest50) (t : UmemTree) :
    pcmOp H (.blindSibling h) t = if t.root H = h then some t else none := by
  cases t <;> rfl

@[simp] theorem pcmOp_blind_right (H : UmemHash) (t : UmemTree) (h : Digest50) :
    pcmOp H t (.blindSibling h) = if t.root H = h then some t else none := by
  rw [pcmOp_comm, pcmOp_blind_left]

/-- Every tree composes with its own `blindSibling (t.root H)` unit. -/
@[simp] theorem pcmOp_blind_self (H : UmemHash) (t : UmemTree) :
    pcmOp H t (.blindSibling (t.root H)) = some t := by
  simp [pcmOp_blind_right]

/-- Read-only `roShoutPage` leaves are freely duplicable. -/
theorem pcmOp_roShout_dup (H : UmemHash) (lw : Nat) (c : Digest50) :
    pcmOp H (.leaf (.roShoutPage lw c)) (.leaf (.roShoutPage lw c)) =
      some (.leaf (.roShoutPage lw c)) := by
  simp [pcmOp, isDuplicableLeaf]

/-- Linear `rwTwistPage` leaves are strictly exclusive across frames. -/
theorem pcmOp_rwTwist_excl (H : UmemHash) (lw1 lw2 : Nat) (c1 c2 : Digest50) :
    pcmOp H (.leaf (.rwTwistPage lw1 c1)) (.leaf (.rwTwistPage lw2 c2)) = none := by
  simp [pcmOp, isDuplicableLeaf]

/-- An opened `rwTwistPage` composes cleanly with its `50 B` blind sibling hash. -/
theorem pcmOp_rwTwist_blind (H : UmemHash) (lw : Nat) (c : Digest50) :
    pcmOp H (.leaf (.rwTwistPage lw c)) (.blindSibling (H.leafHash (.rwTwistPage lw c))) =
      some (.leaf (.rwTwistPage lw c)) := by
  simp [pcmOp_blind_right, UmemTree.root]

/-- **PCM Law 3 (`pcmOp_assoc`):** `pcmOp` is strictly associative. -/
theorem pcmOp_assoc (H : UmemHash) :
    ∀ (a b c : UmemTree),
      (pcmOp H a b).bind (fun ab => pcmOp H ab c) =
      (pcmOp H b c).bind (fun bc => pcmOp H a bc)
  | .blindSibling h, b, c => by
    simp only [pcmOp_blind_left]
    cases hbc : pcmOp H b c with
    | none =>
      split <;> simp [hbc]
    | some bc =>
      obtain ⟨hb, _⟩ := pcmOp_root_preserved H hbc
      simp only [Option.bind_some, hb]
      split
      · simp [hbc]
      · rfl
  | a, b, .blindSibling h => by
    simp only [pcmOp_blind_right]
    cases hab : pcmOp H a b with
    | none =>
      split <;> simp [hab]
    | some ab =>
      obtain ⟨_, hb⟩ := pcmOp_root_preserved H hab
      simp only [Option.bind_some, hb]
      split
      · simp [hab]
      · rfl
  | a, .blindSibling h, c => by
    simp only [pcmOp_blind_right, pcmOp_blind_left]
    by_cases ha : a.root H = h <;> by_cases hc : c.root H = h <;> simp [ha, hc]
    · cases hac : pcmOp H a c with
      | none => rfl
      | some ac =>
        obtain ⟨ha', hc'⟩ := pcmOp_root_preserved H hac
        exact absurd (hc'.symm.trans (ha'.trans ha)) hc
    · cases hac : pcmOp H a c with
      | none => rfl
      | some ac =>
        obtain ⟨ha', hc'⟩ := pcmOp_root_preserved H hac
        exact absurd (ha'.symm.trans (hc'.trans hc)) ha
  | .empty, .empty, .empty => rfl
  | .leaf s1, .leaf s2, .leaf s3 => by
    simp only [pcmOp]
    by_cases h12 : s1 = s2 ∧ isDuplicableLeaf s1 = true
    · rcases h12 with ⟨rfl, hp⟩
      by_cases h13 : s1 = s3
      · subst h13; simp [pcmOp, hp]
      · simp [pcmOp, hp, h13]
    · simp only [h12, ↓reduceIte, Option.bind_none]
      by_cases h23 : s2 = s3 ∧ isDuplicableLeaf s2 = true
      · rcases h23 with ⟨rfl, hp2⟩
        simp only [hp2, and_self, ↓reduceIte, Option.bind_some]
        have : ¬ (s1 = s2 ∧ isDuplicableLeaf s1 = true) := h12
        simp [pcmOp, this]
      · simp [h23]
  | .branch l1 r1, .branch l2 r2, .branch l3 r3 => by
    have ihl := pcmOp_assoc H l1 l2 l3
    have ihr := pcmOp_assoc H r1 r2 r3
    have hLeft :
        (pcmOp H (.branch l1 r1) (.branch l2 r2)).bind (fun ab => pcmOp H ab (.branch l3 r3)) =
        match (pcmOp H l1 l2).bind (fun l => pcmOp H l l3),
              (pcmOp H r1 r2).bind (fun r => pcmOp H r r3) with
        | some l, some r => some (.branch l r)
        | _, _ => none := by
      simp only [pcmOp]
      cases pcmOp H l1 l2 <;> cases pcmOp H r1 r2 <;> simp [pcmOp]
    have hRight :
        (pcmOp H (.branch l2 r2) (.branch l3 r3)).bind (fun bc => pcmOp H (.branch l1 r1) bc) =
        match (pcmOp H l2 l3).bind (fun l => pcmOp H l1 l),
              (pcmOp H r2 r3).bind (fun r => pcmOp H r1 r) with
        | some l, some r => some (.branch l r)
        | _, _ => none := by
      simp only [pcmOp]
      cases pcmOp H l2 l3 <;> cases pcmOp H r2 r3 <;> simp [pcmOp]
    rw [hLeft, hRight, ihl, ihr]
  | .empty, .empty, .leaf _ | .empty, .empty, .branch _ _
  | .empty, .leaf _, .empty | .empty, .leaf _, .leaf _ | .empty, .leaf _, .branch _ _
  | .empty, .branch _ _, .empty | .empty, .branch _ _, .leaf _ | .empty, .branch _ _, .branch _ _
  | .leaf _, .empty, .empty | .leaf _, .empty, .leaf _ | .leaf _, .empty, .branch _ _
  | .leaf _, .leaf _, .empty | .leaf _, .leaf _, .branch _ _
  | .leaf _, .branch _ _, .empty | .leaf _, .branch _ _, .leaf _ | .leaf _, .branch _ _, .branch _ _
  | .branch _ _, .empty, .empty | .branch _ _, .empty, .leaf _ | .branch _ _, .empty, .branch _ _
  | .branch _ _, .leaf _, .empty | .branch _ _, .leaf _, .leaf _ | .branch _ _, .leaf _, .branch _ _
  | .branch _ _, .branch _ _, .empty | .branch _ _, .branch _ _, .leaf _ => by
    simp [pcmOp]
    try (split <;> simp [pcmOp])
    try (cases pcmOp H _ _ <;> cases pcmOp H _ _ <;> simp [pcmOp])

/-- Iris extension order `a ≼ b`: `b` is obtained by composing `a` with some compatible frame `f`. -/
def pcmLe (H : UmemHash) (a b : UmemTree) : Prop :=
  ∃ f : UmemTree, pcmOp H a f = some b

theorem pcmLe_refl (H : UmemHash) (a : UmemTree) : pcmLe H a a :=
  ⟨.blindSibling (a.root H), pcmOp_blind_self H a⟩

theorem pcmLe_trans (H : UmemHash) {a b c : UmemTree}
    (h1 : pcmLe H a b) (h2 : pcmLe H b c) : pcmLe H a c := by
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  have hassoc := pcmOp_assoc H a f1 f2
  rw [hf1, Option.bind_some, hf2] at hassoc
  cases hf12 : pcmOp H f1 f2 with
  | none => simp [hf12] at hassoc
  | some f12 =>
    simp only [hf12, Option.bind_some] at hassoc
    exact ⟨f12, hassoc.symm⟩

theorem pcmLe_root_eq (H : UmemHash) {a b : UmemTree} (h : pcmLe H a b) :
    b.root H = a.root H := by
  obtain ⟨_, hf⟩ := h
  exact (pcmOp_root_preserved H hf).1

/-- Number of opened (non-`blindSibling`) nodes in a `UmemTree`. Strictly increases whenever
a `blindSibling` is refined into any opened node. -/
def openedNodes : UmemTree → Nat
  | .blindSibling _ => 0
  | .empty => 1
  | .leaf _ => 1
  | .branch l r => 1 + openedNodes l + openedNodes r

theorem pcmOp_openedNodes_le (H : UmemHash) :
    ∀ {a b ab : UmemTree}, pcmOp H a b = some ab →
      openedNodes a ≤ openedNodes ab ∧ (openedNodes a = openedNodes ab → a = ab)
  | .blindSibling h, b, ab, hop => by
    simp only [pcmOp_blind_left] at hop
    split at hop
    · cases hop
      cases b with
      | blindSibling _ => exact ⟨Nat.le_refl 0, fun _ => by simp_all⟩
      | empty => exact ⟨Nat.zero_le 1, fun h0 => by simp [openedNodes] at h0⟩
      | leaf _ => exact ⟨Nat.zero_le 1, fun h0 => by simp [openedNodes] at h0⟩
      | branch l r =>
        exact ⟨Nat.zero_le _, fun h0 => by simp only [openedNodes] at h0; omega⟩
    · cases hop
  | .empty, .blindSibling _, ab, hop
  | .leaf _, .blindSibling _, ab, hop
  | .branch _ _, .blindSibling _, ab, hop => by
    simp only [pcmOp_blind_right] at hop
    split at hop
    · cases hop; exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · cases hop
  | .empty, .empty, ab, hop => by
    simp only [pcmOp, Option.some.injEq] at hop; subst hop
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | .leaf s1, .leaf s2, ab, hop => by
    simp only [pcmOp] at hop
    split at hop
    · cases hop; exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · cases hop
  | .branch l1 r1, .branch l2 r2, ab, hop => by
    simp only [pcmOp] at hop
    cases hl : pcmOp H l1 l2 with
    | none => simp [hl] at hop
    | some l =>
      cases hr : pcmOp H r1 r2 with
      | none => simp [hl, hr] at hop
      | some r =>
        simp only [hl, hr, Option.some.injEq] at hop
        subst hop
        obtain ⟨hlLe, hlEq⟩ := pcmOp_openedNodes_le H hl
        obtain ⟨hrLe, hrEq⟩ := pcmOp_openedNodes_le H hr
        refine ⟨by simp [openedNodes]; omega, fun heq => ?_⟩
        simp only [openedNodes] at heq
        have h1 : openedNodes l1 = openedNodes l := by omega
        have h2 : openedNodes r1 = openedNodes r := by omega
        rw [hlEq h1, hrEq h2]
  | .empty, .leaf _, _, hop | .empty, .branch _ _, _, hop
  | .leaf _, .empty, _, hop | .leaf _, .branch _ _, _, hop
  | .branch _ _, .empty, _, hop | .branch _ _, .leaf _, _, hop => by
    simp [pcmOp] at hop

/-- **Antisymmetry (`pcmLe_antisymm`):** `pcmLe H` is a genuine partial order (knowledge refinement
lattice fibered over `Digest50` roots). -/
theorem pcmLe_antisymm (H : UmemHash) {a b : UmemTree}
    (h1 : pcmLe H a b) (h2 : pcmLe H b a) : a = b := by
  obtain ⟨_, hf1⟩ := h1
  obtain ⟨_, hf2⟩ := h2
  obtain ⟨hle1, heq1⟩ := pcmOp_openedNodes_le H hf1
  obtain ⟨hle2, _⟩ := pcmOp_openedNodes_le H hf2
  exact heq1 (Nat.le_antisymm hle1 hle2)

/-- Resolving a prefix is monotone under `pcmLe` and refines the resolved subtree under `pcmLe`. -/
theorem pcmLe_getAt (H : UmemHash) :
    ∀ {p : BitPrefix} {a b subA : UmemTree},
      pcmLe H a b → a.getAt p = some subA →
      ∃ subB, b.getAt p = some subB ∧ pcmLe H subA subB
  | [], a, b, subA, hle, hget => by
    simp only [UmemTree.getAt_nil, Option.some.injEq] at hget
    subst hget
    exact ⟨b, rfl, hle⟩
  | bit :: rest, a, b, subA, ⟨f, hop⟩, hget => by
    cases a with
    | empty | leaf _ | blindSibling _ => simp at hget
    | branch al ar =>
      cases f with
      | blindSibling h =>
        simp only [pcmOp_blind_right] at hop
        split at hop
        · cases hop
          exact ⟨subA, hget, pcmLe_refl H subA⟩
        · cases hop
      | empty | leaf _ => simp [pcmOp] at hop
      | branch fl fr =>
        simp only [pcmOp] at hop
        cases hl : pcmOp H al fl with
        | none => simp [hl] at hop
        | some bl =>
          cases hr : pcmOp H ar fr with
          | none => simp [hl, hr] at hop
          | some br =>
            simp only [hl, hr, Option.some.injEq] at hop
            subst hop
            cases bit with
            | false =>
              exact pcmLe_getAt H (p := rest) ⟨fl, hl⟩ hget
            | true =>
              exact pcmLe_getAt H (p := rest) ⟨fr, hr⟩ hget

/-- Opened leaf slots never change under `pcmLe` extension (only `blindSibling`s can be refined). -/
theorem pcmLe_getAt_leaf (H : UmemHash) {p : BitPrefix} {a b : UmemTree} {s : UmemLeaf}
    (hle : pcmLe H a b) (hget : a.getAt p = some (.leaf s)) :
    b.getAt p = some (.leaf s) := by
  obtain ⟨subB, hgetB, ⟨f, hop⟩⟩ := pcmLe_getAt H hle hget
  cases f with
  | blindSibling _ =>
    simp only [pcmOp_blind_right] at hop
    split at hop
    · cases hop; exact hgetB
    · cases hop
  | leaf _ =>
    simp only [pcmOp] at hop
    split at hop
    · cases hop; exact hgetB
    · cases hop
  | empty | branch _ _ => simp [pcmOp] at hop

/-! ## 2. Iris Persistent Core (`pcmCore` = `!` Exponential Comonad = KeyKOS Transitive `Sensory`) -/

/-- **Iris Persistent Core (`pcmCore`) — KeyKOS Transitive Deep-Sensory Projection:**
Retains `roShoutPage`, `blindSibling`, and `empty` verbatim while folding EVERY mutable or
exclusive leaf (`rwTwistPage`, `saltedSparseMap`, `confluentJoin`, `sealedRegion`) down to its
`50 B` `blindSibling (H.leafHash s)` commitment. -/
def pcmCore (H : UmemHash) : UmemTree → UmemTree
  | .empty => .empty
  | .blindSibling h => .blindSibling h
  | .leaf (.roShoutPage lw c) => .leaf (.roShoutPage lw c)
  | .leaf s => .blindSibling (H.leafHash s)
  | .branch l r => .branch (pcmCore H l) (pcmCore H r)

/-- Whether a `UmemTree` contains any opened `rwTwistPage` leaf at any depth. -/
def hasOpenedRwTwist : UmemTree → Bool
  | .empty => false
  | .blindSibling _ => false
  | .leaf (.rwTwistPage _ _) => true
  | .leaf _ => false
  | .branch l r => hasOpenedRwTwist l || hasOpenedRwTwist r

/-- Whether a `UmemTree` contains any opened exclusive / mutable capability (`rwTwistPage`,
`saltedSparseMap`, `confluentJoin`, or `sealedRegion`) at any depth. -/
def hasExclusiveCap : UmemTree → Bool
  | .empty => false
  | .blindSibling _ => false
  | .leaf s => !(isDuplicableLeaf s)
  | .branch l r => hasExclusiveCap l || hasExclusiveCap r

/-- **Core Law 1 (`pcmCore_idempotent`):** `!(!t) = !t`. -/
theorem pcmCore_idempotent (H : UmemHash) (t : UmemTree) :
    pcmCore H (pcmCore H t) = pcmCore H t := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s => cases s <;> rfl
  | branch l r ihl ihr => simp [pcmCore, ihl, ihr]

/-- **Core Law 2 (`pcmCore_root_eq`):** projecting to the persistent sensory core preserves the
exact `Digest50` root commitment of every tree. -/
theorem pcmCore_root_eq (H : UmemHash) (t : UmemTree) :
    (pcmCore H t).root H = t.root H := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s => cases s <;> rfl
  | branch l r ihl ihr => simp [pcmCore, UmemTree.root, ihl, ihr]

/-- **Core Law 3 (`pcmOp_core_self`):** Iris core duplication `t · core(t) = t`. -/
theorem pcmOp_core_self (H : UmemHash) (t : UmemTree) :
    pcmOp H t (pcmCore H t) = some t := by
  induction t with
  | empty => rfl
  | blindSibling _ => simp [pcmCore]
  | leaf s =>
    cases s with
    | roShoutPage _ _ => simp [pcmCore, pcmOp, isDuplicableLeaf]
    | rwTwistPage _ _ | confluentJoin _ | saltedSparseMap _ | sealedRegion _ _ =>
      simp [pcmCore, UmemTree.root]
  | branch l r ihl ihr =>
    simp [pcmCore, pcmOp, ihl, ihr]

theorem pcmOp_core_left (H : UmemHash) (t : UmemTree) :
    pcmOp H (pcmCore H t) t = some t := by
  rw [pcmOp_comm]; exact pcmOp_core_self H t

theorem pcmLe_core_self (H : UmemHash) (t : UmemTree) : pcmLe H (pcmCore H t) t :=
  ⟨t, pcmOp_core_left H t⟩

/-- **Core Law 4 (`pcmCore_mono`):** `pcmCore` is a strict PCM homomorphism. -/
theorem pcmCore_mono (H : UmemHash) :
    ∀ {a b ab : UmemTree}, pcmOp H a b = some ab →
      pcmOp H (pcmCore H a) (pcmCore H b) = some (pcmCore H ab)
  | .blindSibling h, b, ab, hop => by
    simp only [pcmOp_blind_left] at hop
    split at hop
    · rename_i hr; cases hop
      simp [pcmCore, pcmOp_blind_left, pcmCore_root_eq, hr]
    · cases hop
  | .empty, .blindSibling h, ab, hop
  | .leaf _, .blindSibling h, ab, hop
  | .branch _ _, .blindSibling h, ab, hop => by
    simp only [pcmOp_blind_right] at hop
    split at hop
    · rename_i hr; cases hop
      show pcmOp H (pcmCore H _) (.blindSibling h) = some (pcmCore H _)
      simp [pcmOp_blind_right, pcmCore_root_eq, hr]
    · cases hop
  | .empty, .empty, ab, hop => by
    simp only [pcmOp, Option.some.injEq] at hop; subst hop; rfl
  | .leaf s1, .leaf s2, ab, hop => by
    simp only [pcmOp] at hop
    split at hop
    · rename_i h; cases hop
      rcases h with ⟨rfl, hd⟩
      cases s1 with
      | roShoutPage _ _ => simp [pcmCore, pcmOp, isDuplicableLeaf]
      | _ => simp [isDuplicableLeaf] at hd
    · cases hop
  | .branch l1 r1, .branch l2 r2, ab, hop => by
    simp only [pcmOp] at hop
    cases hl : pcmOp H l1 l2 with
    | none => simp [hl] at hop
    | some l =>
      cases hr : pcmOp H r1 r2 with
      | none => simp [hl, hr] at hop
      | some r =>
        simp only [hl, hr, Option.some.injEq] at hop
        subst hop
        simp [pcmCore, pcmOp, pcmCore_mono H hl, pcmCore_mono H hr]
  | .empty, .leaf _, _, hop | .empty, .branch _ _, _, hop
  | .leaf _, .empty, _, hop | .leaf _, .branch _ _, _, hop
  | .branch _ _, .empty, _, hop | .branch _ _, .leaf _, _, hop => by
    simp [pcmOp] at hop

theorem pcmLe_core_mono (H : UmemHash) {a b : UmemTree} (h : pcmLe H a b) :
    pcmLe H (pcmCore H a) (pcmCore H b) := by
  obtain ⟨f, hop⟩ := h
  exact ⟨pcmCore H f, pcmCore_mono H hop⟩

/-- Exact characterization: a tree is a fixed point of `pcmCore` iff it carries zero opened
exclusive capabilities at any depth. -/
theorem pcmCore_eq_self_iff_no_exclusive (H : UmemHash) (t : UmemTree) :
    pcmCore H t = t ↔ hasExclusiveCap t = false := by
  induction t with
  | empty | blindSibling _ => simp [pcmCore, hasExclusiveCap]
  | leaf s =>
    cases s <;> simp [pcmCore, hasExclusiveCap, isDuplicableLeaf]
  | branch l r ihl ihr =>
    simp [pcmCore, hasExclusiveCap, ihl, ihr]

theorem hasExclusiveCap_false_getAt_none_exclusive :
    ∀ (t : UmemTree) (p : BitPrefix) (s : UmemLeaf),
      hasExclusiveCap t = false →
      isDuplicableLeaf s = false →
      t.getAt p ≠ some (.leaf s)
  | .empty, [], s, _, _, h => by cases h
  | .empty, b :: rest, s, _, _, h => by simp at h
  | .blindSibling _, [], s, _, _, h => by cases h
  | .blindSibling _, b :: rest, s, _, _, h => by simp at h
  | .leaf s0, [], s, hexcl, hnd, h => by
    simp only [UmemTree.getAt_nil, Option.some.injEq, UmemTree.leaf.injEq] at h
    subst h
    simp [hasExclusiveCap, hnd] at hexcl
  | .leaf _, b :: rest, s, _, _, h => by simp at h
  | .branch _ _, [], s, _, _, h => by cases h
  | .branch l r, false :: rest, s, hexcl, hnd, h => by
    simp only [hasExclusiveCap, Bool.or_eq_false_iff] at hexcl
    exact hasExclusiveCap_false_getAt_none_exclusive l rest s hexcl.1 hnd h
  | .branch l r, true :: rest, s, hexcl, hnd, h => by
    simp only [hasExclusiveCap, Bool.or_eq_false_iff] at hexcl
    exact hasExclusiveCap_false_getAt_none_exclusive r rest s hexcl.2 hnd h

theorem hasOpenedRwTwist_of_no_exclusive :
    ∀ (t : UmemTree), hasExclusiveCap t = false → hasOpenedRwTwist t = false
  | .empty, _ | .blindSibling _, _ => rfl
  | .leaf s, h => by
    cases s <;> simp [hasExclusiveCap, isDuplicableLeaf, hasOpenedRwTwist] at h ⊢
  | .branch l r, h => by
    simp only [hasExclusiveCap, Bool.or_eq_false_iff] at h
    simp [hasOpenedRwTwist, hasOpenedRwTwist_of_no_exclusive l h.1,
      hasOpenedRwTwist_of_no_exclusive r h.2]

/-- **KeyKOS Transitive Deep-Sensory Theorem (`persistent_has_no_exclusive_rw`):**
Any persistent tree (`pcmCore H t = t`, i.e., a `!` Sensory capability tree) contains ZERO opened
`rwTwistPage` capabilities at any depth or prefix. -/
theorem persistent_has_no_exclusive_rw (H : UmemHash) (t : UmemTree)
    (hPers : pcmCore H t = t) :
    hasOpenedRwTwist t = false ∧
    ∀ (p : BitPrefix) (lw : Nat) (c : Digest50),
      t.getAt p ≠ some (.leaf (.rwTwistPage lw c)) := by
  have hno := (pcmCore_eq_self_iff_no_exclusive H t).mp hPers
  refine ⟨hasOpenedRwTwist_of_no_exclusive t hno, fun p lw c => ?_⟩
  exact hasExclusiveCap_false_getAt_none_exclusive t p (.rwTwistPage lw c) hno rfl

/-- Generalized KeyKOS Transitive Deep-Sensory Theorem covering all four exclusive/mutable leaf
kinds (`rwTwistPage`, `saltedSparseMap`, `confluentJoin`, `sealedRegion`). -/
theorem persistent_has_no_exclusive_cap (H : UmemHash) (t : UmemTree)
    (hPers : pcmCore H t = t) :
    hasExclusiveCap t = false ∧
    ∀ (p : BitPrefix) (s : UmemLeaf),
      isDuplicableLeaf s = false → t.getAt p ≠ some (.leaf s) := by
  have hno := (pcmCore_eq_self_iff_no_exclusive H t).mp hPers
  exact ⟨hno, fun p s hnd => hasExclusiveCap_false_getAt_none_exclusive t p s hno hnd⟩

/-- Any persistent sensory tree unconditionally refuses EVERY `applyRwTwistStep` at every prefix. -/
theorem persistent_refuses_all_rwTwist_steps (H : UmemHash) (t : UmemTree)
    (hPers : pcmCore H t = t) (p : BitPrefix) (lw : Nat) (cOld cNew : Digest50) :
    applyRwTwistStep t p lw cOld cNew = none := by
  have hno := (persistent_has_no_exclusive_rw H t hPers).2 p
  unfold applyRwTwistStep
  cases hg : t.getAt p with
  | none => rfl
  | some sub =>
    cases sub with
    | empty | blindSibling _ | branch _ _ => rfl
    | leaf s =>
      cases s with
      | rwTwistPage lw' c' => exact absurd hg (hno lw' c')
      | roShoutPage _ _ | confluentJoin _ | saltedSparseMap _ | sealedRegion _ _ => rfl

/-- `pcmCore` preserves every opened read-only `roShoutPage` at its exact prefix. -/
theorem pcmCore_preserves_roShout (H : UmemHash) :
    ∀ (t : UmemTree) (p : BitPrefix) (lw : Nat) (c : Digest50),
      t.getAt p = some (.leaf (.roShoutPage lw c)) →
      (pcmCore H t).getAt p = some (.leaf (.roShoutPage lw c))
  | .empty, [], _, _, h | .blindSibling _, [], _, _, h | .branch _ _, [], _, _, h => by cases h
  | .empty, _ :: _, _, _, h | .blindSibling _, _ :: _, _, _, h | .leaf _, _ :: _, _, _, h => by
    simp at h
  | .leaf s, [], lw, c, h => by
    simp only [UmemTree.getAt_nil, Option.some.injEq, UmemTree.leaf.injEq] at h
    subst h; rfl
  | .branch l r, false :: rest, lw, c, h => pcmCore_preserves_roShout H l rest lw c h
  | .branch l r, true :: rest, lw, c, h => pcmCore_preserves_roShout H r rest lw c h

/-- **Negative Tooth (`tooth_persistent_tree_cannot_hold_rwTwist`):**
No persistent view (`pcmCore H t = t`) can ever compose as a writer holding an opened `rwTwistPage`
at any prefix `p`, nor can `pcmCore H t` itself retain any `rwTwistPage`. -/
#tooth tooth_persistent_tree_cannot_hold_rwTwist :
    ∀ (H : UmemHash) (t : UmemTree) (p : BitPrefix) (lw : Nat) (cOld cNew : Digest50),
      (pcmCore H t).getAt p ≠ some (.leaf (.rwTwistPage lw cOld)) ∧
      applyRwTwistStep (pcmCore H t) p lw cOld cNew = none := by
  intro H t p lw cOld cNew
  have hPers : pcmCore H (pcmCore H t) = pcmCore H t := pcmCore_idempotent H t
  exact ⟨(persistent_has_no_exclusive_rw H (pcmCore H t) hPers).2 p lw cOld,
    persistent_refuses_all_rwTwist_steps H (pcmCore H t) hPers p lw cOld cNew⟩

/-! ## 3. Semantic BI Connectives (`UPred H`), Frame-Preserving Updates, and the Frame Rule -/

/-- Upward-closed (resource-monotone) semantic separation-logic predicate over `UmemTree`. -/
structure UPred (H : UmemHash) where
  holds : UmemTree → Prop
  mono : ∀ {a b : UmemTree}, pcmLe H a b → holds a → holds b

namespace UPred

/-- Semantic entailment `P ⊢ Q`. -/
def entails {H : UmemHash} (P Q : UPred H) : Prop :=
  ∀ t : UmemTree, P.holds t → Q.holds t

/-- Semantic bientailment `P ⊣⊢ Q`. -/
def bientails {H : UmemHash} (P Q : UPred H) : Prop :=
  entails P Q ∧ entails Q P

/-- Trivial truth predicate `⊤`. -/
def top (H : UmemHash) : UPred H where
  holds _ := True
  mono _ _ := trivial

/-- Contradiction predicate `⊥`. -/
def bot (H : UmemHash) : UPred H where
  holds _ := False
  mono _ h := h

/-- Pure lifted proposition `⌜φ⌝`. -/
def pure (H : UmemHash) (φ : Prop) : UPred H where
  holds _ := φ
  mono _ h := h

/-- Intuitionistic conjunction `P ∧ Q`. -/
def and {H : UmemHash} (P Q : UPred H) : UPred H where
  holds t := P.holds t ∧ Q.holds t
  mono hle h := ⟨P.mono hle h.1, Q.mono hle h.2⟩

/-- Disjunction `P ∨ Q`. -/
def or {H : UmemHash} (P Q : UPred H) : UPred H where
  holds t := P.holds t ∨ Q.holds t
  mono hle h := h.elim (fun h1 => .inl (P.mono hle h1)) (fun h2 => .inr (Q.mono hle h2))

/-- Separating conjunction `P * Q` (`sep`): `t` splits via `pcmOp H a b = some t` with `P a ∧ Q b`. -/
def sep {H : UmemHash} (P Q : UPred H) : UPred H where
  holds t := ∃ a b : UmemTree, pcmOp H a b = some t ∧ P.holds a ∧ Q.holds b
  mono {t t'} hle h := by
    obtain ⟨f, htf⟩ := hle
    obtain ⟨a, b, hab, hPa, hQb⟩ := h
    have hassoc := pcmOp_assoc H a b f
    rw [hab, Option.bind_some, htf] at hassoc
    cases hbf : pcmOp H b f with
    | none => simp [hbf] at hassoc
    | some bf =>
      simp only [hbf, Option.bind_some] at hassoc
      exact ⟨a, bf, hassoc.symm, hPa, Q.mono ⟨f, hbf⟩ hQb⟩

/-- Separating implication / magic wand `P -* Q` (`wand`). -/
def wand {H : UmemHash} (P Q : UPred H) : UPred H where
  holds a := ∀ b ab : UmemTree, pcmOp H a b = some ab → P.holds b → Q.holds ab
  mono {a a'} hle ha := by
    obtain ⟨f, haf⟩ := hle
    intro b a'b ha'b hPb
    have hassoc := pcmOp_assoc H a f b
    rw [haf, Option.bind_some, ha'b] at hassoc
    cases hfb : pcmOp H f b with
    | none => simp [hfb] at hassoc
    | some fb =>
      simp only [hfb, Option.bind_some] at hassoc
      have hbf : pcmOp H b f = some fb := by rw [pcmOp_comm]; exact hfb
      exact ha fb a'b hassoc.symm (P.mono ⟨f, hbf⟩ hPb)

/-- Persistent / KeyKOS Sensory modality `□ P` / `!P` (`pers`). -/
def pers {H : UmemHash} (P : UPred H) : UPred H where
  holds t := P.holds (pcmCore H t)
  mono hle h := P.mono (pcmLe_core_mono H hle) h

/-- Exclusive ownership of an opened `rwTwistPage` leaf at prefix `p`. -/
def ownsRwTwist (H : UmemHash) (p : BitPrefix) (lw : Nat) (c : Digest50) : UPred H where
  holds t := t.getAt p = some (.leaf (.rwTwistPage lw c))
  mono hle h := pcmLe_getAt_leaf H hle h

/-- Persistent read-only ownership of an opened `roShoutPage` leaf at prefix `p`. -/
def holdsRoShout (H : UmemHash) (p : BitPrefix) (lw : Nat) (c : Digest50) : UPred H where
  holds t := t.getAt p = some (.leaf (.roShoutPage lw c))
  mono hle h := pcmLe_getAt_leaf H hle h

/-- Exclusive ownership of an opened `confluentJoin` leaf at prefix `p`. -/
def ownsConfluent (H : UmemHash) (p : BitPrefix) (carrierDigest : Digest50) : UPred H where
  holds t := t.getAt p = some (.leaf (.confluentJoin carrierDigest))
  mono hle h := pcmLe_getAt_leaf H hle h

/-- Prefix-localized predicate: `t` resolves prefix `p` to a subtree satisfying `Q`. -/
def atPrefix {H : UmemHash} (p : BitPrefix) (Q : UPred H) : UPred H where
  holds t := ∃ sub : UmemTree, t.getAt p = some sub ∧ Q.holds sub
  mono hle := by
    rintro ⟨subA, hgetA, hQ⟩
    obtain ⟨subB, hgetB, hleSub⟩ := pcmLe_getAt H hle hgetA
    exact ⟨subB, hgetB, Q.mono hleSub hQ⟩

/-- Root-pinning predicate (`t.root H = r`): upward-closed under `pcmLe H`, used below to expose
why Merkle-root-pinning assertions cannot survive a root-changing frame rule. -/
def rootIs (H : UmemHash) (r : Digest50) : UPred H where
  holds t := t.root H = r
  mono hle h := (pcmLe_root_eq H hle).trans h

/-! ### Standard BI & Iris Persistence Laws -/

theorem sep_comm {H : UmemHash} (P Q : UPred H) : bientails (sep P Q) (sep Q P) := by
  constructor
  · intro t ⟨a, b, hop, hP, hQ⟩
    exact ⟨b, a, by rw [pcmOp_comm]; exact hop, hQ, hP⟩
  · intro t ⟨a, b, hop, hQ, hP⟩
    exact ⟨b, a, by rw [pcmOp_comm]; exact hop, hP, hQ⟩

theorem sep_assoc {H : UmemHash} (P Q R : UPred H) :
    bientails (sep (sep P Q) R) (sep P (sep Q R)) := by
  constructor
  · intro t ⟨ab, c, habc, ⟨a, b, hab, hP, hQ⟩, hR⟩
    have hassoc := pcmOp_assoc H a b c
    rw [hab, Option.bind_some, habc] at hassoc
    cases hbc : pcmOp H b c with
    | none => simp [hbc] at hassoc
    | some bc =>
      simp only [hbc, Option.bind_some] at hassoc
      exact ⟨a, bc, hassoc.symm, hP, b, c, hbc, hQ, hR⟩
  · intro t ⟨a, bc, habc, hP, b, c, hbc, hQ, hR⟩
    have hassoc := pcmOp_assoc H a b c
    rw [hbc, Option.bind_some, habc] at hassoc
    cases hab : pcmOp H a b with
    | none => simp [hab] at hassoc
    | some ab =>
      simp only [hab, Option.bind_some] at hassoc
      exact ⟨ab, c, hassoc, ⟨a, b, hab, hP, hQ⟩, hR⟩

theorem sep_mono {H : UmemHash} {P P' Q Q' : UPred H}
    (hP : entails P P') (hQ : entails Q Q') : entails (sep P Q) (sep P' Q') := by
  intro t ⟨a, b, hop, ha, hb⟩
  exact ⟨a, b, hop, hP a ha, hQ b hb⟩

/-- BI adjunction: `(P * Q ⊢ R) ↔ (P ⊢ Q -* R)`. -/
theorem sep_wand_adj {H : UmemHash} (P Q R : UPred H) :
    entails (sep P Q) R ↔ entails P (wand Q R) := by
  constructor
  · intro h a hP b ab hop hQ
    exact h ab ⟨a, b, hop, hP, hQ⟩
  · intro h t ⟨a, b, hop, hP, hQ⟩
    exact h a hP b t hop hQ

/-- `!P ⊢ P` (counit of the `!` comonad). -/
theorem pers_elim {H : UmemHash} (P : UPred H) : entails (pers P) P :=
  fun t h => P.mono (pcmLe_core_self H t) h

/-- `!(!P) ⊣⊢ !P` (idempotence of the `!` comonad). -/
theorem pers_idem {H : UmemHash} (P : UPred H) : bientails (pers (pers P)) (pers P) := by
  constructor <;> intro t h <;> simpa [pers, pcmCore_idempotent] using h

/-- `!P ⊢ !P * !P` (duplicability of persistent assertions). -/
theorem pers_dup {H : UmemHash} (P : UPred H) : entails (pers P) (sep (pers P) (pers P)) := by
  intro t h
  refine ⟨pcmCore H t, t, pcmOp_core_left H t, ?_, h⟩
  show P.holds (pcmCore H (pcmCore H t))
  rw [pcmCore_idempotent]
  exact h

/-- **Iris Persistence-Conjunction Law (`!P * Q ⊣⊢ !P ∧ Q`).** -/
theorem pers_and_sep {H : UmemHash} (P Q : UPred H) :
    bientails (sep (pers P) Q) (and (pers P) Q) := by
  constructor
  · intro t ⟨a, b, hop, hPa, hQb⟩
    exact ⟨(pers P).mono ⟨b, hop⟩ hPa, Q.mono ⟨a, by rw [pcmOp_comm]; exact hop⟩ hQb⟩
  · intro t ⟨hP, hQ⟩
    refine ⟨pcmCore H t, t, pcmOp_core_left H t, ?_, hQ⟩
    show P.holds (pcmCore H (pcmCore H t))
    rw [pcmCore_idempotent]
    exact hP

/-- `holdsRoShout` is persistent (`holdsRoShout ⊢ !(holdsRoShout)`). -/
theorem holdsRoShout_persistent (H : UmemHash) (p : BitPrefix) (lw : Nat) (c : Digest50) :
    entails (holdsRoShout H p lw c) (pers (holdsRoShout H p lw c)) :=
  fun t h => pcmCore_preserves_roShout H t p lw c h

/-- `!(ownsRwTwist ...)` is uninhabited (`pers (ownsRwTwist ...) ⊢ ⊥`). -/
theorem pers_ownsRwTwist_bot (H : UmemHash) (p : BitPrefix) (lw : Nat) (c : Digest50) :
    entails (pers (ownsRwTwist H p lw c)) (bot H) := by
  intro t h
  exact (tooth_persistent_tree_cannot_hold_rwTwist H t p lw c c).1 h

end UPred

/-! ### Strict vs. Merkle-Reanchored Frame-Preserving Updates -/

/-- **Strict (unmodified-frame) Iris Frame-Preserving Update (`FramePreservingUpdate`):**
updating `a` to `a'` preserves compatibility with EVERY unmodified frame `f`. -/
def FramePreservingUpdate (H : UmemHash) (a a' : UmemTree) : Prop :=
  ∀ f : UmemTree, (pcmOp H a f).isSome = true → ∃ af' : UmemTree, pcmOp H a' f = some af'

/-- **Exposed Metatheoretic Side-Condition (`tooth_strict_fpu_forces_root_eq`):**
Because `blindSibling h` carries a Merkle root digest checked by `pcmOp H`, any strict
unmodified-frame `FramePreservingUpdate H a a'` MUST preserve the `Digest50` root
(`a'.root H = a.root H`). Thus witness blinding / root-preserving steps satisfy strict FPU, while
root-changing state mutations require Merkle re-anchoring of blind sibling digests on the active
spine (`ReanchoredFPU`) or erasing digests to the pure spatial ownership PCM (`UmemView`). -/
#tooth tooth_strict_fpu_forces_root_eq :
    ∀ (H : UmemHash) (a a' : UmemTree),
      FramePreservingUpdate H a a' → a'.root H = a.root H := by
  intro H a a' hfpu
  have hcompat : (pcmOp H a (.blindSibling (a.root H))).isSome = true := by
    simp
  obtain ⟨af', hop'⟩ := hfpu (.blindSibling (a.root H)) hcompat
  obtain ⟨hr1, hr2⟩ := pcmOp_root_preserved H hop'
  exact hr1.symm.trans hr2

/-- Blinding a resolvable subtree (`t.blindAt H p = some tb`) IS a strict unmodified-frame
`FramePreservingUpdate`! (Knowledge coarsening preserves the root and remains compatible with every
unmodified frame `f`.) -/
theorem blindAt_strict_fpu (H : UmemHash) :
    ∀ (p : BitPrefix) (a tb : UmemTree),
      a.blindAt H p = some tb → FramePreservingUpdate H a tb := by
  intro p a tb hblind f hcompat
  have hroot : tb.root H = a.root H := UmemTree.blindAt_root_eq H hblind
  cases hf : pcmOp H a f with
  | none => simp [hf] at hcompat
  | some full =>
    -- Prove directly by induction on p that blinding a at p still composes with f.
    suffices ∀ (p : BitPrefix) (a tb f full : UmemTree),
        a.blindAt H p = some tb → pcmOp H a f = some full →
        ∃ af', pcmOp H tb f = some af' from
      this p a tb f full hblind hf
    intro p0
    induction p0 with
    | nil =>
      intro a0 tb0 f0 full0 hb0 hop0
      simp only [UmemTree.blindAt, UmemTree.getAt_nil, UmemTree.setAt_nil, Option.some.injEq] at hb0
      subst hb0
      obtain ⟨hrA, hrF⟩ := pcmOp_root_preserved H hop0
      refine ⟨f0, ?_⟩
      simp [pcmOp_blind_left, hrF.symm.trans hrA]
    | cons bit rest ih =>
      intro a0 tb0 f0 full0 hb0 hop0
      cases a0 with
      | empty | leaf _ | blindSibling _ => simp [UmemTree.blindAt] at hb0
      | branch al ar =>
        cases f0 with
        | blindSibling h =>
          simp only [pcmOp_blind_right] at hop0
          split at hop0
          · rename_i hr
            have hrb := UmemTree.blindAt_root_eq H hb0
            refine ⟨tb0, ?_⟩
            simp [pcmOp_blind_right, hrb, hr]
          · cases hop0
        | empty | leaf _ => simp [pcmOp] at hop0
        | branch fl fr =>
          simp only [pcmOp] at hop0
          cases hl : pcmOp H al fl with
          | none => simp [hl] at hop0
          | some bl =>
            cases hr : pcmOp H ar fr with
            | none => simp [hl, hr] at hop0
            | some br =>
              cases bit with
              | false =>
                unfold UmemTree.blindAt at hb0
                cases hg : al.getAt rest with
                | none => simp [hg] at hb0
                | some sub =>
                  simp only [UmemTree.getAt_branch_false, hg, UmemTree.setAt_branch_false,
                    Option.map_eq_some_iff] at hb0
                  obtain ⟨al', hal', rfl⟩ := hb0
                  have hbL : al.blindAt H rest = some al' := by simp [UmemTree.blindAt, hg, hal']
                  obtain ⟨bl', hbl'⟩ := ih al al' fl bl hbL hl
                  exact ⟨.branch bl' br, by simp [pcmOp, hbl', hr]⟩
              | true =>
                unfold UmemTree.blindAt at hb0
                cases hg : ar.getAt rest with
                | none => simp [hg] at hb0
                | some sub =>
                  simp only [UmemTree.getAt_branch_true, hg, UmemTree.setAt_branch_true,
                    Option.map_eq_some_iff] at hb0
                  obtain ⟨ar', har', rfl⟩ := hb0
                  have hbR : ar.blindAt H rest = some ar' := by simp [UmemTree.blindAt, hg, har']
                  obtain ⟨br', hbr'⟩ := ih ar ar' fr br hbR hr
                  exact ⟨.branch bl br', by simp [pcmOp, hl, hbr']⟩

/-- Re-anchor any compatible frame `f` along active prefix `pActive` after active view `a` mutates
an owned exclusive leaf at `pActive` to `a'`: updates ONLY `.blindSibling _` digest(s) lying on
the spine of `pActive` to `a'`'s updated digest, leaving EVERY `BitPrefix.Disjoint` subtree
bit-for-bit identical. -/
def reanchorFrame (H : UmemHash) : BitPrefix → UmemTree → UmemTree → Option UmemTree
  | _, .blindSibling _, a' => some (.blindSibling (a'.root H))
  | false :: rest, .branch fl fr, .branch al' _ =>
    (reanchorFrame H rest fl al').map fun fl' => .branch fl' fr
  | true :: rest, .branch fl fr, .branch _ ar' =>
    (reanchorFrame H rest fr ar').map fun fr' => .branch fl fr'
  | _, _, _ => none

@[simp] theorem reanchorFrame_blind (H : UmemHash) (p : BitPrefix) (h : Digest50) (a' : UmemTree) :
    reanchorFrame H p (.blindSibling h) a' = some (.blindSibling (a'.root H)) := by
  cases p with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Re-anchoring a frame along `pActive` leaves every `BitPrefix.Disjoint` prefix `pFrame`
bit-for-bit identical. -/
theorem reanchorFrame_preserves_disjoint (H : UmemHash) :
    ∀ {pActive pFrame : BitPrefix} {f a' f' : UmemTree},
      BitPrefix.Disjoint pActive pFrame →
      reanchorFrame H pActive f a' = some f' →
      f'.getAt pFrame = f.getAt pFrame
  | [], _, _, _, _, hdis, _ => by simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
  | _ :: _, [], _, _, _, hdis, _ => by simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
  | b1 :: r1, b2 :: r2, f, a', f', hdis, hre => by
    cases f with
    | blindSibling _ =>
      simp only [reanchorFrame_blind, Option.some.injEq] at hre
      subst hre; simp
    | empty | leaf _ => cases b1 <;> simp [reanchorFrame] at hre
    | branch fl fr =>
      cases a' with
      | empty | leaf _ | blindSibling _ => cases b1 <;> simp [reanchorFrame] at hre
      | branch al' ar' =>
        cases b1 <;> cases b2
        · simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [reanchorFrame, Option.map_eq_some_iff] at hre
          obtain ⟨fl', hfl', rfl⟩ := hre
          exact reanchorFrame_preserves_disjoint H (pActive := r1) (pFrame := r2) hdis hfl'
        · simp only [reanchorFrame, Option.map_eq_some_iff] at hre
          obtain ⟨_, _, rfl⟩ := hre
          rfl
        · simp only [reanchorFrame, Option.map_eq_some_iff] at hre
          obtain ⟨_, _, rfl⟩ := hre
          rfl
        · simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [reanchorFrame, Option.map_eq_some_iff] at hre
          obtain ⟨fr', hfr', rfl⟩ := hre
          exact reanchorFrame_preserves_disjoint H (pActive := r1) (pFrame := r2) hdis hfr'

/-- `pcmCore H` commutes with `reanchorFrame H pActive`. -/
theorem reanchorFrame_comm_pcmCore (H : UmemHash) :
    ∀ {pActive : BitPrefix} {f a' f' : UmemTree},
      reanchorFrame H pActive f a' = some f' →
      reanchorFrame H pActive (pcmCore H f) a' = some (pcmCore H f')
  | _, .blindSibling _, _, _, hre => by
    simp only [reanchorFrame_blind, Option.some.injEq] at hre
    subst hre; simp [pcmCore]
  | [], .empty, _, _, hre | [], .leaf _, _, _, hre | [], .branch _ _, _, _, hre => by
    simp [reanchorFrame] at hre
  | false :: _, .empty, _, _, hre | false :: _, .leaf _, _, _, hre
  | true :: _, .empty, _, _, hre | true :: _, .leaf _, _, _, hre => by
    simp [reanchorFrame] at hre
  | false :: rest, .branch fl fr, a', f', hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => simp [reanchorFrame] at hre
    | branch al' ar' =>
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fl', hfl', rfl⟩ := hre
      simp [pcmCore, reanchorFrame, reanchorFrame_comm_pcmCore H hfl']
  | true :: rest, .branch fl fr, a', f', hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => simp [reanchorFrame] at hre
    | branch al' ar' =>
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fr', hfr', rfl⟩ := hre
      simp [pcmCore, reanchorFrame, reanchorFrame_comm_pcmCore H hfr']

/-- `f` and `a'` agree on the `Digest50` root of every sibling branch OFF `pActive`, so
re-anchoring `f` along `pActive` yields `f'` whose root equals `a'.root H` at every prefix of
`pActive` (without any hash-injectivity assumption on `H`). -/
def OffPathAligned (H : UmemHash) : BitPrefix → UmemTree → UmemTree → Prop
  | _, .blindSibling _, _ => True
  | false :: rest, .branch fl fr, .branch al' ar' =>
    fr.root H = ar'.root H ∧ OffPathAligned H rest fl al'
  | true :: rest, .branch fl fr, .branch al' ar' =>
    fl.root H = al'.root H ∧ OffPathAligned H rest fr ar'
  | _, _, _ => False

@[simp] theorem offPathAligned_blind (H : UmemHash) (p : BitPrefix) (h : Digest50) (a' : UmemTree) :
    OffPathAligned H p (.blindSibling h) a' := by
  cases p with
  | nil => trivial
  | cons b _ => cases b <;> trivial

theorem offPathAligned_root_eq (H : UmemHash) :
    ∀ {pActive : BitPrefix} {f a' f' : UmemTree},
      OffPathAligned H pActive f a' →
      reanchorFrame H pActive f a' = some f' →
      f'.root H = a'.root H
  | _, .blindSibling _, _, _, _, hre => by
    simp only [reanchorFrame_blind, Option.some.injEq] at hre
    subst hre; rfl
  | [], .empty, _, _, hal, _ | [], .leaf _, _, _, hal, _ | [], .branch _ _, _, _, hal, _ =>
    False.elim hal
  | false :: _, .empty, _, _, hal, _ | false :: _, .leaf _, _, _, hal, _
  | true :: _, .empty, _, _, hal, _ | true :: _, .leaf _, _, _, hal, _ => False.elim hal
  | false :: rest, .branch fl fr, a', f', hal, hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => exact False.elim hal
    | branch al' ar' =>
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fl', hfl', rfl⟩ := hre
      simp only [UmemTree.root_branch, offPathAligned_root_eq H hal.2 hfl', hal.1]
  | true :: rest, .branch fl fr, a', f', hal, hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => exact False.elim hal
    | branch al' ar' =>
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fr', hfr', rfl⟩ := hre
      simp only [UmemTree.root_branch, offPathAligned_root_eq H hal.2 hfr', hal.1]

theorem offPathAligned_pcmCore (H : UmemHash) :
    ∀ {pActive : BitPrefix} {f a' : UmemTree},
      OffPathAligned H pActive f a' →
      OffPathAligned H pActive (pcmCore H f) a'
  | pActive, .blindSibling h, a', _ => by simp [pcmCore]
  | [], .empty, _, hal | [], .leaf _, _, hal | [], .branch _ _, _, hal => False.elim hal
  | false :: _, .empty, _, hal | false :: _, .leaf _, _, hal
  | true :: _, .empty, _, hal | true :: _, .leaf _, _, hal => False.elim hal
  | false :: rest, .branch fl fr, a', hal => by
    cases a' with
    | empty | leaf _ | blindSibling _ => exact False.elim hal
    | branch al' ar' =>
      exact ⟨(pcmCore_root_eq H fr).trans hal.1, offPathAligned_pcmCore H hal.2⟩
  | true :: rest, .branch fl fr, a', hal => by
    cases a' with
    | empty | leaf _ | blindSibling _ => exact False.elim hal
    | branch al' ar' =>
      exact ⟨(pcmCore_root_eq H fl).trans hal.1, offPathAligned_pcmCore H hal.2⟩

/-- **Merkle-Reanchored Frame-Preserving Update (`ReanchoredFPU H pActive a a'`):**
updating `a` to `a'` at `pActive` composes with EVERY compatible frame `f` after re-anchoring
only the blind sibling digest(s) along `pActive`, preserving every `BitPrefix.Disjoint` frame
subtree bit-for-bit. -/
def ReanchoredFPU (H : UmemHash) (pActive : BitPrefix) (a a' : UmemTree) : Prop :=
  ∀ f full : UmemTree,
    pcmOp H a f = some full →
    ∃ f' full' : UmemTree,
      OffPathAligned H pActive f a' ∧
      reanchorFrame H pActive f a' = some f' ∧
      pcmOp H a' f' = some full' ∧
      f'.root H = a'.root H ∧
      ∀ pFrame, BitPrefix.Disjoint pActive pFrame →
        f'.getAt pFrame = f.getAt pFrame ∧ full'.getAt pFrame = full.getAt pFrame

/-- **Master Exclusive-Leaf Reanchored-FPU Theorem (`exclusive_leaf_update_reanchored`):**
Mutating ANY owned exclusive leaf (`rwTwistPage`, `confluentJoin`, `saltedSparseMap`, or
`sealedRegion`, i.e. `isDuplicableLeaf sOld = false`) at `pActive` to any `sNew` induces a
`ReanchoredFPU` that updates `full` identically at `pActive` and leaves every disjoint frame
subtree bit-for-bit untouched! -/
theorem exclusive_leaf_update_reanchored (H : UmemHash) :
    ∀ (pActive : BitPrefix) (a f full : UmemTree) (sOld sNew : UmemLeaf),
      isDuplicableLeaf sOld = false →
      a.getAt pActive = some (.leaf sOld) →
      pcmOp H a f = some full →
      ∃ a' f' full' : UmemTree,
        a.setAt pActive (.leaf sNew) = some a' ∧
        OffPathAligned H pActive f a' ∧
        reanchorFrame H pActive f a' = some f' ∧
        full.setAt pActive (.leaf sNew) = some full' ∧
        pcmOp H a' f' = some full' ∧
        f'.root H = a'.root H ∧
        ∀ pFrame, BitPrefix.Disjoint pActive pFrame →
          f'.getAt pFrame = f.getAt pFrame ∧ full'.getAt pFrame = full.getAt pFrame
  | [], a, f, full, sOld, sNew, hnd, hGet, hop => by
    simp only [UmemTree.getAt_nil, Option.some.injEq] at hGet
    subst hGet
    cases f with
    | blindSibling h =>
      simp only [pcmOp_blind_right] at hop
      split at hop
      · cases hop
        refine ⟨.leaf sNew, .blindSibling ((UmemTree.leaf sNew).root H), .leaf sNew,
          rfl, trivial, rfl, rfl, by simp [pcmOp_blind_right], rfl, fun pFrame hdis => ?_⟩
        simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
      · cases hop
    | empty | branch _ _ => simp [pcmOp] at hop
    | leaf _ => simp [pcmOp, hnd] at hop
  | bit :: rest, a, f, full, sOld, sNew, hnd, hGet, hop => by
    cases a with
    | empty | leaf _ | blindSibling _ => simp at hGet
    | branch al ar =>
      cases f with
      | blindSibling h =>
        simp only [pcmOp_blind_right] at hop
        split at hop
        · cases hop
          cases bit with
          | false =>
            have hGetL : al.getAt rest = some (.leaf sOld) := hGet
            obtain ⟨al', hal'⟩ := UmemTree.setAt_isSome_of_getAt al rest (.leaf sNew) (by simp [hGetL])
            have hSet : (UmemTree.branch al ar).setAt (false :: rest) (.leaf sNew) =
                some (.branch al' ar) := by simp [hal']
            refine ⟨.branch al' ar, .blindSibling ((UmemTree.branch al' ar).root H), .branch al' ar,
              hSet, trivial, rfl, hSet, by simp [pcmOp_blind_right], rfl, fun pFrame hdis =>
              ⟨by cases pFrame with
                  | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
                  | cons _ _ => simp,
               UmemTree.getAt_setAt_disjoint hdis hSet⟩⟩
          | true =>
            have hGetR : ar.getAt rest = some (.leaf sOld) := hGet
            obtain ⟨ar', har'⟩ := UmemTree.setAt_isSome_of_getAt ar rest (.leaf sNew) (by simp [hGetR])
            have hSet : (UmemTree.branch al ar).setAt (true :: rest) (.leaf sNew) =
                some (.branch al ar') := by simp [har']
            refine ⟨.branch al ar', .blindSibling ((UmemTree.branch al ar').root H), .branch al ar',
              hSet, trivial, rfl, hSet, by simp [pcmOp_blind_right], rfl, fun pFrame hdis =>
              ⟨by cases pFrame with
                  | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
                  | cons _ _ => simp,
               UmemTree.getAt_setAt_disjoint hdis hSet⟩⟩
        · cases hop
      | empty | leaf _ => simp [pcmOp] at hop
      | branch fl fr =>
        simp only [pcmOp] at hop
        cases hl : pcmOp H al fl with
        | none => simp [hl] at hop
        | some lFull =>
          cases hr : pcmOp H ar fr with
          | none => simp [hl, hr] at hop
          | some rFull =>
            simp only [hl, hr, Option.some.injEq] at hop
            subst hop
            cases bit with
            | false =>
              obtain ⟨al', fl', lFull', hal', hAlL, hfl', hlFull', hopL, hrootL, _⟩ :=
                exclusive_leaf_update_reanchored H rest al fl lFull sOld sNew hnd hGet hl
              have hSetA : (UmemTree.branch al ar).setAt (false :: rest) (.leaf sNew) =
                  some (.branch al' ar) := by simp [hal']
              have hSetFull : (UmemTree.branch lFull rFull).setAt (false :: rest) (.leaf sNew) =
                  some (.branch lFull' rFull) := by simp [hlFull']
              have hReanch : reanchorFrame H (false :: rest) (.branch fl fr) (.branch al' ar) =
                  some (.branch fl' fr) := by simp [reanchorFrame, hfl']
              obtain ⟨hrA, hrF⟩ := pcmOp_root_preserved H hr
              have hrEq : fr.root H = ar.root H := hrF.symm.trans hrA
              refine ⟨.branch al' ar, .branch fl' fr, .branch lFull' rFull,
                hSetA, ⟨hrEq, hAlL⟩, hReanch, hSetFull, by simp [pcmOp, hopL, hr],
                by simp [UmemTree.root, hrootL, hrEq],
                fun pFrame hdis =>
                  ⟨reanchorFrame_preserves_disjoint H hdis hReanch,
                   UmemTree.getAt_setAt_disjoint hdis hSetFull⟩⟩
            | true =>
              obtain ⟨ar', fr', rFull', har', hAlR, hfr', hrFull', hopR, hrootR, _⟩ :=
                exclusive_leaf_update_reanchored H rest ar fr rFull sOld sNew hnd hGet hr
              have hSetA : (UmemTree.branch al ar).setAt (true :: rest) (.leaf sNew) =
                  some (.branch al ar') := by simp [har']
              have hSetFull : (UmemTree.branch lFull rFull).setAt (true :: rest) (.leaf sNew) =
                  some (.branch lFull rFull') := by simp [hrFull']
              have hReanch : reanchorFrame H (true :: rest) (.branch fl fr) (.branch al ar') =
                  some (.branch fl fr') := by simp [reanchorFrame, hfr']
              obtain ⟨hlA, hlF⟩ := pcmOp_root_preserved H hl
              have hlEq : fl.root H = al.root H := hlF.symm.trans hlA
              refine ⟨.branch al ar', .branch fl fr', .branch lFull rFull',
                hSetA, ⟨hlEq, hAlR⟩, hReanch, hSetFull, by simp [pcmOp, hl, hopR],
                by simp [UmemTree.root, hrootR, hlEq],
                fun pFrame hdis =>
                  ⟨reanchorFrame_preserves_disjoint H hdis hReanch,
                   UmemTree.getAt_setAt_disjoint hdis hSetFull⟩⟩

/-- Every localized `applyRwTwistStep` induces a `ReanchoredFPU` preserving every disjoint frame. -/
theorem applyRwTwistStep_reanchored_fpu (H : UmemHash) (pActive : BitPrefix)
    (lw : Nat) (cOld cNew : Digest50) (a a' : UmemTree)
    (hStep : applyRwTwistStep a pActive lw cOld cNew = some a') :
    ReanchoredFPU H pActive a a' := by
  unfold applyRwTwistStep at hStep
  cases hg : a.getAt pActive with
  | none => simp [hg] at hStep
  | some sub =>
    cases sub with
    | empty | blindSibling _ | branch _ _ => simp [hg] at hStep
    | leaf s =>
      cases s with
      | rwTwistPage lw0 c0 =>
        simp only [hg] at hStep
        split at hStep
        · rename_i heq
          rcases heq with ⟨rfl, rfl⟩
          intro f full hop
          obtain ⟨a'', f', full', hSetA'', hAlign, hReanch, _, hop', hRoot', hDisj⟩ :=
            exclusive_leaf_update_reanchored H pActive a f full
              (.rwTwistPage lw0 c0) (.rwTwistPage lw0 cNew) rfl hg hop
          rw [hStep] at hSetA''
          cases hSetA''
          exact ⟨f', full', hAlign, hReanch, hop', hRoot', hDisj⟩
        · cases hStep
      | roShoutPage _ _ | confluentJoin _ | saltedSparseMap _ | sealedRegion _ _ =>
        simp [hg] at hStep

/-! ### Hash-Erased Spatial View PCM (`UmemView`, `eraseBlinds`) -/

/-- Hash-erased spatial ownership view of a `UmemTree`: replacing `blindSibling h` with pure
unhashed `.hole` separates spatial ownership from Merkle commitment agreement, making `.hole`
a global unit and turning every exclusive leaf mutation into a literal unmodified-frame FPU. -/
inductive UmemView where
  | empty
  | leaf (slot : UmemLeaf)
  | hole
  | branch (left right : UmemView)
  deriving DecidableEq, Repr

/-- Erase all `blindSibling` hashes to pure `.hole` ownership units. -/
def eraseBlinds : UmemTree → UmemView
  | .empty => .empty
  | .leaf s => .leaf s
  | .blindSibling _ => .hole
  | .branch l r => .branch (eraseBlinds l) (eraseBlinds r)

/-- Unital PCM composition on `UmemView` (`.hole` is the global unit). -/
def viewOp : UmemView → UmemView → Option UmemView
  | .hole, v => some v
  | v, .hole => some v
  | .empty, .empty => some .empty
  | .leaf s1, .leaf s2 => if s1 = s2 ∧ isDuplicableLeaf s1 = true then some (.leaf s1) else none
  | .branch l1 r1, .branch l2 r2 =>
    match viewOp l1 l2, viewOp r1 r2 with
    | some l, some r => some (.branch l r)
    | _, _ => none
  | _, _ => none

theorem viewOp_comm : ∀ a b : UmemView, viewOp a b = viewOp b a
  | .hole, .hole => rfl
  | .hole, .empty | .hole, .leaf _ | .hole, .branch _ _
  | .empty, .hole | .leaf _, .hole | .branch _ _, .hole => rfl
  | .empty, .empty => rfl
  | .leaf s1, .leaf s2 => by
    simp only [viewOp]
    by_cases h : s1 = s2
    · subst h; simp
    · have h' : s2 ≠ s1 := fun e => h e.symm
      simp [h, h']
  | .branch l1 r1, .branch l2 r2 => by
    simp only [viewOp, viewOp_comm l1 l2, viewOp_comm r1 r2]
  | .empty, .leaf _ | .empty, .branch _ _
  | .leaf _, .empty | .leaf _, .branch _ _
  | .branch _ _, .empty | .branch _ _, .leaf _ => rfl

@[simp] theorem viewOp_hole_left (v : UmemView) : viewOp .hole v = some v := by
  cases v <;> rfl

@[simp] theorem viewOp_hole_right (v : UmemView) : viewOp v .hole = some v := by
  cases v <;> rfl

theorem viewOp_assoc :
    ∀ a b c : UmemView,
      (viewOp a b).bind (fun ab => viewOp ab c) =
      (viewOp b c).bind (fun bc => viewOp a bc)
  | .hole, b, c => by simp
  | a, .hole, c => by simp
  | a, b, .hole => by cases h : viewOp a b <;> simp [h]
  | .empty, .empty, .empty => rfl
  | .leaf s1, .leaf s2, .leaf s3 => by
    simp only [viewOp]
    by_cases h12 : s1 = s2 ∧ isDuplicableLeaf s1 = true
    · rcases h12 with ⟨rfl, hd⟩
      by_cases h13 : s1 = s3
      · subst h13; simp [viewOp, hd]
      · simp [viewOp, hd, h13]
    · simp only [h12, ↓reduceIte, Option.bind_none]
      by_cases h23 : s2 = s3 ∧ isDuplicableLeaf s2 = true
      · rcases h23 with ⟨rfl, hd2⟩
        simp only [hd2, and_self, ↓reduceIte, Option.bind_some]
        have : ¬ (s1 = s2 ∧ isDuplicableLeaf s1 = true) := h12
        simp [viewOp, this]
      · simp [h23]
  | .branch l1 r1, .branch l2 r2, .branch l3 r3 => by
    have ihl := viewOp_assoc l1 l2 l3
    have ihr := viewOp_assoc r1 r2 r3
    have hL :
        (viewOp (.branch l1 r1) (.branch l2 r2)).bind (fun ab => viewOp ab (.branch l3 r3)) =
        match (viewOp l1 l2).bind (fun l => viewOp l l3),
              (viewOp r1 r2).bind (fun r => viewOp r r3) with
        | some l, some r => some (.branch l r)
        | _, _ => none := by
      simp only [viewOp]
      cases viewOp l1 l2 <;> cases viewOp r1 r2 <;> simp [viewOp]
    have hR :
        (viewOp (.branch l2 r2) (.branch l3 r3)).bind (fun bc => viewOp (.branch l1 r1) bc) =
        match (viewOp l2 l3).bind (fun l => viewOp l1 l),
              (viewOp r2 r3).bind (fun r => viewOp r1 r) with
        | some l, some r => some (.branch l r)
        | _, _ => none := by
      simp only [viewOp]
      cases viewOp l2 l3 <;> cases viewOp r2 r3 <;> simp [viewOp]
    rw [hL, hR, ihl, ihr]
  | .empty, .empty, .leaf _ | .empty, .empty, .branch _ _
  | .empty, .leaf _, .empty | .empty, .leaf _, .leaf _ | .empty, .leaf _, .branch _ _
  | .empty, .branch _ _, .empty | .empty, .branch _ _, .leaf _ | .empty, .branch _ _, .branch _ _
  | .leaf _, .empty, .empty | .leaf _, .empty, .leaf _ | .leaf _, .empty, .branch _ _
  | .leaf _, .leaf _, .empty | .leaf _, .leaf _, .branch _ _
  | .leaf _, .branch _ _, .empty | .leaf _, .branch _ _, .leaf _ | .leaf _, .branch _ _, .branch _ _
  | .branch _ _, .empty, .empty | .branch _ _, .empty, .leaf _ | .branch _ _, .empty, .branch _ _
  | .branch _ _, .leaf _, .empty | .branch _ _, .leaf _, .leaf _ | .branch _ _, .leaf _, .branch _ _
  | .branch _ _, .branch _ _, .empty | .branch _ _, .branch _ _, .leaf _ => by
    simp [viewOp]
    try (split <;> simp [viewOp])
    try (cases viewOp _ _ <;> cases viewOp _ _ <;> simp [viewOp])

/-- `eraseBlinds` is a strict PCM homomorphism `(UmemTree, pcmOp H) → (UmemView, viewOp)`. -/
theorem eraseBlinds_hom (H : UmemHash) :
    ∀ {a b ab : UmemTree}, pcmOp H a b = some ab →
      viewOp (eraseBlinds a) (eraseBlinds b) = some (eraseBlinds ab)
  | .blindSibling _, b, ab, hop => by
    simp only [pcmOp_blind_left] at hop
    split at hop
    · cases hop; cases b <;> rfl
    · cases hop
  | .empty, .blindSibling _, ab, hop
  | .leaf _, .blindSibling _, ab, hop
  | .branch _ _, .blindSibling _, ab, hop => by
    simp only [pcmOp_blind_right] at hop
    split at hop
    · cases hop; rfl
    · cases hop
  | .empty, .empty, ab, hop => by
    simp only [pcmOp, Option.some.injEq] at hop; subst hop; rfl
  | .leaf s1, .leaf s2, ab, hop => by
    simp only [pcmOp] at hop
    split at hop
    · rename_i h
      rcases h with ⟨rfl, hd⟩
      cases hop
      simp [eraseBlinds, viewOp, hd]
    · cases hop
  | .branch l1 r1, .branch l2 r2, ab, hop => by
    simp only [pcmOp] at hop
    cases hl : pcmOp H l1 l2 with
    | none => simp [hl] at hop
    | some l =>
      cases hr : pcmOp H r1 r2 with
      | none => simp [hl, hr] at hop
      | some r =>
        simp only [hl, hr, Option.some.injEq] at hop
        subst hop
        simp [eraseBlinds, viewOp, eraseBlinds_hom H hl, eraseBlinds_hom H hr]
  | .empty, .leaf _, _, hop | .empty, .branch _ _, _, hop
  | .leaf _, .empty, _, hop | .leaf _, .branch _ _, _, hop
  | .branch _ _, .empty, _, hop | .branch _ _, .leaf _, _, hop => by
    simp [pcmOp] at hop

/-- **Key Invariance (`eraseBlinds_reanchorFrame`):** re-anchoring a frame along `pActive` leaves
its hash-erased spatial ownership view **strictly identical**! -/
theorem eraseBlinds_reanchorFrame (H : UmemHash) :
    ∀ {pActive : BitPrefix} {f a' f' : UmemTree},
      reanchorFrame H pActive f a' = some f' →
      eraseBlinds f' = eraseBlinds f
  | _, .blindSibling _, _, _, hre => by
    simp only [reanchorFrame, Option.some.injEq] at hre
    subst hre; rfl
  | [], .empty, _, _, hre | [], .leaf _, _, _, hre | [], .branch _ _, _, _, hre => by
    simp [reanchorFrame] at hre
  | false :: _, .empty, _, _, hre | false :: _, .leaf _, _, _, hre
  | true :: _, .empty, _, _, hre | true :: _, .leaf _, _, _, hre => by
    simp [reanchorFrame] at hre
  | false :: rest, .branch fl fr, a', f', hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => simp [reanchorFrame] at hre
    | branch al' ar' =>
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fl', hfl', rfl⟩ := hre
      simp [eraseBlinds, eraseBlinds_reanchorFrame H hfl']
  | true :: rest, .branch fl fr, a', f', hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => simp [reanchorFrame] at hre
    | branch al' ar' =>
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fr', hfr', rfl⟩ := hre
      simp [eraseBlinds, eraseBlinds_reanchorFrame H hfr']

/-- Strict unmodified-frame `FramePreservingUpdate` on hash-erased `UmemView`. -/
def ViewFPU (va va' : UmemView) : Prop :=
  ∀ vf : UmemView, (viewOp va vf).isSome = true → ∃ vaf' : UmemView, viewOp va' vf = some vaf'

/-- On hash-erased spatial views (`UmemView`), mutating any exclusive leaf induces a **literal
unmodified-frame** `ViewFPU`! -/
theorem exclusive_leaf_view_strict_fpu :
    ∀ (pActive : BitPrefix) (a a' : UmemTree) (sOld sNew : UmemLeaf),
      isDuplicableLeaf sOld = false →
      a.getAt pActive = some (.leaf sOld) →
      a.setAt pActive (.leaf sNew) = some a' →
      ViewFPU (eraseBlinds a) (eraseBlinds a')
  | [], a, a', sOld, sNew, hnd, hGet, hSet => by
    simp only [UmemTree.getAt_nil, Option.some.injEq] at hGet
    simp only [UmemTree.setAt_nil, Option.some.injEq] at hSet
    subst hGet; subst hSet
    intro vf hcompat
    cases vf with
    | hole => exact ⟨.leaf sNew, rfl⟩
    | empty | branch _ _ => simp [eraseBlinds, viewOp] at hcompat
    | leaf _ => simp [eraseBlinds, viewOp, hnd] at hcompat
  | bit :: rest, a, a', sOld, sNew, hnd, hGet, hSet => by
    cases a with
    | empty | leaf _ | blindSibling _ => simp at hGet
    | branch al ar =>
      intro vf hcompat
      cases vf with
      | hole => exact ⟨eraseBlinds a', by cases a' <;> rfl⟩
      | empty | leaf _ => simp [eraseBlinds, viewOp] at hcompat
      | branch vfl vfr =>
        simp only [eraseBlinds, viewOp] at hcompat
        cases hl : viewOp (eraseBlinds al) vfl with
        | none => simp [hl] at hcompat
        | some vbl =>
          cases hr : viewOp (eraseBlinds ar) vfr with
          | none => simp [hl, hr] at hcompat
          | some vbr =>
            cases bit with
            | false =>
              simp only [UmemTree.setAt_branch_false, Option.map_eq_some_iff] at hSet
              obtain ⟨al', hal', rfl⟩ := hSet
              obtain ⟨vbl', hvbl'⟩ :=
                exclusive_leaf_view_strict_fpu rest al al' sOld sNew hnd hGet hal' vfl (by simp [hl])
              exact ⟨.branch vbl' vbr, by simp [eraseBlinds, viewOp, hvbl', hr]⟩
            | true =>
              simp only [UmemTree.setAt_branch_true, Option.map_eq_some_iff] at hSet
              obtain ⟨ar', har', rfl⟩ := hSet
              obtain ⟨vbr', hvbr'⟩ :=
                exclusive_leaf_view_strict_fpu rest ar ar' sOld sNew hnd hGet har' vfr (by simp [hr])
              exact ⟨.branch vbl vbr', by simp [eraseBlinds, viewOp, hl, hvbr']⟩

/-- Corollary: `applyRwTwistStep` induces a literal unmodified-frame `ViewFPU` on `UmemView`. -/
theorem applyRwTwistStep_view_strict_fpu (pActive : BitPrefix) (lw : Nat)
    (cOld cNew : Digest50) (a a' : UmemTree)
    (hStep : applyRwTwistStep a pActive lw cOld cNew = some a') :
    ViewFPU (eraseBlinds a) (eraseBlinds a') := by
  unfold applyRwTwistStep at hStep
  cases hg : a.getAt pActive with
  | none => simp [hg] at hStep
  | some sub =>
    cases sub with
    | empty | blindSibling _ | branch _ _ => simp [hg] at hStep
    | leaf s =>
      cases s with
      | rwTwistPage lw0 c0 =>
        simp only [hg] at hStep
        split at hStep
        · rename_i heq
          rcases heq with ⟨rfl, rfl⟩
          exact exclusive_leaf_view_strict_fpu pActive a a'
            (.rwTwistPage lw0 c0) (.rwTwistPage lw0 cNew) rfl hg hStep
        · cases hStep
      | roShoutPage _ _ | confluentJoin _ | saltedSparseMap _ | sealedRegion _ _ =>
        simp [hg] at hStep

/-- **Negative Tooth (`tooth_roShout_mutation_not_frame_preserving`):**
Because `roShoutPage` is duplicable across frames, mutating `cOld → cNew` (`cNew ≠ cOld`) is
NEVER frame-preserving under `pcmOp`, `reanchorFrame`, OR hash-erased `viewOp`! -/
#tooth tooth_roShout_mutation_not_frame_preserving :
    ∀ (H : UmemHash) (lw : Nat) (cOld cNew : Digest50),
      cNew ≠ cOld →
      let a := UmemTree.leaf (.roShoutPage lw cOld)
      let a' := UmemTree.leaf (.roShoutPage lw cNew)
      pcmOp H a a = some a ∧
      pcmOp H a' a = none ∧
      reanchorFrame H [] a a' = none ∧
      viewOp (eraseBlinds a') (eraseBlinds a) = none := by
  intro H lw cOld cNew hne a a'
  refine ⟨pcmOp_roShout_dup H lw cOld, ?_, rfl, ?_⟩
  · simp [a, a', pcmOp, hne]
  · simp [a, a', eraseBlinds, viewOp, hne]

/-! ### Semantic Hoare Triples and the Semantic Frame Rule -/

/-- Fault-avoiding (total-safety) semantic Hoare triple `{P} step {Q}` on `UmemTree`. -/
def htriple (H : UmemHash) (P : UPred H) (step : UmemTree → Option UmemTree) (Q : UPred H) : Prop :=
  ∀ t : UmemTree, P.holds t → ∃ t' : UmemTree, step t = some t' ∧ Q.holds t'

/-- Any `htriple` also entails partial correctness for deterministic `step`. -/
theorem htriple_partial {H : UmemHash} {P Q : UPred H} {step : UmemTree → Option UmemTree}
    (h : htriple H P step Q) {t t' : UmemTree} (hP : P.holds t) (hStep : step t = some t') :
    Q.holds t' := by
  obtain ⟨t'', hStep'', hQ''⟩ := h t hP
  rw [hStep] at hStep''
  cases hStep''
  exact hQ''

/-- Frame-safety at `pActive`: `R` is invariant under Merkle re-anchoring of blind sibling digests
along `pActive` (i.e., `R` does not pin the Merkle root hash of the mutated active spine). -/
def FrameSafeAt (H : UmemHash) (pActive : BitPrefix) (R : UPred H) : Prop :=
  ∀ f a' f' : UmemTree,
    OffPathAligned H pActive f a' →
    reanchorFrame H pActive f a' = some f' →
    R.holds f → R.holds f'

/-- A predicate that depends solely on spatial ownership (`eraseBlinds`) and never on the digest
payload of `blindSibling` nodes. -/
def SpatialOnly {H : UmemHash} (R : UPred H) : Prop :=
  ∀ t1 t2 : UmemTree, eraseBlinds t1 = eraseBlinds t2 → R.holds t1 → R.holds t2

/-- Every `SpatialOnly` predicate is automatically `FrameSafeAt H pActive` for EVERY `pActive`. -/
theorem spatialOnly_frameSafeAt {H : UmemHash} {R : UPred H}
    (hSp : SpatialOnly R) (pActive : BitPrefix) : FrameSafeAt H pActive R :=
  fun f _ f' _ hre hRf => hSp f f' (eraseBlinds_reanchorFrame H hre).symm hRf

/-- Helper: `getAt` returning a `.leaf` depends only on `eraseBlinds`. -/
theorem getAt_leaf_of_eraseBlinds_eq :
    ∀ {p : BitPrefix} {t1 t2 : UmemTree} {s : UmemLeaf},
      eraseBlinds t1 = eraseBlinds t2 →
      t1.getAt p = some (.leaf s) →
      t2.getAt p = some (.leaf s)
  | [], t1, t2, s, heq, hget => by
    simp only [UmemTree.getAt_nil, Option.some.injEq] at hget
    subst hget
    cases t2 <;> simp [eraseBlinds] at heq
    subst heq; rfl
  | bit :: rest, t1, t2, s, heq, hget => by
    cases t1 with
    | empty | leaf _ | blindSibling _ => simp at hget
    | branch l1 r1 =>
      cases t2 with
      | empty | leaf _ | blindSibling _ => simp [eraseBlinds] at heq
      | branch l2 r2 =>
        simp only [eraseBlinds, UmemView.branch.injEq] at heq
        cases bit with
        | false => exact getAt_leaf_of_eraseBlinds_eq (p := rest) heq.1 hget
        | true => exact getAt_leaf_of_eraseBlinds_eq (p := rest) heq.2 hget

theorem ownsRwTwist_spatialOnly (H : UmemHash) (p : BitPrefix) (lw : Nat) (c : Digest50) :
    SpatialOnly (UPred.ownsRwTwist H p lw c) :=
  fun _ _ heq h => getAt_leaf_of_eraseBlinds_eq heq h

theorem holdsRoShout_spatialOnly (H : UmemHash) (p : BitPrefix) (lw : Nat) (c : Digest50) :
    SpatialOnly (UPred.holdsRoShout H p lw c) :=
  fun _ _ heq h => getAt_leaf_of_eraseBlinds_eq heq h

theorem ownsConfluent_spatialOnly (H : UmemHash) (p : BitPrefix) (d : Digest50) :
    SpatialOnly (UPred.ownsConfluent H p d) :=
  fun _ _ heq h => getAt_leaf_of_eraseBlinds_eq heq h

/-- Any `atPrefix pFrame Q` with `BitPrefix.Disjoint pActive pFrame` is `FrameSafeAt H pActive`
(even if `Q` itself inspects `sFrame.root H`!), because `pFrame` is bit-for-bit untouched. -/
theorem atPrefix_disjoint_frameSafeAt {H : UmemHash} {pActive pFrame : BitPrefix}
    (hdis : BitPrefix.Disjoint pActive pFrame) (Q : UPred H) :
    FrameSafeAt H pActive (UPred.atPrefix pFrame Q) := by
  intro f a' f' _ hre ⟨sub, hget, hQ⟩
  exact ⟨sub, (reanchorFrame_preserves_disjoint H hdis hre).trans hget, hQ⟩

theorem frameSafeAt_and {H : UmemHash} {pActive : BitPrefix} {R1 R2 : UPred H}
    (h1 : FrameSafeAt H pActive R1) (h2 : FrameSafeAt H pActive R2) :
    FrameSafeAt H pActive (UPred.and R1 R2) :=
  fun f a' f' hal hre h => ⟨h1 f a' f' hal hre h.1, h2 f a' f' hal hre h.2⟩

theorem frameSafeAt_or {H : UmemHash} {pActive : BitPrefix} {R1 R2 : UPred H}
    (h1 : FrameSafeAt H pActive R1) (h2 : FrameSafeAt H pActive R2) :
    FrameSafeAt H pActive (UPred.or R1 R2) :=
  fun f a' f' hal hre h =>
    h.elim (fun ha => .inl (h1 f a' f' hal hre ha)) (fun hb => .inr (h2 f a' f' hal hre hb))

theorem frameSafeAt_pers {H : UmemHash} {pActive : BitPrefix} {R : UPred H}
    (h : FrameSafeAt H pActive R) :
    FrameSafeAt H pActive (UPred.pers R) :=
  fun f a' f' hal hre hR =>
    h (pcmCore H f) a' (pcmCore H f') (offPathAligned_pcmCore H hal) (reanchorFrame_comm_pcmCore H hre) hR

/-- Splitting a re-anchored frame across `pcmOp H f1 f2 = some f`: whenever `f` is off-path aligned
with `a'` and re-anchors to `f'`, both halves `f1` and `f2` are off-path aligned and re-anchor
cleanly to `f1'` and `f2'` composing to `f'` (zero hash-injectivity assumptions!). -/
theorem reanchorFrame_split (H : UmemHash) :
    ∀ {pActive : BitPrefix} {f1 f2 f a' f' : UmemTree},
      pcmOp H f1 f2 = some f →
      OffPathAligned H pActive f a' →
      reanchorFrame H pActive f a' = some f' →
      ∃ f1' f2' : UmemTree,
        OffPathAligned H pActive f1 a' ∧
        OffPathAligned H pActive f2 a' ∧
        reanchorFrame H pActive f1 a' = some f1' ∧
        reanchorFrame H pActive f2 a' = some f2' ∧
        pcmOp H f1' f2' = some f'
  | pActive, f1, f2, .blindSibling _, a', f', hop, _, hre => by
    simp only [reanchorFrame_blind, Option.some.injEq] at hre
    subst hre
    cases f1 with
    | blindSibling h1 =>
      cases f2 with
      | blindSibling h2 =>
        exact ⟨.blindSibling (a'.root H), .blindSibling (a'.root H),
          offPathAligned_blind H pActive h1 a', offPathAligned_blind H pActive h2 a',
          reanchorFrame_blind H pActive h1 a', reanchorFrame_blind H pActive h2 a', by simp⟩
      | empty | leaf _ | branch _ _ =>
        simp only [pcmOp_blind_left] at hop
        split at hop <;> cases hop
    | empty =>
      cases f2 with
      | blindSibling _ => simp only [pcmOp_blind_right] at hop; split at hop <;> cases hop
      | empty | leaf _ | branch _ _ => simp [pcmOp] at hop
    | leaf _ =>
      cases f2 with
      | blindSibling _ => simp only [pcmOp_blind_right] at hop; split at hop <;> cases hop
      | empty | branch _ _ => simp [pcmOp] at hop
      | leaf _ => simp only [pcmOp] at hop; split at hop <;> cases hop
    | branch l1 r1 =>
      cases f2 with
      | blindSibling _ => simp only [pcmOp_blind_right] at hop; split at hop <;> cases hop
      | empty | leaf _ => simp [pcmOp] at hop
      | branch l2 r2 =>
        simp only [pcmOp] at hop
        cases hl : pcmOp H l1 l2 <;> cases hr : pcmOp H r1 r2 <;> simp [hl, hr] at hop
  | [], _, _, .empty, _, _, _, hal, _
  | [], _, _, .leaf _, _, _, _, hal, _
  | [], _, _, .branch _ _, _, _, _, hal, _ => False.elim hal
  | _ :: _, _, _, .empty, _, _, _, hal, _
  | _ :: _, _, _, .leaf _, _, _, _, hal, _ => by cases ‹Bool› <;> exact False.elim hal
  | false :: rest, f1, f2, .branch fl fr, a', f', hop, hal, hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => exact False.elim hal
    | branch al' ar' =>
      have hroot : f'.root H = (UmemTree.branch al' ar').root H :=
        offPathAligned_root_eq H hal hre
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fl', hfl', rfl⟩ := hre
      cases f1 with
      | blindSibling _ =>
        simp only [pcmOp_blind_left] at hop
        split at hop
        · cases hop
          refine ⟨.blindSibling ((UmemTree.branch al' ar').root H), .branch fl' fr,
            trivial, hal, rfl, by simp [reanchorFrame, hfl'], ?_⟩
          simp [pcmOp_blind_left, hroot]
        · cases hop
      | empty | leaf _ =>
        cases f2 <;> simp [pcmOp] at hop
        all_goals (split at hop <;> cases hop)
      | branch fl1 fr1 =>
        cases f2 with
        | blindSibling _ =>
          simp only [pcmOp_blind_right] at hop
          split at hop
          · cases hop
            refine ⟨.branch fl' fr, .blindSibling ((UmemTree.branch al' ar').root H),
              hal, trivial, by simp [reanchorFrame, hfl'], rfl, ?_⟩
            simp [pcmOp_blind_right, hroot]
          · cases hop
        | empty | leaf _ => simp [pcmOp] at hop
        | branch fl2 fr2 =>
          simp only [pcmOp] at hop
          cases hl : pcmOp H fl1 fl2 with
          | none => simp [hl] at hop
          | some fl0 =>
            cases hr : pcmOp H fr1 fr2 with
            | none => simp [hl, hr] at hop
            | some fr0 =>
              simp only [hl, hr, Option.some.injEq, UmemTree.branch.injEq] at hop
              rcases hop with ⟨rfl, rfl⟩
              obtain ⟨fl1', fl2', hal1, hal2, hre1, hre2, hopL⟩ :=
                reanchorFrame_split H hl hal.2 hfl'
              obtain ⟨hr1, hr2⟩ := pcmOp_root_preserved H hr
              refine ⟨.branch fl1' fr1, .branch fl2' fr2,
                ⟨hr1.symm.trans hal.1, hal1⟩, ⟨hr2.symm.trans hal.1, hal2⟩,
                by simp [reanchorFrame, hre1], by simp [reanchorFrame, hre2],
                by simp [pcmOp, hopL, hr]⟩
  | true :: rest, f1, f2, .branch fl fr, a', f', hop, hal, hre => by
    cases a' with
    | empty | leaf _ | blindSibling _ => exact False.elim hal
    | branch al' ar' =>
      have hroot : f'.root H = (UmemTree.branch al' ar').root H :=
        offPathAligned_root_eq H hal hre
      simp only [reanchorFrame, Option.map_eq_some_iff] at hre
      obtain ⟨fr', hfr', rfl⟩ := hre
      cases f1 with
      | blindSibling _ =>
        simp only [pcmOp_blind_left] at hop
        split at hop
        · cases hop
          refine ⟨.blindSibling ((UmemTree.branch al' ar').root H), .branch fl fr',
            trivial, hal, rfl, by simp [reanchorFrame, hfr'], ?_⟩
          simp [pcmOp_blind_left, hroot]
        · cases hop
      | empty | leaf _ =>
        cases f2 <;> simp [pcmOp] at hop
        all_goals (split at hop <;> cases hop)
      | branch fl1 fr1 =>
        cases f2 with
        | blindSibling _ =>
          simp only [pcmOp_blind_right] at hop
          split at hop
          · cases hop
            refine ⟨.branch fl fr', .blindSibling ((UmemTree.branch al' ar').root H),
              hal, trivial, by simp [reanchorFrame, hfr'], rfl, ?_⟩
            simp [pcmOp_blind_right, hroot]
          · cases hop
        | empty | leaf _ => simp [pcmOp] at hop
        | branch fl2 fr2 =>
          simp only [pcmOp] at hop
          cases hl : pcmOp H fl1 fl2 with
          | none => simp [hl] at hop
          | some fl0 =>
            cases hr : pcmOp H fr1 fr2 with
            | none => simp [hl, hr] at hop
            | some fr0 =>
              simp only [hl, hr, Option.some.injEq, UmemTree.branch.injEq] at hop
              rcases hop with ⟨rfl, rfl⟩
              obtain ⟨fr1', fr2', hal1, hal2, hre1, hre2, hopR⟩ :=
                reanchorFrame_split H hr hal.2 hfr'
              obtain ⟨hl1, hl2⟩ := pcmOp_root_preserved H hl
              refine ⟨.branch fl1 fr1', .branch fl2 fr2',
                ⟨hl1.symm.trans hal.1, hal1⟩, ⟨hl2.symm.trans hal.1, hal2⟩,
                by simp [reanchorFrame, hre1], by simp [reanchorFrame, hre2],
                by simp [pcmOp, hl, hopR]⟩

/-- `FrameSafeAt H pActive` is closed under separating conjunction `sep`! -/
theorem frameSafeAt_sep {H : UmemHash} {pActive : BitPrefix} {R1 R2 : UPred H}
    (h1 : FrameSafeAt H pActive R1) (h2 : FrameSafeAt H pActive R2) :
    FrameSafeAt H pActive (UPred.sep R1 R2) := by
  intro f a' f' hal hre ⟨f1, f2, hop, hR1, hR2⟩
  obtain ⟨f1', f2', hal1, hal2, hre1, hre2, hop'⟩ := reanchorFrame_split H hop hal hre
  exact ⟨f1', f2', hop', h1 f1 a' f1' hal1 hre1 hR1, h2 f2 a' f2' hal2 hre2 hR2⟩

/-! ### Local Action & Semantic Frame Rule -/

/-- A step `step : UmemTree → Option UmemTree` is a **localized action at `pActive`** when any
successful step `step a = some a'` composes with every compatible frame `f` (`pcmOp H a f = some full`)
by re-anchoring `f` along `pActive` (with `OffPathAligned H pActive f a'`) and producing the
composed post-state `step full = some full'`. -/
def LocalActionAt (H : UmemHash) (pActive : BitPrefix)
    (step : UmemTree → Option UmemTree) : Prop :=
  ∀ a a' f full : UmemTree,
    step a = some a' →
    pcmOp H a f = some full →
    ∃ f' full' : UmemTree,
      OffPathAligned H pActive f a' ∧
      reanchorFrame H pActive f a' = some f' ∧
      step full = some full' ∧
      pcmOp H a' f' = some full'

/-- **`applyRwTwistStep` is a localized action at `pActive`.** -/
theorem applyRwTwistStep_localAction (H : UmemHash) (pActive : BitPrefix)
    (lw : Nat) (cOld cNew : Digest50) :
    LocalActionAt H pActive (fun t => applyRwTwistStep t pActive lw cOld cNew) := by
  intro a a' f full hStep hop
  unfold applyRwTwistStep at hStep
  cases hg : a.getAt pActive with
  | none => simp [hg] at hStep
  | some sub =>
    cases sub with
    | empty | blindSibling _ | branch _ _ => simp [hg] at hStep
    | leaf s =>
      cases s with
      | rwTwistPage lw0 c0 =>
        simp only [hg] at hStep
        split at hStep
        · rename_i heq
          rcases heq with ⟨rfl, rfl⟩
          obtain ⟨a'', f', full', hSetA'', hAlign, hReanch, hSetFull, hop', _, _⟩ :=
            exclusive_leaf_update_reanchored H pActive a f full
              (.rwTwistPage lw0 c0) (.rwTwistPage lw0 cNew) rfl hg hop
          rw [hStep] at hSetA''
          cases hSetA''
          have hGetFull : full.getAt pActive = some (.leaf (.rwTwistPage lw0 c0)) :=
            pcmLe_getAt_leaf H ⟨f, hop⟩ hg
          refine ⟨f', full', hAlign, hReanch, ?_, hop'⟩
          simp [applyRwTwistStep, hGetFull, hSetFull]
        · cases hStep
      | roShoutPage _ _ | confluentJoin _ | saltedSparseMap _ | sealedRegion _ _ =>
        simp [hg] at hStep

/-- Apply a `@confluent` join transition (`Modality.IConfluent` carrier digest update) at an
opened `confluentJoin` leaf at `pConf`. -/
def applyConfluentJoinStep (t : UmemTree) (pConf : BitPrefix)
    (oldDigest newDigest : Digest50) : Option UmemTree :=
  match t.getAt pConf with
  | some (.leaf (.confluentJoin d)) =>
    if d = oldDigest then t.setAt pConf (.leaf (.confluentJoin newDigest)) else none
  | _ => none

/-- Every localized `@confluent` join transition is a `LocalActionAt H pConf`. -/
theorem applyConfluentJoinStep_localAction (H : UmemHash) (pConf : BitPrefix)
    (oldDigest newDigest : Digest50) :
    LocalActionAt H pConf (fun t => applyConfluentJoinStep t pConf oldDigest newDigest) := by
  intro a a' f full hStep hop
  unfold applyConfluentJoinStep at hStep
  cases hg : a.getAt pConf with
  | none => simp [hg] at hStep
  | some sub =>
    cases sub with
    | empty | blindSibling _ | branch _ _ => simp [hg] at hStep
    | leaf s =>
      cases s with
      | confluentJoin d0 =>
        simp only [hg] at hStep
        split at hStep
        · rename_i heq
          subst heq
          obtain ⟨a'', f', full', hSetA'', hAlign, hReanch, hSetFull, hop', _, _⟩ :=
            exclusive_leaf_update_reanchored H pConf a f full
              (.confluentJoin d0) (.confluentJoin newDigest) rfl hg hop
          rw [hStep] at hSetA''
          cases hSetA''
          have hGetFull : full.getAt pConf = some (.leaf (.confluentJoin d0)) :=
            pcmLe_getAt_leaf H ⟨f, hop⟩ hg
          refine ⟨f', full', hAlign, hReanch, ?_, hop'⟩
          simp [applyConfluentJoinStep, hGetFull, hSetFull]
        · cases hStep
      | rwTwistPage _ _ | roShoutPage _ _ | saltedSparseMap _ | sealedRegion _ _ =>
        simp [hg] at hStep

/-- **Atomic `rwTwistPage` Hoare Triple (`htriple_rwTwist_step`):**
`{ pActive ↦_rw (lw, cOld) } applyRwTwistStep pActive lw cOld cNew { pActive ↦_rw (lw, cNew) }`. -/
theorem htriple_rwTwist_step (H : UmemHash) (pActive : BitPrefix)
    (lw : Nat) (cOld cNew : Digest50) :
    htriple H (UPred.ownsRwTwist H pActive lw cOld)
      (fun t => applyRwTwistStep t pActive lw cOld cNew)
      (UPred.ownsRwTwist H pActive lw cNew) := by
  intro t hGet
  have hGet' : t.getAt pActive = some (.leaf (.rwTwistPage lw cOld)) := hGet
  obtain ⟨t', hSet⟩ := UmemTree.setAt_isSome_of_getAt t pActive (.leaf (.rwTwistPage lw cNew))
    (by simp [hGet'])
  refine ⟨t', ?_, UmemTree.getAt_setAt_same hSet⟩
  simp [applyRwTwistStep, hGet', hSet]

/-- **Semantic Frame Rule (`htriple_frame_rule`):**
For ANY localized action `step` at `pActive` and ANY `FrameSafeAt H pActive R` (automatically
satisfied by every `SpatialOnly` predicate, every `atPrefix pFrame Q` with `pActive ⊥ pFrame`,
and closed under `sep`, `pers`, `and`, `or`), `{P} step {Q}` lifts directly to `{P * R} step {Q * R}`! -/
theorem htriple_frame_rule (H : UmemHash) (pActive : BitPrefix)
    (step : UmemTree → Option UmemTree)
    (hLocal : LocalActionAt H pActive step)
    (P Q R : UPred H)
    (hFrameSafe : FrameSafeAt H pActive R)
    (hTriple : htriple H P step Q) :
    htriple H (UPred.sep P R) step (UPred.sep Q R) := by
  intro full ⟨a, f, hop, hPa, hRf⟩
  obtain ⟨a', hStepA, hQa'⟩ := hTriple a hPa
  obtain ⟨f', full', hAlign, hReanch, hStepFull, hop'⟩ := hLocal a a' f full hStepA hop
  exact ⟨full', hStepFull, a', f', hop', hQa', hFrameSafe f a' f' hAlign hReanch hRf⟩

/-- **Corollary (`htriple_rwTwist_frame`):** framing any `applyRwTwistStep` at `pActive` with any
disjoint-prefix predicate `atPrefix pFrame R` (or any `SpatialOnly` predicate). -/
theorem htriple_rwTwist_frame (H : UmemHash) (pActive pFrame : BitPrefix)
    (hdis : BitPrefix.Disjoint pActive pFrame)
    (lw : Nat) (cOld cNew : Digest50) (R : UPred H) :
    htriple H
      (UPred.sep (UPred.ownsRwTwist H pActive lw cOld) (UPred.atPrefix pFrame R))
      (fun t => applyRwTwistStep t pActive lw cOld cNew)
      (UPred.sep (UPred.ownsRwTwist H pActive lw cNew) (UPred.atPrefix pFrame R)) :=
  htriple_frame_rule H pActive _
    (applyRwTwistStep_localAction H pActive lw cOld cNew)
    _ _ _ (atPrefix_disjoint_frameSafeAt hdis R)
    (htriple_rwTwist_step H pActive lw cOld cNew)

/-- **Unrestricted Frame Rule for Strict-FPU / Root-Preserving Steps (`htriple_frame_rule_strict`):**
When a step preserves compatibility with unmodified frames (`∀ a a' f full, step a = some a' →
pcmOp H a f = some full → ∃ full', step full = some full' ∧ pcmOp H a' f = some full'`), the
Frame Rule holds for **EVERY** `R : UPred H` (even root-pinning predicates!). -/
theorem htriple_frame_rule_strict (H : UmemHash)
    (step : UmemTree → Option UmemTree)
    (hStrictLocal : ∀ a a' f full, step a = some a' → pcmOp H a f = some full →
      ∃ full', step full = some full' ∧ pcmOp H a' f = some full')
    (P Q R : UPred H) (hTriple : htriple H P step Q) :
    htriple H (UPred.sep P R) step (UPred.sep Q R) := by
  intro full ⟨a, f, hop, hPa, hRf⟩
  obtain ⟨a', hStepA, hQa'⟩ := hTriple a hPa
  obtain ⟨full', hStepFull, hop'⟩ := hStrictLocal a a' f full hStepA hop
  exact ⟨full', hStepFull, a', f, hop', hQa', hRf⟩

/-- **Negative Tooth (`tooth_unrestricted_frame_rule_refuted_by_root_pinning`):**
Without `FrameSafeAt` (allowing root-pinning `R := UPred.rootIs H oldRoot`), the unrestricted
Frame Rule FAILS for `applyRwTwistStep` whenever the new leaf digest changes the root! -/
#tooth tooth_unrestricted_frame_rule_refuted_by_root_pinning :
    ∀ (H : UmemHash) (lw : Nat) (cOld cNew : Digest50) (sExt : UmemTree),
      let oldLeaf := UmemTree.leaf (.rwTwistPage lw cOld)
      let newLeaf := UmemTree.leaf (.rwTwistPage lw cNew)
      let full := UmemTree.branch oldLeaf sExt
      let full' := UmemTree.branch newLeaf sExt
      full'.root H ≠ full.root H →
      let P := UPred.ownsRwTwist H [false] lw cOld
      let Q := UPred.ownsRwTwist H [false] lw cNew
      let R := UPred.rootIs H (full.root H)
      htriple H P (fun t => applyRwTwistStep t [false] lw cOld cNew) Q ∧
      (UPred.sep P R).holds full ∧
      applyRwTwistStep full [false] lw cOld cNew = some full' ∧
      ¬ (UPred.sep Q R).holds full' := by
  intro H lw cOld cNew sExt oldLeaf newLeaf full full' hne P Q R
  refine ⟨htriple_rwTwist_step H [false] lw cOld cNew, ?_, ?_, ?_⟩
  · refine ⟨.branch oldLeaf (.blindSibling (sExt.root H)),
      .branch (.blindSibling (oldLeaf.root H)) sExt, ?_, rfl, rfl⟩
    simp [full, pcmOp, pcmOp_blind_right, pcmOp_blind_left]
  · simp [full, full', oldLeaf, newLeaf, applyRwTwistStep]
  · rintro ⟨a', f', hop', _, hRf'⟩
    obtain ⟨_, hRootF⟩ := pcmOp_root_preserved H hop'
    exact hne (hRootF.trans hRf')

/-! ## 4. Exposing `Says` Under `*`, Locus Coercion, and `PreservesFloorReserve` -/

/-! ### 4.1 Scope Meet, Adjacent Budget Slices, and `combineGrant` -/

/-- Meet (intersection) of two `GrantScope`s: returns `some sm` iff the two scopes share a
non-empty target locus. -/
def scopeMeet : GrantScope → GrantScope → Option GrantScope
  | .any, s => some s
  | s, .any => some s
  | .bushel b1, .bushel b2 => if b1 = b2 then some (.bushel b1) else none
  | .bushel b1, .object b2 i2 => if b1 = b2 then some (.object b2 i2) else none
  | .object b1 i1, .bushel b2 => if b1 = b2 then some (.object b1 i1) else none
  | .object b1 i1, .object b2 i2 => if b1 = b2 ∧ i1 = i2 then some (.object b1 i1) else none

theorem scopeMeet_narrows {s1 s2 sm : GrantScope} (h : scopeMeet s1 s2 = some sm) :
    sm.narrows s1 = true ∧ sm.narrows s2 = true := by
  cases s1 <;> cases s2 <;> simp only [scopeMeet] at h
  all_goals first
    | (cases h; exact ⟨GrantScope.narrows_refl _, GrantScope.narrows_refl _⟩)
    | (cases h; simp [GrantScope.narrows])
    | (split at h
       · rename_i heq; cases h
         first
           | (subst heq; simp [GrantScope.narrows])
           | (rcases heq with ⟨rfl, rfl⟩; simp [GrantScope.narrows])
       · cases h)

theorem scopeMeet_of_covers {s1 s2 : GrantScope} {t : Target}
    (h1 : s1.covers t = true) (h2 : s2.covers t = true) :
    ∃ sm, scopeMeet s1 s2 = some sm ∧ sm.covers t = true := by
  cases s1 with
  | any =>
    exact ⟨s2, by cases s2 <;> rfl, h2⟩
  | «bushel» b1 =>
    cases s2 with
    | any => exact ⟨.bushel b1, rfl, h1⟩
    | «bushel» b2 =>
      simp only [GrantScope.covers, decide_eq_true_eq] at h1 h2
      have hb : b1 = b2 := h1.symm.trans h2
      exact ⟨.bushel b1, by simp [scopeMeet, hb], by simp [GrantScope.covers, h1]⟩
    | object b2 i2 =>
      simp only [GrantScope.covers, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      have hb : b1 = b2 := h1.symm.trans h2.1
      exact ⟨.object b2 i2, by simp [scopeMeet, hb], by simp [GrantScope.covers, h2]⟩
  | object b1 i1 =>
    cases s2 with
    | any => exact ⟨.object b1 i1, rfl, h1⟩
    | «bushel» b2 =>
      simp only [GrantScope.covers, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      have hb : b1 = b2 := h1.1.symm.trans h2
      exact ⟨.object b1 i1, by simp [scopeMeet, hb], by simp [GrantScope.covers, h1]⟩
    | object b2 i2 =>
      simp only [GrantScope.covers, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      have hb : b1 = b2 := h1.1.symm.trans h2.1
      have hi : i1 = i2 := h1.2.symm.trans h2.2
      exact ⟨.object b1 i1, by simp [scopeMeet, hb, hi], by simp [GrantScope.covers, h1]⟩

/-- Minimum of two 64-bit eras. -/
def minEra (e1 e2 : BitVec 64) : BitVec 64 :=
  if e1.toNat ≤ e2.toNat then e1 else e2

theorem le_minEra_iff (e e1 e2 : BitVec 64) :
    e.toNat ≤ (minEra e1 e2).toNat ↔ e.toNat ≤ e1.toNat ∧ e.toNat ≤ e2.toNat := by
  unfold minEra
  split <;> omega

/-- Two grants have **adjacent disjoint non-wrapping budget slices**: `[lo1, hi1)` and `[lo2, hi2)`
abut seamlessly without overlap (`hi1 = lo2 ∨ hi2 = lo1`) and their union stays below `2^64`. -/
def SlicesAdjacent (g1 g2 : AuthGrant) : Prop :=
  (g1.sliceHi = g2.sliceLo ∨ g2.sliceHi = g1.sliceLo) ∧
  g1.sliceHi < 2 ^ 64 ∧ g2.sliceHi < 2 ^ 64 ∧
  g1.cap.toNat + g2.cap.toNat < 2 ^ 64

instance (g1 g2 : AuthGrant) : Decidable (SlicesAdjacent g1 g2) := by
  unfold SlicesAdjacent; infer_instance

/-- Adjacent slices are strictly `SliceDisjoint`. -/
theorem SlicesAdjacent.toSliceDisjoint {g1 g2 : AuthGrant} (h : SlicesAdjacent g1 g2) :
    SliceDisjoint g1 g2 :=
  h.1.elim (fun e => .inl (Nat.le_of_eq e)) (fun e => .inr (Nat.le_of_eq e))

/-- Combine two compatible `AuthGrant`s with adjacent budget slices into a single `AuthGrant`:
- takes the meet of their scopes (never widening target authority);
- takes bitwise AND of `opsMask` (never escalating permitted operations);
- merges adjacent slices `[lo1, hi1)` and `[hi1, hi2)` into `[lo1, hi2)` with exact unit sum;
- takes the earlier `expiryEra` (`minEra`);
- preserves all third-party caveats from BOTH grants (`g1.caveats ++ g2.caveats`). -/
def combineGrant (g1 g2 : AuthGrant) : AuthGrant :=
  let mergedScope := (scopeMeet g1.scope g2.scope).getD g1.scope
  let mergedOffset := if g1.sliceHi = g2.sliceLo then g1.offset else g2.offset
  let mergedCap := g1.cap + g2.cap
  { root := g1.root
    holder := g1.holder
    scope := mergedScope
    opsMask := g1.opsMask &&& g2.opsMask
    offset := mergedOffset
    cap := mergedCap
    expiryEra := minEra g1.expiryEra g2.expiryEra
    caveats := g1.caveats ++ g2.caveats }

theorem combineGrant_cap_toNat {g1 g2 : AuthGrant} (hadj : SlicesAdjacent g1 g2) :
    (combineGrant g1 g2).cap.toNat = g1.cap.toNat + g2.cap.toNat := by
  simp only [combineGrant, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hadj.2.2.2

theorem combineGrant_slice_bounds {g1 g2 : AuthGrant} (hadj : SlicesAdjacent g1 g2) :
    ((g1.sliceHi = g2.sliceLo ∧
        (combineGrant g1 g2).sliceLo = g1.sliceLo ∧
        (combineGrant g1 g2).sliceHi = g2.sliceHi) ∨
     (g2.sliceHi = g1.sliceLo ∧
        (combineGrant g1 g2).sliceLo = g2.sliceLo ∧
        (combineGrant g1 g2).sliceHi = g1.sliceHi)) ∧
    (combineGrant g1 g2).sliceHi < 2 ^ 64 := by
  have hcap := combineGrant_cap_toNat hadj
  rcases hadj.1 with h12 | h21
  · have hlo : (combineGrant g1 g2).sliceLo = g1.sliceLo := by
      simp [combineGrant, AuthGrant.sliceLo, h12]
    have hhi : (combineGrant g1 g2).sliceHi = g2.sliceHi := by
      show (combineGrant g1 g2).offset.toNat + (combineGrant g1 g2).cap.toNat =
        g2.offset.toNat + g2.cap.toNat
      rw [hcap]
      simp only [combineGrant, h12, ↓reduceIte]
      simp only [AuthGrant.sliceHi, AuthGrant.sliceLo] at h12
      omega
    exact ⟨.inl ⟨h12, hlo, hhi⟩, by rw [hhi]; exact hadj.2.2.1⟩
  · by_cases h12 : g1.sliceHi = g2.sliceLo
    · have hlo : (combineGrant g1 g2).sliceLo = g1.sliceLo := by
        simp [combineGrant, AuthGrant.sliceLo, h12]
      have hhi : (combineGrant g1 g2).sliceHi = g2.sliceHi := by
        show (combineGrant g1 g2).offset.toNat + (combineGrant g1 g2).cap.toNat =
          g2.offset.toNat + g2.cap.toNat
        rw [hcap]
        simp only [combineGrant, h12, ↓reduceIte]
        simp only [AuthGrant.sliceHi, AuthGrant.sliceLo] at h12
        omega
      exact ⟨.inl ⟨h12, hlo, hhi⟩, by rw [hhi]; exact hadj.2.2.1⟩
    · have hlo : (combineGrant g1 g2).sliceLo = g2.sliceLo := by
        show (if g1.sliceHi = g2.sliceLo then g1.offset else g2.offset).toNat = g2.offset.toNat
        simp [h12]
      have hhi : (combineGrant g1 g2).sliceHi = g1.sliceHi := by
        show (combineGrant g1 g2).offset.toNat + (combineGrant g1 g2).cap.toNat =
          g1.offset.toNat + g1.cap.toNat
        rw [hcap]
        simp only [combineGrant, h12, ↓reduceIte]
        simp only [AuthGrant.sliceHi, AuthGrant.sliceLo] at h21
        omega
      exact ⟨.inr ⟨h21, hlo, hhi⟩, by rw [hhi]; exact hadj.2.1⟩

/-- **Exact Unit Conservation (`combineGrant_unitIn_exact`):**
combining two adjacent grants neither creates a single unowned unit nor drops any owned unit. -/
theorem combineGrant_unitIn_exact {g1 g2 : AuthGrant} (hadj : SlicesAdjacent g1 g2) (x : Nat) :
    (combineGrant g1 g2).unitIn x = g1.unitIn x + g2.unitIn x := by
  have hle1 := g1.sliceLo_le_sliceHi
  have hle2 := g2.sliceLo_le_sliceHi
  rcases (combineGrant_slice_bounds hadj).1 with ⟨h12, hlo, hhi⟩ | ⟨h21, hlo, hhi⟩
  · unfold AuthGrant.unitIn
    rw [hlo, hhi]
    split <;> split <;> split <;> omega
  · unfold AuthGrant.unitIn
    rw [hlo, hhi]
    split <;> split <;> split <;> omega

/-- **Attenuation Closure (`combineGrant_attenuates_parent`):**
If `g1` and `g2` both attenuate `parent`, have a compatible target scope meet, and have adjacent
budget slices, then `combineGrant g1 g2` ALSO attenuates `parent`! -/
theorem combineGrant_attenuates_parent {g1 g2 parent : AuthGrant} {sm : GrantScope}
    (ha1 : Attenuates g1 parent) (ha2 : Attenuates g2 parent)
    (hScope : scopeMeet g1.scope g2.scope = some sm)
    (hadj : SlicesAdjacent g1 g2) :
    Attenuates (combineGrant g1 g2) parent := by
  have hsn := scopeMeet_narrows hScope
  have hbounds := (combineGrant_slice_bounds hadj).1
  refine
    { root_eq := ha1.root_eq
      scope := by
        show ((scopeMeet g1.scope g2.scope).getD g1.scope).narrows parent.scope = true
        rw [hScope]
        exact GrantScope.narrows_trans hsn.1 ha1.scope
      mask := by
        show (g1.opsMask &&& g2.opsMask) &&& parent.opsMask = g1.opsMask &&& g2.opsMask
        rw [BitVec.and_assoc, ha2.mask]
      slice_lo := by
        rcases hbounds with ⟨_, hlo, _⟩ | ⟨_, hlo, _⟩
        · rw [hlo]; exact ha1.slice_lo
        · rw [hlo]; exact ha2.slice_lo
      slice_hi := by
        rcases hbounds with ⟨_, _, hhi⟩ | ⟨_, _, hhi⟩
        · rw [hhi]; exact ha2.slice_hi
        · rw [hhi]; exact ha1.slice_hi
      expiry := by
        show (minEra g1.expiryEra g2.expiryEra).toNat ≤ parent.expiryEra.toNat
        unfold minEra
        split
        · exact ha1.expiry
        · exact ha2.expiry
      caveats := fun cav hc => List.mem_append_left _ (ha1.caveats cav hc) }

theorem combineGrant_discharged {g1 g2 : AuthGrant} {holder : PrincipalId} {t : Target}
    {ds : List DischargeToken} {cd : Option Digest50}
    (h1 : g1.discharged holder t ds cd = true) (h2 : g2.discharged holder t ds cd = true) :
    (combineGrant g1 g2).discharged holder t ds cd = true := by
  unfold AuthGrant.discharged at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro cav hc
  rcases List.mem_append.mp hc with h1c | h2c
  · exact h1 cav h1c
  · exact h2 cav h2c

/-! ### 4.2 Semantic `SaysAt`, Exact `says_sep_combine`, and Locus Coercion -/

/-- Evaluation locus binding a `SaysAt` epistemic capability statement to an issuing principal,
a target object, the grant's authorized spatial prefix (`grantPrefix`), the evaluated prefix
(`evalPrefix`), a verified anchor era, and presented discharges. -/
structure AuthorityLocus where
  principal : PrincipalId
  target : Target
  grantPrefix : BitPrefix
  evalPrefix : BitPrefix
  evalEra : BitVec 64
  discharges : List DischargeToken := []
  callDigest : Option Digest50 := none
  deriving DecidableEq, Repr

/-- **Semantic `SaysAt (H : UmemHash) (locus : AuthorityLocus) (g : AuthGrant) (P : UPred H)`:**
Holds of `t : UmemTree` iff:
1. `g.root = locus.principal` (binds the issuing principal);
2. `g.scope` covers `locus.target`;
3. `BitPrefix.IsPrefix locus.grantPrefix locus.evalPrefix` (evaluated prefix lies inside grant's prefix scope);
4. `g`'s budget slice `[g.offset, g.offset + g.cap)` does not wrap 64-bit arithmetic;
5. `g` is live at `locus.evalEra` (`locus.evalEra.toNat ≤ g.expiryEra.toNat`);
6. every third-party caveat in `g.caveats` is discharged for `g.holder` on `locus.target`;
7. `locus.evalPrefix` resolves in `t` (`(t.getAt locus.evalPrefix).isSome = true`);
8. `P.holds t`.

All eight components are upward-closed under `pcmLe H`, making `SaysAt` a genuine `UPred H`! -/
def SaysAt (H : UmemHash) (locus : AuthorityLocus) (g : AuthGrant) (P : UPred H) : UPred H where
  holds t :=
    g.root = locus.principal ∧
    g.scope.covers locus.target = true ∧
    BitPrefix.IsPrefix locus.grantPrefix locus.evalPrefix ∧
    g.sliceHi < 2 ^ 64 ∧
    locus.evalEra.toNat ≤ g.expiryEra.toNat ∧
    g.discharged g.holder locus.target locus.discharges locus.callDigest = true ∧
    (t.getAt locus.evalPrefix).isSome = true ∧
    P.holds t
  mono {a b} hle h := by
    rcases h with ⟨hroot, hcov, hpre, hnw, hlive, hdis, hres, hP⟩
    cases hget : a.getAt locus.evalPrefix with
    | none => simp [hget] at hres
    | some sub =>
      obtain ⟨subB, hgetB, _⟩ := pcmLe_getAt H hle hget
      exact ⟨hroot, hcov, hpre, hnw, hlive, hdis, by simp [hgetB], P.mono hle hP⟩

/-- **Exact Side-Condition Theorem (`says_sep_combine`):**
`(SaysAt H locus g1 P) * (SaysAt H locus g2 Q) ⊢ SaysAt H locus (combineGrant g1 g2) (P * Q)`
holds whenever:
1. `g1.root = g2.root` (same issuing principal — also enforced by `combineGrant` preserving both roots);
2. `g1.holder = g2.holder` (same delegate holder);
3. `SlicesAdjacent g1 g2` (disjoint adjacent non-wrapping budget slices `[lo1..hi1)` and `[lo2..hi2)`).
(Common live era `locus.evalEra` and scope overlap at `locus.target` are enforced directly by the
shared `locus`; see `says_sep_combine_common_era` below for distinct evaluation eras `e1, e2`.) -/
theorem says_sep_combine (H : UmemHash) (locus : AuthorityLocus)
    (g1 g2 : AuthGrant) (P Q : UPred H)
    (hRoot : g1.root = g2.root)
    (hHolder : g1.holder = g2.holder)
    (hAdj : SlicesAdjacent g1 g2) :
    (combineGrant g1 g2).root = g1.root ∧
    (combineGrant g1 g2).root = g2.root ∧
    (combineGrant g1 g2).holder = g1.holder ∧
    (combineGrant g1 g2).holder = g2.holder ∧
    UPred.entails
      (UPred.sep (SaysAt H locus g1 P) (SaysAt H locus g2 Q))
      (SaysAt H locus (combineGrant g1 g2) (UPred.sep P Q)) := by
  refine ⟨rfl, hRoot, rfl, hHolder, ?_⟩
  intro t ⟨a, b, hop, h1, h2⟩
  rcases h1 with ⟨hroot1, hcov1, hpre1, _, hlive1, hdis1, hres1, hPa⟩
  rcases h2 with ⟨_, hcov2, _, _, hlive2, hdis2, _, hQb⟩
  obtain ⟨sm, hsm, hcovM⟩ := scopeMeet_of_covers hcov1 hcov2
  have hnwM : (combineGrant g1 g2).sliceHi < 2 ^ 64 := (combineGrant_slice_bounds hAdj).2
  have hliveM : locus.evalEra.toNat ≤ (combineGrant g1 g2).expiryEra.toNat :=
    (le_minEra_iff locus.evalEra g1.expiryEra g2.expiryEra).mpr ⟨hlive1, hlive2⟩
  have hdisM : (combineGrant g1 g2).discharged (combineGrant g1 g2).holder
      locus.target locus.discharges locus.callDigest = true := by
    have hdis2' : g2.discharged g1.holder locus.target locus.discharges locus.callDigest = true := by
      rw [hHolder]; exact hdis2
    exact combineGrant_discharged hdis1 hdis2'
  have hresT : (t.getAt locus.evalPrefix).isSome = true := by
    cases hgetA : a.getAt locus.evalPrefix with
    | none => simp [hgetA] at hres1
    | some subA =>
      obtain ⟨subT, hgetT, _⟩ := pcmLe_getAt H ⟨b, hop⟩ hgetA
      simp [hgetT]
  have hScopeM : (combineGrant g1 g2).scope.covers locus.target = true := by
    show ((scopeMeet g1.scope g2.scope).getD g1.scope).covers locus.target = true
    rw [hsm]; exact hcovM
  exact ⟨hroot1, hScopeM, hpre1, hnwM, hliveM, hdisM, hresT, a, b, hop, hPa, hQb⟩

/-- **Two-Era Common-Live-Era Variant (`says_sep_combine_common_era`):**
When the left and right `SaysAt` statements are evaluated at possibly distinct eras `e1` and `e2`,
they combine at ANY common live era `eCommon` satisfying `eCommon ≤ g1.expiryEra` and
`eCommon ≤ g2.expiryEra` (equivalently `eCommon ≤ minEra g1.expiryEra g2.expiryEra`), preserving
exact root, holder, scope meet, adjacent budget slices, and caveat discharges. -/
theorem says_sep_combine_common_era (H : UmemHash)
    (principal : PrincipalId) (target : Target) (pGrant pEval : BitPrefix)
    (ds : List DischargeToken) (cd : Option Digest50)
    (e1 e2 eCommon : BitVec 64)
    (g1 g2 : AuthGrant) (P Q : UPred H)
    (hRoot : g1.root = g2.root)
    (hHolder : g1.holder = g2.holder)
    (hAdj : SlicesAdjacent g1 g2)
    (hCommonLive : eCommon.toNat ≤ g1.expiryEra.toNat ∧ eCommon.toNat ≤ g2.expiryEra.toNat) :
    (combineGrant g1 g2).root = g2.root ∧
    UPred.entails
      (UPred.sep
        (SaysAt H ⟨principal, target, pGrant, pEval, e1, ds, cd⟩ g1 P)
        (SaysAt H ⟨principal, target, pGrant, pEval, e2, ds, cd⟩ g2 Q))
      (SaysAt H ⟨principal, target, pGrant, pEval, eCommon, ds, cd⟩ (combineGrant g1 g2) (UPred.sep P Q)) := by
  refine ⟨hRoot, ?_⟩
  intro t ⟨a, b, hop, h1, h2⟩
  rcases h1 with ⟨hroot1, hcov1, hpre1, _, _, hdis1, hres1, hPa⟩
  rcases h2 with ⟨_, hcov2, _, _, _, hdis2, _, hQb⟩
  obtain ⟨sm, hsm, hcovM⟩ := scopeMeet_of_covers hcov1 hcov2
  have hnwM : (combineGrant g1 g2).sliceHi < 2 ^ 64 := (combineGrant_slice_bounds hAdj).2
  have hliveM : eCommon.toNat ≤ (combineGrant g1 g2).expiryEra.toNat :=
    (le_minEra_iff eCommon g1.expiryEra g2.expiryEra).mpr hCommonLive
  have hdisM : (combineGrant g1 g2).discharged (combineGrant g1 g2).holder target ds cd = true := by
    have hdis2' : g2.discharged g1.holder target ds cd = true := by rw [hHolder]; exact hdis2
    exact combineGrant_discharged hdis1 hdis2'
  have hresT : (t.getAt pEval).isSome = true := by
    cases hgetA : a.getAt pEval with
    | none => simp [hgetA] at hres1
    | some subA =>
      obtain ⟨subT, hgetT, _⟩ := pcmLe_getAt H ⟨b, hop⟩ hgetA
      simp [hgetT]
  have hScopeM : (combineGrant g1 g2).scope.covers target = true := by
    show ((scopeMeet g1.scope g2.scope).getD g1.scope).covers target = true
    rw [hsm]; exact hcovM
  exact ⟨hroot1, hScopeM, hpre1, hnwM, hliveM, hdisM, hresT, a, b, hop, hPa, hQb⟩

/-- **Locus Coercion (Ancestor Resolution, `getAt_isSome_of_prefix`):**
If `t` resolves a child prefix `pChild` extending `pAnc` (`IsPrefix pAnc pChild`), then `pAnc`
also resolves in `t`. -/
theorem getAt_isSome_of_prefix {pAnc pChild : BitPrefix} {t : UmemTree}
    (hpre : BitPrefix.IsPrefix pAnc pChild)
    (hres : (t.getAt pChild).isSome = true) :
    (t.getAt pAnc).isSome = true := by
  induction pAnc generalizing pChild t with
  | nil => simp
  | cons bit rest ih =>
    obtain ⟨s, rfl⟩ := hpre
    cases t with
    | empty | leaf _ | blindSibling _ => simp at hres
    | branch l r =>
      cases bit with
      | false => exact ih ⟨s, rfl⟩ hres
      | true => exact ih ⟨s, rfl⟩ hres

/-- **Locus Coercion (Downward Prefix Narrowing, `says_locus_narrow`):**
A `SaysAt` statement authorized on `pGrant` and evaluated at `pParent` coerces safely downward to
any child prefix `pChild` (`IsPrefix pParent pChild`) whenever `pChild` resolves in the state
(`atPrefix pChild top`), by transitivity of `BitPrefix.IsPrefix`. -/
theorem says_locus_narrow (H : UmemHash)
    (principal : PrincipalId) (target : Target) (pGrant pParent pChild : BitPrefix)
    (evalEra : BitVec 64) (ds : List DischargeToken) (cd : Option Digest50)
    (g : AuthGrant) (P : UPred H)
    (hPre : BitPrefix.IsPrefix pParent pChild) :
    UPred.entails
      (UPred.and
        (SaysAt H ⟨principal, target, pGrant, pParent, evalEra, ds, cd⟩ g P)
        (UPred.atPrefix pChild (UPred.top H)))
      (SaysAt H ⟨principal, target, pGrant, pChild, evalEra, ds, cd⟩ g P) := by
  intro t ⟨⟨hroot, hcov, hgp, hnw, hlive, hdis, _, hP⟩, ⟨_, hget, _⟩⟩
  exact ⟨hroot, hcov, BitPrefix.isPrefix_trans hgp hPre, hnw, hlive, hdis, by simp [hget], hP⟩

/-- Combining two `SaysAt` statements authorized on `pAnc` and evaluated at distinct child prefixes
`p1` and `p2` (`IsPrefix pAnc p1 ∧ IsPrefix pAnc p2`) under their common ancestor `pAnc`. -/
theorem says_sep_common_ancestor (H : UmemHash)
    (principal : PrincipalId) (target : Target) (pAnc p1 p2 : BitPrefix) (evalEra : BitVec 64)
    (ds : List DischargeToken) (cd : Option Digest50)
    (g1 g2 : AuthGrant) (P Q : UPred H)
    (hRoot : g1.root = g2.root)
    (hHolder : g1.holder = g2.holder)
    (hAdj : SlicesAdjacent g1 g2)
    (hAnc1 : BitPrefix.IsPrefix pAnc p1)
    (hAnc2 : BitPrefix.IsPrefix pAnc p2) :
    UPred.entails
      (UPred.sep
        (SaysAt H ⟨principal, target, pAnc, p1, evalEra, ds, cd⟩ g1 P)
        (SaysAt H ⟨principal, target, pAnc, p2, evalEra, ds, cd⟩ g2 Q))
      (SaysAt H ⟨principal, target, pAnc, pAnc, evalEra, ds, cd⟩ (combineGrant g1 g2) (UPred.sep P Q)) := by
  intro t ⟨a, b, hop, h1, h2⟩
  rcases h1 with ⟨hroot1, hcov1, _, hnw1, hlive1, hdis1, hres1, hPa⟩
  rcases h2 with ⟨hroot2, hcov2, _, hnw2, hlive2, hdis2, hres2, hQb⟩
  have hresAncA : (a.getAt pAnc).isSome = true := getAt_isSome_of_prefix hAnc1 hres1
  have h1' : (SaysAt H ⟨principal, target, pAnc, pAnc, evalEra, ds, cd⟩ g1 P).holds a :=
    ⟨hroot1, hcov1, BitPrefix.isPrefix_refl pAnc, hnw1, hlive1, hdis1, hresAncA, hPa⟩
  have hresAncB : (b.getAt pAnc).isSome = true := getAt_isSome_of_prefix hAnc2 hres2
  have h2' : (SaysAt H ⟨principal, target, pAnc, pAnc, evalEra, ds, cd⟩ g2 Q).holds b :=
    ⟨hroot2, hcov2, BitPrefix.isPrefix_refl pAnc, hnw2, hlive2, hdis2, hresAncB, hQb⟩
  exact (says_sep_combine H ⟨principal, target, pAnc, pAnc, evalEra, ds, cd⟩ g1 g2 P Q hRoot hHolder hAdj).2.2.2.2 t
    ⟨a, b, hop, h1', h2'⟩

/-- **Negative Tooth (`tooth_says_sep_distinct_roots_refused`):**
Two grants issued by distinct principals (`g1.root ≠ g2.root`) can NEVER both inhabit `SaysAt`
under the same single-principal `AuthorityLocus`. -/
#tooth tooth_says_sep_distinct_roots_refused :
    ∀ (H : UmemHash) (locus : AuthorityLocus) (g1 g2 : AuthGrant) (P Q : UPred H) (t : UmemTree),
      g1.root ≠ g2.root →
      ¬ (UPred.sep (SaysAt H locus g1 P) (SaysAt H locus g2 Q)).holds t := by
  intro H locus g1 g2 P Q t hne ⟨_, _, _, h1, h2⟩
  exact hne (h1.1.trans h2.1.symm)

/-- **Negative Tooth (`tooth_says_sep_overlapping_slice_unsound`):**
Without slice disjointness, combining two `Says` grants over the SAME `[0..50)` budget slice under
`*` is UNSOUND: on a duplicable `roShoutPage` tree `t`, `(SaysAt g1 P) * (SaysAt g2 P)` IS
inhabited for two attenuated `[0..50)` grants from a single `50`-cap parent, and naive cap
addition yields **`100` from a `50` cap** (`100 > 50`)! Our `says_sep_combine` blocks this attack
because `¬ SliceDisjoint g1 g2` and `¬ SlicesAdjacent g1 g2`. -/
#tooth tooth_says_sep_overlapping_slice_unsound :
    ∀ (H : UmemHash) (rootId holderId : PrincipalId) (target : Target) (cRom : Digest50),
      let parent : AuthGrant := ⟨rootId, holderId, .any, 1#64, 0#64, 50#64, 100#64, []⟩
      let g1 : AuthGrant := parent
      let g2 : AuthGrant := parent
      let locus : AuthorityLocus := ⟨rootId, target, [], [], 10#64, [], none⟩
      let t : UmemTree := UmemTree.leaf (.roShoutPage 8 cRom)
      let P : UPred H := UPred.holdsRoShout H [] 8 cRom
      Attenuates g1 parent ∧
      Attenuates g2 parent ∧
      (UPred.sep (SaysAt H locus g1 P) (SaysAt H locus g2 P)).holds t ∧
      g1.cap.toNat + g2.cap.toNat = 100 ∧
      parent.cap.toNat < g1.cap.toNat + g2.cap.toNat ∧
      ¬ SliceDisjoint g1 g2 ∧
      ¬ SlicesAdjacent g1 g2 := by
  intro H rootId holderId target cRom parent g1 g2 locus t P
  have hCapPos : 0 < g1.cap.toNat := by
    show 0 < (50#64).toNat; decide
  have hSays : (SaysAt H locus g1 P).holds t := by
    refine ⟨rfl, rfl, BitPrefix.isPrefix_refl [], ?_, ?_, rfl, rfl, rfl⟩
    · show (0#64).toNat + (50#64).toNat < 2 ^ 64; decide
    · show (10#64).toNat ≤ (100#64).toNat; decide
  refine ⟨Attenuates.refl parent, Attenuates.refl parent,
    ⟨t, t, pcmOp_roShout_dup H 8 cRom, hSays, hSays⟩,
    by show (50#64).toNat + (50#64).toNat = 100; decide,
    by show (50#64).toNat < (50#64).toNat + (50#64).toNat; decide, ?_, ?_⟩
  · intro hdis
    exact overlapping_children_not_disjoint g1 g2 rfl hCapPos hCapPos hdis
  · intro hadj
    exact overlapping_children_not_disjoint g1 g2 rfl hCapPos hCapPos hadj.toSliceDisjoint

/-- **Negative Tooth (`tooth_gapped_slice_hull_forges_units`):**
Two disjoint slices with a gap (`[0..30)` and `[50..80)`) satisfy `SliceDisjoint` (so their
individual caps sum to `60 ≤ 100`), but merging them into the single convex-hull `AuthGrant`
`[0..80)` forges unit `35`, which lies in neither grant! That is why single-grant `combineGrant`
requires `SlicesAdjacent`. -/
#tooth tooth_gapped_slice_hull_forges_units :
    ∀ (rootId holderId : PrincipalId),
      let g1 : AuthGrant := ⟨rootId, holderId, .any, 1#64, 0#64, 30#64, 100#64, []⟩
      let g2 : AuthGrant := ⟨rootId, holderId, .any, 1#64, 50#64, 30#64, 100#64, []⟩
      let hull : AuthGrant := ⟨rootId, holderId, .any, 1#64, 0#64, 80#64, 100#64, []⟩
      SliceDisjoint g1 g2 ∧
      ¬ SlicesAdjacent g1 g2 ∧
      g1.unitIn 35 = 0 ∧ g2.unitIn 35 = 0 ∧ hull.unitIn 35 = 1 := by
  intro rootId holderId g1 g2 hull
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (0#64).toNat + (30#64).toNat ≤ (50#64).toNat ∨ (50#64).toNat + (30#64).toNat ≤ (0#64).toNat
    decide
  · unfold SlicesAdjacent AuthGrant.sliceHi AuthGrant.sliceLo
    show ¬ (((0#64).toNat + (30#64).toNat = (50#64).toNat ∨
      (50#64).toNat + (30#64).toNat = (0#64).toNat) ∧
      (0#64).toNat + (30#64).toNat < 2 ^ 64 ∧ (50#64).toNat + (30#64).toNat < 2 ^ 64 ∧
      (30#64).toNat + (30#64).toNat < 2 ^ 64)
    decide
  · unfold AuthGrant.unitIn AuthGrant.sliceLo AuthGrant.sliceHi
    show (if (0#64).toNat ≤ 35 ∧ 35 < (0#64).toNat + (30#64).toNat then 1 else 0) = 0
    decide
  · unfold AuthGrant.unitIn AuthGrant.sliceLo AuthGrant.sliceHi
    show (if (50#64).toNat ≤ 35 ∧ 35 < (50#64).toNat + (30#64).toNat then 1 else 0) = 0
    decide
  · unfold AuthGrant.unitIn AuthGrant.sliceLo AuthGrant.sliceHi
    show (if (0#64).toNat ≤ 35 ∧ 35 < (0#64).toNat + (80#64).toNat then 1 else 0) = 1
    decide

/-- **Negative Tooth (`tooth_locus_coercion_across_disjoint_prefix_refused`):**
A grant scoped to `[false]` can NEVER inhabit `SaysAt` at the disjoint sibling `[true]` NOR
escalate upward to the root `[]` (for ANY grant `g`, predicate `P`, and tree `t`). -/
#tooth tooth_locus_coercion_across_disjoint_prefix_refused :
    ∀ (H : UmemHash) (p : PrincipalId) (target : Target) (era : BitVec 64)
      (ds : List DischargeToken) (cd : Option Digest50)
      (g : AuthGrant) (P : UPred H) (t : UmemTree),
      ¬ (SaysAt H ⟨p, target, [false], [true], era, ds, cd⟩ g P).holds t ∧
      ¬ (SaysAt H ⟨p, target, [false], [], era, ds, cd⟩ g P).holds t := by
  intro H p target era ds cd g P t
  constructor
  · intro h
    have hdis : BitPrefix.Disjoint [false] [true] := by decide
    exact ((BitPrefix.disjoint_iff_not_prefix [false] [true]).mp hdis).1 h.2.2.1
  · intro h
    rcases h.2.2.1 with ⟨s, hs⟩
    cases hs

/-! ### 4.3 `PreservesFloorReserve` & `spatial_upgrade_preserves_floor_exit_value` -/

/-- **Semantic Floor-Reserve Preservation (`PreservesFloorReserve`):**
An upgraded method `step : UmemTree → Option UmemTree` preserves the genesis floor reserve
invariant `reservePred : UPred H` at prefix `pFloor` iff whenever `t` holds `sFloor` at `pFloor`
satisfying `reservePred` and `step t = some t'`, `t'` still resolves `pFloor` to a subtree
`sFloor'` satisfying `reservePred`. -/
def PreservesFloorReserve (H : UmemHash) (pFloor : BitPrefix) (reservePred : UPred H)
    (step : UmemTree → Option UmemTree) : Prop :=
  ∀ t t' sFloor : UmemTree,
    t.getAt pFloor = some sFloor →
    reservePred.holds sFloor →
    step t = some t' →
    ∃ sFloor' : UmemTree, t'.getAt pFloor = some sFloor' ∧ reservePred.holds sFloor'

/-- Equivalent characterization via `UPred.atPrefix pFloor reservePred`. -/
theorem preservesFloorReserve_iff_atPrefix (H : UmemHash) (pFloor : BitPrefix)
    (reservePred : UPred H) (step : UmemTree → Option UmemTree) :
    PreservesFloorReserve H pFloor reservePred step ↔
    ∀ t t' : UmemTree,
      (UPred.atPrefix pFloor reservePred).holds t →
      step t = some t' →
      (UPred.atPrefix pFloor reservePred).holds t' := by
  constructor
  · intro h t t' ⟨sFloor, hget, hres⟩ hstep
    exact h t t' sFloor hget hres hstep
  · intro h t t' sFloor hget hres hstep
    exact h t t' ⟨sFloor, hget, hres⟩ hstep

/-- **Automatic Framing Corollary (`disjoint_setAt_preserves_floor_reserve`):**
Any upgraded extension method that only mutates a subtree at `pExt` with `BitPrefix.Disjoint pFloor pExt`
**automatically** satisfies `PreservesFloorReserve H pFloor reservePred` for EVERY `reservePred`! -/
theorem disjoint_setAt_preserves_floor_reserve (H : UmemHash)
    (pFloor pExt : BitPrefix) (hdis : BitPrefix.Disjoint pFloor pExt)
    (reservePred : UPred H) (step : UmemTree → Option UmemTree)
    (hConfined : ∀ t t', step t = some t' → ∃ sExt', t.setAt pExt sExt' = some t') :
    PreservesFloorReserve H pFloor reservePred step := by
  intro t t' sFloor hget hres hstep
  obtain ⟨sExt', hset⟩ := hConfined t t' hstep
  refine ⟨sFloor, ?_, hres⟩
  rw [UmemTree.getAt_setAt_disjoint (BitPrefix.disjoint_symm hdis) hset, hget]

/-- An upgraded method preserves the spatial split `pFloor ⊥ pExt` when both `pFloor` and `pExt`
remain resolvable after every accepted call. -/
def PreservesSpatialSplit (pFloor pExt : BitPrefix) (step : UmemTree → Option UmemTree) : Prop :=
  ∀ t t' : UmemTree,
    (t.getAt pFloor).isSome = true →
    (t.getAt pExt).isSome = true →
    step t = some t' →
    (t'.getAt pFloor).isSome = true ∧ (t'.getAt pExt).isSome = true

/-- Execute a finite sequence of upgraded method steps on a `UmemTree`. -/
def runSteps : List (UmemTree → Option UmemTree) → UmemTree → Option UmemTree
  | [], t => some t
  | m :: ms, t =>
    match m t with
    | none => none
    | some t1 => runSteps ms t1

/-- Reachability invariant: across ANY sequence of upgraded methods that preserve both
`PreservesSpatialSplit pFloor pExt` and `PreservesFloorReserve H pFloor reservePred`, every
reachable state `tReach` retains a `SpatialSep tReach pFloor pExt sFloor sExt` with
`reservePred.holds sFloor`. -/
theorem runSteps_preserves_spatial_and_reserve (H : UmemHash)
    (pFloor pExt : BitPrefix) (reservePred : UPred H)
    (steps : List (UmemTree → Option UmemTree))
    (hAllSplit : ∀ m ∈ steps, PreservesSpatialSplit pFloor pExt m)
    (hAllReserve : ∀ m ∈ steps, PreservesFloorReserve H pFloor reservePred m) :
    ∀ (t0 tReach sFloor0 sExt0 : UmemTree),
      SpatialSep t0 pFloor pExt sFloor0 sExt0 →
      reservePred.holds sFloor0 →
      runSteps steps t0 = some tReach →
      ∃ sFloor sExt : UmemTree,
        SpatialSep tReach pFloor pExt sFloor sExt ∧
        reservePred.holds sFloor := by
  induction steps with
  | nil =>
    intro t0 tReach sFloor0 sExt0 hSep hRes hRun
    simp only [runSteps, Option.some.injEq] at hRun
    subst hRun
    exact ⟨sFloor0, sExt0, hSep, hRes⟩
  | cons m ms ih =>
    intro t0 tReach sFloor0 sExt0 hSep hRes hRun
    simp only [runSteps] at hRun
    cases hm : m t0 with
    | none => simp [hm] at hRun
    | some t1 =>
      simp only [hm] at hRun
      have hSplit1 := hAllSplit m List.mem_cons_self t0 t1
        (by simp [hSep.left_eq]) (by simp [hSep.right_eq]) hm
      obtain ⟨sFloor1, hGetF1, hRes1⟩ :=
        hAllReserve m List.mem_cons_self t0 t1 sFloor0 hSep.left_eq hRes hm
      cases hGetE1 : t1.getAt pExt with
      | none =>
        have hE := hSplit1.2
        simp [hGetE1] at hE
      | some sExt1 =>
        have hSep1 : SpatialSep t1 pFloor pExt sFloor1 sExt1 :=
          ⟨hSep.disjoint, hGetF1, hGetE1⟩
        exact ih
          (fun x hx => hAllSplit x (List.mem_cons_of_mem _ hx))
          (fun x hx => hAllReserve x (List.mem_cons_of_mem _ hx))
          t1 tReach sFloor1 sExt1 hSep1 hRes1 hRun

/-- **Spatial Upgrade Preserves Floor Exit Value (`spatial_upgrade_preserves_floor_exit_value`):**
Pairing `PrefixUmem.spatial_floor_exit_layout_free` with semantic
`PreservesFloorReserve H pFloor reservePred` across every upgraded method closes the
empty-floor-vault upgrade attack: in EVERY reachable state `tReach` of `S_new = S_floor * S_ext`:
1. `SpatialSep tReach pFloor pExt sFloor sExt` holds (`S_floor` and `S_ext` remain prefix-disjoint);
2. `reservePred.holds sFloor` STILL holds (no upgraded method drained or corrupted the floor vault);
3. Blinding the ENTIRE arbitrary extension `sExt` into a single `50 B` `blindSibling` preserves
   the exact pre-state `Digest50` root (`tBlinded.root H = tReach.root H`);
4. The immutable genesis `exitFn` executes layout-free on `tBlinded` with the **identical
   `DeltaVec`** and **identical post-state `Digest50` root** as on full `tReach`;
5. `recoversValue ds` holds — the exiting user recovers their full protected value! -/
theorem spatial_upgrade_preserves_floor_exit_value (H : UmemHash)
    (pFloor pExt : BitPrefix) (reservePred : UPred H)
    (exitFn : FloorExitFn) (recoversValue : DeltaVec → Prop)
    (hExitValue : ∀ sFloor : UmemTree,
      reservePred.holds sFloor →
      ∃ sFloor' ds, exitFn sFloor = some (sFloor', ds) ∧ recoversValue ds)
    (steps : List (UmemTree → Option UmemTree))
    (hAllSplit : ∀ m ∈ steps, PreservesSpatialSplit pFloor pExt m)
    (hAllReserve : ∀ m ∈ steps, PreservesFloorReserve H pFloor reservePred m)
    (t0 tReach sFloor0 sExt0 : UmemTree)
    (hSep0 : SpatialSep t0 pFloor pExt sFloor0 sExt0)
    (hRes0 : reservePred.holds sFloor0)
    (hRun : runSteps steps t0 = some tReach) :
    ∃ (sFloor sExt sFloor' tBlinded tBlinded' tNew' : UmemTree) (ds : DeltaVec),
      SpatialSep tReach pFloor pExt sFloor sExt ∧
      reservePred.holds sFloor ∧
      tReach.blindAt H pExt = some tBlinded ∧
      tBlinded.root H = tReach.root H ∧
      runFloorExitAt exitFn pFloor tBlinded = some (tBlinded', ds) ∧
      runFloorExitAt exitFn pFloor tReach = some (tNew', ds) ∧
      tBlinded'.root H = tNew'.root H ∧
      tNew'.getAt pFloor = some sFloor' ∧
      tNew'.getAt pExt = some sExt ∧
      recoversValue ds := by
  obtain ⟨sFloor, sExt, hSep, hRes⟩ :=
    runSteps_preserves_spatial_and_reserve H pFloor pExt reservePred steps hAllSplit hAllReserve
      t0 tReach sFloor0 sExt0 hSep0 hRes0 hRun
  obtain ⟨sFloor', ds, hExit, hVal⟩ := hExitValue sFloor hRes
  obtain ⟨tBlinded, tBlinded', tNew', hBlind, hPreRoot, hRunBlind, hRunNew, hPostRoot,
    hPostFloor, hPostExt⟩ :=
    spatial_floor_exit_layout_free H exitFn tReach sFloor sExt sFloor' pFloor pExt ds hSep hExit
  exact ⟨sFloor, sExt, sFloor', tBlinded, tBlinded', tNew', ds,
    hSep, hRes, hBlind, hPreRoot, hRunBlind, hRunNew, hPostRoot, hPostFloor, hPostExt, hVal⟩

/-- **Negative Tooth (`tooth_spatial_upgrade_without_reserve_drains_exit_value`):**
Demonstrates why `spatial_floor_exit_layout_free` ALONE is insufficient without
`PreservesFloorReserve`: an upgraded method `drainFloor` that preserves `SpatialSep [false] [true]`
but overwrites `[false]` from `cFunded` to `cDrained` (`cDrained ≠ cFunded`) leaves the floor
exit circuit layout-free yet drains the floor vault so the exiting user recovers zero value
(`runFloorExitAt` returns empty deltas `[]`, violating `recoversValue`)! -/
#tooth tooth_spatial_upgrade_without_reserve_drains_exit_value :
    ∀ (H : UmemHash) (lw : Nat) (cFunded cDrained : Digest50) (sExt : UmemTree),
      cDrained ≠ cFunded →
      let sFloor0 := UmemTree.leaf (.rwTwistPage lw cFunded)
      let sDrained := UmemTree.leaf (.rwTwistPage lw cDrained)
      let t0 := UmemTree.branch sFloor0 sExt
      let drainFloor : UmemTree → Option UmemTree := fun t =>
        applyRwTwistStep t [false] lw cFunded cDrained
      let exitFn : FloorExitFn := fun s =>
        match s with
        | .leaf (.rwTwistPage lw0 c) =>
          if lw0 = lw ∧ c = cFunded then
            some (.leaf (.rwTwistPage lw cDrained), [⟨1#64, 100⟩])
          else
            some (s, [])
        | _ => none
      let reservePred : UPred H := UPred.ownsRwTwist H [] lw cFunded
      let recoversValue : DeltaVec → Prop := fun ds => ds ≠ []
      SpatialSep t0 [false] [true] sFloor0 sExt ∧
      reservePred.holds sFloor0 ∧
      PreservesSpatialSplit [false] [true] drainFloor ∧
      ¬ PreservesFloorReserve H [false] reservePred drainFloor ∧
      ∃ tReach tBlinded tBlinded' tNew',
        drainFloor t0 = some tReach ∧
        SpatialSep tReach [false] [true] sDrained sExt ∧
        tReach.blindAt H [true] = some tBlinded ∧
        runFloorExitAt exitFn [false] tBlinded = some (tBlinded', []) ∧
        runFloorExitAt exitFn [false] tReach = some (tNew', []) ∧
        ¬ recoversValue [] := by
  intro H lw cFunded cDrained sExt hne sFloor0 sDrained t0 drainFloor exitFn reservePred recoversValue
  have hStep0 : drainFloor t0 = some (.branch sDrained sExt) := by
    simp [drainFloor, t0, sFloor0, sDrained, applyRwTwistStep]
  have hSplit : PreservesSpatialSplit [false] [true] drainFloor := by
    intro t t' _ hExt hst
    unfold drainFloor applyRwTwistStep at hst
    cases hg : t.getAt [false] with
    | none => simp [hg] at hst
    | some sub =>
      cases sub with
      | empty | blindSibling _ | branch _ _ => simp [hg] at hst
      | leaf s =>
        cases s with
        | rwTwistPage lw0 c0 =>
          simp only [hg] at hst
          split at hst
          · refine ⟨by simp [UmemTree.getAt_setAt_same hst], ?_⟩
            rw [UmemTree.getAt_setAt_disjoint (by decide) hst]
            exact hExt
          · cases hst
        | _ => simp [hg] at hst
  have hNotReserve : ¬ PreservesFloorReserve H [false] reservePred drainFloor := by
    intro hPres
    obtain ⟨sF', hGetF', hResF'⟩ := hPres t0 (.branch sDrained sExt) sFloor0 rfl rfl hStep0
    simp only [UmemTree.getAt_branch_false, UmemTree.getAt_nil, Option.some.injEq] at hGetF'
    subst hGetF'
    simp only [reservePred, UPred.ownsRwTwist, sDrained, UmemTree.getAt_nil, Option.some.injEq,
      UmemTree.leaf.injEq, UmemLeaf.rwTwistPage.injEq] at hResF'
    exact hne hResF'.2
  have hExitDrained : exitFn sDrained = some (sDrained, []) := by
    simp [exitFn, sDrained, hne]
  have hSepReach : SpatialSep (.branch sDrained sExt) [false] [true] sDrained sExt :=
    spatialSep_branch sDrained sExt
  obtain ⟨tBlinded, tBlinded', tNew', hBlind, _, hRunBlind, hRunNew, _, _, _⟩ :=
    spatial_floor_exit_layout_free H exitFn (.branch sDrained sExt) sDrained sExt sDrained
      [false] [true] [] hSepReach hExitDrained
  exact ⟨spatialSep_branch sFloor0 sExt, rfl, hSplit, hNotReserve,
    .branch sDrained sExt, tBlinded, tBlinded', tNew', hStep0, hSepReach,
    hBlind, hRunBlind, hRunNew, fun h => h rfl⟩

end PanZk.Bushel.UmemPcm
