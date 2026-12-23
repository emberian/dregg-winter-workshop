import Dsig.Digest50
import Dsig.Prelude.CollisionIn
import Dsig.Tooth
import PanZk.Bushel.Meta

/-! # `PanZk.Bushel.PrefixUmem` — Prefix-Radix Spatial `Umem` Tree and Blind-Frame Invariance

Defines the prefix-radix `Digest50` state tree (`UmemTree`) that backs the spatial separating
conjunction (`P * Q`) of bushels and enforces the atomic-page framing boundary in types:

* **Bit prefixes and prefix orthogonality (`BitPrefix`, `BitPrefix.Disjoint`).** Two bit prefixes
  are disjoint iff they diverge at some common index (`disjoint_iff_diverges`), equivalently
  neither is a prefix of the other (`disjoint_iff_not_prefix`). Disjointness is decidable,
  symmetric, irreflexive, and preserved under suffix extension.
* **Typed leaf regions (`UmemLeaf`, `SealFunctor`).** Every allocated prefix terminates in one of
  five atomic region kinds:
  - `rwTwistPage logWords pageCommit`: dense `UmemTwistZk` read/write RAM (`0` hashes/op inside a
    turn), committed as a single indivisible multilinear polynomial commitment;
  - `roShoutPage logWords tableCommit`: read-only `Shout` ROM (`!` exponential comonad / transitive
    KeyKOS `Sensory`);
  - `confluentJoin carrierDigest`: `@confluent` join-semilattice (`Modality.IConfluent`, `0`
    spine-ordering touches);
  - `saltedSparseMap mapRoot`: fine-grained `O(m log K)` salted sparse dictionary
    (`SaltedLeafSlab`);
  - `sealedRegion functor payloadCommit`: cryptographically sealed region parameterized by
    functorial strength (`opaqueFrame | localZk | fheGraded | mpcThreshold (t, N)`).
  Unopened sibling subtrees are carried as a `50 B` `blindSibling hash`.
* **Atomic-Page Framing Law (`Frameable`, `SpatialSep`).** `Frameable t pActive pFrame` holds
  strictly across `BitPrefix.Disjoint` subtrees that both resolve to whole nodes of `t`. Because
  `getAt` never descends inside a `leaf`, sub-slices inside a single `rwTwistPage` polynomial
  commitment are ill-typed for framing (`tooth_subpage_rwTwist_not_frameable`).
* **Blind-Frame Root Invariance (`blindFrame_root_invariant`).** Replacing an untouched
  `BitPrefix.Disjoint` subtree `T_frame` with `blindSibling (T_frame.root H)` preserves the exact
  `Digest50` root before AND after any transition confined to `pActive`.
* **Layout-Free Spatial Floor Exit (`spatial_floor_exit_layout_free`).** When an upgraded bushel
  extends state spatially as `S_new = S_floor * S_ext` (`pFloor.Disjoint pExt`), the immutable
  genesis floor `exit` transition over `S_floor` runs directly on `S_new` by carrying `S_ext` as
  `blindSibling`, requiring zero layout-migration trust. -/

namespace PanZk.Bushel.PrefixUmem

open PanZk.Bushel

set_option autoImplicit false

/-! ## 1. Bit Prefixes and Prefix Orthogonality -/

/-- A binary radix path into a `UmemTree` (`false` = left child, `true` = right child). -/
abbrev BitPrefix := List Bool

namespace BitPrefix

/-- Executable prefix test: `p` is an initial segment of `q`. -/
def isPrefixB : BitPrefix → BitPrefix → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b1 :: r1, b2 :: r2 => (b1 == b2) && isPrefixB r1 r2

/-- Propositional prefix relation: `q = p ++ s` for some suffix `s`. -/
def IsPrefix (p q : BitPrefix) : Prop :=
  ∃ s : BitPrefix, q = p ++ s

theorem isPrefixB_iff (p q : BitPrefix) : isPrefixB p q = true ↔ IsPrefix p q := by
  induction p generalizing q with
  | nil =>
    simp [isPrefixB, IsPrefix]
  | cons b1 r1 ih =>
    cases q with
    | nil =>
      simp [isPrefixB, IsPrefix]
    | cons b2 r2 =>
      simp only [isPrefixB, Bool.and_eq_true, beq_iff_eq, ih, IsPrefix]
      constructor
      · rintro ⟨rfl, s, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, h⟩
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨h.1.symm, s, h.2⟩

instance (p q : BitPrefix) : Decidable (IsPrefix p q) :=
  decidable_of_iff (isPrefixB p q = true) (isPrefixB_iff p q)

theorem isPrefix_refl (p : BitPrefix) : IsPrefix p p :=
  ⟨[], (List.append_nil p).symm⟩

theorem isPrefix_trans {a b c : BitPrefix} (h1 : IsPrefix a b) (h2 : IsPrefix b c) :
    IsPrefix a c := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  exact ⟨s1 ++ s2, List.append_assoc a s1 s2⟩

/-- Executable prefix-orthogonality test: `p1` and `p2` diverge at some bit index. -/
def disjointB : BitPrefix → BitPrefix → Bool
  | [], _ => false
  | _, [] => false
  | b1 :: r1, b2 :: r2 => if b1 == b2 then disjointB r1 r2 else true

/-- Decidable prefix orthogonality (`p1 ⊥ p2`). -/
def Disjoint (p1 p2 : BitPrefix) : Prop :=
  disjointB p1 p2 = true

instance (p1 p2 : BitPrefix) : Decidable (Disjoint p1 p2) := by
  unfold Disjoint; infer_instance

/-- Explicit divergence witness: `p1` and `p2` share a common prefix `pre` followed by
distinct bits `b1 ≠ b2`. -/
def Diverges (p1 p2 : BitPrefix) : Prop :=
  ∃ (pre : BitPrefix) (b1 b2 : Bool) (s1 s2 : BitPrefix),
    b1 ≠ b2 ∧ p1 = pre ++ b1 :: s1 ∧ p2 = pre ++ b2 :: s2

/-- **Prefix orthogonality holds iff the two prefixes diverge at some bit.** -/
theorem disjoint_iff_diverges (p1 p2 : BitPrefix) : Disjoint p1 p2 ↔ Diverges p1 p2 := by
  induction p1 generalizing p2 with
  | nil =>
    constructor
    · intro h; simp [Disjoint, disjointB] at h
    · rintro ⟨pre, b1, _, s1, _, _, h1, _⟩
      cases pre <;> simp at h1
  | cons b1 r1 ih =>
    cases p2 with
    | nil =>
      constructor
      · intro h; simp [Disjoint, disjointB] at h
      · rintro ⟨pre, _, b2, _, s2, _, _, h2⟩
        cases pre <;> simp at h2
    | cons b2 r2 =>
      by_cases hb : b1 = b2
      · subst hb
        have hstep : Disjoint (b1 :: r1) (b1 :: r2) ↔ Disjoint r1 r2 := by
          simp [Disjoint, disjointB]
        rw [hstep, ih r2]
        constructor
        · rintro ⟨pre, c1, c2, s1, s2, hne, hr1, hr2⟩
          exact ⟨b1 :: pre, c1, c2, s1, s2, hne, by simp [hr1], by simp [hr2]⟩
        · rintro ⟨pre, c1, c2, s1, s2, hne, h1, h2⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h1 h2
            exact absurd (h1.1.symm.trans h2.1) hne
          | cons p0 pr =>
            simp only [List.cons_append, List.cons.injEq] at h1 h2
            exact ⟨pr, c1, c2, s1, s2, hne, h1.2, h2.2⟩
      · constructor
        · intro _
          exact ⟨[], b1, b2, r1, r2, hb, rfl, rfl⟩
        · intro _
          simp [Disjoint, disjointB, hb]

/-- **Symmetry of prefix orthogonality.** -/
theorem disjoint_symm {p1 p2 : BitPrefix} (h : Disjoint p1 p2) : Disjoint p2 p1 := by
  obtain ⟨pre, b1, b2, s1, s2, hne, h1, h2⟩ := (disjoint_iff_diverges p1 p2).mp h
  exact (disjoint_iff_diverges p2 p1).mpr ⟨pre, b2, b1, s2, s1, hne.symm, h2, h1⟩

/-- **Irreflexivity of prefix orthogonality.** -/
theorem disjoint_irrefl (p : BitPrefix) : ¬ Disjoint p p := by
  induction p with
  | nil => simp [Disjoint, disjointB]
  | cons b r ih => simpa [Disjoint, disjointB] using ih

/-- **Prefix orthogonality is equivalent to mutual non-prefix.** -/
theorem disjoint_iff_not_prefix (p1 p2 : BitPrefix) :
    Disjoint p1 p2 ↔ ¬ IsPrefix p1 p2 ∧ ¬ IsPrefix p2 p1 := by
  induction p1 generalizing p2 with
  | nil =>
    simp [Disjoint, disjointB, IsPrefix]
  | cons b1 r1 ih =>
    cases p2 with
    | nil =>
      simp [Disjoint, disjointB, IsPrefix]
    | cons b2 r2 =>
      by_cases hb : b1 = b2
      · subst hb
        have hdis : Disjoint (b1 :: r1) (b1 :: r2) ↔ Disjoint r1 r2 := by
          simp [Disjoint, disjointB]
        have hpre1 : IsPrefix (b1 :: r1) (b1 :: r2) ↔ IsPrefix r1 r2 := by
          simp [IsPrefix]
        have hpre2 : IsPrefix (b1 :: r2) (b1 :: r1) ↔ IsPrefix r2 r1 := by
          simp [IsPrefix]
        rw [hdis, hpre1, hpre2]
        exact ih r2
      · have hdis : Disjoint (b1 :: r1) (b2 :: r2) := by
          simp [Disjoint, disjointB, hb]
        have hn1 : ¬ IsPrefix (b1 :: r1) (b2 :: r2) := by
          rintro ⟨s, h⟩
          simp only [List.cons_append, List.cons.injEq] at h
          exact hb h.1.symm
        have hn2 : ¬ IsPrefix (b2 :: r2) (b1 :: r1) := by
          rintro ⟨s, h⟩
          simp only [List.cons_append, List.cons.injEq] at h
          exact hb h.1
        exact ⟨fun _ => ⟨hn1, hn2⟩, fun _ => hdis⟩

/-- Non-overlap: two disjoint prefixes share no common extension (address). -/
theorem disjoint_no_common_extension {p1 p2 : BitPrefix} (h : Disjoint p1 p2) :
    ∀ a : BitPrefix, ¬ (IsPrefix p1 a ∧ IsPrefix p2 a) := by
  intro a ⟨h1, h2⟩
  obtain ⟨pre, b1, b2, s1, s2, hne, hp1, hp2⟩ := (disjoint_iff_diverges p1 p2).mp h
  obtain ⟨t1, ha1⟩ := h1
  obtain ⟨t2, ha2⟩ := h2
  rw [hp1, List.append_assoc] at ha1
  rw [hp2, List.append_assoc] at ha2
  have heq : b1 :: (s1 ++ t1) = b2 :: (s2 ++ t2) := List.append_cancel_left (ha1.symm.trans ha2)
  exact hne (List.cons.inj heq).1

/-- Extending a prefix preserves disjointness on the left. -/
theorem disjoint_extend_left {p1 p2 : BitPrefix} (h : Disjoint p1 p2) (s : BitPrefix) :
    Disjoint (p1 ++ s) p2 := by
  obtain ⟨pre, b1, b2, s1, s2, hne, h1, h2⟩ := (disjoint_iff_diverges p1 p2).mp h
  exact (disjoint_iff_diverges (p1 ++ s) p2).mpr
    ⟨pre, b1, b2, s1 ++ s, s2, hne, by rw [h1, List.append_assoc, List.cons_append], h2⟩

/-- Extending a prefix preserves disjointness on the right. -/
theorem disjoint_extend_right {p1 p2 : BitPrefix} (h : Disjoint p1 p2) (s : BitPrefix) :
    Disjoint p1 (p2 ++ s) :=
  disjoint_symm (disjoint_extend_left (disjoint_symm h) s)

/-- Prefixes starting with distinct bits are immediately disjoint. -/
theorem disjoint_cons_ne {b1 b2 : Bool} (h : b1 ≠ b2) (s1 s2 : BitPrefix) :
    Disjoint (b1 :: s1) (b2 :: s2) := by
  simp [Disjoint, disjointB, h]

/-- Extending a prefix on the same side never yields a disjoint pair. -/
theorem not_disjoint_append_right (p s : BitPrefix) : ¬ Disjoint p (p ++ s) := by
  intro h
  exact ((disjoint_iff_not_prefix p (p ++ s)).mp h).1 ⟨s, rfl⟩

end BitPrefix

/-! ## 2. Functorial Seals, Typed Leaf Slots, and `UmemTree` -/

/-- Confidentiality / execution functor governing a `sealedRegion` leaf, distinguishing exact
functorial strength rather than flattening all encryption to an opaque blob. -/
inductive SealFunctor where
  /-- Purely opaque frame (`id` only: verifiable only as an unopened commitment). -/
  | opaqueFrame
  /-- Locally proved hidden witness (`ZkSlab` / `BlindedPortZk` prover owned by `prover`). -/
  | localZk (prover : PrincipalId)
  /-- Graded homomorphic ciphertext (`owner` holds decryption; `noiseGrade` tracks budget). -/
  | fheGraded (owner : PrincipalId) (noiseGrade : Nat)
  /-- General `(t, N)` threshold secret-shared state over `cohort` (never hardcoded to `2-of-3`). -/
  | mpcThreshold (t : Nat) (cohort : List PrincipalId)
  deriving DecidableEq, Repr

namespace SealFunctor

/-- Well-formedness of a `SealFunctor`: threshold cohorts require `0 < t ≤ |cohort|` and
duplicate-free operators. -/
def wellFormed : SealFunctor → Bool
  | .opaqueFrame => true
  | .localZk _ => true
  | .fheGraded _ _ => true
  | .mpcThreshold t cohort => decide (0 < t ∧ t ≤ cohort.length ∧ cohort.Nodup)

/-- Whether this seal functor supports non-trivial homomorphic / collaborative map (`fmap`)
without revealing plaintext to a single host. -/
def supportsNonTrivialMap : SealFunctor → Bool
  | .opaqueFrame => false
  | .localZk _ => true
  | .fheGraded _ _ => true
  | .mpcThreshold _ _ => true

end SealFunctor

/-- Typed leaf regions occupying an atomic prefix slot of `UmemTree`. -/
inductive UmemLeaf where
  /-- Dense `UmemTwistZk` read/write RAM page (`2^logWords` 64-bit words, `0` hashes/op inside
  a turn). `pageCommit` binds the entire polynomial commitment atomically. -/
  | rwTwistPage (logWords : Nat) (pageCommit : Digest50)
  /-- Read-only `Shout` ROM page (`!` exponential comonad / transitive KeyKOS `Sensory`). -/
  | roShoutPage (logWords : Nat) (tableCommit : Digest50)
  /-- `@confluent` join-semilattice region (`Modality.IConfluent`, `0` spine-ordering touches). -/
  | confluentJoin (carrierDigest : Digest50)
  /-- Fine-grained `O(m log K)` salted sparse dictionary (`SaltedLeafSlab`). -/
  | saltedSparseMap (mapRoot : Digest50)
  /-- Cryptographically sealed region parameterized by functorial strength. -/
  | sealedRegion (functor : SealFunctor) (payloadCommit : Digest50)
  deriving DecidableEq, Repr

/-- Prefix-radix spatial state tree (`UmemTree`).
Internal `branch` nodes split on the next prefix bit; `leaf` nodes are atomic regions;
`blindSibling` carries a `50 B` unopened subtree root (`BlindFrame`). -/
inductive UmemTree where
  | empty
  | leaf (slot : UmemLeaf)
  | blindSibling (hash : Digest50)
  | branch (left right : UmemTree)
  deriving DecidableEq, Repr

/-- Hash algebra committing a `UmemTree` into a `Digest50` root (abstract over domain-separated
`TurboSHAKE256` with zero injectivity assumptions). -/
structure UmemHash where
  emptyHash : Digest50
  leafHash : UmemLeaf → Digest50
  branchHash : Digest50 → Digest50 → Digest50

/-- The input of one `UmemHash` evaluation: the empty slot, a leaf slot, or a pair of child
digests. -/
inductive UmemHashInput where
  | empty
  | leaf (slot : UmemLeaf)
  | branch (left right : Digest50)
  deriving DecidableEq, Repr

/-- Evaluate `H` on one `UmemHashInput`. -/
def UmemHash.eval (H : UmemHash) : UmemHashInput → Digest50
  | .empty => H.emptyHash
  | .leaf s => H.leafHash s
  | .branch l r => H.branchHash l r

namespace UmemTree

/-- Compute the `Digest50` root commitment of a `UmemTree`. -/
def root (H : UmemHash) : UmemTree → Digest50
  | .empty => H.emptyHash
  | .leaf s => H.leafHash s
  | .blindSibling h => h
  | .branch l r => H.branchHash (l.root H) (r.root H)

/-- Every `UmemHashInput` evaluated while computing `t.root H`. -/
def hashInputs (H : UmemHash) : UmemTree → List UmemHashInput
  | .empty => [.empty]
  | .leaf s => [.leaf s]
  | .blindSibling _ => []
  | .branch l r => .branch (l.root H) (r.root H) :: (l.hashInputs H ++ r.hashInputs H)

@[simp] theorem root_blindSibling (H : UmemHash) (h : Digest50) :
    (UmemTree.blindSibling h).root H = h := rfl

@[simp] theorem root_branch (H : UmemHash) (l r : UmemTree) :
    (UmemTree.branch l r).root H = H.branchHash (l.root H) (r.root H) := rfl

/-- Helper structurally recursive on the bit prefix so `getAt t [] = some t` holds definitionally. -/
def getAtAux : BitPrefix → UmemTree → Option UmemTree
  | [], t => some t
  | false :: rest, .branch l _ => getAtAux rest l
  | true :: rest, .branch _ r => getAtAux rest r
  | _ :: _, _ => none

/-- Resolve the whole subtree at `p`. Crucially returns `none` if `p` attempts to descend past
an atomic `leaf`, `blindSibling`, or `empty` slot (forbidding sub-page framing inside
`rwTwistPage`). -/
abbrev getAt (t : UmemTree) (p : BitPrefix) : Option UmemTree :=
  getAtAux p t

@[simp] theorem getAt_nil (t : UmemTree) : t.getAt [] = some t := rfl
@[simp] theorem getAt_branch_false (l r : UmemTree) (rest : BitPrefix) :
    (UmemTree.branch l r).getAt (false :: rest) = l.getAt rest := rfl
@[simp] theorem getAt_branch_true (l r : UmemTree) (rest : BitPrefix) :
    (UmemTree.branch l r).getAt (true :: rest) = r.getAt rest := rfl
@[simp] theorem getAt_empty_cons (b : Bool) (rest : BitPrefix) :
    UmemTree.empty.getAt (b :: rest) = none := by cases b <;> rfl
@[simp] theorem getAt_leaf_cons (s : UmemLeaf) (b : Bool) (rest : BitPrefix) :
    (UmemTree.leaf s).getAt (b :: rest) = none := by cases b <;> rfl
@[simp] theorem getAt_blind_cons (h : Digest50) (b : Bool) (rest : BitPrefix) :
    (UmemTree.blindSibling h).getAt (b :: rest) = none := by cases b <;> rfl

/-- Helper structurally recursive on the bit prefix so `setAt t [] sub = some sub` holds definitionally. -/
def setAtAux : BitPrefix → UmemTree → UmemTree → Option UmemTree
  | [], _, sub => some sub
  | false :: rest, .branch l r, sub => (setAtAux rest l sub).map fun l' => .branch l' r
  | true :: rest, .branch l r, sub => (setAtAux rest r sub).map fun r' => .branch l r'
  | _ :: _, _, _ => none

/-- Replace the whole subtree at `p` with `sub`. Refuses (`none`) to descend inside any atomic
`leaf`, `blindSibling`, or `empty` slot. -/
abbrev setAt (t : UmemTree) (p : BitPrefix) (sub : UmemTree) : Option UmemTree :=
  setAtAux p t sub

@[simp] theorem setAt_nil (t sub : UmemTree) : t.setAt [] sub = some sub := rfl
@[simp] theorem setAt_branch_false (l r sub : UmemTree) (rest : BitPrefix) :
    (UmemTree.branch l r).setAt (false :: rest) sub = (l.setAt rest sub).map fun l' => .branch l' r := rfl
@[simp] theorem setAt_branch_true (l r sub : UmemTree) (rest : BitPrefix) :
    (UmemTree.branch l r).setAt (true :: rest) sub = (r.setAt rest sub).map fun r' => .branch l r' := rfl
@[simp] theorem setAt_empty_cons (b : Bool) (rest : BitPrefix) (sub : UmemTree) :
    UmemTree.empty.setAt (b :: rest) sub = none := by cases b <;> rfl
@[simp] theorem setAt_leaf_cons (s : UmemLeaf) (b : Bool) (rest : BitPrefix) (sub : UmemTree) :
    (UmemTree.leaf s).setAt (b :: rest) sub = none := by cases b <;> rfl
@[simp] theorem setAt_blind_cons (h : Digest50) (b : Bool) (rest : BitPrefix) (sub : UmemTree) :
    (UmemTree.blindSibling h).setAt (b :: rest) sub = none := by cases b <;> rfl

/-- Replace the subtree at `p` by a `50 B` `blindSibling` holding its exact `Digest50` root. -/
def blindAt (H : UmemHash) (t : UmemTree) (p : BitPrefix) : Option UmemTree :=
  match t.getAt p with
  | some sub => t.setAt p (.blindSibling (sub.root H))
  | none => none

/-- Whether a `setAt` at `p` succeeds whenever `getAt` at `p` succeeds. -/
theorem setAt_isSome_of_getAt (t : UmemTree) (p : BitPrefix) (sub : UmemTree)
    (h : (t.getAt p).isSome = true) : ∃ t', t.setAt p sub = some t' := by
  induction p generalizing t with
  | nil => exact ⟨sub, rfl⟩
  | cons b rest ih =>
    cases t with
    | empty | leaf _ | blindSibling _ => simp at h
    | branch l r =>
      cases b with
      | false =>
        obtain ⟨l', hl'⟩ := ih l h
        exact ⟨.branch l' r, by simp [hl']⟩
      | true =>
        obtain ⟨r', hr'⟩ := ih r h
        exact ⟨.branch l r', by simp [hr']⟩

/-- `setAt` succeeds implies `getAt` at the same prefix was `some`. -/
theorem getAt_isSome_of_setAt {t t' sub : UmemTree} {p : BitPrefix}
    (h : t.setAt p sub = some t') : (t.getAt p).isSome = true := by
  induction p generalizing t t' with
  | nil => rfl
  | cons b rest ih =>
    cases t with
    | empty | leaf _ | blindSibling _ => simp at h
    | branch l r =>
      cases b with
      | false =>
        simp only [setAt_branch_false, Option.map_eq_some_iff] at h
        obtain ⟨l', hl', _⟩ := h
        exact ih hl'
      | true =>
        simp only [setAt_branch_true, Option.map_eq_some_iff] at h
        obtain ⟨r', hr', _⟩ := h
        exact ih hr'

/-- Reading back the prefix written by `setAt` returns the written subtree. -/
theorem getAt_setAt_same {t t' sub : UmemTree} {p : BitPrefix}
    (h : t.setAt p sub = some t') : t'.getAt p = some sub := by
  induction p generalizing t t' with
  | nil =>
    simp only [setAt_nil, Option.some.injEq] at h
    subst h; rfl
  | cons b rest ih =>
    cases t with
    | empty | leaf _ | blindSibling _ => simp at h
    | branch l r =>
      cases b with
      | false =>
        simp only [setAt_branch_false, Option.map_eq_some_iff] at h
        obtain ⟨l', hl', rfl⟩ := h
        exact ih hl'
      | true =>
        simp only [setAt_branch_true, Option.map_eq_some_iff] at h
        obtain ⟨r', hr', rfl⟩ := h
        exact ih hr'

/-- Writing at `p1` leaves every `BitPrefix.Disjoint` prefix `p2` untouched. -/
theorem getAt_setAt_disjoint {t t' sub : UmemTree} {p1 p2 : BitPrefix}
    (hdis : BitPrefix.Disjoint p1 p2) (hset : t.setAt p1 sub = some t') :
    t'.getAt p2 = t.getAt p2 := by
  induction p1 generalizing p2 t t' with
  | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
  | cons b1 r1 ih =>
    cases p2 with
    | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
    | cons b2 r2 =>
      cases t with
      | empty | leaf _ | blindSibling _ => simp at hset
      | branch l r =>
        cases b1 <;> cases b2
        · -- false, false
          simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [setAt_branch_false, Option.map_eq_some_iff] at hset
          obtain ⟨l', hl', rfl⟩ := hset
          exact ih (p2 := r2) hdis hl'
        · -- false, true
          simp only [setAt_branch_false, Option.map_eq_some_iff] at hset
          obtain ⟨l', _, rfl⟩ := hset
          rfl
        · -- true, false
          simp only [setAt_branch_true, Option.map_eq_some_iff] at hset
          obtain ⟨r', _, rfl⟩ := hset
          rfl
        · -- true, true
          simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [setAt_branch_true, Option.map_eq_some_iff] at hset
          obtain ⟨r', hr', rfl⟩ := hset
          exact ih (p2 := r2) hdis hr'

/-- Replacing a subtree at `p` by another subtree with the same `Digest50` root leaves the
whole tree's `Digest50` root identical. -/
theorem root_setAt_of_same_root (H : UmemHash) {t t' sub old : UmemTree} {p : BitPrefix}
    (hget : t.getAt p = some old) (hset : t.setAt p sub = some t')
    (hroot : sub.root H = old.root H) : t'.root H = t.root H := by
  induction p generalizing t t' with
  | nil =>
    simp only [getAt_nil, Option.some.injEq] at hget
    simp only [setAt_nil, Option.some.injEq] at hset
    subst hget; subst hset; exact hroot
  | cons b rest ih =>
    cases t with
    | empty | leaf _ | blindSibling _ => simp at hset
    | branch l r =>
      cases b with
      | false =>
        simp only [setAt_branch_false, Option.map_eq_some_iff] at hset
        obtain ⟨l', hl', rfl⟩ := hset
        simp only [root_branch, ih hget hl']
      | true =>
        simp only [setAt_branch_true, Option.map_eq_some_iff] at hset
        obtain ⟨r', hr', rfl⟩ := hset
        simp only [root_branch, ih hget hr']

/-- **Blinding any resolvable subtree preserves the exact `Digest50` root.** -/
theorem blindAt_root_eq (H : UmemHash) {t tb : UmemTree} {p : BitPrefix}
    (hb : t.blindAt H p = some tb) : tb.root H = t.root H := by
  unfold blindAt at hb
  cases hg : t.getAt p with
  | none => simp [hg] at hb
  | some sub =>
    simp only [hg] at hb
    exact root_setAt_of_same_root H hg hb rfl

/-- Writes to `BitPrefix.Disjoint` prefixes commute identically on `UmemTree`. -/
theorem setAt_disjoint_comm {t t1 t12 sub1 sub2 : UmemTree} {p1 p2 : BitPrefix}
    (hdis : BitPrefix.Disjoint p1 p2)
    (h1 : t.setAt p1 sub1 = some t1)
    (h2 : t1.setAt p2 sub2 = some t12) :
    ∃ t2, t.setAt p2 sub2 = some t2 ∧ t2.setAt p1 sub1 = some t12 := by
  induction p1 generalizing p2 t t1 t12 with
  | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
  | cons b1 r1 ih =>
    cases p2 with
    | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
    | cons b2 r2 =>
      cases t with
      | empty | leaf _ | blindSibling _ => simp at h1
      | branch l r =>
        cases b1 <;> cases b2
        · -- false, false
          simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [setAt_branch_false, Option.map_eq_some_iff] at h1
          obtain ⟨l1, hl1, rfl⟩ := h1
          simp only [setAt_branch_false, Option.map_eq_some_iff] at h2
          obtain ⟨l12, hl12, rfl⟩ := h2
          obtain ⟨l2, hl2, hl21⟩ := ih (p2 := r2) hdis hl1 hl12
          exact ⟨.branch l2 r, by simp [hl2], by simp [hl21]⟩
        · -- false, true
          simp only [setAt_branch_false, Option.map_eq_some_iff] at h1
          obtain ⟨l1, hl1, rfl⟩ := h1
          simp only [setAt_branch_true, Option.map_eq_some_iff] at h2
          obtain ⟨r2, hr2, rfl⟩ := h2
          exact ⟨.branch l r2, by simp [hr2], by simp [hl1]⟩
        · -- true, false
          simp only [setAt_branch_true, Option.map_eq_some_iff] at h1
          obtain ⟨r1', hr1', rfl⟩ := h1
          simp only [setAt_branch_false, Option.map_eq_some_iff] at h2
          obtain ⟨l2, hl2, rfl⟩ := h2
          exact ⟨.branch l2 r, by simp [hl2], by simp [hr1']⟩
        · -- true, true
          simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [setAt_branch_true, Option.map_eq_some_iff] at h1
          obtain ⟨r1', hr1', rfl⟩ := h1
          simp only [setAt_branch_true, Option.map_eq_some_iff] at h2
          obtain ⟨r12, hr12, rfl⟩ := h2
          obtain ⟨r2, hr2, hr21⟩ := ih (p2 := r2) hdis hr1' hr12
          exact ⟨.branch l r2, by simp [hr2], by simp [hr21]⟩

/-- Two trees that agree everywhere except at a prefix `p` where both have equal roots have
equal roots; conversely, two trees without `blindSibling` nodes that share the same `Digest50`
root are structurally equal OR two of the `UmemHashInput`s hashed for them collide under `H.eval`. -/
def isUnblinded : UmemTree → Bool
  | .empty => true
  | .leaf _ => true
  | .blindSibling _ => false
  | .branch l r => l.isUnblinded && r.isUnblinded

theorem unblinded_root_binding_or_collision (H : UmemHash) (t1 t2 : UmemTree)
    (hu1 : t1.isUnblinded = true) (hu2 : t2.isUnblinded = true)
    (hroot : t1.root H = t2.root H) :
    t1 = t2 ∨ Dsig.CollisionIn H.eval (t1.hashInputs H ++ t2.hashInputs H) := by
  induction t1 generalizing t2 with
  | empty =>
    cases t2 with
    | empty => exact .inl rfl
    | leaf s =>
      exact .inr ⟨.empty, List.mem_append_left _ List.mem_cons_self,
        .leaf s, List.mem_append_right _ List.mem_cons_self, by simp, hroot⟩
    | blindSibling _ => simp [isUnblinded] at hu2
    | branch l r =>
      exact .inr ⟨.empty, List.mem_append_left _ List.mem_cons_self,
        .branch (l.root H) (r.root H), List.mem_append_right _ List.mem_cons_self, by simp, hroot⟩
  | leaf s1 =>
    cases t2 with
    | empty =>
      exact .inr ⟨.leaf s1, List.mem_append_left _ List.mem_cons_self,
        .empty, List.mem_append_right _ List.mem_cons_self, by simp, hroot⟩
    | leaf s2 =>
      by_cases h : s1 = s2
      · exact .inl (congrArg UmemTree.leaf h)
      · exact .inr ⟨.leaf s1, List.mem_append_left _ List.mem_cons_self,
          .leaf s2, List.mem_append_right _ List.mem_cons_self, by simpa using h, hroot⟩
    | blindSibling _ => simp [isUnblinded] at hu2
    | branch l r =>
      exact .inr ⟨.leaf s1, List.mem_append_left _ List.mem_cons_self,
        .branch (l.root H) (r.root H), List.mem_append_right _ List.mem_cons_self, by simp, hroot⟩
  | blindSibling _ => simp [isUnblinded] at hu1
  | branch l1 r1 ihl ihr =>
    simp only [isUnblinded, Bool.and_eq_true] at hu1
    cases t2 with
    | empty =>
      exact .inr ⟨.branch (l1.root H) (r1.root H), List.mem_append_left _ List.mem_cons_self,
        .empty, List.mem_append_right _ List.mem_cons_self, by simp, hroot⟩
    | leaf s2 =>
      exact .inr ⟨.branch (l1.root H) (r1.root H), List.mem_append_left _ List.mem_cons_self,
        .leaf s2, List.mem_append_right _ List.mem_cons_self, by simp, hroot⟩
    | blindSibling _ => simp [isUnblinded] at hu2
    | branch l2 r2 =>
      simp only [isUnblinded, Bool.and_eq_true] at hu2
      by_cases hlr : l1.root H = l2.root H ∧ r1.root H = r2.root H
      · rcases ihl l2 hu1.1 hu2.1 hlr.1 with rfl | hc
        · rcases ihr r2 hu1.2 hu2.2 hlr.2 with rfl | hc2
          · exact .inl rfl
          · exact .inr (hc2.mono fun z hz => by
              rcases List.mem_append.mp hz with hz | hz
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz)))
        · exact .inr (hc.mono fun z hz => by
            rcases List.mem_append.mp hz with hz | hz
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz)))
      · exact .inr ⟨.branch (l1.root H) (r1.root H), List.mem_append_left _ List.mem_cons_self,
          .branch (l2.root H) (r2.root H), List.mem_append_right _ List.mem_cons_self,
          by simpa using hlr, hroot⟩

end UmemTree

/-! ## 3. The Atomic-Page `Frameable` Law and Blind-Frame Root Invariance -/

/-- Certified Framing Split.
A framing split of `t` into an active transition region at `pActive` and an untouched sibling
frame at `pFrame` is well-typed only when:
1. `BitPrefix.Disjoint pActive pFrame` (strict prefix orthogonality);
2. Both `pActive` and `pFrame` resolve to whole subtrees of `t` (`getAt` returns `some`), which
   statically bans sub-slice framing inside an atomic `rwTwistPage` polynomial commitment. -/
structure Frameable (t : UmemTree) (pActive pFrame : BitPrefix) : Prop where
  disjoint : BitPrefix.Disjoint pActive pFrame
  activeResolvable : (t.getAt pActive).isSome = true
  frameResolvable : (t.getAt pFrame).isSome = true

/-- **Spatial Separating Conjunction (`SpatialSep`, `p1 ↦ s1 * p2 ↦ s2`).**
Witnesses that `t` contains `s1` at `p1` and `s2` at `p2` at strictly prefix-disjoint locations. -/
structure SpatialSep (t : UmemTree) (p1 p2 : BitPrefix) (s1 s2 : UmemTree) : Prop where
  disjoint : BitPrefix.Disjoint p1 p2
  left_eq : t.getAt p1 = some s1
  right_eq : t.getAt p2 = some s2

theorem SpatialSep.toFrameable {t s1 s2 : UmemTree} {p1 p2 : BitPrefix}
    (h : SpatialSep t p1 p2 s1 s2) : Frameable t p1 p2 where
  disjoint := h.disjoint
  activeResolvable := by simp [h.left_eq]
  frameResolvable := by simp [h.right_eq]

theorem SpatialSep.symm {t s1 s2 : UmemTree} {p1 p2 : BitPrefix}
    (h : SpatialSep t p1 p2 s1 s2) : SpatialSep t p2 p1 s2 s1 where
  disjoint := BitPrefix.disjoint_symm h.disjoint
  left_eq := h.right_eq
  right_eq := h.left_eq

/-- Canonical two-region spatial product `s1 * s2` placed at `[false]` and `[true]`. -/
theorem spatialSep_branch (s1 s2 : UmemTree) :
    SpatialSep (.branch s1 s2) [false] [true] s1 s2 where
  disjoint := BitPrefix.disjoint_cons_ne (by decide) [] []
  left_eq := rfl
  right_eq := rfl

/-- Blind-Frame Root Invariance:
For any `Frameable t pActive pFrame` split and any post-transition subtree `tActive'` replacing
`pActive` (`t.setAt pActive tActive' = some t'`):
1. Blinding `pFrame` in `t` (`t.blindAt H pFrame = some tBlind`) succeeds and yields the
   identical pre-transition `Digest50` root `tBlind.root H = t.root H`;
2. `tBlind` exposes the exact same active subtree at `pActive` (`tBlind.getAt pActive = t.getAt pActive`),
   so the prover never opens a single byte of `pFrame`;
3. Applying the same active transition `tActive'` on `tBlind` succeeds (`tBlind.setAt pActive tActive' = some tBlind'`),
   yields the identical post-transition `Digest50` root `tBlind'.root H = t'.root H`, and
   equals blinding `pFrame` in `t'` (`t'.blindAt H pFrame = some tBlind'`). -/
theorem blindFrame_root_invariant (H : UmemHash) (t t' tActive' : UmemTree)
    (pActive pFrame : BitPrefix)
    (hFrame : Frameable t pActive pFrame)
    (hStep : t.setAt pActive tActive' = some t') :
    ∃ tBlind tBlind' : UmemTree,
      t.blindAt H pFrame = some tBlind ∧
      tBlind.root H = t.root H ∧
      tBlind.getAt pActive = t.getAt pActive ∧
      tBlind.setAt pActive tActive' = some tBlind' ∧
      t'.blindAt H pFrame = some tBlind' ∧
      tBlind'.root H = t'.root H := by
  cases hGetF : t.getAt pFrame with
  | none =>
    have hfr := hFrame.frameResolvable
    simp [hGetF] at hfr
  | some subF =>
    have hGetF' : t'.getAt pFrame = some subF := by
      rw [UmemTree.getAt_setAt_disjoint hFrame.disjoint hStep, hGetF]
    have hSetF' : ∃ tBlind', t'.setAt pFrame (.blindSibling (subF.root H)) = some tBlind' :=
      UmemTree.setAt_isSome_of_getAt t' pFrame _ (by simp [hGetF'])
    obtain ⟨tBlind', hSetF'⟩ := hSetF'
    obtain ⟨tBlind, hSetF, hBlindStep⟩ :=
      UmemTree.setAt_disjoint_comm hFrame.disjoint hStep hSetF'
    have hBlindPre : t.blindAt H pFrame = some tBlind := by
      simp [UmemTree.blindAt, hGetF, hSetF]
    have hBlindPost : t'.blindAt H pFrame = some tBlind' := by
      simp [UmemTree.blindAt, hGetF', hSetF']
    refine ⟨tBlind, tBlind', hBlindPre,
      UmemTree.blindAt_root_eq H hBlindPre,
      UmemTree.getAt_setAt_disjoint (BitPrefix.disjoint_symm hFrame.disjoint) hSetF,
      hBlindStep, hBlindPost, UmemTree.blindAt_root_eq H hBlindPost⟩

/-! ## 4. Layout-Free Spatial Floor Exit (`spatial_floor_exit_layout_free`) -/

/-- A genesis floor exit transition defined strictly on the immutable floor subtree `sFloor`
(emitting post-floor state and balanced conservation deltas, completely oblivious to any future
extension subtrees). -/
abbrev FloorExitFn := UmemTree → Option (UmemTree × DeltaVec)

/-- Execute a floor exit function confined strictly to prefix `pFloor` on a `UmemTree`. -/
def runFloorExitAt (exitFn : FloorExitFn) (pFloor : BitPrefix) (t : UmemTree) :
    Option (UmemTree × DeltaVec) :=
  match t.getAt pFloor with
  | none => none
  | some sFloor =>
    match exitFn sFloor with
    | none => none
    | some (sFloor', ds) =>
      (t.setAt pFloor sFloor').map fun t' => (t', ds)

/-- Layout-Free Spatial Floor Exit:
When an upgraded bushel extends its state spatially as `S_new = S_floor * S_ext`
(`SpatialSep tNew pFloor pExt sFloor sExt`, with `BitPrefix.Disjoint pFloor pExt`), any genesis
floor exit transition `exitFn sFloor = some (sFloor', ds)` executes directly on `tNew` by
carrying the ENTIRE arbitrary extension subtree `sExt` as a single `50 B` `blindSibling`:
1. The blinded state `tBlinded` has the exact same `Digest50` root as `tNew`
   (`tBlinded.root H = tNew.root H`);
2. Running the immutable genesis `exitFn` on `tBlinded` (zero bytes of `sExt` opened, zero
   knowledge of the upgraded bushel's layout or circuit) succeeds with the **exact same
   `DeltaVec`** and exact same post-state `Digest50` root as running on full `tNew`;
3. `sExt` is preserved bit-for-bit at `pExt` in `tNew'`, and `sFloor'` is installed at `pFloor`.
Zero layout-migration certificate or upgrade-circuit availability is required. -/
theorem spatial_floor_exit_layout_free (H : UmemHash) (exitFn : FloorExitFn)
    (tNew sFloor sExt sFloor' : UmemTree) (pFloor pExt : BitPrefix) (ds : DeltaVec)
    (hSep : SpatialSep tNew pFloor pExt sFloor sExt)
    (hExit : exitFn sFloor = some (sFloor', ds)) :
    ∃ tBlinded tBlinded' tNew' : UmemTree,
      tNew.blindAt H pExt = some tBlinded ∧
      tBlinded.root H = tNew.root H ∧
      runFloorExitAt exitFn pFloor tBlinded = some (tBlinded', ds) ∧
      runFloorExitAt exitFn pFloor tNew = some (tNew', ds) ∧
      tBlinded'.root H = tNew'.root H ∧
      tNew'.getAt pFloor = some sFloor' ∧
      tNew'.getAt pExt = some sExt := by
  obtain ⟨tNew', hSetNew⟩ :=
    UmemTree.setAt_isSome_of_getAt tNew pFloor sFloor' (by simp [hSep.left_eq])
  obtain ⟨tBlinded, tBlinded', hBlind, hPreRoot, hGetFloorBlind, hSetBlind, _, hPostRoot⟩ :=
    blindFrame_root_invariant H tNew tNew' sFloor' pFloor pExt hSep.toFrameable hSetNew
  have hRunNew : runFloorExitAt exitFn pFloor tNew = some (tNew', ds) := by
    simp [runFloorExitAt, hSep.left_eq, hExit, hSetNew]
  have hRunBlind : runFloorExitAt exitFn pFloor tBlinded = some (tBlinded', ds) := by
    simp [runFloorExitAt, hGetFloorBlind, hSep.left_eq, hExit, hSetBlind]
  refine ⟨tBlinded, tBlinded', tNew', hBlind, hPreRoot, hRunBlind, hRunNew, hPostRoot,
    UmemTree.getAt_setAt_same hSetNew,
    (UmemTree.getAt_setAt_disjoint hSep.disjoint hSetNew).trans hSep.right_eq⟩

/-- Spatial layout readability corollary for `MetaBushel`:
Any upgraded state tree of the canonical form `UmemTree.branch sFloor sExt` is directly readable
by a genesis floor verifier holding only `sFloor` and the single `50 B` sibling root `extHash`,
regardless of what layout `sExt` uses. -/
theorem spatial_branch_exit_readable (H : UmemHash) (exitFn : FloorExitFn)
    (sFloor sExt sFloor' : UmemTree) (ds : DeltaVec)
    (hExit : exitFn sFloor = some (sFloor', ds)) :
    let tNew := UmemTree.branch sFloor sExt
    let tBlind := UmemTree.branch sFloor (.blindSibling (sExt.root H))
    tBlind.root H = tNew.root H ∧
    runFloorExitAt exitFn [false] tBlind = some (.branch sFloor' (.blindSibling (sExt.root H)), ds) ∧
    (UmemTree.branch sFloor' (.blindSibling (sExt.root H))).root H =
      (UmemTree.branch sFloor' sExt).root H := by
  refine ⟨rfl, ?_, rfl⟩
  simp [runFloorExitAt, hExit]

/-! ## 5. Atomic `rwTwistPage` Step Semantics and Negative `#tooth` Counterexamples -/

/-- Apply a dense `UmemTwistZk` page transition (`oldCommit → newCommit`) at `pPage`, requiring
an opened `rwTwistPage` leaf with matching `logWords` and `oldCommit` (refuses `blindSibling` or
any non-`rwTwistPage` slot). -/
def applyRwTwistStep (t : UmemTree) (pPage : BitPrefix) (logWords : Nat)
    (oldCommit newCommit : Digest50) : Option UmemTree :=
  match t.getAt pPage with
  | some (.leaf (.rwTwistPage lw c)) =>
    if lw = logWords ∧ c = oldCommit then
      t.setAt pPage (.leaf (.rwTwistPage logWords newCommit))
    else none
  | _ => none

/-- Negative Tooth 1:
Sub-page framing inside a single `rwTwistPage` polynomial commitment is UNINHABITED in `Frameable`.
Even though `[false, false]` and `[false, true]` are `BitPrefix.Disjoint`, `UmemTree.getAt` never
descends past the indivisible `rwTwistPage` leaf, so neither sub-prefix resolves. -/
#tooth tooth_subpage_rwTwist_not_frameable :
    ∀ (logWords : Nat) (cRam cRom : Digest50),
      let t := UmemTree.branch (.leaf (.rwTwistPage logWords cRam)) (.leaf (.roShoutPage 8 cRom))
      BitPrefix.Disjoint [false, false] [false, true] ∧
      ¬ Frameable t [false, false] [false, true] ∧
      ¬ Frameable t [false, false] [true] := by
  intro logWords cRam cRom
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    have hact := h.activeResolvable
    simp at hact
  · intro h
    have hact := h.activeResolvable
    simp at hact

/-- Negative Tooth 2:
An ancestor prefix and its strict descendant can never form a `Frameable` split, even when both
resolve to valid subtrees in `t`. -/
#tooth tooth_ancestor_descendant_not_frameable :
    ∀ (s1 s2 s3 : UmemTree),
      let t := UmemTree.branch (.branch s1 s2) s3
      ¬ Frameable t [false] [false, true] ∧ ¬ Frameable t [] [true] := by
  intro s1 s2 s3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact BitPrefix.not_disjoint_append_right [false] [true] h.disjoint
  · exact BitPrefix.not_disjoint_append_right [] [true] h.disjoint

/-- Negative Tooth 3:
A `blindSibling` at the active prefix cannot execute an `rwTwistPage` transition (even if its
`50 B` hash matches the leaf hash): active transitions require opening the full atomic page. -/
#tooth tooth_blind_active_page_refuses_rwTwist_step :
    ∀ (H : UmemHash) (logWords : Nat) (cOld cNew cOther : Digest50),
      let leafHash := H.leafHash (.rwTwistPage logWords cOld)
      let tBlindedActive := UmemTree.branch (.blindSibling leafHash) (.leaf (.roShoutPage 8 cOther))
      applyRwTwistStep tBlindedActive [false] logWords cOld cNew = none := by
  intro H logWords cOld cNew cOther
  rfl

/-- Negative Tooth 4:
If an upgrade violates spatial separation by replacing the floor subtree at `[false]` with an
opaque `sealedRegion` instead of placing the extension at a `BitPrefix.Disjoint` prefix `[true]`,
an `rwTwistPage`-expecting genesis floor exit refuses (`none`) and no `SpatialSep` at `[false]`
and `[false]` exists. -/
#tooth tooth_overlapping_extension_breaks_floor_exit :
    ∀ (logWords : Nat) (cFloor cNew cExt : Digest50),
      let exitFn : FloorExitFn := fun s =>
        match s with
        | .leaf (.rwTwistPage lw c) =>
          if lw = logWords ∧ c = cFloor then some (.leaf (.rwTwistPage lw cNew), []) else none
        | _ => none
      let tBadUpgrade := UmemTree.branch (.leaf (.sealedRegion .opaqueFrame cExt)) .empty
      runFloorExitAt exitFn [false] tBadUpgrade = none ∧
      ¬ SpatialSep tBadUpgrade [false] [false]
          (.leaf (.rwTwistPage logWords cFloor)) (.leaf (.sealedRegion .opaqueFrame cExt)) := by
  intro logWords cFloor cNew cExt
  refine ⟨rfl, fun h => BitPrefix.disjoint_irrefl [false] h.disjoint⟩

end PanZk.Bushel.PrefixUmem
