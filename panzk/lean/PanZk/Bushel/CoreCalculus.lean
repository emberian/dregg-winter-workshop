import Dsig.Category.OpenPiop
import Dsig.Category.BlindedPortZk
import Dsig.Tooth
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.CoReceipt

/-! # `PanZk.Bushel.CoreCalculus` — Iris-Style Semantic PCM over `PrefixUmem` & Modal BI Logic

Semantic Partial Commutative Monoid (PCM / Camera) model of the BushelCore trinitarian calculus,
avoiding a brittle syntactic AST in favor of direct semantic resource algebras and BI propositions
(`BushelProp H := BushelRes → Prop`):

1. **Usage Semiring Grades (`UsageGrade := zero | one | join | many`)**:
   - Diamond preordered semiring (`zero ≤ one ≤ many`, `zero ≤ join ≤ many`) with idempotent
     confluent addition (`join + join = join`), linear escape (`one + one = many`), and Granule
     lax sub-distributivity (`r * s + r * t ≤ r * (s + t)`).
2. **Iris-Style Spatial `Umem` PCM (`umemOp`, `umemCore`) over `UmemTree`**:
   - `umemOp H a b : Option UmemTree`: partial composition of two partial views of a `UmemTree`:
     * `blindSibling h` acts as a root-checked unit (`op (blindSibling h) b = some b` iff
       `b.root H = h`), carrying zero write ownership;
     * `roShoutPage` and `opaqueFrame` sealed regions are persistent/duplicable (`op x x = some x`);
     * `rwTwistPage`, `saltedSparseMap`, and active sealed regions are **strictly exclusive**
       (`op (rwTwistPage ...) (rwTwistPage ...) = none`);
     * `branch l r` composes pointwise.
   - Proved PCM laws (`0 sorry`): commutativity (`umemOp_comm`), associativity (`umemOp_assoc`),
     **`root` homomorphism** (`umemOp_root_hom`), core idempotence (`umemCore_idem`), core
     duplication (`umemOp_core_self`), and core homomorphism (`umemCore_mono`).
   - **`umemCore H` (`!` Persistent KeyKOS Sensory Projection)**: strips every `rwTwistPage`,
     `saltedSparseMap`, `confluentJoin`, and active `sealedRegion` down to a `50 B` `blindSibling`
     while preserving every `roShoutPage` verbatim and preserving the exact `Digest50` root
     (`root_umemCore`, `umemCore_strips_mutable`, `umemCore_keeps_roShout`).
   - **Frame-Preserving Updates (`rwTwist_update_frame_preserving`)**: any transition of an owned
     `rwTwistPage` at `pActive` composes cleanly with every compatible frame `f`, preserving every
     `BitPrefix.Disjoint` frame subtree bit-for-bit.
3. **Authority & Epoch Product PCM (`AuthRes`, `BushelRes := UmemTree × AuthRes`)**:
   - Combines an **Epoch Agreement Camera** (`Option (BitVec 64)`) with a **Disjoint `AuthGrant`
     Budget-Slice PCM** (`GrantSlice.SliceDisjoint` across same-root grants) and region-refined
     `RegionScope.region b i pfx`.
   - `authCore` preserves verified epoch agreement while stripping all linear spending grants.
4. **Semantic BI & Modal Connectives (`BushelProp H`)**:
   - Separating conjunction `sep` (`P * Q`), persistent sensory comonad `bang` (`!P`), confluent
     modality `confluent` (`¡_⊔ P`), FLAC `seal lbl P` (`SealFunctor` + `CertRegime`), Garg–Pfenning
     `says p slice era φ` + modus ponens caveat discharge (`saysPending_discharge_sound`),
     coalgebraic `(S' ⊗ DeltaVec) ⊕ Refusal` refusal-invariance, and open session `Cut` (`yield`).
   - **KeyKOS Semantic Sensory Law (`keykos_semantic_sensory_law`)**: `!P` is freely duplicable
     (`bang_dup`) and can never assert ownership of any `rwTwistPage` or linear `AuthGrant`
     (`tooth_bang_cannot_own_rwTwist_or_grant`).
   - **Exposed Side-Condition Theorem (`says_sep_requires_compatible_era_and_disjoint_slices`)**:
     `(p says_{s1}@e1 A) * (p says_{s2}@e2 B)` holds ONLY when **`e1 = e2`** AND
     **`GrantSlice.SliceDisjoint s1 s2`** (paired with two `#tooth` counterexamples).
5. **Lowering Target Interface (`CoreToOpenPiopSpec`)**:
   - Maps each semantic connective to `Dsig.Category.OpenPiop`, `Dsig.Category.BlindedPortZk`,
     `PrefixUmem`, `CoReceipt`, `UmemTwistZk`, and `Authmesh` with exact `Prop` proof obligations. -/

namespace PanZk.Bushel.CoreCalculus

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open Dsig.Category

set_option autoImplicit false

/-! ## 1. Coeffect Usage Semiring (`{0, 1, ⊔, ω}`) -/

/-- Four-element usage grade algebra combining linearity (`0, 1, ω`) with idempotent confluent
semilattice usage (`⊔`). -/
inductive UsageGrade where
  | zero
  | one
  | join
  | many
  deriving DecidableEq, Repr

namespace UsageGrade

def le : UsageGrade → UsageGrade → Bool
  | .zero, _ => true
  | .one, .one => true
  | .one, .many => true
  | .join, .join => true
  | .join, .many => true
  | .many, .many => true
  | _, _ => false

def add : UsageGrade → UsageGrade → UsageGrade
  | .zero, u => u
  | u, .zero => u
  | .join, .join => .join
  | .one, .one => .many
  | .one, .join => .many
  | .join, .one => .many
  | .many, _ => .many
  | _, .many => .many

def joinBranch : UsageGrade → UsageGrade → UsageGrade
  | .zero, u => u
  | u, .zero => u
  | .one, .one => .one
  | .join, .join => .join
  | .one, .join => .many
  | .join, .one => .many
  | .many, _ => .many
  | _, .many => .many

def mul : UsageGrade → UsageGrade → UsageGrade
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, u => u
  | u, .one => u
  | .join, .join => .join
  | .join, .many => .many
  | .many, .join => .many
  | .many, .many => .many

theorem add_assoc (a b c : UsageGrade) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_comm (a b : UsageGrade) : add a b = add b a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : UsageGrade) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_comm (a b : UsageGrade) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem left_subdistrib (a b c : UsageGrade) :
    le (add (mul a b) (mul a c)) (mul a (add b c)) = true := by
  cases a <;> cases b <;> cases c <;> rfl
theorem right_subdistrib (a b c : UsageGrade) :
    le (add (mul a c) (mul b c)) (mul (add a b) c) = true := by
  cases a <;> cases b <;> cases c <;> rfl
theorem joinBranch_le_iff (a b c : UsageGrade) :
    le (joinBranch a b) c = true ↔ le a c = true ∧ le b c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- **Algebraic Tooth (`tooth_join_strict_distrib_fails`):**
Strict distributivity `join * (one + one) = join * one + join * one` fails (`many ≠ join`) because
`join + join = join`, `one + one = many`, and `many * join = many` (protecting `!` from capturing
mutable confluent handles); preordered sub-distributivity holds universally. -/
#tooth tooth_join_strict_distrib_fails :
    UsageGrade.mul .join (UsageGrade.add .one .one) ≠
      UsageGrade.add (UsageGrade.mul .join .one) (UsageGrade.mul .join .one) ∧
    UsageGrade.le
      (UsageGrade.add (UsageGrade.mul .join .one) (UsageGrade.mul .join .one))
      (UsageGrade.mul .join (UsageGrade.add .one .one)) = true := by
  decide

end UsageGrade

/-! ## 2. Region-Scoped Grants (`RegionScope`, `GrantSlice`) & Certification Regimes -/

/-- Refinement of `PanZk.Bushel.GrantScope` adding prefix-radix spatial region attenuation
`region b i pfx`. -/
inductive RegionScope where
  | any
  | bushel (bushelId : BushelId)
  | object (bushelId : BushelId) (instanceId : InstanceId)
  | region (bushelId : BushelId) (instanceId : InstanceId) (pfx : BitPrefix)
  deriving DecidableEq, Repr

namespace RegionScope

def ofGrantScope : GrantScope → RegionScope
  | .any => .any
  | .bushel b => .bushel b
  | .object b i => .object b i

def coversRegion : RegionScope → Target → BitPrefix → Bool
  | .any, _, _ => true
  | .bushel b, t, _ => decide (t.bushelId = b)
  | .object b i, t, _ => decide (t.bushelId = b) && decide (t.instanceId = i)
  | .region b i pfx, t, p =>
    decide (t.bushelId = b) && decide (t.instanceId = i) && BitPrefix.isPrefixB pfx p

def narrows : RegionScope → RegionScope → Bool
  | _, .any => true
  | .bushel b, .bushel b' => decide (b = b')
  | .object b _, .bushel b' => decide (b = b')
  | .region b _ _, .bushel b' => decide (b = b')
  | .object b i, .object b' i' => decide (b = b') && decide (i = i')
  | .region b i _, .object b' i' => decide (b = b') && decide (i = i')
  | .region b i pChild, .region b' i' pParent =>
    decide (b = b') && decide (i = i') && BitPrefix.isPrefixB pParent pChild
  | _, _ => false

theorem narrows_refl (s : RegionScope) : s.narrows s = true := by
  cases s with
  | any => rfl
  | «bushel» _ => simp [narrows]
  | object _ _ => simp [narrows]
  | region b i p =>
    simp [narrows, (BitPrefix.isPrefixB_iff p p).mpr (BitPrefix.isPrefix_refl p)]

theorem narrows_trans {a b c : RegionScope} (h1 : a.narrows b = true) (h2 : b.narrows c = true) :
    a.narrows c = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [narrows, Bool.and_eq_true, decide_eq_true_eq, BitPrefix.isPrefixB_iff] at h1 h2 ⊢
  all_goals first
    | rfl
    | exact absurd h1 Bool.false_ne_true
    | exact absurd h2 Bool.false_ne_true
    | exact h1.trans h2
    | exact h1.1.trans h2
    | exact h1.1.1.trans h2
    | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    | exact ⟨h1.1.1.trans h2.1, h1.1.2.trans h2.2⟩
    | exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩, BitPrefix.isPrefix_trans h2.2 h1.2⟩

theorem coversRegion_of_narrows {child parent : RegionScope} {t : Target} {p : BitPrefix}
    (hn : child.narrows parent = true) (hc : child.coversRegion t p = true) :
    parent.coversRegion t p = true := by
  cases child <;> cases parent <;>
    simp only [narrows, coversRegion, Bool.and_eq_true, decide_eq_true_eq, BitPrefix.isPrefixB_iff] at hn hc ⊢
  all_goals first
    | rfl
    | exact absurd hn Bool.false_ne_true
    | exact hc.trans hn
    | exact hc.1.trans hn
    | exact hc.1.1.trans hn
    | exact ⟨hc.1.trans hn.1, hc.2.trans hn.2⟩
    | exact ⟨hc.1.1.trans hn.1, hc.1.2.trans hn.2⟩
    | exact ⟨⟨hc.1.1.trans hn.1.1, hc.1.2.trans hn.1.2⟩, BitPrefix.isPrefix_trans hn.2 hc.2⟩

#tooth tooth_disjoint_region_scope_refused :
    ∀ (b : BushelId) (i : InstanceId) (p1 p2 : BitPrefix),
      BitPrefix.Disjoint p1 p2 →
      (RegionScope.region b i p1).coversRegion ⟨b, i⟩ p2 = false := by
  intro b i p1 p2 hdis
  have hnot := ((BitPrefix.disjoint_iff_not_prefix p1 p2).mp hdis).1
  have hbf : BitPrefix.isPrefixB p1 p2 = false := by
    cases hb : BitPrefix.isPrefixB p1 p2 with
    | false => rfl
    | true => exact absurd ((BitPrefix.isPrefixB_iff p1 p2).mp hb) hnot
  simp [RegionScope.coversRegion, hbf]

end RegionScope

/-- Capability attenuation slice connecting directly to `Authmesh.AuthGrant`. -/
structure GrantSlice where
  scope : RegionScope
  opsMask : BitVec 64
  offset : BitVec 64
  cap : BitVec 64
  expiryEra : BitVec 64
  caveats : List ThirdPartyCaveat
  deriving DecidableEq, Repr

namespace GrantSlice

def ofAuthGrant (g : AuthGrant) : GrantSlice where
  scope := RegionScope.ofGrantScope g.scope
  opsMask := g.opsMask
  offset := g.offset
  cap := g.cap
  expiryEra := g.expiryEra
  caveats := g.caveats

def sliceLo (s : GrantSlice) : Nat := s.offset.toNat
def sliceHi (s : GrantSlice) : Nat := s.offset.toNat + s.cap.toNat

/-- Two budget slices are disjoint (`[lo1, hi1) ∩ [lo2, hi2) = ∅`). -/
def SliceDisjoint (a b : GrantSlice) : Prop :=
  a.sliceHi ≤ b.sliceLo ∨ b.sliceHi ≤ a.sliceLo

instance (a b : GrantSlice) : Decidable (SliceDisjoint a b) := by
  unfold SliceDisjoint; infer_instance

theorem sliceDisjoint_symm {a b : GrantSlice} (h : SliceDisjoint a b) : SliceDisjoint b a :=
  h.elim Or.inr Or.inl

structure Attenuates (child parent : GrantSlice) : Prop where
  scope : child.scope.narrows parent.scope = true
  mask : child.opsMask &&& parent.opsMask = child.opsMask
  slice_lo : parent.sliceLo ≤ child.sliceLo
  slice_hi : child.sliceHi ≤ parent.sliceHi
  expiry : child.expiryEra.toNat ≤ parent.expiryEra.toNat
  caveats : ∀ cav ∈ parent.caveats, cav ∈ child.caveats

def dischargeCaveat (s : GrantSlice) (cav : ThirdPartyCaveat) : GrantSlice :=
  { s with caveats := s.caveats.filter fun c => decide (c ≠ cav) }

def dischargeSatisfies (tok : DischargeToken) (cav : ThirdPartyCaveat)
    (holder : PrincipalId) (t : Target) (evalEra : BitVec 64)
    (callDigest : Option Digest50 := none) : Bool :=
  tok.discharges cav holder t callDigest && decide (evalEra.toNat ≤ tok.expiryEra.toNat)

theorem dischargeCaveat_removes (s : GrantSlice) (cav : ThirdPartyCaveat) :
    cav ∉ (s.dischargeCaveat cav).caveats := by
  intro hmem; simp [dischargeCaveat] at hmem

end GrantSlice

/-- Proof / enforcement regime backing a sealed or authenticated statement. -/
inductive CertRegime where
  | zkProof
  | optimisticCourt (bondMin : Nat) (challengeEras : Nat)
  deriving DecidableEq, Repr

/-- FLAC label combining confidentiality functor strength and certification regime. -/
structure SealLabel where
  functor : SealFunctor
  regime : CertRegime
  deriving DecidableEq, Repr

/-! ## 3. Iris-Style Semantic PCM (`umemOp`, `umemCore`) over `UmemTree` -/

/-- Whether a `UmemLeaf` is persistently duplicable (read-only / sensory, never exclusive write). -/
def leafIsPersistent : UmemLeaf → Bool
  | .roShoutPage _ _ => true
  | .sealedRegion .opaqueFrame _ => true
  | _ => false

/-- Whether a `UmemTree` carries any exclusive mutable ownership (`rwTwistPage`, `saltedSparseMap`,
`confluentJoin`, or non-opaque `sealedRegion`) anywhere in its opened subtrees. -/
def treeHasMutable : UmemTree → Bool
  | .empty => false
  | .blindSibling _ => false
  | .leaf s => !(leafIsPersistent s)
  | .branch l r => treeHasMutable l || treeHasMutable r

/-- **`!` Persistent KeyKOS Sensory Core Projection (`umemCore`)**:
Strips every mutable leaf (`rwTwistPage`, `saltedSparseMap`, `confluentJoin`, active `sealedRegion`)
to its `50 B` `blindSibling` commitment while keeping every `roShoutPage` (and `opaqueFrame`)
verbatim! -/
def umemCore (H : UmemHash) : UmemTree → UmemTree
  | .empty => .empty
  | .blindSibling h => .blindSibling h
  | .leaf (.roShoutPage lw c) => .leaf (.roShoutPage lw c)
  | .leaf (.sealedRegion .opaqueFrame c) => .leaf (.sealedRegion .opaqueFrame c)
  | .leaf s => .blindSibling (H.leafHash s)
  | .branch l r => .branch (umemCore H l) (umemCore H r)

/-- **`umemCore` preserves the exact `Digest50` root of every `UmemTree`.** -/
theorem root_umemCore (H : UmemHash) (t : UmemTree) :
    (umemCore H t).root H = t.root H := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s =>
    cases s with
    | roShoutPage _ _ => rfl
    | rwTwistPage _ _ | confluentJoin _ | saltedSparseMap _ => rfl
    | sealedRegion f c =>
      cases f <;> rfl
  | branch l r ihl ihr =>
    simp [umemCore, UmemTree.root, ihl, ihr]

/-- **`umemCore` is strictly idempotent (`!(!A) = !A`).** -/
theorem umemCore_idem (H : UmemHash) (t : UmemTree) :
    umemCore H (umemCore H t) = umemCore H t := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s =>
    cases s with
    | roShoutPage _ _ | rwTwistPage _ _ | confluentJoin _ | saltedSparseMap _ => rfl
    | sealedRegion f c => cases f <;> rfl
  | branch l r ihl ihr =>
    simp [umemCore, ihl, ihr]

/-- **`umemCore` strips ALL mutable/exclusive ownership (KeyKOS Transitive Sensory Law on `UmemTree`).** -/
theorem umemCore_strips_mutable (H : UmemHash) (t : UmemTree) :
    treeHasMutable (umemCore H t) = false := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s =>
    cases s with
    | roShoutPage _ _ | rwTwistPage _ _ | confluentJoin _ | saltedSparseMap _ => rfl
    | sealedRegion f c => cases f <;> rfl
  | branch l r ihl ihr =>
    simp [umemCore, treeHasMutable, ihl, ihr]

/-- **`umemCore` keeps read-only `roShoutPage` verbatim and strips `rwTwistPage` to `blindSibling`.** -/
theorem umemCore_rw_vs_ro (H : UmemHash) (lw : Nat) (c : Digest50) :
    umemCore H (.leaf (.rwTwistPage lw c)) = .blindSibling (H.leafHash (.rwTwistPage lw c)) ∧
    umemCore H (.leaf (.roShoutPage lw c)) = .leaf (.roShoutPage lw c) :=
  ⟨rfl, rfl⟩

/-- **Iris Partial Commutative Monoid composition `umemOp H a b` on `UmemTree`:**
- `.blindSibling h` composes with any subtree whose `root H = h` (yielding the opened subtree);
- Persistent leaves (`roShoutPage`, `opaqueFrame`) duplicate when equal;
- Exclusive mutable leaves (`rwTwistPage`, `saltedSparseMap`, active `sealedRegion`) NEVER duplicate
  (`none`);
- `branch` nodes compose recursively pointwise. -/
def umemOp (H : UmemHash) : UmemTree → UmemTree → Option UmemTree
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
  | .leaf s1, .leaf s2 => if s1 = s2 ∧ leafIsPersistent s1 = true then some (.leaf s1) else none
  | .leaf _, .branch _ _ => none
  | .branch l r, .blindSibling h =>
    if H.branchHash (l.root H) (r.root H) = h then some (.branch l r) else none
  | .branch _ _, .empty => none
  | .branch _ _, .leaf _ => none
  | .branch l1 r1, .branch l2 r2 =>
    match umemOp H l1 l2, umemOp H r1 r2 with
    | some l, some r => some (.branch l r)
    | _, _ => none

/-- **PCM Law 1 (`umemOp_root_hom`): `root H` is a strict homomorphism / agreement invariant.** -/
theorem umemOp_root_hom (H : UmemHash) :
    ∀ {a b c : UmemTree}, umemOp H a b = some c →
      a.root H = c.root H ∧ b.root H = c.root H
  | .blindSibling h, b, c, hop => by
    cases b <;> simp only [umemOp] at hop <;> split at hop <;>
      first | (rename_i hr; cases hop; exact ⟨hr.symm, rfl⟩) | cases hop
  | .empty, .blindSibling h, c, hop
  | .leaf _, .blindSibling h, c, hop
  | .branch _ _, .blindSibling h, c, hop => by
    simp only [umemOp] at hop
    split at hop
    · rename_i hr; cases hop; exact ⟨rfl, hr.symm⟩
    · cases hop
  | .empty, .empty, c, hop => by
    simp only [umemOp, Option.some.injEq] at hop; subst hop; exact ⟨rfl, rfl⟩
  | .leaf s1, .leaf s2, c, hop => by
    simp only [umemOp] at hop
    split at hop
    · rename_i h; cases hop; rw [h.1]; exact ⟨rfl, rfl⟩
    · cases hop
  | .branch l1 r1, .branch l2 r2, c, hop => by
    simp only [umemOp] at hop
    cases hl : umemOp H l1 l2 with
    | none => simp [hl] at hop
    | some l =>
      cases hr : umemOp H r1 r2 with
      | none => simp [hl, hr] at hop
      | some r =>
        simp only [hl, hr, Option.some.injEq] at hop
        subst hop
        obtain ⟨hl1, hl2⟩ := umemOp_root_hom H hl
        obtain ⟨hr1, hr2⟩ := umemOp_root_hom H hr
        simp [UmemTree.root, hl1, hl2, hr1, hr2]
  | .empty, .leaf _, _, hop | .empty, .branch _ _, _, hop
  | .leaf _, .empty, _, hop | .leaf _, .branch _ _, _, hop
  | .branch _ _, .empty, _, hop | .branch _ _, .leaf _, _, hop => by
    simp [umemOp] at hop

/-- **PCM Law 2 (`umemOp_comm`): `umemOp` is strictly commutative.** -/
theorem umemOp_comm (H : UmemHash) : ∀ (a b : UmemTree), umemOp H a b = umemOp H b a
  | .blindSibling h1, .blindSibling h2 => by
    simp only [umemOp]
    by_cases h : h1 = h2
    · subst h; simp
    · have h' : h2 ≠ h1 := fun e => h e.symm
      simp [h, h']
  | .blindSibling h, .empty => by simp [umemOp]
  | .blindSibling h, .leaf s => by simp [umemOp]
  | .blindSibling h, .branch l r => by simp [umemOp]
  | .empty, .blindSibling h => by simp [umemOp]
  | .leaf s, .blindSibling h => by simp [umemOp]
  | .branch l r, .blindSibling h => by simp [umemOp]
  | .empty, .empty => rfl
  | .leaf s1, .leaf s2 => by
    simp only [umemOp]
    by_cases h : s1 = s2
    · subst h; simp
    · have h' : s2 ≠ s1 := fun e => h e.symm
      simp [h, h']
  | .branch l1 r1, .branch l2 r2 => by
    simp only [umemOp, umemOp_comm H l1 l2, umemOp_comm H r1 r2]
  | .empty, .leaf _ | .empty, .branch _ _
  | .leaf _, .empty | .leaf _, .branch _ _
  | .branch _ _, .empty | .branch _ _, .leaf _ => rfl

/-- Helper: `umemOp H (.blindSibling h) x` simplified for arbitrary `x`. -/
@[simp] theorem umemOp_blind_left (H : UmemHash) (h : Digest50) (x : UmemTree) :
    umemOp H (.blindSibling h) x = if x.root H = h then some x else none := by
  cases x <;> rfl

@[simp] theorem umemOp_blind_right (H : UmemHash) (x : UmemTree) (h : Digest50) :
    umemOp H x (.blindSibling h) = if x.root H = h then some x else none := by
  rw [umemOp_comm, umemOp_blind_left]

/-- **PCM Law 3 (`umemOp_assoc`): `umemOp` is strictly associative.** -/
theorem umemOp_assoc (H : UmemHash) :
    ∀ (a b c : UmemTree),
      (umemOp H a b).bind (fun ab => umemOp H ab c) =
      (umemOp H b c).bind (fun bc => umemOp H a bc)
  | .blindSibling h, b, c => by
    simp only [umemOp_blind_left]
    cases hbc : umemOp H b c with
    | none =>
      split <;> simp [hbc]
    | some bc =>
      obtain ⟨hb, _⟩ := umemOp_root_hom H hbc
      simp only [Option.bind_some, hb]
      split
      · simp [hbc]
      · rfl
  | a, b, .blindSibling h => by
    simp only [umemOp_blind_right]
    cases hab : umemOp H a b with
    | none =>
      split <;> simp [hab]
    | some ab =>
      obtain ⟨_, hb⟩ := umemOp_root_hom H hab
      simp only [Option.bind_some, hb]
      split
      · simp [hab]
      · rfl
  | a, .blindSibling h, c => by
    simp only [umemOp_blind_right, umemOp_blind_left]
    by_cases ha : a.root H = h <;> by_cases hc : c.root H = h <;> simp [ha, hc]
    · cases hac : umemOp H a c with
      | none => rfl
      | some ac =>
        obtain ⟨ha', hc'⟩ := umemOp_root_hom H hac
        exact absurd (ha'.symm.trans ha) (by rw [← hc']; exact hc)
    · cases hac : umemOp H a c with
      | none => rfl
      | some ac =>
        obtain ⟨ha', hc'⟩ := umemOp_root_hom H hac
        exact absurd (hc'.symm.trans hc) (by rw [← ha']; exact ha)
  | .empty, .empty, .empty => rfl
  | .leaf s1, .leaf s2, .leaf s3 => by
    simp only [umemOp]
    by_cases h12 : s1 = s2 ∧ leafIsPersistent s1 = true
    · rcases h12 with ⟨rfl, hp⟩
      by_cases h13 : s1 = s3
      · subst h13; simp [umemOp, hp]
      · simp [umemOp, hp, h13]
    · simp only [h12, ↓reduceIte, Option.bind_none]
      by_cases h23 : s2 = s3 ∧ leafIsPersistent s2 = true
      · rcases h23 with ⟨rfl, hp2⟩
        simp only [hp2, and_self, ↓reduceIte, Option.bind_some]
        have : ¬ (s1 = s2 ∧ leafIsPersistent s1 = true) := h12
        simp [umemOp, this]
      · simp [h23]
  | .branch l1 r1, .branch l2 r2, .branch l3 r3 => by
    have ihl := umemOp_assoc H l1 l2 l3
    have ihr := umemOp_assoc H r1 r2 r3
    have hLeft :
        (umemOp H (.branch l1 r1) (.branch l2 r2)).bind (fun ab => umemOp H ab (.branch l3 r3)) =
        match (umemOp H l1 l2).bind (fun l => umemOp H l l3),
              (umemOp H r1 r2).bind (fun r => umemOp H r r3) with
        | some l, some r => some (.branch l r)
        | _, _ => none := by
      simp only [umemOp]
      cases umemOp H l1 l2 <;> cases umemOp H r1 r2 <;> simp [umemOp]
    have hRight :
        (umemOp H (.branch l2 r2) (.branch l3 r3)).bind (fun bc => umemOp H (.branch l1 r1) bc) =
        match (umemOp H l2 l3).bind (fun l => umemOp H l1 l),
              (umemOp H r2 r3).bind (fun r => umemOp H r1 r) with
        | some l, some r => some (.branch l r)
        | _, _ => none := by
      simp only [umemOp]
      cases umemOp H l2 l3 <;> cases umemOp H r2 r3 <;> simp [umemOp]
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
    simp [umemOp]
    try (split <;> simp [umemOp])
    try (cases umemOp H _ _ <;> cases umemOp H _ _ <;> simp [umemOp])

/-- **PCM Law 4 (`umemOp_core_self`): Iris core duplication `core a · a = a`.** -/
theorem umemOp_core_self (H : UmemHash) (a : UmemTree) :
    umemOp H (umemCore H a) a = some a := by
  induction a with
  | empty => rfl
  | blindSibling h => simp [umemCore]
  | leaf s =>
    cases s with
    | roShoutPage _ _ => simp [umemCore, umemOp, leafIsPersistent]
    | rwTwistPage _ _ | confluentJoin _ | saltedSparseMap _ =>
      simp [umemCore, UmemTree.root]
    | sealedRegion f c =>
      cases f <;> simp [umemCore, umemOp, leafIsPersistent, UmemTree.root]
  | branch l r ihl ihr =>
    simp [umemCore, umemOp, ihl, ihr]

/-- **PCM Law 5 (`umemCore_mono`): `umemCore` is a PCM homomorphism.** -/
theorem umemCore_mono (H : UmemHash) :
    ∀ {a b c : UmemTree}, umemOp H a b = some c →
      umemOp H (umemCore H a) (umemCore H b) = some (umemCore H c)
  | .blindSibling h, b, c, hop => by
    simp only [umemOp_blind_left] at hop
    split at hop
    · rename_i hr; cases hop
      simp [umemCore, umemOp_blind_left, root_umemCore, hr]
    · cases hop
  | .empty, .blindSibling h, c, hop
  | .leaf _, .blindSibling h, c, hop
  | .branch _ _, .blindSibling h, c, hop => by
    simp only [umemOp_blind_right] at hop
    split at hop
    · rename_i hr; cases hop
      show umemOp H (umemCore H _) (.blindSibling h) = some (umemCore H _)
      simp [umemOp_blind_right, root_umemCore, hr]
    · cases hop
  | .empty, .empty, c, hop => by
    simp only [umemOp, Option.some.injEq] at hop; subst hop; rfl
  | .leaf s1, .leaf s2, c, hop => by
    simp only [umemOp] at hop
    split at hop
    · rename_i h; cases hop
      rcases h with ⟨rfl, hp⟩
      cases s1 with
      | roShoutPage _ _ => simp [umemCore, umemOp, leafIsPersistent]
      | sealedRegion f _ =>
        cases f <;> simp [leafIsPersistent] at hp
        simp [umemCore, umemOp, leafIsPersistent]
      | _ => simp [leafIsPersistent] at hp
    · cases hop
  | .branch l1 r1, .branch l2 r2, c, hop => by
    simp only [umemOp] at hop
    cases hl : umemOp H l1 l2 with
    | none => simp [hl] at hop
    | some l =>
      cases hr : umemOp H r1 r2 with
      | none => simp [hl, hr] at hop
      | some r =>
        simp only [hl, hr, Option.some.injEq] at hop
        subst hop
        simp [umemCore, umemOp, umemCore_mono H hl, umemCore_mono H hr]
  | .empty, .leaf _, _, hop | .empty, .branch _ _, _, hop
  | .leaf _, .empty, _, hop | .leaf _, .branch _ _, _, hop
  | .branch _ _, .empty, _, hop | .branch _ _, .leaf _, _, hop => by
    simp [umemOp] at hop

/-- **Exclusivity of `rwTwistPage` (`umemOp_rw_exclusive`):**
Two views that both hold an opened `rwTwistPage` at the same prefix can NEVER compose (`none`). -/
theorem umemOp_rw_exclusive (H : UmemHash) (lw1 lw2 : Nat) (c1 c2 : Digest50) :
    umemOp H (.leaf (.rwTwistPage lw1 c1)) (.leaf (.rwTwistPage lw2 c2)) = none := by
  simp [umemOp, leafIsPersistent]

/-- Re-anchor any compatible frame `f` after view `a` updates an owned leaf at `pActive` to `a'`:
if `f` carries a `.blindSibling _` on the path to `pActive`, update its root hash to `a'.root H`;
if `f` is branched along `pActive`, recurse into the active child and leave every sibling child
bit-for-bit untouched. -/
def reanchorFrame (H : UmemHash) : BitPrefix → UmemTree → UmemTree → Option UmemTree
  | _, .blindSibling _, a' => some (.blindSibling (a'.root H))
  | false :: rest, .branch fl fr, .branch al' _ =>
    (reanchorFrame H rest fl al').map fun fl' => .branch fl' fr
  | true :: rest, .branch fl fr, .branch _ ar' =>
    (reanchorFrame H rest fr ar').map fun fr' => .branch fl fr'
  | _, _, _ => none

/-- **Frame-Preserving Update for an `rwTwistPage` at `pActive` (`rwTwist_update_frame_preserving`):**
Suppose view `a` holds an opened `rwTwistPage lw cOld` at `pActive`, and composes with ANY frame `f`
(`umemOp H a f = some full`). Then:
1. Updating `a` at `pActive` to `cNew` succeeds (`a.setAt pActive ... = some a'`);
2. Re-anchoring `f` along `pActive` succeeds (`reanchorFrame H pActive f a' = some f'`);
3. `full` updates identically (`full.setAt pActive ... = some full'`) and `umemOp H a' f' = some full'`;
4. Every `BitPrefix.Disjoint` frame subtree `pFrame` is bit-for-bit preserved in `full'`! -/
theorem rwTwist_update_frame_preserving (H : UmemHash) :
    ∀ (pActive : BitPrefix) (a f full : UmemTree) (lw : Nat) (cOld cNew : Digest50),
      a.getAt pActive = some (.leaf (.rwTwistPage lw cOld)) →
      umemOp H a f = some full →
      ∃ a' f' full',
        a.setAt pActive (.leaf (.rwTwistPage lw cNew)) = some a' ∧
        reanchorFrame H pActive f a' = some f' ∧
        full.setAt pActive (.leaf (.rwTwistPage lw cNew)) = some full' ∧
        umemOp H a' f' = some full' ∧
        ∀ pFrame, BitPrefix.Disjoint pActive pFrame → full'.getAt pFrame = full.getAt pFrame
  | [], a, f, full, lw, cOld, cNew, hGet, hop => by
    simp only [UmemTree.getAt_nil, Option.some.injEq] at hGet
    subst hGet
    cases f with
    | blindSibling h =>
      simp only [umemOp_blind_right] at hop
      split at hop
      · cases hop
        refine ⟨.leaf (.rwTwistPage lw cNew),
          .blindSibling ((UmemTree.leaf (.rwTwistPage lw cNew)).root H),
          .leaf (.rwTwistPage lw cNew), rfl, rfl, rfl, ?_, fun pFrame hdis => ?_⟩
        · simp [umemOp_blind_right]
        · simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
      · cases hop
    | empty | branch _ _ => simp [umemOp] at hop
    | leaf s => simp [umemOp, leafIsPersistent] at hop
  | b :: rest, a, f, full, lw, cOld, cNew, hGet, hop => by
    cases a with
    | empty | leaf _ | blindSibling _ => simp at hGet
    | branch al ar =>
      cases f with
      | blindSibling h =>
        simp only [umemOp_blind_right] at hop
        split at hop
        · cases hop
          cases b with
          | false =>
            have hGetL : al.getAt rest = some (.leaf (.rwTwistPage lw cOld)) := hGet
            obtain ⟨al', hal'⟩ :=
              UmemTree.setAt_isSome_of_getAt al rest (.leaf (.rwTwistPage lw cNew)) (by simp [hGetL])
            have hSetFull :
                (UmemTree.branch al ar).setAt (false :: rest) (.leaf (.rwTwistPage lw cNew)) =
                  some (.branch al' ar) := by simp [hal']
            refine ⟨.branch al' ar, .blindSibling ((UmemTree.branch al' ar).root H), .branch al' ar,
              hSetFull, rfl, hSetFull, by simp [umemOp_blind_right], fun pFrame hdis =>
              UmemTree.getAt_setAt_disjoint hdis hSetFull⟩
          | true =>
            have hGetR : ar.getAt rest = some (.leaf (.rwTwistPage lw cOld)) := hGet
            obtain ⟨ar', har'⟩ :=
              UmemTree.setAt_isSome_of_getAt ar rest (.leaf (.rwTwistPage lw cNew)) (by simp [hGetR])
            have hSetFull :
                (UmemTree.branch al ar).setAt (true :: rest) (.leaf (.rwTwistPage lw cNew)) =
                  some (.branch al ar') := by simp [har']
            refine ⟨.branch al ar', .blindSibling ((UmemTree.branch al ar').root H), .branch al ar',
              hSetFull, rfl, hSetFull, by simp [umemOp_blind_right], fun pFrame hdis =>
              UmemTree.getAt_setAt_disjoint hdis hSetFull⟩
        · cases hop
      | empty | leaf _ => simp [umemOp] at hop
      | branch fl fr =>
        simp only [umemOp] at hop
        cases hl : umemOp H al fl with
        | none => simp [hl] at hop
        | some lFull =>
          cases hr : umemOp H ar fr with
          | none => simp [hl, hr] at hop
          | some rFull =>
            simp only [hl, hr, Option.some.injEq] at hop
            subst hop
            cases b with
            | false =>
              obtain ⟨al', fl', lFull', hal', hfl', hlFull', hopL, _⟩ :=
                rwTwist_update_frame_preserving H rest al fl lFull lw cOld cNew hGet hl
              have hSetA :
                  (UmemTree.branch al ar).setAt (false :: rest) (.leaf (.rwTwistPage lw cNew)) =
                    some (.branch al' ar) := by simp [hal']
              have hSetFull :
                  (UmemTree.branch lFull rFull).setAt (false :: rest) (.leaf (.rwTwistPage lw cNew)) =
                    some (.branch lFull' rFull) := by simp [hlFull']
              refine ⟨.branch al' ar, .branch fl' fr, .branch lFull' rFull,
                hSetA, by simp [reanchorFrame, hfl'], hSetFull,
                by simp [umemOp, hopL, hr],
                fun pFrame hdis => UmemTree.getAt_setAt_disjoint hdis hSetFull⟩
            | true =>
              obtain ⟨ar', fr', rFull', har', hfr', hrFull', hopR, _⟩ :=
                rwTwist_update_frame_preserving H rest ar fr rFull lw cOld cNew hGet hr
              have hSetA :
                  (UmemTree.branch al ar).setAt (true :: rest) (.leaf (.rwTwistPage lw cNew)) =
                    some (.branch al ar') := by simp [har']
              have hSetFull :
                  (UmemTree.branch lFull rFull).setAt (true :: rest) (.leaf (.rwTwistPage lw cNew)) =
                    some (.branch lFull rFull') := by simp [hrFull']
              refine ⟨.branch al ar', .branch fl fr', .branch lFull rFull',
                hSetA, by simp [reanchorFrame, hfr'], hSetFull,
                by simp [umemOp, hl, hopR],
                fun pFrame hdis => UmemTree.getAt_setAt_disjoint hdis hSetFull⟩

/-! ## 4. Authority & Epoch Product PCM (`AuthRes`, `BushelRes`) -/

/-- Agreement camera on verified era + disjoint-slice PCM on owned linear `AuthGrant` slices. -/
structure AuthRes where
  era : Option (BitVec 64)
  grants : List (PrincipalId × GrantSlice)
  deriving DecidableEq, Repr

namespace AuthRes

/-- Pairwise budget-slice compatibility between two grant lists: grants from the SAME root
principal must carry strictly disjoint budget intervals (`GrantSlice.SliceDisjoint`). -/
def grantsCompat (g1 g2 : List (PrincipalId × GrantSlice)) : Bool :=
  g1.all fun e1 => g2.all fun e2 =>
    if e1.1 == e2.1 then decide (GrantSlice.SliceDisjoint e1.2 e2.2) else true

/-- Era agreement camera composition (`Option (BitVec 64)`). -/
def eraOp : Option (BitVec 64) → Option (BitVec 64) → Option (Option (BitVec 64))
  | none, e => some e
  | e, none => some e
  | some e1, some e2 => if e1 = e2 then some (some e1) else none

/-- PCM composition on `AuthRes`: requires compatible verified era AND disjoint same-root slices! -/
def op (a b : AuthRes) : Option AuthRes :=
  match eraOp a.era b.era with
  | none => none
  | some e =>
    if grantsCompat a.grants b.grants then some ⟨e, a.grants ++ b.grants⟩ else none

/-- Persistent sensory core of `AuthRes`: keeps verified era agreement, strips ALL linear spending
grants (`grants := []`). -/
def core (a : AuthRes) : AuthRes :=
  ⟨a.era, []⟩

theorem eraOp_comm (a b : Option (BitVec 64)) : eraOp a b = eraOp b a := by
  cases a <;> cases b <;> simp [eraOp]
  case some.some e1 e2 =>
    by_cases h : e1 = e2
    · subst h; simp
    · have h' : e2 ≠ e1 := fun e => h e.symm
      simp [h, h']

theorem eraOp_self (a : Option (BitVec 64)) : eraOp a a = some a := by
  cases a <;> simp [eraOp]

theorem op_core_self (a : AuthRes) : op (core a) a = some a := by
  cases a with
  | mk e gs =>
    simp [op, core, eraOp_self, grantsCompat]

theorem core_idem (a : AuthRes) : core (core a) = core a := rfl

end AuthRes

/-- Product Iris PCM backing BushelCore: spatial `UmemTree` paired with authority/epoch `AuthRes`. -/
abbrev BushelRes := UmemTree × AuthRes

namespace BushelRes

def op (H : UmemHash) (a b : BushelRes) : Option BushelRes :=
  match umemOp H a.1 b.1, AuthRes.op a.2 b.2 with
  | some t, some auth => some (t, auth)
  | _, _ => none

/-- **`!` Persistent Sensory Core on `BushelRes`:** strips all mutable `Umem` ownership to
`blindSibling` AND strips all linear `AuthGrant` slices, keeping `roShoutPage` and era agreement! -/
def core (H : UmemHash) (r : BushelRes) : BushelRes :=
  (umemCore H r.1, AuthRes.core r.2)

theorem op_core_self (H : UmemHash) (r : BushelRes) :
    op H (core H r) r = some r := by
  cases r with
  | mk t a => simp [op, core, umemOp_core_self, AuthRes.op_core_self]

theorem core_idem (H : UmemHash) (r : BushelRes) :
    core H (core H r) = core H r := by
  cases r with
  | mk t a => simp [core, umemCore_idem, AuthRes.core_idem]

end BushelRes

/-! ## 5. Semantic BI & Modal Logic (`BushelProp H`) and Exposed Side-Conditions -/

/-- Semantic Iris-style proposition over `BushelRes`. -/
abbrev BushelProp (_H : UmemHash) := BushelRes → Prop

/-- Spatial + authority separating conjunction `P * Q`. -/
def sep (H : UmemHash) (P Q : BushelProp H) : BushelProp H :=
  fun r => ∃ r1 r2, BushelRes.op H r1 r2 = some r ∧ P r1 ∧ Q r2

/-- Persistent KeyKOS Sensory comonad `!P` (`□ P` in Iris). -/
def bang (H : UmemHash) (P : BushelProp H) : BushelProp H :=
  fun r => P (BushelRes.core H r)

/-- Exclusive ownership assertion `pActive ↦_rw (lw, c)` for an `rwTwistPage`. -/
def ownsRwPage (H : UmemHash) (pActive : BitPrefix) (lw : Nat) (c : Digest50) : BushelProp H :=
  fun r => r.1.getAt pActive = some (.leaf (.rwTwistPage lw c))

/-- Persistent sensory assertion `pRom ↦_ro (lw, c)` for a read-only `roShoutPage`. -/
def holdsRoShout (H : UmemHash) (pRom : BitPrefix) (lw : Nat) (c : Digest50) : BushelProp H :=
  fun r => r.1.getAt pRom = some (.leaf (.roShoutPage lw c))

/-- Confluent semilattice assertion `¡_⊔ P`: carries zero mutable exclusive ownership and zero
linear grants (`0` spine touches). -/
def confluent (H : UmemHash) (pConf : BitPrefix) (carrierDigest : Digest50) : BushelProp H :=
  fun r => r.1.getAt pConf = some (.leaf (.confluentJoin carrierDigest)) ∧ r.2.grants = []

/-- FLAC functorial seal assertion `Seal lbl P` at prefix `pSeal`. -/
def sealAt (H : UmemHash) (pSeal : BitPrefix) (lbl : SealLabel) (payloadCommit : Digest50) :
    BushelProp H :=
  fun r =>
    lbl.functor.wellFormed = true ∧
    r.1.getAt pSeal = some (.leaf (.sealedRegion lbl.functor payloadCommit))

/-- **Semantic Garg–Pfenning `p says_{slice}@era φ`**:
Holds of resource `r` iff `r` agrees on verified era `era`, owns a live, fully discharged
`(p, slice)` linear grant in `r.2.grants`, and satisfies `φ r`. -/
def says (H : UmemHash) (p : PrincipalId) (slice : GrantSlice) (era : BitVec 64)
    (φ : BushelProp H) : BushelProp H :=
  fun r =>
    r.2.era = some era ∧
    (p, slice) ∈ r.2.grants ∧
    era.toNat ≤ slice.expiryEra.toNat ∧
    slice.caveats = [] ∧
    φ r

/-- Caveat-pending `Says` prior to modus ponens discharge. -/
def saysPending (H : UmemHash) (p : PrincipalId) (slice : GrantSlice) (era : BitVec 64)
    (φ : BushelProp H) : BushelProp H :=
  fun r =>
    r.2.era = some era ∧
    (p, slice) ∈ r.2.grants ∧
    era.toNat ≤ slice.expiryEra.toNat ∧
    φ r

/-- **KeyKOS Semantic Sensory Law (`keykos_semantic_sensory_law`):**
1. `!P` is freely duplicable (`!P ⊢ !P * !P`);
2. `!P` is idempotent (`!(!P) ↔ !P`);
3. `BushelRes.core H r` contains ZERO mutable `Umem` ownership (`rwTwistPage`/`saltedSparseMap`)
   and ZERO linear `AuthGrant` slices, while preserving the exact `Digest50` root. -/
theorem keykos_semantic_sensory_law (H : UmemHash) (P : BushelProp H) (r : BushelRes) :
    (bang H P r → sep H (bang H P) (bang H P) r) ∧
    (bang H (bang H P) r ↔ bang H P r) ∧
    (treeHasMutable (BushelRes.core H r).1 = false ∧
      (BushelRes.core H r).2.grants = [] ∧
      (BushelRes.core H r).1.root H = r.1.root H) := by
  refine ⟨fun hp => ⟨BushelRes.core H r, r, BushelRes.op_core_self H r, ?_, hp⟩, ?_, ?_⟩
  · show P (BushelRes.core H (BushelRes.core H r))
    rw [BushelRes.core_idem]
    exact hp
  · simp [bang, BushelRes.core_idem]
  · exact ⟨umemCore_strips_mutable H r.1, rfl, root_umemCore H r.1⟩

/-- **Exposed Side-Condition Theorem (`says_sep_requires_compatible_era_and_disjoint_slices`):**
Separating conjunction `(p says_{s1}@e1 A) * (p says_{s2}@e2 B)` on the semantic PCM holds ONLY
when:
1. **`e1 = e2`** (both epistemic statements agree on the verified anchor era!), AND
2. **`GrantSlice.SliceDisjoint s1 s2`** (same-root spending slices are strictly disjoint!). -/
theorem says_sep_requires_compatible_era_and_disjoint_slices
    (H : UmemHash) (p : PrincipalId) (s1 s2 : GrantSlice) (e1 e2 : BitVec 64)
    (A B : BushelProp H) (r : BushelRes)
    (h : sep H (says H p s1 e1 A) (says H p s2 e2 B) r) :
    e1 = e2 ∧ GrantSlice.SliceDisjoint s1 s2 ∧ r.2.era = some e1 ∧
    (p, s1) ∈ r.2.grants ∧ (p, s2) ∈ r.2.grants := by
  obtain ⟨r1, r2, hop, h1, h2⟩ := h
  simp only [BushelRes.op] at hop
  cases hu : umemOp H r1.1 r2.1 with
  | none => simp [hu] at hop
  | some t =>
    cases ha : AuthRes.op r1.2 r2.2 with
    | none => simp [hu, ha] at hop
    | some auth =>
      simp only [hu, ha, Option.some.injEq] at hop
      subst hop
      simp only [AuthRes.op] at ha
      rw [h1.1, h2.1] at ha
      simp only [AuthRes.eraOp] at ha
      by_cases heq : e1 = e2
      · subst heq
        simp only [↓reduceIte] at ha
        cases hcomp : AuthRes.grantsCompat r1.2.grants r2.2.grants with
        | false => simp [hcomp] at ha
        | true =>
          simp only [hcomp, ↓reduceIte, Option.some.injEq] at ha
          subst ha
          have hdis : GrantSlice.SliceDisjoint s1 s2 := by
            simp only [AuthRes.grantsCompat, List.all_eq_true] at hcomp
            have hpair := hcomp (p, s1) h1.2.1 (p, s2) h2.2.1
            simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hpair
            exact hpair
          exact ⟨rfl, hdis, rfl, List.mem_append_left _ h1.2.1, List.mem_append_right _ h2.2.1⟩
      · simp [heq] at ha

/-- **Semantic Modus Ponens Caveat Discharge (`saysPending_discharge_sound`):**
When `slice` has a single caveat `cav` and `tok` satisfies `cav` for `holder` on `t` at `era`,
discharging `cav` removes it cleanly to yield a caveat-free `says` grant slice. -/
theorem saysPending_discharge_sound (H : UmemHash) (p holder : PrincipalId) (t : Target)
    (slice : GrantSlice) (cav : ThirdPartyCaveat) (tok : DischargeToken) (era : BitVec 64)
    (φ : BushelProp H) (r : BushelRes)
    (hOnly : slice.caveats = [cav])
    (hTok : GrantSlice.dischargeSatisfies tok cav holder t era = true)
    (hPend : saysPending H p slice era φ r) :
    (slice.dischargeCaveat cav).caveats = [] ∧
    era.toNat ≤ (slice.dischargeCaveat cav).expiryEra.toNat ∧
    GrantSlice.dischargeSatisfies tok cav holder t era = true := by
  refine ⟨?_, hPend.2.2.1, hTok⟩
  simp [GrantSlice.dischargeCaveat, hOnly]

/-! ## 6. Coalgebraic Methods `(S' ⊗ DeltaVec) ⊕ Refusal`, Session `Cut`, and `#tooth` Counterexamples -/

/-- Coalgebraic bushel method outcome over `BushelRes`: either `.accepted (r', deltas)` or
`.refused reason` returning the exact input resource `r` unmutated. -/
def CoalgebraicMethod := BushelRes → StepOutcome Nat (BushelRes × DeltaVec)

/-- Post-resource of a coalgebraic method: refusals leave `BushelRes` bit-for-bit invariant. -/
def coalgebraicNext (m : CoalgebraicMethod) (r : BushelRes) : BushelRes :=
  match m r with
  | .accepted (r', _) => r'
  | .refused _ => r

theorem coalgebraic_refusal_preserves_resource (m : CoalgebraicMethod) (r : BushelRes) (tag : Nat)
    (h : m r = .refused tag) :
    coalgebraicNext m r = r ∧ (coalgebraicNext m r).1 = r.1 ∧ (coalgebraicNext m r).2 = r.2 := by
  simp [coalgebraicNext, h]

/-- **Negative Tooth 1 (`tooth_bang_cannot_own_rwTwist_or_grant`):**
No `!P` sensory proposition can ever assert ownership of an `rwTwistPage` leaf at `[]` OR
membership of any linear `AuthGrant` in `r.2.grants`! -/
#tooth tooth_bang_cannot_own_rwTwist_or_grant :
    ∀ (H : UmemHash) (lw : Nat) (c : Digest50) (p : PrincipalId) (sl : GrantSlice) (r : BushelRes),
      ¬ bang H (ownsRwPage H [] lw c) r ∧
      ¬ bang H (fun x => (p, sl) ∈ x.2.grants) r := by
  intro H lw c p sl r
  constructor
  · intro h
    have hmut := umemCore_strips_mutable H r.1
    simp only [bang, ownsRwPage, BushelRes.core, UmemTree.getAt_nil, Option.some.injEq] at h
    rw [h] at hmut
    simp [treeHasMutable, leafIsPersistent] at hmut
  · intro h
    simp [bang, BushelRes.core, AuthRes.core] at h

/-- **Negative Tooth 2 (`tooth_says_sep_incompatible_era_uninhabited`):**
Two `Says` assertions at distinct verified eras (`10 ≠ 11`) can NEVER compose under `*`. -/
#tooth tooth_says_sep_incompatible_era_uninhabited :
    ∀ (H : UmemHash) (p : PrincipalId) (s1 s2 : GrantSlice) (A B : BushelProp H) (r : BushelRes),
      ¬ sep H (says H p s1 10#64 A) (says H p s2 11#64 B) r := by
  intro H p s1 s2 A B r h
  have heq := (says_sep_requires_compatible_era_and_disjoint_slices H p s1 s2 10#64 11#64 A B r h).1
  cases heq

/-- **Negative Tooth 3 (`tooth_says_sep_overlapping_slice_uninhabited`):**
Two `Says` assertions by the same principal `p` over overlapping budget slices `[0, 100)` and
`[50, 150)` can NEVER compose under `*` (preventing double-spending an attenuated cap!). -/
#tooth tooth_says_sep_overlapping_slice_uninhabited :
    ∀ (H : UmemHash) (p : PrincipalId) (e : BitVec 64) (A B : BushelProp H) (r : BushelRes),
      let s1 : GrantSlice := ⟨.any, 1#64, 0#64, 100#64, 99#64, []⟩
      let s2 : GrantSlice := ⟨.any, 1#64, 50#64, 100#64, 99#64, []⟩
      ¬ sep H (says H p s1 e A) (says H p s2 e B) r := by
  intro H p e A B r s1 s2 h
  have hdis := (says_sep_requires_compatible_era_and_disjoint_slices H p s1 s2 e e A B r h).2.1
  exact absurd hdis (by decide)

/-- **Negative Tooth 4 (`tooth_says_wrong_verifier_cannot_discharge`):**
A `DischargeToken` from verifier `v' ≠ cav.verifier` never satisfies `cav`. -/
#tooth tooth_says_wrong_verifier_cannot_discharge :
    ∀ (cav : ThirdPartyCaveat) (tok : DischargeToken) (holder : PrincipalId)
      (t : Target) (evalEra : BitVec 64),
      tok.verifier ≠ cav.verifier →
      GrantSlice.dischargeSatisfies tok cav holder t evalEra = false := by
  intro cav tok holder t evalEra hne
  simp [GrantSlice.dischargeSatisfies, DischargeToken.discharges, hne]

/-! ## 7. Lowering Target Interface (`CoreToOpenPiopSpec`) -/

/-- Exact lowering contract from semantic BushelCore specifications into `OpenPiop`,
`BlindedPortZk`, `UmemTwistZk`, `CoReceipt`, `Modality.IConfluent`, and `Authmesh`. -/
structure CoreToOpenPiopSpec (H : UmemHash) where
  /-- Compiled open PIOP morphism realizing a Hoare triple `{Pre} step {Post}` over `BushelRes`. -/
  compileTriple : (Pre Post : BushelProp H) →
    OpenPiop (BushelRes × List (BitVec 64)) (BushelRes × DeltaVec)
  /-- Spatial `sep` (`P * Q`) lowers to `OpenPiop.parallel` backed by `umemOp` + `blindFrame_root_invariant`. -/
  sepIsParallel : Prop
  /-- `rwTwistPage` lowers to `UmemTwistZk` (`0` hashes/op inside turn), `roShoutPage` to `Shout`
  ROM, `confluentJoin` to `Modality.IConfluent`, `saltedSparseMap` to `SaltedLeafSlab`. -/
  leafLoweringExact : Prop
  /-- Open session `Cut` (`yield port`) lowers to a hiding `CoReceipt` / `BlindedPortZk` half-turn
  discharged by `coReceipt_blind_assembly_sound_or_collision`. -/
  yieldCutLowersToCoReceipt : Prop
  /-- Semantic `says` lowers to `Authmesh` / `CapFold` authority proof + caveat discharge verification
  enforcing `RegionScope.region` and `GrantSlice.SliceDisjoint`. -/
  saysLowersToAuthmesh : Prop

def CoreLoweringSoundness_Spec {H : UmemHash} (L : CoreToOpenPiopSpec H) : Prop :=
  L.sepIsParallel ∧ L.leafLoweringExact ∧ L.yieldCutLowersToCoReceipt ∧ L.saysLowersToAuthmesh

/-- **Lowering Proof Obligation (`CoreSensoryNoninterference_Spec`):**
Any compiled triple whose precondition is purely persistent (`!Pre`) leaves the committed
`UmemTree` root unchanged (`rPost.1.root H = rPre.1.root H`) and emits zero deltas (`deltas = []`). -/
def CoreSensoryNoninterference_Spec {H : UmemHash} (L : CoreToOpenPiopSpec H) : Prop :=
  ∀ (Pre Post : BushelProp H) (rPre rPost : BushelRes) (args : List (BitVec 64))
    (deltas : DeltaVec) (bus : Boundary),
    (L.compileTriple (bang H Pre) Post).accepts (rPre, args) (rPost, deltas) bus →
    rPost.1.root H = rPre.1.root H ∧ deltas = []

/-- **Lowering Proof Obligation (`CoreFrameBlindInvariance_Spec`):**
Already discharged unconditionally by `PrefixUmem.blindFrame_root_invariant`! -/
def CoreFrameBlindInvariance_Spec (H : UmemHash) : Prop :=
  ∀ (t t' tActive' : UmemTree) (pActive pFrame : BitPrefix),
    Frameable t pActive pFrame →
    t.setAt pActive tActive' = some t' →
    ∃ tBlind tBlind',
      t.blindAt H pFrame = some tBlind ∧
      tBlind.root H = t.root H ∧
      tBlind.setAt pActive tActive' = some tBlind' ∧
      tBlind'.root H = t'.root H

theorem coreFrameBlindInvariance_discharged (H : UmemHash) :
    CoreFrameBlindInvariance_Spec H := by
  intro t t' tActive' pActive pFrame hFrame hStep
  obtain ⟨tb, tb', h1, h2, _, h4, _, h6⟩ :=
    blindFrame_root_invariant H t t' tActive' pActive pFrame hFrame hStep
  exact ⟨tb, tb', h1, h2, h4, h6⟩

end PanZk.Bushel.CoreCalculus
