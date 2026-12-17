import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.UmemPcm
import PanZk.Bushel.CoReceipt
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmBookDigest

/-! # `PanZk.Bushel.CoreCalculus` — Deduplicated Semantic PCM over `UmemPcm` & Real `SemVm` Lowering Witness

Semantic resource-algebra layer for BushelCore built directly on the single canonical `UmemTree`
PCM in `PanZk.Bushel.UmemPcm` (`pcmOp`, `pcmCore`, `reanchorFrame`, `isDuplicableLeaf`):

1. **Usage Semiring Grades (`UsageGrade := zero | one | join | many`)**:
   - Diamond preordered semiring (`zero ≤ one ≤ many`, `zero ≤ join ≤ many`) with idempotent
     confluent addition (`join + join = join`), linear escape (`one + one = many`), and Granule
     lax sub-distributivity (`r * s + r * t ≤ r * (s + t)`).
2. **Single-Source Spatial PCM (Deduplicated onto `PanZk.Bushel.UmemPcm`)**:
   - Zero duplicate PCM code: `BushelRes.op` delegates directly to `UmemPcm.pcmOp`,
     `BushelRes.core` delegates directly to `UmemPcm.pcmCore`, and frame-preserving updates delegate
     directly to `UmemPcm.exclusive_leaf_update_reanchored`.
   - **Resolved `opaqueFrame` persistence rule:** consistent with `UmemPcm.isDuplicableLeaf`,
     `IdealVat.ValLeaf.isDuplicable`, and `RefinementContract.commitLeaf_duplicable`, ONLY
     `roShoutPage` is persistently duplicable; EVERY `sealedRegion` (including `.opaqueFrame`,
     which may conceal mutable state owned by another custody locus) is strictly linear and
     non-duplicable (`tooth_opaqueFrame_not_duplicable`), folding down to a `50 B` `blindSibling`
     under `pcmCore`.
3. **Authority & Epoch Product PCM (`AuthRes`, `BushelRes := UmemTree × AuthRes`)**:
   - Combines an **Epoch Agreement Camera** (`Option (BitVec 64)`) with a **Disjoint `AuthGrant`
     Budget-Slice PCM** (`GrantSlice.SliceDisjoint` across same-root grants) and region-refined
     `RegionScope.region b i pfx`.
   - `AuthRes.core` preserves verified epoch agreement while stripping all linear spending grants.
4. **Semantic BI & Modal Connectives (`BushelProp H`)**:
   - Separating conjunction `sep` (`P * Q`), persistent sensory comonad `bang` (`!P`), confluent
     modality `confluent` (`¡_⊔ P`), FLAC `sealAt`, Garg–Pfenning `says` + `saysPending` modus
     ponens discharge, coalgebraic `(S' ⊗ DeltaVec) ⊕ Refusal`, `keykos_semantic_sensory_law`,
     and `says_sep_requires_compatible_era_and_disjoint_slices`.
5. **Real `SemVm` (`SVB6`) Lowering Witness (`CoreToSemVmWitness`)**:
   - Replaces the old 4 bare-`Prop` `CoreToOpenPiopSpec` stub with a genuine executable `SemBook`
     (`SVB6`) + `SemSrc` lowering witness backed by `SemVmRefine.compile_refines`,
     `SemM.evalSrc_wp`, `SemM.compiled_region_wp`, `UmemPcm.ReanchoredFPU`, and a concrete
     inhabited witness (`concreteCoreSemVmWitness`) with negative `#tooth` refuters. -/

namespace PanZk.Bushel.CoreCalculus

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.UmemPcm
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmBookDigest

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

/-! ## 2. Region-Scoped Grants (`RegionScope`, `GrantSlice`) & Certification Labels -/

/-- Refinement of `PanZk.Bushel.GrantScope` adding prefix-radix spatial region attenuation
`region b i pfx`. -/
inductive RegionScope where
  | any
  | bushel (bushelId : BushelId)
  | object (bushelId : BushelId) (instanceId : ObjectName)
  | region (bushelId : BushelId) (instanceId : ObjectName) (pfx : BitPrefix)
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
    ∀ (b : BushelId) (i : ObjectName) (p1 p2 : BitPrefix),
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

/-- FLAC label combining confidentiality functor strength and single-source `CertGrade`. -/
structure SealLabel where
  functor : SealFunctor
  grade : CertGrade
  deriving DecidableEq, Repr

/-! ## 3. Canonical Spatial PCM Delegation (`UmemPcm.pcmOp`, `UmemPcm.pcmCore`, `UmemPcm.reanchorFrame`) -/

/-- **Resolved `opaqueFrame` non-duplicability tooth (`tooth_opaqueFrame_not_duplicable`):**
Under the single canonical PCM (`UmemPcm.pcmOp`), `.sealedRegion .opaqueFrame c` is strictly
linear/non-duplicable (matching `RefinementContract.commitLeaf_duplicable` and
`IdealVat.ValLeaf.isDuplicable`), and `UmemPcm.pcmCore` strips it to a `50 B` `blindSibling`. -/
#tooth tooth_opaqueFrame_not_duplicable :
    ∀ (H : UmemHash) (c : Digest50),
      pcmOp H (.leaf (.sealedRegion .opaqueFrame c)) (.leaf (.sealedRegion .opaqueFrame c)) = none ∧
      pcmCore H (.leaf (.sealedRegion .opaqueFrame c)) =
        .blindSibling (H.leafHash (.sealedRegion .opaqueFrame c)) := by
  intro H c
  exact ⟨by simp [pcmOp, isDuplicableLeaf], rfl⟩

/-- Frame-preserving update for an owned `rwTwistPage` at `pActive`, delegated directly to
`UmemPcm.exclusive_leaf_update_reanchored` (zero duplicate PCM proof!). -/
theorem rwTwist_update_frame_preserving (H : UmemHash)
    (pActive : BitPrefix) (a f full : UmemTree) (lw : Nat) (cOld cNew : Digest50)
    (hGet : a.getAt pActive = some (.leaf (.rwTwistPage lw cOld)))
    (hop : pcmOp H a f = some full) :
    ∃ a' f' full',
      a.setAt pActive (.leaf (.rwTwistPage lw cNew)) = some a' ∧
      reanchorFrame H pActive f a' = some f' ∧
      full.setAt pActive (.leaf (.rwTwistPage lw cNew)) = some full' ∧
      pcmOp H a' f' = some full' ∧
      ∀ pFrame, BitPrefix.Disjoint pActive pFrame → full'.getAt pFrame = full.getAt pFrame := by
  obtain ⟨a', f', full', h1, _, h3, h4, h5, _, h7⟩ :=
    exclusive_leaf_update_reanchored H pActive a f full
      (.rwTwistPage lw cOld) (.rwTwistPage lw cNew) rfl hGet hop
  exact ⟨a', f', full', h1, h3, h4, h5, fun pFrame hdis => (h7 pFrame hdis).2⟩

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

/-- PCM composition on `AuthRes`: requires compatible verified era AND disjoint same-root slices. -/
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

/-- Product Iris PCM backing BushelCore: canonical `UmemPcm` spatial `UmemTree` paired with
authority/epoch `AuthRes`. -/
abbrev BushelRes := UmemTree × AuthRes

namespace BushelRes

def op (H : UmemHash) (a b : BushelRes) : Option BushelRes :=
  match pcmOp H a.1 b.1, AuthRes.op a.2 b.2 with
  | some t, some auth => some (t, auth)
  | _, _ => none

/-- **`!` Persistent Sensory Core on `BushelRes`:** delegates directly to `UmemPcm.pcmCore` to
strip all exclusive `Umem` ownership to `blindSibling` AND strips all linear `AuthGrant` slices,
keeping `roShoutPage` and era agreement. -/
def core (H : UmemHash) (r : BushelRes) : BushelRes :=
  (pcmCore H r.1, AuthRes.core r.2)

theorem op_core_self (H : UmemHash) (r : BushelRes) :
    op H (core H r) r = some r := by
  cases r with
  | mk t a =>
    simp only [op, core]
    rw [pcmOp_comm H (pcmCore H t) t, pcmOp_core_self H t, AuthRes.op_core_self a]

theorem core_idem (H : UmemHash) (r : BushelRes) :
    core H (core H r) = core H r := by
  cases r with
  | mk t a => simp [core, pcmCore_idempotent, AuthRes.core_idem]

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

/-- Confluent semilattice assertion `¡_⊔ P`: carries zero linear grants (`0` spine touches). -/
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
3. `BushelRes.core H r` contains ZERO exclusive `Umem` ownership (`hasExclusiveCap = false`)
   and ZERO linear `AuthGrant` slices, while preserving the exact `Digest50` root. -/
theorem keykos_semantic_sensory_law (H : UmemHash) (P : BushelProp H) (r : BushelRes) :
    (bang H P r → sep H (bang H P) (bang H P) r) ∧
    (bang H (bang H P) r ↔ bang H P r) ∧
    (hasExclusiveCap (BushelRes.core H r).1 = false ∧
      (BushelRes.core H r).2.grants = [] ∧
      (BushelRes.core H r).1.root H = r.1.root H) := by
  refine ⟨fun hp => ⟨BushelRes.core H r, r, BushelRes.op_core_self H r, ?_, hp⟩, ?_, ?_⟩
  · show P (BushelRes.core H (BushelRes.core H r))
    rw [BushelRes.core_idem]
    exact hp
  · simp [bang, BushelRes.core_idem]
  · exact ⟨(persistent_has_no_exclusive_cap H (pcmCore H r.1) (pcmCore_idempotent H r.1)).1,
      rfl, pcmCore_root_eq H r.1⟩

/-- **Exposed Side-Condition Theorem (`says_sep_requires_compatible_era_and_disjoint_slices`):**
Separating conjunction `(p says_{s1}@e1 A) * (p says_{s2}@e2 B)` on the semantic PCM holds ONLY
when `e1 = e2` AND `GrantSlice.SliceDisjoint s1 s2`. -/
theorem says_sep_requires_compatible_era_and_disjoint_slices
    (H : UmemHash) (p : PrincipalId) (s1 s2 : GrantSlice) (e1 e2 : BitVec 64)
    (A B : BushelProp H) (r : BushelRes)
    (h : sep H (says H p s1 e1 A) (says H p s2 e2 B) r) :
    e1 = e2 ∧ GrantSlice.SliceDisjoint s1 s2 ∧ r.2.era = some e1 ∧
    (p, s1) ∈ r.2.grants ∧ (p, s2) ∈ r.2.grants := by
  obtain ⟨r1, r2, hop, h1, h2⟩ := h
  simp only [BushelRes.op] at hop
  cases hu : pcmOp H r1.1 r2.1 with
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

/-! ## 6. Coalgebraic Methods `(S' ⊗ DeltaVec) ⊕ Refusal` and `#tooth` Counterexamples -/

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
membership of any linear `AuthGrant` in `r.2.grants`. -/
#tooth tooth_bang_cannot_own_rwTwist_or_grant :
    ∀ (H : UmemHash) (lw : Nat) (c : Digest50) (p : PrincipalId) (sl : GrantSlice) (r : BushelRes),
      ¬ bang H (ownsRwPage H [] lw c) r ∧
      ¬ bang H (fun x => (p, sl) ∈ x.2.grants) r := by
  intro H lw c p sl r
  constructor
  · intro h
    have hmut := (persistent_has_no_exclusive_cap H (pcmCore H r.1) (pcmCore_idempotent H r.1)).1
    simp only [bang, ownsRwPage, BushelRes.core, UmemTree.getAt_nil, Option.some.injEq] at h
    rw [h] at hmut
    simp [hasExclusiveCap, isDuplicableLeaf] at hmut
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
`[50, 150)` can NEVER compose under `*` (preventing double-spending an attenuated cap). -/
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

/-! ## 7. Real `SemVm` (`SVB6`) Lowering Witness (`CoreToSemVmWitness`) -/

/-- **Real `SemVm` (`SVB6`) lowering witness replacing the old 4 bare-`Prop` stub:**
Pairs a compiled `SemDsl` `SVB6` `SemBook` + entry `SemSrc` region with:
1. A genuine kernel-checked functional specification `StepSpec` on `(arg0, arg1, ret, log)`
   proved for every non-trapping `evalSrc` execution (`evalSound`),
2. Derived compiled `WordCircuit` soundness (`circuit_sound` via `SemVmRefine.compile_refines`),
3. Re-anchored spatial framing (`frame_preserving` via `UmemPcm.exclusive_leaf_update_reanchored`),
4. Sensory non-interference (`sensory_zero_delta`: when `isSensory = true`, the lowered region
   emits no state-mutating write queries and preserves the input state word verbatim). -/
structure CoreToSemVmWitness (H : UmemHash) where
  book : SemBook
  entrySrc : SemSrc
  entryMem : entrySrc ∈ book.srcs
  costPos : 1 ≤ entrySrc.cost
  costLt64 : entrySrc.cost < 2 ^ 64
  noCarry : entrySrc.ncarry = 0
  StepSpec : BitVec 64 → BitVec 64 → BitVec 64 → List (Query × Reply) → Prop
  isSensoryOp : BitVec 64 → Bool
  evalSound : ∀ (a0 a1 fuelIn : BitVec 64) (rs : List Reply),
    (evalSrc entrySrc a0 a1 fuelIn [] rs).status = 0#64 →
    StepSpec a0 a1 (evalSrc entrySrc a0 a1 fuelIn [] rs).ret
      (evalSrc entrySrc a0 a1 fuelIn [] rs).log
  sensoryZeroMutation : ∀ (a0 a1 ret : BitVec 64) (log : List (Query × Reply)),
    StepSpec a0 a1 ret log → isSensoryOp a1 = true → ret = a0 ∧ log = []
  frameBlind : ∀ (t t' tActive' : UmemTree) (pActive pFrame : BitPrefix),
    Frameable t pActive pFrame →
    t.setAt pActive tActive' = some t' →
    ∃ tBlind tBlind',
      t.blindAt H pFrame = some tBlind ∧
      tBlind.root H = t.root H ∧
      tBlind.setAt pActive tActive' = some tBlind' ∧
      tBlind'.root H = t'.root H

/-- **Compiled `WordCircuit` soundness derived generically for EVERY `CoreToSemVmWitness`:**
Any satisfying assignment `w` of `(SemReg.compile W.entrySrc).circuit` on an enabled lane
(`w wEn = allOnes`) with `FieldSat w` and `statusWord = 0#64` satisfies `W.StepSpec`! -/
theorem CoreToSemVmWitness.circuit_sound {H : UmemHash} (W : CoreToSemVmWitness H)
    (w : Nat → BitVec 64)
    (hsat : (SemReg.compile W.entrySrc).circuit.Sat w)
    (hfield : (SemReg.compile W.entrySrc).FieldSat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile W.entrySrc).statusWord = 0#64) :
    W.StepSpec (w wArg0) (w wArg1) (w (SemReg.compile W.entrySrc).ret0Word)
      ((SemReg.compile W.entrySrc).effects.filterMap (portQR w)) := by
  have href := compile_refines W.entrySrc W.costPos W.costLt64 w hsat hfield hen
  have hcarry : carryOf W.entrySrc w = [] := by simp [carryOf, W.noCarry]
  rw [hcarry] at href
  let rs := ((SemReg.compile W.entrySrc).effects.filterMap (portQR w)).map Prod.snd
  have hst : (evalSrc W.entrySrc (w wArg0) (w wArg1) (w wFuelIn) [] rs).status = 0#64 :=
    (congrArg Outcome.status href).trans hok
  have hret : (evalSrc W.entrySrc (w wArg0) (w wArg1) (w wFuelIn) [] rs).ret =
      w (SemReg.compile W.entrySrc).ret0Word :=
    congrArg Outcome.ret href
  have hlog : (evalSrc W.entrySrc (w wArg0) (w wArg1) (w wFuelIn) [] rs).log =
      (SemReg.compile W.entrySrc).effects.filterMap (portQR w) :=
    congrArg Outcome.log href
  have hs := W.evalSound (w wArg0) (w wArg1) (w wFuelIn) rs hst
  rwa [hret, hlog] at hs

/-- Sensory operations compiled inside any `CoreToSemVmWitness` circuit preserve `wArg0` verbatim
and emit an empty effect log (`0` mutations, `0` deltas). -/
theorem CoreToSemVmWitness.circuit_sensory_noninterference {H : UmemHash}
    (W : CoreToSemVmWitness H) (w : Nat → BitVec 64)
    (hsat : (SemReg.compile W.entrySrc).circuit.Sat w)
    (hfield : (SemReg.compile W.entrySrc).FieldSat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile W.entrySrc).statusWord = 0#64)
    (hsens : W.isSensoryOp (w wArg1) = true) :
    w (SemReg.compile W.entrySrc).ret0Word = w wArg0 ∧
    (SemReg.compile W.entrySrc).effects.filterMap (portQR w) = [] :=
  W.sensoryZeroMutation _ _ _ _ (W.circuit_sound w hsat hfield hen hok) hsens

/-! ### Concrete Inhabited `SVB6` `SemVm` Lowering Witness (`concreteCoreSemVmWitness`) -/

/-- Packed command word for the canonical BushelCore `SemDsl` lowering witness:
- `mode` (`8` bits): `0` = sensory read (`!`, preserves state), `1` = linear slice debit (`rwTwist`)
- `cap` (`24` bits): authorized budget slice cap
- `delta` (`24` bits): requested debit amount
- `reserved` (`8` bits): must be `0` (enforced by `CoreCmd.unpackW`) -/
sem_packed CoreCmd where
  mode     : 8
  cap      : 24
  delta    : 24
  reserved : 8

/-- Pure functional specification of the lowered BushelCore `SemDsl` transition. -/
def CoreStepSpec (stateWord packedCmd ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  CoreCmd.padOk packedCmd ∧ log = [] ∧
  let cmd := CoreCmd.unpack packedCmd
  (cmd.mode = 0#64 ∧ cmd.delta = 0#64 ∧ ret = stateWord) ∨
  (cmd.mode = 1#64 ∧ cmd.delta.toNat ≤ cmd.cap.toNat ∧
    cmd.delta.toNat ≤ stateWord.toNat ∧ ret = stateWord - cmd.delta)

/-- Guarded `SemDsl` region realizing the sensory (`mode = 0`) and linear budget-slice debit
(`mode = 1`) transition. -/
def coreStepProg : SemM (W .u64) := do
  let st  ← arg0W .u64
  let raw ← arg1W .u64
  let z   ← constW 0#64
  let cmd ← CoreCmd.unpackW raw
  sem_match_tag cmd.mode with
  | 0#64 => do
      requireEqW cmd.delta z
      return st
  | 1#64 => do
      requireLeW cmd.delta cmd.cap
      requireLeW cmd.delta st
      subW st cmd.delta

/-- Compiled `SemSrc` entry region (`regionId = 0`, `cost = 2`). -/
def coreStepSrc : SemSrc :=
  SemM.region 0 "bushel_core_step" 2 coreStepProg

/-- Complete `SVB6` `SemBook` hosting `coreStepSrc`. -/
def coreStepBook : SemBook where
  name := "bushel_core_step"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [coreStepSrc]

/-- Canonical 48-byte `SemVmBookDigest` of `coreStepBook`. -/
def coreStepBookDigest48 : List UInt8 :=
  bookDigest coreStepBook

theorem coreStep_eval_sound (st packedCmd fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc coreStepSrc st packedCmd fuelIn [] rs).status = 0#64) :
    CoreStepSpec st packedCmd
      (evalSrc coreStepSrc st packedCmd fuelIn [] rs).ret
      (evalSrc coreStepSrc st packedCmd fuelIn [] rs).log := by
  refine (SemM.evalSrc_wp 0 "bushel_core_step" 2 coreStepProg st packedCmd fuelIn rs
    (fun ret log => CoreStepSpec st packedCmd ret log) (fun V _ h0 h1 hlog => ?_) hok).2
  dsimp only [coreStepProg, CoreCmd.unpackW]
  sem_vcgen
  refine ⟨by simp_all [CoreCmd.padOk], by simp_all, ?_⟩
  rcases ‹_ ∨ _› with hM0 | hM1
  · exact Or.inl (by simp_all [CoreCmd.unpack])
  · have : extractField64 0 8 packedCmd ≠ 0#64 := by rw [hM1]; decide
    exact Or.inr (by simp_all [CoreCmd.unpack])

/-- **Concrete Inhabited `CoreToSemVmWitness`:**
Proves that `CoreToSemVmWitness H` is constructively inhabited for every `UmemHash` by a real
Lean-emitted `SVB6` `SemBook` (`coreStepBook`) with zero bare `Prop` stubs! -/
def concreteCoreSemVmWitness (H : UmemHash) : CoreToSemVmWitness H where
  book := coreStepBook
  entrySrc := coreStepSrc
  entryMem := List.mem_cons_self
  costPos := by
    obtain ⟨hsrc, _, _, _⟩ := semRegion_no_slots 0 "bushel_core_step" 2 coreStepProg
    change 1 ≤ (SemM.region 0 "bushel_core_step" 2 coreStepProg).cost
    rw [hsrc]; decide
  costLt64 := by
    obtain ⟨hsrc, _, _, _⟩ := semRegion_no_slots 0 "bushel_core_step" 2 coreStepProg
    change (SemM.region 0 "bushel_core_step" 2 coreStepProg).cost < 2 ^ 64
    rw [hsrc]; decide
  noCarry := by
    obtain ⟨hsrc, _, _, _⟩ := semRegion_no_slots 0 "bushel_core_step" 2 coreStepProg
    change (SemM.region 0 "bushel_core_step" 2 coreStepProg).ncarry = 0
    rw [hsrc]
  StepSpec := CoreStepSpec
  isSensoryOp := fun raw => decide ((CoreCmd.unpack raw).mode = 0#64)
  evalSound := coreStep_eval_sound
  sensoryZeroMutation := fun a0 a1 ret log hspec hsens => by
    have hm0 : (CoreCmd.unpack a1).mode = 0#64 := of_decide_eq_true hsens
    rcases hspec.2.2 with ⟨_, _, hret⟩ | ⟨hm1, _⟩
    · exact ⟨hret, hspec.2.1⟩
    · rw [hm0] at hm1; exact absurd hm1 (by decide)
  frameBlind := fun t t' tActive' pActive pFrame hFrame hStep => by
    obtain ⟨tb, tb', h1, h2, _, h4, _, h6⟩ :=
      blindFrame_root_invariant H t t' tActive' pActive pFrame hFrame hStep
    exact ⟨tb, tb', h1, h2, h4, h6⟩

/-- **Negative Tooth 5 (`tooth_coreSemVm_sensory_nonzero_delta_traps`):**
Attempting to pass a non-zero debit (`delta = 5`) on a sensory (`mode = 0`) call traps the
compiled `SVB6` `coreStepSrc` region (`status ≠ 0#64`). -/
#tooth tooth_coreSemVm_sensory_nonzero_delta_traps :
    ∀ (st fuelIn : BitVec 64) (rs : List Reply),
      let badSensory := CoreCmd.pack { mode := 0#64, cap := 100#64, delta := 5#64 }
      (evalSrc coreStepSrc st badSensory fuelIn [] rs).status ≠ 0#64 := by
  intro st fuelIn rs badSensory hok
  have hspec := coreStep_eval_sound st badSensory fuelIn rs hok
  have hu : CoreCmd.unpack badSensory = { mode := 0#64, cap := 100#64, delta := 5#64 } := by decide
  rcases hspec.2.2 with ⟨_, hdz, _⟩ | ⟨hm1, _⟩
  · rw [hu] at hdz; exact absurd hdz (by decide)
  · rw [hu] at hm1; exact absurd hm1 (by decide)

/-- **Negative Tooth 6 (`tooth_coreSemVm_overcap_debit_traps`):**
Attempting to debit `delta = 51` beyond slice cap `cap = 50` traps `coreStepSrc`. -/
#tooth tooth_coreSemVm_overcap_debit_traps :
    ∀ (fuelIn : BitVec 64) (rs : List Reply),
      let overCap := CoreCmd.pack { mode := 1#64, cap := 50#64, delta := 51#64 }
      (evalSrc coreStepSrc 500#64 overCap fuelIn [] rs).status ≠ 0#64 := by
  intro fuelIn rs overCap hok
  have hspec := coreStep_eval_sound 500#64 overCap fuelIn rs hok
  have hu : CoreCmd.unpack overCap = { mode := 1#64, cap := 50#64, delta := 51#64 } := by decide
  rcases hspec.2.2 with ⟨hm0, _⟩ | ⟨_, hle, _⟩
  · rw [hu] at hm0; exact absurd hm0 (by decide)
  · rw [hu] at hle; exact absurd hle (by decide)

end PanZk.Bushel.CoreCalculus

#assert_std_axioms
  PanZk.Bushel.CoreCalculus.UsageGrade.add_assoc
  PanZk.Bushel.CoreCalculus.UsageGrade.add_comm
  PanZk.Bushel.CoreCalculus.UsageGrade.mul_assoc
  PanZk.Bushel.CoreCalculus.UsageGrade.mul_comm
  PanZk.Bushel.CoreCalculus.UsageGrade.left_subdistrib
  PanZk.Bushel.CoreCalculus.UsageGrade.right_subdistrib
  PanZk.Bushel.CoreCalculus.UsageGrade.tooth_join_strict_distrib_fails
  PanZk.Bushel.CoreCalculus.RegionScope.narrows_refl
  PanZk.Bushel.CoreCalculus.RegionScope.narrows_trans
  PanZk.Bushel.CoreCalculus.RegionScope.coversRegion_of_narrows
  PanZk.Bushel.CoreCalculus.RegionScope.tooth_disjoint_region_scope_refused
  PanZk.Bushel.CoreCalculus.tooth_opaqueFrame_not_duplicable
  PanZk.Bushel.CoreCalculus.rwTwist_update_frame_preserving
  PanZk.Bushel.CoreCalculus.BushelRes.op_core_self
  PanZk.Bushel.CoreCalculus.BushelRes.core_idem
  PanZk.Bushel.CoreCalculus.keykos_semantic_sensory_law
  PanZk.Bushel.CoreCalculus.says_sep_requires_compatible_era_and_disjoint_slices
  PanZk.Bushel.CoreCalculus.saysPending_discharge_sound
  PanZk.Bushel.CoreCalculus.coalgebraic_refusal_preserves_resource
  PanZk.Bushel.CoreCalculus.tooth_bang_cannot_own_rwTwist_or_grant
  PanZk.Bushel.CoreCalculus.tooth_says_sep_incompatible_era_uninhabited
  PanZk.Bushel.CoreCalculus.tooth_says_sep_overlapping_slice_uninhabited
  PanZk.Bushel.CoreCalculus.tooth_says_wrong_verifier_cannot_discharge
  PanZk.Bushel.CoreCalculus.CoreToSemVmWitness.circuit_sound
  PanZk.Bushel.CoreCalculus.CoreToSemVmWitness.circuit_sensory_noninterference
  PanZk.Bushel.CoreCalculus.coreStep_eval_sound
  PanZk.Bushel.CoreCalculus.tooth_coreSemVm_sensory_nonzero_delta_traps
  PanZk.Bushel.CoreCalculus.tooth_coreSemVm_overcap_debit_traps
