import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Piop.SlabExtractorBridge
import PanZk.Bushel.UmemPcm
import PanZk.Bushel.PrefixSpineSlabEmit
import PanZk.Bushel.IdealVatWorld

/-! # `PanZk.Bushel.RefinementContract` — how untrusted hosts realise `IdealVatWorld`

`IdealVatWorld` says what a vat program means. This file states what the cryptographic system
must deliver for a run on untrusted hosts to be a run of that meaning, in terms of the objects
already in the tree: `UmemPcm.UmemTree`/`pcmOp`/`pcmCore`/`ReanchoredFPU`, `Authmesh.AuthGrant`/
`UmemPcm.combineGrant`, `PrefixSpine.prefixSpineSlabCircuit` and
`Dsig.Piop.SlabExtractorBridge.slab_circuit_knowledge_soundness_bridge`.

Two kinds of statement appear, and they are kept apart:

* **Proved here.** The structural lemmas that hold with no cryptographic assumption, or with an
  explicit collision witness as an alternative conclusion: the representation relation and its
  transport along memory operations (`realizes_memOp`), blind frames (`realizes_blindFrame`,
  `blind_view_depends_only_on_root`), sensory erasure (`realizes_sensory`), slice merging
  (`mergeSlices_realizes_combineGrant`), root binding (`realizes_root_binding`), certification
  grades (`CertGrade.join_admits_iff`), the composition of the PIOP extractor with the
  prefix-spine circuit (`zk_prefix_spine_extracts_framed_transition`), the substrate profile
  (`tooth_no_substrate_dominates`), and the two top-level contracts as compositions of their
  carriers (`real_trace_extracts_ideal_or_slashes`, `real_view_noninterference`).
* **Assumed, as typed hypotheses.** `IntegrityCarriers` (what the ZK extractor, the spine and
  the court deliver for each message of an accepted trace), `RealSystem.honestWatcherWithin` and
  `RealSystem.dataAvailable` (without which an optimistic message gets the `unwatched` verdict
  and no guarantee), and `HidingCarriers` (`ZkHiding`, `RlweIndCpaD`, `ShamirIndependence`,
  `OpaqueHiding`). `SpineWordModel` ties the abstract `UmemHash` to the circuit's word-level
  node hash. Downstream `VatProofs/*.lean` instantiate these.

Confidentiality is stated algebraically, over the adversary's partial view `π_Adv` and a
relation `Hd` supplied by each carrier. There is no probability monad here and no claim about
polynomial time: those live inside the carriers' own proofs. -/

namespace PanZk.Bushel.RefinementContract

open Dsig
open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.UmemPcm
open PanZk.Bushel.IdealVat

set_option autoImplicit false

/-! ## 1. Loci and grades -/

/-- Where a computation on a region runs, and so who can see its plaintext. -/
inductive Locus where
  /-- In the clear on the host. -/
  | pub
  /-- Hidden witness of `prover`'s zero-knowledge proof. -/
  | zk (prover : PrincipalId)
  /-- Under `owner`'s homomorphic key. -/
  | fhe (owner : PrincipalId)
  /-- Shared `t`-of-`cohort`. -/
  | mpc (t : Nat) (cohort : List PrincipalId)
  deriving DecidableEq, Repr

/-- The locus of a sealed region. An `opaqueFrame` has none: nothing is computed on it. -/
def sealLocus : SealFunctor → Option Locus
  | .opaqueFrame => none
  | .localZk p => some (.zk p)
  | .fheGraded o _ => some (.fhe o)
  | .mpcThreshold t cohort => some (.mpc t cohort)

/-- The locus of a leaf: everything not sealed is public to the host. -/
def leafLocus : ValLeaf → Option Locus
  | .sealed f _ => sealLocus f
  | _ => some .pub

/-- Tropical noise grade of a homomorphic computation: sequencing adds, branching takes the
maximum. -/
structure NoiseGrade where
  ν : Nat
  deriving DecidableEq, Repr

namespace NoiseGrade

def zero : NoiseGrade := ⟨0⟩
def seq (a b : NoiseGrade) : NoiseGrade := ⟨a.ν + b.ν⟩
def alt (a b : NoiseGrade) : NoiseGrade := ⟨max a.ν b.ν⟩

/-- The ciphertext still decrypts under a scheme with noise budget `budget`. -/
def fits (budget : Nat) (g : NoiseGrade) : Prop := g.ν ≤ budget

theorem seq_assoc (a b c : NoiseGrade) : seq (seq a b) c = seq a (seq b c) := by
  simp only [seq, Nat.add_assoc]

theorem seq_zero (a : NoiseGrade) : seq a zero = a := rfl

theorem alt_idem (a : NoiseGrade) : alt a a = a := by
  simp only [alt, Nat.max_self]

theorem seq_distrib_alt (a b c : NoiseGrade) : seq a (alt b c) = alt (seq a b) (seq a c) := by
  simp only [seq, alt, NoiseGrade.mk.injEq]; omega

/-- A computation that fits the budget fits it at every earlier point. -/
theorem fits_of_seq {budget : Nat} {a b : NoiseGrade} (h : (seq a b).fits budget) :
    a.fits budget ∧ b.fits budget := by
  simp only [fits, seq] at h ⊢; omega

/-- A branch fits exactly when both arms do. -/
theorem fits_alt_iff (budget : Nat) (a b : NoiseGrade) :
    (alt a b).fits budget ↔ a.fits budget ∧ b.fits budget := by
  simp only [fits, alt]; omega

/-- Allocate a computation on a graded FHE seal, preserving the key owner. Check
the input before subtracting its grade, then charge the computation to the
remaining budget. The scheme supplies the budget and the grades. -/
def advance? (budget : Nat) (cost : NoiseGrade) : SealFunctor → Option SealFunctor
  | .fheGraded owner used =>
    if used ≤ budget ∧ cost.ν ≤ budget - used then some (.fheGraded owner (used + cost.ν)) else none
  | _ => none

theorem advance_fits {budget used : Nat} {owner : PrincipalId} {cost : NoiseGrade} {out : SealFunctor}
    (ok : advance? budget cost (.fheGraded owner used) = some out) :
    out = .fheGraded owner (used + cost.ν) ∧ (seq ⟨used⟩ cost).fits budget := by
  rw [advance?] at ok
  split at ok
  · exact ⟨(Option.some.inj ok).symm, by show used + cost.ν ≤ budget; omega⟩
  · cases ok

/-- After admitting a branch, either arm can run under the same owner's key
from the input seal, accounting for all noise already spent. -/
theorem branch_budget {budget used : Nat} {owner : PrincipalId} {a b : NoiseGrade} {out : SealFunctor}
    (ok : advance? budget (alt a b) (.fheGraded owner used) = some out) :
    sealLocus out = some (.fhe owner) ∧
      (seq ⟨used⟩ a).fits budget ∧ (seq ⟨used⟩ b).fits budget := by
  obtain ⟨rfl, fitsBoth⟩ := advance_fits ok
  rw [seq_distrib_alt] at fitsBoth
  exact ⟨rfl, (fits_alt_iff _ _ _).mp fitsBoth⟩

end NoiseGrade

/-- `immediateZk` does not launder an optimistic input (`PanZk.Bushel.CertGrade`). -/
#tooth tooth_zk_does_not_launder_optimistic :
    ∀ (b w v : Nat), b < v →
      CertGrade.join .immediateZk (.optimisticWindow b w) = .optimisticWindow b w ∧
      ¬ (CertGrade.join .immediateZk (.optimisticWindow b w)).admits v := by
  intro b w v hlt
  exact ⟨rfl, fun h => Nat.not_le_of_lt hlt h⟩

/-- The grade of a pending claim posted at `postedEra`. -/
def claimGrade (postedEra : Era) (c : PendingClaim) : CertGrade :=
  .optimisticWindow c.bond (c.deadline - postedEra)

/-- Every claim the ideal world lets in has a grade that admits its value at risk. -/
theorem post_grade_admits {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat} {c : PendingClaim}
    (h : postStep B w v s c = some w') : (claimGrade w.era c).admits c.valueAtRisk := by
  unfold postStep at h
  split at h
  · cases h
  · split at h
    · rename_i hg; exact hg.2.2.2.1
    · cases h

/-! ## 2. The representation relation -/

/-- The commitments a realisation uses for leaf contents. Salts and randomness live inside these
functions; the ideal world never sees them. -/
structure LeafCommit where
  page : List Nat → Digest50
  table : List Nat → Digest50
  carrier : Nat → Digest50
  sparse : List (Nat × Nat) → Digest50
  sealed : SealFunctor → List Nat → Digest50

/-- The `UmemLeaf` that commits to a value leaf. -/
def commitLeaf (C : LeafCommit) : ValLeaf → UmemLeaf
  | .rw ws => .rwTwistPage (Nat.log2 ws.length) (C.page ws)
  | .ro t => .roShoutPage (Nat.log2 t.length) (C.table t)
  | .joined c => .confluentJoin (C.carrier c)
  | .sparse es => .saltedSparseMap (C.sparse es)
  | .sealed f p => .sealedRegion f (C.sealed f p)

theorem commitLeaf_duplicable (C : LeafCommit) (s : ValLeaf) :
    isDuplicableLeaf (commitLeaf C s) = s.isDuplicable := by
  cases s <;> rfl

/-- All value leaves hashed while computing `commitView C v`. -/
def valLeaves : UmemValueTree → List ValLeaf
  | .empty => []
  | .hole => []
  | .leaf s => [s]
  | .branch l r => valLeaves l ++ valLeaves r

/-- The hash-erased view (`UmemPcm.UmemView`) of a value tree: a `hole` stays a `hole`. -/
def commitView (C : LeafCommit) : UmemValueTree → UmemView
  | .empty => .empty
  | .leaf s => .leaf (commitLeaf C s)
  | .hole => .hole
  | .branch l r => .branch (commitView C l) (commitView C r)

/-- **`t` realises `v`.** After erasing blind-sibling digests (`UmemPcm.eraseBlinds`), the real
tree is the value tree with every leaf replaced by its commitment. An ideal `hole` is a real
`blindSibling`, whatever digest it carries. -/
def RealizesMem (C : LeafCommit) (v : UmemValueTree) (t : UmemTree) : Prop :=
  eraseBlinds t = commitView C v

theorem realizes_leaf (C : LeafCommit) (s : ValLeaf) :
    RealizesMem C (.leaf s) (.leaf (commitLeaf C s)) := rfl

theorem realizes_hole (C : LeafCommit) (h : Digest50) :
    RealizesMem C .hole (.blindSibling h) := rfl

theorem realizes_getAt_leaf (C : LeafCommit) :
    ∀ (p : BitPrefix) (v : UmemValueTree) (t : UmemTree) (s : ValLeaf),
      RealizesMem C v t → v.getAt p = some (.leaf s) → t.getAt p = some (.leaf (commitLeaf C s))
  | [], v, t, s, hR, hg => by
    simp only [UmemValueTree.getAt_nil, Option.some.injEq] at hg
    subst hg
    cases t <;> simp [RealizesMem, eraseBlinds, commitView] at hR
    subst hR; rfl
  | b :: rest, v, t, s, hR, hg => by
    cases v with
    | empty | leaf _ | hole => simp at hg
    | branch vl vr =>
      cases t with
      | empty | leaf _ | blindSibling _ => simp [RealizesMem, eraseBlinds, commitView] at hR
      | branch tl tr =>
        simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq] at hR
        cases b with
        | false => exact realizes_getAt_leaf C rest vl tl s hR.1 hg
        | true => exact realizes_getAt_leaf C rest vr tr s hR.2 hg

/-- An ideal write is a real write: replacing a subtree on both sides keeps the relation. -/
theorem realizes_setAt (C : LeafCommit) :
    ∀ (p : BitPrefix) (v v' subv : UmemValueTree) (t subt : UmemTree),
      RealizesMem C v t → RealizesMem C subv subt → v.setAt p subv = some v' →
      ∃ t', t.setAt p subt = some t' ∧ RealizesMem C v' t'
  | [], v, v', subv, t, subt, _, hS, hs => by
    simp only [UmemValueTree.setAt_nil, Option.some.injEq] at hs
    subst hs
    exact ⟨subt, rfl, hS⟩
  | b :: rest, v, v', subv, t, subt, hR, hS, hs => by
    cases v with
    | empty | leaf _ | hole => simp at hs
    | branch vl vr =>
      cases t with
      | empty | leaf _ | blindSibling _ => simp [RealizesMem, eraseBlinds, commitView] at hR
      | branch tl tr =>
        simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq] at hR
        cases b with
        | false =>
          simp only [UmemValueTree.setAt_branch_false, Option.map_eq_some_iff] at hs
          obtain ⟨vl', hvl', rfl⟩ := hs
          obtain ⟨tl', htl', hR'⟩ := realizes_setAt C rest vl vl' subv tl subt hR.1 hS hvl'
          exact ⟨.branch tl' tr, by simp [htl'], by
            simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq]
            exact ⟨hR', hR.2⟩⟩
        | true =>
          simp only [UmemValueTree.setAt_branch_true, Option.map_eq_some_iff] at hs
          obtain ⟨vr', hvr', rfl⟩ := hs
          obtain ⟨tr', htr', hR'⟩ := realizes_setAt C rest vr vr' subv tr subt hR.2 hS hvr'
          exact ⟨.branch tl tr', by simp [htr'], by
            simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq]
            exact ⟨hR.1, hR'⟩⟩

/-- A real write is an ideal write: the extraction direction of `realizes_setAt`. -/
theorem realizes_setAt_extract (C : LeafCommit) :
    ∀ (p : BitPrefix) (v subv : UmemValueTree) (t t' subt : UmemTree),
      RealizesMem C v t → RealizesMem C subv subt → t.setAt p subt = some t' →
      ∃ v', v.setAt p subv = some v' ∧ RealizesMem C v' t'
  | [], v, subv, t, t', subt, _, hS, hs => by
    simp only [UmemTree.setAt_nil, Option.some.injEq] at hs
    subst hs
    exact ⟨subv, rfl, hS⟩
  | b :: rest, v, subv, t, t', subt, hR, hS, hs => by
    cases t with
    | empty | leaf _ | blindSibling _ => simp at hs
    | branch tl tr =>
      cases v with
      | empty | leaf _ | hole => simp [RealizesMem, eraseBlinds, commitView] at hR
      | branch vl vr =>
        simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq] at hR
        cases b with
        | false =>
          simp only [UmemTree.setAt_branch_false, Option.map_eq_some_iff] at hs
          obtain ⟨tl', htl', rfl⟩ := hs
          obtain ⟨vl', hvl', hR'⟩ := realizes_setAt_extract C rest vl subv tl tl' subt hR.1 hS htl'
          exact ⟨.branch vl' vr, by simp [hvl'], by
            simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq]
            exact ⟨hR', hR.2⟩⟩
        | true =>
          simp only [UmemTree.setAt_branch_true, Option.map_eq_some_iff] at hs
          obtain ⟨tr', htr', rfl⟩ := hs
          obtain ⟨vr', hvr', hR'⟩ := realizes_setAt_extract C rest vr subv tr tr' subt hR.2 hS htr'
          exact ⟨.branch vl vr', by simp [hvr'], by
            simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq]
            exact ⟨hR.1, hR'⟩⟩

/-! ### Frame transport: every ideal memory operation is one `ReanchoredFPU` -/

/-- **Frame transport.** If `t` realises `v` and the ideal world applies `o` to `v`, the real
tree takes one exclusive-leaf update at the same prefix, the result realises the new memory, the
update is a `UmemPcm.ReanchoredFPU` (so it composes with every frame any other party holds, after
re-anchoring only the digests on the active spine), and every disjoint prefix of the real tree is
bit-for-bit unchanged. -/
theorem realizes_memOp (H : UmemHash) (C : LeafCommit) {v v' : UmemValueTree} {t : UmemTree}
    {o : MemOp} (hR : RealizesMem C v t) (ho : o.apply v = some v') :
    ∃ t', RealizesMem C v' t' ∧ ReanchoredFPU H o.pfx t t' ∧
      ∀ pFrame, BitPrefix.Disjoint o.pfx pFrame → t'.getAt pFrame = t.getAt pFrame := by
  obtain ⟨old, new, hg, hold, _, hs⟩ := MemOp.apply_spec ho
  have hgt := realizes_getAt_leaf C o.pfx v t old hR hg
  obtain ⟨t', hst, hR'⟩ :=
    realizes_setAt C o.pfx v v' (.leaf new) t (.leaf (commitLeaf C new)) hR (realizes_leaf C new) hs
  refine ⟨t', hR', ?_, fun pFrame hdis => UmemTree.getAt_setAt_disjoint hdis hst⟩
  intro f full hop
  obtain ⟨a', f', full', hSetA, hAlign, hReanch, _, hop', hRoot', hDisj⟩ :=
    exclusive_leaf_update_reanchored H o.pfx t f full (commitLeaf C old) (commitLeaf C new)
      (by rw [commitLeaf_duplicable]; exact hold) hgt hop
  rw [hst] at hSetA
  cases hSetA
  exact ⟨f', full', hAlign, hReanch, hop', hRoot', hDisj⟩

/-- The same for a whole burst or turn. -/
theorem realizes_runOps (H : UmemHash) (C : LeafCommit) :
    ∀ (ops : List MemOp) (v v' : UmemValueTree) (t : UmemTree),
      RealizesMem C v t → runOps ops v = some v' →
      ∃ t', RealizesMem C v' t' ∧
        ∀ pFrame, (∀ o ∈ ops, BitPrefix.Disjoint o.pfx pFrame) → t'.getAt pFrame = t.getAt pFrame
  | [], v, v', t, hR, h => by
    simp only [runOps, Option.some.injEq] at h
    subst h
    exact ⟨t, hR, fun _ _ => rfl⟩
  | o :: os, v, v', t, hR, h => by
    simp only [runOps] at h
    cases ho : o.apply v with
    | none => simp [ho] at h
    | some v1 =>
      simp only [ho] at h
      obtain ⟨t1, hR1, _, hF1⟩ := realizes_memOp H C hR ho
      obtain ⟨t', hR', hF'⟩ := realizes_runOps H C os v1 v' t1 hR1 h
      refine ⟨t', hR', fun pFrame hd => ?_⟩
      rw [hF' pFrame (fun o' ho' => hd o' (List.mem_cons_of_mem _ ho')),
        hF1 pFrame (hd o (List.mem_cons_self ..))]

/-! ### `BlindFrame`: a `50 B` sibling is an ideal `hole` -/

theorem umem_setAt_setAt {t t1 a : UmemTree} {p : BitPrefix} (b : UmemTree)
    (h : t.setAt p a = some t1) : t1.setAt p b = t.setAt p b := by
  induction p generalizing t t1 with
  | nil => rfl
  | cons bit rest ih =>
    cases t with
    | empty | leaf _ | blindSibling _ => simp at h
    | branch l r =>
      cases bit with
      | false =>
        simp only [UmemTree.setAt_branch_false, Option.map_eq_some_iff] at h
        obtain ⟨l', hl', rfl⟩ := h
        simp only [UmemTree.setAt_branch_false, ih hl']
      | true =>
        simp only [UmemTree.setAt_branch_true, Option.map_eq_some_iff] at h
        obtain ⟨r', hr', rfl⟩ := h
        simp only [UmemTree.setAt_branch_true, ih hr']

/-- **Blind frame.** Blinding the subtree at `p` keeps the root and realises the ideal memory
with a `hole` at `p`. -/
theorem realizes_blindFrame (H : UmemHash) (C : LeafCommit) {v : UmemValueTree}
    {t tb : UmemTree} {p : BitPrefix} (hR : RealizesMem C v t) (hb : t.blindAt H p = some tb) :
    tb.root H = t.root H ∧ ∃ vb, v.setAt p .hole = some vb ∧ RealizesMem C vb tb := by
  refine ⟨UmemTree.blindAt_root_eq H hb, ?_⟩
  unfold UmemTree.blindAt at hb
  cases hg : t.getAt p with
  | none => simp [hg] at hb
  | some sub =>
    simp only [hg] at hb
    exact realizes_setAt_extract C p v .hole t tb _ hR (realizes_hole C _) hb

/-- **Sibling hiding.** The blinded tree depends on the frame only through its `Digest50` root:
two frames with the same root give the same blinded tree, bit for bit. -/
theorem blind_view_depends_only_on_root (H : UmemHash) {t t1 t2 sub1 sub2 : UmemTree}
    {p : BitPrefix} (h1 : t.setAt p sub1 = some t1) (h2 : t.setAt p sub2 = some t2)
    (hroot : sub1.root H = sub2.root H) : t1.blindAt H p = t2.blindAt H p := by
  unfold UmemTree.blindAt
  rw [UmemTree.getAt_setAt_same h1, UmemTree.getAt_setAt_same h2]
  simp only [umem_setAt_setAt _ h1, umem_setAt_setAt _ h2, hroot]

/-! ### `!`: the ideal `sensory` projection is `pcmCore` -/

/-- The persistent core on hash-erased views. -/
def viewCore : UmemView → UmemView
  | .empty => .empty
  | .hole => .hole
  | .leaf s => if isDuplicableLeaf s = true then .leaf s else .hole
  | .branch l r => .branch (viewCore l) (viewCore r)

theorem eraseBlinds_pcmCore (H : UmemHash) (t : UmemTree) :
    eraseBlinds (pcmCore H t) = viewCore (eraseBlinds t) := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s => cases s <;> simp [pcmCore, eraseBlinds, viewCore, isDuplicableLeaf]
  | branch l r ihl ihr => simp [pcmCore, eraseBlinds, viewCore, ihl, ihr]

theorem commitView_sensory (C : LeafCommit) (v : UmemValueTree) :
    commitView C (sensory v) = viewCore (commitView C v) := by
  induction v with
  | empty | hole => rfl
  | leaf s => cases s <;> simp [sensory, commitView, viewCore, commitLeaf, isDuplicableLeaf]
  | branch l r ihl ihr => simp [sensory, commitView, viewCore, ihl, ihr]

/-- **Sensory erasure.** What a `!` mount shows in the ideal world is realised by the Iris
persistent core of the real tree, which has the same root, is below the full tree in the
extension order, and accepts no `rwTwistPage` step at any prefix. -/
theorem realizes_sensory (H : UmemHash) (C : LeafCommit) {v : UmemValueTree} {t : UmemTree}
    (hR : RealizesMem C v t) :
    RealizesMem C (sensory v) (pcmCore H t) ∧ (pcmCore H t).root H = t.root H ∧
    pcmLe H (pcmCore H t) t ∧
    ∀ (p : BitPrefix) (lw : Nat) (cOld cNew : Digest50),
      applyRwTwistStep (pcmCore H t) p lw cOld cNew = none := by
  refine ⟨?_, pcmCore_root_eq H t, pcmLe_core_self H t, fun p lw cOld cNew =>
    persistent_refuses_all_rwTwist_steps H (pcmCore H t) (pcmCore_idempotent H t) p lw cOld cNew⟩
  show eraseBlinds (pcmCore H t) = commitView C (sensory v)
  rw [eraseBlinds_pcmCore, commitView_sensory, hR]

/-! ### Root binding -/

theorem commitView_injective_or_collision (C : LeafCommit) :
    ∀ (v1 v2 : UmemValueTree), commitView C v1 = commitView C v2 →
      v1 = v2 ∨ Dsig.CollisionIn (commitLeaf C) (valLeaves v1 ++ valLeaves v2)
  | .empty, v2, h => by cases v2 <;> simp [commitView] at h; exact .inl rfl
  | .hole, v2, h => by cases v2 <;> simp [commitView] at h; exact .inl rfl
  | .leaf s1, v2, h => by
    cases v2 with
    | empty | hole | branch _ _ => simp [commitView] at h
    | leaf s2 =>
      simp only [commitView, UmemView.leaf.injEq] at h
      by_cases hs : s1 = s2
      · exact .inl (by rw [hs])
      · exact .inr ⟨s1, List.mem_append_left _ List.mem_cons_self,
          s2, List.mem_append_right _ List.mem_cons_self, hs, h⟩
  | .branch l1 r1, v2, h => by
    cases v2 with
    | empty | hole | leaf _ => simp [commitView] at h
    | branch l2 r2 =>
      simp only [commitView, UmemView.branch.injEq] at h
      rcases commitView_injective_or_collision C l1 l2 h.1 with hl | hc
      · rcases commitView_injective_or_collision C r1 r2 h.2 with hr | hc
        · exact .inl (by rw [hl, hr])
        · exact .inr (hc.mono fun s hs => by
            simp only [valLeaves, List.mem_append] at hs ⊢
            rcases hs with hs | hs
            · exact .inl (.inr hs)
            · exact .inr (.inr hs))
      · exact .inr (hc.mono fun s hs => by
          simp only [valLeaves, List.mem_append] at hs ⊢
          rcases hs with hs | hs
          · exact .inl (.inl hs)
          · exact .inr (.inl hs))

/-- **Root binding.** A `Digest50` root on the spine determines the ideal memory it stands for:
two fully opened trees with the same root realise the same value tree, or two of the inputs
hashed by `H.eval` on `(t1, t2)` or by `commitLeaf C` on `(v1, v2)` collide. -/
theorem realizes_root_binding (H : UmemHash) (C : LeafCommit) {v1 v2 : UmemValueTree}
    {t1 t2 : UmemTree} (h1 : RealizesMem C v1 t1) (h2 : RealizesMem C v2 t2)
    (hu1 : t1.isUnblinded = true) (hu2 : t2.isUnblinded = true)
    (hroot : t1.root H = t2.root H) :
    v1 = v2 ∨ Dsig.CollisionIn H.eval (t1.hashInputs H ++ t2.hashInputs H) ∨
      Dsig.CollisionIn (commitLeaf C) (valLeaves v1 ++ valLeaves v2) := by
  rcases UmemTree.unblinded_root_binding_or_collision H t1 t2 hu1 hu2 hroot with heq | hc
  · subst heq
    rcases commitView_injective_or_collision C v1 v2 (h1.symm.trans h2) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · exact .inr (.inl hc)

/-- Without binding the root says nothing: under a constant hash two different memories share
a root and their hash inputs collide. -/
#tooth tooth_colliding_hash_breaks_root_binding :
    ∀ (C : LeafCommit) (d : Digest50),
      let H : UmemHash := ⟨d, fun _ => d, fun _ _ => d⟩
      let t1 : UmemTree := .leaf (commitLeaf C (.rw [1]))
      let t2 : UmemTree := .branch .empty .empty
      t1.root H = t2.root H ∧
      (UmemValueTree.leaf (.rw [1])) ≠ .branch .empty .empty ∧
      Dsig.CollisionIn H.eval (t1.hashInputs H ++ t2.hashInputs H) := by
  intro C d H t1 t2
  exact ⟨rfl, by simp,
    .leaf (commitLeaf C (.rw [1])), List.mem_append_left _ List.mem_cons_self,
    .branch d d, List.mem_append_right _ List.mem_cons_self, by simp, rfl⟩

/-! ### Slices are `AuthGrant` budget slices -/

/-- The `AuthGrant` presenting an ideal slice to `holder` under `scope` and `ops`. -/
def sliceGrant (holder : PrincipalId) (scope : GrantScope) (ops : BitVec 64) (s : SaysSlice) :
    AuthGrant :=
  ⟨BitVec.ofNat 64 s.issuer, holder, scope, ops, BitVec.ofNat 64 s.lo, BitVec.ofNat 64 s.units,
    BitVec.ofNat 64 s.expiry, []⟩

theorem sliceGrant_bounds (holder : PrincipalId) (scope : GrantScope) (ops : BitVec 64)
    (s : SaysSlice) (hlo : s.lo ≤ s.hi) (hhi : s.hi < 2 ^ 64) :
    (sliceGrant holder scope ops s).sliceLo = s.lo ∧
    (sliceGrant holder scope ops s).sliceHi = s.hi ∧
    (sliceGrant holder scope ops s).cap.toNat = s.units := by
  have h1 : s.lo % 2 ^ 64 = s.lo := Nat.mod_eq_of_lt (by omega)
  have h2 : (s.hi - s.lo) % 2 ^ 64 = s.hi - s.lo := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · show (BitVec.ofNat 64 s.lo).toNat = s.lo
    rw [BitVec.toNat_ofNat]; exact h1
  · show (BitVec.ofNat 64 s.lo).toNat + (BitVec.ofNat 64 (s.hi - s.lo)).toNat = s.hi
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2]; omega
  · show (BitVec.ofNat 64 (s.hi - s.lo)).toNat = s.hi - s.lo
    rw [BitVec.toNat_ofNat]; exact h2

/-- **Merging slices is `combineGrant`.** When the ideal world merges two adjacent slices, the
grants that present them satisfy `UmemPcm.SlicesAdjacent`, `combineGrant` covers exactly the
merged interval, and no unit is created or lost. -/
theorem mergeSlices_realizes_combineGrant (holder : PrincipalId) (scope : GrantScope)
    (ops : BitVec 64) {a b m : SaysSlice} (hm : mergeSlices a b = some m) (hb : b.hi < 2 ^ 64) :
    let ga := sliceGrant holder scope ops a
    let gb := sliceGrant holder scope ops b
    SlicesAdjacent ga gb ∧ (combineGrant ga gb).sliceLo = m.lo ∧
    (combineGrant ga gb).sliceHi = m.hi ∧
    ∀ x, (combineGrant ga gb).unitIn x = ga.unitIn x + gb.unitIn x := by
  intro ga gb
  unfold mergeSlices at hm
  split at hm
  · rename_i hg
    obtain ⟨_, hale, hble, hadj⟩ := hg
    cases hm
    obtain ⟨halo, hahi, hacap⟩ := sliceGrant_bounds holder scope ops a hale (by omega)
    obtain ⟨hblo, hbhi, hbcap⟩ := sliceGrant_bounds holder scope ops b hble hb
    have hAdj : SlicesAdjacent ga gb := by
      refine ⟨.inl ?_, ?_, ?_, ?_⟩
      · show (sliceGrant holder scope ops a).sliceHi = (sliceGrant holder scope ops b).sliceLo
        rw [hahi, hblo]; exact hadj
      · show (sliceGrant holder scope ops a).sliceHi < 2 ^ 64
        rw [hahi]; omega
      · show (sliceGrant holder scope ops b).sliceHi < 2 ^ 64
        rw [hbhi]; exact hb
      · show (sliceGrant holder scope ops a).cap.toNat + (sliceGrant holder scope ops b).cap.toNat
          < 2 ^ 64
        rw [hacap, hbcap]; simp only [SaysSlice.units]; omega
    refine ⟨hAdj, ?_, ?_, fun x => combineGrant_unitIn_exact hAdj x⟩
    · rcases (combineGrant_slice_bounds hAdj).1 with ⟨_, hlo, _⟩ | ⟨h21, hlo, _⟩
      · rw [hlo]; exact halo
      · rw [hlo]
        have : b.hi = a.lo := by
          have := h21
          change (sliceGrant holder scope ops b).sliceHi = (sliceGrant holder scope ops a).sliceLo
            at this
          rw [hbhi, halo] at this; exact this
        show (sliceGrant holder scope ops b).sliceLo = a.lo
        rw [hblo]; omega
    · rcases (combineGrant_slice_bounds hAdj).1 with ⟨_, _, hhi⟩ | ⟨h21, _, hhi⟩
      · rw [hhi]; exact hbhi
      · rw [hhi]
        have : b.hi = a.lo := by
          have := h21
          change (sliceGrant holder scope ops b).sliceHi = (sliceGrant holder scope ops a).sliceLo
            at this
          rw [hbhi, halo] at this; exact this
        show (sliceGrant holder scope ops a).sliceHi = b.hi
        rw [hahi]; omega
  · cases hm

/-! ### `RealizesVat` -/

/-- What a host and the spine hold for one vat. -/
structure RealVat where
  /-- The tree the vat's current host has opened. -/
  tree : UmemTree
  /-- The root the spine has accepted. -/
  root : Digest50
  /-- The grants the vat presents. -/
  grants : List AuthGrant

/-- **`rv` realises `vs`.** The host's tree hashes to the spine's root and realises the ideal
memory; every ideal slice is presented by a grant with the same issuer and interval. Balance and
status are public spine state and are compared directly by the world-level relation a carrier
supplies (`IntegrityCarriers`). -/
structure RealizesVat (H : UmemHash) (C : LeafCommit) (holder : PrincipalId) (vs : VatState)
    (rv : RealVat) : Prop where
  root_eq : rv.tree.root H = rv.root
  mem : RealizesMem C vs.mem rv.tree
  slices_fit : ∀ s ∈ vs.slices, s.lo ≤ s.hi ∧ s.hi < 2 ^ 64
  grants : rv.grants.length = vs.slices.length ∧
    ∀ (i : Nat) (s : SaysSlice) (g : AuthGrant), vs.slices[i]? = some s → rv.grants[i]? = some g →
      ∃ scope ops, g = sliceGrant holder scope ops s

/-- A committed burst, or the memory part of an accepted turn, carries a realisation to a
realisation: same grants, new root, and every prefix disjoint from the operations untouched in
the host's tree. -/
theorem realizesVat_runOps (H : UmemHash) (C : LeafCommit) (holder : PrincipalId)
    {vs : VatState} {rv : RealVat} {ops : List MemOp} {mem' : UmemValueTree}
    (hR : RealizesVat H C holder vs rv) (hrun : runOps ops vs.mem = some mem') :
    ∃ rv', RealizesVat H C holder { vs with mem := mem' } rv' ∧ rv'.grants = rv.grants ∧
      ∀ pFrame, (∀ o ∈ ops, BitPrefix.Disjoint o.pfx pFrame) →
        rv'.tree.getAt pFrame = rv.tree.getAt pFrame := by
  obtain ⟨t', hR', hF⟩ := realizes_runOps H C ops vs.mem mem' rv.tree hR.mem hrun
  exact ⟨⟨t', t'.root H, rv.grants⟩, ⟨rfl, hR', hR.slices_fit, hR.grants⟩, rfl, hF⟩

/-! ## 3. Contract 1: integrity extraction -/

section ZkCarrier

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.BinField Dsig.Ir Dsig.Piop Dsig.Piop.ZkSound CommRingOps
open Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.Twist
open Dsig.Piop.SlabExtractorBridge
open PanZk.Bushel.PrefixSpine

variable {F : Type} [LawfulField F] [DecidableEq F]
  (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
  (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
  (prover : List F → Nat → List F) (K : Nat)

/-- **`ZkSlabExtractor` for the prefix-spine circuit.** An accepting `ZkSlab` proof for
`prefixSpineSlabCircuit depth` on public words `preRoot ++ postRoot ++ bind`, above the explicit
`zkErr d K / |S|` acceptance floor, yields a `FramedLeafTransition`: one hidden leaf changed
under `preRoot`, giving `postRoot`, with every sibling on its path the same before and after.
This is `slab_circuit_knowledge_soundness_bridge` followed by `prefixSpineSlabCircuit_sound`, with
no further assumption. -/
theorem zk_prefix_spine_extracts_framed_transition (depth : Nat)
    (hwf : (prefixSpineSlabCircuit depth).WF) (plan : SlabPlan)
    (hplan : plan.Lowers (prefixSpineSlabCircuit depth))
    (preRoot postRoot bind : List (BitVec 64))
    (hpre : preRoot.length = 7) (hpost : postRoot.length = 7)
    (hlen : (preRoot ++ postRoot ++ bind).length = (prefixSpineSlabCircuit depth).pubIoWords.length)
    (wTable : Nat → GF2_64)
    (compilation : SlabPiopCompilation (prefixSpineSlabCircuit depth) plan d pub Chat
      (preRoot ++ postRoot ++ bind) wTable)
    (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (hp2 : d.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr d K * S.length ^ numChallengesZk d
      < ((tuples S (numChallengesZk d)).filter
        (RunGoodZk ι limb d pub Chat Gc Psi prover K)).length * S.length) :
    FramedLeafTransition depth preRoot postRoot bind :=
  prefixSpineSlabCircuit_sound depth preRoot postRoot bind hpre hpost
    (extractedSlabWitness plan wTable)
    (slab_circuit_knowledge_soundness_bridge ι limb d pub Chat Gc Psi prover K
      (prefixSpineSlabCircuit depth) hwf plan hplan (preRoot ++ postRoot ++ bind) hlen wTable
      compilation hι hval hvalEv hp2 hK S hS hmany)

end ZkCarrier

/-- **Locked obligation: the word model of the tree hash.** The abstract `UmemHash` used by
`UmemPcm` is the circuit's `PrefixSpine.nodeHash` on seven-word digests. -/
structure SpineWordModel (H : UmemHash) where
  words : Digest50 → List (BitVec 64)
  words_len : ∀ d, (words d).length = 7
  node : ∀ a b, words (H.branchHash a b) = PrefixSpine.nodeHash (words a) (words b)

/-- The path the circuit climbs for prefix `p` in `t`, top level first: every level active, the
direction bit of the prefix, and the sibling's root as words. -/
def spinePath (H : UmemHash) (M : SpineWordModel H) :
    BitPrefix → UmemTree → List (Bool × Bool × List (BitVec 64))
  | false :: rest, .branch l r => (true, false, M.words (r.root H)) :: spinePath H M rest l
  | true :: rest, .branch l r => (true, true, M.words (l.root H)) :: spinePath H M rest r
  | _, _ => []

/-- A real subtree replacement climbs to the two roots along one path. -/
theorem setAt_climbs (H : UmemHash) (M : SpineWordModel H) :
    ∀ (p : BitPrefix) (t t' old new : UmemTree),
      t.getAt p = some old → t.setAt p new = some t' →
      (spinePath H M p t).length = p.length ∧
      (∀ q ∈ spinePath H M p t, q.2.2.length = 7) ∧
      PrefixSpine.spineRoot (spinePath H M p t) (M.words (old.root H)) = M.words (t.root H) ∧
      PrefixSpine.spineRoot (spinePath H M p t) (M.words (new.root H)) = M.words (t'.root H)
  | [], t, t', old, new, hg, hs => by
    simp only [UmemTree.getAt_nil, Option.some.injEq] at hg
    simp only [UmemTree.setAt_nil, Option.some.injEq] at hs
    subst hg; subst hs
    cases t <;> simp [spinePath, PrefixSpine.spineRoot]
  | b :: rest, t, t', old, new, hg, hs => by
    cases t with
    | empty | leaf _ | blindSibling _ => simp at hg
    | branch l r =>
      cases b with
      | false =>
        simp only [UmemTree.setAt_branch_false, Option.map_eq_some_iff] at hs
        obtain ⟨l', hl', rfl⟩ := hs
        obtain ⟨hlen, hsib, hpre, hpost⟩ := setAt_climbs H M rest l l' old new hg hl'
        refine ⟨by simp [spinePath, hlen], ?_, ?_, ?_⟩
        · intro q hq
          simp only [spinePath, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact M.words_len _
          · exact hsib q hq
        · simp only [spinePath, PrefixSpine.spineRoot, PrefixSpine.climbStep, hpre,
            UmemTree.root_branch, M.node]
          rfl
        · simp only [spinePath, PrefixSpine.spineRoot, PrefixSpine.climbStep, hpost,
            UmemTree.root_branch, M.node]
          rfl
      | true =>
        simp only [UmemTree.setAt_branch_true, Option.map_eq_some_iff] at hs
        obtain ⟨r', hr', rfl⟩ := hs
        obtain ⟨hlen, hsib, hpre, hpost⟩ := setAt_climbs H M rest r r' old new hg hr'
        refine ⟨by simp [spinePath, hlen], ?_, ?_, ?_⟩
        · intro q hq
          simp only [spinePath, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact M.words_len _
          · exact hsib q hq
        · simp only [spinePath, PrefixSpine.spineRoot, PrefixSpine.climbStep, hpre,
            UmemTree.root_branch, M.node]
          rfl
        · simp only [spinePath, PrefixSpine.spineRoot, PrefixSpine.climbStep, hpost,
            UmemTree.root_branch, M.node]
          rfl

/-- **The circuit's statement is the realised memory operation.** If `t` realises `v` and the
ideal world applies `o`, the realised transition `t → t'` satisfies the relation
`prefixSpineSlabCircuit o.pfx.length` proves, for every salt: the public words are the two roots
and the binding tag of the two leaf hashes. So an honest host can always produce the proof the
spine asks for, and the statement it proves is about exactly this operation. -/
theorem realizes_memOp_is_framed_transition (H : UmemHash) (M : SpineWordModel H)
    (C : LeafCommit) {v v' : UmemValueTree} {t : UmemTree} {o : MemOp}
    (hR : RealizesMem C v t) (ho : o.apply v = some v')
    (salt : List (BitVec 64)) (hsalt : salt.length = 4) :
    ∃ (t' : UmemTree) (old new : ValLeaf), RealizesMem C v' t' ∧
      PrefixSpine.FramedLeafTransition o.pfx.length (M.words (t.root H)) (M.words (t'.root H))
        (PrefixSpine.bindingTag salt (M.words (H.leafHash (commitLeaf C old)))
          (M.words (H.leafHash (commitLeaf C new)))) := by
  obtain ⟨old, new, hg, _, _, hs⟩ := MemOp.apply_spec ho
  have hgt := realizes_getAt_leaf C o.pfx v t old hR hg
  obtain ⟨t', hst, hR'⟩ :=
    realizes_setAt C o.pfx v v' (.leaf new) t (.leaf (commitLeaf C new)) hR (realizes_leaf C new) hs
  obtain ⟨hlen, hsib, hpre, hpost⟩ := setAt_climbs H M o.pfx t t' _ _ hgt hst
  exact ⟨t', old, new, hR', spinePath H M o.pfx t, _, _, salt, hlen, hsib, M.words_len _,
    M.words_len _, hsalt, hpre, hpost, rfl⟩

/-! ### The trace-level contract -/

/-- The real system as the spine and the court see it. -/
structure RealSystem where
  State : Type
  /-- One accepted message: a proof-carrying turn, a bonded claim, a court ruling. -/
  Msg : Type
  /-- The on-chain acceptance relation. -/
  accepts : State → Msg → State → Prop
  cert : Msg → CertGrade
  valueAtRisk : Msg → Nat
  /-- Cumulative amount already debited from the author for this message in the court ledger.
  A refutation is charged on the accepted transition that records the ruling. -/
  forfeit : State → Msg → Nat
  /-- Some honest watcher checks the message and responds inside its window. -/
  honestWatcherWithin : State → Msg → Prop
  /-- The data needed to check the message can be fetched. A host that withholds it does not
  break safety of what is already final, but no watcher can refute what it cannot read. -/
  dataAvailable : State → Msg → Prop

inductive RealTrace (R : RealSystem) : R.State → List R.Msg → R.State → Prop where
  | nil (s : R.State) : RealTrace R s [] s
  | cons {s s1 s2 : R.State} {m : R.Msg} {ms : List R.Msg} :
      R.accepts s m s1 → RealTrace R s1 ms s2 → RealTrace R s (m :: ms) s2

/-- **The integrity carriers of a trace**, the messages `ms` accepted one after another from `s0`.
What the cryptographic and on-chain machinery must deliver for each message of the trace, at the
state the messages before it reached, for `abs` to be a simulation onto `IdealVatWorld`:

* `zk_extracts`: `ZkSlabExtractor` (`zk_prefix_spine_extracts_framed_transition`), root binding
  (`realizes_root_binding`, at the blocks the trace hashes) and the spine's ordering rules make
  each `immediateZk` message of the trace a sequence of ideal steps;
* `optimistic_extracts`: given a watcher and the data, the court's rules make each optimistic
  message of the trace either a sequence of ideal steps or a positive debit covering its bond.
  A zero-bond claim with no debit must therefore extract;
* `cert_admits`: the spine accepts no message whose grade does not admit its value at risk.

The first two are said of the messages the trace shows. Said of every message the spine would
accept, they are false of any spine whose proofs are shorter than their witnesses: it accepts
proofs of false statements, which nobody finds. `cert_admits` is a rule the spine checks on
every message, and stays a rule. -/
structure IntegrityCarriers (B : Behaviors) (R : RealSystem)
    (abs : R.State → IdealVatWorld → Prop) (s0 : R.State) (ms : List R.Msg) : Prop where
  zk_extracts : ∀ (pre post : List R.Msg) (s s' : R.State) (m : R.Msg) (w : IdealVatWorld),
    ms = pre ++ m :: post → RealTrace R s0 pre s →
    R.accepts s m s' → R.cert m = .immediateZk → abs s w →
    ∃ w', IdealSteps B w w' ∧ abs s' w'
  optimistic_extracts : ∀ (pre post : List R.Msg) (s s' : R.State) (m : R.Msg) (w : IdealVatWorld)
    (bond win : Nat), ms = pre ++ m :: post → RealTrace R s0 pre s →
    R.accepts s m s' → R.cert m = .optimisticWindow bond win → abs s w →
    R.honestWatcherWithin s m → R.dataAvailable s m →
    (∃ w', IdealSteps B w w' ∧ abs s' w') ∨ R.forfeit s m + max 1 bond ≤ R.forfeit s' m
  cert_admits : ∀ (s s' : R.State) (m : R.Msg),
    R.accepts s m s' → (R.cert m).admits (R.valueAtRisk m)

/-- After its first message, the rest of a trace has the carriers of the whole. -/
theorem IntegrityCarriers.tail {B : Behaviors} {R : RealSystem}
    {abs : R.State → IdealVatWorld → Prop} {s0 s1 : R.State} {m : R.Msg} {ms : List R.Msg}
    (hc : IntegrityCarriers B R abs s0 (m :: ms)) (h : R.accepts s0 m s1) :
    IntegrityCarriers B R abs s1 ms where
  zk_extracts pre post s s' m' w e t :=
    hc.zk_extracts (m :: pre) post s s' m' w (congrArg (List.cons m) e) (.cons h t)
  optimistic_extracts pre post s s' m' w bond win e t :=
    hc.optimistic_extracts (m :: pre) post s s' m' w bond win (congrArg (List.cons m) e) (.cons h t)
  cert_admits := hc.cert_admits

/-- A particular occurrence, including the state reached immediately before the message,
the accepted edge, and the rest of the run from its successor to the given endpoint. -/
def Occurs (R : RealSystem) (start : R.State) (ms : List R.Msg) (last : R.State)
    (u : R.State) (m : R.Msg) (v : R.State) : Prop :=
  ∃ pre post, ms = pre ++ m :: post ∧ RealTrace R start pre u ∧ R.accepts u m v ∧ RealTrace R v post last

/-- Cut a real run at any accepted edge, including after a nonempty prefix. -/
theorem Occurs.of_parts {R : RealSystem} {start last u v : R.State} {m : R.Msg}
    {pre post : List R.Msg} (before : RealTrace R start pre u) (edge : R.accepts u m v)
    (after : RealTrace R v post last) :
    Occurs R start (pre ++ m :: post) last u m v :=
  ⟨pre, post, rfl, before, edge, after⟩

theorem Occurs.cons {R : RealSystem} {start next last u v : R.State} {m n : R.Msg} {ms : List R.Msg}
    (step : R.accepts start n next) (atStep : Occurs R next ms last u m v) :
    Occurs R start (n :: ms) last u m v := by
  obtain ⟨pre, post, eq, before, edge, after⟩ := atStep
  exact ⟨n :: pre, post, congrArg (List.cons n) eq, .cons step before, edge, after⟩

/-- A positive loss booked on this very occurrence. A prior debit for the same message
cannot be counted again. The amount is the increase in the court's recorded total. -/
def Forfeited (R : RealSystem) (start : R.State) (ms : List R.Msg) (last : R.State) : Prop :=
  ∃ u m v bond win paid, Occurs R start ms last u m v ∧ R.cert m = .optimisticWindow bond win ∧
    R.forfeit v m = R.forfeit u m + paid ∧ 0 < paid ∧ R.valueAtRisk m ≤ bond ∧ bond ≤ paid

/-- Only the optimistic occurrences on runs between these endpoints need watching. -/
def Watched (R : RealSystem) (start : R.State) (ms : List R.Msg) (last : R.State) : Prop :=
  ∀ u m v bond win, Occurs R start ms last u m v → R.cert m = .optimisticWindow bond win →
    R.honestWatcherWithin u m ∧ R.dataAvailable u m

inductive TraceVerdict (B : Behaviors) (R : RealSystem) (abs : R.State → IdealVatWorld → Prop)
    (w0 : IdealVatWorld) (start : R.State) (ms : List R.Msg) (last : R.State) : Prop where
  | ideal (w : IdealVatWorld) : IdealSteps B w0 w → abs last w → TraceVerdict B R abs w0 start ms last
  | forfeited : Forfeited R start ms last → TraceVerdict B R abs w0 start ms last
  | unwatched (u : R.State) (m : R.Msg) (v : R.State) (bond win : Nat) :
      Occurs R start ms last u m v → R.cert m = .optimisticWindow bond win →
      ¬ (R.honestWatcherWithin u m ∧ R.dataAvailable u m) → TraceVerdict B R abs w0 start ms last

theorem TraceVerdict.cons {B : Behaviors} {R : RealSystem}
    {abs : R.State → IdealVatWorld → Prop} {w0 w1 : IdealVatWorld} {ms : List R.Msg}
    {s0 s1 s : R.State} {m : R.Msg} (step : R.accepts s0 m s1) (hsteps : IdealSteps B w0 w1)
    (h : TraceVerdict B R abs w1 s1 ms s) : TraceVerdict B R abs w0 s0 (m :: ms) s := by
  cases h with
  | ideal w hw habs => exact .ideal w (IdealSteps.trans hsteps hw) habs
  | forfeited loss =>
    obtain ⟨u, n, v, b, win, paid, occ, rest⟩ := loss
    exact .forfeited ⟨u, n, v, b, win, paid, Occurs.cons step occ, rest⟩
  | unwatched u n v b win occ cert missing =>
    exact .unwatched u n v b win (Occurs.cons step occ) cert missing

/-- **Contract 1.** The real run extracts an ideal run, contains a charged refutation,
or has an optimistic occurrence missing a watcher or the data. Both exceptions identify
the accepted transition between a reachable prefix and a suffix to the actual endpoint. -/
theorem real_trace_extracts_ideal_or_slashes {B : Behaviors} {R : RealSystem}
    {abs : R.State → IdealVatWorld → Prop} {s0 s : R.State} {ms : List R.Msg}
    (hc : IntegrityCarriers B R abs s0 ms) (htrace : RealTrace R s0 ms s) :
    ∀ (w0 : IdealVatWorld), abs s0 w0 → TraceVerdict B R abs w0 s0 ms s := by
  induction htrace with
  | nil s => exact fun w0 h => .ideal w0 (.refl w0) h
  | @cons s s1 s2 m ms hacc tail ih =>
    intro w0 habs
    have ih := ih (hc.tail hacc)
    cases hcert : R.cert m with
    | immediateZk =>
      obtain ⟨w1, hsteps, habs1⟩ := hc.zk_extracts [] ms s s1 m w0 rfl (.nil s) hacc hcert habs
      exact TraceVerdict.cons hacc hsteps (ih w1 habs1)
    | optimisticWindow bond win =>
      have occ : Occurs R s (m :: ms) s2 s m s1 := Occurs.of_parts (.nil s) hacc tail
      rcases Classical.em (R.honestWatcherWithin s m ∧ R.dataAvailable s m) with hw | hnw
      · rcases hc.optimistic_extracts [] ms s s1 m w0 bond win rfl (.nil s) hacc hcert habs hw.1 hw.2 with
          ⟨w1, hsteps, habs1⟩ | hpay
        · exact TraceVerdict.cons hacc hsteps (ih w1 habs1)
        · have hadm := hc.cert_admits s s1 m hacc
          rw [hcert] at hadm
          exact .forfeited ⟨s, m, s1, bond, win, R.forfeit s1 m - R.forfeit s m,
            occ, hcert, by omega, by omega, hadm, by omega⟩
      · exact .unwatched s m s1 bond win occ hcert hnw

/-- A watcher and available data at each reachable optimistic occurrence exclude the third verdict. -/
theorem real_trace_watched_extracts_ideal_or_forfeits {B : Behaviors} {R : RealSystem}
    {abs : R.State → IdealVatWorld → Prop} {s0 s : R.State} {ms : List R.Msg}
    (hc : IntegrityCarriers B R abs s0 ms) (hwatch : Watched R s0 ms s)
    (htrace : RealTrace R s0 ms s) (w0 : IdealVatWorld) (h0 : abs s0 w0) :
    (∃ w, IdealSteps B w0 w ∧ abs s w) ∨ Forfeited R s0 ms s := by
  cases real_trace_extracts_ideal_or_slashes hc htrace w0 h0 with
  | ideal w hw habs => exact .inl ⟨w, hw, habs⟩
  | forfeited loss => exact .inr loss
  | unwatched u m v b win occ cert hn => exact absurd (hwatch u m v b win occ cert) hn

/-- A trace of `immediateZk` messages alone needs no watcher and no data-availability
assumption: it is an ideal trace. -/
theorem real_zk_trace_extracts_ideal {B : Behaviors} {R : RealSystem}
    {abs : R.State → IdealVatWorld → Prop} {s0 s : R.State} {ms : List R.Msg}
    (hc : IntegrityCarriers B R abs s0 ms) (htrace : RealTrace R s0 ms s)
    (hzk : ∀ m ∈ ms, R.cert m = .immediateZk) :
    ∀ (w0 : IdealVatWorld), abs s0 w0 → ∃ w, IdealSteps B w0 w ∧ abs s w := by
  induction htrace with
  | nil s => exact fun w0 h => ⟨w0, .refl w0, h⟩
  | @cons s s1 s2 m ms hacc _ ih =>
    intro w0 habs
    obtain ⟨w1, hsteps, habs1⟩ :=
      hc.zk_extracts [] ms s s1 m w0 rfl (.nil s) hacc (hzk m (List.mem_cons_self ..)) habs
    obtain ⟨w, hw, hfin⟩ := ih (hc.tail hacc) (fun m' hm' => hzk m' (List.mem_cons_of_mem _ hm')) w1 habs1
    exact ⟨w, IdealSteps.trans hsteps hw, hfin⟩

/-- The conservation laws of the ideal world hold of every watched real trace that forfeits
nothing. -/
theorem real_trace_conserves_or_forfeits {B : Behaviors} {R : RealSystem}
    {abs : R.State → IdealVatWorld → Prop} {s0 s : R.State} {ms : List R.Msg}
    (hc : IntegrityCarriers B R abs s0 ms)
    (hwatch : Watched R s0 ms s)
    (htrace : RealTrace R s0 ms s)
    (w0 : IdealVatWorld) (h0 : abs s0 w0) :
    (∃ w, abs s w ∧ worldValue w = worldValue w0 ∧ ∀ i, worldUnits i w = worldUnits i w0) ∨
    Forfeited R s0 ms s := by
  rcases real_trace_watched_extracts_ideal_or_forfeits hc hwatch htrace w0 h0 with
    ⟨w, hsteps, habs⟩ | h
  · exact .inl ⟨w, habs, idealSteps_conserved hsteps⟩
  · exact .inr h

/-- A one-unit debit on the second occurrence of a risk-free message. -/
private abbrev exampleCourt : RealSystem where
  State := Nat
  Msg := Bool
  accepts u _ v := v = u + 1
  cert _ := .optimisticWindow 0 1
  valueAtRisk _ := 0
  forfeit u _ := u - 1
  honestWatcherWithin u _ := 0 < u
  dataAvailable _ _ := True

/-- Mere membership and zero risk would allow a fictitious loss on the first step.
The only debit is on the second step and its watcher cannot cover the first. -/
#tooth tooth_debit_at_the_right_occurrence :
    RealTrace exampleCourt 0 [false] 1 ∧
    ¬ Forfeited exampleCourt 0 [false] 1 ∧
    ¬ Watched exampleCourt 0 [false] 1 ∧
    Watched exampleCourt 1 [false] 2 ∧
    Forfeited exampleCourt 0 [false, false] 2 := by
  refine ⟨.cons rfl (.nil _), ?_, ?_, ?_,
    ⟨1, false, 2, 0, 1, 1, ⟨[false], [], rfl, .cons rfl (.nil _), rfl, .nil _⟩,
      rfl, rfl, Nat.zero_lt_one, Nat.le_refl _, Nat.zero_le _⟩⟩
  · rintro ⟨u, m, v, b, win, paid, ⟨pre, post, eq, before, edge, _⟩, _, debit, pos, _⟩
    cases pre with
    | nil =>
      cases before
      change v = (1 : Nat) at edge
      subst v
      change 0 = 0 + paid at debit
      omega
    | cons n rest =>
      have len := congrArg List.length eq
      simp at len
  · intro h
    exact Nat.lt_irrefl 0 (h 0 false 1 0 1 ⟨[], [], rfl, .nil _, rfl, .nil _⟩ rfl).1
  · rintro u m v b win ⟨pre, post, eq, before, _, _⟩ _
    cases pre with
    | nil => cases before; exact ⟨Nat.zero_lt_one, trivial⟩
    | cons n rest =>
      have len := congrArg List.length eq
      simp at len

#assert_std_axioms Occurs.of_parts Occurs.cons IntegrityCarriers.tail TraceVerdict.cons
  real_trace_extracts_ideal_or_slashes real_trace_watched_extracts_ideal_or_forfeits
  real_zk_trace_extracts_ideal real_trace_conserves_or_forfeits tooth_debit_at_the_right_occurrence

/-! ## 4. Contract 2: relational view non-interference -/

/-- A static adversary: the set of principals whose keys it holds. -/
structure Adversary where
  corrupt : PrincipalId → Bool

def Adversary.readsLocus (A : Adversary) : Locus → Bool
  | .pub => true
  | .zk p => A.corrupt p
  | .fhe o => A.corrupt o
  | .mpc t cohort => decide (t ≤ (cohort.filter A.corrupt).length)

/-- Whether the adversary can read the plaintext of a region sealed under `f`. -/
def Adversary.readsSeal (A : Adversary) (f : SealFunctor) : Bool :=
  match sealLocus f with
  | some l => A.readsLocus l
  | none => false

/-- What the adversary learns of one leaf: a sealed plaintext it cannot read is replaced by
zeros of the same length. -/
def projLeaf (A : Adversary) : ValLeaf → ValLeaf
  | .sealed f p =>
    if A.readsSeal f = true then .sealed f p else .sealed f (List.replicate p.length 0)
  | s => s

/-- **`π_Adv` on ideal memory.** -/
def advProject (A : Adversary) : UmemValueTree → UmemValueTree
  | .empty => .empty
  | .hole => .hole
  | .leaf s => .leaf (projLeaf A s)
  | .branch l r => .branch (advProject A l) (advProject A r)

def hiddenLeaf (A : Adversary) : ValLeaf → Nat
  | .sealed f _ => if A.readsSeal f = true then 0 else 1
  | _ => 0

/-- How many sealed regions the adversary cannot read. -/
def hiddenCount (A : Adversary) : UmemValueTree → Nat
  | .leaf s => hiddenLeaf A s
  | .branch l r => hiddenCount A l + hiddenCount A r
  | _ => 0

/-- **`π_Adv` on the real tree.** The adversary's view: every region it cannot read is a `50 B`
blind sibling holding that region's leaf hash. -/
def advPartial (H : UmemHash) (A : Adversary) : UmemTree → UmemTree
  | .empty => .empty
  | .blindSibling h => .blindSibling h
  | .leaf (.sealedRegion f c) =>
    if A.readsSeal f = true then .leaf (.sealedRegion f c)
    else .blindSibling (H.leafHash (.sealedRegion f c))
  | .leaf s => .leaf s
  | .branch l r => .branch (advPartial H A l) (advPartial H A r)

theorem advPartial_root (H : UmemHash) (A : Adversary) (t : UmemTree) :
    (advPartial H A t).root H = t.root H := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s =>
    cases s with
    | sealedRegion f c =>
      by_cases hr : A.readsSeal f = true <;> simp [advPartial, hr, UmemTree.root]
    | rwTwistPage _ _ | roShoutPage _ _ | confluentJoin _ | saltedSparseMap _ => rfl
  | branch l r ihl ihr => simp [advPartial, UmemTree.root, ihl, ihr]

theorem advPartial_core (H : UmemHash) (A : Adversary) (t : UmemTree) :
    pcmCore H (advPartial H A t) = pcmCore H t := by
  induction t with
  | empty | blindSibling _ => rfl
  | leaf s =>
    cases s with
    | sealedRegion f c =>
      by_cases hr : A.readsSeal f = true <;> simp [advPartial, hr, pcmCore]
    | rwTwistPage _ _ | roShoutPage _ _ | confluentJoin _ | saltedSparseMap _ => rfl
  | branch l r ihl ihr => simp [advPartial, pcmCore, ihl, ihr]

/-- The adversary's view refines the same `Digest50` root, and what it holds persistently is a
partial view of the real tree in the extension order of `UmemPcm`. (The view itself is knowledge,
not ownership: it may show exclusive leaves, which `pcmOp` lets only one party own.) -/
theorem advPartial_refines (H : UmemHash) (A : Adversary) (t : UmemTree) :
    (advPartial H A t).root H = t.root H ∧ pcmLe H (pcmCore H (advPartial H A t)) t :=
  ⟨advPartial_root H A t, by rw [advPartial_core]; exact pcmLe_core_self H t⟩

/-- Two adversary views that differ in `n` hidden regions, each pair related by `Hd`. The
distinguishing advantage between them is at most the sum of the `n` carrier advantages. -/
inductive ViewIndist (Hd : Digest50 → Digest50 → Prop) : Nat → UmemTree → UmemTree → Prop where
  | same (t : UmemTree) : ViewIndist Hd 0 t t
  | hidden (h1 h2 : Digest50) : Hd h1 h2 → ViewIndist Hd 1 (.blindSibling h1) (.blindSibling h2)
  | branch {n m : Nat} {l1 l2 r1 r2 : UmemTree} :
      ViewIndist Hd n l1 l2 → ViewIndist Hd m r1 r2 →
      ViewIndist Hd (n + m) (.branch l1 r1) (.branch l2 r2)

/-- What the adversary sees of a region sealed under `f` with plaintext `p`. -/
def sealedDigest (H : UmemHash) (C : LeafCommit) (f : SealFunctor) (p : List Nat) : Digest50 :=
  H.leafHash (.sealedRegion f (C.sealed f p))

/-- **The hiding carriers.** `Hd d1 d2` stands for "no admissible adversary distinguishes `d1`
from `d2` beyond the carrier's bound". One field per carrier:

* `ZkHiding`: zero knowledge of the `ZkSlab` proof system, for an honest prover;
* `RlweIndCpaD`: `IND-CPA^D` of the RLWE scheme at noise grade `ν`, for an honest key owner;
* `ShamirIndependence`: fewer than `t` shares of a `t`-threshold sharing (Shamir or 3PC
  replicated) are independent of the secret;
* `OpaqueHiding`: hiding of the commitment behind an `opaqueFrame`. -/
structure HidingCarriers (A : Adversary) (H : UmemHash) (C : LeafCommit)
    (Hd : Digest50 → Digest50 → Prop) : Prop where
  ZkHiding : ∀ (prover : PrincipalId) (p1 p2 : List Nat),
    A.corrupt prover = false → p1.length = p2.length →
    Hd (sealedDigest H C (.localZk prover) p1) (sealedDigest H C (.localZk prover) p2)
  RlweIndCpaD : ∀ (owner : PrincipalId) (ν : Nat) (p1 p2 : List Nat),
    A.corrupt owner = false → p1.length = p2.length →
    Hd (sealedDigest H C (.fheGraded owner ν) p1) (sealedDigest H C (.fheGraded owner ν) p2)
  ShamirIndependence : ∀ (t : Nat) (cohort : List PrincipalId) (p1 p2 : List Nat),
    (cohort.filter A.corrupt).length < t → p1.length = p2.length →
    Hd (sealedDigest H C (.mpcThreshold t cohort) p1) (sealedDigest H C (.mpcThreshold t cohort) p2)
  OpaqueHiding : ∀ (p1 p2 : List Nat), p1.length = p2.length →
    Hd (sealedDigest H C .opaqueFrame p1) (sealedDigest H C .opaqueFrame p2)

theorem HidingCarriers.hide {A : Adversary} {H : UmemHash} {C : LeafCommit}
    {Hd : Digest50 → Digest50 → Prop} (hc : HidingCarriers A H C Hd) (f : SealFunctor)
    (p1 p2 : List Nat) (hr : A.readsSeal f = false) (hl : p1.length = p2.length) :
    Hd (sealedDigest H C f p1) (sealedDigest H C f p2) := by
  cases f with
  | opaqueFrame => exact hc.OpaqueHiding p1 p2 hl
  | localZk p =>
    exact hc.ZkHiding p p1 p2 (by simpa [Adversary.readsSeal, sealLocus, Adversary.readsLocus] using hr) hl
  | fheGraded o ν =>
    exact hc.RlweIndCpaD o ν p1 p2
      (by simpa [Adversary.readsSeal, sealLocus, Adversary.readsLocus] using hr) hl
  | mpcThreshold t cohort =>
    refine hc.ShamirIndependence t cohort p1 p2 ?_ hl
    simp only [Adversary.readsSeal, sealLocus, Adversary.readsLocus, decide_eq_false_iff_not,
      Nat.not_le] at hr
    exact hr

theorem projLeaf_sealed_inv (A : Adversary) (f : SealFunctor) (p : List Nat) (s2 : ValLeaf)
    (h : projLeaf A (.sealed f p) = projLeaf A s2) :
    ∃ p2, s2 = .sealed f p2 ∧ (A.readsSeal f = true → p2 = p) ∧
      (A.readsSeal f = false → p2.length = p.length) := by
  cases s2 with
  | sealed f2 p2 =>
    by_cases h1 : A.readsSeal f = true
    · by_cases h2 : A.readsSeal f2 = true
      · simp only [projLeaf, h1, h2, ↓reduceIte, ValLeaf.sealed.injEq] at h
        exact ⟨p2, by rw [h.1], fun _ => h.2.symm, fun hF => by rw [h1] at hF; cases hF⟩
      · simp only [projLeaf, h1, h2, Bool.false_eq_true, ↓reduceIte, ValLeaf.sealed.injEq] at h
        rw [h.1] at h1
        exact absurd h1 h2
    · by_cases h2 : A.readsSeal f2 = true
      · simp only [projLeaf, h1, h2, Bool.false_eq_true, ↓reduceIte, ValLeaf.sealed.injEq] at h
        rw [h.1] at h1
        exact absurd h2 h1
      · simp only [projLeaf, h1, h2, Bool.false_eq_true, ↓reduceIte, ValLeaf.sealed.injEq] at h
        have hlen := congrArg List.length h.2
        simp only [List.length_replicate] at hlen
        exact ⟨p2, by rw [h.1], fun hT => absurd hT h1, fun _ => hlen.symm⟩
  | rw _ | ro _ | joined _ | sparse _ =>
    by_cases h1 : A.readsSeal f = true <;> simp [projLeaf, h1] at h

theorem projLeaf_plain_inv (A : Adversary) (s1 s2 : ValLeaf)
    (hplain : ∀ f p, s1 ≠ .sealed f p) (h : projLeaf A s1 = projLeaf A s2) : s2 = s1 := by
  have h1 : projLeaf A s1 = s1 := by
    cases s1 with
    | sealed f p => exact absurd rfl (hplain f p)
    | rw _ | ro _ | joined _ | sparse _ => rfl
  cases s2 with
  | sealed f2 p2 =>
    obtain ⟨p', hs, _, _⟩ := projLeaf_sealed_inv A f2 p2 s1 h.symm
    exact absurd hs (hplain f2 p')
  | rw _ | ro _ | joined _ | sparse _ =>
    rw [h1] at h
    exact h.symm

theorem leaf_indist (H : UmemHash) (A : Adversary) (C : LeafCommit)
    (Hd : Digest50 → Digest50 → Prop)
    (hide : ∀ f p1 p2, A.readsSeal f = false → p1.length = p2.length →
      Hd (sealedDigest H C f p1) (sealedDigest H C f p2))
    (s1 s2 : ValLeaf) (h : projLeaf A s1 = projLeaf A s2) :
    ViewIndist Hd (hiddenLeaf A s1) (advPartial H A (.leaf (commitLeaf C s1)))
      (advPartial H A (.leaf (commitLeaf C s2))) := by
  cases s1 with
  | sealed f p =>
    obtain ⟨p2, rfl, hT, hF⟩ := projLeaf_sealed_inv A f p s2 h
    by_cases hr : A.readsSeal f = true
    · rw [hT hr]
      simp only [hiddenLeaf, hr, ↓reduceIte]
      exact .same _
    · have hr' : A.readsSeal f = false := by simpa using hr
      simp only [hiddenLeaf, commitLeaf, advPartial, hr]
      exact .hidden _ _ (hide f p p2 hr' (hF hr').symm)
  | rw ws =>
    rw [projLeaf_plain_inv A _ s2 (fun f p hh => by cases hh) h]; exact .same _
  | ro tb =>
    rw [projLeaf_plain_inv A _ s2 (fun f p hh => by cases hh) h]; exact .same _
  | joined c =>
    rw [projLeaf_plain_inv A _ s2 (fun f p hh => by cases hh) h]; exact .same _
  | sparse es =>
    rw [projLeaf_plain_inv A _ s2 (fun f p hh => by cases hh) h]; exact .same _

theorem realizes_empty_inv {C : LeafCommit} {t : UmemTree} (h : RealizesMem C .empty t) :
    t = .empty := by
  cases t <;> simp [RealizesMem, eraseBlinds, commitView] at h
  rfl

theorem realizes_leaf_inv {C : LeafCommit} {s : ValLeaf} {t : UmemTree}
    (h : RealizesMem C (.leaf s) t) : t = .leaf (commitLeaf C s) := by
  cases t <;> simp [RealizesMem, eraseBlinds, commitView] at h
  rw [h]

theorem realizes_hole_inv {C : LeafCommit} {t : UmemTree} (h : RealizesMem C .hole t) :
    t.isUnblinded = false := by
  cases t <;> simp [RealizesMem, eraseBlinds, commitView] at h
  rfl

theorem realizes_branch_inv {C : LeafCommit} {vl vr : UmemValueTree} {t : UmemTree}
    (h : RealizesMem C (.branch vl vr) t) :
    ∃ tl tr, t = .branch tl tr ∧ RealizesMem C vl tl ∧ RealizesMem C vr tr := by
  cases t with
  | empty | leaf _ | blindSibling _ => simp [RealizesMem, eraseBlinds, commitView] at h
  | branch tl tr =>
    simp only [RealizesMem, eraseBlinds, commitView, UmemView.branch.injEq] at h
    exact ⟨tl, tr, rfl, h.1, h.2⟩

/-- **View indistinguishability for one vat's memory.** Two ideal memories that agree on
`π_Adv`, realised by fully opened trees, give adversary views related by `ViewIndist` with
exactly as many carrier hops as there are regions the adversary cannot read. -/
theorem adv_view_indist (H : UmemHash) (A : Adversary) (C : LeafCommit)
    (Hd : Digest50 → Digest50 → Prop)
    (hide : ∀ f p1 p2, A.readsSeal f = false → p1.length = p2.length →
      Hd (sealedDigest H C f p1) (sealedDigest H C f p2)) :
    ∀ (v1 v2 : UmemValueTree) (t1 t2 : UmemTree),
      RealizesMem C v1 t1 → RealizesMem C v2 t2 →
      t1.isUnblinded = true → t2.isUnblinded = true →
      advProject A v1 = advProject A v2 →
      ViewIndist Hd (hiddenCount A v1) (advPartial H A t1) (advPartial H A t2)
  | .empty, v2, t1, t2, h1, h2, _, _, hp => by
    cases v2 with
    | empty =>
      rw [realizes_empty_inv h1, realizes_empty_inv h2]; exact .same _
    | leaf _ | hole | branch _ _ => simp [advProject] at hp
  | .hole, _, t1, _, h1, _, hu1, _, _ => by
    rw [realizes_hole_inv h1] at hu1; cases hu1
  | .leaf s1, v2, t1, t2, h1, h2, _, _, hp => by
    cases v2 with
    | leaf s2 =>
      simp only [advProject, UmemValueTree.leaf.injEq] at hp
      rw [realizes_leaf_inv h1, realizes_leaf_inv h2]
      exact leaf_indist H A C Hd hide s1 s2 hp
    | empty | hole | branch _ _ => simp [advProject] at hp
  | .branch l1 r1, v2, t1, t2, h1, h2, hu1, hu2, hp => by
    cases v2 with
    | branch l2 r2 =>
      simp only [advProject, UmemValueTree.branch.injEq] at hp
      obtain ⟨tl1, tr1, rfl, hl1, hr1⟩ := realizes_branch_inv h1
      obtain ⟨tl2, tr2, rfl, hl2, hr2⟩ := realizes_branch_inv h2
      simp only [UmemTree.isUnblinded, Bool.and_eq_true] at hu1 hu2
      exact .branch
        (adv_view_indist H A C Hd hide l1 l2 tl1 tl2 hl1 hl2 hu1.1 hu2.1 hp.1)
        (adv_view_indist H A C Hd hide r1 r2 tr1 tr2 hr1 hr2 hu1.2 hu2.2 hp.2)
    | empty | hole | leaf _ => simp [advProject] at hp

/-- The public projection of a vat and of a world: only sealed plaintext is projected. -/
def projVat (A : Adversary) (vs : VatState) : VatState := { vs with mem := advProject A vs.mem }

def worldProject (A : Adversary) (w : IdealVatWorld) : IdealVatWorld :=
  { w with vats := w.vats.map (projVat A) }

/-- **Contract 2: relational view non-interference.** Let two ideal worlds agree on the
adversary's projection `π_Adv`. Then they agree on everything public (era, soup, pending claims,
and each vat's balance, status and slices), and for every vat, any two fully opened trees that
realise its two memories give adversary views that
* each refine the root of the tree they come from, and
* are related by `ViewIndist` with one carrier hop (`ZkHiding`, `RlweIndCpaD ν`,
  `ShamirIndependence`, `OpaqueHiding`) per region the adversary cannot read. -/
theorem real_view_noninterference (H : UmemHash) (A : Adversary) (C : LeafCommit)
    (Hd : Digest50 → Digest50 → Prop) (hc : HidingCarriers A H C Hd)
    (w1 w2 : IdealVatWorld) (hπ : worldProject A w1 = worldProject A w2) :
    w1.era = w2.era ∧ w1.soup = w2.soup ∧ w1.pending = w2.pending ∧
    ∀ (v : VatId) (vs1 vs2 : VatState) (t1 t2 : UmemTree),
      w1.vats[v]? = some vs1 → w2.vats[v]? = some vs2 →
      RealizesMem C vs1.mem t1 → RealizesMem C vs2.mem t2 →
      t1.isUnblinded = true → t2.isUnblinded = true →
      vs1.balance = vs2.balance ∧ vs1.pendingHoles = vs2.pendingHoles ∧ vs1.slices = vs2.slices ∧
      (advPartial H A t1).root H = t1.root H ∧ (advPartial H A t2).root H = t2.root H ∧
      ViewIndist Hd (hiddenCount A vs1.mem) (advPartial H A t1) (advPartial H A t2) := by
  simp only [worldProject, IdealVatWorld.mk.injEq] at hπ
  obtain ⟨hera, hvats, hsoup, hpend, _⟩ := hπ
  refine ⟨hera, hsoup, hpend, ?_⟩
  intro v vs1 vs2 t1 t2 hv1 hv2 hR1 hR2 hu1 hu2
  have hv := congrArg (fun l => l[v]?) hvats
  simp only [List.getElem?_map, hv1, hv2, Option.map_some, Option.some.injEq, projVat,
    VatState.mk.injEq] at hv
  obtain ⟨hmem, hsl, _, hbal, hst, _⟩ := hv
  exact ⟨hbal, hst, hsl, advPartial_root H A t1, advPartial_root H A t2,
    adv_view_indist H A C Hd (fun f p1 p2 => hc.hide f p1 p2) vs1.mem vs2.mem t1 t2 hR1 hR2 hu1 hu2
      hmem⟩

/-- **Locked obligation: unwinding.** The programs `B` do not let hidden plaintext reach public
state: two worlds that agree on `π_Adv` take the same actions and still agree afterwards. This is
a property of the programs (and of the constant-shape discipline of their realisation), not of
the carriers. -/
def Unwinding (B : Behaviors) (A : Adversary) : Prop :=
  ∀ (w1 w2 w1' : IdealVatWorld) (a : Action),
    worldProject A w1 = worldProject A w2 → applyAction B w1 a = some w1' →
    ∃ w2', applyAction B w2 a = some w2' ∧ worldProject A w1' = worldProject A w2'

/-- Under `Unwinding`, agreement on `π_Adv` survives any schedule, so
`real_view_noninterference` applies at every point of two runs that start in agreement. -/
theorem noninterference_along_trace {B : Behaviors} {A : Adversary} (hu : Unwinding B A) :
    ∀ (as : List Action) (w1 w2 w1' : IdealVatWorld),
      worldProject A w1 = worldProject A w2 → runActions B as w1 = some w1' →
      ∃ w2', runActions B as w2 = some w2' ∧ worldProject A w1' = worldProject A w2'
  | [], w1, w2, w1', hπ, h => by
    simp only [runActions, Option.some.injEq] at h
    subst h
    exact ⟨w2, rfl, hπ⟩
  | a :: as, w1, w2, w1', hπ, h => by
    simp only [runActions] at h
    cases ha : applyAction B w1 a with
    | none => simp [ha] at h
    | some w1a =>
      simp only [ha] at h
      obtain ⟨w2a, ha2, hπa⟩ := hu w1 w2 w1a a hπ ha
      obtain ⟨w2', hrun, hπ'⟩ := noninterference_along_trace hu as w1a w2a w1' hπa h
      exact ⟨w2', by simp only [runActions, ha2]; exact hrun, hπ'⟩

/-- If the adversary could read a region, agreement on `π_Adv` would pin its plaintext: nothing
is hidden from a party that holds the key. -/
#tooth tooth_corrupt_owner_sees_plaintext :
    ∀ (A : Adversary) (owner : PrincipalId) (ν : Nat) (p1 p2 : List Nat),
      A.corrupt owner = true →
      advProject A (.leaf (.sealed (.fheGraded owner ν) p1)) =
        advProject A (.leaf (.sealed (.fheGraded owner ν) p2)) → p1 = p2 := by
  intro A owner ν p1 p2 hc h
  simpa [advProject, projLeaf, Adversary.readsSeal, sealLocus, Adversary.readsLocus, hc] using h

/-- Below the threshold the cohort's shares are hidden; at the threshold they are not. -/
#tooth tooth_threshold_cohort_reads_at_t :
    ∀ (a b c : PrincipalId), a ≠ b →
      let A : Adversary := ⟨fun p => p == a || p == b⟩
      A.readsSeal (.mpcThreshold 2 [a, b, c]) = true ∧
      (c ≠ a → c ≠ b → A.readsSeal (.mpcThreshold 3 [a, b, c]) = false) := by
  intro a b c hab A
  have hba : (b == a) = false := by simpa using fun h : b = a => hab h.symm
  refine ⟨?_, fun hca hcb => ?_⟩
  · simp [A, Adversary.readsSeal, sealLocus, Adversary.readsLocus, List.filter, hba]
  · have h1 : (c == a) = false := by simpa using hca
    have h2 : (c == b) = false := by simpa using hcb
    simp [A, Adversary.readsSeal, sealLocus, Adversary.readsLocus, List.filter, hba, h1, h2]

/-! ## 5. Why there are several confidential substrates

A sealed region's `Locus` says who can read it. It does not say what can be computed on it
without its owner. The three deployed substrates differ exactly there
(`hfhss/docs/SINGLE_SERVER_FHE.md`, section 4), and the difference is visible in the ideal
world: a block the substrate cannot carry on the server is a cross-vat cut
(`step_suspend` then `step_resume`, with its deadline and fallback) back to the owner. -/

/-- What one block of a private program asks for. -/
inductive BlockOp where
  /-- A linear projection. -/
  | linear
  /-- A polynomial gate of the given degree (bilinear SwiGLU, quadratic attention: degree `2`). -/
  | polynomial (degree : Nat)
  /-- An exact nonlinearity: `RMSNorm`, `SiLU`, `Softmax`, sampling. -/
  | exact
  deriving DecidableEq, Repr

inductive Substrate where
  /-- `StreamReinsPIRe` (`DPW_NONLIN=0`): the server applies linear blocks under the owner's
  key; every nonlinearity is evaluated exactly by the owner (or its threshold-decrypt bridge). -/
  | streamReinsPire (owner : PrincipalId)
  /-- Single- and half-server `C_127` RNS-CKKS: linear and degree-2 blocks on one untrusted
  server with no round trip, for as many polynomial blocks as there are `levels`. -/
  | singleServerFhe (owner : PrincipalId) (levels : Nat)
  /-- `dark-nonlin` + `dark-3pc`: every block, exact nonlinearities included, inside a
  `t`-of-`cohort` committee with no client round trip. -/
  | threeParty (t : Nat) (cohort : List PrincipalId)
  deriving DecidableEq, Repr

def Substrate.locus : Substrate → Locus
  | .streamReinsPire o => .fhe o
  | .singleServerFhe o _ => .fhe o
  | .threeParty t cohort => .mpc t cohort

/-- How a substrate carries a block. -/
inductive Carriage where
  | serverOnly
  | ownerRoundTrip
  | unsupported
  deriving DecidableEq, Repr

def Substrate.carries : Substrate → BlockOp → Carriage
  | .streamReinsPire _, .linear => .serverOnly
  | .streamReinsPire _, _ => .ownerRoundTrip
  | .singleServerFhe _ _, .linear => .serverOnly
  | .singleServerFhe _ _, .polynomial d => if d ≤ 2 then .serverOnly else .unsupported
  | .singleServerFhe _ _, .exact => .unsupported
  | .threeParty _ _, _ => .serverOnly

/-- Cross-vat cuts back to the owner that a program needs on a substrate. -/
def cutsNeeded (s : Substrate) : List BlockOp → Nat
  | [] => 0
  | op :: rest => (if s.carries op = .ownerRoundTrip then 1 else 0) + cutsNeeded s rest

def nonlinearCount : List BlockOp → Nat
  | [] => 0
  | .linear :: rest => nonlinearCount rest
  | _ :: rest => 1 + nonlinearCount rest

def polynomialCount : List BlockOp → Nat
  | [] => 0
  | .polynomial _ :: rest => 1 + polynomialCount rest
  | _ :: rest => polynomialCount rest

/-- Whether the substrate can run the program at all. -/
def Substrate.supports (s : Substrate) (prog : List BlockOp) : Bool :=
  prog.all (fun op => s.carries op != .unsupported) &&
    match s with
    | .singleServerFhe _ levels => decide (polynomialCount prog ≤ levels)
    | _ => true

/-- `StreamReinsPIRe` runs any program, at one cut per nonlinear block. -/
theorem streamReinsPire_cuts (owner : PrincipalId) (prog : List BlockOp) :
    cutsNeeded (.streamReinsPire owner) prog = nonlinearCount prog ∧
    (Substrate.streamReinsPire owner).supports prog = true := by
  constructor
  · induction prog with
    | nil => rfl
    | cons op rest ih => cases op <;> simp [cutsNeeded, nonlinearCount, Substrate.carries, ih]
  · simp only [Substrate.supports, Bool.and_true, List.all_eq_true]
    intro op _
    cases op <;> simp [Substrate.carries]

/-- The committee runs any program with no cut. -/
theorem threeParty_cuts (t : Nat) (cohort : List PrincipalId) (prog : List BlockOp) :
    cutsNeeded (.threeParty t cohort) prog = 0 ∧
    (Substrate.threeParty t cohort).supports prog = true := by
  constructor
  · induction prog with
    | nil => rfl
    | cons op rest ih => cases op <;> simp [cutsNeeded, Substrate.carries, ih]
  · simp only [Substrate.supports, Bool.and_true, List.all_eq_true]
    intro op _
    cases op <;> simp [Substrate.carries]

/-- Single-server FHE never cuts: a program it supports runs whole on the server. -/
theorem singleServerFhe_cuts (owner : PrincipalId) (levels : Nat) (prog : List BlockOp) :
    cutsNeeded (.singleServerFhe owner levels) prog = 0 := by
  induction prog with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | linear => simp [cutsNeeded, Substrate.carries, ih]
    | exact => simp [cutsNeeded, Substrate.carries, ih]
    | polynomial d =>
      by_cases hd : d ≤ 2 <;> simp [cutsNeeded, Substrate.carries, ih, hd]

/-- **No substrate dominates.** On a block of linear, bilinear, exact:
* single-server FHE cannot run it (the exact nonlinearity needs bootstrapping), though it runs
  the bilinear prefix with no cut and no committee;
* `StreamReinsPIRe` runs it with two cuts to the owner;
* the committee runs it with no cut, and is readable by an adversary holding `t` of the cohort,
  where the two FHE substrates are readable only by the key owner. -/
#tooth tooth_no_substrate_dominates :
    ∀ (owner a b c : PrincipalId),
      let prog := [BlockOp.linear, .polynomial 2, .exact]
      (Substrate.singleServerFhe owner 8).supports prog = false ∧
      (Substrate.singleServerFhe owner 8).supports [.linear, .polynomial 2] = true ∧
      (Substrate.singleServerFhe owner 0).supports [.linear, .polynomial 2] = false ∧
      cutsNeeded (.streamReinsPire owner) prog = 2 ∧
      cutsNeeded (.threeParty 2 [a, b, c]) prog = 0 ∧
      (Substrate.threeParty 2 [a, b, c]).locus = .mpc 2 [a, b, c] ∧
      (Substrate.streamReinsPire owner).locus = (Substrate.singleServerFhe owner 8).locus := by
  intro owner a b c prog
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;>
    simp [prog, Substrate.supports, Substrate.carries, cutsNeeded, polynomialCount]

end PanZk.Bushel.RefinementContract
