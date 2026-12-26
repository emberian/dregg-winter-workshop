import Dsig.Category.HypergraphOptic
import Dsig.Category.OpenPiop
import Dsig.Compiler.Rvsdg
import Dsig.Compiler.SlottedEgraph
import Dsig.Piop.Core

/-! # `Dsig.Compiler.ProofcellCatena`: pasting rewrites of optics, and linear capability wires

* `checkHypergraphIso_sound`: two one-layer open hypergraphs related by an accepted bijection of nodes and
  edges have the same forward map.
* `ProofCell` is a diagram of rewrites between optics: tensor, sequential composition, transitivity through
  equal intermediate maps, and a shared sub-diagram. `evalProofCell_preserves_denote`: in a diagram whose
  leaves and seams keep the forward map, so do its two ends. Nothing here is about the reverse maps.
* `checkCapLinearity`: a wire of sort `capOwn` has one producer and one consumer and enters no discard edge.
* `cmpGt_assert_sound`: an assertion on a comparison succeeds exactly when it holds. -/
namespace Dsig.Compiler

open Dsig.Piop
open Dsig.Category
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Isomorphic hypergraphs have the same forward map -/

/-- Explicit isomorphism witness between two 1-layer `OpenHypergraph`s `G₁, G₂ : OpenHypergraph R W E I O`.
    (`nodePerm` and `nodeInv` witness a bijection on `Fin W`; `edgePerm` and `edgeInv` on `Fin E`). -/
structure HypergraphIso (W E : Nat) where
  nodePerm : Fin W → Fin W
  nodeInv  : Fin W → Fin W
  edgePerm : Fin E → Fin E
  edgeInv  : Fin E → Fin E

def checkHypergraphIso {R : Type} [DecidableEq R] {W E I O : Nat}
    (iso : HypergraphIso W E)
    (G₁ G₂ : OpenHypergraph R W E I O) : Bool :=
  (List.finRange W).all (fun w =>
    decide (iso.nodeInv (iso.nodePerm w) = w ∧ iso.nodePerm (iso.nodeInv w) = w)) &&
  (List.finRange E).all (fun e =>
    decide (iso.edgeInv (iso.edgePerm e) = e ∧ iso.edgePerm (iso.edgeInv e) = e ∧
            G₂.s (iso.edgePerm e) = iso.nodePerm (G₁.s e) ∧
            G₂.t (iso.edgePerm e) = iso.nodePerm (G₁.t e) ∧
            G₂.weight (iso.edgePerm e) = G₁.weight e)) &&
  (List.finRange I).all (fun i => decide (G₂.inPort i = iso.nodePerm (G₁.inPort i))) &&
  (List.finRange O).all (fun o => decide (G₂.outPort o = iso.nodePerm (G₁.outPort o)))

private theorem finSum_equiv {R : Type} [LawfulCommRing R] :
    ∀ {n : Nat} (σ τ : Fin n → Fin n),
      (∀ i, τ (σ i) = i) → (∀ j, σ (τ j) = j) →
      ∀ (g : Fin n → R), finSum n (fun i => g (σ i)) = finSum n g := by
  intro n σ τ hL hR g
  have h1 : ∀ i : Fin n, g (σ i) = finSum n (fun j => if j = σ i then g j else zero) := by
    intro i; symm
    rw [finSum_congr (g := fun j => if j = σ i then g (σ i) else zero)]
    · exact finSum_ite_eq n (σ i) (g (σ i))
    · intro j; by_cases hj : j = σ i <;> simp [hj]
  rw [finSum_congr h1, finSum_comm n n]
  apply finSum_congr; intro j
  rw [finSum_congr (g := fun i => if i = τ j then g j else zero)]
  · exact finSum_ite_eq n (τ j) (g j)
  · intro i
    by_cases hi : i = τ j
    · subst hi; simp [hR j]
    · have hne : j ≠ σ i := fun heq => hi (by rw [heq, hL i])
      simp [hi, hne]

/-- Hypergraphs related by an accepted isomorphism have the same forward map. -/
theorem checkHypergraphIso_sound {R : Type} [LawfulCommRing R] [DecidableEq R]
    {W E I O : Nat} {iso : HypergraphIso W E} {G₁ G₂ : OpenHypergraph R W E I O}
    (hIso : checkHypergraphIso iso G₁ G₂ = true) (x : Vec R I) :
    evalFwd 1 G₁ x = evalFwd 1 G₂ x := by
  simp only [checkHypergraphIso, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hIso
  rcases hIso with ⟨⟨⟨hNodes, hEdges⟩, hIn⟩, hOut⟩
  have hnL : ∀ w, iso.nodeInv (iso.nodePerm w) = w := fun w => (hNodes w (List.mem_finRange w)).1
  have hnR : ∀ w, iso.nodePerm (iso.nodeInv w) = w := fun w => (hNodes w (List.mem_finRange w)).2
  have heL : ∀ e, iso.edgeInv (iso.edgePerm e) = e := fun e => (hEdges e (List.mem_finRange e)).1
  have heR : ∀ e, iso.edgePerm (iso.edgeInv e) = e := fun e => (hEdges e (List.mem_finRange e)).2.1
  have hInEq : ∀ i, G₂.inPort i = iso.nodePerm (G₁.inPort i) := fun i => hIn i (List.mem_finRange i)
  have hOutEq : ∀ o, G₂.outPort o = iso.nodePerm (G₁.outPort o) := fun o => hOut o (List.mem_finRange o)
  have hInj : ∀ w : Fin W, injectInputs G₂.inPort x (iso.nodePerm w) = injectInputs G₁.inPort x w := by
    intro w; unfold injectInputs
    apply finSum_congr; intro i
    rw [hInEq i]
    by_cases h : G₁.inPort i = w
    · subst h; simp
    · have h' : iso.nodePerm (G₁.inPort i) ≠ iso.nodePerm w :=
        fun heq => h (by rw [← hnL (G₁.inPort i), heq, hnL w])
      simp [h, h']
  funext o
  change stepHyperedges G₁ (injectInputs G₁.inPort x) (G₁.outPort o) =
         stepHyperedges G₂ (injectInputs G₂.inPort x) (G₂.outPort o)
  rw [hOutEq o]
  unfold stepHyperedges
  conv => rhs; rw [← finSum_equiv iso.edgePerm iso.edgeInv heL heR]
  symm; apply finSum_congr; intro e
  have he := hEdges e (List.mem_finRange e)
  rw [he.2.2.1, he.2.2.2.1, he.2.2.2.2, hInj (G₁.s e)]
  by_cases ht : G₁.t e = G₁.outPort o
  · rw [ht]; simp
  · have ht' : iso.nodePerm (G₁.t e) ≠ iso.nodePerm (G₁.outPort o) :=
      fun heq => ht (by rw [← hnL (G₁.t e), heq, hnL (G₁.outPort o)])
    simp [ht, ht']

/-! ## 2. Diagrams of rewrites -/

/-- A 1-cell morphism `Vec R A → Vec R B` packaged with its reverse-adjoint `AdjointOptic R A B`. -/
abbrev Morph1 (R : Type) (A B : Nat) := AdjointOptic R A B

/-- Two `AdjointOptic` 1-cells are denotationally equivalent (`OpticDenoteEq`) when they compute
    the exact same forward map `(f.fwd x).2 = (g.fwd x).2` for all `x`. -/
def OpticDenoteEq {R : Type} {A B : Nat} (f g : Morph1 R A B) : Prop :=
  ∀ x : Vec R A, (f.fwd x).2 = (g.fwd x).2

/-- A 2-cell `Rewrite2Cell R A B` (`f ⇒ g`) between parallel 1-cells `A → B`. -/
structure Rewrite2Cell (R : Type) (A B : Nat) where
  src : Morph1 R A B
  tgt : Morph1 R A B

/-- A diagram of rewrites: a leaf, the identity on `m`, the tensor `c0`, the sequential composition `c1`, the
transitivity `c2` (its middle maps are compared in `ProofCellSound`), and `letCopy`, which uses the result of
one diagram several times in another. -/
inductive ProofCell (R : Type) : Nat → Nat → Type 1 where
  | axiomR {A B : Nat} (rw : Rewrite2Cell R A B) : ProofCell R A B
  | refl {A B : Nat} (m : Morph1 R A B) : ProofCell R A B
  | c0 {A₁ B₁ A₂ B₂ : Nat}
      (p₁ : ProofCell R A₁ B₁) (p₂ : ProofCell R A₂ B₂) :
      ProofCell R (A₁ + A₂) (B₁ + B₂)
  | c1 {A B C : Nat}
      (p₁ : ProofCell R A B) (p₂ : ProofCell R B C) :
      ProofCell R A C
  | c2 {A B : Nat}
      (p₁ p₂ : ProofCell R A B) :
      ProofCell R A B
  | letCopy {A₀ B₀ A B : Nat}
      (shared : ProofCell R A₀ B₀)
      (use : Rewrite2Cell R A₀ B₀ → ProofCell R A B) :
      ProofCell R A B

/-- Evaluate a `ProofCell` 2-cell diagram to its composite boundary `Rewrite2Cell` (`src ⇒ tgt`). -/
def evalProofCell {R : Type} : {A B : Nat} → ProofCell R A B → Rewrite2Cell R A B
  | _, _, .axiomR rw => rw
  | _, _, .refl m => ⟨m, m⟩
  | _, _, .c0 p₁ p₂ =>
    let r₁ := evalProofCell p₁
    let r₂ := evalProofCell p₂
    ⟨tensorOptic r₁.src r₂.src, tensorOptic r₁.tgt r₂.tgt⟩
  | _, _, .c1 p₁ p₂ =>
    let r₁ := evalProofCell p₁
    let r₂ := evalProofCell p₂
    ⟨composeOptic r₁.src r₂.src, composeOptic r₁.tgt r₂.tgt⟩
  | _, _, .c2 p₁ p₂ =>
    let r₁ := evalProofCell p₁
    let r₂ := evalProofCell p₂
    ⟨r₁.src, r₂.tgt⟩
  | _, _, .letCopy shared use =>
    evalProofCell (use (evalProofCell shared))

/-- Soundness predicate on a `ProofCell`: every `axiomR` leaf is denotationally sound and every
    vertical `c2` seam connects denotationally equal intermediate morphisms (e.g. via `HypergraphIso`). -/
def ProofCellSound {R : Type} : {A B : Nat} → ProofCell R A B → Prop
  | _, _, .axiomR rw => OpticDenoteEq rw.src rw.tgt
  | _, _, .refl _ => True
  | _, _, .c0 p₁ p₂ => ProofCellSound p₁ ∧ ProofCellSound p₂
  | _, _, .c1 p₁ p₂ => ProofCellSound p₁ ∧ ProofCellSound p₂
  | _, _, .c2 p₁ p₂ =>
    ProofCellSound p₁ ∧ ProofCellSound p₂ ∧
    OpticDenoteEq (evalProofCell p₁).tgt (evalProofCell p₂).src
  | _, _, .letCopy shared use =>
    ProofCellSound shared ∧
    (∀ rw, OpticDenoteEq rw.src rw.tgt → ProofCellSound (use rw))

/-- The two ends of a sound diagram have the same forward map. -/
theorem evalProofCell_preserves_denote {R : Type} :
    ∀ {A B : Nat} (p : ProofCell R A B),
      ProofCellSound p →
      OpticDenoteEq (evalProofCell p).src (evalProofCell p).tgt
  | _, _, .axiomR _, h => h
  | _, _, .refl _, _ => fun _ => rfl
  | _, _, .c0 p₁ p₂, h => fun x => by
    rcases h with ⟨h₁, h₂⟩
    have e₁ := evalProofCell_preserves_denote p₁ h₁ (fstVec x)
    have e₂ := evalProofCell_preserves_denote p₂ h₂ (sndVec x)
    simp only [evalProofCell, tensorOptic]
    rw [e₁, e₂]
  | _, _, .c1 p₁ p₂, h => fun x => by
    rcases h with ⟨h₁, h₂⟩
    have e₁ := evalProofCell_preserves_denote p₁ h₁ x
    have e₂ := evalProofCell_preserves_denote p₂ h₂ ((evalProofCell p₁).tgt.fwd x).2
    simp only [evalProofCell, composeOptic]
    rw [e₁, e₂]
  | _, _, .c2 p₁ p₂, h => fun x =>
    (evalProofCell_preserves_denote p₁ h.1 x).trans
      ((h.2.2 x).trans (evalProofCell_preserves_denote p₂ h.2.1 x))
  | _, _, .letCopy shared use, h =>
    evalProofCell_preserves_denote (use (evalProofCell shared)) (h.2 (evalProofCell shared)
      (evalProofCell_preserves_denote shared h.1))

/-- An accepted isomorphism is a seam for `ProofCell.c2`. -/
theorem hypergraphIso_c2_seam_sound {R : Type} [LawfulCommRing R] [DecidableEq R]
    {W E I O : Nat} {iso : HypergraphIso W E} {G₁ G₂ : OpenHypergraph R W E I O}
    (hIso : checkHypergraphIso iso G₁ G₂ = true) :
    OpticDenoteEq (toAdjointOptic 1 G₁) (toAdjointOptic 1 G₂) :=
  fun x => checkHypergraphIso_sound hIso x

/-- **A rewrite leaf by an accepted isomorphism** is sound: its two hypergraphs have one forward map. -/
theorem proofCellSound_iso {R : Type} [LawfulCommRing R] [DecidableEq R]
    {W E I O : Nat} {iso : HypergraphIso W E} {G₁ G₂ : OpenHypergraph R W E I O}
    (hIso : checkHypergraphIso iso G₁ G₂ = true) :
    ProofCellSound (ProofCell.axiomR ⟨toAdjointOptic 1 G₁, toAdjointOptic 1 G₂⟩) :=
  hypergraphIso_c2_seam_sound hIso

theorem proofCellSound_c0 {R : Type} {A₁ B₁ A₂ B₂ : Nat} {p₁ : ProofCell R A₁ B₁} {p₂ : ProofCell R A₂ B₂}
    (h₁ : ProofCellSound p₁) (h₂ : ProofCellSound p₂) : ProofCellSound (ProofCell.c0 p₁ p₂) :=
  ⟨h₁, h₂⟩

theorem proofCellSound_c1 {R : Type} {A B C : Nat} {p₁ : ProofCell R A B} {p₂ : ProofCell R B C}
    (h₁ : ProofCellSound p₁) (h₂ : ProofCellSound p₂) : ProofCellSound (ProofCell.c1 p₁ p₂) :=
  ⟨h₁, h₂⟩

/-- Two sound diagrams paste vertically along a seam whose two maps agree. -/
theorem proofCellSound_c2 {R : Type} {A B : Nat} {p₁ p₂ : ProofCell R A B}
    (h₁ : ProofCellSound p₁) (h₂ : ProofCellSound p₂)
    (seam : OpticDenoteEq (evalProofCell p₁).tgt (evalProofCell p₂).src) : ProofCellSound (ProofCell.c2 p₁ p₂) :=
  ⟨h₁, h₂, seam⟩

/-- **Two isomorphism rewrites pasted vertically**: `G₁ ≅ G₂` then `G₂ ≅ G₃`, with the seam at `G₂`;
its ends `G₁` and `G₃` have one forward map (`evalProofCell_preserves_denote`). -/
theorem proofCellSound_iso_c2 {R : Type} [LawfulCommRing R] [DecidableEq R]
    {W E I O : Nat} {iso₁ iso₂ : HypergraphIso W E} {G₁ G₂ G₃ : OpenHypergraph R W E I O}
    (h₁ : checkHypergraphIso iso₁ G₁ G₂ = true) (h₂ : checkHypergraphIso iso₂ G₂ G₃ = true) :
    ProofCellSound (ProofCell.c2 (ProofCell.axiomR ⟨toAdjointOptic 1 G₁, toAdjointOptic 1 G₂⟩)
      (ProofCell.axiomR ⟨toAdjointOptic 1 G₂, toAdjointOptic 1 G₃⟩)) :=
  proofCellSound_c2 (proofCellSound_iso h₁) (proofCellSound_iso h₂) fun _ => rfl

/-! ## 3. Capability wires and checked comparisons -/

inductive CapSort where
  | val
  | capRef
  | capOwn
  | proofWit
  deriving DecidableEq, Repr

structure FlatHyperedge where
  sources : List Nat
  targets : List Nat
  isDiscard : Bool := false
  isClosureMarker : Bool := false
  deriving DecidableEq, Repr

structure FlatCapGraph where
  wireSorts : List CapSort
  inputs    : List Nat
  outputs   : List Nat
  edges     : List FlatHyperedge
  deriving DecidableEq, Repr

def countOcc (w : Nat) (xs : List Nat) : Nat :=
  xs.countP (· == w)

def wireProducers (g : FlatCapGraph) (w : Nat) : Nat :=
  countOcc w g.inputs + g.edges.foldr (fun e acc => countOcc w e.targets + acc) 0

def wireConsumers (g : FlatCapGraph) (w : Nat) : Nat :=
  countOcc w g.outputs + g.edges.foldr (fun e acc => countOcc w e.sources + acc) 0

def discardedCapOwn (g : FlatCapGraph) : Bool :=
  g.edges.any fun e =>
    e.isDiscard && e.sources.any (fun u => g.wireSorts[u]? == some .capOwn)

/-- Every `capOwn` wire has one producer and one consumer, and none enters a discard edge. -/
def checkCapLinearity (g : FlatCapGraph) : Bool :=
  !discardedCapOwn g &&
  (List.range g.wireSorts.length).all fun w =>
    match g.wireSorts[w]? with
    | some .capOwn => decide (wireProducers g w = 1 ∧ wireConsumers g w = 1)
    | _ => true

theorem checkCapLinearity_sound {g : FlatCapGraph} (h : checkCapLinearity g = true) :
    discardedCapOwn g = false ∧
    ∀ (w : Nat) (hw : w < g.wireSorts.length),
      g.wireSorts[w] = .capOwn → wireProducers g w = 1 ∧ wireConsumers g w = 1 := by
  simp only [checkCapLinearity, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨h.1, fun w hw hOwn => ?_⟩
  have hwAll := h.2 w (List.mem_range.mpr hw)
  simp [List.getElem?_eq_getElem hw, hOwn] at hwAll
  exact hwAll

/-- An owned wire read twice, or discarded, is refused; a shared reference read twice and an owned wire passed
on once are accepted. -/
theorem falsifier_cap_own_duplicate_or_discard_rejected :
    let dupOwn : FlatCapGraph := {
      wireSorts := [.capOwn, .val, .val]
      inputs := [0]
      outputs := [1, 2]
      edges := [{ sources := [0], targets := [1] }, { sources := [0], targets := [2] }]
    }
    let discardOwn : FlatCapGraph := {
      wireSorts := [.capOwn]
      inputs := [0]
      outputs := []
      edges := [{ sources := [0], targets := [], isDiscard := true }]
    }
    let sharedRef : FlatCapGraph := {
      wireSorts := [.capRef, .val, .val]
      inputs := [0]
      outputs := [1, 2]
      edges := [{ sources := [0], targets := [1] }, { sources := [0], targets := [2] }]
    }
    let validOwnChain : FlatCapGraph := {
      wireSorts := [.capOwn, .capOwn]
      inputs := [0]
      outputs := [1]
      edges := [{ sources := [0], targets := [1] }]
    }
    checkCapLinearity dupOwn = false ∧
    checkCapLinearity discardOwn = false ∧
    checkCapLinearity sharedRef = true ∧
    checkCapLinearity validOwnChain = true := by
  dsimp only
  decide

/-- The result of `y < x` with what each value of it means, as Catena's `u64.gt` returns. -/
structure CmpGtResult (x y : Nat) where
  flag : Bool
  whenTrue : flag = true → y < x
  whenFalse : flag = false → ¬ (y < x)

def cmpGtProofCarrying (x y : Nat) : CmpGtResult x y :=
  if h : y < x then
    ⟨true, fun _ => h, fun hf => Bool.noConfusion hf⟩
  else
    ⟨false, fun ht => Bool.noConfusion ht, fun _ => h⟩

def assertTrue {P : Prop} (b : Bool) (hImp : b = true → P) : Option (PLift P) :=
  match b, hImp with
  | true, h => some ⟨h rfl⟩
  | false, _ => none

theorem cmpGt_assert_sound (x y : Nat) :
    let r := cmpGtProofCarrying x y
    ((assertTrue r.flag r.whenTrue).isSome = true ↔ y < x) := by
  dsimp only
  unfold cmpGtProofCarrying
  by_cases h : y < x
  · rw [dite_eq_left h]
    simp [assertTrue, h]
  · rw [dite_eq_right h]
    simp [assertTrue, h]

end Dsig.Compiler
