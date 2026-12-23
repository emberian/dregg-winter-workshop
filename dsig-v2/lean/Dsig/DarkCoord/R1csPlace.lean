import Dsig.DarkCoord.R1csBuilder
import Dsig.DarkCoord.R1csSubst

/-! # `Dsig.DarkCoord.R1csPlace` — placing templates through affine images

`R1csSubst.substTape` sends each template wire to a constant or to one target wire. Here a wire
goes to an affine form of the target (`substLinL`). Three uses, all in one map per placed
template (`placeImages`):

* a parameter goes to the constant the statement gives it;
* an interface input goes to a target form (an output wire of a template placed earlier);
* a multiplication step one of whose factors became a constant goes to that constant times the
  other factor. Its row is then a tautology and is dropped (`isTaut`), and the step leaves the
  witness schedule. This is how a template that multiplies by parameter bits (the batch
  auction's note bits) costs no wires once the parameters are fixed.

Every other template wire becomes a fresh target wire, in template order.

**Soundness does not depend on the map** (`evalRows_placeRows`): for every map `f`, the placed
rows hold at `w` exactly when the template's rows hold at the pulled-back assignment
`pullL f w`, because a dropped row holds at every assignment (`evalR1csQuadRow_of_isTaut`) and a
kept row is the template row read through `f` (`evalR1csQuadRow_substRowL`). How the images were
chosen (which steps were inlined) only decides how many wires the target has and whether the
honest witness satisfies it.
-/

namespace Dsig.DarkCoord

open Dsig.Piop
open Dsig.DarkCoord.R1csBuilder

set_option autoImplicit false

/-! ## 1. Affine substitution -/

/-- The template form `c0 + Σ c_i x_i` with each `x_i` replaced by the form `f i`. -/
def substLinL (f : Nat → R1csLin) (l : R1csLin) : R1csLin :=
  l.terms.foldl (fun acc t => linAdd acc (linScale t.2 (f t.1))) ⟨l.c0, []⟩

/-- The template assignment that `f` and the target assignment `w` induce. -/
def pullL (f : Nat → R1csLin) (w : Nat → Fp61) : Nat → Fp61 := fun i => evalR1csLin (f i) w

def substRowL (f : Nat → R1csLin) (r : R1csQuadRow) : R1csQuadRow :=
  ⟨substLinL f r.a, substLinL f r.b, substLinL f r.c⟩

def substSealL (f : Nat → R1csLin) (s : R1csSeal) : R1csSeal :=
  ⟨s.hdr.map (substLinL f), s.bodyBits.map (substLinL f), s.digest.map (substLinL f)⟩

private theorem ofNat0 : Fp61.ofNat 0 = (CommRingOps.zero : Fp61) := rfl

theorem substLinL_fold (f : Nat → R1csLin) (w : Nat → Fp61) :
    ∀ (ts : List (Nat × Fp61)) (acc : R1csLin),
      evalR1csLin (ts.foldl (fun acc t => linAdd acc (linScale t.2 (f t.1))) acc) w =
        CommRingOps.add (evalR1csLin acc w) (evalR1csTerms (pullL f w) ts)
  | [], acc => by simp only [List.foldl, evalR1csTerms]; rw [ofNat0, LawfulCommRing.add_zero]
  | (i, c) :: rest, acc => by
    simp only [List.foldl]
    rw [substLinL_fold f w rest, evalR1csLin_linAdd, evalR1csLin_linScale, evalR1csTerms,
      LawfulCommRing.add_assoc]
    rfl

theorem evalR1csLin_substLinL (f : Nat → R1csLin) (l : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (substLinL f l) w = evalR1csLin l (pullL f w) := by
  rw [substLinL, substLinL_fold]
  simp only [evalR1csLin, evalR1csTerms]
  rw [ofNat0, LawfulCommRing.add_zero]

theorem evalR1csQuadRow_substRowL (f : Nat → R1csLin) (r : R1csQuadRow) (w : Nat → Fp61) :
    evalR1csQuadRow (substRowL f r) w = evalR1csQuadRow r (pullL f w) := by
  simp only [substRowL, evalR1csQuadRow, evalR1csLin_substLinL]

theorem evalR1csSeal_substSealL (f : Nat → R1csLin) (s : R1csSeal) (w : Nat → Fp61) :
    evalR1csSeal (substSealL f s) w = evalR1csSeal s (pullL f w) := by
  simp only [substSealL, evalR1csSeal, List.length_map, List.map_map]
  have hfn : (fun l => (evalR1csLin l w).val) ∘ substLinL f = fun l => (evalR1csLin l (pullL f w)).val := by
    funext l; simp [Function.comp, evalR1csLin_substLinL]
  rw [hfn]

/-! ## 2. Tautological rows -/

/-- Every coefficient and the constant are zero. -/
def isZeroForm (l : R1csLin) : Bool :=
  l.c0 == Fp61.ofNat 0 && l.terms.all fun t => t.2 == Fp61.ofNat 0

theorem evalR1csTerms_of_zero (w : Nat → Fp61) :
    ∀ ts : List (Nat × Fp61), (ts.all fun t => t.2 == Fp61.ofNat 0) = true →
      evalR1csTerms w ts = Fp61.ofNat 0
  | [], _ => rfl
  | (i, c) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [evalR1csTerms]
    rw [evalR1csTerms_of_zero w rest h.2, h.1, ofNat0, LawfulCommRing.zero_mul,
      LawfulCommRing.add_zero]

theorem evalR1csLin_of_isZeroForm {l : R1csLin} (h : isZeroForm l = true) (w : Nat → Fp61) :
    evalR1csLin l w = Fp61.ofNat 0 := by
  simp only [isZeroForm, Bool.and_eq_true, beq_iff_eq] at h
  simp only [evalR1csLin]
  rw [evalR1csTerms_of_zero w _ h.2, h.1, ofNat0, LawfulCommRing.add_zero]

/-- A row `a · b = c` with `a` (or `b`) a constant `k` and `k · b - c` (or `k · a - c`) zero as a
    form: it holds at every assignment. -/
def isTaut (r : R1csQuadRow) : Bool :=
  (r.a.terms.isEmpty && isZeroForm (linSub (linScale r.a.c0 r.b) r.c)) ||
  (r.b.terms.isEmpty && isZeroForm (linSub (linScale r.b.c0 r.a) r.c))

theorem evalR1csLin_of_terms_nil {l : R1csLin} (h : l.terms.isEmpty = true) (w : Nat → Fp61) :
    evalR1csLin l w = l.c0 := by
  rcases l with ⟨c0, ts⟩
  cases ts with
  | nil => simp only [evalR1csLin, evalR1csTerms]; rw [ofNat0, LawfulCommRing.add_zero]
  | cons _ _ => simp at h

theorem evalR1csQuadRow_of_isTaut {r : R1csQuadRow} (h : isTaut r = true) (w : Nat → Fp61) :
    evalR1csQuadRow r w = true := by
  simp only [isTaut, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [evalR1csQuadRow, beq_iff_eq]
  rcases h with ⟨ha, hz⟩ | ⟨hb, hz⟩
  · have e := evalR1csLin_of_isZeroForm hz w
    rw [evalR1csLin_linSub, evalR1csLin_linScale, ofNat0] at e
    rw [evalR1csLin_of_terms_nil ha]
    exact LawfulCommRing.eq_of_sub_eq_zero e
  · have e := evalR1csLin_of_isZeroForm hz w
    rw [evalR1csLin_linSub, evalR1csLin_linScale, ofNat0] at e
    rw [evalR1csLin_of_terms_nil hb, LawfulCommRing.mul_comm]
    exact LawfulCommRing.eq_of_sub_eq_zero e

/-- The template rows through `f`, tautologies dropped. -/
def placeRows (f : Nat → R1csLin) (rows : List R1csQuadRow) : List R1csQuadRow :=
  (rows.map (substRowL f)).filter fun r => !isTaut r

/-- **Placement is sound and complete for satisfaction, for every map.** -/
theorem evalRows_placeRows (f : Nat → R1csLin) (rows : List R1csQuadRow) (w : Nat → Fp61) :
    (placeRows f rows).all (fun r => evalR1csQuadRow r w) =
      rows.all (fun r => evalR1csQuadRow r (pullL f w)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [placeRows, List.map_cons, List.filter_cons] at ih ⊢
    rw [List.all_cons, ← ih]
    cases ht : isTaut (substRowL f r)
    · simp only [Bool.not_false, ite_true, List.all_cons, evalR1csQuadRow_substRowL]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← evalR1csQuadRow_substRowL, evalR1csQuadRow_of_isTaut ht, Bool.true_and]

/-! ## 3. The images of a placed template -/

/-- How a template is placed: the parameter values (its first wires), the target forms of its
    interface inputs (the wires after the parameters), and the first fresh target wire. -/
structure Placement where
  params : List Fp61
  inputs : List R1csLin
  start : Nat

/-- For each wire below `numWires`, the first step that writes it. -/
def mulIndex (t : R1csTape) : Array (Option R1csMulStep) :=
  t.muls.foldr (fun m ix => ix.setIfInBounds m.dst (some m)) (Array.replicate t.numWires none)

/-- The index is the search it replaces. -/
theorem mulIndex_getD (t : R1csTape) (j : Nat) (hj : j < t.numWires) :
    (mulIndex t).getD j none = t.muls.find? (fun m => m.dst == j) := by
  have key : ∀ ms : List R1csMulStep,
      (ms.foldr (fun m ix => ix.setIfInBounds m.dst (some m))
        (Array.replicate t.numWires none)).size = t.numWires ∧
      (ms.foldr (fun m ix => ix.setIfInBounds m.dst (some m))
        (Array.replicate t.numWires none)).getD j none = ms.find? (fun m => m.dst == j) := by
    intro ms
    induction ms with
    | nil => simp [Array.getD_eq_getD_getElem?, hj]
    | cons m ms ih =>
      refine ⟨by rw [List.foldr_cons, Array.size_setIfInBounds, ih.1], ?_⟩
      have h2 := ih.2
      rw [Array.getD_eq_getD_getElem?] at h2
      rw [List.foldr_cons, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ih.1,
        List.find?_cons]
      by_cases h : m.dst = j
      · simp [h, hj]
      · simp only [h, ite_false, beq_eq_false_iff_ne.mpr h, h2]
  exact (key t.muls).2

/-- The image of template wire `j`, given the images of the wires before it: a parameter's
    constant, an input's form, an inlined product, or the next fresh wire (`some` index). -/
def imageOf (ix : Array (Option R1csMulStep)) (p : Placement) (img : Array R1csLin) (next j : Nat) :
    R1csLin × Option Nat :=
  let f := fun i => img.getD i R1csLin.zero
  if j < p.params.length then (⟨p.params.getD j (Fp61.ofNat 0), []⟩, none)
  else if j < p.params.length + p.inputs.length then
    (p.inputs.getD (j - p.params.length) R1csLin.zero, none)
  else
    match ix.getD j none with
    | some m =>
      let a := substLinL f m.a
      let b := substLinL f m.b
      if a.terms.isEmpty then (linScale a.c0 b, none)
      else if b.terms.isEmpty then (linScale b.c0 a, none)
      else (R1csLin.wire next, some next)
    | none => (R1csLin.wire next, some next)

/-- One wire: push its image and fresh index. -/
def imageStep (ix : Array (Option R1csMulStep)) (p : Placement)
    (st : Array R1csLin × Array (Option Nat) × Nat) (j : Nat) :
    Array R1csLin × Array (Option Nat) × Nat :=
  let r := imageOf ix p st.1 st.2.2 j
  (st.1.push r.1, st.2.1.push r.2, match r.2 with | some _ => st.2.2 + 1 | none => st.2.2)

/-- The images of every template wire (and of every parameter and input, whether or not the
    template has that many wires), the fresh index of each, and the next free target wire. -/
def placeImages (t : R1csTape) (p : Placement) : Array R1csLin × Array (Option Nat) × Nat :=
  (List.range (max t.numWires (p.params.length + p.inputs.length))).foldl (imageStep (mulIndex t) p) (#[], #[], p.start)

/-- A placed template: its rows, seals and steps in target wires, and its fresh base wires. -/
structure Placed where
  map : Nat → R1csLin
  rows : List R1csQuadRow
  seals : List R1csSeal
  muls : List R1csMulStep
  baseIds : List Nat
  next : Nat

def place (t : R1csTape) (p : Placement) : Placed :=
  let st := placeImages t p
  let f := fun i => st.1.getD i R1csLin.zero
  let fresh := fun i => st.2.1.getD i none
  { map := f
    rows := placeRows f t.rows
    seals := t.seals.map (substSealL f)
    muls := t.muls.filterMap fun m => (fresh m.dst).map fun j => ⟨j, substLinL f m.a, substLinL f m.b, 0⟩
    baseIds := t.baseIds.filterMap fresh
    next := st.2.2 }

def placedHolds (p : Placed) (w : Nat → Fp61) : Bool :=
  p.rows.all (fun r => evalR1csQuadRow r w) &&
  p.seals.all (fun s => evalR1csSeal s w)

theorem evalRows_place (t : R1csTape) (p : Placement) (w : Nat → Fp61) :
    placedHolds (place t p) w = evalR1csTape t (pullL (place t p).map w) := by
  unfold placedHolds evalR1csTape place
  simp only [evalRows_placeRows, List.all_map]
  congr 1
  apply List.all_congr rfl
  intro s
  simp only [Function.comp, evalR1csSeal_substSealL]

/-! ### The images of parameters and inputs -/

theorem imageStep_size (ix : Array (Option R1csMulStep)) (p : Placement) :
    ∀ (js : List Nat) (st : Array R1csLin × Array (Option Nat) × Nat),
      (js.foldl (imageStep ix p) st).1.size = st.1.size + js.length
  | [], st => rfl
  | j :: js, st => by
    rw [List.foldl_cons, imageStep_size ix p js, List.length_cons]
    simp only [imageStep, Array.size_push]
    omega

theorem imageStep_keep (ix : Array (Option R1csMulStep)) (p : Placement) (i : Nat) :
    ∀ (js : List Nat) (st : Array R1csLin × Array (Option Nat) × Nat), i < st.1.size →
      (js.foldl (imageStep ix p) st).1.getD i R1csLin.zero = st.1.getD i R1csLin.zero
  | [], _, _ => rfl
  | j :: js, st, hi => by
    rw [List.foldl_cons, imageStep_keep ix p i js _ (by simp only [imageStep, Array.size_push]; omega)]
    simp only [imageStep, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · omega
    · rfl

theorem imageFold_at (ix : Array (Option R1csMulStep)) (p : Placement) (j : Nat) :
    ∀ n, j < n → ((List.range n).foldl (imageStep ix p) (#[], #[], p.start)).1.getD j R1csLin.zero =
      (imageOf ix p ((List.range j).foldl (imageStep ix p) (#[], #[], p.start)).1
        ((List.range j).foldl (imageStep ix p) (#[], #[], p.start)).2.2 j).1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    have hsz : ((List.range n).foldl (imageStep ix p) (#[], #[], p.start)).1.size = n := by
      rw [imageStep_size]; simp
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hjn : j < n
    · rw [← imageFold_at ix p j n hjn]
      simp only [imageStep, Array.getD_eq_getD_getElem?, Array.getElem?_push]
      split
      · omega
      · rfl
    · have hj : j = n := by omega
      subst hj
      simp only [imageStep, Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, ite_true,
        Option.getD_some]

theorem placeImages_at (t : R1csTape) (p : Placement) (j : Nat)
    (hj : j < max t.numWires (p.params.length + p.inputs.length)) :
    ∃ img next, (placeImages t p).1.getD j R1csLin.zero = (imageOf (mulIndex t) p img next j).1 :=
  ⟨_, _, imageFold_at (mulIndex t) p j _ hj⟩

/-- A parameter's image is its constant. -/
theorem place_param (t : R1csTape) (p : Placement) (j : Nat)
    (hp : j < p.params.length) (w : Nat → Fp61) :
    pullL (place t p).map w j = p.params.getD j (Fp61.ofNat 0) := by
  obtain ⟨img, next, h⟩ := placeImages_at t p j (by omega)
  simp only [pullL, place]
  rw [h]
  simp only [imageOf, hp, ite_true]
  simp only [evalR1csLin, evalR1csTerms]
  rw [ofNat0, LawfulCommRing.add_zero]

/-- An input's image is its form. -/
theorem place_input (t : R1csTape) (p : Placement) (j : Nat)
    (hp : p.params.length ≤ j) (hi : j < p.params.length + p.inputs.length) (w : Nat → Fp61) :
    pullL (place t p).map w j = evalR1csLin (p.inputs.getD (j - p.params.length) R1csLin.zero) w := by
  obtain ⟨img, next, h⟩ := placeImages_at t p j (by omega)
  simp only [pullL, place]
  rw [h]
  simp only [imageOf, show ¬ j < p.params.length by omega, hi, ite_true, ite_false]

/-! ## 4. Composition and depths -/

/-- Recompute multiplicative depths in step order: a step is one deeper than the deepest wire it
    reads; base wires have depth `0`. -/
def depthPass (numWires : Nat) (muls : List R1csMulStep) : List R1csMulStep × List Nat :=
  let r := muls.foldl (fun (st : Array Nat × List R1csMulStep) m =>
      let dl := fun (l : R1csLin) => l.terms.foldl (fun d t => max d (st.1.getD t.1 0)) 0
      let d := max (dl m.a) (dl m.b) + 1
      (st.1.set! m.dst d, ⟨m.dst, m.a, m.b, d⟩ :: st.2))
    (Array.replicate numWires 0, [])
  (r.2.reverse, r.1.toList)

/-- The tape of placed templates, in order. -/
def assemble (parts : List Placed) (numWires : Nat) : R1csTape :=
  let d := depthPass numWires (parts.flatMap (·.muls))
  { numTicks := 0, numOrders := parts.length, baseIds := parts.flatMap (·.baseIds),
    numWires := numWires, wireDepth := d.2, muls := d.1, rows := parts.flatMap (·.rows),
    seals := parts.flatMap (·.seals) }

/-- **Composition**: the assembled tape holds at `w` exactly when every placed part's rows and seals do. -/
theorem evalR1csTape_assemble (parts : List Placed) (numWires : Nat) (w : Nat → Fp61) :
    evalR1csTape (assemble parts numWires) w = true ↔
      ∀ p ∈ parts, placedHolds p w = true := by
  simp only [evalR1csTape, assemble, placedHolds, Bool.and_eq_true, List.all_flatMap, List.all_eq_true]
  constructor
  · rintro ⟨hR, hS⟩ p hp; exact ⟨hR p hp, hS p hp⟩
  · intro h; exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩

end Dsig.DarkCoord
