import PanZk.Zkvm.FpLeafSources
import Dsig.Spine.CarriedMatrixClaim
import Dsig.Tactics.StdAxioms

/-! A parser and source decider for the registered ragged word companion.
The existing q22 book does not call this decider. The descriptor and call
are the missing integration boundary; success of this parser is never a
premise of the theorems below. -/

namespace PanZk.Zkvm.FpRaggedSourceBook

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open PanZk.Zkvm.FpLeafSources
open Dsig.Spine.CarriedMatrixClaim
set_option autoImplicit false

abbrev E := BinExt320

/-- One active region's registered dimensions and exact folded-source
positions. The receiver must select these from its program and group order. -/
structure Region where
  rowVars : Nat
  segmentVars : Nat
  wiringGroup : Nat
  constantsGroup : Nat
  wiringSource : Nat
  constantsSource : Nat

/-- One leaf's ragged run descriptor. All offsets are absolute absorbed-word
or squeeze ordinals in the parent recorder. -/
structure Run where
  runOff : Nat
  crossOff : Nat
  sealSqueeze : Nat
  regionCount : Nat
  outerRounds : Nat
  outerSqueeze : Nat
  gammaSqueeze : Nat
  innerSqueeze : Nat
  innerRounds : Nat
  productCount : Nat
  crossCount : Nat

namespace Run

def outerEnd (r : Run) (i : Nat) : Nat := r.runOff + 2 + 15*(i+1)
def gammaEnd (r : Run) : Nat := r.runOff + 2 + 15*r.outerRounds + 15*r.regionCount
def innerEnd (r : Run) (i : Nat) : Nat := r.gammaEnd + 10*(i+1)
def crossStart (r : Run) : Nat :=
  r.gammaEnd + 10*r.innerRounds + 5*r.regionCount + 5*r.productCount

/-- Checks every outer and inner squeeze boundary, including the gamma
boundary after the three finals of every region, plus the product/cross seam.
These equations mirror `ragged_points`' 3-element outer rounds, 3-element
finals, the 2-element rounds of the one inner sum-check of all regions, and
then one segment value a region with no draw between them. -/
def scheduleOk (r : Run) (absorbed endAt : Nat → Nat) : Bool :=
  decide (absorbed r.runOff = 1) &&
  decide (absorbed (r.runOff+1) = r.regionCount) &&
  decide (0 < r.outerSqueeze) &&
  decide (endAt (r.outerSqueeze-1) = r.runOff+2) &&
  decide (r.gammaSqueeze = r.outerSqueeze+r.outerRounds) &&
  decide (r.innerSqueeze = r.gammaSqueeze+1) &&
  decide (r.sealSqueeze = r.innerSqueeze+r.innerRounds) &&
  (List.range r.outerRounds).all (fun i => decide (endAt (r.outerSqueeze+i) = r.outerEnd i)) &&
  decide (endAt r.gammaSqueeze = r.gammaEnd) &&
  (List.range r.innerRounds).all (fun i => decide (endAt (r.innerSqueeze+i) = r.innerEnd i)) &&
  decide (r.crossOff = r.crossStart) &&
  decide (endAt r.sealSqueeze = r.crossOff + 5*r.crossCount)

end Run

/-- Derive the row, segment and gamma from receiver-selected squeeze
positions. The region's segment point is the prefix of its `segmentVars` draws
of the one inner point. A malformed schedule yields `none`; no host parser verdict is
fed to this function. -/
def parse (r : Run) (reg : Region) (absorbed endAt : Nat → Nat)
    (squeeze : Nat → E) : Option (List E × List E × E) :=
  if r.scheduleOk absorbed endAt &&
      decide (6 + reg.rowVars ≤ r.outerRounds) &&
      decide (reg.segmentVars ≤ r.innerRounds) then
    some (
      (List.range (6 + reg.rowVars)).map fun i => squeeze (r.outerSqueeze+i),
      (List.range reg.segmentVars).map fun i => squeeze (r.innerSqueeze+i),
      squeeze r.gammaSqueeze)
  else none

/-- Exactly the native `side_selectors` branch, including the γ=1 pole
fallback and its three ordered Boolean queries. -/
def selectorAt (gamma : E) (j : Nat) : Option (E × E) :=
  if gamma = 1 then
    match j with
    | 0 => some (0, 0)
    | 1 => some (1, 0)
    | 2 => some (0, 1)
    | _ => none
  else if j = 0 then
    let x := gamma * LawfulField.inv (1 + gamma)
    some (x, x*x)
  else none

/-- The book compares the source point at its exact group/ordinal. It
deliberately carries the claimed value unchanged into the public fold; the
final receiver decides the registered oracle on the folded output. -/
def bindSource (r : Run) (reg : Region) (absorbed endAt : Nat → Nat)
    (squeeze : Nat → E) (selector : E × E) (selectorOrdinal : Nat)
    (sourceAt : Nat → Nat → List E × E) : Bool :=
  match parse r reg absorbed endAt squeeze with
  | none => false
  | some (row, rho, gamma) =>
    let w := rho ++ row ++ [selector.1, selector.2]
    let c := row ++ [selector.1, selector.2]
    decide (selectorAt gamma selectorOrdinal = some selector) &&
    decide ((sourceAt reg.wiringGroup (reg.wiringSource+selectorOrdinal)).1 = w) &&
    decide ((sourceAt reg.constantsGroup (reg.constantsSource+selectorOrdinal)).1 = c)

/-- Accepted source comparison supplies exact receiver-derived points and
the native selector branch. It assumes neither parser success nor a host
source-point verdict. Values stay deferred to the receiver's matrix fold. -/
theorem bindSource_sound (r : Run) (reg : Region) (absorbed endAt : Nat → Nat)
    (squeeze : Nat → E) (selector : E × E) (j : Nat)
    (sourceAt : Nat → Nat → List E × E)
    (h : bindSource r reg absorbed endAt squeeze selector j sourceAt = true) :
    ∃ row rho gamma,
      parse r reg absorbed endAt squeeze = some (row, rho, gamma) ∧
      selectorAt gamma j = some selector ∧
      (sourceAt reg.wiringGroup (reg.wiringSource+j)).1 =
        rho ++ row ++ [selector.1, selector.2] ∧
      (sourceAt reg.constantsGroup (reg.constantsSource+j)).1 =
        row ++ [selector.1, selector.2] := by
  unfold bindSource at h
  cases hp : parse r reg absorbed endAt squeeze with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨row, rho, gamma⟩
    simp [hp, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨row, rho, gamma, rfl, h.1.1, ?_, ?_⟩
    · simpa only [List.append_assoc] using h.1.2
    · exact h.2

/-- The parser's successful result exposes the schedule, the exact sampled
row/segment/gamma values, and that the region's point has all its coordinates
among the batch's rounds. -/
theorem parse_sound (r : Run) (reg : Region) (absorbed endAt : Nat → Nat)
    (squeeze : Nat → E) (row rho : List E) (gamma : E)
    (h : parse r reg absorbed endAt squeeze = some (row, rho, gamma)) :
    r.scheduleOk absorbed endAt = true ∧
    6 + reg.rowVars ≤ r.outerRounds ∧ reg.segmentVars ≤ r.innerRounds ∧
    row = (List.range (6+reg.rowVars)).map (fun i => squeeze (r.outerSqueeze+i)) ∧
    rho = (List.range reg.segmentVars).map (fun i => squeeze (r.innerSqueeze+i)) ∧
    gamma = squeeze r.gammaSqueeze := by
  unfold parse at h
  split at h
  · rename_i hok
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hrow, hrho, hgamma⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2, hrow.symm, hrho.symm, hgamma.symm⟩
  · cases h

/-- **One inner point.** Of two regions of one run, the segment point of the one
with fewer segment variables is the prefix of the other's. -/
theorem parse_prefix (r : Run) (reg reg' : Region) (absorbed endAt : Nat → Nat)
    (squeeze : Nat → E) (row rho row' rho' : List E) (gamma gamma' : E)
    (h : parse r reg absorbed endAt squeeze = some (row, rho, gamma))
    (h' : parse r reg' absorbed endAt squeeze = some (row', rho', gamma'))
    (le : reg.segmentVars ≤ reg'.segmentVars) : rho = rho'.take reg.segmentVars := by
  obtain ⟨_, _, _, _, rfl, _⟩ := parse_sound r reg absorbed endAt squeeze row rho gamma h
  obtain ⟨_, _, _, _, rfl, _⟩ := parse_sound r reg' absorbed endAt squeeze row' rho' gamma' h'
  rw [← List.map_take, List.take_range, Nat.min_eq_left le]

/-- Once the public fold's good event has established the carried source
claims, their deferred values are evaluations of the registered matrices at
the book-bound points. The fold good event is the probabilistic conclusion
of `fold_public_matrix_claims_exact_sound`, not a host child verdict. -/
theorem bound_values_on_fold_good_event
    (r : Run) (reg : Region) (absorbed endAt : Nat → Nat)
    (squeeze : Nat → E) (selector : E × E) (j : Nat)
    (sourceAt : Nat → Nat → List E × E)
    (wiring constants : List Bool → E)
    (hbind : bindSource r reg absorbed endAt squeeze selector j sourceAt = true)
    (hw : PublicMatrixClaim.Holds wiring
      (sourceAt reg.wiringGroup (reg.wiringSource+j)))
    (hc : PublicMatrixClaim.Holds constants
      (sourceAt reg.constantsGroup (reg.constantsSource+j))) :
    ∃ row rho gamma,
      parse r reg absorbed endAt squeeze = some (row, rho, gamma) ∧
      Dsig.Category.mle (rho ++ row ++ [selector.1, selector.2]) wiring =
        (sourceAt reg.wiringGroup (reg.wiringSource+j)).2 ∧
      Dsig.Category.mle (row ++ [selector.1, selector.2]) constants =
        (sourceAt reg.constantsGroup (reg.constantsSource+j)).2 := by
  obtain ⟨row, rho, gamma, hp, _, hwp, hcp⟩ :=
    bindSource_sound r reg absorbed endAt squeeze selector j sourceAt hbind
  refine ⟨row, rho, gamma, hp, ?_, ?_⟩
  · simpa [PublicMatrixClaim.Holds, hwp] using hw
  · simpa [PublicMatrixClaim.Holds, hcp] using hc

#assert_std_axioms bindSource_sound
#assert_std_axioms parse_sound
#assert_std_axioms parse_prefix
#assert_std_axioms bound_values_on_fold_good_event

end PanZk.Zkvm.FpRaggedSourceBook
