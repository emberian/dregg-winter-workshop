-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.BinPcsQueryRange
import DsigProximityBridge.Query
import DsigProximityBridge.Accounting
import DsigProximityBridge.Tower

/-!
# The custody row in the spine's query model

The checker and member list in the conclusion are those of the binary opening.
The premises specify what a caller still needs from the authenticated fibers and
the folds of the members. The accepting example concerns the model checker.
-/

namespace DsigProximityBridge

open DsigProximity
open Dsig.BinField (bin192)
open Dsig.Spine (BinPcsMember CWYZ26_AffineBaseFoldSound)

-- Once the projection bin192.m has reduced, typeclass inference cannot
-- recover the whole ChallengeField from the element type alone.
noncomputable local instance : Field bin192.E := challengeField bin192
noncomputable local instance : Fintype bin192.E := challengeFintype bin192
local instance : CharP bin192.E 2 := challengeChar2 bin192

section Custody

open Dsig.Spine.BinPcsQueryGeneric
open Dsig.Spine.BinPcsVerify (Bytes twBases)

/-- What remains to relate custody's canopy proofs to one adaptive tree. The
tree must account for an individual authenticated fiber whose fold succeeds
against the strategy's final coefficients. Range and the pairing of each index
with an opening are already consequences of the verifier. -/
def CustodyFibers (a : ℕ → bin192.E) (T : HalvingTower bin192.E 16384 14)
    (word : Fin (pow2Mul 14 16384) → bin192.E) (root : Bytes) (pf : PathsProof bin192) : Prop :=
  let p := custodyRow26.shape
  ∀ finalOf : List (bin192.E × bin192.E) → List bin192.E,
    ∃ tr : AdaptiveProver bin192.E 16384 14, tr.committedWord = word ∧
      ∀ (rs : List (bin192.E × bin192.E)) (hr : rs.length = 14),
        (finalOf rs).length = 2 ^ p.finalVars + 1 →
        tr.finalCoeffs (coinsOf rs hr) = finalOf rs ∧
        ∀ (q : Fin p.numFibers) (op : QueryOpening bin192), op ∈ pf.queries →
          canopiesOk (.turboShake 32) p 5 root pf = true →
          queryPathsOk (.turboShake 32) p 5 pf.canopies q.val op = true →
          queryFoldsOk p (twBases p.d0 (p.wordVars + 1)) rs (finalOf rs) q.val op.base op.fibers = true →
          fiberPasses a p.finalVars 6 p.numFibers custodyRow26_numFibers_eq T tr (coinsOf rs hr) q

/-- The proximity clause of custody's `ListEvidence`, for all batching coins,
the selected row, and the canopy checker used by `CustodyOpening.Site.paths`.
The caller supplies the per-fiber correspondence and a bounded member list
covering the folds of the close polynomials. There is no collision disjunct. -/
theorem cwyz26_custody_row26_bin192
    (a : ℕ → bin192.E) (ha : ∀ t < custodyRow26.shape.finalVars, a t ≠ 0)
    (T : HalvingTower bin192.E 16384 14) (hc : T.Consistent)
    (word : Fin (pow2Mul 14 16384) → bin192.E)
    (root : Bytes) (pf : PathsProof bin192) (link : CustodyFibers a T word root pf)
    (ms : List (BinPcsMember bin192)) (bound : ms.length ≤ custodyRow26.shape.listBound)
    (cover : ∀ f ∈ closeFinals bin192 custodyRow26.shape a T word,
      ∀ rs : List (bin192.E × bin192.E), rs.length = 14 →
        ∃ m ∈ ms, m.trueFinal rs = f rs) :
    ∀ η α, CWYZ26_AffineBaseFoldSound bin192 custodyRow26.shape
      (baseFoldOfG (.turboShake 32) custodyRow26.shape 5 root pf η α)
      (ms.map BinPcsMember.trueFinal) False := by
  intro η α
  have hs : custodyRow26.shape.totalFolds = 14 := custodyRow26_shape_fields.2.2.2.2.2.2.2.1
  have hf : 16384 = 2 ^ (custodyRow26.shape.finalVars + custodyRow26.shape.logInvRate) := by
    rw [custodyRow26_shape_fields.2.2.2.1, custodyRow26_shape_fields.2.2.1]
    decide
  have stages : 0 < custodyRow26.shape.folds.length := by decide +kernel
  refine of_member_cover bin192 custodyRow26.shape _ _ ms
    (cwyz26_affineBaseFoldSound_of_tower bin192 custodyRow26.shape a custodyRow26_numFibers_eq
      T word _ custodyRow26_proximityAt_192 ha hs.symm hf hc ?_)
    bound (fun f h rs hr => cover f h rs (hr.trans hs))
  intro finalOf
  obtain ⟨tr, hw, pass⟩ := link finalOf
  refine ⟨tr, hw, ?_⟩
  intro rs hr qs hfin ok
  obtain ⟨htr, single⟩ := pass rs hr hfin
  refine ⟨htr, fun q hq => ?_⟩
  obtain ⟨hlt, hcan, op, hop, hpath, hfold⟩ := baseFoldOfG_checked_query stages ok hq
  exact ⟨hlt, single ⟨q, hlt⟩ op hop hcan hpath hfold⟩

end Custody

/-- The premises hold together over `bin192` at the selected row. The model checker for
the zero polynomial accepts on every well-sized fold draw and every in-range query list,
including all lists of 29 indices. -/
theorem custody_accepting_example :
    ∃ (T : HalvingTower bin192.E 16384 14) (tr : AdaptiveProver bin192.E 16384 14),
      T.Consistent ∧
      let p := custodyRow26.shape
      let a : ℕ → bin192.E := fun _ => 1
      let check := checkTree bin192 p a custodyRow26_numFibers_eq T tr
      CWYZ26_AffineBaseFoldSound bin192 p check (closeFinals bin192 p a T tr.committedWord) False ∧
      ∀ (rs : List (bin192.E × bin192.E)) (hr : rs.length = 14) (qs : List ℕ),
        (∀ q ∈ qs, q < p.numFibers) →
        let fin := tr.finalCoeffs (coinsOf rs hr)
        fin.length = 2 ^ p.finalVars + 1 ∧ check rs fin qs = true := by
  obtain ⟨T, hc⟩ := custody_tower_exists (K := bin192.E) (challengeFintype_card bin192)
  let p := custodyRow26.shape
  let a : ℕ → bin192.E := fun _ => 1
  have ha : ∀ t < p.finalVars, a t ≠ 0 := fun _ _ => one_ne_zero
  let tr := AdaptiveProver.honestProver a p.finalVars T 0
  have hs : p.totalFolds = 14 := custodyRow26_shape_fields.2.2.2.2.2.2.2.1
  have hf : 16384 = 2 ^ (p.finalVars + p.logInvRate) := by
    unfold p
    rw [custodyRow26_shape_fields.2.2.2.1, custodyRow26_shape_fields.2.2.1]
    decide
  refine ⟨T, tr, hc, ?_, ?_⟩
  · exact cwyz26_affineBaseFoldSound_of_tower bin192 p a custodyRow26_numFibers_eq
      T tr.committedWord _ custodyRow26_proximityAt_192 ha hs.symm hf hc
      (checkTree_backed bin192 p a custodyRow26_numFibers_eq T tr)
  · intro rs hr qs valid
    obtain ⟨hlen, _, _, pass⟩ := honestProver_passes a p.finalVars ha 14 T hc
      (P := 0) (by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _) (coinsOf rs hr)
    refine ⟨hlen, ?_⟩
    classical
    apply decide_eq_true
    exact ⟨hr, rfl, fun q hq => ⟨valid q hq, fun _ => pass _⟩⟩

#assert_std_axioms cwyz26_custody_row26_bin192 custody_accepting_example

end DsigProximityBridge
