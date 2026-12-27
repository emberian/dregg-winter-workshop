-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.PqMultiKeyFmd

/-!
# Checking posted flags and composing the mirror games

A sender check compares every transmitted word against the authenticated
inputs. Isolation assumes quantitative decision Ring-LWE at each hybrid.
The remaining probability lemmas give sufficient finite sampling conditions.
The caller supplies the couplings, including their exceptional tape counts.
No computational hardness bound or coupling for a particular KDF is claimed.
-/

namespace Dsig.Crypto.PqMultiKeyFmd

open Dsig.Prelude.CountingGame Dsig.Prelude.ProbabilisticRelationalHoare
set_option autoImplicit false
variable {n M T : Nat} (suite : Suite n M)

def checkPosted (pk : FmdPublicKey n M) (payment seed : Seed) (posted : Tag n M) : Bool :=
  let sent := suite.send pk payment seed
  decide ((∀ i, posted.u i = sent.u i) ∧ (∀ j, posted.v j = sent.v j))

theorem checkPosted_iff (pk : FmdPublicKey n M) (payment seed : Seed) (posted : Tag n M) :
    checkPosted suite pk payment seed posted = true ↔ SenderChecked suite pk payment seed posted := by
  simp only [checkPosted, decide_eq_true_eq, SenderChecked]
  constructor
  · rintro ⟨u, v⟩
    change Tag.mk posted.u posted.v = _
    rw [funext u, funext v]
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The sender's flag passes. Changing just one mirror's word fails even
if the entire shared header is left untouched. -/
#tooth changed_mirror_word_refused :
    ∀ (pk : FmdPublicKey n M) (payment seed : Seed) (j : Fin M),
    let sent := suite.send pk payment seed
    let altered : Tag n M := {sent with v := fun i => if i = j then sent.v i + 1 else sent.v i}
    checkPosted suite pk payment seed sent = true ∧ checkPosted suite pk payment seed altered = false := by
  intro pk payment seed j sent altered
  refine ⟨(checkPosted_iff ..).mpr rfl, Bool.eq_false_iff.mpr ?_⟩
  intro ok
  have h : altered.v j = sent.v j := congrArg (fun t : Tag n M => t.v j)
    ((checkPosted_iff ..).mp ok)
  simp [altered] at h
  omega

variable (tapes : Dist T (Draw n M)) (g : Fin M → Nat)
  (J : Fin M → Bool) (m : Fin M) (D : View n M → Bool)

/-- Couple the master expansion before building either public key or flag.
The two experiments may use different draw indices. -/
theorem prfExpand_of_draws {loss : Nat}
    (coupled : PrhlTriple T tapes tapes
      (fun d e => derived suite g d = e.independent ∧ d.payment = e.payment ∧ d.sender = e.sender)
      loss) : PrfExpand suite tapes g J D loss := by
  apply prhl_triple_distinguisher_bound coupled
    (fun d => D (observe suite J (derived suite g d)
      (wireKey (publicKey suite.matrix (derived suite g d))) d.payment d.sender))
    (fun e => D (observe suite J e.independent
      (wireKey (publicKey suite.matrix e.independent)) e.payment e.sender))
  rintro d e ⟨keys, pay, send⟩
  rw [keys, pay, send]

/-- Replace the indicated rows, from right to left. The experiment supplies
one fresh draw per mirror. Only the fresh key and error fields are used.
All challenge distributions and auxiliary information are part of the
hypotheses below, including any correlations between these draws. -/
def replaceRows (fresh : Fin M → Draw n M → Draw n M) :
    List (Fin M) → Draw n M → Master n M
  | [], d => d.independent
  | i :: rest, d => replaceKey (replaceRows fresh rest d) i (fresh i d)

/-- A uniform challenge at the changed row erases the difference pointwise,
even when each mirror has its own replacement coins. -/
theorem uniformRow_replaceRows (fresh : Fin M → Draw n M → Draw n M)
    (rest : List (Fin M)) (hidden : J m = false) :
    uniformRow suite tapes J m (replaceRows fresh (m :: rest)) =
      uniformRow suite tapes J m (replaceRows fresh rest) := by
  funext t
  simp only [uniformRow, replaceRows, withRow_replaceKey]
  apply observe_keys
  intro j hj
  have h : j ≠ m := by
    intro eq
    rw [eq, hidden] at hj
    contradiction
  simp only [replaceKey, h, ↓reduceIte]

/-- From the real derived directory to the independent directory with all
listed hidden rows refreshed. Charge expansion once, then exactly the two
decision advantages at each actual adjacent pair of hybrids. All losses
count accepting tapes out of T. The budget must beat the trivial bound.
No pairing of public keys or assumption of independence between tests. -/
theorem coalition_rows_isolation (fresh : Fin M → Draw n M → Draw n M)
    (a b : Fin M → Nat) (ms : List (Fin M)) {p : Nat}
    (expand : ExpandPseudorandom suite tapes g (viewTest suite J D) p)
    (hidden : ∀ i ∈ ms, J i = false)
    (rows : ∀ (pre : List (Fin M)) i rest, ms = pre ++ i :: rest →
      DecisionRingLwe suite tapes J i D (replaceRows fresh rest) (a i) ∧
      DecisionRingLwe suite tapes J i D (replaceRows fresh (i :: rest)) (b i))
    (budget : p + (ms.map fun i => a i + b i).sum < T) :
    natAbsDiff ((transcript suite tapes J (derived suite g)).mass D)
      ((transcript suite tapes J (replaceRows fresh ms)).mass D) ≤
      p + (ms.map fun i => a i + b i).sum := by
  induction ms with
  | nil =>
    simpa only [List.map_nil, List.sum_nil, Nat.add_zero, show replaceRows fresh [] =
      Draw.independent from funext (fun _ => rfl)] using
      (show natAbsDiff _ _ ≤ p from prfExpand_of_expand suite tapes g J D expand)
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons] at budget ⊢
    have hi := hidden i (by simp)
    obtain ⟨left, right⟩ := rows [] i rest rfl
    have l := left hi
    have r := right hi
    rw [uniformRow_replaceRows suite tapes J i fresh rest hi] at r
    have prior := ih (fun j hj => hidden j (by simp [hj]))
      (fun pre j tail eq => rows (i :: pre) j tail (by rw [eq]; rfl)) (by omega)
    unfold natAbsDiff at l r prior ⊢
    omega

/-- A joint pairing with a uniform 32-bit word bounds every event on the
foreign residual. The count is on the product space, including all q words. -/
theorem ringLweResidual_of_pairing {loss : Nat}
    (pairing : PrhlCoupling T (2^32) (foreignResidual suite tapes g m)
      (fun i => (i.val : Int)) Eq loss) (event : Int → Bool) :
    RingLweResidual suite tapes g m event loss :=
  prhl_coupling_distinguisher_bound pairing event event (fun _ _ h => congrArg event h)

/-- Reindexing the product by an injection preserves the first marginal. -/
private theorem first_mass (r : Dist T Int) (event : Int → Bool) (len : Nat)
    (π : Fin (T * len) → Fin (T * len)) (inj : Function.Injective π) :
    (qsum (T * len) fun u => if event (r (finProdSplit (π u)).1) then 1 else 0) =
      len * r.mass event := by
  rw [qsum_perm (T * len) (fun u => if event (r (finProdSplit u).1) then 1 else 0) π inj]
  rw [qsum_mul_prod]
  simp only [finProdSplit_join, qsum_const]
  rw [qsum_mul_left]
  rfl

/-- Enumerate every allowed dither offset once at each draw. A permutation of the expanded
tape space under which the sum of the sender's dither and mirror m's noise is that draw's
noise plus the enumerated offset suffices for `DitherUniform`, for all events at once. -/
theorem ditherUniform_of_offsets
    (π : Fin (T * (width (2^32) (g m) - 2 * (8 * n))) →
      Fin (T * (width (2^32) (g m) - 2 * (8 * n))))
    (inj : Function.Injective π)
    (sample : ∀ i j,
      (honestCoins suite tapes g (finProdSplit (π (finProdJoin i j))).1).dither m +
          honestNoise suite tapes g m (finProdSplit (π (finProdJoin i j))).1 =
        ((8 * n + j.val : Nat) : Int) + honestNoise suite tapes g m i)
    (event : Int → Bool) : DitherUniform suite tapes g m event := by
  let len := width (2^32) (g m) - 2 * (8 * n)
  let sum : Dist T Int := fun i => (honestCoins suite tapes g i).dither m + honestNoise suite tapes g m i
  show len * sum.mass event =
    qsum T fun i => qsum len fun o =>
      if event (((8 * n + o.val : Nat) : Int) + honestNoise suite tapes g m i) then 1 else 0
  rw [← first_mass sum event len π inj, qsum_mul_prod]
  apply qsum_congr
  intro i
  apply qsum_congr
  intro j
  show (if event ((honestCoins suite tapes g (finProdSplit (π (finProdJoin i j))).1).dither m +
      honestNoise suite tapes g m (finProdSplit (π (finProdJoin i j))).1) then 1 else 0) = _
  rw [sample]

#assert_std_axioms checkPosted_iff changed_mirror_word_refused prfExpand_of_draws
  uniformRow_replaceRows coalition_rows_isolation ringLweResidual_of_pairing ditherUniform_of_offsets

end Dsig.Crypto.PqMultiKeyFmd
