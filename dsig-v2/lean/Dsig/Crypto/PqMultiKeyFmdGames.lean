-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.PqMultiKeyFmd

/-!
# Checking posted flags and lifting finite couplings to the mirror games

A sender check compares every transmitted word against the authenticated
inputs. The probability lemmas give sufficient finite sampling conditions.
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

/-- Pair the challenge rows before constructing the observer's flag.
No agreement on the missing secret key is required. -/
theorem decisionRingLwe_of_draws (master : Draw n M → Master n M) {loss : Nat}
    (coupled : PrhlTriple T tapes tapes (fun d e =>
      let pk := publicKey suite.matrix e.independent
      let challenge := { pk with t := fun j => if j = m then e.uniformShare else pk.t j }
      wireKey (publicKey suite.matrix (master d)) = wireKey challenge ∧
      (∀ j, j ≠ m → (master d).dk j = e.independent.dk j) ∧
      d.payment = e.payment ∧ d.sender = e.sender) loss) :
    DecisionRingLwe suite tapes J m D master loss := by
  intro hidden
  apply prhl_triple_distinguisher_bound coupled
    (fun d => D (observe suite J (master d)
      (wireKey (publicKey suite.matrix (master d))) d.payment d.sender))
    (fun e =>
      let pk := publicKey suite.matrix e.independent
      let challenge := { pk with t := fun j => if j = m then e.uniformShare else pk.t j }
      D (observe suite J e.independent (wireKey challenge) e.payment e.sender))
  rintro d e ⟨rows, secret, pay, send⟩
  have eq : (fun j => if J j then some ((master d).dk j) else none) =
      (fun j => if J j then some (e.independent.dk j) else none) := by
    funext j
    by_cases hm : j = m
    · simp [hm, hidden]
    · simp [secret j hm]
  simp only [observe, rows, eq, pay, send]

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

/-- For a bounded signed noise value at each draw, enumerate every allowed
dither offset once. A permutation of the expanded tape space linking this
sampler to the actual residual suffices simultaneously for all events. -/
theorem guardedDither_of_offsets
    (fits : 2 * (8 * n) < width (2^32) (g m)) (noiseAt : Fin T → Int)
    (bound : ∀ i, (noiseAt i).natAbs ≤ 8 * n)
    (π : Fin (T * (width (2^32) (g m) - 2 * (8 * n))) →
      Fin (T * (width (2^32) (g m) - 2 * (8 * n))))
    (inj : Function.Injective π)
    (sample : ∀ i j, ownResidual suite tapes g m (finProdSplit (π (finProdJoin i j))).1 =
      ((8 * n : Nat) : Int) + noiseAt i + j.val)
    (event : Int → Bool) : GuardedDither suite tapes g m event := by
  let len := width (2^32) (g m) - 2 * (8 * n)
  let shift := fun i => (((8 * n : Nat) : Int) + noiseAt i).toNat
  refine ⟨fits, shift, fun i => ?_, ?_⟩
  · have := bound i
    unfold shift
    omega
  · rw [← first_mass (ownResidual suite tapes g m) event len π inj, qsum_mul_prod]
    apply qsum_congr
    intro i
    change _ = qsum len (fun j => if event ((shift i + j.val : Nat) : Int) then 1 else 0)
    apply qsum_congr
    intro j
    rw [sample]
    have eq : ((8 * n : Nat) : Int) + noiseAt i + j.val = ((shift i + j.val : Nat) : Int) := by
      have := bound i
      unfold shift
      omega
    rw [eq]

#assert_std_axioms checkPosted_iff changed_mirror_word_refused prfExpand_of_draws
  decisionRingLwe_of_draws ringLweResidual_of_pairing guardedDither_of_offsets

end Dsig.Crypto.PqMultiKeyFmd
