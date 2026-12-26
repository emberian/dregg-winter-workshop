-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.OracleComp

/-!
# Flat continuations, the adversary's moves

Binary Jolt §10.4, Theorem 10.6. A transcript prefix assigns a query to at
most one round of one chunk or cut certificate. Fix any private randomness
used in the local round bound. Taking the union of all applicable round
events for the *same input* preserves that bound. The lazy random oracle
then charges across an adaptive query budget once, even with cached reads.
-/

namespace Dsig.Prelude.FlatContinuations

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.FinDist
open Dsig.Prelude.OracleComp

/-- Chunk and cut indices inhabit different domains, even at the same index. -/
inductive Session (n : Nat) where
  | chunk (index : Fin n)
  | certificate (cut : Fin (n - 1))
  deriving DecidableEq

/-- Session and round number, both fixed before sampling a challenge. -/
abbrev Move (n : Nat) := Session n × Nat

variable {n R : Nat} {Q α : Type}

/-- All interpretations of a query as a transcript prefix agree on its move.
Queries unrelated to any move may have an empty list of interpretations. -/
def Separated (route : Q → List (Move n)) : Prop :=
  ∀ x, ∀ i ∈ route x, ∀ j ∈ route x, i = j

/-- In particular a parser reading the domain, index and round from a
tagged transcript provides the required separation. -/
theorem separated_of_tag (tag : Q → Option (Move n)) (route : Q → List (Move n))
    (htag : ∀ x, ∀ m ∈ route x, tag x = some m) : Separated route := by
  intro x i hi j hj
  exact Option.some.inj ((htag x i hi).symm.trans (htag x j hj))

/-- Any round to which this input applies escapes on this challenge. -/
def queryEscape (route : Q → List (Move n)) (bad : Move n → Q → Fin R → Bool)
    (x : Q) (y : Fin R) : Bool :=
  (route x).any fun m => bad m x y

/-- On a routed input, the union is exactly the local predicate. -/
theorem queryEscape_eq (route : Q → List (Move n)) (bad : Move n → Q → Fin R → Bool)
    (hsep : Separated route) {x : Q} {m : Move n} (hm : m ∈ route x) :
    queryEscape route bad x = bad m x := by
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [queryEscape, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hbad⟩
    exact hsep x i hi m hm ▸ hbad
  · exact fun h => ⟨m, hm, h⟩

/-- At most `d` bad challenges per fresh query, for any number of chunks. -/
theorem queryEscape_count_le (route : Q → List (Move n)) (bad : Move n → Q → Fin R → Bool)
    (d : Nat) (hsep : Separated route)
    (hDeg : ∀ x m, m ∈ route x → countBadFin R (bad m x) ≤ d) (x : Q) :
    countBadFin R (queryEscape route bad x) ≤ d := by
  cases hx : route x with
  | nil => simp [countBadFin, countBad, queryEscape, hx]
  | cons m ms =>
    have hm : m ∈ route x := hx ▸ List.mem_cons_self
    rw [queryEscape_eq route bad hsep hm]
    exact hDeg x m hm

variable [DecidableEq Q]

/-- Exact escape probability in the final table of the adaptive lazy RO. -/
def queryCharge (hR : 0 < R) (route : Q → List (Move n))
    (bad : Move n → Q → Fin R → Bool) (q : Nat) (c : OracleComp (roSpec Q R) α) : QProb :=
  ⟨countBadFin (powCoins R q) (fun ω =>
    roRbrHit (queryEscape route bad) (lazyRoRun hR q c [] ω).1),
   powCoins R q, powCoins_pos hR q⟩

/-- The adversary's total round escape probability is at most `q * η`
for `η = d / R`. The computation can choose the session, round and rest
of each input after seeing all previous answers. -/
theorem queryCharge_le (hR : 0 < R) (route : Q → List (Move n))
    (bad : Move n → Q → Fin R → Bool) (d q : Nat) (hsep : Separated route)
    (hDeg : ∀ x m, m ∈ route x → countBadFin R (bad m x) ≤ d)
    {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q) :
    QProb.le (queryCharge hR route bad q c) (QProbAux.scaleNat q ⟨d, R, hR⟩) :=
  lazyRo_rbr_fs_count_le hR (queryEscape route bad) d q
    (queryEscape_count_le route bad d hsep hDeg) c hw hq

/-- With two chunks, ask chunk 0, then repeat on answer 1 or ask cut 0.
Of sixteen tapes, four escape immediately and two more at the certificate.
An accidental merger of the two domains would give only four. -/
theorem nonvacuous_adaptive_queryCharge :
    let chunk : Move 2 := (.chunk 0, 0)
    let cut : Move 2 := (.certificate 0, 0)
    let c : OracleComp (roSpec (Move 2) 4) Unit :=
      .query () chunk fun y => .query () (if y.val = 1 then chunk else cut) fun _ => .pure ()
    let route := fun m : Move 2 => [m]
    let bad := fun (_ _ : Move 2) (y : Fin 4) => y.val == 0
    let p := queryCharge (by decide : 0 < 4) route bad 2 c
    p.num = 6 ∧ p.den = 16 ∧ p.le ⟨2, 4, by decide⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  exact queryCharge_le (by decide : 0 < 4) (fun m : Move 2 => [m])
    (fun _ _ y => y.val == 0) 1 2 (separated_of_tag some _ (by simp))
    (fun _ _ _ => by decide) (b := ⟨fun _ => 2, 2⟩) _
    (.query _ _ _ (by decide) (by decide) fun _ =>
      .query _ _ _ (by decide) (by decide) fun _ => .pure _ _) (by decide)

end Dsig.Prelude.FlatContinuations

#assert_std_axioms
  Dsig.Prelude.FlatContinuations.separated_of_tag
  Dsig.Prelude.FlatContinuations.queryEscape_eq
  Dsig.Prelude.FlatContinuations.queryEscape_count_le
  Dsig.Prelude.FlatContinuations.queryCharge_le
  Dsig.Prelude.FlatContinuations.nonvacuous_adaptive_queryCharge
