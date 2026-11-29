import Dsig.Category.HypergraphOptic

/-! # `Dsig.Spine.Batch` — one opening for the claims of many coprocessors

The spine (`crates/dsig-spine`) commits one bit table `m` and lets any number of coprocessors
reduce their relations to multilinear claims `m~(z_i) = v_i`. One `BinPcs` opening proves all of
them: the claims are combined by powers of a challenge `η` drawn after every claim is fixed, and
the opening establishes the combined statement `Σ η^i m~(z_i) = Σ η^i v_i`.

* `batch_bad_challenges_le`: if the claimed values differ from the true ones, the combinations
  agree for at most `K - 1` of any distinct challenges, `K` the number of claims. The batching
  error is `(K - 1) / |S|`.
* `mle_lift`: a claim on a segment (an aligned sub-cube) is the claim on the table at the point
  extended by the segment's selector bits. This is `Layout::lift`.
* `spine_sound`: coprocessors each come with a contract "if my claims are true of `m`, my
  relation holds". If some relation fails, at most `K - 1` challenges make the opening's
  combined statement true, `K` the total number of claims.

The opening itself (that an accepted `BinPcs` proof establishes the combined statement about the
committed table) is not proved here. -/

namespace Dsig.Spine

open Dsig.Piop Dsig.Category CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-- `Σ_i η^i c_i`. -/
def rlc [CommRingOps R] (η : R) (cs : List R) : R := UniPoly.evalCoeffs cs η

/-- The claims of an opening: points with their claimed values. -/
abbrev Claim (R : Type) := List R × R

/-- A claim is true of the table `m`. -/
def Claim.Holds [CommRingOps R] (m : List Bool → R) (c : Claim R) : Prop := mle c.1 m = c.2

/-- What the batched opening establishes for the challenge `η`: the combination of the table's
true values at the claimed points is the combination of the claimed values. -/
def OpeningHolds [CommRingOps R] (m : List Bool → R) (claims : List (Claim R)) (η : R) : Prop :=
  rlc η (claims.map fun c => mle c.1 m) = rlc η (claims.map fun c => c.2)

instance [CommRingOps R] [DecidableEq R] (m : List Bool → R) (claims : List (Claim R)) (η : R) :
    Decidable (OpeningHolds m claims η) := by
  unfold OpeningHolds; infer_instance

section Lawful
variable [LawfulCommRing R]

/-- Coefficient lists of equal length whose difference is zero are equal. -/
theorem eq_of_subCoeffs_zero : ∀ (ps qs : List R), ps.length = qs.length →
    (∀ c ∈ UniPoly.subCoeffs ps qs, c = zero) → ps = qs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | p :: ps, q :: qs, h, hz => by
    have hlen : ps.length = qs.length := by simpa using h
    have h0 : sub p q = zero := hz _ (by simp [UniPoly.subCoeffs])
    have ht : ∀ c ∈ UniPoly.subCoeffs ps qs, c = zero := fun c hc =>
      hz c (by simp [UniPoly.subCoeffs, hc])
    rw [eq_of_sub_eq_zero h0, eq_of_subCoeffs_zero ps qs hlen ht]

/-- **Lifting.** The extension of the table at a point of a segment followed by the segment's
selector bits is the extension of the segment at that point. -/
theorem mle_lift (sel : List Bool) : ∀ (z : List R) (m : List Bool → R),
    mle (z ++ sel.map bit) m = mle z (fun bs => m (bs ++ sel))
  | [], m => by
    show mle (sel.map bit) m = m ([] ++ sel)
    exact mle_bits sel m
  | r :: z, m => by
    simp only [List.cons_append, mle]
    rw [mle_lift sel z (fun bs => m (false :: bs)), mle_lift sel z (fun bs => m (true :: bs))]

end Lawful

section Domain
variable [LawfulIntegralDomain R] [DecidableEq R]

/-- **Batching.** If the claimed values are not the true values, the two combinations by powers
of `η` agree for at most `K - 1` of any distinct challenges. -/
theorem batch_bad_challenges_le (claimed truth : List R) (hlen : claimed.length = truth.length)
    (hne : claimed ≠ truth) (S : List R) (hS : S.Nodup) :
    (S.filter fun η => decide (rlc η truth = rlc η claimed)).length ≤ claimed.length - 1 := by
  have hfilter : (S.filter fun η => decide (rlc η truth = rlc η claimed)) =
      S.filter fun η =>
        decide ((⟨UniPoly.subCoeffs truth claimed⟩ : UniPoly R).eval η = zero) :=
    List.filter_congr fun η _ => decide_eq_decide.mpr (by
      show _ ↔ UniPoly.evalCoeffs (UniPoly.subCoeffs truth claimed) η = zero
      rw [UniPoly.evalCoeffs_sub, LawfulIntegralDomain.sub_eq_zero_iff]
      rfl)
  rw [hfilter]
  have hpos : 0 < claimed.length := by
    cases claimed with
    | cons _ _ => simp
    | nil =>
      cases truth with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  apply schwartzZippel_roots_le_deg (claimed.length - 1) _ S hS
  · have h := UniPoly.subCoeffs_length_le truth claimed
    show (UniPoly.subCoeffs truth claimed).length ≤ claimed.length - 1 + 1
    omega
  · cases hb : (UniPoly.subCoeffs truth claimed).all (fun c => decide (c = zero)) with
    | false => exact exists_ne_zero_of_all_false _ hb
    | true =>
      exfalso
      apply hne
      exact (eq_of_subCoeffs_zero truth claimed hlen.symm
        (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))).symm

/-- A coprocessor, as the spine sees it: the claims its verifier returned and the relation it
is for. -/
structure Coprocessor (R : Type) where
  claims : List (Claim R)
  relation : Prop

/-- Every claim of every coprocessor, in the order the opening receives them. -/
def allClaims (cops : List (Coprocessor R)) : List (Claim R) := cops.flatMap (·.claims)

/-- **Soundness of the spine.** Each coprocessor's relation follows from its own claims being
true of the committed table. If some relation fails, the opening's combined statement holds for
at most `K - 1` of any distinct challenges `η`, `K` the total number of claims. -/
theorem spine_sound (m : List Bool → R) (cops : List (Coprocessor R))
    (contract : ∀ c ∈ cops, (∀ cl ∈ c.claims, cl.Holds m) → c.relation)
    (failed : ∃ c ∈ cops, ¬ c.relation) (S : List R) (hS : S.Nodup) :
    (S.filter fun η => decide (OpeningHolds m (allClaims cops) η)).length ≤
      (allClaims cops).length - 1 := by
  have hne : (allClaims cops).map (fun c => c.2) ≠ (allClaims cops).map (fun c => mle c.1 m) := by
    intro heq
    obtain ⟨c, hc, hrel⟩ := failed
    apply hrel
    apply contract c hc
    intro cl hcl
    have hmem : cl ∈ allClaims cops := List.mem_flatMap.mpr ⟨c, hc, hcl⟩
    have := List.map_inj_left.mp heq cl hmem
    exact this.symm
  have h := batch_bad_challenges_le ((allClaims cops).map fun c => c.2)
    ((allClaims cops).map fun c => mle c.1 m) (by simp) hne S hS
  simpa [OpeningHolds] using h

end Domain

/-! ## Teeth

Over `Int`, with two claims. -/

/-- A verifier that adds the claims without a challenge (the combination at `η = 1`) accepts
the false claims `(1, 0)` for the true values `(0, 1)`. -/
theorem tooth_unweighted_sum_accepts_false_claims :
    ([1, 0] : List Int) ≠ [0, 1] ∧ rlc (1 : Int) [0, 1] = rlc 1 [1, 0] := by decide

/-- The same false claims are rejected at `η = 2`. -/
theorem tooth_false_claims_rejected : rlc (2 : Int) [0, 1] ≠ rlc 2 [1, 0] := by decide

/-- The bound `K - 1` is attained: for the true values `(2, -1)` the false claims `(0, 0)`
pass at the one challenge `η = 2`. -/
theorem tooth_bound_attained :
    ([0, 0] : List Int) ≠ [2, -1] ∧ rlc (2 : Int) [2, -1] = rlc 2 [0, 0] ∧
      (([0, 1, 2, 3] : List Int).filter fun η => decide (rlc η [2, -1] = rlc η [0, 0])).length = 1 := by
  decide

/-- The selector bits of `mle_lift` choose the segment: the table that is `1` at index `0` of the
segment `sel = [true]` and `0` elsewhere has extension `1` at the point `0` lifted with that
selector and `0` at the same point lifted with the selector `[false]`. A verifier that lifts
with the wrong selector therefore checks a claim about another segment. -/
theorem tooth_wrong_selector_reads_another_segment :
    let m : List Bool → Int := fun bs => if bs = [false, true] then 1 else 0
    mle ([0] ++ [true].map bit) m = 1 ∧ mle ([0] ++ [false].map bit) m = 0 := by decide

end Dsig.Spine
