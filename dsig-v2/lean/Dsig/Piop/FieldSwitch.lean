import Dsig.Spine.HonestRounds
import Dsig.Piop.TwistClosedForms
import Dsig.Piop.TwistChar2
import Dsig.Piop.TwistOneBit
import Dsig.Tactics
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.FieldSwitch` — moving a multilinear claim from one point to a freshly drawn one

A GKR run over a field `K` ends with claims `T~(z) = v` on committed tables `T`, at points
`z ∈ K^n`; the opening proves claims at points drawn from another field `E`. The switch is one
sum-check over `x ∈ {0,1}^n` of `eq(z, x) · T(x)` (degree 2 in each variable), whose challenges
`r` the verifier draws from `E`, run in a ring `R` holding both (for `K = GF(2^192)` and
`E = GF(2^320)`: `A = E[Z]/(Z^3 + Z + 1) = GF(2^960)`, `Dsig.BinField.SwitchField`). At the end
the verifier holds `value = eq(z, r) · t`: it computes `eq(z, r)` itself (in characteristic 2,
`Π_i (1 + z_i + r_i)`, `eqPointsRs`) and `t = T~(r)` is the opening's claim at `r`.

Everything here is over any `LawfulIntegralDomain R` (any `LawfulCommRing` for completeness),
any `n`, table, points and prover strategy; challenges come from any duplicate-free list `S`.

1. `switch_complete`: the honest round polynomials (`switchPoly`, the degree-2 rounds of
   `Dsig.Spine.HonestRounds` on the tables `eqTab z` and `v`) pass every check and the run ends
   at `eq(z, r) · v~(r)`.
2. `switch_sound`: from a claim `≠ v~(z)`, against any prover strategy, the run ends at
   `eq(z, r) · v~(r)` on at most `2 n |S|^(n-1)` of the `r ∈ S^n`: error `2 n / |S|`, `2` per round.
   It is `Dsig.Piop.Twist.sumcheck_sound` through `HonestRounds.honest_sumcheck_sound`, with the
   summand identified by `sum_eq_mul_eq_mle` (`Σ_x eq(z, x) v(x) = v~(z)`) and the final value
   by `mle_eqTab` (`eqTab z`'s extension is `eqPoints z`).
3. Batching the two boundary claims (`v0~(z0) = c0`, `v1~(z1) = c1`): with a drawn `α`, one
   sum-check of `c0 + α c1` over the stacked table `stack n v0 v1` (`v0` on `[0, 2^n)`, `v1` on
   `[2^n, 2^(n+1))`, the stacking bit the last variable) against the weight table
   `batchWeight z0 z1 α`, whose extension the verifier computes (`batchEq`,
   `(1 - r_n) eq(z0, r) + r_n α eq(z1, r)`). `batch_complete` and `batch_sound`: if either claim
   is false, the accepting fraction of `(α, r) ∈ S^(n+2)` is at most `(2 (n + 1) + 1) / |S|`
   (`1` for `α`, a nonzero polynomial of degree 1 in it; `2` per round of `n + 1`).

The switch's counted numerator, as a term over `|E| = 2^320`, is `switchErrorNumerator`.
-/

namespace Dsig.Piop.FieldSwitch

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Spine.HonestRounds CommRingOps LawfulCommRing

/-- The switch's error numerator over the challenge set: `2` for each of the `n + 1` rounds of
the batched sum-check and `1` for the batching coefficient. -/
def switchErrorNumerator (n : Nat) : Nat := 2 * (n + 1) + 1

section Lawful

variable {R : Type} [LawfulCommRing R]

/-- In characteristic 2 the verifier's `Π_i (1 + z_i + r_i)` is `eq(z, r)`. -/
theorem switch_final_char2 (h2 : Char2 R) (z rs : List R) (t : R) :
    mul (eqPointsRs z rs) t = mul (eqPoints z rs) t := by
  rw [eqPointsRs_eq h2]

/-! ## Stacking two tables -/

/-- `v0` on `[0, 2^n)` and `v1` on `[2^n, 2^(n+1))`: the stacking bit is variable `n`. -/
def stack (n : Nat) (v0 v1 : Nat → R) : Nat → R :=
  fun i => if i < 2 ^ n then v0 i else v1 (i - 2 ^ n)

/-- The batched weight table: `eq(z0, ·)` on the first block, `α eq(z1, ·)` on the second. -/
def batchWeight (z0 z1 : List R) (α : R) : Nat → R :=
  stack z0.length (eqTab z0) (fun i => mul α (eqTab z1 i))

/-- The verifier's closed form of `batchWeight`'s extension at `r` (`n + 1` coordinates, the
last the stacking variable): `(1 - r_n) eq(z0, r) + r_n α eq(z1, r)`. -/
def batchEq (z0 z1 : List R) (α : R) (rs : List R) : R :=
  add (mul (sub one (rs.getD z0.length zero)) (eqPoints z0 rs))
    (mul (rs.getD z0.length zero) (mul α (eqPoints z1 rs)))

theorem mle_congr (v w : Nat → R) (xs : List R) (h : ∀ i, i < 2 ^ xs.length → v i = w i) :
    mle v xs = mle w xs := by
  rw [← sum_eq_mul_eq_mle, ← sum_eq_mul_eq_mle]
  exact sumTo_congr _ (fun i hi => by rw [h i hi])

/-- The stacked table's extension at `xs ++ [rb]` interpolates the two tables' in `rb`. -/
theorem mle_stack (v0 v1 : Nat → R) (xs : List R) (rb : R) :
    mle (stack xs.length v0 v1) (xs ++ [rb])
      = add (mle v0 xs) (mul rb (sub (mle v1 xs) (mle v0 xs))) := by
  rw [mle_append]
  have h0 : mle (fun lo => stack xs.length v0 v1 (lo + 2 ^ xs.length * 0)) xs = mle v0 xs :=
    mle_congr _ _ _ (fun i hi => by
      show (if i + 2 ^ xs.length * 0 < 2 ^ xs.length then _ else _) = _
      rw [Nat.mul_zero, Nat.add_zero, ite_eq_left hi])
  have h1 : mle (fun lo => stack xs.length v0 v1 (lo + 2 ^ xs.length * 1)) xs = mle v1 xs :=
    mle_congr _ _ _ (fun i _ => by
      show (if i + 2 ^ xs.length * 1 < 2 ^ xs.length then _ else _) = _
      rw [Nat.mul_one, ite_eq_right (by omega), Nat.add_sub_cancel])
  show add (mle (fun lo => stack xs.length v0 v1 (lo + 2 ^ xs.length * 0)) xs)
      (mul rb (sub (mle (fun lo => stack xs.length v0 v1 (lo + 2 ^ xs.length * 1)) xs)
        (mle (fun lo => stack xs.length v0 v1 (lo + 2 ^ xs.length * 0)) xs))) = _
  rw [h0, h1]

theorem eqPoints_append_right : ∀ (as bs cs : List R), as.length = bs.length →
    eqPoints as (bs ++ cs) = eqPoints as bs
  | [], [], _, _ => by cases ‹List R› <;> rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, cs, h => by
    show mul (eqBit a b) (eqPoints as (bs ++ cs)) = mul (eqBit a b) (eqPoints as bs)
    rw [eqPoints_append_right as bs cs (by simpa using h)]

/-- **The verifier's `batchEq` is the weight table's extension.** -/
theorem mle_batchWeight (z0 z1 : List R) (hz : z1.length = z0.length) (α : R) (rs : List R)
    (hrs : rs.length = z0.length + 1) :
    mle (batchWeight z0 z1 α) rs = batchEq z0 z1 α rs := by
  rcases List.eq_nil_or_concat rs with h | ⟨xs, rb, rfl⟩
  · subst h; simp at hrs
  rw [List.concat_eq_append] at hrs ⊢
  have hx : xs.length = z0.length := by simpa using hrs
  unfold batchWeight batchEq
  rw [← hx, mle_stack, mle_scale, mle_eqTab _ _ hx.symm, mle_eqTab _ _ (hz.trans hx.symm),
    eqPoints_append_right _ _ _ hx.symm, eqPoints_append_right _ _ _ (hz.trans hx.symm),
    show (xs ++ [rb]).getD xs.length zero = rb by simp]
  field_alg

/-- The batched summand sums to `v0~(z0) + α v1~(z1)`. -/
theorem batch_cube_sum (z0 z1 : List R) (hz : z1.length = z0.length) (α : R) (v0 v1 : Nat → R) :
    sumTo (fun j => mul (batchWeight z0 z1 α j) (stack z0.length v0 v1 j)) (2 ^ (z0.length + 1))
      = add (mle v0 z0) (mul α (mle v1 z1)) := by
  rw [Nat.pow_succ, Nat.mul_two, sumTo_add_len]
  congr 1
  · rw [← sum_eq_mul_eq_mle]
    exact sumTo_congr _ (fun j hj => by
      show mul (if j < 2 ^ z0.length then _ else _) (if j < 2 ^ z0.length then _ else _) = _
      rw [ite_eq_left hj, ite_eq_left hj])
  · rw [← sum_eq_mul_eq_mle, ← sumTo_mul_left, hz]
    exact sumTo_congr _ (fun j _ => by
      show mul (if 2 ^ z0.length + j < 2 ^ z0.length then _ else mul α (eqTab z1 _))
        (if 2 ^ z0.length + j < 2 ^ z0.length then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, mul_assoc])

end Lawful

section Sound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The honest prover's round polynomials of the switch for `v~(z)`. -/
def switchPoly (z : List R) (v : Nat → R) : List R → UniPoly R :=
  honestPoly z.length (eqTab z) v

/-- The honest degree-2 rounds pass every check, from the true sum to the true partial sum. -/
theorem honest_scRun (n : Nat) (f g : Nat → R) :
    ∀ (rs pref : List R), pref.length + rs.length ≤ n →
      scRun (honestPoly n f g) (fun _ => 2) pref (honestSum n f g pref) rs
        = some (honestSum n f g (pref ++ rs))
  | [], pref, _ => by simp [scRun]
  | r :: rs, pref, h => by
    have hlt : pref.length < n := by simp only [List.length_cons] at h; omega
    have hchk : (honestPoly n f g pref).coeffs.length ≤ (fun _ => 2) pref.length + 1
        ∧ add ((honestPoly n f g pref).eval zero) ((honestPoly n f g pref).eval one)
          = honestSum n f g pref :=
      ⟨Nat.le_of_eq (honestPoly_length n f g pref), by
        rw [honestPoly_eval n f g pref hlt, honestPoly_eval n f g pref hlt,
          ← honestSum_split n f g pref hlt]⟩
    rw [scRun, ite_eq_left hchk, honestPoly_eval n f g pref hlt,
      honest_scRun n f g rs (pref ++ [r]) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega),
      List.append_assoc, List.singleton_append]

/-- **Completeness of the switch.** The honest rounds from `v~(z)` pass every check and the run
ends at `eq(z, r) · v~(r)`. -/
theorem switch_complete (z : List R) (v : Nat → R) (rs : List R) (hrs : rs.length = z.length) :
    scRun (switchPoly z v) (fun _ => 2) [] (mle v z) rs = some (mul (eqPoints z rs) (mle v rs)) := by
  have h := honest_scRun z.length (eqTab z) v rs [] (by simp [hrs])
  rw [honestSum_nil, sum_eq_mul_eq_mle, List.nil_append, honestSum_final _ _ _ rs hrs,
    mle_eqTab z rs hrs.symm] at h
  exact h

/-- The honest prover's rounds of the batched switch. -/
def batchPoly (z0 z1 : List R) (α : R) (v0 v1 : Nat → R) : List R → UniPoly R :=
  honestPoly (z0.length + 1) (batchWeight z0 z1 α) (stack z0.length v0 v1)

/-- **Completeness of the batched switch.** From `v0~(z0) + α v1~(z1)` the honest rounds pass
every check and end at `batchEq z0 z1 α r · (stack v0 v1)~(r)`. -/
theorem batch_complete (z0 z1 : List R) (hz : z1.length = z0.length) (α : R) (v0 v1 : Nat → R)
    (rs : List R) (hrs : rs.length = z0.length + 1) :
    scRun (batchPoly z0 z1 α v0 v1) (fun _ => 2) [] (add (mle v0 z0) (mul α (mle v1 z1))) rs
      = some (mul (batchEq z0 z1 α rs) (mle (stack z0.length v0 v1) rs)) := by
  have h := honest_scRun (z0.length + 1) (batchWeight z0 z1 α) (stack z0.length v0 v1) rs []
    (by simp [hrs])
  rw [honestSum_nil, batch_cube_sum z0 z1 hz, List.nil_append, honestSum_final _ _ _ rs hrs,
    mle_batchWeight z0 z1 hz α rs hrs] at h
  exact h

/-- **Soundness of the switch.** From a claim that is not `v~(z)`, against any prover strategy,
the run ends at `eq(z, r) · v~(r)` on at most `2 n |S|^(n-1)` of the `r ∈ S^n` (stated
cross-multiplied). Hypotheses: `hS` (no repeated challenge), `hfalse` (the claim is false). -/
theorem switch_sound (S : List R) (hS : S.Nodup) (z : List R) (v : Nat → R)
    (P : List R → UniPoly R) (claim : R) (hfalse : claim ≠ mle v z) :
    ((tuples S z.length).filter (fun rs => decide
        (scRun P (fun _ => 2) [] claim rs = some (mul (eqPoints z rs) (mle v rs))))).length
        * S.length
      ≤ (2 * z.length) * S.length ^ z.length := by
  have h := honest_sumcheck_sound S hS z.length (eqTab z) v P claim
    (by rw [sum_eq_mul_eq_mle]; exact hfalse)
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 2
  apply List.filter_congr
  intro rs hrs
  rw [mle_eqTab z rs (tuples_length S _ rs hrs).symm]

/-- At most one `α` makes a false pair of claims batch to a true one. -/
theorem batch_alpha_le (S : List R) (hS : S.Nodup) (c0 c1 m0 m1 : R) (hfalse : c0 ≠ m0 ∨ c1 ≠ m1) :
    (S.filter fun α => decide (add c0 (mul α c1) = add m0 (mul α m1))).length ≤ 1 := by
  let p : UniPoly R := ⟨[sub c0 m0, sub c1 m1]⟩
  have hp : ∀ α, p.eval α = sub (add c0 (mul α c1)) (add m0 (mul α m1)) := fun α => by
    show add (sub c0 m0) (mul α (add (sub c1 m1) (mul α zero))) = _
    field_alg
  have hnz : ∃ c ∈ p.coeffs, c ≠ zero := by
    rcases hfalse with h | h
    · exact ⟨sub c0 m0, by simp [p], fun h' => h ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h')⟩
    · exact ⟨sub c1 m1, by simp [p], fun h' => h ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h')⟩
  have h := schwartzZippel_roots_le_deg 1 p S hS (Nat.le_refl 2) hnz
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 1
  apply List.filter_congr
  intro α _
  rw [hp]
  exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm

omit [LawfulIntegralDomain R] [DecidableEq R] in
/-- The accepted continuations of one `α` are at most all of them. -/
theorem filter_tuples_le (S : List R) (n : Nat) (p : List R → Bool) :
    ((tuples S n).filter p).length ≤ S.length ^ n := by
  have h := countLive_le S p n []
  rw [countLive_eq_filter_length] at h
  simpa using h

/-- The batched verifier on `(α, r)`: the rounds from `c0 + α c1` pass and end at
`batchEq z0 z1 α r · (stack v0 v1)~(r)`. -/
def batchAccepts (z0 z1 : List R) (v0 v1 : Nat → R) (P : R → List R → UniPoly R) (c0 c1 : R) :
    List R → Bool
  | [] => false
  | α :: rs => decide (scRun (P α) (fun _ => 2) [] (add c0 (mul α c1)) rs
      = some (mul (batchEq z0 z1 α rs) (mle (stack z0.length v0 v1) rs)))

/-- **Soundness of the batched switch.** If `c0 ≠ v0~(z0)` or `c1 ≠ v1~(z1)`, then for any
prover strategy `P` (its rounds may depend on `α`), the verifier accepts (the rounds from
`c0 + α c1` pass and end at `batchEq z0 z1 α r · (stack v0 v1)~(r)`) on at most a
`switchErrorNumerator n / |S|` fraction of `(α, r) ∈ S^(n+2)`, stated cross-multiplied.
Hypotheses: `hS` (no repeated challenge), `hz` (both points have `n` coordinates), `hfalse`. -/
theorem batch_sound (S : List R) (hS : S.Nodup) (z0 z1 : List R) (hz : z1.length = z0.length)
    (v0 v1 : Nat → R) (P : R → List R → UniPoly R) (c0 c1 : R)
    (hfalse : c0 ≠ mle v0 z0 ∨ c1 ≠ mle v1 z1) :
    ((tuples S (z0.length + 2)).filter (batchAccepts z0 z1 v0 v1 P c0 c1)).length * S.length
      ≤ switchErrorNumerator z0.length * S.length ^ (z0.length + 2) := by
  let n := z0.length
  let acc : R → List R → Bool := fun α rs => decide (scRun (P α) (fun _ => 2) [] (add c0 (mul α c1)) rs
    = some (mul (batchEq z0 z1 α rs) (mle (stack n v0 v1) rs)))
  let f : R → Nat := fun α => ((tuples S (n + 1)).filter (acc α)).length
  have hsum : ((tuples S (n + 2)).filter (batchAccepts z0 z1 v0 v1 P c0 c1)).length
      = (S.map f).sum := by
    show ((S.flatMap (fun α => (tuples S (n + 1)).map (fun rs => α :: rs))).filter _).length = _
    rw [length_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro α _
    rw [List.filter_map, List.length_map]
    rfl
  let bad : R → Bool := fun α => decide (add c0 (mul α c1) = add (mle v0 z0) (mul α (mle v1 z1)))
  have hsplit := sum_split S bad f (S.length ^ (n + 1)) (2 * (n + 1) * S.length ^ (n + 1)) S.length
    (fun α _ => filter_tuples_le S (n + 1) (acc α))
    (fun α _ hb => by
      show ((tuples S (n + 1)).filter (acc α)).length * S.length ≤ _
      have hne : add c0 (mul α c1) ≠ add (mle v0 z0) (mul α (mle v1 z1)) :=
        fun h => by simp [bad, h] at hb
      have h := honest_sumcheck_sound S hS (n + 1) (batchWeight z0 z1 α) (stack n v0 v1) (P α)
        (add c0 (mul α c1)) (by rw [batch_cube_sum z0 z1 hz]; exact hne)
      refine Nat.le_trans (Nat.le_of_eq ?_) h
      congr 2
      apply List.filter_congr
      intro rs hrs
      rw [mle_batchWeight z0 z1 hz α rs (tuples_length S _ rs hrs)])
  have hbad := batch_alpha_le S hS c0 c1 (mle v0 z0) (mle v1 z1) hfalse
  have hpow : S.length ^ (n + 2) = S.length ^ (n + 1) * S.length := Nat.pow_succ ..
  have hb : (S.filter bad).length * (S.length ^ (n + 1) * S.length) ≤ S.length ^ (n + 2) := by
    rw [hpow]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hbad) (Nat.le_of_eq (Nat.one_mul _))
  have hr : S.length * (2 * (n + 1) * S.length ^ (n + 1)) = 2 * (n + 1) * S.length ^ (n + 2) := by
    rw [hpow, Nat.mul_comm S.length, Nat.mul_assoc]
  show ((tuples S (n + 2)).filter _).length * S.length ≤ (2 * (n + 1) + 1) * S.length ^ (n + 2)
  rw [hsum, Nat.add_mul, Nat.one_mul]
  omega

end Sound

#assert_std_axioms honest_scRun switch_complete switch_final_char2 mle_stack mle_batchWeight
  batch_cube_sum batch_complete switch_sound batch_alpha_le batch_sound

end Dsig.Piop.FieldSwitch
