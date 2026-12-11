import Dsig.Category.HypergraphOptic
import Dsig.Piop.TwistSumcheck
import Dsig.Crypto.RingSwitchSubfield
import Dsig.ConcreteSecurity.Counting
import Dsig.ConcreteSecurity.Frac
import Dsig.Tactics

/-! # `Dsig.Spine.Batch` — batched coprocessor claims and `BinPcs` / `ZkBitPcs` opening soundness

The spine (`crates/dsig-spine`) commits one bit table `m` and lets any number of coprocessors
reduce their relations to multilinear claims `m~(z_i) = v_i`. One `BinPcs` (or `ZkBitPcs`) opening
proves all of them:

* `batch_bad_challenges_le`: if the claimed values differ from the true ones, the combinations
  agree for at most `K - 1` of any distinct challenges, `K` the number of claims.
* `mle_lift`: a claim on a segment (an aligned sub-cube) is the claim on the table at the point
  extended by the segment's selector bits (`Layout::lift`).
* `spine_sound`: coprocessors each come with a contract "if my claims are true of `m`, my
  relation holds". If some relation fails, at most `K - 1` challenges make `OpeningHolds` true.
* `unique_decoding_inj` & `proximityRadius_strictly_inside_johnson`: unique-decoding list size `1`
  from MDS minimum distance `N - K + 1`, and proof that `BinPcs`'s proximity radius
  `δ = (1 - ρ) / 2` lies strictly inside the Johnson radius `1 - √ρ` at every rate (respecting the
  subfield-domain barrier of Dao–Kominers–Thaler–Zheng, ePrint 2026/2424, illustrated by
  `subfield_johnson_boundary_obstruction`).
* `binPcs_opening_sound`, `zkBitPcs_opening_sound`, & `spine_binPcs_sound`: multi-stage round-by-round
  soundness of `BinPcs` (`crates/dsig-binfield/src/pcs.rs`) and `ZkBitPcs` (`zk_bitpcs.rs`) over
  `(GF2_64, BinExt320)` — 64-lane column check, `η` batching, 64×320 `GF2_64` bit-transposition
  and `α` ring-switching (`RingSwitchSubfield`), degree-2 ring-switching sumcheck, and lockstep
  BaseFold sumcheck + `[BCIKS20, Thm. 1.4]` unique-decoding fold correlated agreement + trajectory
  query counting (`fiber_queries_bad_le`) — composed end-to-end with `spine_sound`.
* `uniform_binPcs_qrom128_sound`, `uniform_binPcs_classical128_sound`, &
  `infeasible_binPcs_qrom128_from_60`: exact kernel-checked RBR (`≤ 2^-264` / `≤ 2^-192`) and
  QROM/ROM (`≤ 2^-128` at `t = 2^64` queries) bounds for every uniform `BinPcsParams::new(_, 2, 3, _)`
  shape (the default before the plan table; the deployed rows are `Dsig.ConcreteSecurity.BinPcsShipped`). -/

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

/-! ## Falsifiers

Over `Int`, with two claims. -/

/-- A verifier that adds the claims without a challenge (the combination at `η = 1`) accepts
the false claims `(1, 0)` for the true values `(0, 1)`. -/
theorem falsifier_unweighted_sum_accepts_false_claims :
    ([1, 0] : List Int) ≠ [0, 1] ∧ rlc (1 : Int) [0, 1] = rlc 1 [1, 0] := by decide

/-- The same false claims are rejected at `η = 2`. -/
theorem falsifier_false_claims_rejected : rlc (2 : Int) [0, 1] ≠ rlc 2 [1, 0] := by decide

/-- The bound `K - 1` is attained: for the true values `(2, -1)` the false claims `(0, 0)`
pass at the one challenge `η = 2`. -/
theorem falsifier_bound_attained :
    ([0, 0] : List Int) ≠ [2, -1] ∧ rlc (2 : Int) [2, -1] = rlc 2 [0, 0] ∧
      (([0, 1, 2, 3] : List Int).filter fun η => decide (rlc η [2, -1] = rlc η [0, 0])).length = 1 := by
  decide

/-- The selector bits of `mle_lift` choose the segment: the table that is `1` at index `0` of the
segment `sel = [true]` and `0` elsewhere has extension `1` at the point `0` lifted with that
selector and `0` at the same point lifted with the selector `[false]`. A verifier that lifts
with the wrong selector therefore checks a claim about another segment. -/
theorem falsifier_wrong_selector_reads_another_segment :
    let m : List Bool → Int := fun bs => if bs = [false, true] then 1 else 0
    mle ([0] ++ [true].map bit) m = 1 ∧ mle ([0] ++ [false].map bit) m = 0 := by decide

/-! ## Proximity Radius, Unique Decoding Inside Johnson, and Query Counting -/

section Proximity

/-- Hamming distance over `0 .. N - 1`. -/
def hammingDist {A : Type} [DecidableEq A] (N : Nat) (f g : Nat → A) : Nat :=
  (List.range N).countP fun i => decide (f i ≠ g i)

theorem hammingDist_symm {A : Type} [DecidableEq A] (N : Nat) (f g : Nat → A) :
    hammingDist N f g = hammingDist N g f := by
  unfold hammingDist
  refine List.countP_congr fun i _ => ?_
  simp only [decide_eq_true_eq]
  exact ⟨Ne.symm, Ne.symm⟩

private theorem ne_indicator_triangle {A : Type} [DecidableEq A] (a b c : A) :
    (if decide (a ≠ c) then 1 else 0) ≤
      (if decide (a ≠ b) then 1 else 0) + (if decide (b ≠ c) then 1 else 0) := by
  by_cases hab : a = b <;> by_cases hbc : b = c
  · subst hab; subst hbc; simp
  · subst hab; simp [hbc]
  · subst hbc; simp [hab]
  · rw [decide_eq_true hab, decide_eq_true hbc]
    cases decide (a ≠ c) <;> decide

theorem hammingDist_triangle {A : Type} [DecidableEq A] (f g h : Nat → A) :
    ∀ N : Nat, hammingDist N f h ≤ hammingDist N f g + hammingDist N g h
  | 0 => by simp [hammingDist]
  | N + 1 => by
    have ih := hammingDist_triangle f g h N
    have hpt := ne_indicator_triangle (f N) (g N) (h N)
    unfold hammingDist at ih ⊢
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    omega

/-- **Unique decoding of an MDS / Reed–Solomon code (`[N, K, N - K + 1]`).** At most one message
lies within Hamming distance `(N - K) / 2` of any received word `w`. -/
theorem unique_decoding_inj {Msg A : Type} [DecidableEq A] (N K : Nat)
    (enc : Msg → Nat → A)
    (hmds : ∀ p₁ p₂ : Msg, p₁ ≠ p₂ → N - K + 1 ≤ hammingDist N (enc p₁) (enc p₂))
    (w : Nat → A) (p₁ p₂ : Msg)
    (hd₁ : hammingDist N w (enc p₁) ≤ (N - K) / 2)
    (hd₂ : hammingDist N w (enc p₂) ≤ (N - K) / 2) :
    p₁ = p₂ := by
  refine Classical.byContradiction fun hne => ?_
  have hmin := hmds p₁ p₂ hne
  have htri := hammingDist_triangle (enc p₁) w (enc p₂) N
  rw [hammingDist_symm N (enc p₁) w] at htri
  omega

private theorem two_pow_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (two_pow_pos k) (Nat.zero_lt_succ 1)

/-- Code rate `ρ = 2^(-logInvRate)`. -/
def binPcsRate (logInvRate : Nat) : Dsig.ConcreteSecurity.Frac :=
  ⟨1, 2 ^ logInvRate, two_pow_pos logInvRate⟩

/-- Unique-decoding proximity radius `δ = (1 - ρ) / 2 = (2^r - 1) / 2^(r + 1)` (`pcs.rs:109`). -/
def binPcsProximityRadius (logInvRate : Nat) : Dsig.ConcreteSecurity.Frac :=
  ⟨2 ^ logInvRate - 1, 2 ^ (logInvRate + 1), two_pow_pos (logInvRate + 1)⟩

/-- Agreement threshold `1 - δ = (1 + ρ) / 2 = (2^r + 1) / 2^(r + 1)`. -/
def binPcsAgreement (logInvRate : Nat) : Dsig.ConcreteSecurity.Frac :=
  ⟨2 ^ logInvRate + 1, 2 ^ (logInvRate + 1), two_pow_pos (logInvRate + 1)⟩

/-- **`BinPcs`'s proximity radius is strictly inside the Johnson radius at every rate `2^-r`
(`r ≥ 1`)**: `ρ < (1 - δ)^2`, equivalently `δ < 1 - √ρ`. -/
theorem proximityRadius_strictly_inside_johnson (r : Nat) (hr : 1 ≤ r) :
    binPcsRate r < binPcsAgreement r ^ 2 := by
  rw [Dsig.ConcreteSecurity.Frac.lt_def]
  show 1 * ((2 ^ (r + 1)) ^ 2) < (2 ^ r + 1) ^ 2 * 2 ^ r
  have sq (x : Nat) : x ^ 2 = x * x := Nat.pow_two x
  rw [sq, sq]
  have hm : 2 ≤ 2 ^ r :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
  rw [hpow, Nat.one_mul]
  generalize 2 ^ r = m at hm ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hstep : 4 * (k + 2) < (k + 2 + 1) * (k + 2 + 1) := by
    have : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
      calc (k + 3) * (k + 3) = k * (k + 3) + 3 * (k + 3) := Nat.add_mul k 3 (k + 3)
        _ = k * k + k * 3 + (3 * k + 9) := by rw [Nat.mul_add, Nat.mul_add]
        _ = k * k + 6 * k + 9 := by omega
    show 4 * (k + 2) < (k + 3) * (k + 3)
    rw [this]; omega
  calc 2 * (k + 2) * (2 * (k + 2))
      = (2 * 2) * ((k + 2) * (k + 2)) := by ac_rfl
    _ = 4 * ((k + 2) * (k + 2)) := rfl
    _ = 4 * (k + 2) * (k + 2) := (Nat.mul_assoc 4 (k + 2) (k + 2)).symm
    _ < (k + 2 + 1) * (k + 2 + 1) * (k + 2) :=
        Nat.mul_lt_mul_of_pos_right hstep (by omega)

/-- **Real `GF(2^64)` additive-subspace Reed-Solomon Johnson-boundary obstruction** (cf. `[DKTZ26]` /
`[BCIKS20]`): on the 3-dimensional `GF(2)`-linear subspace `V = span_{GF(2)}{1, X, X^2} ⊂ GF(2^64)`
(`N = 8` distinct points) and the Reed-Solomon code `RS[GF(2^64), V, k = 2]` (rate `ρ = 1/4`,
unique-decoding radius `(8 - 2) / 2 = 3`, Johnson distance `(1 - √ρ) * 8 = 4`):
1. Taking the 2-dim subspace `H = span{1, X} ⊂ V`, its monic degree-4 vanishing polynomial
   `Z_H(x) = x^4 + (X^2 + X + 1) x^2 + (X^2 + X) x` has exact RS distance `4` from **every**
   degree-`< 2` polynomial `a + b x` over `GF(2^64)` (proved by degree-4 root counting), and
   agrees at exact Johnson distance `4` with **two distinct** RS codewords (`0` and `Z_H(X^2)`),
   breaking unique decoding (`3 < 4`).
2. For the normalized pair `(u₀, u₁) = (Z_H / Z_H(X^2), Z_{H'} / Z_{H'}(X))` on
   `H' = span{1, X^2}`, every `GF(2)` combination `u₀ + α u₁` (`α ∈ {0, 1}`) lies at exact
   Johnson distance `4` from the zero RS codeword, yet their correlated agreement with `(0, 0)`
   is only `|H ∩ H'| = 2 < 4`. -/
theorem subfield_johnson_boundary_obstruction :
    let V : List Dsig.BinField.GF2_64 := (List.range 8).map Dsig.BinField.GF2_64.ofNat
    let zH : List Dsig.BinField.GF2_64 :=
      [zero, Dsig.BinField.GF2_64.ofNat 6,
       Dsig.BinField.GF2_64.ofNat 7, zero, Dsig.BinField.GF2_64.ofNat 1]
    let zH' : List Dsig.BinField.GF2_64 :=
      [zero, Dsig.BinField.GF2_64.ofNat 20,
       Dsig.BinField.GF2_64.ofNat 21, zero, Dsig.BinField.GF2_64.ofNat 1]
    let cH := UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat 4)
    let cH' := UniPoly.evalCoeffs zH' (Dsig.BinField.GF2_64.ofNat 2)
    let u0 : Nat → Dsig.BinField.GF2_64 := fun i =>
      mul (Dsig.BinField.GF2_64.inv cH) (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i))
    let u1 : Nat → Dsig.BinField.GF2_64 := fun i =>
      mul (Dsig.BinField.GF2_64.inv cH') (UniPoly.evalCoeffs zH' (Dsig.BinField.GF2_64.ofNat i))
    V.Nodup ∧
      (8 - 2) / 2 = 3 ∧
      cH ≠ zero ∧
      (∀ a b : Dsig.BinField.GF2_64,
        4 ≤ hammingDist 8 (fun i => UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i))
                          (fun i => UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i))) ∧
      hammingDist 8 (fun i => UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i)) (fun _ => zero) = 4 ∧
      hammingDist 8 (fun i => UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i)) (fun _ => cH) = 4 ∧
      hammingDist 8 u0 (fun _ => zero) = 4 ∧
      hammingDist 8 (fun i => add (u0 i) (u1 i)) (fun _ => zero) = 4 ∧
      ((List.range 8).countP fun i => decide (u0 i = zero ∧ u1 i = zero)) = 2 := by
  intro V zH zH' cH cH' u0 u1
  have hVnodup : V.Nodup := by decide +kernel
  have hcH : cH ≠ zero := by decide +kernel
  refine ⟨hVnodup, rfl, hcH, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro a b
  -- `diff(x) = zH(x) - (a + b*x)` is monic of degree 4 over `GF(2^64)`, so it has <= 4 roots on `V`.
  let diff : List Dsig.BinField.GF2_64 :=
    [sub zero a, sub (Dsig.BinField.GF2_64.ofNat 6) b,
     Dsig.BinField.GF2_64.ofNat 7, zero, Dsig.BinField.GF2_64.ofNat 1]
  have h1nz : Dsig.BinField.GF2_64.ofNat 1 ≠ zero := by decide +kernel
  have hnz : ∃ c ∈ diff, c ≠ zero := ⟨Dsig.BinField.GF2_64.ofNat 1, by simp [diff], h1nz⟩
  have hroots : (V.filter fun x => decide (UniPoly.evalCoeffs diff x = zero)).length ≤ 4 :=
    Dsig.Piop.schwartzZippel_roots_le_deg 4 ⟨diff⟩ V hVnodup (by simp [diff]) hnz
  have hdiff_eval : ∀ x : Dsig.BinField.GF2_64,
      UniPoly.evalCoeffs diff x = sub (UniPoly.evalCoeffs zH x) (UniPoly.evalCoeffs [a, b] x) := by
    intro x
    simp only [diff, zH, UniPoly.evalCoeffs]
    field_alg
  have heq_roots : (V.filter fun x => decide (UniPoly.evalCoeffs diff x = zero)).length
      = ((List.range 8).filter fun i =>
          decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) =
                  UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i))).length := by
    have hfm : V.filter (fun x => decide (UniPoly.evalCoeffs diff x = zero))
        = ((List.range 8).filter fun i => decide (UniPoly.evalCoeffs diff (Dsig.BinField.GF2_64.ofNat i) = zero)).map
            Dsig.BinField.GF2_64.ofNat := List.filter_map
    rw [hfm, List.length_map]
    have hpred : (fun i => decide (UniPoly.evalCoeffs diff (Dsig.BinField.GF2_64.ofNat i) = zero))
        = (fun i => decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) =
                            UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i))) := by
      funext i
      rw [hdiff_eval]
      exact decide_eq_decide.mpr ⟨fun h => eq_of_sub_eq_zero h, fun h => by rw [h, sub_self]⟩
    rw [hpred]
  rw [heq_roots] at hroots
  have hpart :
      ((List.range 8).countP fun i =>
          decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) ≠
                  UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i))) +
      ((List.range 8).filter fun i =>
          decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) =
                  UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i))).length = 8 := by
    have hsum : ∀ (xs : List Nat) (p : Nat → Bool),
        xs.countP (fun i => !p i) + (xs.filter p).length = xs.length := by
      intro xs p
      induction xs with
      | nil => simp
      | cons x xs ih =>
        cases hp : p x <;> simp [hp] <;> omega
    have hneg : (fun i => decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) ≠
                                  UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i)))
        = (fun i => !decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) =
                             UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i))) := by
      funext i; by_cases h : UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) =
                             UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i) <;> simp [h]
    rw [hneg]
    simpa using hsum (List.range 8) (fun i =>
      decide (UniPoly.evalCoeffs zH (Dsig.BinField.GF2_64.ofNat i) =
              UniPoly.evalCoeffs [a, b] (Dsig.BinField.GF2_64.ofNat i)))
  unfold hammingDist
  dsimp only
  omega

/-- **BaseFold trajectory query soundness.** If at most `(1 - δ) D = ((2^r + 1) / 2^(r + 1)) D`
stage-0 fibers pass fold-consistency and final-codeword checks (`goodFib`), then across all `D^q`
length-`q` query tuples, at most `((2^r + 1) / 2^(r + 1))^q · D^q` pass every query. -/
theorem fiber_queries_bad_le (D r q : Nat) (goodFib : Nat → Bool)
    (hgood : (List.range D).countP goodFib * 2 ^ (r + 1) ≤ (2 ^ r + 1) * D) :
    ((Dsig.ConcreteSecurity.words D q).countP fun w => w.all goodFib) * (2 ^ (r + 1)) ^ q
      ≤ (2 ^ r + 1) ^ q * D ^ q := by
  rw [Dsig.ConcreteSecurity.countP_all_words, ← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left hgood q

end Proximity

/-! ## Packed Bit-Table Representation and Ring-Switching Reduction -/

section BitTable

open Dsig.BinField Dsig.Crypto.RingSwitchSubfield

/-- Little-endian natural number of a bit list (`b₀ + 2 b₁ + …`). -/
def bitsNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsNat bs

theorem bitsNat_lt : ∀ bs : List Bool, bitsNat bs < 2 ^ bs.length
  | [] => Nat.zero_lt_one
  | b :: bs => by
    have ih := bitsNat_lt bs
    simp only [bitsNat, List.length_cons, Nat.pow_succ]
    generalize 2 ^ bs.length = P at ih ⊢
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Length-`n` little-endian bit list of `y < 2^n`. -/
def lsbBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, y => decide (y % 2 = 1) :: lsbBits n (y / 2)

theorem lsbBits_length : ∀ (n y : Nat), (lsbBits n y).length = n
  | 0, _ => rfl
  | n + 1, y => by simp [lsbBits, lsbBits_length n]

theorem bitsNat_lsbBits : ∀ (n y : Nat), y < 2 ^ n → bitsNat (lsbBits n y) = y
  | 0, y, hy => by
    have : y = 0 := by simpa using hy
    subst this; rfl
  | n + 1, y, hy => by
    rw [Nat.pow_succ] at hy
    simp only [lsbBits, bitsNat, bitsNat_lsbBits n (y / 2) (by omega)]
    by_cases h : y % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem lsbBits_even (n y : Nat) : lsbBits (n + 1) (2 * y) = false :: lsbBits n y := by
  simp [lsbBits, Nat.mul_mod_right, Nat.mul_div_right y (by decide : 0 < 2)]

theorem lsbBits_odd (n y : Nat) : lsbBits (n + 1) (2 * y + 1) = true :: lsbBits n y := by
  have hm : (2 * y + 1) % 2 = 1 := by omega
  have hd : (2 * y + 1) / 2 = y := by omega
  simp [lsbBits, hm, hd]

/-- Splitting `mle` across a prefix `zLo` and suffix `zHi`. -/
theorem mle_append_split {R : Type} [CommRingOps R] :
    ∀ (zLo zHi : List R) (m : List Bool → R),
      mle (zLo ++ zHi) m = mle zLo (fun bsLo => mle zHi (fun bsHi => m (bsLo ++ bsHi)))
  | [], _, _ => rfl
  | r :: zLo, zHi, m => by
    simp only [List.cons_append, mle]
    rw [mle_append_split zLo zHi (fun bs => m (false :: bs)),
      mle_append_split zLo zHi (fun bs => m (true :: bs))]

/-- `mle z` reads `f` only on bit lists of length `z.length`. -/
theorem mle_congr_len {R : Type} [CommRingOps R] :
    ∀ (z : List R) (f g : List Bool → R),
      (∀ bs : List Bool, bs.length = z.length → f bs = g bs) → mle z f = mle z g
  | [], f, g, h => h [] rfl
  | r :: z, f, g, h => by
    simp only [mle]
    rw [mle_congr_len z _ _ (fun bs hbs => h (false :: bs) (by simp [hbs])),
      mle_congr_len z _ _ (fun bs hbs => h (true :: bs) (by simp [hbs]))]

/-- The committed bit table `m : List Bool → BinExt320` encoded by packed 64-bit `GF2_64` words:
low 6 bits select lane `u < 64`, remaining bits select word `y` (`crates/dsig-binfield/src/pcs.rs:11`). -/
def committedBitTable (wTable : Nat → GF2_64) (bs : List Bool) : BinExt320 :=
  bit ((wTable (bitsNat (bs.drop 6))).val.testBit (bitsNat (bs.take 6)))

/-- True lane evaluation `s_u = m~(u, z_hi)` (`pcs.rs:671`, `zk_bitpcs.rs:210`). -/
def trueLane (wTable : Nat → GF2_64) (zHi : List BinExt320) (u : Nat) : BinExt320 :=
  mle zHi (fun bsHi => bit ((wTable (bitsNat bsHi)).val.testBit u))

/-- Verifier column check inner product `Σ_{u < 64} eq(z_lo, u) · s_u` (`pcs.rs:911`, `zk_bitpcs.rs:256`). -/
def laneDot (zLo : List BinExt320) (s : Nat → BinExt320) : BinExt320 :=
  mle zLo (fun bsLo => s (bitsNat bsLo))

/-- **Multilinear lane decomposition.** At any point `z` of length `≥ 6`, `m~(z)` equals the
column-check inner product of `z[..6]` with the 64 true lanes at `z[6..]`. -/
theorem mle_committedBitTable_eq_laneDot (wTable : Nat → GF2_64) (z : List BinExt320)
    (hz : 6 ≤ z.length) :
    mle z (committedBitTable wTable) = laneDot (z.take 6) (trueLane wTable (z.drop 6)) := by
  conv => lhs; rw [← List.take_append_drop 6 z]
  rw [mle_append_split]
  unfold laneDot trueLane committedBitTable
  apply mle_congr_len
  intro bsLo hbs
  have h6 : bsLo.length = 6 := by rw [List.length_take_of_le hz] at hbs; exact hbs
  apply mle_congr_len
  intro bsHi _
  rw [List.take_append_of_le_length (Nat.le_of_eq h6.symm), List.take_of_length_le (Nat.le_of_eq h6),
    List.drop_left' h6]

/-- If the column check `laneDot zLo s = v` passes on a false claim `m~(z) ≠ v`, at least one of
the 64 prover lanes `s u` (`u < 64`) differs from `trueLane`. -/
theorem exists_bad_lane_of_false_claim (wTable : Nat → GF2_64) (z : List BinExt320) (v : BinExt320)
    (s : Nat → BinExt320) (hz : 6 ≤ z.length)
    (hcol : laneDot (z.take 6) s = v)
    (hfalse : mle z (committedBitTable wTable) ≠ v) :
    ∃ u : Nat, u < 64 ∧ s u ≠ trueLane wTable (z.drop 6) u := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ u, u < 64 → s u = trueLane wTable (z.drop 6) u := fun u hu =>
    Classical.byContradiction fun hne => hno ⟨u, hu, hne⟩
  apply hfalse
  rw [mle_committedBitTable_eq_laneDot wTable z hz, ← hcol]
  unfold laneDot
  apply mle_congr_len
  intro bsLo hbs
  have h6 : bsLo.length = 6 := by rw [List.length_take_of_le hz] at hbs; exact hbs
  have hlt : bitsNat bsLo < 64 := by
    have := bitsNat_lt bsLo
    rwa [h6] at this
  exact (hall _ hlt).symm

/-- Equality basis polynomial `eq(z, bs)` on hypercube bits `bs`. -/
def eqCube {R : Type} [CommRingOps R] : List R → List Bool → R
  | [], _ => one
  | _ :: _, [] => zero
  | r :: z, false :: bs => mul (sub one r) (eqCube z bs)
  | r :: z, true :: bs => mul r (eqCube z bs)

theorem rsum_add_fn {R : Type} [LawfulIntegralDomain R] (f g : Nat → R) :
    ∀ n : Nat, rsum n (fun i => add (f i) (g i)) = add (rsum n f) (rsum n g)
  | 0 => (add_zero zero).symm
  | n + 1 => by
    show add (rsum n _) (add (f n) (g n)) = add (add (rsum n f) (f n)) (add (rsum n g) (g n))
    rw [rsum_add_fn f g n]; field_alg

theorem rsum_mul_left {R : Type} [LawfulIntegralDomain R] (c : R) (f : Nat → R) :
    ∀ n : Nat, rsum n (fun i => mul c (f i)) = mul c (rsum n f)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (rsum n _) (mul c (f n)) = mul c (add (rsum n f) (f n))
    rw [rsum_mul_left c f n]; field_alg

theorem rsum_congr {R : Type} [LawfulIntegralDomain R] :
    ∀ (n : Nat) (f g : Nat → R), (∀ i, i < n → f i = g i) → rsum n f = rsum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show add (rsum n f) (f n) = add (rsum n g) (g n)
    rw [rsum_congr n f g (fun i hi => h i (by omega)), h n (by omega)]

theorem rsum_even_odd {R : Type} [LawfulIntegralDomain R] (f : Nat → R) :
    ∀ N : Nat, rsum (2 * N) f = add (rsum N (fun y => f (2 * y))) (rsum N (fun y => f (2 * y + 1)))
  | 0 => (add_zero zero).symm
  | N + 1 => by
    have hstep : rsum (2 * (N + 1)) f = add (add (rsum (2 * N) f) (f (2 * N))) (f (2 * N + 1)) := by
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]; rfl
    rw [hstep, rsum_even_odd f N]
    show add (add (add _ _) _) _ = add (add _ _) (add _ _)
    field_alg

theorem mul_sub_right_eq {R : Type} [LawfulCommRing R] (a b c : R) :
    add (mul (sub a b) c) (mul b c) = mul a c := by
  field_alg

theorem mle_step_eq {R : Type} [LawfulCommRing R] (r L₀ L₁ : R) :
    add L₀ (mul r (sub L₁ L₀)) = add (mul (sub one r) L₀) (mul r L₁) := by
  field_alg

/-- Hypercube expansion of `mle`: `mle z m = Σ_{y < 2^|z|} m(lsbBits |z| y) · eqCube z (lsbBits |z| y)`. -/
theorem mle_eq_rsum {R : Type} [LawfulIntegralDomain R] :
    ∀ (z : List R) (m : List Bool → R),
      mle z m = rsum (2 ^ z.length) (fun y => mul (m (lsbBits z.length y)) (eqCube z (lsbBits z.length y)))
  | [], m => by
    show m [] = add zero (mul (m []) one)
    field_alg
  | r :: z, m => by
    rw [List.length_cons, mle, mle_step_eq,
      show 2 ^ (z.length + 1) = 2 * 2 ^ z.length by rw [Nat.pow_succ]; omega,
      rsum_even_odd, mle_eq_rsum z (fun bs => m (false :: bs)),
      mle_eq_rsum z (fun bs => m (true :: bs)), ← rsum_mul_left, ← rsum_mul_left]
    congr 1
    · refine rsum_congr (2 ^ z.length) _ _ fun y _ => ?_
      rw [lsbBits_even, eqCube]; field_alg
    · refine rsum_congr (2 ^ z.length) _ _ fun y _ => ?_
      rw [lsbBits_odd, eqCube]; field_alg

theorem trueLane_eq_rsum (wTable : Nat → GF2_64) (zHi : List BinExt320) (u : Nat) :
    trueLane wTable zHi u =
      rsum (2 ^ zHi.length) (fun y =>
        mul (ind ((wTable y).val.testBit u)) (eqCube zHi (lsbBits zHi.length y))) := by
  unfold trueLane
  rw [mle_eq_rsum]
  refine rsum_congr (2 ^ zHi.length) _ _ fun y hy => ?_
  rw [bitsNat_lsbBits zHi.length y hy]
  rfl

/-- `rlc η` commutes with `rsum Y` on scaled weights. -/
theorem rlc_rsum_scale {R : Type} [LawfulIntegralDomain R] (η : R) (Y : Nat) (b : Nat → R) :
    ∀ ws : List (Nat → R),
      rlc η (ws.map fun w => rsum Y (fun y => mul (b y) (w y))) =
        rsum Y (fun y => mul (b y) (rlc η (ws.map fun w => w y)))
  | [] => by
    show zero = rsum Y (fun y => mul (b y) zero)
    refine ((rsum_congr Y _ (fun _ => zero) (fun y _ => LawfulCommRing.mul_zero (b y))).trans ?_).symm
    clear b; induction Y with
    | zero => rfl
    | succ Y ih => show add (rsum Y _) zero = zero; rw [ih, add_zero]
  | w :: ws => by
    simp only [List.map_cons, rlc, UniPoly.evalCoeffs]
    have ih := rlc_rsum_scale η Y b ws
    unfold rlc at ih
    rw [ih, ← rsum_mul_left η, ← rsum_add_fn]
    refine rsum_congr Y _ _ fun y _ => ?_
    field_alg

/-- Bit `k < 320` (`limb = k / 64`, `off = k % 64`) of a `BinExt320` element. -/
def extBit (a : BinExt320) (k : Nat) : Bool :=
  ((coeff a.1 (k / 64)).val).testBit (k % 64)

theorem coeff_replicate_zero (l : Nat) : ∀ d : Nat, coeff (List.replicate d (zero : GF2_64)) l = zero
  | 0 => coeff_nil l
  | d + 1 => by cases l with
    | zero => rfl
    | succ l => exact coeff_replicate_zero l d

theorem extBit_zero (k : Nat) : extBit zero k = false := by
  unfold extBit
  show ((coeff (List.replicate 5 (zero : GF2_64)) (k / 64)).val).testBit (k % 64) = false
  rw [coeff_replicate_zero]
  exact Nat.zero_testBit (k % 64)

theorem extBit_add (a b : BinExt320) (k : Nat) :
    extBit (add a b) k = xor (extBit a k) (extBit b k) := by
  unfold extBit
  show ((coeff (padd a.1 b.1) (k / 64)).val).testBit (k % 64) = _
  rw [coeff_padd]
  exact Nat.testBit_xor _ _ _

theorem extBit_ind_mul (bit : Bool) (x : BinExt320) (k : Nat) :
    extBit (mul (ind bit) x) k = (bit && extBit x k) := by
  cases bit
  · show extBit (mul zero x) k = false
    rw [zero_mul, extBit_zero]
  · show extBit (mul one x) k = (true && extBit x k)
    rw [one_mul, Bool.true_and]

/-- Equality of all 320 `GF(2)`-bits implies equality in `BinExt320`. -/
theorem extBit_inj {a b : BinExt320} (h : ∀ k, k < 320 → extBit a k = extBit b k) : a = b := by
  apply K.ext
  apply eq_of_peq_of_length_eq (a.2.trans b.2.symm)
  intro l
  by_cases hl : l < 5
  · apply GF2_64.ext
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 64
    · have hk : 64 * l + t < 320 := by omega
      have hdiv : (64 * l + t) / 64 = l := by omega
      have hmod : (64 * l + t) % 64 = t := by omega
      have hbit := h (64 * l + t) hk
      unfold extBit at hbit
      rwa [hdiv, hmod] at hbit
    · have ha : (coeff a.1 l).val < 2 ^ 64 := (coeff a.1 l).isLt
      have hb : (coeff b.1 l).val < 2 ^ 64 := (coeff b.1 l).isLt
      have hpow : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]
  · have hla : a.1.length ≤ l := by rw [a.2]; show 5 ≤ l; omega
    have hlb : b.1.length ≤ l := by rw [b.2]; show 5 ≤ l; omega
    rw [coeff_of_length_le a.1 l hla, coeff_of_length_le b.1 l hlb]

/-- Pack `m` bits `f 0, …, f (m - 1)` into a natural number `< 2^m`. -/
def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => (if f 0 then 1 else 0) + 2 * packBits m (fun u => f (u + 1))

theorem packBits_lt : ∀ (m : Nat) (f : Nat → Bool), packBits m f < 2 ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, f => by
    have ih := packBits_lt m (fun u => f (u + 1))
    simp only [packBits, Nat.pow_succ]
    generalize 2 ^ m = P at ih ⊢
    cases f 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem packBits_testBit : ∀ (m : Nat) (f : Nat → Bool) (u : Nat),
    (packBits m f).testBit u = (decide (u < m) && f u)
  | 0, _, u => by simp [packBits]
  | m + 1, f, 0 => by
    simp only [packBits, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_zero]
    cases hb : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right]; rfl
    · simp only [↓reduceIte]
      have hmod : (1 + 2 * packBits m (fun u => f (u + 1))) % 2 = 1 := by omega
      rw [hmod]; rfl
  | m + 1, f, u + 1 => by
    simp only [packBits]
    have hdiv : ((if f 0 then 1 else 0) + 2 * packBits m (fun j => f (j + 1))) / 2 =
        packBits m (fun j => f (j + 1)) := by
      cases f 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hlt : decide (u < m) = decide (u + 1 < m + 1) := decide_eq_decide.mpr ⟨by omega, by omega⟩
    rw [Nat.testBit_succ, hdiv, packBits_testBit m, hlt]

/-- Row `k < 320` packed by the `BinPcs` / `ZkBitPcs` verifier from 64 combined lanes (`pcs.rs:933-938`). -/
def packedRow (s : Nat → BinExt320) (k : Nat) : GF2_64 :=
  ⟨packBits 64 (fun u => extBit (s u) k), packBits_lt 64 _⟩

theorem ofLimb0_inj {a b : GF2_64} (h : ofLimb0 a = ofLimb0 b) : a = b :=
  List.head_eq_of_cons_eq (congrArg Subtype.val h)

theorem coeff_ofLimb0_succ (c : GF2_64) (q : Nat) : coeff (ofLimb0 c).1 (q + 1) = zero := by
  show coeff [c, zero, zero, zero, zero] (q + 1) = zero
  rw [coeff_cons_succ]
  exact coeff_replicate_zero q 4

theorem extBit_ofLimb0 (c : GF2_64) (u : Nat) :
    extBit (ofLimb0 c) u = (decide (u < 64) && c.val.testBit u) := by
  by_cases hu : u < 64
  · have hd : u / 64 = 0 := by omega
    have hm : u % 64 = u := by omega
    simp only [extBit, ofLimb0, hd, hm, coeff_cons_zero, hu, decide_true, Bool.true_and]
  · simp only [hu, decide_false, Bool.false_and]
    obtain ⟨q, hq⟩ : ∃ q, u / 64 = q + 1 := ⟨u / 64 - 1, by omega⟩
    unfold extBit
    rw [hq, coeff_ofLimb0_succ]
    exact Nat.zero_testBit (u % 64)

/-- **64×320 Bit-Transposition Identity.** Packing bit `k` across the 64 lanes
`u ↦ Σ_{y < Y} [word_bit(y, u)] w_y` produces `row Y (fun k y => extBit (w y) k) (ofLimb0 ∘ wTable) k`. -/
theorem packedRow_eq_ring_row (wTable : Nat → GF2_64) (w : Nat → BinExt320) (k : Nat) :
    ∀ Y : Nat,
      ofLimb0 (packedRow (fun u => rsum Y (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) k) =
        row Y (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k
  | 0 => by
    apply extBit_inj
    intro t _
    rw [extBit_ofLimb0]
    show (decide (t < 64) && (packedRow (fun _ => zero) k).val.testBit t) = extBit zero t
    simp only [packedRow, packBits_testBit, extBit_zero, Bool.and_false]
  | Y + 1 => by
    have ih := packedRow_eq_ring_row wTable w k Y
    have hstepR : row (Y + 1) (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k =
        add (row Y (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k)
          (mul (ind (extBit (w Y) k)) (ofLimb0 (wTable Y))) := rfl
    rw [hstepR, ← ih]
    apply extBit_inj
    intro t _
    rw [extBit_add, extBit_ind_mul, extBit_ofLimb0, extBit_ofLimb0, extBit_ofLimb0]
    by_cases ht64 : t < 64
    · simp only [ht64, decide_true, Bool.true_and, packedRow, packBits_testBit]
      show extBit (add (rsum Y _) (mul (ind ((wTable Y).val.testBit t)) (w Y))) k = _
      rw [extBit_add, extBit_ind_mul]
      cases extBit (w Y) k <;> cases (wTable Y).val.testBit t <;> rfl
    · simp only [ht64, decide_false, Bool.false_and, Bool.and_false, Bool.false_xor]

/-- **Ring-switching soundness on combined lanes.** If any of the 64 prover-combined lanes
`combS u` differs from the true combined lane `Σ_{y < 2^wordVars} [word_bit(y, u)] w_y`, then
at most `319` challenges `α ∈ BinExt320.elems` pass `sigma(α) = query(α)`. -/
theorem binPcs_ring_switch_sound (wordVars : Nat) (wTable : Nat → GF2_64)
    (w : Nat → BinExt320) (combS : Nat → BinExt320)
    (hbad : ∃ u : Nat, u < 64 ∧
      combS u ≠ rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) :
    (BinExt320.elems.filter fun α =>
      decide (sigma 320 (fun k => ofLimb0 (packedRow combS k)) α =
        query 320 (2 ^ wordVars) (fun k y => extBit (w y) k) (fun y => ofLimb0 (wTable y)) α)).length
      ≤ 319 := by
  obtain ⟨u, hu, hne⟩ := hbad
  have hk : ∃ k : Nat, k < 320 ∧
      extBit (combS u) k ≠
        extBit (rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) k := by
    refine Classical.byContradiction fun hno => hne (extBit_inj fun k hk => ?_)
    exact Classical.byContradiction fun hne' => hno ⟨k, hk, hne'⟩
  obtain ⟨k, hk320, hbit⟩ := hk
  have hrowNe : ofLimb0 (packedRow combS k) ≠
      row (2 ^ wordVars) (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k := by
    rw [← packedRow_eq_ring_row wTable w k (2 ^ wordVars)]
    intro heq
    have hv := congrArg GF2_64.val (ofLimb0_inj heq)
    have ht := congrArg (fun n => n.testBit u) hv
    simp only [packedRow, packBits_testBit, hu, decide_true, Bool.true_and] at ht
    exact hbit ht
  rcases binext_ring_switch_sound (2 ^ wordVars) (fun k' y => extBit (w y) k')
      (fun y => ofLimb0 (wTable y)) (packedRow combS) with hall | hcnt
  · have hkEq : ofLimb0 (packedRow combS k) =
        row (2 ^ wordVars) (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k :=
      hall k hk320
    exact absurd hkEq hrowNe
  · exact hcnt

end BitTable

/-! ## Multi-Stage Composition and `binPcs_opening_sound` -/

section OpeningSound

open Dsig.BinField Dsig.Piop.Twist Dsig.Crypto.RingSwitchSubfield Dsig.ConcreteSecurity

/-- Cartesian product `S₁ × S₂` for multi-stage public-coin counting. -/
def coinPairs {A B : Type} (S₁ : List A) (S₂ : List B) : List (A × B) :=
  S₁.flatMap fun a => S₂.map fun b => (a, b)

theorem length_coinPairs {A B : Type} (S₁ : List A) (S₂ : List B) :
    (coinPairs S₁ S₂).length = S₁.length * S₂.length := by
  induction S₁ with
  | nil => simp [coinPairs]
  | cons a S₁ ih =>
    unfold coinPairs at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem length_tuples_eq {A : Type} (S : List A) : ∀ n : Nat, (tuples S n).length = S.length ^ n
  | 0 => rfl
  | n + 1 => by
    unfold tuples
    have hmap : ∀ r : A, ((tuples S n).map (r :: ·)).length = (tuples S n).length :=
      fun _ => List.length_map _
    have hflat : ∀ L : List A, (L.flatMap fun r => (tuples S n).map (r :: ·)).length =
        L.length * (tuples S n).length := by
      intro L; induction L with
      | nil => simp
      | cons x L ihL => rw [List.flatMap_cons, List.length_append, hmap, ihL, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
    rw [hflat, length_tuples_eq S n, Nat.pow_succ, Nat.mul_comm]

theorem mem_tuples_length {A : Type} (S : List A) :
    ∀ (n : Nat) (xs : List A), xs ∈ tuples S n → xs.length = n
  | 0, xs, h => by
    simp only [tuples, List.mem_singleton] at h
    rw [h]; rfl
  | n + 1, xs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨r, _, ys, hys, rfl⟩ := h
    rw [List.length_cons, mem_tuples_length S n ys hys]

/-- **Two-stage public-coin union bound.** -/
theorem two_stage_union_le {A B : Type} (S₁ : List A) (S₂ : List B)
    (bad₁ : A → Bool) (bad₂ : A → B → Bool) (B₁ B₂ : Nat)
    (h1 : (S₁.filter bad₁).length ≤ B₁)
    (h2 : ∀ a ∈ S₁, bad₁ a = false → (S₂.filter (bad₂ a)).length ≤ B₂) :
    ((coinPairs S₁ S₂).filter fun ab => bad₁ ab.1 || bad₂ ab.1 ab.2).length
      ≤ B₁ * S₂.length + S₁.length * B₂ := by
  have haux : ∀ L : List A,
      (∀ a ∈ L, bad₁ a = false → (S₂.filter (bad₂ a)).length ≤ B₂) →
      ((coinPairs L S₂).filter fun ab => bad₁ ab.1 || bad₂ ab.1 ab.2).length
        ≤ (L.filter bad₁).length * S₂.length + L.length * B₂ := by
    intro L hL
    induction L with
    | nil => simp [coinPairs]
    | cons a L ih =>
      have ih' := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      unfold coinPairs at ih' ⊢
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map, List.length_map]
      cases hs1 : bad₁ a
      · have hb2 := hL a List.mem_cons_self hs1
        have hflt : (S₂.filter ((fun ab : A × B => bad₁ ab.1 || bad₂ ab.1 ab.2) ∘ fun b => (a, b))) =
            S₂.filter (bad₂ a) := List.filter_congr fun b _ => by simp [hs1]
        rw [hflt, List.filter_cons_of_neg (by simp [hs1]), List.length_cons, Nat.succ_mul]
        have := Nat.add_le_add hb2 ih'
        omega
      · have hflt : (S₂.filter ((fun ab : A × B => bad₁ ab.1 || bad₂ ab.1 ab.2) ∘ fun b => (a, b))) = S₂ :=
          List.filter_eq_self.mpr fun b _ => by simp [hs1]
        rw [hflt, List.filter_cons_of_pos hs1, List.length_cons, List.length_cons,
          Nat.succ_mul, Nat.succ_mul]
        omega
  exact Nat.le_trans (haux S₁ h2)
    (Nat.add_le_add_right (Nat.mul_le_mul_right S₂.length h1) (S₁.length * B₂))

private theorem coinPairs_cons {A B : Type} (a : A) (L : List A) (S₂ : List B) :
    coinPairs (a :: L) S₂ = (S₂.map fun b => (a, b)) ++ coinPairs L S₂ := by
  unfold coinPairs
  exact List.flatMap_cons

/-- **Weighted two-stage public-coin union bound (cleared denominator `D₂`).**
If `bad₁` holds on at most `B₁` draws from `S₁`, and from every `a ∈ S₁` with `bad₁ a = false`
the continuation predicate `acc (a, ·)` holds on at most `(N₂ / D₂) · |S₂|` draws from `S₂`,
then `acc` holds on at most `(B₁ · D₂ + |S₁| · N₂) · |S₂| / D₂` pairs in `coinPairs S₁ S₂`. -/
theorem two_stage_weighted_le {A B : Type} (S₁ : List A) (S₂ : List B)
    (bad₁ : A → Bool) (acc : A × B → Bool) (B₁ N₂ D₂ : Nat)
    (h1 : (S₁.filter bad₁).length ≤ B₁)
    (h2 : ∀ a ∈ S₁, bad₁ a = false →
      (S₂.filter (fun b => acc (a, b))).length * D₂ ≤ N₂ * S₂.length) :
    ((coinPairs S₁ S₂).filter acc).length * D₂ ≤ (B₁ * D₂ + S₁.length * N₂) * S₂.length := by
  have haux : ∀ L : List A,
      (∀ a ∈ L, bad₁ a = false → (S₂.filter (fun b => acc (a, b))).length * D₂ ≤ N₂ * S₂.length) →
      ((coinPairs L S₂).filter acc).length * D₂ ≤
        ((L.filter bad₁).length * D₂ + L.length * N₂) * S₂.length := by
    intro L hL
    induction L with
    | nil => simp [coinPairs]
    | cons a L ih =>
      have ih' := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      rw [coinPairs_cons, List.filter_append, List.length_append, List.filter_map,
        List.length_map, Nat.add_mul]
      change (S₂.filter fun b => acc (a, b)).length * D₂ +
          ((coinPairs L S₂).filter acc).length * D₂ ≤ _
      cases hb : bad₁ a
      · have hgood := hL a List.mem_cons_self hb
        rw [List.filter_cons_of_neg (by rw [hb]; decide), List.length_cons]
        calc (S₂.filter fun b => acc (a, b)).length * D₂ +
              ((coinPairs L S₂).filter acc).length * D₂
            ≤ N₂ * S₂.length + ((L.filter bad₁).length * D₂ + L.length * N₂) * S₂.length :=
                Nat.add_le_add hgood ih'
          _ = ((L.filter bad₁).length * D₂ + (L.length + 1) * N₂) * S₂.length := by
                simp only [Nat.succ_mul, Nat.add_mul]; ac_rfl
      · have htriv := Nat.mul_le_mul_right D₂ (List.length_filter_le (fun b => acc (a, b)) S₂)
        rw [List.filter_cons_of_pos hb, List.length_cons, List.length_cons]
        calc (S₂.filter fun b => acc (a, b)).length * D₂ +
              ((coinPairs L S₂).filter acc).length * D₂
            ≤ S₂.length * D₂ + ((L.filter bad₁).length * D₂ + L.length * N₂) * S₂.length :=
                Nat.add_le_add htriv ih'
          _ = (((L.filter bad₁).length + 1) * D₂ + L.length * N₂) * S₂.length := by
                simp only [Nat.succ_mul, Nat.add_mul]; ac_rfl
          _ ≤ (((L.filter bad₁).length + 1) * D₂ + (L.length + 1) * N₂) * S₂.length := by
                simp only [Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  have h0 := haux S₁ h2
  have h1' : ((S₁.filter bad₁).length * D₂ + S₁.length * N₂) * S₂.length ≤
      (B₁ * D₂ + S₁.length * N₂) * S₂.length :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right D₂ h1) _)
  exact Nat.le_trans h0 h1'

/-- A uniform-fold `BinPcs` shape (`BinPcsParams::new`, `crates/dsig-binfield/src/pcs.rs`): folds of
`fold` down to `2^6` final coefficients. -/
structure BinPcsSpec where
  bitVars : Nat
  logInvRate : Nat
  fold : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace BinPcsSpec

def wordVars (p : BinPcsSpec) : Nat := p.bitVars - 6
def totalFolds (p : BinPcsSpec) : Nat := p.wordVars - 6
def d0 (p : BinPcsSpec) : Nat := p.wordVars + p.logInvRate
def numTrees (p : BinPcsSpec) : Nat := (p.totalFolds + p.fold - 1) / p.fold
def fold0 (p : BinPcsSpec) : Nat := if p.numTrees ≤ 1 then p.totalFolds else p.fold
def numFibers (p : BinPcsSpec) : Nat := 2 ^ (p.d0 - p.fold0)
def challengeRounds (p : BinPcsSpec) : Nat := 4 + p.wordVars + p.numTrees

def wf (p : BinPcsSpec) : Prop :=
  13 ≤ p.bitVars ∧ p.d0 ≤ 60 ∧ 1 ≤ p.logInvRate ∧ p.logInvRate ≤ 4 ∧ 2 ≤ p.fold ∧ p.fold ≤ 6

end BinPcsSpec

/-- Shape of a `BinPcs` opening (`BinPcsParams::new_with_schedule`, `crates/dsig-binfield/src/pcs.rs`):
rate `2^-logInvRate`, a fold per stage (`folds`, stage `0` first), `2^finalVars` final
coefficients, and the query count. The opening's model below (`BCIKS20_UniqueDecodingBaseFoldSound`,
`binPcs_opening_sound`) reads the shape through `wordVars` (the sum-check's rounds), `totalFolds`
(its first rounds, whose challenges also fold the code), `d0` and `numFibers` (the stage-`0`
fibers the queries index).
A `BinPcsSpec` is the uniform-fold instance `BinPcsSpec.toShape`. -/
structure BinPcsShape where
  bitVars : Nat
  logInvRate : Nat
  folds : List Nat
  finalVars : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace BinPcsShape

def wordVars (s : BinPcsShape) : Nat := s.bitVars - 6
def totalFolds (s : BinPcsShape) : Nat := s.wordVars - s.finalVars
def d0 (s : BinPcsShape) : Nat := s.wordVars + s.logInvRate
def numFibers (s : BinPcsShape) : Nat := 2 ^ (s.d0 - s.folds.headD 0)
/-- `eta`, `alpha`, a round per variable of the opening's sum-check, one per tree, the query
challenge and one more (`BinPcsParams::challenge_rounds_of` without grinding). -/
def challengeRounds (s : BinPcsShape) : Nat := 4 + s.wordVars + s.folds.length

end BinPcsShape

namespace BinPcsSpec

/-- The fold schedule `BinPcsParams::new` builds: `numTrees` stages of `fold`, the last one taking
what remains of `totalFolds`. -/
def schedule (p : BinPcsSpec) : List Nat :=
  p.fold0 :: (if p.numTrees ≤ 1 then [] else
    List.replicate (p.numTrees - 2) p.fold ++ [p.totalFolds - p.fold * (p.numTrees - 1)])

/-- The uniform-fold shape: `schedule` and `2^6` final coefficients (`FINAL_VARS`). -/
@[coe] def toShape (p : BinPcsSpec) : BinPcsShape := ⟨p.bitVars, p.logInvRate, p.schedule, 6, p.queries⟩

instance : Coe BinPcsSpec BinPcsShape := ⟨toShape⟩

theorem toShape_wordVars (p : BinPcsSpec) : (p : BinPcsShape).wordVars = p.wordVars := rfl
theorem toShape_totalFolds (p : BinPcsSpec) : (p : BinPcsShape).totalFolds = p.totalFolds := rfl
theorem toShape_d0 (p : BinPcsSpec) : (p : BinPcsShape).d0 = p.d0 := rfl
theorem toShape_numFibers (p : BinPcsSpec) : (p : BinPcsShape).numFibers = p.numFibers := rfl

/-- The schedule has `numTrees` stages and folds `totalFolds` variables, as `BinPcsParams::new`
checks, so the shape's challenge rounds are the spec's. -/
theorem schedule_length (p : BinPcsSpec) (h : 1 ≤ p.numTrees) : p.schedule.length = p.numTrees := by
  unfold schedule
  split
  · simp; omega
  · simp; omega

theorem toShape_challengeRounds (p : BinPcsSpec) (h : 1 ≤ p.numTrees) :
    (p : BinPcsShape).challengeRounds = p.challengeRounds := by
  show 4 + p.wordVars + p.schedule.length = 4 + p.wordVars + p.numTrees
  rw [schedule_length p h]

end BinPcsSpec

/-- Combined high-variable equality weight `Σ_{i < K} η^i eq(z_{i,hi}, y)` (`pcs.rs:745`). -/
def combinedHiWeight (wordVars : Nat) (claims : List (Claim BinExt320)) (η : BinExt320) (y : Nat) :
    BinExt320 :=
  rlc η (claims.map fun cl => eqCube (cl.1.drop 6) (lsbBits wordVars y))

/-- Combined prover lane `u` at `η` (`pcs.rs:928`). -/
def combinedProverLane (K : Nat) (laneEvals : Nat → Nat → BinExt320) (η : BinExt320) (u : Nat) :
    BinExt320 :=
  rlc η ((List.range K).map fun i => laneEvals i u)

/-- Union bound for a disjunctive filter. -/
theorem length_filter_or_le {A : Type} (L : List A) (a b : A → Bool) :
    (L.filter fun x => a x || b x).length ≤ (L.filter a).length + (L.filter b).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.filter_cons]
    cases a x <;> cases b x <;> simp <;> omega

private theorem sum_map_mul_const {A : Type} (L : List A) (f : A → Nat) (c : Nat) :
    (L.map fun r => f r * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- **Prefix counting.** The challenge tuples of length `a + b` whose first `a` challenges satisfy
`P` number the length-`a` tuples satisfying `P`, times `|S|^b`. -/
theorem length_filter_take_tuples {A : Type} (S : List A) :
    ∀ (a b : Nat) (P : List A → Bool),
      ((tuples S (a + b)).filter fun r => P (r.take a)).length =
        ((tuples S a).filter P).length * S.length ^ b
  | 0, b, P => by
    rw [Nat.zero_add]
    cases hP : P [] with
    | false =>
      have h : (tuples S b).filter (fun r => P (r.take 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun r _ => by simp [hP]
      rw [h]
      show 0 = (([[]] : List (List A)).filter P).length * S.length ^ b
      simp [hP]
    | true =>
      have h : (tuples S b).filter (fun r => P (r.take 0)) = tuples S b :=
        List.filter_eq_self.mpr fun r _ => by simp [hP]
      rw [h, length_tuples_eq]
      show S.length ^ b = (([[]] : List (List A)).filter P).length * S.length ^ b
      simp [hP]
  | a + 1, b, P => by
    have e1 : tuples S (a + 1 + b) = S.flatMap fun r => (tuples S (a + b)).map fun rs => r :: rs := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    have e2 : tuples S (a + 1) = S.flatMap fun r => (tuples S a).map fun rs => r :: rs := rfl
    rw [e1, e2, length_filter_flatMap, length_filter_flatMap]
    have hr : ∀ r : A, (((tuples S (a + b)).map fun rs => r :: rs).filter fun rs => P (rs.take (a + 1))).length =
        (((tuples S a).map fun rs => r :: rs).filter P).length * S.length ^ b := by
      intro r
      rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
      have hc : ((fun rs => P (rs.take (a + 1))) ∘ fun rs => r :: rs) = fun rs => P (r :: rs.take a) := by
        funext rs; simp [Function.comp, List.take_succ_cons]
      rw [hc]
      exact length_filter_take_tuples S a b (fun rs => P (r :: rs))
    simp only [hr]
    exact sum_map_mul_const S _ _

/-- **Named hypothesis (`[BCIKS20, Thm. 1.4]`, unique-decoding fold correlated agreement).**
The opening folds the committed stage-`0` oracle with the first `totalFolds` challenges `rFold` of
its sum-check (lockstep BaseFold, grouped into stages by the shape's `folds`, at initial subspace
dimension `d0` and rate `2^-logInvRate`, analysed strictly inside Johnson at `δ = (1 - ρ) / 2`,
`proximityRadius_strictly_inside_johnson`), and the prover then sends a final polynomial. For any
prover strategy `finalOf` choosing it from `rFold`: whenever `finalOf rFold` is not the committed
polynomial folded at `rFold` (`trueFinal rFold`) and the query phase accepts, either `rFold` is in
the `[BCIKS20, Thm. 1.4]` correlated-agreement exceptional set (`≤ totalFolds · 2^d0 / 2^320`), or
every query lands in a set of at most a `(2^logInvRate + 1) / 2^(logInvRate + 1)` fraction of the
stage-`0` fibers (`fiber_queries_bad_le`), up to a Merkle collision (`merkleCollision`). The fibers
are those of stage `0`, `numFibers = 2^(d0 - folds[0])`. -/
def BCIKS20_UniqueDecodingBaseFoldSound (p : BinPcsShape)
    (baseFoldAccepts : List BinExt320 → List BinExt320 → List Nat → Bool)
    (trueFinal : List BinExt320 → List BinExt320) (merkleCollision : Prop) : Prop :=
  ¬ merkleCollision → ∀ finalOf : List BinExt320 → List BinExt320,
    ∃ (badFold : List BinExt320 → Bool) (goodFib : List BinExt320 → Nat → Bool),
      (∀ rFold qIdx, rFold.length = p.totalFolds → finalOf rFold ≠ trueFinal rFold →
        baseFoldAccepts rFold (finalOf rFold) qIdx = true →
          badFold rFold = true ∨ qIdx.all (goodFib rFold) = true) ∧
      ((tuples BinExt320.elems p.totalFolds).filter badFold).length * 2 ^ 320 ≤
        (p.totalFolds * 2 ^ p.d0) * (2 ^ 320) ^ p.totalFolds ∧
      ∀ rFold, badFold rFold = false →
        (List.range p.numFibers).countP (goodFib rFold) * 2 ^ (p.logInvRate + 1) ≤
          (2 ^ p.logInvRate + 1) * p.numFibers

/-- `BCIKS20_UniqueDecodingBaseFoldSound` is satisfiable, at every shape: a query phase that
accepts nothing meets it. -/
theorem BCIKS20_UniqueDecodingBaseFoldSound_of_rejects (p : BinPcsShape)
    (trueFinal : List BinExt320 → List BinExt320) (merkleCollision : Prop) :
    BCIKS20_UniqueDecodingBaseFoldSound p (fun _ _ _ => false) trueFinal merkleCollision := by
  intro _ _
  refine ⟨fun _ => false, fun _ _ => false, fun _ _ _ _ h => Bool.noConfusion h, ?_, fun _ _ => ?_⟩
  · have h0 : (tuples BinExt320.elems p.totalFolds).filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ h => Bool.noConfusion h
    rw [h0, List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
  · have h0 : (List.range p.numFibers).countP (fun _ => false) = 0 :=
      List.countP_eq_zero.mpr fun _ _ h => Bool.noConfusion h
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _

set_option exponentiation.threshold 512

/-- Size of the binary extension challenge field `|GF(2^320)| = 2^320`. -/
def binPcsFieldSize : Nat := 2 ^ 320

theorem binPcsFieldSize_pos : 0 < binPcsFieldSize := two_pow_pos 320

/-- Exact rational upper bound on the total interactive soundness error of `BinPcs.verify`
(summing across all challenge rounds) for `numClaims` claims on `p : BinPcsShape`:
`(numClaims - 1 + 319 + 2 · wordVars + totalFolds · 2^d0) / 2^320 + ((2^r + 1) / 2^(r + 1))^queries`. -/
def binPcsSoundnessError (p : BinPcsShape) (numClaims : Nat) : Frac :=
  ⟨numClaims - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0,
    2 ^ 320, two_pow_pos 320⟩ + (binPcsAgreement p.logInvRate) ^ p.queries

/-- Per-round round-by-round (`[CDHZ25]`) soundness terms of `BinPcs.verify`, matching
`crates/dsig-binfield/src/pcs.rs:124-145`:
* `η` batching round: `(numClaims - 1) / 2^320`,
* `α` ring-switch round: `319 / 2^320`,
* each degree-2 sumcheck round: `2 / 2^320`,
* query + `[BCIKS20]` correlated-agreement round (`sum_bits(q · per_query_bits, mca_bits)`):
  `((2^logInvRate + 1) / 2^(logInvRate + 1))^queries + 2^d0 / 2^320`. -/
def binPcsRbrError (p : BinPcsShape) (numClaims : Nat) : Frac :=
  let tBatch : Frac := ⟨numClaims - 1, binPcsFieldSize, binPcsFieldSize_pos⟩
  let tAlpha : Frac := ⟨319, binPcsFieldSize, binPcsFieldSize_pos⟩
  let tSc : Frac := ⟨2, binPcsFieldSize, binPcsFieldSize_pos⟩
  let tQueryMca : Frac := (binPcsAgreement p.logInvRate) ^ p.queries +
    ⟨2 ^ p.d0, binPcsFieldSize, binPcsFieldSize_pos⟩
  Frac.max (Frac.max tBatch tAlpha) (Frac.max tSc tQueryMca)

private theorem frac_zero_num_le {d : Nat} (hd : 0 < d) (b : Frac) : (⟨0, d, hd⟩ : Frac) ≤ b := by
  rw [Frac.le_def]
  show 0 * b.den ≤ b.num * d
  rw [Nat.zero_mul]
  exact Nat.zero_le _

private theorem frac_mk_le_iff {n d : Nat} (hd : 0 < d) (b : Frac) :
    (⟨n, d, hd⟩ : Frac) ≤ b ↔ n * b.den ≤ b.num * d := Iff.rfl

/-- Full interactive `BinPcs` verifier predicate over coins `(η, α, rPrime, qIdx)` (`pcs.rs`
`verify`): the column checks, then one degree-`2` sum-check from `sigma` along `rPrime` whose
last claim must be `P_final~(r_tail) · W~(rPrime)`, `P_final = finalOf η α rFold` the polynomial
the prover sends after the first `totalFolds` rounds (`rFold = rPrime.take totalFolds`,
`r_tail = rPrime.drop totalFolds`, `finalEval` its evaluation), then the query phase on `rFold`
and `P_final`. -/
def binPcsVerifyAt (p : BinPcsShape) (claims : List (Claim BinExt320))
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (η α : BinExt320) (rPrime : List BinExt320) (qIdx : List Nat) : Bool :=
  let colsOk := (List.range claims.length).all fun i =>
    let cl := claims.getD i ([], zero)
    decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)
  let sig := sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α
  let rFold := rPrime.take p.totalFolds
  let fin := finalOf η α rFold
  let ringOk := decide (scRun (ringP η α) (fun _ => 2) [] sig rPrime =
    some (mul (finalEval fin (rPrime.drop p.totalFolds)) (wEval η α rPrime)))
  colsOk && ringOk && baseFoldAccepts η α rFold fin qIdx

theorem getD_eq_getElem_claim (claims : List (Claim BinExt320)) {i : Nat} (hi : i < claims.length) :
    claims.getD i ([], zero) = claims[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **`binPcs_opening_sound` (`theorem-chain.md` P0 #4).**
For any `BinPcsShape` `p`, committed `GF2_64` word table `wTable`, `claims` of length `K` on
`6 + p.wordVars` variables, and any prover strategy `(laneEvals, ringP, finalOf)`: if any claim in
`claims` fails on `committedBitTable wTable` and no Merkle collision occurs, then the fraction of
verifier coin tuples `((η, α), (rPrime, qIdx))` on which `binPcsVerifyAt` accepts is at most
`binPcsSoundnessError p K`. The sum-check's terms are `Tsum` (its honest partial sums, ending in
`trueP · wEval`); the committed polynomial folded at `rFold` is `trueFinal rFold`, which
`finalEval` evaluates to `trueP` (`hfinal`). -/
theorem binPcs_opening_sound (p : BinPcsShape) (wTable : Nat → GF2_64)
    (claims : List (Claim BinExt320))
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (trueFinal : List BinExt320 → List BinExt320)
    (hT0 : ∀ η α, Tsum η α [] =
      query 320 (2 ^ p.wordVars) (fun k y => extBit (combinedHiWeight p.wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hTfin : ∀ η α rPrime, rPrime.length = p.wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (hGring : ∀ η α pref r, pref.length < p.wordVars → (Gring η α pref).eval r = Tsum η α (pref ++ [r]))
    (hGdeg : ∀ η α pref, pref.length < p.wordVars → (Gring η α pref).coeffs.length ≤ 3)
    (hGsum : ∀ η α pref, pref.length < p.wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (hfinal : ∀ rPrime, rPrime.length = p.wordVars →
      finalEval (trueFinal (rPrime.take p.totalFolds)) (rPrime.drop p.totalFolds) = trueP rPrime)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (merkleCollision : Prop)
    (hbf : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound p (baseFoldAccepts η α) trueFinal merkleCollision)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable))
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let SRing := tuples S p.wordVars
    let SQuery := words p.numFibers p.queries
    let AllCoins := coinPairs (coinPairs S S) (coinPairs SRing SQuery)
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤ binPcsSoundnessError p claims.length := by
  intro S SRing SQuery AllCoins acc
  have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
  have hSRlen : SRing.length = (2 ^ 320) ^ p.wordVars := by
    rw [length_tuples_eq, hSlen]
  have hSQlen : SQuery.length = p.numFibers ^ p.queries := length_words _ _
  have hAllPos : 0 < AllCoins.length := by
    rw [length_coinPairs, length_coinPairs, length_coinPairs, hSlen, hSRlen, hSQlen]
    have h2pos : 0 < 2 := Nat.zero_lt_succ 1
    have hQpos : 0 < 2 ^ 320 := two_pow_pos 320
    have hfib : 0 < p.numFibers ^ p.queries := Nat.pow_pos (Nat.pow_pos h2pos)
    exact Nat.mul_pos (Nat.mul_pos hQpos hQpos) (Nat.mul_pos (Nat.pow_pos hQpos) hfib)
  have hdivEq : Frac.ofDiv acc.length AllCoins.length = ⟨acc.length, AllCoins.length, hAllPos⟩ := by
    unfold Frac.ofDiv
    split
    · rfl
    · next h => exact absurd hAllPos h
  rw [hdivEq]
  by_cases hcols : ((List.range claims.length).all fun i =>
      let cl := claims.getD i ([], zero)
      decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)) = true
  · obtain ⟨clBad, hmemBad, hnotHold⟩ := hfalse
    obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hmemBad
    have hcol_i₀ : laneDot (claims[i₀].1.take 6) (laneEvals i₀) = claims[i₀].2 := by
      have hall := List.all_eq_true.mp hcols i₀ (List.mem_range.mpr hi₀)
      rw [getD_eq_getElem_claim claims hi₀] at hall
      exact of_decide_eq_true hall
    have hz_i₀ : 6 ≤ claims[i₀].1.length := by
      rw [hclLen claims[i₀] (List.getElem_mem hi₀)]; omega
    obtain ⟨u₀, hu₀, hlaneNe⟩ :=
      exists_bad_lane_of_false_claim wTable claims[i₀].1 claims[i₀].2 (laneEvals i₀) hz_i₀ hcol_i₀ hnotHold
    let claimedU := (List.range claims.length).map fun i => laneEvals i u₀
    let truthU := claims.map fun cl => trueLane wTable (cl.1.drop 6) u₀
    have hctLen : claimedU.length = truthU.length := by
      rw [List.length_map, List.length_range, List.length_map]
    have hctNe : claimedU ≠ truthU := by
      intro heq
      have hget : claimedU[i₀]'(by rw [List.length_map, List.length_range]; exact hi₀) =
          truthU[i₀]'(by rw [List.length_map]; exact hi₀) := by simp [heq]
      simp only [claimedU, truthU, List.getElem_map, List.getElem_range] at hget
      exact hlaneNe hget
    let badEta : BinExt320 → Bool := fun η => decide (rlc η truthU = rlc η claimedU)
    have hEta : (S.filter badEta).length ≤ claims.length - 1 := by
      have hb := batch_bad_challenges_le claimedU truthU hctLen hctNe S BinExt320.nodup_elems
      rwa [List.length_map, List.length_range] at hb
    let badAlpha : BinExt320 → BinExt320 → Bool := fun η α =>
      decide (sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α =
        query 320 (2 ^ p.wordVars) (fun k y => extBit (combinedHiWeight p.wordVars claims η y) k)
          (fun y => ofLimb0 (wTable y)) α)
    have hAlpha : ∀ η ∈ S, badEta η = false → (S.filter (badAlpha η)).length ≤ 319 := by
      intro η _ hη
      have hneEta : rlc η claimedU ≠ rlc η truthU := fun e => (of_decide_eq_false hη) e.symm
      have htrueComb : rlc η truthU =
          rsum (2 ^ p.wordVars) (fun y =>
            mul (ind ((wTable y).val.testBit u₀)) (combinedHiWeight p.wordVars claims η y)) := by
        have hmap : truthU =
            (claims.map fun cl y => eqCube (cl.1.drop 6) (lsbBits p.wordVars y)).map
              (fun w => rsum (2 ^ p.wordVars) (fun y => mul (ind ((wTable y).val.testBit u₀)) (w y))) := by
          rw [List.map_map]
          refine List.map_congr_left fun cl hcl => ?_
          have hwv : (cl.1.drop 6).length = p.wordVars := by
            rw [List.length_drop, hclLen cl hcl]; omega
          rw [trueLane_eq_rsum, hwv]
          rfl
        rw [hmap, rlc_rsum_scale]
        refine rsum_congr (2 ^ p.wordVars) _ _ fun y _ => ?_
        unfold combinedHiWeight
        rw [List.map_map]
        rfl
      apply binPcs_ring_switch_sound p.wordVars wTable (combinedHiWeight p.wordVars claims η)
        (combinedProverLane claims.length laneEvals η)
      exact ⟨u₀, hu₀, by rw [← htrueComb]; exact hneEta⟩
    have hStage12 : ((coinPairs S S).filter fun x => badEta x.1 || badAlpha x.1 x.2).length ≤
        (claims.length - 1 + 319) * (2 ^ 320) := by
      have h := two_stage_union_le S S badEta badAlpha (claims.length - 1) 319 hEta hAlpha
      rw [hSlen, Nat.mul_comm (2 ^ 320) 319, ← Nat.add_mul] at h
      exact h
    -- Per `(η, α)`: the sum-check and the query phase over `SRing × SQuery`.
    have htf : p.totalFolds + (p.wordVars - p.totalFolds) = p.wordVars := by
      unfold BinPcsShape.totalFolds; omega
    have hPerEtaAlpha : ∀ ηα ∈ coinPairs S S, (badEta ηα.1 || badAlpha ηα.1 ηα.2) = false →
        ((coinPairs SRing SQuery).filter fun rq =>
          binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
            ηα.1 ηα.2 rq.1 rq.2).length *
          (2 ^ 320 * (2 ^ (p.logInvRate + 1)) ^ p.queries) ≤
        ((2 * p.wordVars + p.totalFolds * 2 ^ p.d0) * (2 ^ (p.logInvRate + 1)) ^ p.queries +
            2 ^ 320 * (2 ^ p.logInvRate + 1) ^ p.queries) *
          (coinPairs SRing SQuery).length := by
      intro ⟨η, α⟩ _ h12
      simp only [Bool.or_eq_false_iff] at h12
      let sig := sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α
      have hsigNe : sig ≠ Tsum η α [] := by
        rw [hT0]; exact of_decide_eq_false h12.2
      have hsc := sumcheck_sound S BinExt320.nodup_elems p.wordVars (fun _ => 2)
        (Tsum η α) (Gring η α) (hGring η α) (hGdeg η α) (hGsum η α) (ringP η α) _ hsigNe
      rw [degSum_const _ 2 p.wordVars 0 (fun _ _ => rfl), Nat.mul_comm p.wordVars 2,
        hSlen, ← hSRlen] at hsc
      obtain ⟨badFold, goodFib, himp, hbfFold, hbfFib⟩ := hbf η α hnocoll (finalOf η α)
      let badRing : List BinExt320 → Bool := fun rPrime =>
        decide (scRun (ringP η α) (fun _ => 2) [] sig rPrime = some (Tsum η α rPrime))
      let bad₁ : List BinExt320 → Bool := fun r => badRing r || badFold (r.take p.totalFolds)
      have hpre : (SRing.filter fun r => badFold (r.take p.totalFolds)).length =
          ((tuples BinExt320.elems p.totalFolds).filter badFold).length *
            BinExt320.elems.length ^ (p.wordVars - p.totalFolds) := by
        have h := length_filter_take_tuples BinExt320.elems p.totalFolds (p.wordVars - p.totalFolds) badFold
        rw [htf] at h
        exact h
      have hB1 : (SRing.filter bad₁).length * 2 ^ 320 ≤
          (2 * p.wordVars + p.totalFolds * 2 ^ p.d0) * SRing.length := by
        have hor := length_filter_or_le SRing badRing fun r => badFold (r.take p.totalFolds)
        have hfold : (SRing.filter fun r => badFold (r.take p.totalFolds)).length * 2 ^ 320 ≤
            (p.totalFolds * 2 ^ p.d0) * SRing.length := by
          have hsplit : ((2 : Nat) ^ 320) ^ p.wordVars =
              (2 ^ 320) ^ p.totalFolds * (2 ^ 320) ^ (p.wordVars - p.totalFolds) := by
            rw [← Nat.pow_add, htf]
          rw [hpre, hSRlen, BinExt320.length_elems, hsplit]
          generalize ((tuples BinExt320.elems p.totalFolds).filter badFold).length = B at hbfFold ⊢
          generalize (2 : Nat) ^ 320 = Q at hbfFold ⊢
          generalize p.totalFolds * 2 ^ p.d0 = T at hbfFold ⊢
          generalize Q ^ p.totalFolds = U at hbfFold ⊢
          generalize Q ^ (p.wordVars - p.totalFolds) = R
          calc B * R * Q = (B * Q) * R := by ac_rfl
            _ ≤ (T * U) * R := Nat.mul_le_mul_right _ hbfFold
            _ = T * (U * R) := by ac_rfl
        calc (SRing.filter bad₁).length * 2 ^ 320
            ≤ ((SRing.filter badRing).length + (SRing.filter fun r => badFold (r.take p.totalFolds)).length) *
                2 ^ 320 := Nat.mul_le_mul_right _ hor
          _ = (SRing.filter badRing).length * 2 ^ 320 +
                (SRing.filter fun r => badFold (r.take p.totalFolds)).length * 2 ^ 320 := Nat.add_mul _ _ _
          _ ≤ 2 * p.wordVars * SRing.length + (p.totalFolds * 2 ^ p.d0) * SRing.length :=
                Nat.add_le_add hsc hfold
          _ = _ := by rw [Nat.add_mul]
      have hwR := two_stage_weighted_le SRing SQuery bad₁
        (fun rq => binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
          η α rq.1 rq.2)
        ((SRing.filter bad₁).length) ((2 ^ p.logInvRate + 1) ^ p.queries)
        ((2 ^ (p.logInvRate + 1)) ^ p.queries) (Nat.le_refl _)
        (fun r hrMem hb => by
          simp only [bad₁, Bool.or_eq_false_iff] at hb
          have hrLen : r.length = p.wordVars := mem_tuples_length S p.wordVars r hrMem
          have hfLen : (r.take p.totalFolds).length = p.totalFolds := by
            rw [List.length_take, hrLen]; unfold BinPcsShape.totalFolds; omega
          have hsub : (SQuery.filter fun q =>
                binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
                  η α r q).length ≤
              (SQuery.filter fun q => q.all (goodFib (r.take p.totalFolds))).length :=
            length_filter_mono _ _ _ fun q _ hv => by
              simp only [binPcsVerifyAt, Bool.and_eq_true] at hv
              obtain ⟨⟨_, hring⟩, hbfa⟩ := hv
              by_cases hfin : finalOf η α (r.take p.totalFolds) = trueFinal (r.take p.totalFolds)
              · exfalso
                have hrok := of_decide_eq_true hring
                rw [hfin, hfinal r hrLen, ← hTfin η α r hrLen] at hrok
                exact absurd (decide_eq_true hrok) (by simpa [badRing] using hb.1)
              · rcases himp (r.take p.totalFolds) q hfLen hfin hbfa with h | h
                · rw [hb.2] at h; exact absurd h (by decide)
                · exact h
          have hq := fiber_queries_bad_le p.numFibers p.logInvRate p.queries
            (goodFib (r.take p.totalFolds)) (hbfFib _ hb.2)
          rw [hSQlen]
          calc _ ≤ (SQuery.filter fun q => q.all (goodFib (r.take p.totalFolds))).length *
                  (2 ^ (p.logInvRate + 1)) ^ p.queries := Nat.mul_le_mul_right _ hsub
            _ = (SQuery.countP fun w => w.all (goodFib (r.take p.totalFolds))) *
                  (2 ^ (p.logInvRate + 1)) ^ p.queries := by rw [List.countP_eq_length_filter]
            _ ≤ _ := hq)
      rw [length_coinPairs]
      generalize ((2 ^ (p.logInvRate + 1)) ^ p.queries : Nat) = Dq at hwR ⊢
      generalize ((2 ^ p.logInvRate + 1) ^ p.queries : Nat) = Nq at hwR ⊢
      generalize (2 * p.wordVars + p.totalFolds * 2 ^ p.d0 : Nat) = F at hB1 ⊢
      calc _ = (((coinPairs SRing SQuery).filter fun rq =>
                binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
                  η α rq.1 rq.2).length * Dq) * 2 ^ 320 := by ac_rfl
        _ ≤ (((SRing.filter bad₁).length * Dq + SRing.length * Nq) * SQuery.length) * 2 ^ 320 :=
              Nat.mul_le_mul_right _ hwR
        _ = ((SRing.filter bad₁).length * 2 ^ 320) * (Dq * SQuery.length) +
              2 ^ 320 * Nq * (SRing.length * SQuery.length) := by
              simp only [Nat.add_mul]; ac_rfl
        _ ≤ (F * SRing.length) * (Dq * SQuery.length) +
              2 ^ 320 * Nq * (SRing.length * SQuery.length) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hB1) _
        _ = (F * Dq + 2 ^ 320 * Nq) * (SRing.length * SQuery.length) := by
              simp only [Nat.add_mul]; ac_rfl
    -- Final outer composition over `(S × S) × (SRing × SQuery)` via `two_stage_weighted_le`:
    have hFinal := two_stage_weighted_le (coinPairs S S) (coinPairs SRing SQuery)
      (fun x => badEta x.1 || badAlpha x.1 x.2)
      (fun c => binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2)
      ((claims.length - 1 + 319) * 2 ^ 320)
      ((2 * p.wordVars + p.totalFolds * 2 ^ p.d0) * (2 ^ (p.logInvRate + 1)) ^ p.queries +
        2 ^ 320 * (2 ^ p.logInvRate + 1) ^ p.queries)
      (2 ^ 320 * (2 ^ (p.logInvRate + 1)) ^ p.queries)
      hStage12 hPerEtaAlpha
    have hSSlen : (coinPairs S S).length = 2 ^ 320 * 2 ^ 320 := by rw [length_coinPairs, hSlen]
    have hAllEq : AllCoins.length = (2 ^ 320 * 2 ^ 320) * (coinPairs SRing SQuery).length := by
      rw [length_coinPairs, hSSlen]
    rw [frac_mk_le_iff, hAllEq]
    have herrDen : (binPcsSoundnessError p claims.length).den =
        2 ^ 320 * (2 ^ (p.logInvRate + 1)) ^ p.queries := rfl
    have herrNum : (binPcsSoundnessError p claims.length).num =
        ((claims.length - 1 + 319) + (2 * p.wordVars + p.totalFolds * 2 ^ p.d0)) *
          (2 ^ (p.logInvRate + 1)) ^ p.queries +
          (2 ^ p.logInvRate + 1) ^ p.queries * 2 ^ 320 := by
      show (claims.length - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0) *
          (2 ^ (p.logInvRate + 1)) ^ p.queries +
          (2 ^ p.logInvRate + 1) ^ p.queries * 2 ^ 320 = _
      rw [Nat.add_assoc (claims.length - 1 + 319) (2 * p.wordVars)]
    rw [herrDen, herrNum]
    rw [hSSlen] at hFinal
    have hAccEq : ((coinPairs (coinPairs S S) (coinPairs SRing SQuery)).filter
        fun c => binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
          c.1.1 c.1.2 c.2.1 c.2.2).length = acc.length := rfl
    rw [hAccEq] at hFinal
    generalize acc.length = AccLen at hFinal ⊢
    generalize (coinPairs SRing SQuery).length = M at hFinal ⊢
    generalize ((2 ^ (p.logInvRate + 1)) ^ p.queries : Nat) = Dq at hFinal ⊢
    generalize ((2 ^ p.logInvRate + 1) ^ p.queries : Nat) = Nq at hFinal ⊢
    generalize (claims.length - 1 + 319 : Nat) = K12 at hFinal ⊢
    generalize (2 * p.wordVars + p.totalFolds * 2 ^ p.d0 : Nat) = K34 at hFinal ⊢
    generalize (2 ^ 320 : Nat) = Q at hFinal ⊢
    have hRhs : ((K12 * Q) * (Q * Dq) + (Q * Q) * (K34 * Dq + Q * Nq)) * M =
        ((K12 + K34) * Dq + Nq * Q) * ((Q * Q) * M) := by
      simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
    rwa [hRhs] at hFinal
  · have hempty : acc = [] := List.filter_eq_nil_iff.mpr fun c _ hv => by
      simp only [binPcsVerifyAt, hcols, Bool.false_and] at hv
      exact absurd hv (by decide)
    rw [hempty, List.length_nil]
    exact frac_zero_num_le hAllPos _

/-- **Spine + `BinPcs` End-to-End Soundness (`spine_binPcs_sound`).**
Composes `Coprocessor` soundness contracts directly with `binPcs_opening_sound` on `allClaims cops`:
if any coprocessor's relation fails on `committedBitTable wTable`, `binPcsVerifyAt` accepts on at
most `binPcsSoundnessError p (allClaims cops).length` of the verifier coin space (up to a Merkle
collision). -/
theorem spine_binPcs_sound (p : BinPcsShape) (wTable : Nat → GF2_64)
    (cops : List (Coprocessor BinExt320))
    (contract : ∀ c ∈ cops, (∀ cl ∈ c.claims, cl.Holds (committedBitTable wTable)) → c.relation)
    (failed : ∃ c ∈ cops, ¬ c.relation)
    (hclLen : ∀ cl ∈ allClaims cops, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (trueFinal : List BinExt320 → List BinExt320)
    (hT0 : ∀ η α, Tsum η α [] =
      query 320 (2 ^ p.wordVars) (fun k y => extBit (combinedHiWeight p.wordVars (allClaims cops) η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hTfin : ∀ η α rPrime, rPrime.length = p.wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (hGring : ∀ η α pref r, pref.length < p.wordVars → (Gring η α pref).eval r = Tsum η α (pref ++ [r]))
    (hGdeg : ∀ η α pref, pref.length < p.wordVars → (Gring η α pref).coeffs.length ≤ 3)
    (hGsum : ∀ η α pref, pref.length < p.wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (hfinal : ∀ rPrime, rPrime.length = p.wordVars →
      finalEval (trueFinal (rPrime.take p.totalFolds)) (rPrime.drop p.totalFolds) = trueP rPrime)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (merkleCollision : Prop)
    (hbf : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound p (baseFoldAccepts η α) trueFinal merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (words p.numFibers p.queries))
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt p (allClaims cops) laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤ binPcsSoundnessError p (allClaims cops).length := by
  have hfalse : ∃ cl ∈ allClaims cops, ¬ cl.Holds (committedBitTable wTable) := by
    refine Classical.byContradiction fun hno => ?_
    obtain ⟨c, hc, hrel⟩ := failed
    apply hrel
    apply contract c hc
    intro cl hcl
    exact Classical.byContradiction fun hn => hno ⟨cl, List.mem_flatMap.mpr ⟨c, hc, hcl⟩, hn⟩
  exact binPcs_opening_sound p wTable (allClaims cops) hclLen laneEvals ringP finalOf finalEval Tsum
    Gring wEval trueP trueFinal hT0 hTfin hGring hGdeg hGsum hfinal baseFoldAccepts merkleCollision
    hbf hfalse hnocoll

/-- **`zkBitPcs_opening_sound` (`crates/dsig-binfield/src/zk_bitpcs.rs`).**
For a hiding commitment to arbitrary `BinExt320` symbols `P : Nat → BinExt320` (`2^wordVars` symbols,
whose limb-0 `GF2_64` words define `extractedWords y := (P y).1.headD zero`), if a single claim
`(z, v)` fails on `committedBitTable (fun y => (P y).1.headD zero)` yet passes the 64-lane column
check `laneDot (z.take 6) s = v`, then at most `319` ring-switch challenges `α ∈ BinExt320.elems`
make `sigma 320 (ofLimb0 ∘ packedRow s) α = query 320 (2^wordVars) ... P α` (so any non-exceptional
`α` hands a false linear query directly to `zk_pcs::verify`). -/
theorem zkBitPcs_opening_sound (wordVars : Nat) (P : Nat → BinExt320)
    (z : List BinExt320) (v : BinExt320) (hz : z.length = 6 + wordVars)
    (s : Nat → BinExt320) (hcol : laneDot (z.take 6) s = v)
    (hfalse : mle z (committedBitTable (fun y => (P y).1.headD zero)) ≠ v) :
    (BinExt320.elems.filter fun α =>
      decide (sigma 320 (fun k => ofLimb0 (packedRow s k)) α =
        query 320 (2 ^ wordVars) (fun k y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k) P α)).length
      ≤ 319 := by
  let wTable : Nat → GF2_64 := fun y => (P y).1.headD zero
  obtain ⟨u₀, hu₀, hlaneNe⟩ :=
    exists_bad_lane_of_false_claim wTable z v s (by omega) hcol hfalse
  have hzHi : (z.drop 6).length = wordVars := by rw [List.length_drop, hz]; omega
  rw [trueLane_eq_rsum, hzHi] at hlaneNe
  have hk : ∃ k : Nat, k < 320 ∧
      extBit (s u₀) k ≠
        extBit (rsum (2 ^ wordVars) (fun y =>
          mul (ind ((wTable y).val.testBit u₀)) (eqCube (z.drop 6) (lsbBits wordVars y)))) k := by
    refine Classical.byContradiction fun hno => hlaneNe (extBit_inj fun k hk => ?_)
    exact Classical.byContradiction fun hne' => hno ⟨k, hk, hne'⟩
  obtain ⟨k, hk320, hbit⟩ := hk
  have hrowNe : ofLimb0 (packedRow s k) ≠
      row (2 ^ wordVars) (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k')
        (fun y => proj (P y)) k := by
    have hrowEq : row (2 ^ wordVars) (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k')
        (fun y => proj (P y)) k =
        row (2 ^ wordVars) (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k')
        (fun y => ofLimb0 (wTable y)) k := rfl
    rw [hrowEq, ← packedRow_eq_ring_row wTable _ k (2 ^ wordVars)]
    intro heq
    have hv := congrArg GF2_64.val (ofLimb0_inj heq)
    have ht := congrArg (fun n => n.testBit u₀) hv
    simp only [packedRow, packBits_testBit, hu₀, decide_true, Bool.true_and] at ht
    exact hbit ht
  rcases binext_ring_switch_sound (2 ^ wordVars)
      (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k') P (packedRow s) with hall | hcnt
  · exact absurd (hall k hk320) hrowNe
  · exact hcnt

private theorem mle_const_zero {R : Type} [LawfulCommRing R] :
    ∀ (z : List R) (m : List Bool → R), (∀ bs, m bs = zero) → mle z m = zero
  | [], m, hm => hm []
  | _ :: z, m, hm => by
    simp only [mle, mle_const_zero z (fun bs => m (false :: bs)) (fun bs => hm _),
      mle_const_zero z (fun bs => m (true :: bs)) (fun bs => hm _)]
    field_alg

/-- Concrete falsifier: a forged bit-table claim `m~(0) = 1` on the all-zero word table is
rejected either at `laneDot` (if honest lanes `0` are sent) or at `packedRow` (if a lane is
flipped to `1` to pass `laneDot`). -/
theorem forged_leaf_rejected_by_binpcs :
    let wTable : Nat → GF2_64 := fun _ => zero
    let z : List BinExt320 := [zero, zero, zero, zero, zero, zero, zero]
    mle z (committedBitTable wTable) = zero ∧
      laneDot (z.take 6) (fun _ => zero) ≠ one ∧
      packedRow (fun u => if u = 0 then one else zero) 0 ≠ packedRow (fun _ => zero) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact mle_const_zero _ _ fun bs => by
      unfold committedBitTable
      have ht : ((zero : GF2_64).val).testBit (bitsNat (bs.take 6)) = false := Nat.zero_testBit _
      rw [ht]; rfl
  · rw [laneDot, mle_const_zero _ _ (fun _ => rfl)]
    exact LawfulIntegralDomain.zero_ne_one
  · intro heq
    have hbit := congrArg (fun x : GF2_64 => x.val.testBit 0) heq
    simp only [packedRow, packBits_testBit, show (0 : Nat) < 64 by decide, decide_true,
      Bool.true_and, ite_true, extBit_zero] at hbit
    have h1 : extBit (one : BinExt320) 0 = true := by decide
    rw [h1] at hbit
    exact absurd hbit (by decide)

end OpeningSound

/-! ## The uniform shape `BinPcsParams::new(_, 2, 3, _)`: concrete security

Rate `1/4`, folds of `3`, `2^6` final coefficients, no grinding: what `qrom_128` and
`classical_128` returned until they read the plan table. The deployed shapes are its rows
(`Dsig.ConcreteSecurity.BinPcsShipped`, `Row.openingSound_of_meets`); these theorems are the
same model at the uniform instance. -/

section Uniform

open Dsig.ConcreteSecurity

set_option exponentiation.threshold 2048
set_option maxRecDepth 200000

/-- `BinPcsParams::new(bitVars, 2, 3, Qrom128)` (`13 ≤ bitVars ≤ 59`). -/
def uniformQrom128Spec (bitVars : Nat) : BinPcsSpec :=
  let queries := if bitVars ≤ 55 then 390 else if bitVars ≤ 58 then 391 else 392
  ⟨bitVars, 2, 3, queries⟩

/-- `BinPcsParams::new(bitVars, 2, 3, Classical128)` (`13 ≤ bitVars ≤ 64`). -/
def uniformClassical128Spec (bitVars : Nat) : BinPcsSpec :=
  ⟨bitVars, 2, 3, 284⟩

/-- Classical ROM soundness envelope at `t = 2^64` queries and 400-bit `TurboSHAKE256` Merkle
digests (`t · ε_RBR + 4 t^2 / 2^400`, matching `pcs.rs:97` `classical_bits_at`). -/
def classicalRomEnvelope (epsRbr : Frac) : Frac :=
  ⟨2 ^ 64, 1, Nat.one_pos⟩ * epsRbr + ⟨4 * (2 ^ 64) ^ 2, 2 ^ 400, two_pow_pos 400⟩

/-- Multi-round `[CDHZ25]` QROM soundness envelope at `t = 2^64` queries, `k` challenge rounds,
and 400-bit `TurboSHAKE256` Merkle digests (`slack · (320 (t + k + 1)(t + k) ε_RBR + 6380 t^3 / 2^400)`,
with `slack = 1016071 / 10^6 ≥ 2^0.023` matching `Whir.qromEnvelope` and `pcs.rs:88-93`). -/
def qromEnvelope (k : Nat) (epsRbr : Frac) : Frac :=
  let slack : Frac := ⟨1016071, 10 ^ 6, by decide⟩
  let t := 2 ^ 64
  slack * (⟨320 * ((t + k + 1) * (t + k)), 1, Nat.one_pos⟩ * epsRbr +
    ⟨6380 * t ^ 3, 2 ^ 400, two_pow_pos 400⟩)

private theorem frac_max_tree_mono (a b c q m₁ m₂ : Frac) (hm : m₁ ≤ m₂) :
    Frac.max (Frac.max a b) (Frac.max c (q + m₁)) ≤
      Frac.max (Frac.max a b) (Frac.max c (q + m₂)) := by
  have hqm : q + m₁ ≤ q + m₂ := Frac.add_le_add (Frac.le_refl q) hm
  refine Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨Dsig.ConcreteSecurity.Whir.Frac.le_max_left _ _, ?_⟩
  exact Frac.le_trans
    (Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr
      ⟨Dsig.ConcreteSecurity.Whir.Frac.le_max_left _ _,
       Frac.le_trans hqm (Dsig.ConcreteSecurity.Whir.Frac.le_max_right _ _)⟩)
    (Dsig.ConcreteSecurity.Whir.Frac.le_max_right _ _)

/-- Monotonicity of `binPcsRbrError` in `bitVars` for fixed `(logInvRate, fold, queries)`. -/
theorem binPcsRbrError_mono_bitVars {b₁ b₂ r f q K : Nat} (h : b₁ ≤ b₂) :
    binPcsRbrError (BinPcsSpec.mk b₁ r f q) K ≤ binPcsRbrError (BinPcsSpec.mk b₂ r f q) K := by
  have hd0 : (BinPcsSpec.mk b₁ r f q).d0 ≤ (BinPcsSpec.mk b₂ r f q).d0 :=
    Nat.add_le_add_right (Nat.sub_le_sub_right h 6) r
  have hd : (⟨2 ^ (BinPcsSpec.mk b₁ r f q).d0, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤
      ⟨2 ^ (BinPcsSpec.mk b₂ r f q).d0, binPcsFieldSize, binPcsFieldSize_pos⟩ :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd0)
  exact frac_max_tree_mono _ _ _ _ _ _ hd

/-- Monotonicity of `BinPcsSpec.challengeRounds` in `bitVars` for fixed `(logInvRate, fold, queries)`. -/
theorem challengeRounds_mono_bitVars {b₁ b₂ r f q : Nat} (h : b₁ ≤ b₂) :
    (BinPcsSpec.mk b₁ r f q).challengeRounds ≤ (BinPcsSpec.mk b₂ r f q).challengeRounds := by
  unfold BinPcsSpec.challengeRounds BinPcsSpec.numTrees BinPcsSpec.totalFolds BinPcsSpec.wordVars
  have hw : b₁ - 6 ≤ b₂ - 6 := Nat.sub_le_sub_right h 6
  have ht : b₁ - 6 - 6 ≤ b₂ - 6 - 6 := Nat.sub_le_sub_right hw 6
  have hdiv : (b₁ - 6 - 6 + f - 1) / f ≤ (b₂ - 6 - 6 + f - 1) / f :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right ht f) 1)
  exact Nat.add_le_add (Nat.add_le_add_left hw 4) hdiv

/-- Monotonicity of `classicalRomEnvelope` in RBR error. -/
theorem classicalRomEnvelope_mono {e₁ e₂ : Frac} (he : e₁ ≤ e₂) :
    classicalRomEnvelope e₁ ≤ classicalRomEnvelope e₂ :=
  Frac.add_le_add (Dsig.Tactics.SoundnessBound.Frac.mul_le_mul (Frac.le_refl _) he) (Frac.le_refl _)

theorem frac_le_max_right (a b : Frac) : b ≤ Frac.max a b :=
  Dsig.ConcreteSecurity.Whir.Frac.le_max_right a b

theorem frac_le_add_right (a b : Frac) : b ≤ a + b :=
  Dsig.Tactics.SoundnessBound.Frac.le_add_right a b

private theorem frac_le_max_tree (a b c q m : Frac) :
    m ≤ Frac.max (Frac.max a b) (Frac.max c (q + m)) :=
  Frac.le_trans (frac_le_add_right q m)
    (Frac.le_trans (frac_le_max_right c (q + m))
      (frac_le_max_right (Frac.max a b) (Frac.max c (q + m))))

theorem le_binPcsRbrError_mca (p : BinPcsShape) (numClaims : Nat) :
    (⟨2 ^ p.d0, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrError p numClaims :=
  frac_le_max_tree _ _ _ _ _

theorem frac_mul_le_mul {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Dsig.Tactics.SoundnessBound.Frac.mul_le_mul hab hcd

theorem qromEnvelope_mono {k₁ k₂ : Nat} {e₁ e₂ : Frac} (hk : k₁ ≤ k₂) (he : e₁ ≤ e₂) :
    qromEnvelope k₁ e₁ ≤ qromEnvelope k₂ e₂ := by
  unfold qromEnvelope
  apply frac_mul_le_mul (Frac.le_refl _)
  refine Frac.add_le_add (frac_mul_le_mul ?_ he) (Frac.le_refl _)
  rw [Frac.le_def]
  show 320 * ((2 ^ 64 + k₁ + 1) * (2 ^ 64 + k₁)) * 1 ≤
    320 * ((2 ^ 64 + k₂ + 1) * (2 ^ 64 + k₂)) * 1
  refine Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left 320 (Nat.mul_le_mul ?_ ?_))
  · exact Nat.add_le_add_right (Nat.add_le_add_left hk _) 1
  · exact Nat.add_le_add_left hk _

private theorem uniform_qrom128_55 :
    binPcsRbrError (uniformQrom128Spec 55) 1024 ≤ Frac.twoNeg 264 ∧
      qromEnvelope (uniformQrom128Spec 55).challengeRounds (binPcsRbrError (uniformQrom128Spec 55) 1024) ≤ Frac.twoNeg 128 := by
  constructor <;> rbr_bound

private theorem uniform_qrom128_58 :
    binPcsRbrError (uniformQrom128Spec 58) 1024 ≤ Frac.twoNeg 264 ∧
      qromEnvelope (uniformQrom128Spec 58).challengeRounds (binPcsRbrError (uniformQrom128Spec 58) 1024) ≤ Frac.twoNeg 128 := by
  constructor <;> rbr_bound

private theorem uniform_qrom128_59 :
    binPcsRbrError (uniformQrom128Spec 59) 1024 ≤ Frac.twoNeg 264 ∧
      qromEnvelope (uniformQrom128Spec 59).challengeRounds (binPcsRbrError (uniformQrom128Spec 59) 1024) ≤ Frac.twoNeg 128 := by
  constructor <;> rbr_bound

private theorem uniform_classical128_64 :
    binPcsRbrError (uniformClassical128Spec 64) 1024 ≤ Frac.twoNeg 192 ∧
      classicalRomEnvelope (binPcsRbrError (uniformClassical128Spec 64) 1024) ≤ Frac.twoNeg 128 := by
  constructor <;> rbr_bound

/-- **Uniform-shape `Qrom128` concrete soundness (`bitVars ≤ 59`).**
Every uniform `Qrom128` parameter set achieves per-round RBR error `≤ 2^-264` (for up to
`1024` batched claims) and `[CDHZ25]` QROM soundness `≤ 2^-128` at `t = 2^64` queries.
Proved via exact endpoint verification (`bitVars ∈ {55, 58, 59}`) and monotonicity in `bitVars`. -/
theorem uniform_binPcs_qrom128_sound (bitVars : Nat) (hhi : bitVars ≤ 59) :
    let p := uniformQrom128Spec bitVars
    binPcsRbrError p 1024 ≤ Frac.twoNeg 264 ∧
      qromEnvelope p.challengeRounds (binPcsRbrError p 1024) ≤ Frac.twoNeg 128 := by
  by_cases h55 : bitVars ≤ 55
  · have hr := binPcsRbrError_mono_bitVars (r := 2) (f := 3) (q := 390) (K := 1024) h55
    have hk := challengeRounds_mono_bitVars (r := 2) (f := 3) (q := 390) h55
    have hspec : uniformQrom128Spec bitVars = ⟨bitVars, 2, 3, 390⟩ := by simp [uniformQrom128Spec, h55]
    rw [hspec]
    exact ⟨Frac.le_trans hr uniform_qrom128_55.1,
      Frac.le_trans (qromEnvelope_mono hk hr) uniform_qrom128_55.2⟩
  · by_cases h58 : bitVars ≤ 58
    · have hr := binPcsRbrError_mono_bitVars (r := 2) (f := 3) (q := 391) (K := 1024) h58
      have hk := challengeRounds_mono_bitVars (r := 2) (f := 3) (q := 391) h58
      have hspec : uniformQrom128Spec bitVars = ⟨bitVars, 2, 3, 391⟩ := by simp [uniformQrom128Spec, h55, h58]
      rw [hspec]
      exact ⟨Frac.le_trans hr uniform_qrom128_58.1,
        Frac.le_trans (qromEnvelope_mono hk hr) uniform_qrom128_58.2⟩
    · have h59 : bitVars = 59 := by omega
      subst h59; exact uniform_qrom128_59

/-- **Uniform-shape `Classical128` concrete soundness (`bitVars ≤ 64`).**
Every uniform `Classical128` parameter set achieves per-round RBR error `≤ 2^-192` and
classical ROM soundness `≤ 2^-128` at `t = 2^64` queries. -/
theorem uniform_binPcs_classical128_sound (bitVars : Nat) (hhi : bitVars ≤ 64) :
    let p := uniformClassical128Spec bitVars
    binPcsRbrError p 1024 ≤ Frac.twoNeg 192 ∧
      classicalRomEnvelope (binPcsRbrError p 1024) ≤ Frac.twoNeg 128 := by
  have hr := binPcsRbrError_mono_bitVars (r := 2) (f := 3) (q := 284) (K := 1024) hhi
  exact ⟨Frac.le_trans hr uniform_classical128_64.1,
    Frac.le_trans (classicalRomEnvelope_mono hr) uniform_classical128_64.2⟩

private theorem qrom_floor_check :
    decide (Frac.twoNeg 128 < qromEnvelope 0 ⟨2 ^ 56, binPcsFieldSize, binPcsFieldSize_pos⟩) = true := by
  rbr_bound

set_option exponentiation.threshold 256

/-- **Domain boundary (`bitVars ≥ 60` is QROM-128 infeasible at `log_inv_rate = 2`).**
When `bitVars ≥ 60`, `d0 = bitVars - 4 ≥ 56`, so the `[BCIKS20]` correlated-agreement floor
`2^d0 / 2^320 ≥ 2^-264` forces `qromEnvelope > 2^-128` regardless of `queries` (matching
`BinPcsParams::qrom_128(60) == Err(BinPcsError::Size)` in `pcs.rs`). -/
theorem infeasible_binPcs_qrom128_from_60 (bitVars queries : Nat) (h60 : 60 ≤ bitVars) :
    let p : BinPcsSpec := ⟨bitVars, 2, 3, queries⟩
    ¬ (qromEnvelope p.challengeRounds (binPcsRbrError p 1) ≤ Frac.twoNeg 128) := by
  intro p
  have hd0 : 2 ^ 56 ≤ 2 ^ p.d0 := by
    show 2 ^ 56 ≤ 2 ^ (bitVars - 6 + 2)
    exact Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (by omega)
  have h1 : (⟨2 ^ 56, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤
      ⟨2 ^ p.d0, binPcsFieldSize, binPcsFieldSize_pos⟩ := by
    rw [Frac.le_def]
    exact Nat.mul_le_mul_right _ hd0
  have hrbrFloor : (⟨2 ^ 56, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrError p 1 :=
    Frac.le_trans h1 (le_binPcsRbrError_mca p 1)
  have henvFloor : qromEnvelope 0 ⟨2 ^ 56, binPcsFieldSize, binPcsFieldSize_pos⟩ ≤
      qromEnvelope p.challengeRounds (binPcsRbrError p 1) :=
    qromEnvelope_mono (Nat.zero_le _) hrbrFloor
  intro hle
  exact Frac.not_le_of_lt (of_decide_eq_true qrom_floor_check) (Frac.le_trans henvFloor hle)

/--
info: [IACR-AUDIT PASS] Dsig.Spine.binPcs_opening_sound | axioms: std | vacuity: clean | prop_hyps: 10 | pred_hyps: [Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Piop.UniPoly.eval, Dsig.Spine.BCIKS20_UniqueDecodingBaseFoldSound, Dsig.Spine.BinPcsShape.totalFolds, Dsig.Spine.BinPcsShape.wordVars, Dsig.Spine.Claim.Holds, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, param:Gring, param:Tsum, param:baseFoldAccepts, param:finalEval, param:merkleCollision, param:trueFinal, param:trueP, param:wEval, param:wTable]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_qrom128_sound | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_classical128_sound | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.infeasible_binPcs_qrom128_from_60 | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  binPcs_opening_sound,
  uniform_binPcs_qrom128_sound,
  uniform_binPcs_classical128_sound,
  infeasible_binPcs_qrom128_from_60
]

end Uniform

end Dsig.Spine
