import Dsig.Category.HypergraphOptic
import Dsig.Piop.TwistSumcheck
import Dsig.Crypto.RingSwitchSubfield
import Dsig.ConcreteSecurity.Counting
import Dsig.ConcreteSecurity.Frac
import Dsig.ConcreteSecurity.BinPcsAffine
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
* `subfield_johnson_boundary_obstruction`: on additive `GF(2^64)` subspaces, a word at the
  Johnson distance can have two codewords there and scalar combinations without correlated
  agreement (the subfield-domain barrier of Dao–Kominers–Thaler–Zheng, ePrint 2026/2424).
* `affine_sumcheck_sound`: the affine-fold sum-check of `BinPcs`, whose fold rounds draw a pair
  `(alpha, beta)` and update the claim to `q(alpha) + beta e(alpha)`, accepts a false claim on at
  most `2 N / |S|` of its coin tuples (a bivariate total-degree-`2` test per round, counted by
  `rbr_count`).
* `binPcs_opening_sound`, `zkBitPcs_opening_sound`, & `spine_binPcs_sound`: round-by-round
  soundness of `BinPcs` (`crates/dsig-binfield/src/pcs.rs`) and `ZkBitPcs` (`zk_bitpcs.rs`) over
  `GF2_64` and a challenge field `F` (`Dsig.BinField.ChallengeField`: `bin320 = GF(2^320)` for
  the strict tiers, `bin192 = GF(2^192)` for Everyday80, the field the Rust `pcs.rs` is generic
  over) — 64-lane column check, `η` batching, 64×`F.bits` `GF2_64` bit-transposition and `α`
  ring-switching (`RingSwitchSubfield`), the affine-fold sum-check, lockstep BaseFold with the
  affine combiner of `[CWYZ26]` analysed inside the Johnson radius (`CWYZ26_AffineBaseFoldSound`)
  and trajectory query counting (`fiber_queries_agreement_le`). The committed word may have a list
  of close polynomials; the opening is stated for that list (`BinPcsMember`): when every member
  fails some claim, the verifier accepts on at most
  `l (K - 1 + (F.bits - 1) + 2 w)/q + mca_F/q^2 + theta^t`, `q = 2^F.bits`
  (`binPcsSoundnessError`). The bit-level definitions (`extBit`, `packedRow`, `ofLimb0`) are over
  any `K m`, and the tables (`committedBitTable`, `laneDot`, `combinedProverLane`) over any ring,
  so the compiled receivers at `GF(2^320)` use them unchanged. -/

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

section WordClaims

variable {R : Type}

/-- A claim on the committed words: terms `(index, weight)` and the claimed value
`Σ_j weight_j · P(index_j)` (`UniformZkByteVerify.WordClaim`). -/
abbrev WordClaimOn (R : Type) := List (Nat × R) × R

/-- `η^K` as the verifier forms it: `(List.range K).foldl (· * η) 1`. -/
def etaPow [CommRingOps R] (η : R) (K : Nat) : R := (List.range K).foldl (fun p _ => mul p η) one

/-- `x + η^K v` with a word claim's value `v`, `x` without one: the batch of `K` claims extended
by the word claim at the next power of `η`. -/
def withWord [CommRingOps R] (K : Nat) (η x : R) : Option R → R
  | none => x
  | some v => add x (mul (etaPow η K) v)

/-- `1` with a word claim, `0` without. -/
def wordCount {α : Type} : Option α → Nat
  | none => 0
  | some _ => 1

theorem etaPow_succ [LawfulCommRing R] (η : R) (K : Nat) : etaPow η (K + 1) = mul (etaPow η K) η := by
  unfold etaPow
  rw [List.range_succ, List.foldl_append]
  rfl

theorem rlc_append_single [LawfulCommRing R] (η x : R) : ∀ l : List R,
    rlc η (l ++ [x]) = add (rlc η l) (mul (etaPow η l.length) x)
  | [] => by
    show add x (mul η zero) = add zero (mul one x)
    rw [mul_zero, add_zero, zero_add, one_mul]
  | y :: l => by
    have ih := rlc_append_single η x l
    unfold rlc at ih ⊢
    show add y (mul η (UniPoly.evalCoeffs (l ++ [x]) η)) =
      add (add y (mul η (UniPoly.evalCoeffs l η))) (mul (etaPow η (l.length + 1)) x)
    rw [ih, etaPow_succ]
    field_alg

theorem add_cancel_right' [LawfulCommRing R] {a b x : R} (h : add a x = add b x) : a = b := by
  have h1 : a = sub (add a x) x := by field_alg
  rw [h1, h]; field_alg

end WordClaims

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

/-- **BaseFold trajectory query soundness at agreement `theta = c / 2^20`.** If at most a
`c / 2^20` fraction of the `D` stage-0 fibers pass fold-consistency and final-codeword checks
(`goodFib`), then of the `D^q` length-`q` query tuples at most `(c / 2^20)^q · D^q` pass every
query. -/
theorem fiber_queries_agreement_le (D c q : Nat) (goodFib : Nat → Bool)
    (hgood : (List.range D).countP goodFib * 2 ^ 20 ≤ c * D) :
    ((Dsig.ConcreteSecurity.words D q).countP fun w => w.all goodFib) * (2 ^ 20) ^ q
      ≤ c ^ q * D ^ q := by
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

/-- The committed bit table `m : List Bool → R` (`R` the challenge field) encoded by packed 64-bit
`GF2_64` words: low 6 bits select lane `u < 64`, remaining bits select word `y`
(`crates/dsig-binfield/src/pcs.rs:11`). -/
def committedBitTable {R : Type} [CommRingOps R] (wTable : Nat → GF2_64) (bs : List Bool) : R :=
  bit ((wTable (bitsNat (bs.drop 6))).val.testBit (bitsNat (bs.take 6)))

/-- True lane evaluation `s_u = m~(u, z_hi)` (`pcs.rs:671`, `zk_bitpcs.rs:210`). -/
def trueLane {R : Type} [CommRingOps R] (wTable : Nat → GF2_64) (zHi : List R) (u : Nat) : R :=
  mle zHi (fun bsHi => bit ((wTable (bitsNat bsHi)).val.testBit u))

/-- Verifier column check inner product `Σ_{u < 64} eq(z_lo, u) · s_u` (`pcs.rs:911`, `zk_bitpcs.rs:256`). -/
def laneDot {R : Type} [CommRingOps R] (zLo : List R) (s : Nat → R) : R :=
  mle zLo (fun bsLo => s (bitsNat bsLo))

/-- **Multilinear lane decomposition.** At any point `z` of length `≥ 6`, `m~(z)` equals the
column-check inner product of `z[..6]` with the 64 true lanes at `z[6..]`. -/
theorem mle_committedBitTable_eq_laneDot {R : Type} [CommRingOps R] (wTable : Nat → GF2_64)
    (z : List R) (hz : 6 ≤ z.length) :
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
theorem exists_bad_lane_of_false_claim {R : Type} [CommRingOps R] (wTable : Nat → GF2_64)
    (z : List R) (v : R) (s : Nat → R) (hz : 6 ≤ z.length)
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

theorem trueLane_eq_rsum {R : Type} [LawfulIntegralDomain R] (wTable : Nat → GF2_64) (zHi : List R)
    (u : Nat) :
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

/-- Bit `k < 64 deg m` (`limb = k / 64`, `off = k % 64`) of an element of `K m`: of a challenge
field element, `k < F.bits`. -/
def extBit {m : Modulus GF2_64} (a : K m) (k : Nat) : Bool :=
  ((coeff a.1 (k / 64)).val).testBit (k % 64)

theorem coeff_replicate_zero (l : Nat) : ∀ d : Nat, coeff (List.replicate d (zero : GF2_64)) l = zero
  | 0 => coeff_nil l
  | d + 1 => by cases l with
    | zero => rfl
    | succ l => exact coeff_replicate_zero l d

theorem extBit_zero {m : Modulus GF2_64} (k : Nat) : extBit (zero : K m) k = false := by
  unfold extBit
  show ((coeff (List.replicate m.low.length (zero : GF2_64)) (k / 64)).val).testBit (k % 64) = false
  rw [coeff_replicate_zero]
  exact Nat.zero_testBit (k % 64)

theorem extBit_add {m : Modulus GF2_64} (a b : K m) (k : Nat) :
    extBit (add a b) k = xor (extBit a k) (extBit b k) := by
  unfold extBit
  show ((coeff (padd a.1 b.1) (k / 64)).val).testBit (k % 64) = _
  rw [coeff_padd]
  exact Nat.testBit_xor _ _ _

theorem extBit_ind_mul {F : ChallengeField} (bit : Bool) (x : F.E) (k : Nat) :
    extBit (mul (ind bit) x) k = (bit && extBit x k) := by
  cases bit
  · show extBit (mul zero x) k = false
    rw [zero_mul, extBit_zero]
  · show extBit (mul one x) k = (true && extBit x k)
    rw [one_mul, Bool.true_and]

/-- Equality of all `64 deg m` `GF(2)`-bits implies equality in `K m`. -/
theorem extBit_inj {m : Modulus GF2_64} {a b : K m}
    (h : ∀ k, k < 64 * m.low.length → extBit a k = extBit b k) : a = b := by
  apply K.ext
  apply eq_of_peq_of_length_eq (a.2.trans b.2.symm)
  intro l
  by_cases hl : l < m.low.length
  · apply GF2_64.ext
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 64
    · have hk : 64 * l + t < 64 * m.low.length := by omega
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
  · have hla : a.1.length ≤ l := by rw [a.2]; omega
    have hlb : b.1.length ≤ l := by rw [b.2]; omega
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

/-- Row `k < F.bits` packed by the `BinPcs` / `ZkBitPcs` verifier from 64 combined lanes
(`pcs.rs:933-938`). -/
def packedRow {m : Modulus GF2_64} (s : Nat → K m) (k : Nat) : GF2_64 :=
  ⟨packBits 64 (fun u => extBit (s u) k), packBits_lt 64 _⟩

theorem ofLimb0_inj {m : Modulus GF2_64} {a b : GF2_64} (h : (ofLimb0 a : K m) = ofLimb0 b) :
    a = b :=
  List.head_eq_of_cons_eq (congrArg Subtype.val h)

theorem extBit_ofLimb0 {m : Modulus GF2_64} (c : GF2_64) (u : Nat) :
    extBit (ofLimb0 c : K m) u = (decide (u < 64) && c.val.testBit u) := by
  unfold extBit
  rw [coeff_ofLimb0]
  by_cases hu : u < 64
  · have hd : u / 64 = 0 := by omega
    have hm : u % 64 = u := by omega
    rw [ite_eq_left hd, hm]; simp only [hu, decide_true, Bool.true_and]
  · rw [ite_eq_right (by omega)]
    simp only [hu, decide_false, Bool.false_and]
    exact Nat.zero_testBit (u % 64)

/-- **64×`F.bits` Bit-Transposition Identity.** Packing bit `k` across the 64 lanes
`u ↦ Σ_{y < Y} [word_bit(y, u)] w_y` produces `row Y (fun k y => extBit (w y) k) (ofLimb0 ∘ wTable) k`. -/
theorem packedRow_eq_ring_row (F : ChallengeField) (wTable : Nat → GF2_64) (w : Nat → F.E) (k : Nat) :
    ∀ Y : Nat,
      (ofLimb0 (packedRow (fun u => rsum Y (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) k) :
          F.E) =
        row Y (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k
  | 0 => by
    apply extBit_inj
    intro t _
    rw [extBit_ofLimb0]
    show (decide (t < 64) && (packedRow (fun _ => zero) k).val.testBit t) = extBit zero t
    simp only [packedRow, packBits_testBit, extBit_zero, Bool.and_false]
  | Y + 1 => by
    have ih := packedRow_eq_ring_row F wTable w k Y
    have hstepR : row (Y + 1) (fun k' y => extBit (w y) k') (fun y => (ofLimb0 (wTable y) : F.E)) k =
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
at most `F.bits - 1` challenges `α ∈ F.elems` pass `sigma(α) = query(α)`: `319` at `bin320`,
`191` at `bin192`. -/
theorem binPcs_ring_switch_sound (F : ChallengeField) (wordVars : Nat) (wTable : Nat → GF2_64)
    (w : Nat → F.E) (combS : Nat → F.E)
    (hbad : ∃ u : Nat, u < 64 ∧
      combS u ≠ rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) :
    (F.elems.filter fun α =>
      decide (sigma F.bits (fun k => ofLimb0 (packedRow combS k)) α =
        query F.bits (2 ^ wordVars) (fun k y => extBit (w y) k) (fun y => ofLimb0 (wTable y)) α)).length
      ≤ F.bits - 1 := by
  obtain ⟨u, hu, hne⟩ := hbad
  have hbits := F.bits_eq
  have hk : ∃ k : Nat, k < F.bits ∧
      extBit (combS u) k ≠
        extBit (rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y)) : F.E) k := by
    refine Classical.byContradiction fun hno => hne (extBit_inj fun k hk => ?_)
    exact Classical.byContradiction fun hne' => hno ⟨k, by omega, hne'⟩
  obtain ⟨k, hk320, hbit⟩ := hk
  have hrowNe : (ofLimb0 (packedRow combS k) : F.E) ≠
      row (2 ^ wordVars) (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k := by
    rw [← packedRow_eq_ring_row F wTable w k (2 ^ wordVars)]
    intro heq
    have hv := congrArg GF2_64.val (ofLimb0_inj heq)
    have ht := congrArg (fun n => n.testBit u) hv
    simp only [packedRow, packBits_testBit, hu, decide_true, Bool.true_and] at ht
    exact hbit ht
  rcases ring_switch_sound F (2 ^ wordVars) (fun k' y => extBit (w y) k')
      (fun y => ofLimb0 (wTable y)) (packedRow combS) with hall | hcnt
  · have hkEq : ofLimb0 (packedRow combS k) =
        row (2 ^ wordVars) (fun k' y => extBit (w y) k') (fun y => ofLimb0 (wTable y)) k :=
      hall k hk320
    exact absurd hkEq hrowNe
  · exact hcnt

/-- At `bin320` the ring switch is the statement over `GF(2^320)`: at most `319` of the `2^320`
challenges. -/
example (wordVars : Nat) (wTable : Nat → GF2_64) (w combS : Nat → BinExt320)
    (hbad : ∃ u : Nat, u < 64 ∧
      combS u ≠ rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) :
    (BinExt320.elems.filter fun α =>
      decide (sigma 320 (fun k => ofLimb0 (packedRow combS k)) α =
        query 320 (2 ^ wordVars) (fun k y => extBit (w y) k) (fun y => ofLimb0 (wTable y)) α)).length
      ≤ 319 :=
  binPcs_ring_switch_sound bin320 wordVars wTable w combS hbad

/-- At `bin192`: at most `191` of the `2^192` challenges. -/
example (wordVars : Nat) (wTable : Nat → GF2_64) (w combS : Nat → K192)
    (hbad : ∃ u : Nat, u < 64 ∧
      combS u ≠ rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) :
    (K192.elems.filter fun α =>
      decide (sigma 192 (fun k => ofLimb0 (packedRow combS k)) α =
        query 192 (2 ^ wordVars) (fun k y => extBit (w y) k) (fun y => ofLimb0 (wTable y)) α)).length
      ≤ 191 :=
  binPcs_ring_switch_sound bin192 wordVars wTable w combS hbad

section WordBits

variable {m : Modulus GF2_64}

/-- The true value of the word claim with terms `terms` on the committed words `wTable`:
`Σ_j weight_j · ofLimb0 (wTable index_j)`. -/
def wordTrue (wTable : Nat → GF2_64) (terms : List (Nat × K m)) : K m :=
  terms.foldl (fun acc t => add acc (mul t.2 (ofLimb0 (wTable t.1)))) zero

/-- The element of `K m` whose bit `u < 64` alone is set (lane `u`'s place in a packed row). -/
def laneBasis (u : Nat) : K m := ofLimb0 ⟨packBits 64 (fun v => decide (v = u)), packBits_lt 64 _⟩

theorem one_eq_ofLimb0 : (one : K m) = ofLimb0 one := by
  apply K.ext
  show modg m.low [one] = one :: List.replicate (m.low.length - 1) zero
  have hpos := m.pos
  rw [modg_congr m (q := one :: List.replicate (m.low.length - 1) zero) (fun n => ?_),
    modg_self m _ (by rw [List.length_cons, List.length_replicate]; omega)]
  cases n with
  | zero => rfl
  | succ n => exact (coeff_nil n).trans (coeff_replicate_zero n _).symm

theorem extBit_ind {F : ChallengeField} (b : Bool) (k : Nat) :
    extBit (ind b : F.E) k = (b && decide (k = 0)) := by
  cases b
  · exact extBit_zero k
  · show extBit (one : F.E) k = _
    rw [one_eq_ofLimb0, extBit_ofLimb0]
    show (decide (k < 64) && (1 : Nat).testBit k) = (true && decide (k = 0))
    by_cases hk : k = 0
    · subst hk; rfl
    · have h1 : (1 : Nat).testBit k = false := by
        exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hk)
      simp [hk, h1]

theorem extBit_laneBasis (u t : Nat) :
    extBit (laneBasis u : K m) t = (decide (t < 64) && (decide (t < 64) && decide (t = u))) := by
  unfold laneBasis
  rw [extBit_ofLimb0]
  show (decide (t < 64) && (packBits 64 fun v => decide (v = u)).testBit t) = _
  rw [packBits_testBit]

theorem packedRow_add (s t : Nat → K m) (k : Nat) :
    packedRow (fun u => add (s u) (t u)) k = add (packedRow s k) (packedRow t k) := by
  apply GF2_64.ext
  rw [GF2_64.add_val]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [packedRow, packBits_testBit, Nat.testBit_xor, extBit_add]
  cases decide (j < 64) <;> rfl

theorem ofLimb0_add' (a b : GF2_64) : (ofLimb0 (add a b) : K m) = add (ofLimb0 a) (ofLimb0 b) := by
  apply extBit_inj
  intro k _
  rw [extBit_add, extBit_ofLimb0, extBit_ofLimb0, extBit_ofLimb0, GF2_64.add_val, Nat.testBit_xor]
  cases decide (k < 64) <;> rfl

end WordBits

/-- An element whose bits `1 .. bits - 1` are clear is `0` or `1`. -/
theorem eq_ind_of_extBit {F : ChallengeField} (x : F.E)
    (h : ∀ k, 0 < k → k < F.bits → extBit x k = false) : x = ind (extBit x 0) := by
  apply extBit_inj
  intro k hk
  rw [extBit_ind]
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [h k (by omega) (by rw [F.bits_eq]; exact hk)]; simp [h0]

theorem extBit_rsum_laneBasis {F : ChallengeField} (x : Nat → F.E)
    (h : ∀ u, u < 64 → x u = ind (extBit (x u) 0)) (t : Nat) :
    ∀ n, n ≤ 64 → extBit (rsum n (fun u => mul (laneBasis u) (x u)) : F.E) t =
      (decide (t < n) && extBit (x t) 0)
  | 0, _ => by
    show extBit (zero : F.E) t = _
    rw [extBit_zero]; simp
  | n + 1, hn => by
    show extBit (add (rsum n _) (mul (laneBasis n) (x n))) t = _
    rw [extBit_add, extBit_rsum_laneBasis x h t n (by omega), h n (by omega), mul_comm, extBit_ind_mul,
      extBit_laneBasis]
    by_cases htn : t = n
    · subst htn
      simp [show t < 64 by omega]
    · by_cases htl : t < n
      · simp [htl, htn, show t < n + 1 by omega]
      · simp [htl, htn, show ¬ t < n + 1 by omega]

/-- **A packed row of `0`/`1` lanes is linear in the lanes**: `ofLimb0` of row `0` of lanes `x_u ∈
{0, 1}` is `Σ_u laneBasis u · x_u`. -/
theorem ofLimb0_packedRow_zero {F : ChallengeField} (x : Nat → F.E)
    (h : ∀ u, u < 64 → x u = ind (extBit (x u) 0)) :
    (ofLimb0 (packedRow x 0) : F.E) = rsum 64 (fun u => mul (laneBasis u) (x u)) := by
  apply extBit_inj
  intro t _
  rw [extBit_rsum_laneBasis x h t 64 (Nat.le_refl _), extBit_ofLimb0]
  simp only [packedRow, packBits_testBit]
  cases decide (t < 64) <;> rfl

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


/-- Shape of a `BinPcs` opening (`BinPcsParams`, `crates/dsig-binfield/src/pcs.rs`): rate
`2^-logInvRate`, a fold per stage (`folds`, stage `0` first), `2^finalVars` low final
coefficients, the proximity witness (query agreement `agreement / 2^20` and the interpolation pair
`(mcaM, mcaD)` with which `[CWYZ26]` Theorem 4.10 holds at every fold) and the query count. The
opening's model below reads the shape through `wordVars` (the sum-check's rounds), `totalFolds`
(its first rounds, whose challenge pairs also fold the code), `numFibers` (the stage-`0` fibers
the queries index), and the accounting of `Dsig.ConcreteSecurity.BinPcsAffine` at the witness:
`listBound` (the most list members a committed word can have) and `mcaNum` (the folds' MCA errors
sum to at most `mcaNum / q^2`). -/
structure BinPcsShape where
  bitVars : Nat
  logInvRate : Nat
  folds : List Nat
  finalVars : Nat
  agreement : Nat
  mcaM : Nat
  mcaD : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace BinPcsShape

def wordVars (s : BinPcsShape) : Nat := s.bitVars - 6
def totalFolds (s : BinPcsShape) : Nat := s.wordVars - s.finalVars
def d0 (s : BinPcsShape) : Nat := s.wordVars + s.logInvRate
def numFibers (s : BinPcsShape) : Nat := 2 ^ (s.d0 - s.folds.headD 0)
/-- `eta`, `alpha`, a round per variable of the opening's sum-check (a fold round's
`(alpha, beta)` is one round), one per tree, the query challenge and one more
(`BinPcsParams::challenge_rounds_of` without grinding). -/
def challengeRounds (s : BinPcsShape) : Nat := 4 + s.wordVars + s.folds.length

/-- The proximity analysis at the shape's witness (`accounting::proximity`): `(l, mca)`. -/
def proximity (s : BinPcsShape) : Option (Nat × Nat) :=
  Dsig.ConcreteSecurity.BinPcsAffine.proximity s.wordVars s.logInvRate s.finalVars s.agreement s.mcaM s.mcaD

/-- `l`, `[CWYZ26]` Lemma 3.2 at level `0` (`0` when the analysis fails). -/
def listBound (s : BinPcsShape) : Nat :=
  match s.proximity with
  | some (l, _) => l
  | none => 0

/-- `sum_j N_j`, Theorem 4.10's bound (4.13) at every fold times `q^2`, at `q = 2^320` (`0` when
the analysis fails). -/
def mcaNum (s : BinPcsShape) : Nat :=
  match s.proximity with
  | some (_, mca) => mca
  | none => 0

/-- The proximity analysis with Theorem 4.10's numerators taken at `q = 2^b`
(`BinPcsAffine.mcaSumAt`): the list bound `l` (its hypotheses do not involve `q`) and `mca_b`. -/
def proximityAt (s : BinPcsShape) (b : Nat) : Option (Nat × Nat) :=
  match s.proximity with
  | none => none
  | some (l, _) => (Dsig.ConcreteSecurity.BinPcsAffine.mcaSumAt b s.wordVars s.logInvRate s.finalVars
      s.agreement s.mcaM s.mcaD).map fun mca => (l, mca)

/-- `sum_j N_j` at `q = 2^b`, the folds' MCA numerator over a field of `b` bits (`0` when the
analysis fails). -/
def mcaNumAt (s : BinPcsShape) (b : Nat) : Nat :=
  match s.proximityAt b with
  | some (_, mca) => mca
  | none => 0

theorem proximityAt_320 (s : BinPcsShape) : s.proximityAt 320 = s.proximity := by
  unfold proximityAt
  cases hp : s.proximity with
  | none => rfl
  | some lm =>
    obtain ⟨l, mca⟩ := lm
    simp only
    rw [Dsig.ConcreteSecurity.BinPcsAffine.mcaSumAt_320]
    unfold proximity Dsig.ConcreteSecurity.BinPcsAffine.proximity at hp
    split at hp
    · cases hp
    · split at hp
      · rename_i l' mca' _ hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        rw [hm]; rfl
      · cases hp

/-- Where the analysis holds, it holds at every width with the same list bound. -/
theorem proximityAt_eq_some (s : BinPcsShape) (b : Nat) {l mca : Nat}
    (hp : s.proximity = some (l, mca)) : s.proximityAt b = some (l, s.mcaNumAt b) := by
  have hsum : (Dsig.ConcreteSecurity.BinPcsAffine.mcaSum s.wordVars s.logInvRate s.finalVars
      s.agreement s.mcaM s.mcaD).isSome = true := by
    unfold proximity Dsig.ConcreteSecurity.BinPcsAffine.proximity at hp
    split at hp
    · cases hp
    · split at hp
      · rename_i l' mca' _ hm
        rw [hm]; rfl
      · cases hp
  have hat := Dsig.ConcreteSecurity.BinPcsAffine.mcaSumAt_isSome b s.wordVars s.logInvRate s.finalVars
    s.agreement s.mcaM s.mcaD
  rw [hsum] at hat
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hat
  have h1 : s.proximityAt b = some (l, x) := by
    unfold proximityAt; rw [hp]; simp only [hx]; rfl
  unfold mcaNumAt; rw [h1]

/-- At `320` bits the numerator is `mcaNum`. -/
theorem mcaNumAt_320 (s : BinPcsShape) : s.mcaNumAt 320 = s.mcaNum := by
  unfold mcaNumAt mcaNum; rw [proximityAt_320]

end BinPcsShape

/-! ### The affine-fold sum-check

A fold round of `BinPcs` sends `(q, e)` with `deg q ≤ 2`, `deg e ≤ 1` (`pcs.rs` sends `(c0, c2)`
and `(e0, e1)`; the verifier derives `c1 = claim + c2`, so `q(0) + q(1) = claim` by construction),
draws `(alpha, beta)` and continues with `q(alpha) + beta e(alpha)` (`fold_challenge`). A tail
round sends `q`, draws `r` and continues with `q(r)` (`sumcheck_challenge`). The model draws a pair
in every round; a tail round ignores the second coordinate. -/

section AffineSumcheck

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The claim after a round with coin `(a, b)`: `q(a) + b e(a)` in a fold round, `q(a)` in a tail
round. -/
def affNext (fold : Bool) (q e : UniPoly R) (a b : R) : R :=
  if fold then add (q.eval a) (mul b (e.eval a)) else q.eval a

/-- A round's checks: `deg q ≤ 2`, in a fold round `deg e ≤ 1`, and `q(0) + q(1) = claim`. -/
def affOk (fold : Bool) (q e : UniPoly R) (c : R) : Bool :=
  decide (q.coeffs.length ≤ 3) && (!fold || decide (e.coeffs.length ≤ 2)) &&
    decide (add (q.eval zero) (q.eval one) = c)

theorem affOk_spec {fold : Bool} {q e : UniPoly R} {c : R} (h : affOk fold q e c = true) :
    q.coeffs.length ≤ 3 ∧ (fold = true → e.coeffs.length ≤ 2) ∧ add (q.eval zero) (q.eval one) = c := by
  simp only [affOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun hf => ?_, h3⟩
  rcases h2 with h2 | h2
  · rw [hf] at h2; exact absurd h2 (by decide)
  · exact h2

/-- Run the verifier's round checks along the coin pairs `rs` (`folds` fold rounds first). `P pref`
is the prover's message after `pref`; the result is the claim left for the final check, or `none`. -/
def affRun (P : List (R × R) → UniPoly R × UniPoly R) (folds : Nat) :
    List (R × R) → R → List (R × R) → Option R
  | _, c, [] => some c
  | pref, c, x :: rs =>
    if affOk (decide (pref.length < folds)) (P pref).1 (P pref).2 c = true then
      affRun P folds (pref ++ [x]) (affNext (decide (pref.length < folds)) (P pref).1 (P pref).2 x.1 x.2) rs
    else none

/-- One more round at the end of a run. -/
def affStep (P : List (R × R) → UniPoly R × UniPoly R) (folds : Nat) (pref : List (R × R))
    (x : R × R) : Option R → Option R
  | none => none
  | some c =>
    if affOk (decide (pref.length < folds)) (P pref).1 (P pref).2 c = true then
      some (affNext (decide (pref.length < folds)) (P pref).1 (P pref).2 x.1 x.2)
    else none

theorem affRun_snoc (P : List (R × R) → UniPoly R × UniPoly R) (folds : Nat) (x : R × R) :
    ∀ (rs pref : List (R × R)) (c : R),
      affRun P folds pref c (rs ++ [x]) = affStep P folds (pref ++ rs) x (affRun P folds pref c rs)
  | [], pref, c => by
    simp only [List.nil_append, List.append_nil, affRun, affStep]
  | y :: rs, pref, c => by
    simp only [List.cons_append, affRun]
    by_cases h : affOk (decide (pref.length < folds)) (P pref).1 (P pref).2 c = true
    · simp only [h, ↓reduceIte]
      rw [affRun_snoc P folds x rs (pref ++ [y]), List.append_assoc, List.singleton_append]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- The state after `pref`: every check so far passed and the claim is the true partial sum. -/
def affLive (P : List (R × R) → UniPoly R × UniPoly R) (folds : Nat) (Tsum : List (R × R) → R)
    (claim : R) (pref : List (R × R)) : Bool :=
  decide (affRun P folds [] claim pref = some (Tsum pref))

/-- Filtering pairs: the count over `S × S` is the sum over the first coordinate. -/
theorem length_filter_coinPairs {A : Type} (S : List A) (p : A × A → Bool) :
    ((coinPairs S S).filter p).length = (S.map fun a => (S.filter fun b => p (a, b)).length).sum := by
  unfold coinPairs
  rw [length_filter_flatMap]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [List.filter_map, List.length_map]
  rfl

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem sum_le_of_roots (S : List R) (root : R → Bool) (f : R → Nat) (nRoots B : Nat)
    (hroots : (S.filter root).length ≤ nRoots)
    (hA : ∀ a, a ∈ S → f a ≤ S.length) (hB : ∀ a, a ∈ S → root a = false → f a ≤ B) :
    (S.map f).sum ≤ nRoots * S.length + S.length * B := by
  have h := sum_split S root f S.length B 1 hA (fun a ha hr => by rw [Nat.mul_one]; exact hB a ha hr)
  rw [Nat.mul_one, Nat.mul_one] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hroots) _)

/-- **One affine round.** `(q, e)` is the prover's message and `(Q, E)` the true one; if `q` passes
the sum check against a claim the true `Q` does not sum to, then at most `2 |S|` coin pairs of
`S × S` make the next claims agree: `q - Q` is a nonzero polynomial of degree `≤ 2`; in a fold
round, for each `a` with `(e - E)(a) ≠ 0` at most one `b` solves `(q - Q)(a) + b (e - E)(a) = 0`,
and `e - E` is either zero (then only the `≤ 2` roots of `q - Q` count, with every `b`) or nonzero
of degree `≤ 1` (one root `a`, with every `b`). -/
theorem affine_round_agree_le (S : List R) (hS : S.Nodup) (fold : Bool) (q e Q E : UniPoly R) (c : R)
    (hq : q.coeffs.length ≤ 3) (hQ : Q.coeffs.length ≤ 3)
    (he : fold = true → e.coeffs.length ≤ 2) (hE : fold = true → E.coeffs.length ≤ 2)
    (hc : add (q.eval zero) (q.eval one) = c) (hT : add (Q.eval zero) (Q.eval one) ≠ c) :
    ((coinPairs S S).filter fun x => decide (affNext fold q e x.1 x.2 = affNext fold Q E x.1 x.2)).length
      ≤ 2 * S.length := by
  have hDlen : (q.sub Q).coeffs.length ≤ 2 + 1 := by
    have := UniPoly.subCoeffs_length_le q.coeffs Q.coeffs
    show (UniPoly.subCoeffs q.coeffs Q.coeffs).length ≤ 2 + 1
    omega
  have hDnz : ∃ c ∈ (q.sub Q).coeffs, c ≠ zero := by
    cases hb : (q.sub Q).coeffs.all (fun c => decide (c = zero)) with
    | false => exact exists_ne_zero_of_all_false _ hb
    | true =>
      exfalso
      have hz : ∀ x, q.eval x = Q.eval x := fun x => by
        apply LawfulCommRing.eq_of_sub_eq_zero
        rw [← UniPoly.eval_sub]
        exact UniPoly.evalCoeffs_eq_zero_of_all_zero x _
          (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))
      exact hT (by rw [← hz, ← hz]; exact hc)
  let rootD : R → Bool := fun a => decide ((q.sub Q).eval a = zero)
  have hDroots : (S.filter rootD).length ≤ 2 := schwartzZippel_roots_le_deg 2 (q.sub Q) S hS hDlen hDnz
  have hDeval : ∀ a, (q.sub Q).eval a = sub (q.eval a) (Q.eval a) := fun a => UniPoly.eval_sub q Q a
  -- A non-root of `q - Q` with the same `e`-values contributes nothing.
  have hnoD : ∀ a, rootD a = false → q.eval a ≠ Q.eval a := by
    intro a ha heq
    have : (q.sub Q).eval a = zero := by rw [hDeval, heq, LawfulCommRing.sub_self]
    simp [rootD, this] at ha
  rw [length_filter_coinPairs]
  have hle : ∀ a, (S.filter fun b => decide (affNext fold q e a b = affNext fold Q E a b)).length ≤ S.length :=
    fun a => List.length_filter_le _ _
  -- The case where the next claims depend on `a` only through `q - Q`.
  have hroots_only : (∀ a b, affNext fold q e a b = affNext fold Q E a b → q.eval a = Q.eval a) →
      (S.map fun a => (S.filter fun b => decide (affNext fold q e a b = affNext fold Q E a b)).length).sum
        ≤ 2 * S.length := by
    intro honly
    have h := sum_le_of_roots S rootD
      (fun a => (S.filter fun b => decide (affNext fold q e a b = affNext fold Q E a b)).length) 2 0 hDroots
      (fun a _ => hle a)
      (fun a _ hr => by
        have hn := hnoD a hr
        have h0 : (S.filter fun b => decide (affNext fold q e a b = affNext fold Q E a b)) = [] :=
          List.filter_eq_nil_iff.mpr fun b _ hb => hn (honly a b (of_decide_eq_true hb))
        rw [h0]; exact Nat.le_refl _)
    rw [Nat.mul_zero, Nat.add_zero] at h
    exact h
  cases fold with
  | false => exact hroots_only fun a b h => h
  | true =>
    have hGlen : (e.sub E).coeffs.length ≤ 1 + 1 := by
      have := UniPoly.subCoeffs_length_le e.coeffs E.coeffs
      have h1 := he rfl
      have h2 := hE rfl
      show (UniPoly.subCoeffs e.coeffs E.coeffs).length ≤ 1 + 1
      omega
    have hGeval : ∀ a, (e.sub E).eval a = sub (e.eval a) (E.eval a) := fun a => UniPoly.eval_sub e E a
    cases hb : (e.sub E).coeffs.all (fun c => decide (c = zero)) with
    | true =>
      -- `e = E` everywhere: the `b`-terms cancel.
      have hz : ∀ a, e.eval a = E.eval a := fun a => by
        apply LawfulCommRing.eq_of_sub_eq_zero
        rw [← hGeval]
        exact UniPoly.evalCoeffs_eq_zero_of_all_zero a _
          (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))
      refine hroots_only fun a b h => ?_
      simp only [affNext, ↓reduceIte, hz a] at h
      exact LawfulCommRing.add_right_cancel h
    | false =>
      have hGnz := exists_ne_zero_of_all_false _ hb
      let rootG : R → Bool := fun a => decide ((e.sub E).eval a = zero)
      have hGroots : (S.filter rootG).length ≤ 1 := schwartzZippel_roots_le_deg 1 (e.sub E) S hS hGlen hGnz
      have h := sum_le_of_roots S rootG
        (fun a => (S.filter fun b => decide (affNext true q e a b = affNext true Q E a b)).length) 1 1 hGroots
        (fun a _ => hle a)
        (fun a _ hr => by
          have hGa : (e.sub E).eval a ≠ zero := by simpa [rootG] using hr
          -- the agreeing `b` are the roots of `(q - Q)(a) + b (e - E)(a)`, a nonzero linear polynomial.
          let lin : UniPoly R := ⟨[(q.sub Q).eval a, (e.sub E).eval a]⟩
          have hlin : ∀ b, affNext true q e a b = affNext true Q E a b ↔ lin.eval b = zero := by
            intro b
            have hid : lin.eval b = sub (add (q.eval a) (mul b (e.eval a))) (add (Q.eval a) (mul b (E.eval a))) := by
              show UniPoly.evalCoeffs [(q.sub Q).eval a, (e.sub E).eval a] b = _
              rw [hDeval, hGeval]
              simp only [UniPoly.evalCoeffs]
              field_alg
            simp only [affNext, ↓reduceIte]
            rw [hid]
            exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
          have hroots1 := schwartzZippel_roots_le_deg 1 lin S hS (by simp [lin])
            ⟨(e.sub E).eval a, by simp [lin], hGa⟩
          refine Nat.le_trans (Nat.le_of_eq ?_) hroots1
          congr 1
          exact List.filter_congr fun b _ => decide_eq_decide.mpr (hlin b))
      have h2 : 1 * S.length + S.length * 1 = 2 * S.length := by omega
      rw [h2] at h
      exact h

/-- **The affine round's flip bound.** From a state whose claim is not the true partial sum, at most
`2 |S|` coin pairs lead to one whose claim is. `Q`, `E` are the true round polynomials, `Tsum` the
true partial sums. -/
theorem affine_flip_bound (S : List R) (hS : S.Nodup) (N folds : Nat) (Tsum : List (R × R) → R)
    (Q E : List (R × R) → UniPoly R)
    (hQ : ∀ pref, pref.length < N → (Q pref).coeffs.length ≤ 3)
    (hE : ∀ pref, pref.length < folds → (E pref).coeffs.length ≤ 2)
    (hsum : ∀ pref, pref.length < N → add ((Q pref).eval zero) ((Q pref).eval one) = Tsum pref)
    (hstep : ∀ pref x, pref.length < N →
      Tsum (pref ++ [x]) = affNext (decide (pref.length < folds)) (Q pref) (E pref) x.1 x.2)
    (P : List (R × R) → UniPoly R × UniPoly R) (claim : R) (pref : List (R × R))
    (hlen : pref.length < N) (hdead : affLive P folds Tsum claim pref = false) :
    ((coinPairs S S).filter fun x => affLive P folds Tsum claim (pref ++ [x])).length ≤ 2 * S.length := by
  have hnil : ∀ (p : R × R → Bool), (∀ x, x ∈ coinPairs S S → p x = false) →
      ((coinPairs S S).filter p).length ≤ 2 * S.length := by
    intro p hp
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by rw [hp x hx]; decide)]
    exact Nat.zero_le _
  have hstep' : ∀ x, affRun P folds [] claim (pref ++ [x])
      = affStep P folds pref x (affRun P folds [] claim pref) := fun x => by
    rw [affRun_snoc, List.nil_append]
  cases hrun : affRun P folds [] claim pref with
  | none =>
    apply hnil
    intro x _
    unfold affLive
    rw [hstep', hrun]
    exact decide_eq_false (fun h => by cases h)
  | some c =>
    have hc : c ≠ Tsum pref := by
      intro h
      unfold affLive at hdead
      rw [hrun, h] at hdead
      exact absurd hdead (by simp)
    by_cases hchk : affOk (decide (pref.length < folds)) (P pref).1 (P pref).2 c = true
    · obtain ⟨hq, he, hcs⟩ := affOk_spec hchk
      have hT : add ((Q pref).eval zero) ((Q pref).eval one) ≠ c := by
        rw [hsum pref hlen]; exact fun h => hc h.symm
      have hround := affine_round_agree_le S hS (decide (pref.length < folds)) (P pref).1 (P pref).2
        (Q pref) (E pref) c hq (hQ pref hlen) he (fun hf => hE pref (of_decide_eq_true hf)) hcs hT
      refine Nat.le_trans (length_filter_mono _ _ _ (fun x _ hx => ?_)) hround
      unfold affLive at hx
      rw [hstep', hrun] at hx
      simp only [affStep, hchk, ↓reduceIte] at hx
      have := Option.some.inj (of_decide_eq_true hx)
      exact decide_eq_true (by rw [this, hstep pref x hlen])
    · apply hnil
      intro x _
      unfold affLive
      rw [hstep', hrun]
      simp only [affStep, hchk, Bool.false_eq_true, ↓reduceIte]
      exact decide_eq_false (fun h => by cases h)

/-- **Affine sum-check soundness, by counting.** For true round polynomials `(Q, E)` of the stated
degrees whose partial sums are `Tsum`, a false initial claim, and any prover strategy `P`, the coin
tuples of `(S × S)^N` on which the run ends at the true value number at most
`N · 2 |S| · |S × S|^(N - 1)`: an accepting fraction of at most `2 N / |S|`. -/
theorem affine_sumcheck_sound (S : List R) (hS : S.Nodup) (N folds : Nat) (Tsum : List (R × R) → R)
    (Q E : List (R × R) → UniPoly R)
    (hQ : ∀ pref, pref.length < N → (Q pref).coeffs.length ≤ 3)
    (hE : ∀ pref, pref.length < folds → (E pref).coeffs.length ≤ 2)
    (hsum : ∀ pref, pref.length < N → add ((Q pref).eval zero) ((Q pref).eval one) = Tsum pref)
    (hstep : ∀ pref x, pref.length < N →
      Tsum (pref ++ [x]) = affNext (decide (pref.length < folds)) (Q pref) (E pref) x.1 x.2)
    (P : List (R × R) → UniPoly R × UniPoly R) (claim : R) (hfalse : claim ≠ Tsum []) :
    ((tuples (coinPairs S S) N).filter
        (fun rs => decide (affRun P folds [] claim rs = some (Tsum rs)))).length * (coinPairs S S).length
      ≤ N * (2 * S.length) * (coinPairs S S).length ^ N := by
  have hdead : affLive P folds Tsum claim [] = false :=
    decide_eq_false (fun h => hfalse (Option.some.inj h))
  have h := rbr_count (coinPairs S S) (affLive P folds Tsum claim) (fun _ => 2 * S.length) N
    (fun pref hlen hd => affine_flip_bound S hS N folds Tsum Q E hQ hE hsum hstep P claim pref hlen hd)
    N [] (by simp) hdead
  rw [countLive_eq_filter_length] at h
  simp only [List.length_nil] at h
  rw [degSum_const _ (2 * S.length) N 0 (fun _ _ => rfl)] at h
  simpa only [List.nil_append, List.length_nil, affLive] using h

end AffineSumcheck


/-- Combined high-variable equality weight `Σ_{i < K} η^i eq(z_{i,hi}, y)` (`pcs.rs:745`). -/
def combinedHiWeight {R : Type} [CommRingOps R] (wordVars : Nat) (claims : List (Claim R)) (η : R)
    (y : Nat) : R :=
  rlc η (claims.map fun cl => eqCube (cl.1.drop 6) (lsbBits wordVars y))

/-- Combined prover lane `u` at `η` (`pcs.rs:928`). -/
def combinedProverLane {R : Type} [CommRingOps R] (K : Nat) (laneEvals : Nat → Nat → R) (η : R)
    (u : Nat) : R :=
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

set_option exponentiation.threshold 1024

/-- **Named hypothesis (`[CWYZ26]` Theorem 4.10 at every fold, Lemma 3.2 at level `0`).**
The opening folds the committed stage-`0` oracle with the first `totalFolds` coin pairs `rFold`
of its sum-check (lockstep BaseFold with the affine combiner `A + (alpha + beta Y) B`, grouped into
stages by the shape's `folds`), and the prover then sends a final polynomial. The committed word
has the list `trueFinals` of close polynomials, given by their folds at `rFold`:

* the list has at most `p.listBound` members: a member is a polynomial of degree `≤ 2^wordVars`
  agreeing with the word on `A_L = ceil(theta n_0) - (2^(k+1) - 2)` of the `n_0 = 2^d0` points, and
  `[CWYZ26]` Lemma 3.2 bounds such polynomials by `johnsonList n_0 A_L 2^wordVars`;
* for any prover strategy `finalOf`, whenever `finalOf rFold` has the length the verifier accepts
  (`2^finalVars` low coefficients and the high one, `shapeBad`), is the fold of no member, and the
  query phase accepts, either `rFold` is bad (`badFold`, at most `mcaNumAt F.bits / q^2` of the
  `(q^2)^totalFolds` fold coins: Theorem 4.10's bound (4.13) at each fold `j`, on the code of
  degree `2^(wordVars - j)` at threshold `A_j = ceil(theta n_j) - (2^(k-j+1) - 2)`, the hypotheses
  of which `Row.meets` checks at the row), or every query lands in a set `goodFib` of at most a
  `theta = agreement / 2^20` fraction of the stage-`0` fibers (`fiber_queries_agreement_le`), up
  to a Merkle collision (`merkleCollision`).

The length premise is needed: the query phase reads the final polynomial through
`finalCodeword`, which reads a missing coefficient as zero, so it accepts a short or long final
polynomial whose coefficients agree with a member's, and without the premise the hypothesis is false
at the running query phase (`BinPcsFinalLength.unrestricted_final_refuted`).

The thresholds carry the agreement loss: Theorem 4.10's witnesses agree on all but one point of
the folded agreement set, and pulled back through the fiber maps the lost points double per level,
so level `j` loses `2^(k-j+1) - 2` points (`k = totalFolds`). The fibers are those of stage `0`,
`numFibers = 2^(d0 - folds[0])`. -/
def CWYZ26_AffineBaseFoldSound (F : ChallengeField) (p : BinPcsShape)
    (baseFoldAccepts : List (F.E × F.E) → List F.E → List Nat → Bool)
    (trueFinals : List (List (F.E × F.E) → List F.E)) (merkleCollision : Prop) :
    Prop :=
  trueFinals.length ≤ p.listBound ∧
  (¬ merkleCollision → ∀ finalOf : List (F.E × F.E) → List F.E,
    ∃ (badFold : List (F.E × F.E) → Bool)
      (goodFib : List (F.E × F.E) → Nat → Bool),
      (∀ rFold qIdx, rFold.length = p.totalFolds → (finalOf rFold).length = 2 ^ p.finalVars + 1 →
        (∀ tf ∈ trueFinals, finalOf rFold ≠ tf rFold) →
        baseFoldAccepts rFold (finalOf rFold) qIdx = true →
          badFold rFold = true ∨ qIdx.all (goodFib rFold) = true) ∧
      ((tuples (coinPairs F.elems F.elems) p.totalFolds).filter badFold).length *
          2 ^ (2 * F.bits) ≤ p.mcaNumAt F.bits * (2 ^ (2 * F.bits)) ^ p.totalFolds ∧
      ∀ rFold, badFold rFold = false →
        (List.range p.numFibers).countP (goodFib rFold) * 2 ^ 20 ≤ p.agreement * p.numFibers)

/-- `CWYZ26_AffineBaseFoldSound` is satisfiable, at every shape and for every list within the
bound: a query phase that accepts nothing meets it. -/
theorem CWYZ26_AffineBaseFoldSound_of_rejects (F : ChallengeField) (p : BinPcsShape)
    (trueFinals : List (List (F.E × F.E) → List F.E))
    (hl : trueFinals.length ≤ p.listBound) (merkleCollision : Prop) :
    CWYZ26_AffineBaseFoldSound F p (fun _ _ _ => false) trueFinals merkleCollision := by
  refine ⟨hl, fun _ _ => ?_⟩
  refine ⟨fun _ => false, fun _ _ => false, fun _ _ _ _ _ h => Bool.noConfusion h, ?_, fun _ _ => ?_⟩
  · have h0 : (tuples (coinPairs F.elems F.elems) p.totalFolds).filter
        (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ h => Bool.noConfusion h
    rw [h0, List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
  · have h0 : (List.range p.numFibers).countP (fun _ => false) = 0 :=
      List.countP_eq_zero.mpr fun _ _ h => Bool.noConfusion h
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _

/-- Size `2^bits` of a challenge field of `bits` bits: `2^320` for `GF(2^320)`, `2^192` for
`GF(2^192)`. -/
def binPcsFieldSize (bits : Nat) : Nat := 2 ^ bits

theorem binPcsFieldSize_pos (bits : Nat) : 0 < binPcsFieldSize bits := two_pow_pos bits

/-- The query term `theta^t = (agreement / 2^20)^queries`. -/
def binPcsQueryTerm (p : BinPcsShape) : Frac :=
  ⟨p.agreement ^ p.queries, (2 ^ 20) ^ p.queries, Nat.pow_pos (two_pow_pos 20)⟩

/-- The interactive soundness error of `BinPcs.verify` over a challenge field of `bits` bits, for a
committed word with `l` list members and `numClaims` claims (`accounting::soundness_error`):
`l (numClaims - 1 + (bits - 1) + 2 wordVars) / q + mca_bits / q^2 + (agreement / 2^20)^queries`,
`q = 2^bits` (`bits - 1 = 319` for `GF(2^320)`, `191` for `GF(2^192)`). Per member: the batching,
the ring switch and the `wordVars` rounds of the sum-check; once: the folds' MCA error and the
queries. -/
def binPcsSoundnessError (bits : Nat) (p : BinPcsShape) (l numClaims : Nat) : Frac :=
  ⟨l * (numClaims - 1 + (bits - 1) + 2 * p.wordVars), 2 ^ bits, two_pow_pos bits⟩ +
    ⟨p.mcaNumAt bits, 2 ^ (2 * bits), two_pow_pos (2 * bits)⟩ + binPcsQueryTerm p


/-- Over `GF(2^320)` the error is the one stated when the field was fixed: `319` for the ring switch,
`q = 2^320`, and the folds' numerator `mcaNum`. -/
example (p : BinPcsShape) (l numClaims : Nat) :
    binPcsSoundnessError bin320.bits p l numClaims =
      ⟨l * (numClaims - 1 + 319 + 2 * p.wordVars), 2 ^ 320, two_pow_pos 320⟩ +
        ⟨p.mcaNum, 2 ^ 640, two_pow_pos 640⟩ + binPcsQueryTerm p := by
  unfold binPcsSoundnessError; rw [show bin320.bits = 320 from rfl, BinPcsShape.mcaNumAt_320]

private theorem frac_zero_num_le {d : Nat} (hd : 0 < d) (b : Frac) : (⟨0, d, hd⟩ : Frac) ≤ b := by
  rw [Frac.le_def]
  show 0 * b.den ≤ b.num * d
  rw [Nat.zero_mul]
  exact Nat.zero_le _

private theorem frac_mk_le_iff {n d : Nat} (hd : 0 < d) (b : Frac) :
    (⟨n, d, hd⟩ : Frac) ≤ b ↔ n * b.den ≤ b.num * d := Iff.rfl

theorem getD_eq_getElem_claim {R : Type} [CommRingOps R] (claims : List (Claim R)) {i : Nat}
    (hi : i < claims.length) :
    claims.getD i ([], zero) = claims[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The true lanes combined by `η` are the ring-switched weight's lanes. -/
theorem rlc_trueLanes (F : ChallengeField) (wordVars : Nat) (wTable : Nat → GF2_64)
    (claims : List (Claim F.E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + wordVars) (η : F.E) (u : Nat) :
    rlc η (claims.map fun cl => trueLane wTable (cl.1.drop 6) u) =
      rsum (2 ^ wordVars) (fun y =>
        mul (ind ((wTable y).val.testBit u)) (combinedHiWeight wordVars claims η y)) := by
  have hmap : (claims.map fun cl => trueLane wTable (cl.1.drop 6) u) =
      (claims.map fun cl y => eqCube (cl.1.drop 6) (lsbBits wordVars y)).map
        (fun w => rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) := by
    rw [List.map_map]
    refine List.map_congr_left fun cl hcl => ?_
    have hwv : (cl.1.drop 6).length = wordVars := by
      rw [List.length_drop, hclLen cl hcl]; omega
    rw [trueLane_eq_rsum, hwv]
    rfl
  rw [hmap, rlc_rsum_scale]
  refine rsum_congr (2 ^ wordVars) _ _ fun y _ => ?_
  unfold combinedHiWeight
  rw [List.map_map]
  rfl

/-- **The ring switch, per committed table.** If the column checks pass and some claim is false
on `committedBitTable wTable`, the challenge pairs `(η, α)` for which the ring-switched claim
`sigma` equals the table's true sum `Tsum0 η α` are at most `(K - 1 + (F.bits - 1)) |S|` of `S × S`: a false
lane survives `η` batching on at most `K - 1` values (`batch_bad_challenges_le`) and the ring
switch on at most `F.bits - 1` values of `α` (`binPcs_ring_switch_sound`). -/
theorem binPcs_ring_switch_bad (F : ChallengeField) (wordVars : Nat) (wTable : Nat → GF2_64)
    (claims : List (Claim F.E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + wordVars)
    (laneEvals : Nat → Nat → F.E) (Tsum0 : F.E → F.E → F.E)
    (hT0 : ∀ η α, Tsum0 η α =
      query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hcols : ((List.range claims.length).all fun i =>
      let cl := claims.getD i ([], zero)
      decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)) = true)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable)) :
    ∃ bad12 : F.E × F.E → Bool,
      ((coinPairs F.elems F.elems).filter bad12).length ≤
        (claims.length - 1 + (F.bits - 1)) * 2 ^ F.bits ∧
      ∀ η α, bad12 (η, α) = false →
        sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α ≠
          Tsum0 η α := by
  let S := F.elems
  have hSlen : S.length = 2 ^ F.bits := F.length_elems
  obtain ⟨clBad, hmemBad, hnotHold⟩ := hfalse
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
  let badEta : F.E → Bool := fun η => decide (rlc η truthU = rlc η claimedU)
  have hEta : (S.filter badEta).length ≤ claims.length - 1 := by
    have hb := batch_bad_challenges_le claimedU truthU hctLen hctNe S F.nodup_elems
    rwa [List.length_map, List.length_range] at hb
  let badAlpha : F.E → F.E → Bool := fun η α =>
    decide (sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α =
      query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
  have hAlpha : ∀ η ∈ S, badEta η = false → (S.filter (badAlpha η)).length ≤ F.bits - 1 := by
    intro η _ hη
    have hneEta : rlc η claimedU ≠ rlc η truthU := fun e => (of_decide_eq_false hη) e.symm
    have htrueComb : rlc η truthU =
        rsum (2 ^ wordVars) (fun y =>
          mul (ind ((wTable y).val.testBit u₀)) (combinedHiWeight wordVars claims η y)) :=
      rlc_trueLanes F wordVars wTable claims hclLen η u₀
    apply binPcs_ring_switch_sound F wordVars wTable (combinedHiWeight wordVars claims η)
      (combinedProverLane claims.length laneEvals η)
    exact ⟨u₀, hu₀, by rw [← htrueComb]; exact hneEta⟩
  have hStage12 : ((coinPairs S S).filter fun x => badEta x.1 || badAlpha x.1 x.2).length ≤
      (claims.length - 1 + (F.bits - 1)) * (2 ^ F.bits) := by
    have h := two_stage_union_le S S badEta badAlpha (claims.length - 1) (F.bits - 1) hEta hAlpha
    rw [hSlen, Nat.mul_comm (2 ^ F.bits) (F.bits - 1), ← Nat.add_mul] at h
    exact h
  refine ⟨fun x => badEta x.1 || badAlpha x.1 x.2, hStage12, fun η α h => ?_⟩
  simp only [Bool.or_eq_false_iff] at h
  rw [hT0]
  exact of_decide_eq_false h.2

theorem evalCoeffs_cl_bump {R : Type} [LawfulCommRing R] (f : Nat → R) (d α : R) :
    ∀ N, 0 < N → UniPoly.evalCoeffs (cl N (fun k => if k = 0 then add (f 0) d else f k)) α =
      add (UniPoly.evalCoeffs (cl N f) α) d
  | n + 1, _ => by
    show add (if 0 = 0 then add (f 0) d else f 0)
        (mul α (UniPoly.evalCoeffs (cl n (fun k => if k + 1 = 0 then add (f 0) d else f (k + 1))) α)) =
      add (add (f 0) (mul α (UniPoly.evalCoeffs (cl n (fun k => f (k + 1))) α))) d
    rw [cl_congr n _ (fun k => f (k + 1)) (fun k _ => by simp)]
    simp only [↓reduceIte]
    field_alg

theorem add_self_of_challenge (F : ChallengeField) (a : F.E) : add a a = zero := by
  have h : add a a = mul a (add one one) := by field_alg
  rw [h, F.char2, mul_zero]

theorem sub_eq_add_of_challenge (F : ChallengeField) (a b : F.E) : sub a b = add a b := by
  have h : sub a b = sub (add a b) (add b b) := by field_alg
  rw [h, add_self_of_challenge F b, sub_zero]

theorem eq_of_add_eq_zero_of_challenge (F : ChallengeField) {a b : F.E} (h : add a b = zero) : a = b := by
  have h' : a = add (add a b) b := by
    rw [add_assoc, add_self_of_challenge F b, add_zero]
  rw [h', h, zero_add]

/-- **The ring switch with a false word claim.** If the word claim's value `v` is not the true
value on `wTable`, the challenge pairs `(η, α)` on which the batch with the word claim,
`σ(α) + η^K v`, equals the true one, `query(α) + η^K Σ_j w_j P(j)`, are at most
`(K + (F.bits - 1)) |S|` of `S × S`, whatever the prover's lanes: at most `K` values of `η` make the
`K + 1` combined values agree (`batch_bad_challenges_le`; were the difference of the two sides the
zero polynomial in `α`, the lanes' differences would be `0` or `1` and the combination would agree),
and for every other `η` at most `F.bits - 1` values of `α`. -/
theorem binPcs_ring_switch_bad_word (F : ChallengeField) (wordVars : Nat) (wTable : Nat → GF2_64)
    (claims : List (Claim F.E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + wordVars)
    (laneEvals : Nat → Nat → F.E) (terms : List (Nat × F.E)) (v : F.E)
    (hv : v ≠ wordTrue wTable terms) :
    ∃ bad12 : F.E × F.E → Bool,
      ((coinPairs F.elems F.elems).filter bad12).length ≤ (claims.length + (F.bits - 1)) * 2 ^ F.bits ∧
      ∀ η α, bad12 (η, α) = false →
        withWord claims.length η
            (sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α)
            (some v) ≠
          withWord claims.length η
            (query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
              (fun y => ofLimb0 (wTable y)) α) (some (wordTrue wTable terms)) := by
  let S := F.elems
  have hSlen : S.length = 2 ^ F.bits := F.length_elems
  have hbits0 : 0 < F.bits := by have := F.m.pos; rw [F.bits_eq]; omega
  let K := claims.length
  let tv := wordTrue wTable terms
  let combS : F.E → Nat → F.E := fun η => combinedProverLane K laneEvals η
  let trueC : F.E → Nat → F.E := fun η u =>
    rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u)) (combinedHiWeight wordVars claims η y))
  let A : List F.E :=
    ((List.range K).map fun i => rsum 64 (fun u => mul (laneBasis u) (laneEvals i u))) ++ [v]
  let B : List F.E :=
    (claims.map fun cl => rsum 64 (fun u => mul (laneBasis u) (trueLane wTable (cl.1.drop 6) u))) ++ [tv]
  have hAlen : A.length = K + 1 := by simp [A, K]
  have hABlen : A.length = B.length := by simp [A, B, K]
  have hAB : A ≠ B := by
    intro h
    have := congrArg (fun l => l.reverse.head?) h
    simp [A, B] at this
    exact hv this
  have hrlcA : ∀ η, rlc η A =
      add (rsum 64 (fun u => mul (laneBasis u) (combS η u))) (mul (etaPow η K) v) := by
    intro η
    rw [rlc_append_single, List.length_map, List.length_range]
    have h := rlc_rsum_scale η 64 laneBasis ((List.range K).map fun i u => laneEvals i u)
    simp only [List.map_map, Function.comp_def] at h
    exact congrArg (fun z => add z (mul (etaPow η K) v)) h
  have hrlcB : ∀ η, rlc η B =
      add (rsum 64 (fun u => mul (laneBasis u) (trueC η u))) (mul (etaPow η K) tv) := by
    intro η
    rw [rlc_append_single, List.length_map]
    have h := rlc_rsum_scale η 64 laneBasis (claims.map fun cl u => trueLane wTable (cl.1.drop 6) u)
    simp only [List.map_map, Function.comp_def] at h
    refine congrArg (fun z => add z (mul (etaPow η K) tv)) (h.trans (rsum_congr 64 _ _ fun u _ => ?_))
    exact congrArg (mul (laneBasis u)) (rlc_trueLanes F wordVars wTable claims hclLen η u)
  let badEta : F.E → Bool := fun η => decide (rlc η B = rlc η A)
  have hEta : (S.filter badEta).length ≤ K := by
    have h := batch_bad_challenges_le A B hABlen hAB S F.nodup_elems
    rw [hAlen] at h
    simpa using h
  let sig' : F.E → F.E → F.E := fun η α => withWord K η
    (sigma F.bits (fun k => ofLimb0 (packedRow (combS η) k)) α) (some v)
  let T' : F.E → F.E → F.E := fun η α => withWord K η
    (query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
      (fun y => ofLimb0 (wTable y)) α) (some tv)
  let badAlpha : F.E → F.E → Bool := fun η α => decide (sig' η α = T' η α)
  have hAlpha : ∀ η ∈ S, badEta η = false → (S.filter (badAlpha η)).length ≤ F.bits - 1 := by
    intro η _ hη
    have hne : rlc η B ≠ rlc η A := of_decide_eq_false hη
    let r : Nat → F.E := fun k => ofLimb0 (packedRow (combS η) k)
    let rw' : Nat → F.E := fun k => ofLimb0 (packedRow (trueC η) k)
    have hq : ∀ α, query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α = sigma F.bits rw' α := fun α => by
      rw [query_eq_sigma_row]
      congr 1
      funext k
      exact (packedRow_eq_ring_row F wTable (combinedHiWeight wordVars claims η) k _).symm
    let c := etaPow η K
    let f : Nat → F.E := fun k => sub (r k) (rw' k)
    let g : Nat → F.E := fun k => if k = 0 then add (f 0) (sub (mul c v) (mul c tv)) else f k
    let p : UniPoly F.E := ⟨cl F.bits g⟩
    have heval : ∀ α, p.eval α = sub (sig' η α) (T' η α) := fun α => by
      show UniPoly.evalCoeffs (cl F.bits g) α = _
      rw [evalCoeffs_cl_bump f _ α F.bits hbits0, ← subCoeffs_cl, UniPoly.evalCoeffs_sub]
      show add (sub (sigma F.bits r α) (sigma F.bits rw' α)) (sub (mul c v) (mul c tv)) =
        sub (add (sigma F.bits r α) (mul c v)) (add _ (mul c tv))
      rw [hq]
      generalize sigma F.bits r α = a
      generalize sigma F.bits rw' α = b
      generalize mul c v = cv
      generalize mul c tv = ctv
      field_alg
    have hlen : p.coeffs.length ≤ (F.bits - 1) + 1 := by
      show (cl F.bits g).length ≤ _; rw [length_cl]; omega
    have hnz : ∃ e ∈ p.coeffs, e ≠ zero := by
      refine Classical.byContradiction fun hall => hne ?_
      have hg : ∀ k, k < F.bits → g k = zero := fun k hk =>
        Classical.byContradiction fun h => hall ⟨g k, mem_cl_of_lt F.bits g k hk, h⟩
      let x : Nat → F.E := fun u => add (combS η u) (trueC η u)
      have hx : ∀ u, u < 64 → x u = ind (extBit (x u) 0) := fun u hu =>
        eq_ind_of_extBit _ fun k hk0 hk => by
          have h := hg k hk
          simp only [g, show k ≠ 0 by omega, ↓reduceIte, f] at h
          have hp := ofLimb0_inj ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h)
          have ht := congrArg (fun w : GF2_64 => w.val.testBit u) hp
          simp only [packedRow, packBits_testBit, hu, decide_true, Bool.true_and] at ht
          show extBit (add (combS η u) (trueC η u)) k = false
          rw [extBit_add, ht, Bool.xor_self]
      have hB := ofLimb0_packedRow_zero x hx
      rw [packedRow_add, ofLimb0_add'] at hB
      have hXY : add (rsum 64 (fun u => mul (laneBasis u) (combS η u)))
          (rsum 64 (fun u => mul (laneBasis u) (trueC η u))) = add (r 0) (rw' 0) := by
        rw [hB, ← rsum_add_fn]
        exact rsum_congr 64 _ _ fun u _ => (left_distrib _ _ _).symm
      have h0 := hg 0 hbits0
      simp only [g, ↓reduceIte, f, sub_eq_add_of_challenge F] at h0
      rw [hrlcA, hrlcB]
      apply eq_of_add_eq_zero_of_challenge F
      have alg : ∀ X Y a b r0 w0 : F.E, add X Y = add r0 w0 → add (add r0 w0) (add a b) = zero →
          add (add Y b) (add X a) = zero := by
        intro X Y a b r0 w0 h1 h2
        rw [show add (add Y b) (add X a) = add (add X Y) (add a b) by field_alg, h1, h2]
      exact alg _ _ _ _ _ _ hXY h0
    have hsz := schwartzZippel_roots_le_deg (F.bits - 1) p S F.nodup_elems hlen hnz
    have hf : S.filter (badAlpha η) = S.filter fun α => decide (p.eval α = zero) :=
      List.filter_congr fun α _ => decide_eq_decide.mpr (by
        rw [heval α]; exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm)
    rw [hf]; exact hsz
  have hStage12 := two_stage_union_le S S badEta badAlpha K (F.bits - 1) hEta hAlpha
  rw [hSlen, Nat.mul_comm (2 ^ F.bits) (F.bits - 1), ← Nat.add_mul] at hStage12
  refine ⟨fun x => badEta x.1 || badAlpha x.1 x.2, hStage12, fun η α h => ?_⟩
  simp only [Bool.or_eq_false_iff] at h
  exact of_decide_eq_false h.2

/-- **The ring switch with or without a word claim.** If some claim, or the word claim, is false on
`wTable` (and the column checks pass), the challenge pairs `(η, α)` on which the batch with the
word claim's value equals the true batch `Tsum0` are at most `(K + c - 1 + (F.bits - 1)) |S|`, `c`
the number of word claims (`0` or `1`): `binPcs_ring_switch_bad` when the word claim holds or is
absent, `binPcs_ring_switch_bad_word` when it is false. -/
theorem binPcs_ring_switch_bad_with (F : ChallengeField) (wordVars : Nat) (wTable : Nat → GF2_64)
    (claims : List (Claim F.E)) (wc : Option (WordClaimOn F.E))
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + wordVars)
    (laneEvals : Nat → Nat → F.E) (Tsum0 : F.E → F.E → F.E)
    (hT0 : ∀ η α, Tsum0 η α = withWord claims.length η
      (query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α) (wc.map fun w => wordTrue wTable w.1))
    (hcols : ((List.range claims.length).all fun i =>
      let cl := claims.getD i ([], zero)
      decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)) = true)
    (hfalse : (∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable)) ∨
      ∃ w ∈ wc, w.2 ≠ wordTrue wTable w.1) :
    ∃ bad12 : F.E × F.E → Bool,
      ((coinPairs F.elems F.elems).filter bad12).length ≤
        (claims.length + wordCount wc - 1 + (F.bits - 1)) * 2 ^ F.bits ∧
      ∀ η α, bad12 (η, α) = false →
        withWord claims.length η
          (sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α)
          (wc.map Prod.snd) ≠ Tsum0 η α := by
  cases wc with
  | none =>
    have hf : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable) := by
      rcases hfalse with h | ⟨_, hw, _⟩
      · exact h
      · cases hw
    exact binPcs_ring_switch_bad F wordVars wTable claims hclLen laneEvals Tsum0 hT0 hcols hf
  | some w =>
    by_cases hw : w.2 = wordTrue wTable w.1
    · have hf : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable) := by
        rcases hfalse with h | ⟨w', hw', hne⟩
        · exact h
        · cases hw'; exact absurd hw hne
      obtain ⟨b, hb, hne⟩ := binPcs_ring_switch_bad F wordVars wTable claims hclLen laneEvals
        (fun η α => query F.bits (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
          (fun y => ofLimb0 (wTable y)) α) (fun _ _ => rfl) hcols hf
      refine ⟨b, Nat.le_trans hb (Nat.mul_le_mul_right _ (by simp only [wordCount]; omega)), fun η α h => ?_⟩
      rw [hT0]
      intro heq
      apply hne η α h
      simp only [withWord, Option.map_some, hw] at heq
      exact add_cancel_right' heq
    · obtain ⟨b, hb, hne⟩ := binPcs_ring_switch_bad_word F wordVars wTable claims hclLen laneEvals w.1 w.2 hw
      refine ⟨b, by simpa only [wordCount, Nat.add_sub_cancel] using hb, fun η α h => ?_⟩
      rw [hT0]
      exact hne η α h

/-- Union over a list: if each `f m` holds on at most `B / D` of `L`, their disjunction over `ms`
holds on at most `|ms| B / D`. -/
theorem length_filter_any_mul_le {A M : Type} (L : List A) (ms : List M) (f : M → A → Bool) (D B : Nat)
    (h : ∀ m ∈ ms, (L.filter (f m)).length * D ≤ B) :
    (L.filter fun x => ms.any fun m => f m x).length * D ≤ ms.length * B := by
  induction ms with
  | nil =>
    rw [List.filter_eq_nil_iff.mpr (fun _ _ h => Bool.noConfusion h)]
    simp
  | cons m ms ih =>
    have ih' := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hor := length_filter_or_le L (f m) (fun x => ms.any fun m => f m x)
    have heq : (L.filter fun x => (m :: ms).any fun m => f m x) =
        L.filter fun x => f m x || ms.any fun m => f m x :=
      List.filter_congr fun x _ => by simp only [List.any_cons]
    rw [heq, List.length_cons, Nat.succ_mul]
    calc (L.filter fun x => f m x || ms.any fun m => f m x).length * D
        ≤ ((L.filter (f m)).length + (L.filter fun x => ms.any fun m => f m x).length) * D :=
          Nat.mul_le_mul_right _ hor
      _ = (L.filter (f m)).length * D + (L.filter fun x => ms.any fun m => f m x).length * D :=
          Nat.add_mul _ _ _
      _ ≤ B + ms.length * B := Nat.add_le_add hm ih'
      _ = ms.length * B + B := Nat.add_comm _ _

/-- The `BinPcs` verifier over coins `(η, α)`, `rs` and `qIdx` (`pcs.rs` `verify_inner`): the
column checks; the sum-check from `sigma` along the coin pairs `rs` (`affRun`: its first
`totalFolds` rounds are fold rounds, whose coin `(alpha_j, beta_j)` also folds the code; a tail
round's second coordinate is drawn and unused), whose last claim must be
`P_final~(r_tail) · W~(r')` with `r' = rs.map Prod.fst` (the folds' `alpha`s, then the tail
challenges), `P_final = finalOf η α rFold` the polynomial the prover sends after the folds
(`rFold = rs.take totalFolds`, `r_tail = r'.drop totalFolds`, `finalEval` its evaluation); the
length of `P_final`, `2^finalVars` low coefficients and the high one (the check `verify` makes in
`shapeBad`); then the query phase on `rFold` and `P_final`. -/
def binPcsVerifyAt (F : ChallengeField) (p : BinPcsShape) (claims : List (Claim F.E))
    (wc : Option (WordClaimOn F.E)) (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) →
      UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E →
      List Nat → Bool)
    (η α : F.E) (rs : List (F.E × F.E)) (qIdx : List Nat) : Bool :=
  let colsOk := (List.range claims.length).all fun i =>
    let cl := claims.getD i ([], zero)
    decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)
  let sig := withWord claims.length η
    (sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α)
    (wc.map Prod.snd)
  let rFold := rs.take p.totalFolds
  let rPrime := rs.map Prod.fst
  let fin := finalOf η α rFold
  let ringOk := decide (affRun (ringP η α) p.totalFolds [] sig rs =
    some (mul (finalEval fin (rPrime.drop p.totalFolds)) (wEval η α rPrime)))
  colsOk && ringOk && decide (fin.length = 2 ^ p.finalVars + 1) && baseFoldAccepts η α rFold fin qIdx

/-- One member of the committed word's list: the `GF2_64` word table it decodes to, the true
partial sums `Tsum` of the opening's sum-check against it, the true round polynomials `(Q, E)`,
its true final value `trueP` and its folds `trueFinal`. -/
structure BinPcsMember (F : ChallengeField) where
  wTable : Nat → GF2_64
  Tsum : F.E → F.E → List (F.E × F.E) → F.E
  Q : F.E → F.E → List (F.E × F.E) → UniPoly F.E
  E : F.E → F.E → List (F.E × F.E) → UniPoly F.E
  trueP : List (F.E × F.E) → F.E
  trueFinal : List (F.E × F.E) → List F.E

/-- The honest sum-check data of a member, at shape `p` and for `claims`: the sum starts at the
member's ring-switched claim, ends at `trueP · wEval`, each round's true `Q` has degree `≤ 2` and
sums to the current value, a fold round's `E` has degree `≤ 1`, the next value is
`Q(a) + b E(a)` in a fold round and `Q(a)` in a tail round, and the member's folds evaluate to
`trueP` (`finalEval`). -/
def BinPcsMember.Honest {F : ChallengeField} (p : BinPcsShape) (claims : List (Claim F.E))
    (wc : Option (WordClaimOn F.E)) (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E) (m : BinPcsMember F) : Prop :=
  (∀ η α, m.Tsum η α [] = withWord claims.length η
    (query F.bits (2 ^ p.wordVars) (fun k y => extBit (combinedHiWeight p.wordVars claims η y) k)
      (fun y => ofLimb0 (m.wTable y)) α) (wc.map fun w => wordTrue m.wTable w.1)) ∧
  (∀ η α rs, rs.length = p.wordVars →
    m.Tsum η α rs = mul (m.trueP rs) (wEval η α (rs.map Prod.fst))) ∧
  (∀ η α pref, pref.length < p.wordVars → (m.Q η α pref).coeffs.length ≤ 3) ∧
  (∀ η α pref, pref.length < p.totalFolds → (m.E η α pref).coeffs.length ≤ 2) ∧
  (∀ η α pref, pref.length < p.wordVars →
    add ((m.Q η α pref).eval zero) ((m.Q η α pref).eval one) = m.Tsum η α pref) ∧
  (∀ η α pref x, pref.length < p.wordVars →
    m.Tsum η α (pref ++ [x]) =
      affNext (decide (pref.length < p.totalFolds)) (m.Q η α pref) (m.E η α pref) x.1 x.2) ∧
  (∀ rs, rs.length = p.wordVars →
    finalEval (m.trueFinal (rs.take p.totalFolds)) ((rs.map Prod.fst).drop p.totalFolds) = m.trueP rs)

/-- **`binPcs_opening_sound` (`theorem-chain.md` P0 #4), list form.**
For any `BinPcsShape` `p`, `claims` on `6 + p.wordVars` variables, any prover strategy
`(laneEvals, ringP, finalOf)`, and a committed word whose list of close polynomials is `members`
(`CWYZ26_AffineBaseFoldSound`, which also bounds `members.length` by `p.listBound`): if every
member fails some claim and no Merkle collision occurs, the fraction of verifier coin tuples
`((η, α), (rs, qIdx))` on which `binPcsVerifyAt` accepts is at most
`binPcsSoundnessError F.bits p members.length K`. Each member costs its batching, ring-switch and
sum-check terms; the folds' MCA error and the queries are charged once. -/
theorem binPcs_opening_sound (F : ChallengeField) (p : BinPcsShape) (claims : List (Claim F.E))
    (wc : Option (WordClaimOn F.E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) →
      UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E →
      List Nat → Bool)
    (merkleCollision : Prop) (members : List (BinPcsMember F))
    (hhonest : ∀ m ∈ members, m.Honest p claims wc finalEval wEval)
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound F p (baseFoldAccepts η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (hfalse : ∀ m ∈ members, (∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) ∨
      ∃ w ∈ wc, w.2 ≠ wordTrue m.wTable w.1)
    (hnocoll : ¬ merkleCollision) :
    let S := F.elems
    let SRing := tuples (coinPairs S S) p.wordVars
    let SQuery := words p.numFibers p.queries
    let AllCoins := coinPairs (coinPairs S S) (coinPairs SRing SQuery)
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤ binPcsSoundnessError F.bits p members.length (claims.length + wordCount wc) := by
  intro S SRing SQuery AllCoins acc
  have hSlen : S.length = 2 ^ F.bits := F.length_elems
  have hQQ : (2 : Nat) ^ (2 * F.bits) = 2 ^ F.bits * 2 ^ F.bits := by rw [← Nat.pow_add, Nat.two_mul]
  have hS2 : (coinPairs S S).length = 2 ^ F.bits * 2 ^ F.bits := by rw [length_coinPairs, hSlen]
  have hSRlen : SRing.length = (2 ^ F.bits * 2 ^ F.bits) ^ p.wordVars := by rw [length_tuples_eq, hS2]
  have hSQlen : SQuery.length = p.numFibers ^ p.queries := length_words _ _
  have hQpos : 0 < 2 ^ F.bits := two_pow_pos F.bits
  have hAllPos : 0 < AllCoins.length := by
    rw [length_coinPairs, hS2, length_coinPairs, hSRlen, hSQlen]
    have hfib : 0 < p.numFibers ^ p.queries := Nat.pow_pos (two_pow_pos _)
    exact Nat.mul_pos (Nat.mul_pos hQpos hQpos)
      (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hQpos hQpos)) hfib)
  have hdivEq : Frac.ofDiv acc.length AllCoins.length = ⟨acc.length, AllCoins.length, hAllPos⟩ := by
    unfold Frac.ofDiv
    split
    · rfl
    · next h => exact absurd hAllPos h
  rw [hdivEq]
  by_cases hcols : ((List.range claims.length).all fun i =>
      let cl := claims.getD i ([], zero)
      decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)) = true
  · -- Each member's bad `(η, α)`.
    have hB : ∀ m, ∃ b : F.E × F.E → Bool, m ∈ members →
        ((coinPairs S S).filter b).length ≤ (claims.length + wordCount wc - 1 + (F.bits - 1)) * 2 ^ F.bits ∧
        ∀ η α, b (η, α) = false →
          withWord claims.length η
            (sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α)
            (wc.map Prod.snd) ≠ m.Tsum η α [] := by
      intro m
      by_cases hm : m ∈ members
      · obtain ⟨b, hb⟩ := binPcs_ring_switch_bad_with F p.wordVars m.wTable claims wc hclLen laneEvals
          (fun η α => m.Tsum η α []) (hhonest m hm).1 hcols (hfalse m hm)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨fun _ => false, fun h => absurd h hm⟩
    obtain ⟨B, hBspec⟩ := Classical.axiomOfChoice hB
    let bad12 : F.E × F.E → Bool := fun x => members.any fun m => B m x
    have hStage12 : ((coinPairs S S).filter bad12).length ≤
        members.length * ((claims.length + wordCount wc - 1 + (F.bits - 1)) * 2 ^ F.bits) := by
      have h := length_filter_any_mul_le (coinPairs S S) members B 1
        ((claims.length + wordCount wc - 1 + (F.bits - 1)) * 2 ^ F.bits) (fun m hm => by rw [Nat.mul_one]; exact (hBspec m hm).1)
      rwa [Nat.mul_one] at h
    -- Per `(η, α)`: the sum-check of every member, the folds and the queries over `SRing × SQuery`.
    have hPer : ∀ ηα ∈ coinPairs S S, bad12 ηα = false →
        ((coinPairs SRing SQuery).filter fun rq =>
          binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
            ηα.1 ηα.2 rq.1 rq.2).length * (2 ^ F.bits * 2 ^ F.bits * (2 ^ 20) ^ p.queries) ≤
        ((members.length * (2 * p.wordVars * 2 ^ F.bits) + p.mcaNumAt F.bits) * (2 ^ 20) ^ p.queries +
            2 ^ F.bits * 2 ^ F.bits * p.agreement ^ p.queries) * (coinPairs SRing SQuery).length := by
      intro ⟨η, α⟩ _ h12
      have hnot : ∀ m ∈ members, B m (η, α) = false := by
        intro m hm
        cases hBm : B m (η, α) with
        | false => rfl
        | true =>
          have : bad12 (η, α) = true := List.any_eq_true.mpr ⟨m, hm, hBm⟩
          rw [h12] at this; exact absurd this (by decide)
      let sig := withWord claims.length η
        (sigma F.bits (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α)
        (wc.map Prod.snd)
      have hsigNe : ∀ m ∈ members, sig ≠ m.Tsum η α [] := fun m hm => (hBspec m hm).2 η α (hnot m hm)
      let liveM : BinPcsMember F → List (F.E × F.E) → Bool := fun m rs =>
        decide (affRun (ringP η α) p.totalFolds [] sig rs = some (m.Tsum η α rs))
      have hsc : ∀ m ∈ members, (SRing.filter (liveM m)).length * (2 ^ F.bits * 2 ^ F.bits) ≤
          2 * p.wordVars * 2 ^ F.bits * SRing.length := by
        intro m hm
        obtain ⟨_, _, hQ, hE, hsum, hstep, _⟩ := hhonest m hm
        have h := affine_sumcheck_sound S F.nodup_elems p.wordVars p.totalFolds (m.Tsum η α)
          (m.Q η α) (m.E η α) (hQ η α) (hE η α) (hsum η α) (hstep η α) (ringP η α) sig (hsigNe m hm)
        rw [hS2, hSlen] at h
        have hpow : (2 ^ F.bits * 2 ^ F.bits : Nat) ^ p.wordVars = SRing.length := hSRlen.symm
        rw [hpow] at h
        calc (SRing.filter (liveM m)).length * (2 ^ F.bits * 2 ^ F.bits) ≤
            p.wordVars * (2 * 2 ^ F.bits) * SRing.length := h
          _ = 2 * p.wordVars * 2 ^ F.bits * SRing.length := by
            rw [Nat.mul_comm 2 p.wordVars, Nat.mul_assoc p.wordVars 2]
      obtain ⟨badFold, goodFib, himp, hbfFold, hbfFib⟩ := (hbf η α).2 hnocoll (finalOf η α)
      let live : List (F.E × F.E) → Bool := fun rs => members.any fun m => liveM m rs
      let bad₁ : List (F.E × F.E) → Bool := fun r => live r || badFold (r.take p.totalFolds)
      have htf : p.totalFolds + (p.wordVars - p.totalFolds) = p.wordVars := by
        unfold BinPcsShape.totalFolds; omega
      have hB1 : (SRing.filter bad₁).length * (2 ^ F.bits * 2 ^ F.bits) ≤
          (members.length * (2 * p.wordVars * 2 ^ F.bits) + p.mcaNumAt F.bits) * SRing.length := by
        have hor := length_filter_or_le SRing live fun r => badFold (r.take p.totalFolds)
        have hlive := length_filter_any_mul_le SRing members liveM (2 ^ F.bits * 2 ^ F.bits)
          (2 * p.wordVars * 2 ^ F.bits * SRing.length) hsc
        have hfold : (SRing.filter fun r => badFold (r.take p.totalFolds)).length * (2 ^ F.bits * 2 ^ F.bits) ≤
            p.mcaNumAt F.bits * SRing.length := by
          have hpre : (SRing.filter fun r => badFold (r.take p.totalFolds)).length =
              ((tuples (coinPairs S S) p.totalFolds).filter badFold).length *
                (coinPairs S S).length ^ (p.wordVars - p.totalFolds) := by
            have h := length_filter_take_tuples (coinPairs S S) p.totalFolds
              (p.wordVars - p.totalFolds) badFold
            rw [htf] at h
            exact h
          have hbfFold' : ((tuples (coinPairs S S) p.totalFolds).filter badFold).length *
              (2 ^ F.bits * 2 ^ F.bits) ≤ p.mcaNumAt F.bits * (2 ^ F.bits * 2 ^ F.bits) ^ p.totalFolds := by
            rw [← hQQ]; exact hbfFold
          rw [hpre, hSRlen, hS2]
          have hsplit : ∀ QQ : Nat,
              QQ ^ p.wordVars = QQ ^ p.totalFolds * QQ ^ (p.wordVars - p.totalFolds) := fun QQ => by
            rw [← Nat.pow_add, htf]
          rw [hsplit]
          generalize ((tuples (coinPairs S S) p.totalFolds).filter badFold).length = Bf at hbfFold' ⊢
          generalize (2 : Nat) ^ F.bits = Q at hbfFold' ⊢
          generalize (Q * Q) ^ p.totalFolds = U at hbfFold' ⊢
          generalize (Q * Q) ^ (p.wordVars - p.totalFolds) = V
          calc Bf * V * (Q * Q) = (Bf * (Q * Q)) * V := by ac_rfl
            _ ≤ (p.mcaNumAt F.bits * U) * V := Nat.mul_le_mul_right _ hbfFold'
            _ = p.mcaNumAt F.bits * (U * V) := by ac_rfl
        calc (SRing.filter bad₁).length * (2 ^ F.bits * 2 ^ F.bits)
            ≤ ((SRing.filter live).length +
                (SRing.filter fun r => badFold (r.take p.totalFolds)).length) * (2 ^ F.bits * 2 ^ F.bits) :=
              Nat.mul_le_mul_right _ hor
          _ = (SRing.filter live).length * (2 ^ F.bits * 2 ^ F.bits) +
                (SRing.filter fun r => badFold (r.take p.totalFolds)).length * (2 ^ F.bits * 2 ^ F.bits) :=
              Nat.add_mul _ _ _
          _ ≤ members.length * (2 * p.wordVars * 2 ^ F.bits * SRing.length) + p.mcaNumAt F.bits * SRing.length :=
              Nat.add_le_add hlive hfold
          _ = (members.length * (2 * p.wordVars * 2 ^ F.bits) + p.mcaNumAt F.bits) * SRing.length := by
              simp only [Nat.add_mul, Nat.mul_assoc]
      have hwR := two_stage_weighted_le SRing SQuery bad₁
        (fun rq => binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
          η α rq.1 rq.2)
        ((SRing.filter bad₁).length) (p.agreement ^ p.queries) ((2 ^ 20) ^ p.queries) (Nat.le_refl _)
        (fun r hrMem hb => by
          simp only [bad₁, Bool.or_eq_false_iff] at hb
          have hrLen : r.length = p.wordVars := mem_tuples_length (coinPairs S S) p.wordVars r hrMem
          have hfLen : (r.take p.totalFolds).length = p.totalFolds := by
            rw [List.length_take, hrLen]; unfold BinPcsShape.totalFolds; omega
          have hsub : (SQuery.filter fun q =>
                binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
                  η α r q).length ≤
              (SQuery.filter fun q => q.all (goodFib (r.take p.totalFolds))).length :=
            length_filter_mono _ _ _ fun q _ hv => by
              simp only [binPcsVerifyAt, Bool.and_eq_true] at hv
              obtain ⟨⟨⟨_, hring⟩, hflen⟩, hbfa⟩ := hv
              have hnone : ∀ tf ∈ members.map BinPcsMember.trueFinal,
                  finalOf η α (r.take p.totalFolds) ≠ tf (r.take p.totalFolds) := by
                intro tf htf heq
                obtain ⟨m, hm, rfl⟩ := List.mem_map.mp htf
                obtain ⟨_, hTfin, _, _, _, _, hfinal⟩ := hhonest m hm
                have hrok := of_decide_eq_true hring
                rw [heq, hfinal r hrLen, ← hTfin η α r hrLen] at hrok
                have hl : live r = true := List.any_eq_true.mpr ⟨m, hm, decide_eq_true hrok⟩
                rw [hb.1] at hl
                exact absurd hl (by decide)
              rcases himp (r.take p.totalFolds) q hfLen (of_decide_eq_true hflen) hnone hbfa with h | h
              · rw [hb.2] at h; exact absurd h (by decide)
              · exact h
          have hq := fiber_queries_agreement_le p.numFibers p.agreement p.queries
            (goodFib (r.take p.totalFolds)) (hbfFib _ hb.2)
          rw [hSQlen]
          calc _ ≤ (SQuery.filter fun q => q.all (goodFib (r.take p.totalFolds))).length *
                  (2 ^ 20) ^ p.queries := Nat.mul_le_mul_right _ hsub
            _ = (SQuery.countP fun w => w.all (goodFib (r.take p.totalFolds))) *
                  (2 ^ 20) ^ p.queries := by rw [List.countP_eq_length_filter]
            _ ≤ _ := hq)
      rw [length_coinPairs]
      generalize ((2 : Nat) ^ 20) ^ p.queries = Dq at hwR ⊢
      generalize p.agreement ^ p.queries = Nq at hwR ⊢
      generalize (members.length * (2 * p.wordVars * 2 ^ F.bits) + p.mcaNumAt F.bits : Nat) = Fm at hB1 ⊢
      generalize (2 : Nat) ^ F.bits = Q at hB1 ⊢
      calc _ = (((coinPairs SRing SQuery).filter fun rq =>
                binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
                  η α rq.1 rq.2).length * Dq) * (Q * Q) := by ac_rfl
        _ ≤ (((SRing.filter bad₁).length * Dq + SRing.length * Nq) * SQuery.length) * (Q * Q) :=
              Nat.mul_le_mul_right _ hwR
        _ = ((SRing.filter bad₁).length * (Q * Q)) * (Dq * SQuery.length) +
              Q * Q * Nq * (SRing.length * SQuery.length) := by
              simp only [Nat.add_mul]; ac_rfl
        _ ≤ (Fm * SRing.length) * (Dq * SQuery.length) + Q * Q * Nq * (SRing.length * SQuery.length) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hB1) _
        _ = (Fm * Dq + Q * Q * Nq) * (SRing.length * SQuery.length) := by
              simp only [Nat.add_mul]; ac_rfl
    -- The outer composition over `(S × S) × (SRing × SQuery)`.
    have hFinal := two_stage_weighted_le (coinPairs S S) (coinPairs SRing SQuery) bad12
      (fun c => binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2)
      (members.length * ((claims.length + wordCount wc - 1 + (F.bits - 1)) * 2 ^ F.bits))
      ((members.length * (2 * p.wordVars * 2 ^ F.bits) + p.mcaNumAt F.bits) * (2 ^ 20) ^ p.queries +
        2 ^ F.bits * 2 ^ F.bits * p.agreement ^ p.queries)
      (2 ^ F.bits * 2 ^ F.bits * (2 ^ 20) ^ p.queries)
      hStage12 hPer
    have hAllEq : AllCoins.length = (2 ^ F.bits * 2 ^ F.bits) * (coinPairs SRing SQuery).length := by
      rw [length_coinPairs, hS2]
    have hAccEq : ((coinPairs (coinPairs S S) (coinPairs SRing SQuery)).filter
        fun c => binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
          c.1.1 c.1.2 c.2.1 c.2.2).length = acc.length := rfl
    rw [hAccEq, hS2] at hFinal
    rw [frac_mk_le_iff, hAllEq]
    show acc.length * (2 ^ F.bits * 2 ^ (2 * F.bits) * (2 ^ 20) ^ p.queries) ≤
      ((members.length * (claims.length + wordCount wc - 1 + (F.bits - 1) + 2 * p.wordVars) * 2 ^ (2 * F.bits) + p.mcaNumAt F.bits * 2 ^ F.bits) *
          (2 ^ 20) ^ p.queries + p.agreement ^ p.queries * (2 ^ F.bits * 2 ^ (2 * F.bits))) *
        ((2 ^ F.bits * 2 ^ F.bits) * (coinPairs SRing SQuery).length)
    rw [hQQ]
    generalize acc.length = AccLen at hFinal ⊢
    generalize (coinPairs SRing SQuery).length = M at hFinal ⊢
    generalize ((2 : Nat) ^ 20) ^ p.queries = Dq at hFinal ⊢
    generalize p.agreement ^ p.queries = Nq at hFinal ⊢
    generalize (claims.length + wordCount wc - 1 + (F.bits - 1) : Nat) = K12 at hFinal ⊢
    generalize members.length = l at hFinal ⊢
    generalize p.mcaNumAt F.bits = mca at hFinal ⊢
    generalize p.wordVars = w at hFinal ⊢
    generalize (2 : Nat) ^ F.bits = Q at hFinal hQpos ⊢
    have hL : AccLen * (Q * (Q * Q) * Dq) = AccLen * (Q * Q * Dq) * Q := by ac_rfl
    have hR : ((l * (K12 + 2 * w) * (Q * Q) + mca * Q) * Dq + Nq * (Q * (Q * Q))) * (Q * Q * M) =
        ((l * (K12 * Q) * (Q * Q * Dq) + Q * Q * ((l * (2 * w * Q) + mca) * Dq + Q * Q * Nq)) * M) * Q := by
      simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right Q hFinal
  · have hempty : acc = [] := List.filter_eq_nil_iff.mpr fun c _ hv => by
      simp only [binPcsVerifyAt, hcols, Bool.false_and] at hv
      exact absurd hv (by decide)
    rw [hempty, List.length_nil]
    exact frac_zero_num_le hAllPos _

/-- **`binPcs_opening_sound` for a single member** (`l = 1`): the list form at `[m]`. Its
`CWYZ26` hypothesis at `[m.trueFinal]` says that any accepted final polynomial other than `m`'s fold
is caught by the folds' MCA error or the queries, which holds when the committed word has one list
member; it is a restriction of the list form, not a consequence of `[CWYZ26]`. -/
theorem binPcs_opening_sound_single (F : ChallengeField) (p : BinPcsShape) (claims : List (Claim F.E))
    (wc : Option (WordClaimOn F.E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) →
      UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E →
      List Nat → Bool)
    (merkleCollision : Prop) (m : BinPcsMember F) (hhonest : m.Honest p claims wc finalEval wEval)
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound F p (baseFoldAccepts η α) [m.trueFinal] merkleCollision)
    (hfalse : (∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) ∨
      ∃ w ∈ wc, w.2 ≠ wordTrue m.wTable w.1)
    (hnocoll : ¬ merkleCollision) :
    let S := F.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤ binPcsSoundnessError F.bits p 1 (claims.length + wordCount wc) :=
  binPcs_opening_sound F p claims wc hclLen laneEvals ringP finalOf finalEval wEval baseFoldAccepts
    merkleCollision [m] (fun m' hm' => by rw [List.mem_singleton.mp hm']; exact hhonest) hbf
    (fun m' hm' => by rw [List.mem_singleton.mp hm']; exact hfalse) hnocoll

/-- **Spine + `BinPcs` End-to-End Soundness (`spine_binPcs_sound`).**
Composes `Coprocessor` soundness contracts with `binPcs_opening_sound` on `allClaims cops`: if any
coprocessor's relation fails, and for every member of the committed word's list the relations
would hold were all the claims true of that member's table, then `binPcsVerifyAt` accepts on at
most `binPcsSoundnessError F.bits p members.length (allClaims cops).length` of the verifier coin space
(up to a Merkle collision). -/
theorem spine_binPcs_sound (F : ChallengeField) (p : BinPcsShape) (cops : List (Coprocessor F.E))
    (members : List (BinPcsMember F))
    (contract : ∀ m ∈ members, ∀ c ∈ cops,
      (∀ cl ∈ c.claims, cl.Holds (committedBitTable m.wTable)) → c.relation)
    (failed : ∃ c ∈ cops, ¬ c.relation)
    (hclLen : ∀ cl ∈ allClaims cops, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) →
      UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E →
      List Nat → Bool)
    (merkleCollision : Prop)
    (hhonest : ∀ m ∈ members, m.Honest p (allClaims cops) none finalEval wEval)
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound F p (baseFoldAccepts η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := F.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt F p (allClaims cops) none laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤
      binPcsSoundnessError F.bits p members.length (allClaims cops).length := by
  have hfalse : ∀ m ∈ members, ∃ cl ∈ allClaims cops, ¬ cl.Holds (committedBitTable m.wTable) := by
    intro m hm
    refine Classical.byContradiction fun hno => ?_
    obtain ⟨c, hc, hrel⟩ := failed
    apply hrel
    apply contract m hm c hc
    intro cl hcl
    exact Classical.byContradiction fun hn => hno ⟨cl, List.mem_flatMap.mpr ⟨c, hc, hcl⟩, hn⟩
  exact binPcs_opening_sound F p (allClaims cops) none hclLen laneEvals ringP finalOf finalEval wEval
    baseFoldAccepts merkleCollision members hhonest hbf (fun m hm => Or.inl (hfalse m hm)) hnocoll


/-- **`zkBitPcs_opening_sound` (`crates/dsig-binfield/src/zk_bitpcs.rs`).**
For a hiding commitment to arbitrary challenge-field symbols `P : Nat → F.E` (`2^wordVars` symbols,
whose limb-0 `GF2_64` words define `extractedWords y := (P y).1.headD zero`), if a single claim
`(z, v)` fails on `committedBitTable (fun y => (P y).1.headD zero)` yet passes the 64-lane column
check `laneDot (z.take 6) s = v`, then at most `F.bits - 1` ring-switch challenges `α ∈ F.elems`
make `sigma F.bits (ofLimb0 ∘ packedRow s) α = query F.bits (2^wordVars) ... P α` (so any non-exceptional
`α` hands a false linear query directly to `zk_pcs::verify`). -/
theorem zkBitPcs_opening_sound (F : ChallengeField) (wordVars : Nat) (P : Nat → F.E)
    (z : List F.E) (v : F.E) (hz : z.length = 6 + wordVars)
    (s : Nat → F.E) (hcol : laneDot (z.take 6) s = v)
    (hfalse : mle z (committedBitTable (fun y => (P y).1.headD zero)) ≠ v) :
    (F.elems.filter fun α =>
      decide (sigma F.bits (fun k => ofLimb0 (packedRow s k)) α =
        query F.bits (2 ^ wordVars) (fun k y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k) P α)).length
      ≤ F.bits - 1 := by
  let wTable : Nat → GF2_64 := fun y => (P y).1.headD zero
  have hbits := F.bits_eq
  obtain ⟨u₀, hu₀, hlaneNe⟩ :=
    exists_bad_lane_of_false_claim wTable z v s (by omega) hcol hfalse
  have hzHi : (z.drop 6).length = wordVars := by rw [List.length_drop, hz]; omega
  rw [trueLane_eq_rsum, hzHi] at hlaneNe
  have hk : ∃ k : Nat, k < F.bits ∧
      extBit (s u₀) k ≠
        extBit (rsum (2 ^ wordVars) (fun y =>
          mul (ind ((wTable y).val.testBit u₀)) (eqCube (z.drop 6) (lsbBits wordVars y)))) k := by
    refine Classical.byContradiction fun hno => hlaneNe (extBit_inj fun k hk => ?_)
    exact Classical.byContradiction fun hne' => hno ⟨k, by omega, hne'⟩
  obtain ⟨k, hk320, hbit⟩ := hk
  have hrowNe : (ofLimb0 (packedRow s k) : F.E) ≠
      row (2 ^ wordVars) (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k')
        (fun y => proj (P y)) k := by
    have hrowEq : row (2 ^ wordVars) (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k')
        (fun y => proj (P y)) k =
        row (2 ^ wordVars) (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k')
        (fun y => ofLimb0 (wTable y)) k := rfl
    rw [hrowEq, ← packedRow_eq_ring_row F wTable _ k (2 ^ wordVars)]
    intro heq
    have hv := congrArg GF2_64.val (ofLimb0_inj heq)
    have ht := congrArg (fun n => n.testBit u₀) hv
    simp only [packedRow, packBits_testBit, hu₀, decide_true, Bool.true_and] at ht
    exact hbit ht
  rcases ring_switch_sound F (2 ^ wordVars)
      (fun k' y => extBit (eqCube (z.drop 6) (lsbBits wordVars y)) k') P (packedRow s) with hall | hcnt
  · exact absurd (hall k hk320) hrowNe
  · exact hcnt

private theorem mle_const_zero {R : Type} [LawfulCommRing R] :
    ∀ (z : List R) (m : List Bool → R), (∀ bs, m bs = zero) → mle z m = zero
  | [], m, hm => hm []
  | _ :: z, m, hm => by
    simp only [Dsig.Category.mle, mle_const_zero z (fun bs => m (false :: bs)) (fun bs => hm _),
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
      packedRow (fun u => if u = 0 then (one : BinExt320) else zero) 0 ≠
        packedRow (fun _ => (zero : BinExt320)) 0 := by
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

/-! ## Envelopes: the round-by-round error at `2^logT` adversary queries and `digestBits`-bit digests -/

section Envelopes

open Dsig.ConcreteSecurity

/-- Classical ROM soundness envelope at `t = 2^64` queries and `digestBits`-bit Merkle digests
(`t · ε_RBR + 4 t^2 / 2^digestBits`, `accounting::classical_envelope_at`). -/
def classicalEnvelopeAt (digestBits : Nat) (epsRbr : Frac) : Frac :=
  ⟨2 ^ 64, 1, Nat.one_pos⟩ * epsRbr + ⟨4 * (2 ^ 64) ^ 2, 2 ^ digestBits, two_pow_pos digestBits⟩

/-- Multi-round `[CDHZ25]` QROM soundness envelope at `t = 2^logT` queries, `k` challenge rounds and
`digestBits`-bit Merkle digests (`slack · (320 (t + k + 1)(t + k) ε_RBR + 6380 t^3 / 2^digestBits)`,
`slack = 1016071 / 10^6 ≥ 2^0.023`, `accounting::qrom_envelope_at`). -/
def qromEnvelopeAt (logT k digestBits : Nat) (epsRbr : Frac) : Frac :=
  let slack : Frac := ⟨1016071, 10 ^ 6, by decide⟩
  let t := 2 ^ logT
  slack * (⟨320 * ((t + k + 1) * (t + k)), 1, Nat.one_pos⟩ * epsRbr +
    ⟨6380 * t ^ 3, 2 ^ digestBits, two_pow_pos digestBits⟩)

theorem frac_mul_le_mul {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Dsig.Tactics.SoundnessBound.Frac.mul_le_mul hab hcd

theorem frac_le_max_right (a b : Frac) : b ≤ Frac.max a b :=
  Dsig.ConcreteSecurity.Whir.Frac.le_max_right a b

theorem frac_le_add_right (a b : Frac) : b ≤ a + b :=
  Dsig.Tactics.SoundnessBound.Frac.le_add_right a b

/-- `classicalEnvelopeAt` grows with the round-by-round error and as the digests shrink. -/
theorem classicalEnvelopeAt_mono {d₁ d₂ : Nat} {e₁ e₂ : Frac} (hd : d₂ ≤ d₁) (he : e₁ ≤ e₂) :
    classicalEnvelopeAt d₁ e₁ ≤ classicalEnvelopeAt d₂ e₂ := by
  refine Frac.add_le_add (Dsig.Tactics.SoundnessBound.Frac.mul_le_mul (Frac.le_refl _) he) ?_
  rw [Frac.le_def]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)

/-- `qromEnvelopeAt` grows with the query budget, the rounds and the round-by-round error, and as
the digests shrink. -/
theorem qromEnvelopeAt_mono {logT₁ logT₂ k₁ k₂ d₁ d₂ : Nat} {e₁ e₂ : Frac}
    (ht : logT₁ ≤ logT₂) (hk : k₁ ≤ k₂) (hd : d₂ ≤ d₁) (he : e₁ ≤ e₂) :
    qromEnvelopeAt logT₁ k₁ d₁ e₁ ≤ qromEnvelopeAt logT₂ k₂ d₂ e₂ := by
  unfold qromEnvelopeAt
  have hT : 2 ^ logT₁ ≤ 2 ^ logT₂ := Nat.pow_le_pow_right (by decide) ht
  have hpair :
      (⟨320 * ((2 ^ logT₁ + k₁ + 1) * (2 ^ logT₁ + k₁)), 1, Nat.one_pos⟩ : Frac) ≤
      ⟨320 * ((2 ^ logT₂ + k₂ + 1) * (2 ^ logT₂ + k₂)), 1, Nat.one_pos⟩ := by
    rw [Frac.le_def]
    simp only [Nat.mul_one]
    exact Nat.mul_le_mul_left 320
      (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hT hk) 1) (Nat.add_le_add hT hk))
  have hmerkle :
      (⟨6380 * (2 ^ logT₁) ^ 3, 2 ^ d₁, two_pow_pos d₁⟩ : Frac) ≤
      ⟨6380 * (2 ^ logT₂) ^ 3, 2 ^ d₂, two_pow_pos d₂⟩ := by
    rw [Frac.le_def]
    have hT3 : (2 ^ logT₁) ^ 3 ≤ (2 ^ logT₂) ^ 3 := Nat.pow_le_pow_left hT 3
    have hD : 2 ^ d₂ ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hd
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 6380 hT3) hD
  exact frac_mul_le_mul (Frac.le_refl _) (Frac.add_le_add (frac_mul_le_mul hpair he) hmerkle)

end Envelopes

/--
info: [IACR-AUDIT PASS] Dsig.Spine.affine_round_agree_le | axioms: std | vacuity: clean | prop_hyps: 7 | pred_hyps: [Dsig.Piop.UniPoly.eval]
[IACR-AUDIT PASS] Dsig.Spine.affine_sumcheck_sound | axioms: std | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Piop.UniPoly.eval, Dsig.Spine.affNext, param:E, param:Q, param:Tsum]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_ring_switch_bad | axioms: std | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Spine.Claim.Holds, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, Dsig.Spine.laneDot, param:Tsum0, param:laneEvals, param:wTable, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_ring_switch_bad_word | axioms: std | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.wordTrue, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_ring_switch_bad_with | axioms: std | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Spine.Claim.Holds, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, Dsig.Spine.laneDot, Dsig.Spine.withWord, Dsig.Spine.wordTrue, param:Tsum0, param:laneEvals, param:wTable, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_opening_sound | axioms: std | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Spine.BinPcsMember.Honest, Dsig.Spine.BinPcsMember.trueFinal, Dsig.Spine.BinPcsMember.wTable, Dsig.Spine.BinPcsShape.wordVars, Dsig.Spine.CWYZ26_AffineBaseFoldSound, Dsig.Spine.Claim.Holds, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.committedBitTable, Dsig.Spine.wordTrue, param:baseFoldAccepts, param:merkleCollision, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_opening_sound_single | axioms: std | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Spine.BinPcsMember.Honest, Dsig.Spine.BinPcsMember.trueFinal, Dsig.Spine.BinPcsMember.wTable, Dsig.Spine.BinPcsShape.wordVars, Dsig.Spine.CWYZ26_AffineBaseFoldSound, Dsig.Spine.Claim.Holds, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.committedBitTable, Dsig.Spine.wordTrue, param:baseFoldAccepts, param:merkleCollision, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus, struct:Dsig.Spine.BinPcsMember]
[IACR-AUDIT PASS] Dsig.Spine.spine_binPcs_sound | axioms: std | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Spine.BinPcsMember.Honest, Dsig.Spine.BinPcsMember.trueFinal, Dsig.Spine.BinPcsMember.wTable, Dsig.Spine.BinPcsShape.wordVars, Dsig.Spine.CWYZ26_AffineBaseFoldSound, Dsig.Spine.Claim.Holds, Dsig.Spine.Coprocessor.relation, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.allClaims, Dsig.Spine.committedBitTable, param:baseFoldAccepts, param:merkleCollision, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.CWYZ26_AffineBaseFoldSound_of_rejects | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Spine.BinPcsShape.listBound, Dsig.Spine.IntMulExponent.HasOrder, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.fiber_queries_agreement_le | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  affine_round_agree_le,
  affine_sumcheck_sound,
  binPcs_ring_switch_bad,
  binPcs_ring_switch_bad_word,
  binPcs_ring_switch_bad_with,
  binPcs_opening_sound,
  binPcs_opening_sound_single,
  spine_binPcs_sound,
  CWYZ26_AffineBaseFoldSound_of_rejects,
  fiber_queries_agreement_le
]

end Dsig.Spine
