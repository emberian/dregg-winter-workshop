import Dsig.Spine.BinPcsVerifyEval

/-!
# `Dsig.Spine.BinPcsVerifySound` — the hypotheses of `verify_opening_sound`, met

`BinPcsVerify.verify_opening_sound` bounds the accepting coins of the running verifier under three
hypotheses: `hhonest` (list members honest for the verifier's `finalEvalOf`, `wEvalOf`), `hbf`
(`[CWYZ26]` for the query phase `baseFoldOf`) and `hfalse` (every member false on some claim).

**`hhonest` and `hfalse`.** `constMember_honest`: for every shape with `finalVars ≤ wordVars`, all
claims on `6 + wordVars` variables and every word `g`, the member of the committed table whose
words are all `g` is `Honest` for `finalEvalOf p.finalVars` and `wEvalOf claims`. Its round
polynomials are the true ones (`partialW_split`, `partialW_snoc`), its `β` terms vanish (the
polynomial is constant), and its last two clauses are `wEvalOf_eq_mle` and `finalEvalOf_const`.
`verify_opening_sound_const` is `verify_opening_sound` at every plan-table row with that member
and a claim false of the table: only `hbf` and `¬ merkleCollision` remain.

**Completeness.** `binPcsVerifyAt_complete`: for any `Honest` member whose folds have the final
polynomial's length and claims true of its table, the prover sending the table's lanes, the
member's round polynomials and its folds passes the column checks, the sum-check's final check and
the length check at every coin, so `binPcsVerifyAt` accepts exactly
when the query phase accepts the member's folded final polynomial. `const_complete` is this at the
constant table with the verifier's own evaluations. This is a theorem about `binPcsVerifyAt`, the
model `verify_accept_binPcsVerifyAt` ties `verify` to; it is not a run of `verify` on proof bytes.
Running `verify` in the kernel at a plan row is out of reach: `frobCoeffs` alone squares each of
the 64 dual-basis words up to 63 times (about `1.3 · 10^5` products in `GF(2^64)`, at a measured
few hundred per second of kernel time). The compiled `dsig-kats` cases (`BinPcsVerifyKat`) are
where the running verifier accepts honest Rust proofs.

**`hbf`, and what an instance is.** `CWYZ26_AffineBaseFoldSound p accepts trueFinals mc` is: the
list has at most `p.listBound` members, and if there is no Merkle collision then for every prover
final-polynomial strategy `finalOf` there are a set of bad fold coins `badFold` and per coin a set
of good stage-0 fibers `goodFib` such that (a) an accepted query set whose final polynomial has the
length the verifier accepts (`2^finalVars + 1` coefficients, `shapeBad`) and is no member's fold is
either at bad coins or entirely in `goodFib`, (b) bad coins are at most
`mcaNum / q^2` of the `(q^2)^totalFolds` fold coins, and (c) off the bad coins at most an
`agreement / 2^20` fraction of the fibers is good. `CWYZ26_honest_branch` exhibits instances for
every shape with `1 ≤ listBound` (every plan row, `shipped_listBound_pos`): the query phase that
accepts what `accepts` accepts and also requires the final polynomial to be the true fold `tf`.
With `accepts := baseFoldOf r root pf η α` and `tf` the honest member's folds it accepts every
honest opening the running query phase accepts (`CWYZ26_honest_branch_accepts`). It is not the
running query phase: on openings whose final polynomial is not `tf` it refuses, where the running
one may accept, and bounding those is the paper's content.

What proving `hbf` for `baseFoldOf` itself takes, at the parameters `Row.meets` checks:

1. `[CWYZ26]` Lemma 3.2 (`[MS77]`: a family of subsets of size `≥ a n` with pairwise
   intersections `≤ b n` has at most `(a - b)/(a^2 - b)` members) at level `0`, with
   `a = A_L / n_0`, `b = 2^wordVars / n_0`, applied to the polynomials of degree `≤ 2^wordVars`
   agreeing with the committed word: the first clause, `members.length ≤ listBound`. `lean-real`
   (`DsigReal/ReedSolomon.lean`, `johnson`) proves a Johnson bound for Reed–Solomon codes with
   Mathlib; the main tree cannot import it and has only `unique_decoding_inj`.
2. `[CWYZ26]` Theorem 4.10 (MCA of the affine combiner `A + (α + βY)B` with one-coordinate
   agreement loss, bound (4.13), under (4.1), the interpolation inequality (4.5) and
   `B^2 > n(d + 1)`) at every fold `j`, on the code of degree `2^(wordVars - j)` over the additive
   `GF(2^64)` subspace domain of `n_j` points, threshold `A_j = ceil(θ n_j) - (2^(k-j+1) - 2)`:
   clause (b) with `badFold` the coins at which some fold has correlated agreement without a
   common explainer. Its proof (Lemmas 4.2, 4.3, 4.5, 4.7: a bivariate interpolation explainer,
   root counting, the Johnson bound) needs bivariate polynomials and division over `E`, which
   `Dsig/` does not have.
3. The link from the running query phase to polynomial folding: `foldPair` on a codeword pair is
   the affine fold `p_e + α p_o + β low(Y p_o)` (with the high coefficient) of the polynomial in
   the novel basis of `twBases`, `finalCodeword` is the additive FFT of the final polynomial, and
   `OpenedFibers::rebuild` with `rootFromOpening` reads the committed fibers; then off the bad
   coins an accepted query lies in the agreement set of the stage-0 fibers (clauses (a), (c)).
   None of this is in `Dsig/` today; `fiber_queries_agreement_le` is the counting step after it.
4. Merkle binding: `merkleCollision` instantiated as a collision of `hashLeafGf`/`hashLeafExt`/
   `hashNode` reached by `rootFromOpening`.
-/

namespace Dsig.Spine.BinPcsVerifySound

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing Dsig.Spine.BinPcsVerify
open Dsig.Crypto.RingSwitchSubfield Dsig.Spine.BinPcsVerifyEval
open Dsig.Category (mle bit mle_bits)
open Dsig.ConcreteSecurity.BinPcsPlan (Row shippedRows)

/-! ## A. The final evaluation of a constant final polynomial -/

theorem mono_zero : ∀ r : List E, mono r 0 = one
  | [] => rfl
  | q :: r => by
    show mul (if 0 % 2 = 1 then q else one) (mono r (0 / 2)) = one
    rw [Nat.zero_div, mono_zero r]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, mul_one]

theorem getD_const (c : E) (n y : Nat) :
    (c :: List.replicate n zero).getD y zero = if y = 0 then c else zero := by
  cases y with
  | zero => rfl
  | succ y =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    split <;> rfl

theorem take_const (c : E) (fv : Nat) :
    (c :: List.replicate (2 ^ fv) zero).take (2 ^ fv) = c :: List.replicate (2 ^ fv - 1) zero := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ fv = k + 1 := ⟨2 ^ fv - 1, by have := Nat.two_pow_pos fv; omega⟩
  rw [hk, List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel, Nat.min_eq_left (Nat.le_succ k)]

theorem finalEvalOf_const (fv : Nat) (c : E) (rTail : List E) (hr : rTail.length = fv) :
    finalEvalOf fv (c :: List.replicate (2 ^ fv) zero) rTail = c := by
  rw [finalEvalOf_eq_monoSum fv _ rTail (by simp) hr, take_const, monoSum,
    rsum_single _ 0 (fun y hy => by rw [getD_const]; simp only [hy, ↓reduceIte, zero_mul]), getD_const, hr]
  simp only [Nat.two_pow_pos, ↓reduceIte, mono_zero, mul_one]

theorem rsum_sub' (f g : Nat → E) :
    ∀ n : Nat, rsum n (fun y => sub (f y) (g y)) = sub (rsum n f) (rsum n g)
  | 0 => by show zero = sub zero zero; rw [sub_self]
  | n + 1 => by
    show add (rsum n _) (sub (f n) (g n)) = sub (add (rsum n f) (f n)) (add (rsum n g) (g n))
    rw [rsum_sub' f g n]; field_alg

theorem add_congr' {a b c d : E} (h1 : a = c) (h2 : b = d) : add a b = add c d := by rw [h1, h2]

/-! ## B. An honest member: a constant table -/

/-- The weight table on bit strings. -/
def wf (wv : Nat) (claims : List (Claim E)) (η α : E) (bs : List Bool) : E :=
  trueWeight wv claims η α (bitsNat bs)

/-- The weight's multilinear extension after the round coins `pref`, summed over the cube of the
rounds left. -/
def partialW (wv : Nat) (claims : List (Claim E)) (η α : E) (pref : List (E × E)) : E :=
  rsum (2 ^ (wv - pref.length)) fun y =>
    mle (pref.map Prod.fst ++ (lsbBits (wv - pref.length) y).map bit) (wf wv claims η α)

/-- **The member of a constant table.** Every word of the committed table is `g`: its polynomial
is the constant `g` (monomial coefficients `g, 0, …, 0`), every fold of it is `g` with `2^fv`
zero coefficients after it, and the sum-check's true partial sums are `g` times the weight's
partial sums (`partialW`); the round polynomials are linear and the `β` terms vanish, as the
Rust prover's `e = (<low(Y p_o), ·>)` does when `p_o = 0`. -/
def constMember (wv fv : Nat) (claims : List (Claim E)) (g : GF2_64) : (BinPcsMember bin320) where
  wTable := fun _ => g
  Tsum η α pref := mul (ofLimb0 g) (partialW wv claims η α pref)
  Q η α pref := ⟨[mul (ofLimb0 g) (partialW wv claims η α (pref ++ [(zero, zero)])),
    mul (ofLimb0 g) (sub (partialW wv claims η α (pref ++ [(one, zero)]))
      (partialW wv claims η α (pref ++ [(zero, zero)])))]⟩
  E _ _ _ := ⟨[]⟩
  trueP _ := ofLimb0 g
  trueFinal _ := ofLimb0 g :: List.replicate (2 ^ fv) zero

theorem mle_interp (f : List Bool → E) (a : E) : ∀ (u v : List E),
    mle ((u ++ [a]) ++ v) f =
      add (mle ((u ++ [zero]) ++ v) f) (mul a (sub (mle ((u ++ [one]) ++ v) f) (mle ((u ++ [zero]) ++ v) f)))
  | [], v => by
    simp only [List.nil_append, List.cons_append, mle]
    field_alg
  | r :: u, v => by
    simp only [List.cons_append, mle]
    rw [mle_interp (fun bs => f (false :: bs)) a u v, mle_interp (fun bs => f (true :: bs)) a u v]
    simp only [List.append_assoc]
    field_alg

theorem partialW_snoc (wv : Nat) (claims : List (Claim E)) (η α : E) (pref : List (E × E)) (x : E × E) :
    partialW wv claims η α (pref ++ [x]) =
      add (partialW wv claims η α (pref ++ [(zero, zero)]))
        (mul x.1 (sub (partialW wv claims η α (pref ++ [(one, zero)]))
          (partialW wv claims η α (pref ++ [(zero, zero)])))) := by
  unfold partialW
  simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons, List.map_nil]
  rw [rsum_congr' _ (fun y _ => mle_interp (wf wv claims η α) x.1 (pref.map Prod.fst)
      ((lsbBits (wv - (pref.length + 1)) y).map bit)), rsum_add', rsum_mul', rsum_sub']

theorem partialW_split (wv : Nat) (claims : List (Claim E)) (η α : E) (pref : List (E × E))
    (h : pref.length < wv) :
    partialW wv claims η α pref =
      add (partialW wv claims η α (pref ++ [(zero, zero)])) (partialW wv claims η α (pref ++ [(one, zero)])) := by
  unfold partialW
  simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons, List.map_nil]
  have hk : wv - pref.length = (wv - (pref.length + 1)) + 1 := by omega
  rw [hk, Nat.pow_succ, show 2 ^ (wv - (pref.length + 1)) * 2 = 2 * 2 ^ (wv - (pref.length + 1)) from
    Nat.mul_comm _ _, rsum_even_odd]
  refine add_congr' ?_ ?_
  · refine rsum_congr' _ fun y _ => ?_
    rw [lsbBits_even]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · refine rsum_congr' _ fun y _ => ?_
    rw [lsbBits_odd]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
    rfl

theorem partialW_nil (wv : Nat) (claims : List (Claim E)) (η α : E) :
    partialW wv claims η α [] = rsum (2 ^ wv) fun y => trueWeight wv claims η α y := by
  unfold partialW
  simp only [List.length_nil, Nat.sub_zero, List.map_nil, List.nil_append]
  refine rsum_congr' _ fun y hy => ?_
  rw [mle_bits]
  unfold wf
  rw [bitsNat_lsbBits wv y hy]

theorem partialW_full (wv : Nat) (claims : List (Claim E)) (η α : E) (rs : List (E × E))
    (h : rs.length = wv) :
    partialW wv claims η α rs = mle (rs.map Prod.fst) (wf wv claims η α) := by
  unfold partialW
  rw [h, Nat.sub_self]
  show add zero (mle (rs.map Prod.fst ++ (lsbBits 0 0).map bit) _) = _
  rw [zero_add]
  show mle (rs.map Prod.fst ++ []) _ = _
  rw [List.append_nil]

/-- **`hhonest` is met by the verifier's own evaluations.** For any shape whose final polynomial
has at most as many variables as the word, any claims on `6 + wordVars` variables and any word
`g`, the member of the constant table `g` is `Honest` for `finalEvalOf p.finalVars` and
`wEvalOf claims`: the evaluations `verify` computes. -/
theorem constMember_honest (p : BinPcsShape) (hfv : p.finalVars ≤ p.wordVars)
    (claims : List (Claim E)) (hcl : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars) (g : GF2_64) :
    (constMember p.wordVars p.finalVars claims g).Honest p claims none (finalEvalOf p.finalVars)
      (wEvalOf claims) := by
  refine ⟨fun η α => ?_, fun η α rs hrs => ?_, fun _ _ _ _ => by simp [constMember],
    fun _ _ _ _ => by simp [constMember], fun η α pref hp => ?_, fun η α pref x hp => ?_,
    fun rs hrs => ?_⟩
  · simp only [constMember]
    rw [query_eq_rsum_trueWeight, partialW_nil, ← rsum_mul']
    rfl
  · simp only [constMember]
    rw [partialW_full _ _ _ _ rs hrs, wEvalOf_eq_mle claims η α _ (by
      intro cl hc; rw [List.length_map, hrs]; exact hcl cl hc)]
    unfold wf
    rw [List.length_map, hrs]
  · simp only [constMember, UniPoly.eval, UniPoly.evalCoeffs]
    rw [partialW_split _ _ _ _ pref hp]
    field_alg
  · simp only [constMember]
    rw [partialW_snoc _ _ _ _ pref x]
    cases decide (pref.length < p.totalFolds) <;>
      simp only [affNext, UniPoly.eval, UniPoly.evalCoeffs, Bool.false_eq_true, ↓reduceIte] <;>
      field_alg
  · show finalEvalOf p.finalVars (ofLimb0 g :: List.replicate (2 ^ p.finalVars) zero) _ = ofLimb0 g
    exact finalEvalOf_const _ _ _ (by
      rw [List.length_drop, List.length_map, hrs]; unfold BinPcsShape.totalFolds; omega)

/-- The constant table's claims: `m~(z) = Σ_{u < 64} eq(z[..6], u) bit_u(g)`. -/
theorem constTable_holds (g : GF2_64) (z : List E) (hz : 6 ≤ z.length) :
    mle z (committedBitTable fun _ => g) =
      laneDot (z.take 6) (trueLane (fun _ => g) (z.drop 6)) :=
  mle_committedBitTable_eq_laneDot _ z hz


/-! ## D. Completeness: an honest member's prover passes the checks before the query phase -/

theorem affRun_honest (p : BinPcsShape) (claims : List (Claim E)) (finalEval : List E → List E → E)
    (wEval : E → E → List E → E) (m : (BinPcsMember bin320)) (hm : m.Honest p claims none finalEval wEval) (η α : E) :
    ∀ (rs pref : List (E × E)), pref.length + rs.length = p.wordVars →
      affRun (fun pref => (m.Q η α pref, m.E η α pref)) p.totalFolds pref (m.Tsum η α pref) rs =
        some (m.Tsum η α (pref ++ rs))
  | [], pref, _ => by simp [affRun]
  | x :: rs, pref, h => by
    have hlt : pref.length < p.wordVars := by simp at h; omega
    have hok : affOk (decide (pref.length < p.totalFolds)) (m.Q η α pref) (m.E η α pref)
        (m.Tsum η α pref) = true := by
      unfold affOk
      by_cases hd : pref.length < p.totalFolds
      · simp [hd, hm.2.2.1 η α pref hlt, hm.2.2.2.1 η α pref hd, hm.2.2.2.2.1 η α pref hlt]
      · simp [hd, hm.2.2.1 η α pref hlt, hm.2.2.2.2.1 η α pref hlt]
    simp only [affRun, hok, ↓reduceIte]
    rw [← hm.2.2.2.2.2.1 η α pref x hlt,
      affRun_honest p claims finalEval wEval m hm η α rs (pref ++ [x]) (by simp at h ⊢; omega),
      List.append_assoc, List.singleton_append]

theorem map_range_getD {β : Type} (f : Claim E → β) : ∀ l : List (Claim E),
    (List.range l.length).map (fun i => f (l.getD i ([], zero))) = l.map f
  | [] => rfl
  | c :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons]
    rw [← map_range_getD f l]
    rfl

/-- The ring switch is complete: the lanes of the committed table give the verifier's `sigma`
equal to the query the true sum-check starts from. -/
theorem honest_sigma (wv : Nat) (claims : List (Claim E)) (hcl : ∀ cl ∈ claims, cl.1.length = 6 + wv)
    (wTable : Nat → GF2_64) (η α : E) :
    sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length
      (fun i u => trueLane wTable ((claims.getD i ([], zero)).1.drop 6) u) η) k)) α =
    query 320 (2 ^ wv) (fun k y => extBit (combinedHiWeight wv claims η y) k)
      (fun y => ofLimb0 (wTable y)) α := by
  have hlane : combinedProverLane claims.length
      (fun i u => trueLane wTable ((claims.getD i ([], zero)).1.drop 6) u) η =
      fun u => rsum (2 ^ wv) (fun y => mul (ind ((wTable y).val.testBit u)) (combinedHiWeight wv claims η y)) := by
    funext u
    unfold combinedProverLane
    rw [map_range_getD (fun cl => trueLane wTable (cl.1.drop 6) u)]
    have hmap : (claims.map fun cl => trueLane wTable (cl.1.drop 6) u) =
        (claims.map fun cl y => eqCube (cl.1.drop 6) (lsbBits wv y)).map
          (fun w => rsum (2 ^ wv) (fun y => mul (ind ((wTable y).val.testBit u)) (w y))) := by
      rw [List.map_map]
      refine List.map_congr_left fun cl hc => ?_
      have hwv : (cl.1.drop 6).length = wv := by rw [List.length_drop, hcl cl hc]; omega
      rw [trueLane_eq_rsum, hwv]
      rfl
    rw [hmap, rlc_rsum_scale]
    refine rsum_congr' _ fun y _ => ?_
    unfold combinedHiWeight
    rw [List.map_map]
    rfl
  rw [hlane, query_eq_sigma_row]
  unfold sigma
  rw [cl_congr 320 _ _ (fun k _ => packedRow_eq_ring_row bin320 wTable (combinedHiWeight wv claims η) k (2 ^ wv))]

/-- **Completeness of the opening's checks for an honest member.** For any member `m` that is
`Honest` for the evaluations `finalEval`, `wEval`, whose folds have `2^finalVars + 1` coefficients,
and claims true of its table, the prover that sends the table's lanes, the member's round
polynomials and its folds passes the column checks, the sum-check's final check and the final
polynomial's length check at every coin: `binPcsVerifyAt` accepts exactly when the query phase
does, on the member's own folded final polynomial. -/
theorem binPcsVerifyAt_complete (p : BinPcsShape) (claims : List (Claim E))
    (hcl : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (finalEval : List E → List E → E) (wEval : E → E → List E → E)
    (m : (BinPcsMember bin320)) (hm : m.Honest p claims none finalEval wEval)
    (hlen : ∀ rFold, (m.trueFinal rFold).length = 2 ^ p.finalVars + 1)
    (htrue : ∀ cl ∈ claims, cl.Holds (committedBitTable m.wTable))
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (η α : E) (rs : List (E × E)) (qIdx : List Nat) (hrs : rs.length = p.wordVars) :
    binPcsVerifyAt bin320 p claims none (fun i u => trueLane m.wTable ((claims.getD i ([], zero)).1.drop 6) u)
      (fun η α pref => (m.Q η α pref, m.E η α pref)) (fun _ _ rFold => m.trueFinal rFold)
      finalEval wEval baseFoldAccepts η α rs qIdx =
    baseFoldAccepts η α (rs.take p.totalFolds) (m.trueFinal (rs.take p.totalFolds)) qIdx := by
  have hcols : ((List.range claims.length).all fun i =>
      decide (laneDot ((claims.getD i ([], zero)).1.take 6)
        (fun u => trueLane m.wTable ((claims.getD i ([], zero)).1.drop 6) u) =
          (claims.getD i ([], zero)).2)) = true := by
    refine List.all_eq_true.mpr fun i hi => decide_eq_true ?_
    have hi' := List.mem_range.mp hi
    rw [getD_eq_getElem_claim claims hi']
    have hz : 6 ≤ claims[i].1.length := by rw [hcl _ (List.getElem_mem hi')]; omega
    rw [← mle_committedBitTable_eq_laneDot _ _ hz]
    exact htrue _ (List.getElem_mem hi')
  have hrun := affRun_honest p claims finalEval wEval m hm η α rs [] (by simpa using hrs)
  simp only [List.nil_append] at hrun
  have hend : m.Tsum η α rs = mul (finalEval (m.trueFinal (rs.take p.totalFolds))
      ((rs.map Prod.fst).drop p.totalFolds)) (wEval η α (rs.map Prod.fst)) := by
    rw [hm.2.1 η α rs hrs, hm.2.2.2.2.2.2 rs hrs]
  have hT0 := hm.1 η α
  unfold binPcsVerifyAt
  dsimp only [Option.map, withWord] at hT0 ⊢
  rw [honest_sigma p.wordVars claims hcl m.wTable η α, ← hT0, hrun, hend, hcols]
  simp [hlen]

/-- The constant table's honest prover passes every check before the query phase, with the
verifier's own `finalEvalOf` and `wEvalOf`, on claims true of the table. -/
theorem const_complete (p : BinPcsShape) (hfv : p.finalVars ≤ p.wordVars) (claims : List (Claim E))
    (hcl : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars) (g : GF2_64)
    (htrue : ∀ cl ∈ claims, cl.Holds (committedBitTable fun _ => g))
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (η α : E) (rs : List (E × E)) (qIdx : List Nat) (hrs : rs.length = p.wordVars) :
    let m := constMember p.wordVars p.finalVars claims g
    binPcsVerifyAt bin320 p claims none (fun i u => trueLane m.wTable ((claims.getD i ([], zero)).1.drop 6) u)
      (fun η α pref => (m.Q η α pref, m.E η α pref)) (fun _ _ rFold => m.trueFinal rFold)
      (finalEvalOf p.finalVars) (wEvalOf claims) baseFoldAccepts η α rs qIdx =
    baseFoldAccepts η α (rs.take p.totalFolds) (m.trueFinal (rs.take p.totalFolds)) qIdx :=
  binPcsVerifyAt_complete p claims hcl _ _ _ (constMember_honest p hfv claims hcl g)
    (fun _ => by simp [constMember]) htrue baseFoldAccepts η α rs qIdx hrs

/-! ## C. The proximity hypothesis on the honest branch -/

set_option exponentiation.threshold 1024

/-- `[CWYZ26]`'s hypothesis is met by any query phase that also requires the final polynomial to
be the one true fold `tf`: on that branch there is nothing for the proximity result to catch.
With `accepts` the running query phase (`baseFoldOf`) and `tf` the honest member's folds, this
query phase accepts every opening the running one accepts with the honest final polynomial
(`CWYZ26_honest_branch_accepts`), so the hypothesis is not met only by refusing everything. It
says nothing about openings whose final polynomial is not `tf`: that is the content of the
paper's Theorem 4.10, see the header. -/
theorem CWYZ26_honest_branch (p : BinPcsShape)
    (accepts : List (E × E) → List E → List Nat → Bool) (tf : List (E × E) → List E)
    (hl : 1 ≤ p.listBound) (merkleCollision : Prop) :
    CWYZ26_AffineBaseFoldSound bin320 p (fun rFold fin qIdx => accepts rFold fin qIdx && decide (fin = tf rFold))
      [tf] merkleCollision := by
  refine ⟨hl, fun _ finalOf => ⟨fun _ => false, fun _ _ => false, fun rFold qIdx _ _ hne hacc => ?_, ?_,
    fun _ _ => ?_⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact absurd hacc.2 (hne tf List.mem_cons_self)
  · have h0 : (Dsig.Piop.Twist.tuples (coinPairs bin320.elems bin320.elems) p.totalFolds).filter
        (fun _ => false) = [] := List.filter_eq_nil_iff.mpr fun _ _ h => Bool.noConfusion h
    rw [h0, List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
  · have h0 : (List.range p.numFibers).countP (fun _ => false) = 0 :=
      List.countP_eq_zero.mpr fun _ _ h => Bool.noConfusion h
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _

/-- Every plan-table row's list bound admits the one-member list. -/
theorem shipped_listBound_pos : ∀ r ∈ shippedRows, 1 ≤ r.shape.listBound := by
  decide +kernel

theorem CWYZ26_honest_branch_accepts (accepts : List (E × E) → List E → List Nat → Bool)
    (tf : List (E × E) → List E) (rFold : List (E × E)) (qIdx : List Nat) :
    (accepts rFold (tf rFold) qIdx && decide (tf rFold = tf rFold)) = accepts rFold (tf rFold) qIdx := by
  simp

/-! ## The tooth: `verify_opening_sound` for the constant table, without `hhonest` and `hfalse` -/

theorem shipped_finalVars_le : ∀ r ∈ shippedRows, r.shape.finalVars ≤ r.shape.wordVars := by
  decide

/-- The shipped rows admit `GF(2^320)`, the field this verifier reads. -/
theorem shippedRows_fieldBits : ∀ r ∈ shippedRows, r.target.fieldBits ≤ 320 :=
  fun r _ => r.target.fieldBits_le_320

/-- **`verify_opening_sound` with the member built.** At every plan-table row, for a committed
constant table `g` and claims at least one of which is false of it, the verifier that runs accepts
on at most `2^-openingBits` of the grinding words and coins, at every digest width `ms`, under
`[CWYZ26]` for the query phase and no Merkle collision. `hhonest` (`constMember_honest`) and `hfalse` (the false claim) are
discharged; what is left is the proximity hypothesis `hbf`. -/
theorem verify_opening_sound_const (ms : MerkleSuite) (r : Row) (hr : r ∈ shippedRows) (root : Bytes) (pf : Proof)
    (N : Nat) (hN : 0 < N) (claims : List (Claim E))
    (hK : claims.length ≤ Dsig.ConcreteSecurity.BinPcsPlan.Row.maxClaims)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars) (g : GF2_64)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable fun _ => g))
    (merkleCollision : Prop)
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound bin320 r.shape (baseFoldOf ms r root pf η α)
      [(constMember r.shape.wordVars r.shape.finalVars claims g).trueFinal] merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let p := r.shape
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (Dsig.Piop.Twist.tuples (coinPairs S S) p.wordVars)
        (Dsig.ConcreteSecurity.words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt bin320 p claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
        (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf ms r root pf)
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Dsig.ConcreteSecurity.Frac.ofDiv accPow.length AllCoinsPow.length ≤
      Dsig.ConcreteSecurity.Frac.twoNeg r.openingBits :=
  verify_opening_sound ms r (Dsig.ConcreteSecurity.BinPcsPlan.shippedRows_opening_sound r hr)
    (shippedRows_fieldBits r hr) root pf N hN claims hK hclLen merkleCollision
    [constMember r.shape.wordVars r.shape.finalVars claims g]
    (fun m hm => by
      rw [List.mem_singleton.mp hm]
      exact constMember_honest r.shape (shipped_finalVars_le r hr) claims hclLen g)
    hbf (fun m hm => by rw [List.mem_singleton.mp hm]; exact hfalse) hnocoll

#assert_std_axioms finalEvalOf_const constMember_honest binPcsVerifyAt_complete const_complete
  CWYZ26_honest_branch shipped_listBound_pos verify_opening_sound_const

end Dsig.Spine.BinPcsVerifySound
