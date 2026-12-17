/-
# `Dsig.Spine.IntMulSound.Compose` — the multiplier's receiver as one counted reduction

`Plan.chain` is the receiver of `dsig_slab::intmul::IntMulCo` for a `Plan`, the committed words
`seg`, the committed mask bits `mbit`, the public mask basis and the generator `g`: the steps of
`Dsig.Spine.IntMulSound.Steps` and `Dsig.Spine.IntMulSound.Bits` on the tables of
`Dsig.Spine.IntMulSound.Instance`, in protocol order (root, variable-base tree, columns and
Frobenius step, forest batching, base forest, linear tree, bit batching and gather, mask), and a
last receiver step that hands the two evaluation claims to the polynomial commitment: the
segment's extension at `(θ, ρ_w)` and the mask's at `τ` (`Plan.finalOut`).

* `Plan.chain_sound`: from "every row of the segment holds" to the two evaluation claims,
  round by round.
* `Plan.chain_degSum` (the error budget): the flips sum to
  `Dsig.Spine.IntMulExponent.errorNumerator n m ka kb kc κ K`.
* `Plan.chain_count`: **for every prover strategy and every committed segment and mask on which
  some row `x < count` is not satisfied, the challenge tuples from a duplicate-free `S` on which
  the receiver accepts and both evaluation claims are true of the committed tables number at most
  `errorNumerator · |S|^(N - 1)` of the `|S|^N` tuples.**
* `chain_count_generator`: the same for `GF(2^320)` and the generator `1 + XY` of the Rust, whose
  order is `Dsig.Spine.IntMulOrder.generator_hasOrder`.

* `Plan.chain_run_public`: the receiver reads no committed data. Two committed segments and
  masks give receivers with the same challenges and the same run (`Red.SameRun`); the committed
  tables enter only the claims.

The receiver's last step also checks the lengths of the points it built (true of every run on
`N` challenges). The link from `Plan.chain` to `verify_in` in
`crates/dsig-slab/src/intmul.rs` is by reading only.
-/
import Dsig.Spine.IntMulSound.Instance
import Dsig.Spine.IntMulOrder
import Dsig.Piop.TwistEndToEndChar2

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow)
open Dsig.Spine.IntMulExponent (HasOrder errorNumerator)
open Dsig.Compiler.SlabSum (order)

/-- A tree claim: a point and a value. -/
abbrev PtC (R : Type) := List R × R
/-- What the column phase ends in: `((x3, γ), Q)`, `r2`, the sent `Âbar_k` and `B_k`. -/
abbrev ColC (R : Type) := Ctx4 R × List R × List R
/-- The claims after the three trees: the forest's leaf claim, the column phase, the linear
tree's leaf claim. -/
abbrev LeafC (R : Type) := PtC R × (ColC R × PtC R)
/-- After the gather: `((y, η), θ)`, `ρ_w`, the segment value. -/
abbrev BitC (R : Type) := ((LeafC R × R) × List R) × List R × R
/-- After the mask reduction: `(z, η_m)`, `τ`, the mask value. -/
abbrev MaskC (R : Type) := (BitC R × R) × List R × R
/-- The two evaluation claims: segment value, mask value, segment point, mask point. -/
abbrev Final (R : Type) := R × R × List R × List R

namespace Plan

section Chain

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
variable (P : Plan) (seg : Nat → BitVec 64) (g : R) (basis : Nat → R) (mbit : Nat → Bool)

/-- The sent `B_k` are `bSum`. -/
def bOK (co : ColC R) : Bool :=
  (List.range P.K).all fun k =>
    decide (co.2.2.getD (P.K + k) zero = bSum (P.cols seg g) co.1.1.1.1 co.1.1.2 co.2.1 k)

/-- What the forest batching carries besides the product bases. -/
def okD (x : ColC R × PtC R) : Bool :=
  (ok4 (P.cols seg g) (P.mask basis mbit).q P.n P.kb x.1.1 && P.bOK seg g x.1)
    && treeIn ((P.lin seg g).leaf P.n) P.n P.kc x.2

/-- What the linear tree carries of the column phase. -/
def inCO (co : ColC R) : Bool :=
  (ok4 (P.cols seg g) (P.mask basis mbit).q P.n P.kb co.1 && P.bOK seg g co)
    && decide (co.2.1.length = P.n)

/-- The lengths of the forest's leaf point, the linear tree's leaf point and `r2`. -/
def lensY (y : LeafC R) : Bool :=
  decide (y.1.1.length = P.n + P.κ + P.ka) && decide (y.2.2.1.length = P.n + P.kc)
    && decide (y.2.1.2.1.length = P.n)

/-- What the bit batching carries: the lengths and the mask claims. -/
def okY (y : LeafC R) : Bool :=
  P.lensY y && ok4 (P.cols seg g) (P.mask basis mbit).q P.n P.kb y.2.1.1

/-- Step 7's batch: `L_A` (group `0`, the `a` runs at `r3`), `L_C` (group `1`, the `c` runs at
`r4`), `B_k` (group `2 + k`, run `b_k` at `r2`), with `bit_coefs`'s coefficients. -/
def batch : Batch (LeafC R) R where
  NG := P.K + 2
  grp ρ := if ρ < 2 * P.K then (if ρ % 2 = 0 then 0 else 2 + ρ / 2) else 1
  vals y t := if t = 0 then add y.1.2 one else if t = 1 then add y.2.2.2 one
    else y.2.1.2.2.getD (P.K + (t - 2)) zero
  coef y ρ s := if ρ < 2 * P.K then
      (if ρ % 2 = 0 then P.coefA g ((y.1.1.drop P.n).take P.κ) (y.1.1.drop (P.n + P.κ)) (ρ / 2) s
        else P.coefB y.2.1.1.1.1.1 y.2.1.1.1.2 y.2.1.2.1 (ρ / 2) s)
    else P.coefC g (y.2.2.1.drop P.n) (ρ - 2 * P.K) s
  pts y ρ := if ρ < 2 * P.K then (if ρ % 2 = 0 then y.1.1.take P.n else y.2.1.2.1)
    else y.2.2.1.take P.n

/-- The lengths the last step checks. -/
def lensH (z : BitC R) : Bool :=
  P.lensY z.1.1.1 && decide (z.1.1.1.2.1.1.1.1.1.length = P.n)
    && decide (z.1.1.1.2.1.1.1.1.2.1.length = P.kb) && decide (z.1.1.1.2.1.1.1.2.length = P.kb)
    && (List.range P.M).all (fun ρ => decide (((P.batch g).pts z.1.1.1 ρ).length = P.n))
    && decide (z.1.2.length = 6) && decide (z.2.1.length = P.m)

/-- What the mask reduction carries: the lengths and the segment claim. -/
def okH (z : BitC R) : Bool :=
  P.lensH g z && decide (z.2.2 = mle ((P.words seg).bitsAt z.1.2) z.2.1)

/-- The mask claim `A`'s value `s_v + 1 + Σ_c eq(ρ_v, c) (ŝ_c + 1)`. -/
def valA (z : BitC R) : R :=
  add (add z.1.1.1.2.1.1.1.1.2.2.1 one)
    (sumTo (fun c => mul (eqTab z.1.1.1.2.1.1.1.1.2.1 c) (add (sHatAt z.1.1.1.2.1.1.1.1 c) one)) P.LB)

/-- The receiver's last step: check the lengths and hand over the two evaluation claims. -/
def finalCheck (o : MaskC R) (_ : List R) : Option (Final R) :=
  if P.lensH g o.1.1 = true ∧ o.2.1.length = 9 + P.kb
  then some (o.1.1.2.2, o.2.2, o.1.1.1.2 ++ o.1.1.2.1, o.2.1) else none

/-- **The two evaluation claims**: the segment value is the committed segment's extension at
`(θ, ρ_w)` and the mask value is the committed mask's extension at `τ`. -/
def finalOut (b : Final R) : Bool :=
  decide (b.1 = mle (P.words seg).segTab b.2.2.1) && decide (b.2.1 = mle (P.mask basis mbit).tab b.2.2.2)

/-- **The receiver.** Steps 1 to 9 of the protocol and the hand-over of the evaluation claims. -/
def chain : Red R Unit (Final R) :=
  ((((((((rootRed P.n P.kb P.kc ((P.cols seg g).leaf P.n) ((P.lin seg g).leaf P.n)).comp
    ((treeRed 10 11 ((P.cols seg g).leaf P.n) P.n P.kb).frame
      (treeIn ((P.lin seg g).leaf P.n) P.n P.kc))).comp
    ((colRed (P.cols seg g) (P.mask basis mbit).q P.n P.kb).frame
      (treeIn ((P.lin seg g).leaf P.n) P.n P.kc))).comp
    (forestBatch P.n P.κ P.K (P.cols seg g).abar (fun x : ColC R × PtC R => x.1.2.1)
      (fun x k => x.1.2.2.getD k zero) (P.okD seg g basis mbit))).comp
    ((treeRed 12 13 ((P.forest seg g).leaf P.n) (P.n + P.κ) P.ka).frame
      (fun x => P.okD seg g basis mbit x && decide (x.1.2.1.length = P.n)))).comp
    (((treeRed 14 15 ((P.lin seg g).leaf P.n) P.n P.kc).frameL (P.inCO seg g basis mbit)).frameL
      (treeIn ((P.forest seg g).leaf P.n) (P.n + P.κ + P.ka) 0))).comp
    (bitRed (P.words seg) (P.batch g) (P.okY seg g basis mbit))).comp
    (maskRed (P.mask basis mbit) (fun z : BitC R => z.1.1.1.2.1.1.1.1.2.1)
      (fun z => z.1.1.1.2.1.1.1.2) P.valA (fun z => z.1.1.1.2.1.1.2) (P.okH seg g) 19 20)).comp
    (Red.step 0 (P.finalCheck g) (Mask.out (P.mask basis mbit) (P.okH seg g)))

end Chain

section Proofs

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
variable (P : Plan) (seg : Nat → BitVec 64) (g : R) (basis : Nat → R) (mbit : Nat → Bool)

/-! ### The batch on the runs -/

omit [DecidableEq R] in
theorem batch_a (y : LeafC R) (k s : Nat) (hk : k < P.K) :
    (P.batch g).grp (2 * k) = 0
      ∧ (P.batch g).coef y (2 * k) s
          = P.coefA g ((y.1.1.drop P.n).take P.κ) (y.1.1.drop (P.n + P.κ)) k s
      ∧ (P.batch g).pts y (2 * k) = y.1.1.take P.n := by
  simp only [batch, show 2 * k < 2 * P.K from by omega, show 2 * k % 2 = 0 from by omega,
    show 2 * k / 2 = k from by omega, ↓reduceIte, and_self]

omit [DecidableEq R] in
theorem batch_b (y : LeafC R) (k s : Nat) (hk : k < P.K) :
    (P.batch g).grp (2 * k + 1) = 2 + k
      ∧ (P.batch g).coef y (2 * k + 1) s = P.coefB y.2.1.1.1.1.1 y.2.1.1.1.2 y.2.1.2.1 k s
      ∧ (P.batch g).pts y (2 * k + 1) = y.2.1.2.1 := by
  simp only [batch, show 2 * k + 1 < 2 * P.K from by omega, show (2 * k + 1) % 2 = 1 from by omega,
    show (2 * k + 1) / 2 = k from by omega, ↓reduceIte, and_self, Nat.one_ne_zero]

omit [DecidableEq R] in
theorem batch_c (y : LeafC R) (j s : Nat) :
    (P.batch g).grp (2 * P.K + j) = 1
      ∧ (P.batch g).coef y (2 * P.K + j) s = P.coefC g (y.2.2.1.drop P.n) j s
      ∧ (P.batch g).pts y (2 * P.K + j) = y.2.2.1.take P.n := by
  simp only [batch, show ¬ (2 * P.K + j < 2 * P.K) from by omega, Nat.add_sub_cancel_left,
    ↓reduceIte, and_self]

omit [DecidableEq R] in
theorem batch_grp_lt (ρ : Nat) (hρ : ρ < (P.words seg).M) : (P.batch g).grp ρ < (P.batch g).NG := by
  have hρ' : ρ < 2 * P.K + P.J := hρ
  show (if ρ < 2 * P.K then (if ρ % 2 = 0 then 0 else 2 + ρ / 2) else 1) < P.K + 2
  split
  · split <;> omega
  · omega

omit [DecidableEq R] in
/-- Group `t`'s sum over the runs `a_k, b_k` and `c_j`. -/
theorem gsum_runs (y : LeafC R) (t : Nat) :
    (P.batch g).gsum (P.words seg) y t
      = add (sumTo (fun k => add
          (if (P.batch g).grp (2 * k) = t then sumTo (fun s => mul ((P.batch g).coef y (2 * k) s)
            (mle ((P.words seg).bitTab (2 * k) s) ((P.batch g).pts y (2 * k)))) (64 * P.W (2 * k))
            else zero)
          (if (P.batch g).grp (2 * k + 1) = t then sumTo (fun s => mul ((P.batch g).coef y (2 * k + 1) s)
            (mle ((P.words seg).bitTab (2 * k + 1) s) ((P.batch g).pts y (2 * k + 1))))
            (64 * P.W (2 * k + 1)) else zero)) P.K)
        (sumTo (fun j => if (P.batch g).grp (2 * P.K + j) = t then
          sumTo (fun s => mul ((P.batch g).coef y (2 * P.K + j) s)
            (mle ((P.words seg).bitTab (2 * P.K + j) s) ((P.batch g).pts y (2 * P.K + j))))
            (64 * P.W (2 * P.K + j)) else zero) P.J) :=
  sumTo_runs _ P.K P.J

omit [DecidableEq R] in
theorem gsum_zero (y : LeafC R) :
    (P.batch g).gsum (P.words seg) y 0
      = sumTo (fun k => sumTo (fun s => mul (P.coefA g ((y.1.1.drop P.n).take P.κ) (y.1.1.drop (P.n + P.κ)) k s)
          (mle ((P.words seg).bitTab (2 * k) s) (y.1.1.take P.n))) (64 * P.W (2 * k))) P.K := by
  rw [gsum_runs, sumTo_eq_zero P.J (fun j _ => ite_eq_right (by rw [(P.batch_c g y j 0).1]; omega)),
    add_zero]
  apply sumTo_congr
  intro k hk
  obtain ⟨ga, -, pa⟩ := P.batch_a g y k 0 hk
  obtain ⟨gb, -, -⟩ := P.batch_b g y k 0 hk
  rw [ite_eq_left ga, ite_eq_right (by rw [gb]; omega), add_zero, pa]
  exact sumTo_congr _ fun s _ => by rw [(P.batch_a g y k s hk).2.1]

omit [DecidableEq R] in
theorem gsum_one (y : LeafC R) :
    (P.batch g).gsum (P.words seg) y 1
      = sumTo (fun j => sumTo (fun s => mul (P.coefC g (y.2.2.1.drop P.n) j s)
          (mle ((P.words seg).bitTab (2 * P.K + j) s) (y.2.2.1.take P.n))) (64 * P.W (2 * P.K + j))) P.J := by
  rw [gsum_runs, sumTo_eq_zero P.K (fun k hk => by
      rw [ite_eq_right (by rw [(P.batch_a g y k 0 hk).1]; omega),
        ite_eq_right (by rw [(P.batch_b g y k 0 hk).1]; omega), add_zero]), zero_add]
  apply sumTo_congr
  intro j _
  obtain ⟨gc, -, pc⟩ := P.batch_c g y j 0
  rw [ite_eq_left gc, pc]
  exact sumTo_congr _ fun s _ => by rw [(P.batch_c g y j s).2.1]

omit [DecidableEq R] in
theorem gsum_b (y : LeafC R) (k : Nat) (hk : k < P.K) :
    (P.batch g).gsum (P.words seg) y (2 + k)
      = sumTo (fun s => mul (P.coefB y.2.1.1.1.1.1 y.2.1.1.1.2 y.2.1.2.1 k s)
          (mle ((P.words seg).bitTab (2 * k + 1) s) y.2.1.2.1)) (64 * P.W (2 * k + 1)) := by
  rw [gsum_runs, sumTo_eq_zero P.J (fun j _ => ite_eq_right (by rw [(P.batch_c g y j 0).1]; omega)),
    add_zero]
  have e : ∀ k', k' < P.K → add
      (if (P.batch g).grp (2 * k') = 2 + k then sumTo (fun s => mul ((P.batch g).coef y (2 * k') s)
        (mle ((P.words seg).bitTab (2 * k') s) ((P.batch g).pts y (2 * k')))) (64 * P.W (2 * k'))
        else zero)
      (if (P.batch g).grp (2 * k' + 1) = 2 + k then sumTo (fun s => mul ((P.batch g).coef y (2 * k' + 1) s)
        (mle ((P.words seg).bitTab (2 * k' + 1) s) ((P.batch g).pts y (2 * k' + 1))))
        (64 * P.W (2 * k' + 1)) else zero)
      = if k' = k then sumTo (fun s => mul (P.coefB y.2.1.1.1.1.1 y.2.1.1.1.2 y.2.1.2.1 k' s)
          (mle ((P.words seg).bitTab (2 * k' + 1) s) y.2.1.2.1)) (64 * P.W (2 * k' + 1)) else zero := by
    intro k' hk'
    obtain ⟨ga, -, -⟩ := P.batch_a g y k' 0 hk'
    obtain ⟨gb, -, pb⟩ := P.batch_b g y k' 0 hk'
    rw [ite_eq_right (by rw [ga]; omega), zero_add, gb, pb]
    by_cases he : k' = k
    · rw [ite_eq_left (by omega), ite_eq_left he]
      exact sumTo_congr _ fun s _ => by rw [(P.batch_b g y k' s hk').2.1]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [sumTo_congr _ e, sumTo_ite_eq _ k P.K hk]

/-! ### The passages between the steps -/

omit [DecidableEq R] in
theorem add_one_cancel (h2 : Char2 R) {a b : R} (h : add a one = add b one) : a = b := by
  calc a = add one (add one a) := (add_cancel_left_char2 h2 one a).symm
    _ = add one (add a one) := by rw [add_comm one a]
    _ = add one (add b one) := by rw [h]
    _ = b := by rw [add_comm b one, add_cancel_left_char2 h2]

/-- The bit batching's input claim gives the three trees' leaf claims and the column phase's
`B_k` (protocol step 7 read backwards: `L_A`, `L_C`, `B_k` are the group sums). -/
theorem bits_to_leaves (h2 : Char2 R) (hP : P.OK) (y : LeafC R)
    (h : ((P.batch g).okP (P.words seg) (P.okY seg g basis mbit) y
      && ((P.batch g).defects (P.words seg) y).all (fun c => decide (c = zero))) = true) :
    (treeIn ((P.forest seg g).leaf P.n) (P.n + P.κ + P.ka) 0 y.1
      && (P.inCO seg g basis mbit y.2.1 && treeIn ((P.lin seg g).leaf P.n) (P.n + P.kc) 0 y.2.2))
      = true := by
  simp only [Batch.okP, okY, lensY, Batch.defects, List.all_map, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Function.comp_apply] at h
  obtain ⟨⟨⟨⟨⟨hpa, hpc⟩, hr2⟩, h4⟩, -⟩, hdef⟩ := h
  have hv : ∀ t, t < P.K + 2 → (P.batch g).vals y t = (P.batch g).gsum (P.words seg) y t :=
    fun t ht => eq_of_sub_eq_zero (hdef t ht)
  -- the forest's leaf claim
  have hA := hv 0 (by omega)
  have hsplit : y.1.1.take P.n ++ ((y.1.1.drop P.n).take P.κ ++ y.1.1.drop (P.n + P.κ)) = y.1.1 := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [show (P.batch g).vals y 0 = add y.1.2 one from rfl, P.gsum_zero seg g y,
    ← P.forest_leaf_mle h2 hP seg g _ _ _ (by rw [List.length_take, hpa]; omega)
      (by rw [List.length_take, List.length_drop, hpa]; omega)
      (by rw [List.length_drop, hpa]; omega), hsplit] at hA
  -- the linear tree's leaf claim
  have hC := hv 1 (by omega)
  rw [show (P.batch g).vals y 1 = add y.2.2.2 one from rfl, P.gsum_one seg g y,
    ← P.lin_leaf_mle h2 hP seg g _ _ (by rw [List.length_take, hpc]; omega)
      (by rw [List.length_drop, hpc]; omega), List.take_append_drop] at hC
  simp only [treeIn, inCO, bOK, lay, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨hpa, decide_eq_true (add_one_cancel h2 hA)⟩, ⟨⟨h4, fun k hk => ?_⟩, hr2⟩,
    ⟨hpc, decide_eq_true (add_one_cancel h2 hC)⟩⟩
  have hB := hv (2 + k) (by omega)
  rw [show (P.batch g).vals y (2 + k) = y.2.1.2.2.getD (P.K + k) zero by
      show (if 2 + k = 0 then _ else if 2 + k = 1 then _ else y.2.1.2.2.getD (P.K + (2 + k - 2)) zero) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show 2 + k - 2 = k by omega],
    P.gsum_b seg g y k hk, ← P.bSum_eq seg g _ _ _ k hk] at hB
  exact hB

/-- The mask reduction's input claim gives the bit batching's output claim: the mask claims `A`
and `C` (the leaf identity and the twisted mask value) are its two defects. -/
theorem mask_to_bits (z : BitC R)
    (h : (P.okH seg g z && ((P.mask basis mbit).defects (fun z : BitC R => z.1.1.1.2.1.1.1.1.2.1)
      (fun z => z.1.1.1.2.1.1.1.2) P.valA (fun z => z.1.1.1.2.1.1.2) z).all
        (fun c => decide (c = zero))) = true) :
    (P.batch g).out (P.words seg) (P.okY seg g basis mbit) z = true := by
  simp only [okH, lensH, lensY, Mask.defects, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpa, hpc⟩, hr2⟩, hr1⟩, hρv⟩, hγ⟩, hpts⟩, hθ⟩, hρw⟩, hseg⟩, hdA, hdC⟩ := h
  simp only [Batch.out, Batch.okG, Batch.okP, okY, lensY, ok4, ok3, claimA, claimC, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨hpa, hpc⟩, hr2⟩, ⟨⟨⟨⟨hr1, hρv⟩, ?_⟩, hγ⟩, ?_⟩⟩, hpts⟩, hθ⟩, hρw⟩, hseg⟩
  · exact (eq_of_sub_eq_zero hdA).symm
  · exact eq_of_sub_eq_zero hdC

/-- The last step: the two evaluation claims and the checked lengths give the mask reduction's
output claim. -/
theorem final_sound :
    (Red.step 0 (P.finalCheck g) (Mask.out (P.mask basis mbit) (P.okH seg g))).Sound
      (Mask.out (P.mask basis mbit) (P.okH seg g)) (P.finalOut seg basis mbit) :=
  Red.step_sound 0 _ _ _ fun o _ b hb hout => by
    simp only [finalCheck] at hb
    split at hb
    · next hc =>
      cases hb
      simp only [finalOut, Bool.and_eq_true, decide_eq_true_eq] at hout
      have hθ : o.1.1.1.2.length = 6 := by
        have := hc.1
        simp only [lensH, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.2
      simp only [Mask.out, okH, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hc.1, ?_⟩, hc.2⟩, hout.2⟩
      rw [mle_bitsAt _ _ _ hθ]
      exact hout.1
    · cases hb

/-- **The receiver's soundness, round by round.** From "every row holds" (the two root tables
agree on every row) to the two evaluation claims. Hypotheses: `h2` (characteristic 2) holds of
`GF(2^320)` (`Dsig.Piop.binExt_char2`); `hP` is the shape check of `IntMulCo::new`, decidable for
a concrete plan. -/
theorem chain_sound (h2 : Char2 R) (hP : P.OK) :
    (P.chain seg g basis mbit).Sound
      (fun _ => true && allZero (fun x => sub (lay ((P.cols seg g).leaf P.n) P.n P.kb x)
        (lay ((P.lin seg g).leaf P.n) P.n P.kc x)) P.n)
      (P.finalOut seg basis mbit) := by
  have sA := rootRed_sound P.n P.kb P.kc ((P.cols seg g).leaf P.n) ((P.lin seg g).leaf P.n)
  have sB := Red.frame_sound (treeRed_sound 10 11 ((P.cols seg g).leaf P.n) P.kb P.n)
    (treeIn ((P.lin seg g).leaf P.n) P.n P.kc)
  have sC := Red.frame_sound (colRed_sound h2 (P.cols seg g) (P.cols_ok seg g) (P.mask basis mbit).q
    P.n P.kb hP.2.2.1) (treeIn ((P.lin seg g).leaf P.n) P.n P.kc)
  have sD := forestBatch_sound P.n P.κ P.ka P.K ((P.forest seg g).leaf P.n) (P.cols seg g).abar
    (fun x k hx hk => P.root_forest seg g hP.2.2.2.2.1 x k hx hk) (fun x : ColC R × PtC R => x.1.2.1)
    (fun x k => x.1.2.2.getD k zero) (P.okD seg g basis mbit)
  have sE := Red.frame_sound (treeRed_sound 12 13 ((P.forest seg g).leaf P.n) P.ka (P.n + P.κ))
    (fun x : ColC R × PtC R => P.okD seg g basis mbit x && decide (x.1.2.1.length = P.n))
  have sF := Red.frameL_sound (Red.frameL_sound (treeRed_sound 14 15 ((P.lin seg g).leaf P.n) P.kc P.n)
    (P.inCO seg g basis mbit)) (treeIn ((P.forest seg g).leaf P.n) (P.n + P.κ + P.ka) 0)
  have sG := bitRed_sound (P.words seg) (P.words_ok hP seg) (P.batch g) (P.batch_grp_lt seg g)
    (P.okY seg g basis mbit)
  have sH := maskRed_sound h2 (P.mask basis mbit) hP.2.2.1 (fun z : BitC R => z.1.1.1.2.1.1.1.1.2.1)
    (fun z => z.1.1.1.2.1.1.1.2) P.valA (fun z => z.1.1.1.2.1.1.2) (P.okH seg g) 19 20
  have sI := P.final_sound seg g basis mbit
  refine Red.comp_sound' (Red.comp_sound' (Red.comp_sound' (Red.comp_sound' (Red.comp_sound'
    (Red.comp_sound' (Red.comp_sound' (Red.comp_sound' sA sB (fun _ h => h)) sC (fun _ h => h))
      sD ?_) sE (fun _ h => h)) sF ?_) sG ?_) sH ?_) sI (fun _ h => h)
  · -- the forest batching's input gives the column phase's output
    intro x h
    simp only [okD, bOK, colOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h ⊢
    obtain ⟨⟨⟨⟨h4, hB⟩, hL⟩, hr2⟩, hz⟩ := h
    refine ⟨⟨⟨⟨h4, hr2⟩, fun k hk => ?_⟩, hB⟩, hL⟩
    have hk' : k < P.K := hk
    have := (allZero_iff _ _).1 hz k (Nat.lt_of_lt_of_le hk' hP.2.1)
    simp only [forestDefect, ite_eq_left hk'] at this
    exact eq_of_sub_eq_zero this
  · -- the linear tree's input gives the forest's output
    intro y h
    simp only [okD, inCO, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, ⟨⟨h4, hB⟩, hr⟩, hL⟩ := h
    exact ⟨h1, ⟨⟨h4, hB⟩, hL⟩, hr⟩
  · exact fun y h => P.bits_to_leaves seg g basis mbit h2 hP y h
  · exact fun z h => P.mask_to_bits seg g basis mbit z h


/-- **The error budget.** The round-by-round bounds of the receiver's steps sum to
`errorNumerator n m ka kb kc κ K`. -/
theorem chain_degSum :
    degSum (P.chain seg g basis mbit).deg 0 (P.chain seg g basis mbit).N
      = errorNumerator P.n P.m P.ka P.kb P.kc P.κ P.K := by
  have hI : degSum (Red.step (R := R) 0 (P.finalCheck g) (Mask.out (P.mask basis mbit) (P.okH seg g))).deg 0
      (Red.step (R := R) 0 (P.finalCheck g) (Mask.out (P.mask basis mbit) (P.okH seg g))).N = 0 := rfl
  simp only [chain, Red.comp_degSum, Red.frame_degSum, Red.frameL_degSum, rootRed_degSum,
    treeRed_degSum, colRed_degSum, forestBatch_degSum, bitRed_degSum, maskRed_degSum, treeNum_eq, hI]
  show _ + (P.K + 2 - 1 + 2 * 6 + 2 * P.m) + (1 + 2 * (P.kb + 9)) + 0 = _
  unfold errorNumerator
  omega

/-- **The multiplier's soundness, counted.** For a generator `g` of order `2^320 - 1`, every
plan passing the shape check, every committed segment `seg` on which some row `x < count` is
not satisfied, every committed mask, every prover strategy `Pr` and every duplicate-free list
`S` of challenge values: the challenge tuples on which the receiver accepts and both evaluation
claims it hands to the commitment are true of the committed tables number at most
`errorNumerator · |S|^N / |S|`. Hypotheses: `h2` by `Dsig.Piop.Twist.binExt_char2`, `hord` by
`Dsig.Spine.IntMulOrder.generator_hasOrder` (both in `chain_count_generator`); `hP` is the shape
check of `IntMulCo::new`, decidable for a concrete plan. -/
theorem chain_count (h2 : Char2 R) (hord : HasOrder g order) (hP : P.OK)
    (hbad : ∃ x, x < P.count ∧ ¬ (P.row x).Sat seg) (S : List R) (hS : S.Nodup) (Pr : Strat R) :
    ((tuples S (P.chain seg g basis mbit).N).filter
        ((P.chain seg g basis mbit).accepts (P.finalOut seg basis mbit) Pr ())).length * S.length
      ≤ errorNumerator P.n P.m P.ka P.kb P.kc P.κ P.K * S.length ^ (P.chain seg g basis mbit).N := by
  obtain ⟨x, hx, hbadx⟩ := hbad
  have hfalse : (true && allZero (fun x => sub (lay ((P.cols seg g).leaf P.n) P.n P.kb x)
      (lay ((P.lin seg g).leaf P.n) P.n P.kc x)) P.n) = false := by
    rw [Bool.true_and]
    exact allZero_false_of_ne _ P.n x (Nat.lt_of_lt_of_le hx hP.1)
      fun hz => P.root_ne seg hord hP x hx hbadx (eq_of_sub_eq_zero hz)
  have h := Red.count (P.chain_sound seg g basis mbit h2 hP) S hS Pr () hfalse
  rwa [P.chain_degSum] at h

theorem chain_N : 6 ≤ (P.chain seg g basis mbit).N := by
  have hb : (bitRed (P.words seg) (P.batch g) (P.okY seg g basis mbit)).N = 1 + 0 + 6 + (0 + P.m) + 0 :=
    rfl
  simp only [chain, Red.comp_N, hb]
  omega

/-- **The multiplier's soundness, counted**, as a fraction of the `|S|^N` challenge tuples: at
most `errorNumerator · |S|^(N - 1)` of them make the receiver accept with true evaluation
claims. Hypotheses as for `chain_count`. -/
theorem chain_count' (h2 : Char2 R) (hord : HasOrder g order) (hP : P.OK)
    (hbad : ∃ x, x < P.count ∧ ¬ (P.row x).Sat seg) (S : List R) (hS : S.Nodup) (Pr : Strat R) :
    ((tuples S (P.chain seg g basis mbit).N).filter
        ((P.chain seg g basis mbit).accepts (P.finalOut seg basis mbit) Pr ())).length
      ≤ errorNumerator P.n P.m P.ka P.kb P.kc P.κ P.K * S.length ^ ((P.chain seg g basis mbit).N - 1) := by
  have h := P.chain_count seg g basis mbit h2 hord hP hbad S hS Pr
  obtain ⟨N', hN'⟩ : ∃ N', (P.chain seg g basis mbit).N = N' + 1 :=
    ⟨(P.chain seg g basis mbit).N - 1, by have := P.chain_N seg g basis mbit; omega⟩
  rw [hN'] at h ⊢
  rw [Nat.add_sub_cancel]
  cases S with
  | nil => simp [tuples]
  | cons a S' =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (by simp)

end Proofs

end Plan

open Dsig.BinField (BinExt320) in
/-- **The multiplier over `GF(2^320)` with the Rust's generator `1 + XY`.** `chain_count'` with
the characteristic and the generator's order discharged:
`Dsig.Piop.Twist.binExt_char2` and `Dsig.Spine.IntMulOrder.generator_hasOrder`. -/
theorem chain_count_generator (P : Plan) (hP : P.OK) (seg : Nat → BitVec 64) (basis : Nat → BinExt320)
    (mbit : Nat → Bool) (hbad : ∃ x, x < P.count ∧ ¬ (P.row x).Sat seg) (S : List BinExt320)
    (hS : S.Nodup) (Pr : Strat BinExt320) :
    ((tuples S (P.chain seg Dsig.Spine.IntMulOrder.generator basis mbit).N).filter
        ((P.chain seg Dsig.Spine.IntMulOrder.generator basis mbit).accepts (P.finalOut seg basis mbit) Pr ())).length
      ≤ errorNumerator P.n P.m P.ka P.kb P.kc P.κ P.K
          * S.length ^ ((P.chain seg Dsig.Spine.IntMulOrder.generator basis mbit).N - 1) :=
  P.chain_count' seg _ basis mbit Dsig.Piop.Twist.binExt_char2 Dsig.Spine.IntMulOrder.generator_hasOrder hP
    hbad S hS Pr

section SameRun

variable {R : Type}

/-- Two reductions with the same number of challenges and the same receiver: on every strategy,
input claim and challenges they run the same checks and leave the same claim. -/
def Red.SameRun {A B : Type} (ρ ρ' : Red R A B) : Prop := ρ.N = ρ'.N ∧ ρ.run = ρ'.run

theorem Red.SameRun.comp {A B C : Type} {ρ₁ ρ₁' : Red R A B} {ρ₂ ρ₂' : Red R B C}
    (h₁ : ρ₁.SameRun ρ₁') (h₂ : ρ₂.SameRun ρ₂') : (ρ₁.comp ρ₂).SameRun (ρ₁'.comp ρ₂') := by
  obtain ⟨hN₁, hr₁⟩ := h₁
  obtain ⟨hN₂, hr₂⟩ := h₂
  refine ⟨by simp only [Red.comp_N, hN₁, hN₂], ?_⟩
  unfold Red.comp
  dsimp only
  rw [hN₁, hr₁, hr₂]

theorem Red.SameRun.frame {A B C : Type} {ρ ρ' : Red R A B} (h : ρ.SameRun ρ') (inC inC' : C → Bool) :
    (ρ.frame inC).SameRun (ρ'.frame inC') := by
  obtain ⟨hN, hr⟩ := h
  refine ⟨hN, ?_⟩
  unfold Red.frame
  dsimp only
  rw [hr]

theorem Red.SameRun.frameL {A B C : Type} {ρ ρ' : Red R A B} (h : ρ.SameRun ρ') (inC inC' : C → Bool) :
    (ρ.frameL inC).SameRun (ρ'.frameL inC') := by
  obtain ⟨hN, hr⟩ := h
  refine ⟨hN, ?_⟩
  unfold Red.frameL
  dsimp only
  rw [hr]

theorem step_sameRun {A B : Type} (k : Nat) (f : A → List R → Option B) (inA inA' : A → Bool) :
    (Red.step k f inA).SameRun (Red.step k f inA') := ⟨rfl, rfl⟩

variable [LawfulIntegralDomain R] [DecidableEq R]

theorem scRed_sameRun {X : Type} (k N : Nat) (D : Nat → Nat) (ts ts' : X → List (Term R))
    (ok ok' : X → Bool) : (scRed k N D ts ok).SameRun (scRed k N D ts' ok') := ⟨rfl, rfl⟩

theorem powRed_sameRun {X : Type} (M : Nat) (cs cs' : X → List R) (ok ok' : X → Bool) :
    (powRed M cs ok).SameRun (powRed M cs' ok') := ⟨rfl, rfl⟩

theorem zeroRed_sameRun {X : Type} (n : Nat) (tab tab' : X → Nat → R) (ok ok' : X → Bool) :
    (zeroRed n tab ok).SameRun (zeroRed n tab' ok') := ⟨rfl, rfl⟩

theorem rootRed_sameRun (n kb kc : Nat) (LV LC LV' LC' : Nat → R) :
    (rootRed n kb kc LV LC).SameRun (rootRed n kb kc LV' LC') := ⟨rfl, rfl⟩

theorem treeRed_sameRun (tagR tagC : Nat) (L L' : Nat → R) :
    ∀ k d, (treeRed tagR tagC L d k).SameRun (treeRed tagR tagC L' d k)
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, d => Red.SameRun.comp ⟨rfl, rfl⟩ (treeRed_sameRun tagR tagC L L' k (d + 1))

theorem colRed_sameRun (C C' : Cols R) (hK : C.K = C'.K) (hLB : C.LB = C'.LB) (hjc : C.jc = C'.jc)
    (q q' : Nat → R) (n kb : Nat) : (colRed C q n kb).SameRun (colRed C' q' n kb) := by
  obtain ⟨K, LB, kc, jc, bits, base, abar⟩ := C
  obtain ⟨K', LB', kc', jc', bits', base', abar'⟩ := C'
  simp only at hK hLB hjc
  subst hK hLB hjc
  have h4 : twistStep (R := R) ⟨K, LB, kc, jc, bits, base, abar⟩
      = twistStep ⟨K, LB, kc', jc, bits', base', abar'⟩ := rfl
  have h5 : frobFinal (R := R) ⟨K, LB, kc, jc, bits, base, abar⟩ n
      = frobFinal ⟨K, LB, kc', jc, bits', base', abar'⟩ n := rfl
  unfold colRed
  rw [h4, h5]
  exact ((((step_sameRun _ _ _ _).comp (zeroRed_sameRun _ _ _ _ _)).comp (step_sameRun _ _ _ _)).comp
    (scRed_sameRun _ _ _ _ _ _ _)).comp (step_sameRun _ _ _ _)

theorem forestBatch_sameRun {X : Type} (n κ K : Nat) (abar abar' : Nat → Nat → R) (r2 : X → List R)
    (Ahat : X → Nat → R) (ok ok' : X → Bool) :
    (forestBatch n κ K abar r2 Ahat ok).SameRun (forestBatch n κ K abar' r2 Ahat ok') := ⟨rfl, rfl⟩

theorem bitRed_sameRun {X : Type} (G G' : Words) (hn : G.n = G'.n) (hm : G.m = G'.m)
    (hc : G.count = G'.count) (hM : G.M = G'.M) (hW : G.W = G'.W) (hrd : G.rd = G'.rd)
    (B : Batch X R) (ok ok' : X → Bool) : (bitRed G B ok).SameRun (bitRed G' B ok') := by
  obtain ⟨n, m, count, M, W, rd, wbit⟩ := G
  obtain ⟨n', m', count', M', W', rd', wbit'⟩ := G'
  simp only at hn hm hc hM hW hrd
  subst hn hm hc hM hW hrd
  have hf : B.gatherFinal ⟨n, m, count, M, W, rd, wbit⟩ = B.gatherFinal ⟨n, m, count, M, W, rd, wbit'⟩ :=
    rfl
  unfold bitRed
  rw [hf]
  exact ((((powRed_sameRun _ _ _ _ _).comp (step_sameRun _ _ _ _)).comp (scRed_sameRun _ _ _ _ _ _ _)).comp
    ((step_sameRun _ _ _ _).comp (scRed_sameRun _ _ _ _ _ _ _))).comp (step_sameRun _ _ _ _)

theorem maskRed_sameRun {X : Type} (Mk Mk' : Mask R) (hkb : Mk.kb = Mk'.kb) (hLB : Mk.LB = Mk'.LB)
    (hjc : Mk.jc = Mk'.jc) (hb : Mk.basis = Mk'.basis) (rhoV gam : X → List R) (valA Qv : X → R)
    (ok ok' : X → Bool) (tagR tagF : Nat) :
    (maskRed Mk rhoV gam valA Qv ok tagR tagF).SameRun (maskRed Mk' rhoV gam valA Qv ok' tagR tagF) := by
  obtain ⟨kb, LB, jc, basis, mbit⟩ := Mk
  obtain ⟨kb', LB', jc', basis', mbit'⟩ := Mk'
  simp only at hkb hLB hjc hb
  subst hkb hLB hjc hb
  have hf : maskFinal (R := R) ⟨kb, LB, jc, basis, mbit⟩ rhoV gam
      = maskFinal ⟨kb, LB, jc, basis, mbit'⟩ rhoV gam := rfl
  unfold maskRed
  rw [hf]
  exact (((powRed_sameRun 2 _ _ _ _).comp (step_sameRun 0 _ _ _)).comp
    (scRed_sameRun _ _ _ _ _ _ _)).comp (step_sameRun _ _ _ _)

/-- **The receiver reads no committed data.** Two committed segments and masks give receivers
with the same challenges and the same run: the committed tables enter `Plan.chain` only through
the claims its soundness is about. -/
theorem Plan.chain_run_public (P : Plan) (seg seg' : Nat → BitVec 64) (g : R) (basis : Nat → R)
    (mbit mbit' : Nat → Bool) : (P.chain seg g basis mbit).SameRun (P.chain seg' g basis mbit') := by
  have sA := rootRed_sameRun P.n P.kb P.kc ((P.cols seg g).leaf P.n) ((P.lin seg g).leaf P.n)
    ((P.cols seg' g).leaf P.n) ((P.lin seg' g).leaf P.n)
  have sB := (treeRed_sameRun 10 11 ((P.cols seg g).leaf P.n) ((P.cols seg' g).leaf P.n) P.kb P.n).frame
    (treeIn ((P.lin seg g).leaf P.n) P.n P.kc) (treeIn ((P.lin seg' g).leaf P.n) P.n P.kc)
  have sC := (colRed_sameRun (P.cols seg g) (P.cols seg' g) rfl rfl rfl (P.mask basis mbit).q
    (P.mask basis mbit').q P.n P.kb).frame (treeIn ((P.lin seg g).leaf P.n) P.n P.kc)
    (treeIn ((P.lin seg' g).leaf P.n) P.n P.kc)
  have sD := forestBatch_sameRun P.n P.κ P.K (P.cols seg g).abar (P.cols seg' g).abar
    (fun x : ColC R × PtC R => x.1.2.1) (fun x k => x.1.2.2.getD k zero) (P.okD seg g basis mbit)
    (P.okD seg' g basis mbit')
  have sE := (treeRed_sameRun 12 13 ((P.forest seg g).leaf P.n) ((P.forest seg' g).leaf P.n) P.ka
    (P.n + P.κ)).frame (fun x : ColC R × PtC R => P.okD seg g basis mbit x && decide (x.1.2.1.length = P.n))
    (fun x => P.okD seg' g basis mbit' x && decide (x.1.2.1.length = P.n))
  have sF := ((treeRed_sameRun 14 15 ((P.lin seg g).leaf P.n) ((P.lin seg' g).leaf P.n) P.kc P.n).frameL
    (P.inCO seg g basis mbit) (P.inCO seg' g basis mbit')).frameL
    (treeIn ((P.forest seg g).leaf P.n) (P.n + P.κ + P.ka) 0)
    (treeIn ((P.forest seg' g).leaf P.n) (P.n + P.κ + P.ka) 0)
  have sG := bitRed_sameRun (P.words seg) (P.words seg') rfl rfl rfl rfl rfl rfl (P.batch g)
    (P.okY seg g basis mbit) (P.okY seg' g basis mbit')
  have sH := maskRed_sameRun (P.mask basis mbit) (P.mask basis mbit') rfl rfl rfl rfl
    (fun z : BitC R => z.1.1.1.2.1.1.1.1.2.1) (fun z => z.1.1.1.2.1.1.1.2) P.valA
    (fun z => z.1.1.1.2.1.1.2) (P.okH seg g) (P.okH seg' g) 19 20
  have sI : (Red.step (R := R) 0 (P.finalCheck g) (Mask.out (P.mask basis mbit) (P.okH seg g))).SameRun
      (Red.step 0 (P.finalCheck g) (Mask.out (P.mask basis mbit') (P.okH seg' g))) := ⟨rfl, rfl⟩
  exact ((((((((sA.comp sB).comp sC).comp sD).comp sE).comp sF).comp sG).comp sH).comp sI)

end SameRun

end Dsig.Spine.IntMulSound
