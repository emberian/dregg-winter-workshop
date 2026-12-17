/-
# `Dsig.Spine.IntMulSound.Bits` — the bit batching and the gather (steps 7 and 8)

After the trees, the receiver holds claims that are linear in the bits of the runs: the base
forest's leaf claim `L_A`, the linear tree's leaf claim `L_C` and the sent `B_k` of the
Frobenius step, each a sum `Σ_R Σ_s coef_R(s) e_R(s)` over the bits `s` of some runs `R`, with
`e_R(s) = Σ_x eq(r_R, x) bit_s(R at row x)` and public coefficients. Step 7 batches them by the
powers of one challenge `η` (`L_A`, `L_C`, `B_k` take `η^0`, `η^1`, `η^(2+k)`) into
`T = Σ_R η^grp(R) Σ_s coef_R(s) e_R(s)` and runs a quadratic sum-check over the six variables `j`
of the bit within a word: `Σ_j Σ_(R,u) w_(R,u)(j) S_(R,u)(j)` with
`w_(R,u)(j) = η^grp(R) coef_R(j + 64 u)` and `S_(R,u)(j) = e_R(j + 64 u)`. Its last claim
`f = Σ_(R,u) w~_(R,u)(θ) S~_(R,u)(θ)` is, with no message from the prover, the sum over the
segment's words `Σ_w Ω[w] bits~(θ, w)` (`gather_identity`), and step 8's quadratic sum-check
over the word variables ends in the segment's extension at `(θ, ρ_w)` (`mle_bitsAt`).

* `Words`: the committed segment and how the runs read it, padding rows reading nothing.
* `Batch`: the claims' grouping, values, coefficients and row points.
* `bitRed_sound`: if some group's sent value is not its sum, the segment claim at the end is
  false except on at most `(NG - 1) + 2·6 + 2 m` challenge values (`bitRed_degSum`).

The link from these definitions to `verify_in` (`bit_coefs`, `gather_weights`) in
`crates/dsig-slab/src/intmul.rs` is by reading only.
-/
import Dsig.Spine.IntMulSound.Steps

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (npow)

section Bits

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The committed word segment and how the runs read it: `M` runs over `count ≤ 2^n` rows, run
`ρ` of `W ρ` words, word `u` of run `ρ` in row `x < count` the segment's word `rd ρ x u < 2^m`;
bit `β` of word `w` is `wbit w β`. A padding row `x ≥ count` reads no word. -/
structure Words where
  n : Nat
  m : Nat
  count : Nat
  M : Nat
  W : Nat → Nat
  rd : Nat → Nat → Nat → Nat
  wbit : Nat → Nat → Bool

/-- The rows fit the row variables and the reads are words of the segment. -/
def Words.OK (G : Words) : Prop :=
  G.count ≤ 2 ^ G.n ∧ ∀ ρ x u, ρ < G.M → x < G.count → u < G.W ρ → G.rd ρ x u < 2 ^ G.m

/-- Bit `s` of run `ρ` over the rows: bit `s % 64` of the run's word `s / 64`, zero on a padding
row. -/
def Words.bitTab (G : Words) (ρ s : Nat) : Nat → R :=
  fun x => if x < G.count then bitVal (G.wbit (G.rd ρ x (s / 64)) (s % 64)) else zero

/-- The committed segment as a bit table, bit `β` of word `w` at `β + 64 w`. -/
def Words.segTab (G : Words) : Nat → R := fun y => bitVal (G.wbit (y / 64) (y % 64))

/-- `bits~(θ, w)`: the extension over the bit position of word `w`'s bits. -/
def Words.bitsAt (G : Words) (θ : List R) : Nat → R :=
  fun w => mle (fun β => bitVal (G.wbit w β)) θ

/-- The claims batched in step 7, over a context `X`: `NG` groups, run `ρ` in group `grp ρ`
(batched by `η^grp ρ`), the sent group values `vals`, the public coefficient `coef ρ s` of bit
`s` of run `ρ` and the row point `pts ρ` of run `ρ`. -/
structure Batch (X R : Type) where
  NG : Nat
  grp : Nat → Nat
  vals : X → Nat → R
  coef : X → Nat → Nat → R
  pts : X → Nat → List R

variable {X : Type}

/-- The value group `g` should have: `Σ_{ρ ∈ g} Σ_{s < 64 W ρ} coef_ρ(s) e_ρ(s)`. -/
def Batch.gsum (B : Batch X R) (G : Words) (x : X) (g : Nat) : R :=
  sumTo (fun ρ => if B.grp ρ = g then sumTo (fun s => mul (B.coef x ρ s)
    (mle (G.bitTab ρ s) (B.pts x ρ))) (64 * G.W ρ) else zero) G.M

/-- The groups' defects, in the order of the powers of `η`. -/
def Batch.defects (B : Batch X R) (G : Words) (x : X) : List R :=
  (List.range B.NG).map fun g => sub (B.vals x g) (B.gsum G x g)

/-- The receiver's batched target `T = Σ_g η^g vals_g`. -/
def Batch.target (B : Batch X R) (x : X) (η : R) : R :=
  sumTo (fun g => mul (npow η g) (B.vals x g)) B.NG

/-- `w_(ρ,u)(j) = η^grp(ρ) coef_ρ(j + 64 u)`. -/
def Batch.wTab (B : Batch X R) (x : X) (η : R) (ρ u : Nat) : Nat → R :=
  fun j => mul (npow η (B.grp ρ)) (B.coef x ρ (j + 64 * u))

/-- `S_(ρ,u)(j) = e_ρ(j + 64 u)`. -/
def Batch.sTab (B : Batch X R) (G : Words) (x : X) (ρ u : Nat) : Nat → R :=
  fun j => mle (G.bitTab ρ (j + 64 * u)) (B.pts x ρ)

/-- The bit sum-check's summand for the first `U` words of run `ρ`. -/
def Batch.runTerms (B : Batch X R) (G : Words) (x : X) (η : R) (ρ : Nat) : Nat → List (Term R)
  | 0 => []
  | u + 1 => B.runTerms G x η ρ u ++
      [(one, [Factor.full (B.wTab x η ρ u), Factor.full (B.sTab G x ρ u)])]

/-- The bit sum-check's summand for the first `P` runs. -/
def Batch.bitTerms (B : Batch X R) (G : Words) (x : X) (η : R) : Nat → List (Term R)
  | 0 => []
  | ρ + 1 => B.bitTerms G x η ρ ++ B.runTerms G x η ρ (G.W ρ)

/-- `Ω[w] = Σ_(ρ,u) w~_(ρ,u)(θ) Σ_{x < count, rd ρ x u = w} eq(pt_ρ, x)`. -/
def Batch.omega (B : Batch X R) (G : Words) (x : X) (η : R) (θ : List R) : Nat → R := fun w =>
  sumTo (fun ρ => sumTo (fun u => sumTo (fun y => if G.rd ρ y u = w then
    mul (mle (B.wTab x η ρ u) θ) (eqTab (B.pts x ρ) y) else zero) G.count) (G.W ρ)) G.M

/-- The gather sum-check's summand `Ω[w] bits~(θ, w)` over the `m` word variables. -/
def Batch.gatherTerms (B : Batch X R) (G : Words) (c : (X × R) × List R) : List (Term R) :=
  [(one, [Factor.full (B.omega G c.1.1 c.1.2 c.2), Factor.full (G.bitsAt c.2)])]

/-! ### The summands -/

omit [DecidableEq R] in
theorem Batch.runTerms_shape (B : Batch X R) (G : Words) (x : X) (η : R) (ρ : Nat) :
    ∀ U t, t ∈ B.runTerms G x η ρ U → ∃ A C : Nat → R, t = (one, [Factor.full A, Factor.full C])
  | 0, _, h => by cases h
  | U + 1, t, h => by
    rw [Batch.runTerms, List.mem_append] at h
    rcases h with h | h
    · exact B.runTerms_shape G x η ρ U t h
    · rw [List.mem_singleton] at h
      exact ⟨_, _, h⟩

omit [DecidableEq R] in
theorem Batch.bitTerms_shape (B : Batch X R) (G : Words) (x : X) (η : R) :
    ∀ P t, t ∈ B.bitTerms G x η P → ∃ A C : Nat → R, t = (one, [Factor.full A, Factor.full C])
  | 0, _, h => by cases h
  | P + 1, t, h => by
    rw [Batch.bitTerms, List.mem_append] at h
    rcases h with h | h
    · exact B.bitTerms_shape G x η P t h
    · exact B.runTerms_shape G x η P _ t h

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem terms2_valid [LawfulCommRing R] (ts : List (Term R))
    (h : ∀ t, t ∈ ts → ∃ A C : Nat → R, t = (one, [Factor.full A, Factor.full C])) :
    TermsValid ts := by
  intro t ht f hf
  obtain ⟨A, C, rfl⟩ := h t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem terms2_deg [LawfulCommRing R] (ts : List (Term R))
    (h : ∀ t, t ∈ ts → ∃ A C : Nat → R, t = (one, [Factor.full A, Factor.full C])) :
    ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  obtain ⟨A, C, rfl⟩ := h t ht
  simp [termDeg, Factor.full]

omit [DecidableEq R] in
theorem Batch.cubeSum_runTerms (B : Batch X R) (G : Words) (x : X) (η : R) (ρ : Nat) :
    ∀ U, cubeSum (B.runTerms G x η ρ U) 6
      = sumTo (fun u => sumTo (fun j => mul (B.wTab x η ρ u j) (B.sTab G x ρ u j)) 64) U
  | 0 => sumTo_eq_zero _ fun _ _ => rfl
  | U + 1 => by
    rw [Batch.runTerms, cubeSum_append', B.cubeSum_runTerms G x η ρ U, cubeSum_single]
    rfl

omit [DecidableEq R] in
theorem Batch.cubeSum_bitTerms (B : Batch X R) (G : Words) (x : X) (η : R) :
    ∀ P, cubeSum (B.bitTerms G x η P) 6
      = sumTo (fun ρ => sumTo (fun u => sumTo (fun j =>
          mul (B.wTab x η ρ u j) (B.sTab G x ρ u j)) 64) (G.W ρ)) P
  | 0 => sumTo_eq_zero _ fun _ _ => rfl
  | P + 1 => by
    rw [Batch.bitTerms, cubeSum_append', B.cubeSum_bitTerms G x η P, B.cubeSum_runTerms]
    rfl

omit [DecidableEq R] in
theorem Batch.evalMle_runTerms (B : Batch X R) (G : Words) (x : X) (η : R) (ρ : Nat)
    (θ : List R) : ∀ U, evalMle (B.runTerms G x η ρ U) θ
      = sumTo (fun u => mul (mle (B.wTab x η ρ u) θ) (mle (B.sTab G x ρ u) θ)) U
  | 0 => rfl
  | U + 1 => by
    rw [Batch.runTerms, evalMle_append, B.evalMle_runTerms G x η ρ θ U, evalMle_single]
    rfl

omit [DecidableEq R] in
theorem Batch.evalMle_bitTerms (B : Batch X R) (G : Words) (x : X) (η : R) (θ : List R) :
    ∀ P, evalMle (B.bitTerms G x η P) θ
      = sumTo (fun ρ => sumTo (fun u => mul (mle (B.wTab x η ρ u) θ) (mle (B.sTab G x ρ u) θ))
          (G.W ρ)) P
  | 0 => rfl
  | P + 1 => by
    rw [Batch.bitTerms, evalMle_append, B.evalMle_bitTerms G x η θ P, B.evalMle_runTerms]
    rfl

omit [DecidableEq R] in
/-- **The bit sum-check's sum.** Over the six bit variables the summand sums to
`Σ_ρ η^grp(ρ) Σ_{s < 64 W ρ} coef_ρ(s) e_ρ(s)`. -/
theorem Batch.cubeSum_bitTerms_eq (B : Batch X R) (G : Words) (x : X) (η : R) :
    cubeSum (B.bitTerms G x η G.M) 6
      = sumTo (fun ρ => mul (npow η (B.grp ρ)) (sumTo (fun s => mul (B.coef x ρ s)
          (mle (G.bitTab ρ s) (B.pts x ρ))) (64 * G.W ρ))) G.M := by
  rw [B.cubeSum_bitTerms]
  apply sumTo_congr
  intro ρ _
  rw [sumTo_split _ 64, ← sumTo_mul_left']
  apply sumTo_congr
  intro u _
  rw [← sumTo_mul_left']
  apply sumTo_congr
  intro j _
  simp only [Batch.wTab, Batch.sTab, mul_assoc]

omit [DecidableEq R] in
/-- The batched defect is the target minus the summand's sum. -/
theorem Batch.eval_defects (B : Batch X R) (G : Words) (hB : ∀ ρ, ρ < G.M → B.grp ρ < B.NG)
    (x : X) (η : R) :
    UniPoly.eval ⟨B.defects G x⟩ η = sub (B.target x η) (cubeSum (B.bitTerms G x η G.M) 6) := by
  show UniPoly.evalCoeffs _ η = _
  rw [Batch.defects, evalCoeffs_range, B.cubeSum_bitTerms_eq,
    sumTo_regroup B.grp (npow η) _ B.NG G.M hB, Batch.target, ← sumTo_sub']
  apply sumTo_congr
  intro g _
  rw [LawfulCommRing.mul_sub]
  rfl

/-! ### The gather identity -/

omit [DecidableEq R] in
/-- `S~_(ρ,u)(θ) = Σ_{x < count} eq(pt, x) bits~(θ, rd ρ x u)`. -/
theorem mle_sTab (G : Words) (hG : G.OK) (pt θ : List R) (hpt : pt.length = G.n)
    (hθ : θ.length = 6) (ρ u : Nat) :
    mle (fun j => mle (G.bitTab ρ (j + 64 * u)) pt) θ
      = sumTo (fun y => mul (eqTab pt y) (G.bitsAt θ (G.rd ρ y u))) G.count := by
  rw [mle_swap (fun j y => G.bitTab ρ (j + 64 * u) y) θ pt]
  have hcol : ∀ y, mle (fun j => G.bitTab ρ (j + 64 * u) y) θ
      = if y < G.count then G.bitsAt θ (G.rd ρ y u) else zero := by
    intro y
    split
    · next hy =>
      apply mle_congr
      intro j hj
      rw [hθ] at hj
      simp only [Words.bitTab, ite_eq_left hy]
      congr 3 <;> omega
    · next hy =>
      rw [← mle_const zero θ]
      apply mle_congr
      intro j _
      simp only [Words.bitTab, ite_eq_right hy]
  rw [show (fun y => mle (fun j => G.bitTab ρ (j + 64 * u) y) θ)
      = fun y => if y < G.count then G.bitsAt θ (G.rd ρ y u) else zero from funext hcol,
    ← sum_eq_mul_eq_mle, hpt, sumTo_stop _ G.count (fun y hy => by
      rw [ite_eq_right (by omega), LawfulCommRing.mul_zero]) _ hG.1]
  exact sumTo_congr _ fun y hy => by rw [ite_eq_left hy]

omit [DecidableEq R] in
/-- **The gather identity.** The bit sum-check's last value
`Σ_(ρ,u) w~_(ρ,u)(θ) S~_(ρ,u)(θ)` is the sum over the segment's words of `Ω[w] bits~(θ, w)`. -/
theorem gather_identity (G : Words) (hG : G.OK) (B : Batch X R) (x : X) (η : R) (θ : List R)
    (hθ : θ.length = 6) (hpts : ∀ ρ, ρ < G.M → (B.pts x ρ).length = G.n) :
    evalMle (B.bitTerms G x η G.M) θ
      = sumTo (fun w => mul (B.omega G x η θ w) (G.bitsAt θ w)) (2 ^ G.m) := by
  have hR : sumTo (fun w => mul (B.omega G x η θ w) (G.bitsAt θ w)) (2 ^ G.m)
      = sumTo (fun ρ => sumTo (fun u => sumTo (fun y =>
          mul (mul (mle (B.wTab x η ρ u) θ) (eqTab (B.pts x ρ) y)) (G.bitsAt θ (G.rd ρ y u)))
          G.count) (G.W ρ)) G.M := by
    unfold Batch.omega
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _]
    rw [sumTo_comm _ (2 ^ G.m) G.M]
    apply sumTo_congr
    intro ρ hρ
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _, sumTo_comm _ (2 ^ G.m) (G.W ρ)]
    apply sumTo_congr
    intro u hu
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _, sumTo_comm _ (2 ^ G.m) G.count]
    apply sumTo_congr
    intro y hy
    have hd := sumTo_delta (fun w => G.bitsAt θ w) (G.rd ρ y u)
      (mul (mle (B.wTab x η ρ u) θ) (eqTab (B.pts x ρ) y)) (2 ^ G.m) (hG.2 ρ y u hρ hy hu)
    rw [mul_comm _ (G.bitsAt θ (G.rd ρ y u)), ← hd]
    apply sumTo_congr
    intro w _
    exact mul_comm _ _
  rw [hR, B.evalMle_bitTerms]
  apply sumTo_congr
  intro ρ hρ
  apply sumTo_congr
  intro u _
  rw [show mle (B.sTab G x ρ u) θ = _ from mle_sTab G hG (B.pts x ρ) θ (hpts ρ hρ) hθ ρ u,
    ← sumTo_mul_left']
  exact sumTo_congr _ fun y _ => by rw [mul_assoc]

omit [DecidableEq R] in
/-- The gather's last claim is the committed segment's extension at `(θ, ρ_w)`. -/
theorem mle_bitsAt (G : Words) (θ ρw : List R) (hθ : θ.length = 6) :
    mle (G.bitsAt θ) ρw = mle G.segTab (θ ++ ρw) := by
  rw [mle_append]
  congr 1
  funext hi
  apply mle_congr
  intro lo hlo
  rw [hθ] at hlo ⊢
  simp only [Words.segTab]
  congr 2 <;> omega

/-! ### Steps 7 and 8 as one reduction -/

/-- The run points have `n` coordinates. -/
def Batch.okP (B : Batch X R) (G : Words) (ok : X → Bool) (x : X) : Bool :=
  ok x && (List.range G.M).all (fun ρ => decide ((B.pts x ρ).length = G.n))

/-- The gather's context `((x, η), θ)`: `θ` has six coordinates. -/
def Batch.okG (B : Batch X R) (G : Words) (ok : X → Bool) (c : (X × R) × List R) : Bool :=
  B.okP G ok c.1.1 && decide (c.2.length = 6)

/-- The receiver's last check of the gather: the sent segment value `v` (step `18`) against
its own `Ω~(ρ_w)`: `f_m = Ω~(ρ_w) v`. -/
def Batch.gatherFinal (B : Batch X R) (G : Words) (o : ((X × R) × List R) × List R × R)
    (msg : List R) : Option (((X × R) × List R) × List R × R) :=
  if o.2.1.length = G.m ∧
      o.2.2 = mul (mle (B.omega G o.1.1.1 o.1.1.2 o.1.2) o.2.1) (msg.getD 0 zero)
  then some (o.1, o.2.1, msg.getD 0 zero) else none

/-- What steps 7 and 8 end in: the segment value is the committed segment's extension at
`(θ, ρ_w)` (`mle_bitsAt`), the claim the polynomial commitment discharges. -/
def Batch.out (B : Batch X R) (G : Words) (ok : X → Bool)
    (o : ((X × R) × List R) × List R × R) : Bool :=
  B.okG G ok o.1 && decide (o.2.1.length = G.m) && decide (o.2.2 = mle (G.bitsAt o.1.2) o.2.1)

/-- Steps 7 and 8: `η`, the target `T`, the quadratic sum-check over the six bit variables
(rounds of step `16`), the passage to the words, the quadratic sum-check over the `m` word
variables (rounds of step `17`), the segment value (step `18`). -/
def bitRed (G : Words) (B : Batch X R) (ok : X → Bool) :
    Red R X (((X × R) × List R) × List R × R) :=
  ((((powRed B.NG (B.defects G) (B.okP G ok)).comp
    (Red.step 0 (fun c (_ : List R) => some (c, B.target c.1 c.2))
      (fun c => B.okP G ok c.1 && decide (UniPoly.eval ⟨B.defects G c.1⟩ c.2 = zero)))).comp
    (scRed 16 6 (fun _ => 2) (fun c : X × R => B.bitTerms G c.1 c.2 G.M)
      (fun c => B.okP G ok c.1))).comp
    ((Red.step 0 (fun o (_ : List R) => some ((o.1, o.2.1), o.2.2))
      (scOut 6 (fun c : X × R => B.bitTerms G c.1 c.2 G.M) (fun c => B.okP G ok c.1))).comp
    (scRed 17 G.m (fun _ => 2) (B.gatherTerms G) (B.okG G ok)))).comp
    (Red.step 18 (B.gatherFinal G) (scOut G.m (B.gatherTerms G) (B.okG G ok)))

/-- **Steps 7 and 8.** If some group's sent value is not the group's sum of coefficients
against the runs' bit evaluations, the segment claim at `(θ, ρ_w)` is false except on at most
`(NG - 1) + 2·6 + 2 m` challenge values: `η`, the six bit rounds, the `m` word rounds.
Hypotheses: `hG` (the rows fit `2^n` and read words of the segment) and `hB` (every run's group
is below `NG`) hold for the multiplier's layout (`Dsig.Spine.IntMulSound.Instance`). -/
theorem bitRed_sound (G : Words) (hG : G.OK) (B : Batch X R)
    (hB : ∀ ρ, ρ < G.M → B.grp ρ < B.NG) (ok : X → Bool) :
    (bitRed G B ok).Sound (fun x => B.okP G ok x && (B.defects G x).all (fun c => decide (c = zero)))
      (B.out G ok) := by
  have pw := powRed_sound (R := R) B.NG (B.defects G) (B.okP G ok)
    (fun x => by simp [Batch.defects])
  have st := Red.step_sound (R := R) 0 (fun c (_ : List R) => some (c, B.target c.1 c.2))
    (fun c : X × R => B.okP G ok c.1 && decide (UniPoly.eval ⟨B.defects G c.1⟩ c.2 = zero))
    (scIn 6 (fun c : X × R => B.bitTerms G c.1 c.2 G.M) (fun c => B.okP G ok c.1))
    (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hout.1, ?_⟩
      rw [B.eval_defects G hB, ← hout.2, LawfulCommRing.sub_self])
  have sc1 := scRed_sound (R := R) 16 6 (fun _ => 2) (fun c : X × R => B.bitTerms G c.1 c.2 G.M)
    (fun c => B.okP G ok c.1)
    (fun c => terms2_valid _ (B.bitTerms_shape G c.1 c.2 G.M))
    (fun c => terms2_deg _ (B.bitTerms_shape G c.1 c.2 G.M))
  have id := Red.step_sound (R := R) 0 (fun o (_ : List R) => some ((o.1, o.2.1), o.2.2))
    (scOut 6 (fun c : X × R => B.bitTerms G c.1 c.2 G.M) (fun c => B.okP G ok c.1))
    (scIn G.m (B.gatherTerms G) (B.okG G ok))
    (fun o _ b hb hout => by
      cases hb
      simp only [scIn, Batch.okG, Batch.okP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hout
      obtain ⟨⟨⟨hok, hpts⟩, hθ⟩, hf⟩ := hout
      simp only [scOut, Batch.okP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range]
      refine ⟨⟨⟨hok, hpts⟩, hθ⟩, ?_⟩
      rw [hf, Batch.gatherTerms, cubeSum_single,
        gather_identity G hG B o.1.1 o.1.2 o.2.1 hθ hpts])
  have sc2 := scRed_sound (R := R) 17 G.m (fun _ => 2) (B.gatherTerms G) (B.okG G ok)
    (fun c => terms2_valid _ fun t ht => ⟨_, _, List.mem_singleton.1 ht⟩)
    (fun c => terms2_deg _ fun t ht => ⟨_, _, List.mem_singleton.1 ht⟩)
  have fin := Red.step_sound (R := R) 18 (B.gatherFinal G)
    (scOut G.m (B.gatherTerms G) (B.okG G ok)) (B.out G ok) (fun o msg b hb hout => by
      simp only [Batch.gatherFinal] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [Batch.out, Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hout.1.1, hc.1⟩, ?_⟩
        rw [hc.2, Batch.gatherTerms, evalMle_single, hout.2]
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound pw st) sc1)
    (Red.comp_sound id sc2)) fin

theorem bitRed_degSum (G : Words) (B : Batch X R) (ok : X → Bool) :
    degSum (bitRed G B ok).deg 0 (bitRed G B ok).N = (B.NG - 1) + 2 * 6 + 2 * G.m := by
  simp only [bitRed, Red.comp_degSum]
  show degSum (fun _ => B.NG - 1) 0 1 + degSum _ 0 0 + degSum (fun _ => 2) 0 6
    + (degSum _ 0 0 + degSum (fun _ => 2) 0 G.m) + degSum _ 0 0 = _
  rw [degSum_const _ 2 6 0 (fun _ _ => rfl), degSum_const _ 2 G.m 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Bits

end Dsig.Spine.IntMulSound
