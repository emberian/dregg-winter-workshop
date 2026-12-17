/-
# `Dsig.Spine.IntMulSound.Bits` — the bit batching and the two gathers (steps 6 and 7)

After the trees and the Frobenius step, the receiver holds claims that are linear in committed
bits: the base trees' leaf claims `L_A,k`, the linear trees' leaf claims `L_C,g`, the sent `B_k`
of the Frobenius step (bits of the segment's runs, each run read over the rows), and the mask
claims `A_g` and `C` (bits of the mask segment, read once). Each is a sum
`Σ_R Σ_s coef_R(s) e_R(s)` over the bits `s` of some runs `R`, with public coefficients and
`e_R(s) = Σ_x eq(r_R, x) bit_s(R at row x)`. A mask run is a run over a single row with no row
variables: `e_R(s)` is the bit itself.

Step 6 batches the `NG` claims by the powers of one challenge `η` into
`T = Σ_g η^g vals_g = Σ_R η^grp(R) Σ_s coef_R(s) e_R(s)` and runs a quadratic sum-check over the
six variables `j` of the bit within a word (like the two below, its rounds are received as
`[c0, c2]` with `c1` from the claim, `scRedC`): `Σ_j Σ_(R,u) w_(R,u)(j) S_(R,u)(j)` with
`w_(R,u)(j) = η^grp(R) coef_R(j + 64 u)` and `S_(R,u)(j) = e_R(j + 64 u)`, over the segment's
runs and the mask's runs. Its last claim `f` is the segment part plus the mask part; each part
is, with no message from the prover, a sum over its segment's words `Σ_w Ω[w] bits~(θ, w)`
(`gather_identity`). The prover sends the mask part `f_mask`; the receiver takes
`f_seg = f - f_mask` (`splitStep`: exact, no challenge) and runs one quadratic sum-check over the
`m` segment word variables from `f_seg` and one over the `mm` mask word variables from `f_mask`;
they end in the two segments' extensions at `(θ, ρ_w)` and `(θ, ρ_m)` (`mle_bitsAt`).

* `Words`: a committed segment and how its runs read it, rows past a run's count reading
  nothing.
* `Runs`: the runs' groups, coefficients and row points; `Batch`: the claims' values.
* `bitRed_sound`: if some group's sent value is not its sum, one of the two segment claims at the
  end is false except on at most `(NG - 1) + 2·6 + 2 m + 2 mm` challenge values
  (`bitRed_degSum`).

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

/-- A committed word segment of `2^m` words and how `M` runs read it: run `ρ` of `W ρ` words over
`count ρ ≤ 2^n` rows, word `u` of run `ρ` in row `x < count ρ` the segment's word `rd ρ x u`; bit
`β` of word `w` is `wbit w β`. A row `x ≥ count ρ` reads no word. -/
structure Words where
  n : Nat
  m : Nat
  M : Nat
  count : Nat → Nat
  W : Nat → Nat
  rd : Nat → Nat → Nat → Nat
  wbit : Nat → Nat → Bool

/-- The rows fit the row variables and the reads are words of the segment. -/
def Words.OK (G : Words) : Prop :=
  ∀ ρ, ρ < G.M → G.count ρ ≤ 2 ^ G.n ∧ ∀ x u, x < G.count ρ → u < G.W ρ → G.rd ρ x u < 2 ^ G.m

/-- Bit `s` of run `ρ` over the rows: bit `s % 64` of the run's word `s / 64`, zero on a row past
the run's count. -/
def Words.bitTab (G : Words) (ρ s : Nat) : Nat → R :=
  fun x => if x < G.count ρ then bitVal (G.wbit (G.rd ρ x (s / 64)) (s % 64)) else zero

/-- The committed segment as a bit table, bit `β` of word `w` at `β + 64 w`. -/
def Words.segTab (G : Words) : Nat → R := fun y => bitVal (G.wbit (y / 64) (y % 64))

/-- `bits~(θ, w)`: the extension over the bit position of word `w`'s bits. -/
def Words.bitsAt (G : Words) (θ : List R) : Nat → R :=
  fun w => mle (fun β => bitVal (G.wbit w β)) θ

/-- The runs of one segment in the batch, over a context `X`: run `ρ` in claim `grp ρ` (batched
by `η^grp ρ`), the public coefficient `coef x ρ s` of its bit `s` and its row point `pts x ρ`. -/
structure Runs (X R : Type) where
  grp : Nat → Nat
  coef : X → Nat → Nat → R
  pts : X → Nat → List R

/-- The claims batched in step 6: `NG` values. -/
structure Batch (X R : Type) where
  NG : Nat
  vals : X → Nat → R

variable {X : Type}

namespace Runs

variable (A : Runs X R) (G : Words)

/-- The part of claim `g` on these runs: `Σ_{ρ ∈ g} Σ_{s < 64 W ρ} coef_ρ(s) e_ρ(s)`. -/
def gsum (x : X) (g : Nat) : R :=
  sumTo (fun ρ => if A.grp ρ = g then sumTo (fun s => mul (A.coef x ρ s)
    (mle (G.bitTab ρ s) (A.pts x ρ))) (64 * G.W ρ) else zero) G.M

/-- `w_(ρ,u)(j) = η^grp(ρ) coef_ρ(j + 64 u)`. -/
def wTab (x : X) (η : R) (ρ u : Nat) : Nat → R :=
  fun j => mul (npow η (A.grp ρ)) (A.coef x ρ (j + 64 * u))

/-- `S_(ρ,u)(j) = e_ρ(j + 64 u)`. -/
def sTab (x : X) (ρ u : Nat) : Nat → R :=
  fun j => mle (G.bitTab ρ (j + 64 * u)) (A.pts x ρ)

/-- The bit sum-check's summand for the first `U` words of run `ρ`. -/
def runTerms (x : X) (η : R) (ρ : Nat) : Nat → List (Term R)
  | 0 => []
  | u + 1 => runTerms x η ρ u ++ [(one, [Factor.full (A.wTab x η ρ u), Factor.full (A.sTab G x ρ u)])]

/-- The bit sum-check's summand for the first `P` runs. -/
def bitTerms (x : X) (η : R) : Nat → List (Term R)
  | 0 => []
  | ρ + 1 => bitTerms x η ρ ++ A.runTerms G x η ρ (G.W ρ)

/-- `Ω[w] = Σ_(ρ,u) w~_(ρ,u)(θ) Σ_{x < count ρ, rd ρ x u = w} eq(pt_ρ, x)`. -/
def omega (x : X) (η : R) (θ : List R) : Nat → R := fun w =>
  sumTo (fun ρ => sumTo (fun u => sumTo (fun y => if G.rd ρ y u = w then
    mul (mle (A.wTab x η ρ u) θ) (eqTab (A.pts x ρ) y) else zero) (G.count ρ)) (G.W ρ)) G.M

/-- The gather sum-check's summand `Ω[w] bits~(θ, w)` over the `m` word variables. -/
def gatherTerms (x : X) (η : R) (θ : List R) : List (Term R) :=
  [(one, [Factor.full (A.omega G x η θ), Factor.full (G.bitsAt θ)])]

/-- The run points have `n` coordinates. -/
def ptsOK (x : X) : Bool := (List.range G.M).all fun ρ => decide ((A.pts x ρ).length = G.n)

end Runs

/-! ### The summands -/

omit [DecidableEq R] in
theorem Runs.runTerms_shape (A : Runs X R) (G : Words) (x : X) (η : R) (ρ : Nat) :
    ∀ U t, t ∈ A.runTerms G x η ρ U → ∃ B C : Nat → R, t = (one, [Factor.full B, Factor.full C])
  | 0, _, h => by cases h
  | U + 1, t, h => by
    rw [Runs.runTerms, List.mem_append] at h
    rcases h with h | h
    · exact A.runTerms_shape G x η ρ U t h
    · rw [List.mem_singleton] at h
      exact ⟨_, _, h⟩

omit [DecidableEq R] in
theorem Runs.bitTerms_shape (A : Runs X R) (G : Words) (x : X) (η : R) :
    ∀ P t, t ∈ A.bitTerms G x η P → ∃ B C : Nat → R, t = (one, [Factor.full B, Factor.full C])
  | 0, _, h => by cases h
  | P + 1, t, h => by
    rw [Runs.bitTerms, List.mem_append] at h
    rcases h with h | h
    · exact A.bitTerms_shape G x η P t h
    · exact A.runTerms_shape G x η P _ t h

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
theorem Runs.cubeSum_runTerms (A : Runs X R) (G : Words) (x : X) (η : R) (ρ : Nat) :
    ∀ U, cubeSum (A.runTerms G x η ρ U) 6
      = sumTo (fun u => sumTo (fun j => mul (A.wTab x η ρ u j) (A.sTab G x ρ u j)) 64) U
  | 0 => sumTo_eq_zero _ fun _ _ => rfl
  | U + 1 => by
    rw [Runs.runTerms, cubeSum_append', A.cubeSum_runTerms G x η ρ U, cubeSum_single]
    rfl

omit [DecidableEq R] in
theorem Runs.cubeSum_bitTerms (A : Runs X R) (G : Words) (x : X) (η : R) :
    ∀ P, cubeSum (A.bitTerms G x η P) 6
      = sumTo (fun ρ => sumTo (fun u => sumTo (fun j =>
          mul (A.wTab x η ρ u j) (A.sTab G x ρ u j)) 64) (G.W ρ)) P
  | 0 => sumTo_eq_zero _ fun _ _ => rfl
  | P + 1 => by
    rw [Runs.bitTerms, cubeSum_append', A.cubeSum_bitTerms G x η P, A.cubeSum_runTerms]
    rfl

omit [DecidableEq R] in
theorem Runs.evalMle_runTerms (A : Runs X R) (G : Words) (x : X) (η : R) (ρ : Nat)
    (θ : List R) : ∀ U, evalMle (A.runTerms G x η ρ U) θ
      = sumTo (fun u => mul (mle (A.wTab x η ρ u) θ) (mle (A.sTab G x ρ u) θ)) U
  | 0 => rfl
  | U + 1 => by
    rw [Runs.runTerms, evalMle_append, A.evalMle_runTerms G x η ρ θ U, evalMle_single]
    rfl

omit [DecidableEq R] in
theorem Runs.evalMle_bitTerms (A : Runs X R) (G : Words) (x : X) (η : R) (θ : List R) :
    ∀ P, evalMle (A.bitTerms G x η P) θ
      = sumTo (fun ρ => sumTo (fun u => mul (mle (A.wTab x η ρ u) θ) (mle (A.sTab G x ρ u) θ))
          (G.W ρ)) P
  | 0 => rfl
  | P + 1 => by
    rw [Runs.bitTerms, evalMle_append, A.evalMle_bitTerms G x η θ P, A.evalMle_runTerms]
    rfl

omit [DecidableEq R] in
/-- **The bit sum-check's sum on one segment's runs.** Over the six bit variables the summand
sums to `Σ_ρ η^grp(ρ) Σ_{s < 64 W ρ} coef_ρ(s) e_ρ(s)`. -/
theorem Runs.cubeSum_bitTerms_eq (A : Runs X R) (G : Words) (x : X) (η : R) :
    cubeSum (A.bitTerms G x η G.M) 6
      = sumTo (fun ρ => mul (npow η (A.grp ρ)) (sumTo (fun s => mul (A.coef x ρ s)
          (mle (G.bitTab ρ s) (A.pts x ρ))) (64 * G.W ρ))) G.M := by
  rw [A.cubeSum_bitTerms]
  apply sumTo_congr
  intro ρ _
  rw [sumTo_split _ 64, ← sumTo_mul_left']
  apply sumTo_congr
  intro u _
  rw [← sumTo_mul_left']
  apply sumTo_congr
  intro j _
  simp only [Runs.wTab, Runs.sTab, mul_assoc]

omit [DecidableEq R] in
/-- The same sum regrouped by claim: `Σ_g η^g gsum_g`. -/
theorem Runs.cubeSum_bitTerms_grp (A : Runs X R) (G : Words) (NG : Nat)
    (hA : ∀ ρ, ρ < G.M → A.grp ρ < NG) (x : X) (η : R) :
    cubeSum (A.bitTerms G x η G.M) 6 = sumTo (fun g => mul (npow η g) (A.gsum G x g)) NG := by
  rw [A.cubeSum_bitTerms_eq, sumTo_regroup A.grp (npow η) _ NG G.M hA]
  rfl

/-- All the claims' bit terms: the segment's runs, then the mask's. -/
def bitAll (G H : Words) (A Bm : Runs X R) (x : X) (η : R) : List (Term R) :=
  A.bitTerms G x η G.M ++ Bm.bitTerms H x η H.M

/-- The claims' defects, in the order of the powers of `η`. -/
def Batch.defects (B : Batch X R) (G H : Words) (A Bm : Runs X R) (x : X) : List R :=
  (List.range B.NG).map fun g => sub (B.vals x g) (add (A.gsum G x g) (Bm.gsum H x g))

/-- The receiver's batched target `T = Σ_g η^g vals_g`. -/
def Batch.target (B : Batch X R) (x : X) (η : R) : R :=
  sumTo (fun g => mul (npow η g) (B.vals x g)) B.NG

omit [DecidableEq R] in
/-- The batched defect is the target minus the summand's sum. -/
theorem Batch.eval_defects (B : Batch X R) (G H : Words) (A Bm : Runs X R)
    (hA : ∀ ρ, ρ < G.M → A.grp ρ < B.NG) (hB : ∀ ρ, ρ < H.M → Bm.grp ρ < B.NG) (x : X) (η : R) :
    UniPoly.eval ⟨B.defects G H A Bm x⟩ η = sub (B.target x η) (cubeSum (bitAll G H A Bm x η) 6) := by
  show UniPoly.evalCoeffs _ η = _
  rw [Batch.defects, evalCoeffs_range, bitAll, cubeSum_append', A.cubeSum_bitTerms_grp G B.NG hA,
    Bm.cubeSum_bitTerms_grp H B.NG hB, ← sumTo_add, Batch.target, ← sumTo_sub']
  apply sumTo_congr
  intro g _
  rw [LawfulCommRing.mul_sub, left_distrib]

/-! ### The gather identity -/

omit [DecidableEq R] in
/-- `S~_(ρ,u)(θ) = Σ_{x < count ρ} eq(pt, x) bits~(θ, rd ρ x u)`. -/
theorem mle_sTab (G : Words) (ρ : Nat) (hc : G.count ρ ≤ 2 ^ G.n) (pt θ : List R)
    (hpt : pt.length = G.n) (hθ : θ.length = 6) (u : Nat) :
    mle (fun j => mle (G.bitTab ρ (j + 64 * u)) pt) θ
      = sumTo (fun y => mul (eqTab pt y) (G.bitsAt θ (G.rd ρ y u))) (G.count ρ) := by
  rw [mle_swap (fun j y => G.bitTab ρ (j + 64 * u) y) θ pt]
  have hcol : ∀ y, mle (fun j => G.bitTab ρ (j + 64 * u) y) θ
      = if y < G.count ρ then G.bitsAt θ (G.rd ρ y u) else zero := by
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
      = fun y => if y < G.count ρ then G.bitsAt θ (G.rd ρ y u) else zero from funext hcol,
    ← sum_eq_mul_eq_mle, hpt, sumTo_stop _ (G.count ρ) (fun y hy => by
      rw [ite_eq_right (by omega), LawfulCommRing.mul_zero]) _ hc]
  exact sumTo_congr _ fun y hy => by rw [ite_eq_left hy]

omit [DecidableEq R] in
/-- **The gather identity.** On one segment's runs, the bit sum-check's last value
`Σ_(ρ,u) w~_(ρ,u)(θ) S~_(ρ,u)(θ)` is the sum over the segment's words of `Ω[w] bits~(θ, w)`. -/
theorem gather_identity (G : Words) (hG : G.OK) (A : Runs X R) (x : X) (η : R) (θ : List R)
    (hθ : θ.length = 6) (hpts : ∀ ρ, ρ < G.M → (A.pts x ρ).length = G.n) :
    evalMle (A.bitTerms G x η G.M) θ
      = sumTo (fun w => mul (A.omega G x η θ w) (G.bitsAt θ w)) (2 ^ G.m) := by
  have hR : sumTo (fun w => mul (A.omega G x η θ w) (G.bitsAt θ w)) (2 ^ G.m)
      = sumTo (fun ρ => sumTo (fun u => sumTo (fun y =>
          mul (mul (mle (A.wTab x η ρ u) θ) (eqTab (A.pts x ρ) y)) (G.bitsAt θ (G.rd ρ y u)))
          (G.count ρ)) (G.W ρ)) G.M := by
    unfold Runs.omega
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _]
    rw [sumTo_comm _ (2 ^ G.m) G.M]
    apply sumTo_congr
    intro ρ hρ
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _, sumTo_comm _ (2 ^ G.m) (G.W ρ)]
    apply sumTo_congr
    intro u hu
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _, sumTo_comm _ (2 ^ G.m) (G.count ρ)]
    apply sumTo_congr
    intro y hy
    have hd := sumTo_delta (fun w => G.bitsAt θ w) (G.rd ρ y u)
      (mul (mle (A.wTab x η ρ u) θ) (eqTab (A.pts x ρ) y)) (2 ^ G.m) ((hG ρ hρ).2 y u hy hu)
    rw [mul_comm _ (G.bitsAt θ (G.rd ρ y u)), ← hd]
    apply sumTo_congr
    intro w _
    exact mul_comm _ _
  rw [hR, A.evalMle_bitTerms]
  apply sumTo_congr
  intro ρ hρ
  apply sumTo_congr
  intro u _
  rw [show mle (A.sTab G x ρ u) θ = _ from
      mle_sTab G ρ (hG ρ hρ).1 (A.pts x ρ) θ (hpts ρ hρ) hθ u, ← sumTo_mul_left']
  exact sumTo_congr _ fun y _ => by rw [mul_assoc]

omit [DecidableEq R] in
/-- A gather's last claim is its segment's extension at `(θ, ρ)`. -/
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

/-! ### Steps 6 and 7 as one reduction -/

/-- The bit batching's context: the carried claims `ok` and the run points' lengths. -/
def okP (G H : Words) (A Bm : Runs X R) (ok : X → Bool) (x : X) : Bool :=
  ok x && A.ptsOK G x && Bm.ptsOK H x

/-- The context of the gathers `((x, η), θ)`: `θ` has six coordinates. -/
def okG (G H : Words) (A Bm : Runs X R) (ok : X → Bool) (c : (X × R) × List R) : Bool :=
  okP G H A Bm ok c.1.1 && decide (c.2.length = 6)

/-- The split of the bit sum-check's last value: the sent mask part `f_mask` (step `19`), the
segment part `f_seg = f - f_mask`. -/
def splitStep (o : (X × R) × List R × R) (msg : List R) : Option ((((X × R) × List R) × R) × R) :=
  some (((o.1, o.2.1), msg.getD 0 zero), sub o.2.2 (msg.getD 0 zero))

/-- What the segment's gather carries: the context and the mask part's claim. -/
def okS (G H : Words) (A Bm : Runs X R) (ok : X → Bool) (c : ((X × R) × List R) × R) : Bool :=
  okG G H A Bm ok c.1 && decide (c.2 = cubeSum (Bm.gatherTerms H c.1.1.1 c.1.1.2 c.1.2) H.m)

/-- The receiver's last check of the segment's gather on the sent segment value `v` (step `18`):
`f_m = Ω~(ρ_w) v`. -/
def segFinal (G : Words) (A : Runs X R) (o : (((X × R) × List R) × R) × List R × R)
    (msg : List R) : Option ((((X × R) × List R) × R) × List R × R) :=
  if o.2.1.length = G.m ∧
      o.2.2 = mul (mle (A.omega G o.1.1.1.1 o.1.1.1.2 o.1.1.2) o.2.1) (msg.getD 0 zero)
  then some (o.1, o.2.1, msg.getD 0 zero) else none

/-- After the segment's gather: the segment value is its extension at `ρ_w` over `θ`. -/
def segOut (G H : Words) (A Bm : Runs X R) (ok : X → Bool)
    (o : (((X × R) × List R) × R) × List R × R) : Bool :=
  okS G H A Bm ok o.1 && decide (o.2.1.length = G.m) && decide (o.2.2 = mle (G.bitsAt o.1.1.2) o.2.1)

/-- What the mask's gather carries: the context and the segment's claim. -/
def okM (G H : Words) (A Bm : Runs X R) (ok : X → Bool)
    (o : (((X × R) × List R) × R) × List R × R) : Bool :=
  okG G H A Bm ok o.1.1 && decide (o.2.1.length = G.m) && decide (o.2.2 = mle (G.bitsAt o.1.1.2) o.2.1)

/-- The receiver's last check of the mask's gather on the sent mask value (step `21`). -/
def maskFinal (H : Words) (Bm : Runs X R)
    (o : ((((X × R) × List R) × R) × List R × R) × List R × R) (msg : List R) :
    Option (((((X × R) × List R) × R) × List R × R) × List R × R) :=
  if o.2.1.length = H.m ∧
      o.2.2 = mul (mle (Bm.omega H o.1.1.1.1.1 o.1.1.1.1.2 o.1.1.1.2) o.2.1) (msg.getD 0 zero)
  then some (o.1, o.2.1, msg.getD 0 zero) else none

/-- **What steps 6 and 7 end in**: the segment value is the committed segment's extension at
`(θ, ρ_w)` and the mask value is the mask segment's at `(θ, ρ_m)` (`mle_bitsAt`): the claims the
polynomial commitment discharges. -/
def bitOut (G H : Words) (A Bm : Runs X R) (ok : X → Bool)
    (o : ((((X × R) × List R) × R) × List R × R) × List R × R) : Bool :=
  okM G H A Bm ok o.1 && decide (o.2.1.length = H.m)
    && decide (o.2.2 = mle (H.bitsAt o.1.1.1.2) o.2.1)

/-- Steps 6 and 7: `η`, the target `T`, the quadratic sum-check over the six bit variables
(rounds of step `16`, each `[c0, c2]`), the split (step `19`), the quadratic sum-check over the `m` segment word
variables (rounds of step `17`), the segment value (step `18`), the quadratic sum-check over the
`mm` mask word variables (rounds of step `20`), the mask value (step `21`). -/
def bitRed (G H : Words) (A Bm : Runs X R) (B : Batch X R) (ok : X → Bool) :
    Red R X (((((X × R) × List R) × R) × List R × R) × List R × R) :=
  ((((((powRed B.NG (B.defects G H A Bm) (okP G H A Bm ok)).comp
    (Red.step 0 (fun c (_ : List R) => some (c, B.target c.1 c.2))
      (fun c => okP G H A Bm ok c.1 && decide (UniPoly.eval ⟨B.defects G H A Bm c.1⟩ c.2 = zero)))).comp
    (scRedC 16 6 2 (fun c : X × R => bitAll G H A Bm c.1 c.2)
      (fun c => okP G H A Bm ok c.1))).comp
    (Red.step 19 splitStep (scOut 6 (fun c : X × R => bitAll G H A Bm c.1 c.2)
      (fun c => okP G H A Bm ok c.1)))).comp
    ((scRedC 17 G.m 2 (fun c : ((X × R) × List R) × R => A.gatherTerms G c.1.1.1 c.1.1.2 c.1.2)
      (okS G H A Bm ok)).comp
    (Red.step 18 (segFinal G A) (scOut G.m
      (fun c : ((X × R) × List R) × R => A.gatherTerms G c.1.1.1 c.1.1.2 c.1.2) (okS G H A Bm ok))))).comp
    (Red.step 0 (fun o (_ : List R) => some (o, o.1.2)) (segOut G H A Bm ok))).comp
    ((scRedC 20 H.m 2
      (fun o : (((X × R) × List R) × R) × List R × R => Bm.gatherTerms H o.1.1.1.1 o.1.1.1.2 o.1.1.2)
      (okM G H A Bm ok)).comp
    (Red.step 21 (maskFinal H Bm) (scOut H.m
      (fun o : (((X × R) × List R) × R) × List R × R => Bm.gatherTerms H o.1.1.1.1 o.1.1.1.2 o.1.1.2)
      (okM G H A Bm ok))))

omit [DecidableEq R] in
theorem gather_valid (G : Words) (A : Runs X R) (x : X) (η : R) (θ : List R) :
    TermsValid (A.gatherTerms G x η θ) :=
  terms2_valid _ fun _ ht => ⟨_, _, List.mem_singleton.1 ht⟩

omit [DecidableEq R] in
theorem gather_deg (G : Words) (A : Runs X R) (x : X) (η : R) (θ : List R) :
    ∀ t, t ∈ A.gatherTerms G x η θ → ∀ i, termDeg t i ≤ 2 :=
  terms2_deg _ fun _ ht => ⟨_, _, List.mem_singleton.1 ht⟩

/-- **Steps 6 and 7.** If some claim's sent value is not the sum of its coefficients against
the runs' bit evaluations, the segment claim at `(θ, ρ_w)` or the mask claim at `(θ, ρ_m)` is
false except on at most `(NG - 1) + 2·6 + 2 m + 2 mm` challenge values: `η`, the six bit rounds,
the `m` and `mm` word rounds; the split is exact. Hypotheses: `hG`, `hH` (the rows fit `2^n` and
read words of the segments) and `hA`, `hB` (every run's claim is below `NG`) hold for the
multiplier's layout (`Dsig.Spine.IntMulSound.Plan.words_ok`, `Plan.maskWords_ok`,
`Plan.segRuns_grp_lt`, `Plan.maskRuns_grp_lt`). -/
theorem bitRed_sound (G H : Words) (hG : G.OK) (hH : H.OK) (A Bm : Runs X R) (B : Batch X R)
    (hA : ∀ ρ, ρ < G.M → A.grp ρ < B.NG) (hB : ∀ ρ, ρ < H.M → Bm.grp ρ < B.NG) (ok : X → Bool) :
    (bitRed G H A Bm B ok).Sound
      (fun x => okP G H A Bm ok x && (B.defects G H A Bm x).all (fun c => decide (c = zero)))
      (bitOut G H A Bm ok) := by
  have pw := powRed_sound (R := R) B.NG (B.defects G H A Bm) (okP G H A Bm ok)
    (fun x => by simp [Batch.defects])
  have st := Red.step_sound (R := R) 0 (fun c (_ : List R) => some (c, B.target c.1 c.2))
    (fun c : X × R => okP G H A Bm ok c.1 && decide (UniPoly.eval ⟨B.defects G H A Bm c.1⟩ c.2 = zero))
    (scIn 6 (fun c : X × R => bitAll G H A Bm c.1 c.2) (fun c => okP G H A Bm ok c.1))
    (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hout.1, ?_⟩
      rw [B.eval_defects G H A Bm hA hB, ← hout.2, LawfulCommRing.sub_self])
  have bitShape : ∀ c : X × R, ∀ t, t ∈ bitAll G H A Bm c.1 c.2 →
      ∃ P Q : Nat → R, t = (one, [Factor.full P, Factor.full Q]) := fun c t ht => by
    rw [bitAll, List.mem_append] at ht
    rcases ht with ht | ht
    · exact A.bitTerms_shape G c.1 c.2 G.M t ht
    · exact Bm.bitTerms_shape H c.1 c.2 H.M t ht
  have sc1 := scRedC_sound (R := R) 16 6 2 (by decide)
    (fun c : X × R => bitAll G H A Bm c.1 c.2)
    (fun c => okP G H A Bm ok c.1)
    (fun c => terms2_valid _ (bitShape c)) (fun c => terms2_deg _ (bitShape c))
  have sp := Red.step_sound (R := R) 19 splitStep
    (scOut 6 (fun c : X × R => bitAll G H A Bm c.1 c.2) (fun c => okP G H A Bm ok c.1))
    (scIn G.m (fun c : ((X × R) × List R) × R => A.gatherTerms G c.1.1.1 c.1.1.2 c.1.2)
      (okS G H A Bm ok))
    (fun o msg b hb hout => by
      cases hb
      simp only [scIn, okS, okG, Bool.and_eq_true, decide_eq_true_eq] at hout
      obtain ⟨⟨⟨hok, hθ⟩, hmask⟩, hseg⟩ := hout
      have hok' := hok
      simp only [okP, Runs.ptsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hok'
      simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hok, hθ⟩, ?_⟩
      rw [bitAll, evalMle_append, gather_identity G hG A _ _ _ hθ hok'.1.2,
        gather_identity H hH Bm _ _ _ hθ hok'.2, ← cubeSum_single, ← cubeSum_single]
      show o.2.2 = add (cubeSum (A.gatherTerms G o.1.1 o.1.2 o.2.1) G.m)
        (cubeSum (Bm.gatherTerms H o.1.1 o.1.2 o.2.1) H.m)
      rw [← hseg, ← hmask, sub_add_cancel])
  have sc2 := scRedC_sound (R := R) 17 G.m 2 (by decide)
    (fun c : ((X × R) × List R) × R => A.gatherTerms G c.1.1.1 c.1.1.2 c.1.2) (okS G H A Bm ok)
    (fun c => gather_valid G A _ _ _) (fun c => gather_deg G A _ _ _)
  have f1 := Red.step_sound (R := R) 18 (segFinal G A)
    (scOut G.m (fun c : ((X × R) × List R) × R => A.gatherTerms G c.1.1.1 c.1.1.2 c.1.2)
      (okS G H A Bm ok)) (segOut G H A Bm ok) (fun o msg b hb hout => by
      simp only [segFinal] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [segOut, Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hout.1.1, hc.1⟩, ?_⟩
        rw [hc.2, Runs.gatherTerms, evalMle_single, hout.2]
      · cases hb)
  have mv := Red.step_sound (R := R) 0
    (fun o (_ : List R) => some (o, o.1.2)) (segOut G H A Bm ok)
    (scIn H.m (fun o : (((X × R) × List R) × R) × List R × R =>
      Bm.gatherTerms H o.1.1.1.1 o.1.1.1.2 o.1.1.2) (okM G H A Bm ok))
    (fun o _ b hb hout => by
      cases hb
      simp only [scIn, okM, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [segOut, okS, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hout.1.1.1, hout.2⟩, hout.1.1.2⟩, hout.1.2⟩)
  have sc3 := scRedC_sound (R := R) 20 H.m 2 (by decide)
    (fun o : (((X × R) × List R) × R) × List R × R => Bm.gatherTerms H o.1.1.1.1 o.1.1.1.2 o.1.1.2)
    (okM G H A Bm ok) (fun c => gather_valid H Bm _ _ _) (fun c => gather_deg H Bm _ _ _)
  have f2 := Red.step_sound (R := R) 21 (maskFinal H Bm)
    (scOut H.m (fun o : (((X × R) × List R) × R) × List R × R =>
      Bm.gatherTerms H o.1.1.1.1 o.1.1.1.2 o.1.1.2) (okM G H A Bm ok)) (bitOut G H A Bm ok)
    (fun o msg b hb hout => by
      simp only [maskFinal] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [bitOut, Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hout.1.1, hc.1⟩, ?_⟩
        rw [hc.2, Runs.gatherTerms, evalMle_single, hout.2]
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound
    (Red.comp_sound pw st) sc1) sp) (Red.comp_sound sc2 f1)) mv) (Red.comp_sound sc3 f2)

theorem bitRed_degSum (G H : Words) (A Bm : Runs X R) (B : Batch X R) (ok : X → Bool) :
    degSum (bitRed G H A Bm B ok).deg 0 (bitRed G H A Bm B ok).N
      = (B.NG - 1) + 2 * 6 + 2 * G.m + 2 * H.m := by
  simp only [bitRed, Red.comp_degSum]
  show degSum (fun _ => B.NG - 1) 0 1 + degSum _ 0 0 + degSum (fun _ => 2) 0 6 + degSum _ 0 0
    + (degSum (fun _ => 2) 0 G.m + degSum _ 0 0) + degSum _ 0 0
    + (degSum (fun _ => 2) 0 H.m + degSum _ 0 0) = _
  rw [degSum_const _ 2 6 0 (fun _ _ => rfl), degSum_const _ 2 G.m 0 (fun _ _ => rfl),
    degSum_const _ 2 H.m 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Bits

end Dsig.Spine.IntMulSound
