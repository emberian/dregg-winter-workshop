import Dsig.Spine.IntMulSound.Instance
import Dsig.Spine.MappedSumcheck
import Dsig.Spine.IntMulBitz

/-!
# `Dsig.Spine.IntMulBitzChainFront` — the multiplier's v4 front over `F_q`, as one reduction

The protocol model of the multiplier's BitZ front (`~/.dww-xbus/mulfam/design-v4.md`; not yet a
Rust prover or a compiled receiver: `Dsig.Spine.IntMulBitzChain`) argues every row
of every row group over the prime field `F_q`, `q = 2^176 - 233` (`Dsig.Spine.IntMulBitz.q`), with
its challenges drawn in the challenge ring `C` and read through `φ : C → F_q`
(`Dsig.Spine.MappedSumcheck`). The row groups are those of a v3 `Plan`
(`Dsig.Spine.IntMulSound.Plan`: each group a `Shape` over the committed segment `seg`). This module
is the front of the v4 chain, steps 1 to 5:

1. `vzeroRedM`: `τ`; the groups' residual tables `r_g(x) = Σ_k u_k a_k(x) b_k(x) - Σ_j v_j c_j(x)`
   (`resid`), claimed zero on every row, become `r_g~(φ τ) = 0` (`vzeroRedM_sound`, `F` flips a
   coordinate);
2. a step checking `|τ| = n`: the families `f_g = Σ_x eq(φ τ, x) r_g(x)`, claim `0` (`fam`,
   `cubeSum_fam`);
3. the mapped stage of the families (`MappedSumcheck.stageRedM`, `b` coins, cubic rounds);
4. the sent values `A_k~(ρ)`, `B_k~(ρ)`, `C_j~(ρ)` of every run of every group, in the order of
   `Plan.runOf`, checked against the stage's final value (`valCheck`, `evalMle_famTerms`);
5. `λ` (`MappedSumcheck.powRedM`) on the values' defects.

`frontRed_sound`: from "every group's residual vanishes" to the claim `frontOut` that the defects
batched at `λ` vanish, which `frontOut_iff` reads as the integer query's right side,
`u = Σ_v λ^v A_v~(ρ)`. `front_input_false`: a row of a group that is not exact (its two sides
differ as naturals) makes the input claim false, for shapes whose sides stay below `q`
(`Plan.FitsQ`, `resid_zero_iff`). `frontRed_degSum`: `F (n + b + 3 n + M - 1)` flips, `M` the
number of runs.

`Red.param` (a reduction chosen by a context carried alongside) and `vzeroRedM` (several tables at
shared mapped challenges) are the two combinators the chain needs beyond `Dsig.Spine.IntMulSound`.
-/

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound
open Dsig.Spine.MappedSumcheck
open Dsig.Spine.Stage (Family StageOk stageOkB stageOkB_iff stageIn_iff diffTab finalBatch evalMle_batch
  batchTerms)
open Dsig.Spine.LinearBatch (coefEq)
open Dsig.Spine.PrimeField
open Dsig.Spine.IntMulBitz (q)
open Dsig.BinField (npow)
open Dsig.Compiler.SlabSum (prodsVal linsVal)

set_option autoImplicit false

namespace Dsig.Spine.IntMulBitzChain

/-! ## Several tables at shared mapped challenges -/

section VZero

variable {C Q : Type} [LawfulIntegralDomain Q] [DecidableEq Q]

/-- `M` tables, all claimed to vanish on the cube, bound at the same `N` drawn challenges read
through `φ`; `F` flips a coordinate. -/
def vzeroRedM {X : Type} (φ : C → Q) (F N M : Nat) (tabs : X → Nat → Nat → Q) (ok : X → Bool) :
    Red C X (X × List C) where
  N := N
  deg := fun _ => F
  run _ x rs := some (x, rs)
  live _ x pref := ok x && (List.range M).all (fun ρ => zeroLiveM φ (tabs x ρ) N pref)

/-- **Tables claimed to vanish, at shared mapped challenges**: `F` flips a coordinate, for drawn
challenges of which at most `F * B.length` map into any list `B` (`IntMulBitzLift.fib_phiQ`). -/
theorem vzeroRedM_sound {X : Type} (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (F : Nat)
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (N M : Nat) (tabs : X → Nat → Nat → Q) (ok : X → Bool) :
    (vzeroRedM φ F N M tabs ok).Sound
      (fun x => ok x && (List.range M).all (fun ρ => allZero (tabs x ρ) N))
      (fun o => ok o.1 && decide (o.2.length = N)
        && (List.range M).all (fun ρ => decide (mle (tabs o.1 ρ) (o.2.map φ) = zero))) where
  start _ x hl := by
    simp only [vzeroRedM, zeroLiveM, zeroLive, List.map_nil, List.length_nil, Nat.sub_zero] at hl
    exact hl
  finish _ x rs hlen hacc := by
    simp only [Red.accepts, vzeroRedM, Bool.and_eq_true, List.all_eq_true] at hacc hlen
    simp only [vzeroRedM, Bool.and_eq_true, List.all_eq_true]
    refine ⟨hacc.1.1, fun ρ hρ => ?_⟩
    simp only [zeroLiveM, zeroLive, List.length_map, hlen, Nat.sub_self, allZero, Nat.pow_zero,
      List.range_one, List.all_cons, List.all_nil, Bool.and_true]
    exact hacc.2 ρ hρ
  flip S hS _ x pref hlen hdead := by
    simp only [vzeroRedM] at hlen hdead ⊢
    cases hok : ok x with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and] at hdead ⊢
      obtain ⟨ρ, hρ, hz⟩ : ∃ ρ, ρ ∈ List.range M ∧ zeroLiveM φ (tabs x ρ) N pref = false := by
        apply Decidable.byContradiction
        intro hno
        have : (List.range M).all (fun ρ => zeroLiveM φ (tabs x ρ) N pref) = true :=
          List.all_eq_true.mpr fun ρ hρ => by
            cases h : zeroLiveM φ (tabs x ρ) N pref with
            | false => exact absurd ⟨ρ, hρ, h⟩ hno
            | true => rfl
        rw [this] at hdead; cases hdead
      let B := enumQ.filter fun s => zeroLive (tabs x ρ) N (pref.map φ ++ [s])
      have hB : B.length ≤ 1 :=
        zero_flip_bound enumQ henum (tabs x ρ) N (pref.map φ) (by rw [List.length_map]; exact hlen) hz
      refine Nat.le_trans (length_filter_mono' S _ (fun r => B.contains (φ r)) (fun r _ hr => ?_))
        (Nat.le_trans (hfib S hS B) (by have := Nat.mul_le_mul_left F hB; omega))
      have h := (List.all_eq_true.mp hr) ρ hρ
      simp only [zeroLiveM, List.map_append, List.map_cons, List.map_nil] at h
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hall _, h⟩)

theorem vzeroRedM_degSum {X : Type} (φ : C → Q) (F N M : Nat) (tabs : X → Nat → Nat → Q) (ok : X → Bool) :
    degSum (vzeroRedM φ F N M tabs ok).deg 0 (vzeroRedM φ F N M tabs ok).N = N * F :=
  degSum_const _ F N 0 (fun _ _ => rfl)

end VZero

/-! ## A row group's tables over `F_q` -/

/-- The prime field of the front. -/
abbrev Q := PField q

/-- `Σ_{k < K} f k` over the naturals, as a residue: the residues' sum. -/
theorem ofNat_blockOff (f : Nat → Nat) : ∀ K, (PField.ofNat (blockOff f K) : Q) = sumTo (fun k => PField.ofNat (f k)) K
  | 0 => rfl
  | K + 1 => by
    show PField.ofNat (blockOff f K + f K) = add (sumTo _ K) _
    rw [PField.ofNat_add, ofNat_blockOff f K]

theorem blockOff_le {f g : Nat → Nat} : ∀ K, (∀ k, k < K → f k ≤ g k) → blockOff f K ≤ blockOff g K
  | 0, _ => Nat.le_refl 0
  | K + 1, h => Nat.add_le_add (blockOff_le K fun k hk => h k (by omega)) (h K (by omega))

section TermAlg

variable {R : Type} [LawfulCommRing R]

theorem evalTerms_map_range (f : Nat → Term R) (x : Nat) : ∀ K,
    evalTerms ((List.range K).map f) x = sumTo (fun k => evalTerms [f k] x) K
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.map_append, Dsig.Spine.Stage.evalTerms_append, evalTerms_map_range f x K]
    rfl

theorem evalMle_map_range (f : Nat → Term R) (rs : List R) : ∀ K,
    evalMle ((List.range K).map f) rs = sumTo (fun k => evalMle [f k] rs) K
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.map_append, Dsig.Spine.Stage.evalMle_append, evalMle_map_range f rs K]
    rfl

theorem sumTo_neg (f : Nat → R) : ∀ n, sumTo (fun i => sub zero (f i)) n = sub zero (sumTo f n)
  | 0 => (LawfulCommRing.sub_self _).symm
  | n + 1 => by
    show add (sumTo _ n) (sub zero (f n)) = sub zero (add (sumTo f n) (f n))
    rw [sumTo_neg f n]
    field_alg

end TermAlg

/-! ## The front of a plan -/

/-- A run count rounded up to a power of two: the least `b` with `x ≤ 2^b`. -/
def clog (x : Nat) : Nat := if x ≤ 1 then 0 else Nat.log2 (x - 1) + 1

theorem le_two_pow_clog (x : Nat) : x ≤ 2 ^ clog x := by
  unfold clog
  split
  · simp; omega
  · have := @Nat.lt_log2_self (x - 1)
    omega

end Dsig.Spine.IntMulBitzChain

namespace Dsig.Spine.IntMulSound

open Dsig.Spine.IntMulBitzChain

/-! ## A reduction chosen by a carried context -/

section Param

variable {R : Type}

/-- Run the reduction `ρ x` on the second claim, `x` carried unchanged, with the side claim `ok x`.
Every `ρ x` has `N` challenges and the bounds `deg`. -/
def Red.param {X A B : Type} (N : Nat) (deg : Nat → Nat) (ok : X → Bool) (ρ : X → Red R A B) :
    Red R (X × A) (X × B) where
  N := N
  deg := deg
  run P xa rs := ((ρ xa.1).run P xa.2 rs).map (fun b => (xa.1, b))
  live P xa pref := ok xa.1 && (ρ xa.1).live P xa.2 pref

/-- **A reduction chosen by the context is sound** when each choice is, with the same number of
challenges and the same bounds. -/
theorem Red.param_sound {X A B : Type} {N : Nat} {deg : Nat → Nat} {ok : X → Bool}
    {ρ : X → Red R A B} {inA : X → A → Bool} {outB : X → B → Bool}
    (hN : ∀ x, (ρ x).N = N) (hdeg : ∀ x, (ρ x).deg = deg) (h : ∀ x, (ρ x).Sound (inA x) (outB x)) :
    (Red.param N deg ok ρ).Sound (fun xa => ok xa.1 && inA xa.1 xa.2)
      (fun xb => ok xb.1 && outB xb.1 xb.2) where
  start P xa hl := by
    simp only [Red.param, Bool.and_eq_true] at hl ⊢
    exact ⟨hl.1, (h xa.1).start P xa.2 hl.2⟩
  finish P xa rs hlen hacc := by
    simp only [Red.accepts, Red.param] at hacc
    simp only [Red.param, Bool.and_eq_true]
    revert hacc
    cases hb : (ρ xa.1).run P xa.2 rs with
    | none => intro h; cases h
    | some b =>
      intro hacc
      simp only [Option.map_some, Bool.and_eq_true] at hacc
      exact ⟨hacc.1, (h xa.1).finish P xa.2 rs (by rw [hN]; exact hlen)
        (by simp only [Red.accepts, hb]; exact hacc.2)⟩
  flip S hS P xa pref hlen hdead := by
    simp only [Red.param] at hdead ⊢
    cases hc : ok xa.1 with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hc, Bool.true_and] at hdead ⊢
      rw [← hdeg xa.1]
      exact (h xa.1).flip S hS P xa.2 pref (by rw [hN]; exact hlen) hdead

theorem Red.param_degSum {X A B : Type} (N : Nat) (deg : Nat → Nat) (ok : X → Bool) (ρ : X → Red R A B) :
    degSum (Red.param N deg ok ρ).deg 0 (Red.param N deg ok ρ).N = degSum deg 0 N := rfl

end Param

namespace Shape

variable (S : Shape) (seg : Nat → BitVec 64)

/-- Run `ρ` over the rows, as residues. -/
def tabQ (ρ : Nat) : Nat → Q := fun x => PField.ofNat (S.runVal seg ρ x)

/-- A row's residual from its runs' values `val ρ`: `Σ_k u_k val(2k) val(2k+1) - Σ_j v_j val(2K+j)`. -/
def residAt (val : Nat → Q) : Q :=
  sub (sumTo (fun k => mul (PField.ofNat (S.u k)) (mul (val (2 * k)) (val (2 * k + 1)))) S.K)
    (sumTo (fun j => mul (PField.ofNat (S.v j)) (val (2 * S.K + j))) S.J)

/-- **The group's residual table**: row `x`'s residual over `F_q`. -/
def resid : Nat → Q := fun x => S.residAt (fun ρ => S.tabQ seg ρ x)

theorem residAt_congr {val val' : Nat → Q} (h : ∀ ρ, ρ < S.M → val ρ = val' ρ) :
    S.residAt val = S.residAt val' := by
  unfold residAt
  rw [sumTo_congr S.K (fun k hk => by
      rw [h (2 * k) (by unfold M K at *; omega), h (2 * k + 1) (by unfold M K at *; omega)]),
    sumTo_congr S.J (fun j hj => by rw [h (2 * S.K + j) (by unfold M J at *; omega)])]

/-- The largest product side of a row: `Σ_k u_k (2^la_k - 1) (2^lb_k - 1)`. -/
def pmax : Nat := blockOff (fun k => S.u k * ((2 ^ S.la k - 1) * (2 ^ S.lb k - 1))) S.K

/-- The largest linear side: `Σ_j v_j (2^lc_j - 1)`. -/
def lmax : Nat := blockOff (fun j => S.v j * (2 ^ S.lc j - 1)) S.J

theorem runVal_lt (ρ x : Nat) : S.runVal seg ρ x < 2 ^ S.bits ρ :=
  Dsig.Spine.IntMulExponent.bitsVal_lt _ _

theorem prodsVal_le (x : Nat) (hx : x < S.count) : prodsVal seg (S.row x).prods ≤ S.pmax := by
  rw [S.prodsVal_row seg x hx]
  apply blockOff_le
  intro k hk
  have ha := S.runVal_lt seg (2 * k) x
  have hb := S.runVal_lt seg (2 * k + 1) x
  rw [S.bits_a k hk] at ha
  rw [S.bits_b k hk] at hb
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb))

theorem linsVal_le (x : Nat) (hx : x < S.count) : linsVal seg (S.row x).lins ≤ S.lmax := by
  rw [S.linsVal_row seg x hx]
  apply blockOff_le
  intro j _
  have hc := S.runVal_lt seg (2 * S.K + j) x
  rw [S.bits_c j] at hc
  exact Nat.mul_le_mul_left _ (Nat.le_pred_of_lt hc)

theorem resid_eq (x : Nat) (hx : x < S.count) :
    S.resid seg x = sub (PField.ofNat (prodsVal seg (S.row x).prods)) (PField.ofNat (linsVal seg (S.row x).lins)) := by
  rw [S.prodsVal_row seg x hx, S.linsVal_row seg x hx, ofNat_blockOff, ofNat_blockOff]
  unfold resid residAt tabQ
  congr 1
  · exact sumTo_congr _ fun k _ => by rw [PField.ofNat_mul, PField.ofNat_mul]
  · exact sumTo_congr _ fun j _ => by rw [PField.ofNat_mul]

/-- **A row is exact exactly when its residual vanishes**, for a shape whose two sides stay below
`q` (`hp`, `hl`: closed terms for a concrete shape, `by decide`). -/
theorem resid_zero_iff (x : Nat) (hx : x < S.count) (hp : S.pmax < q) (hl : S.lmax < q) :
    S.resid seg x = zero ↔ prodsVal seg (S.row x).prods = linsVal seg (S.row x).lins := by
  rw [S.resid_eq seg x hx, LawfulIntegralDomain.sub_eq_zero_iff, PField.ofNat_eq_iff]
  exact ⟨Dsig.Spine.IntMulBitz.eq_of_mod_eq_of_lt (Nat.lt_of_le_of_lt (S.prodsVal_le seg x hx) hp)
    (Nat.lt_of_le_of_lt (S.linsVal_le seg x hx) hl), fun h => by rw [h]⟩

/-- The group's zero-check family at the point `τ`: `Σ_x eq(τ, x) r(x)` as terms, one per product
`u_k · eq · a_k · b_k` and one per linear term `-v_j · eq · c_j`. -/
def famTerms (τ : List Q) : List (Term Q) :=
  (List.range S.K).map (fun k => (PField.ofNat (S.u k),
      [Factor.full (eqTab τ), Factor.full (S.tabQ seg (2 * k)), Factor.full (S.tabQ seg (2 * k + 1))]))
    ++ (List.range S.J).map (fun j => (sub zero (PField.ofNat (S.v j)),
      [Factor.full (eqTab τ), Factor.full (S.tabQ seg (2 * S.K + j))]))

/-- The family on `n` row variables, claim `0`. -/
def fam (n : Nat) (τ : List Q) : Family Q := ⟨n, S.famTerms seg τ, zero⟩

end Shape

namespace Shape

variable (S : Shape) (seg : Nat → BitVec 64)

theorem evalTerms_famTerms (τ : List Q) (x : Nat) :
    evalTerms (S.famTerms seg τ) x = mul (eqTab τ x) (S.resid seg x) := by
  unfold famTerms resid residAt
  rw [Dsig.Spine.Stage.evalTerms_append, evalTerms_map_range, evalTerms_map_range]
  have e1 : ∀ k, evalTerms [(PField.ofNat (S.u k), [Factor.full (eqTab τ), Factor.full (S.tabQ seg (2 * k)),
      Factor.full (S.tabQ seg (2 * k + 1))])] x
      = mul (eqTab τ x) (mul (PField.ofNat (S.u k)) (mul (S.tabQ seg (2 * k) x) (S.tabQ seg (2 * k + 1) x))) := by
    intro k
    show add (mul (PField.ofNat (S.u k)) (mul (eqTab τ x) (mul (S.tabQ seg (2 * k) x)
      (mul (S.tabQ seg (2 * k + 1) x) one)))) zero = _
    field_alg
  have e2 : ∀ j, evalTerms [(sub zero (PField.ofNat (S.v j)), [Factor.full (eqTab τ),
      Factor.full (S.tabQ seg (2 * S.K + j))])] x
      = mul (eqTab τ x) (sub zero (mul (PField.ofNat (S.v j)) (S.tabQ seg (2 * S.K + j) x))) := by
    intro j
    show add (mul (sub zero (PField.ofNat (S.v j))) (mul (eqTab τ x) (mul (S.tabQ seg (2 * S.K + j) x) one)))
      zero = _
    field_alg
  rw [sumTo_congr _ (fun k _ => e1 k), sumTo_congr _ (fun j _ => e2 j), sumTo_mul_left', sumTo_mul_left',
    sumTo_neg]
  field_alg

theorem evalMle_famTerms (τ rs : List Q) :
    evalMle (S.famTerms seg τ) rs = mul (mle (eqTab τ) rs) (S.residAt (fun ρ => mle (S.tabQ seg ρ) rs)) := by
  unfold famTerms residAt
  rw [Dsig.Spine.Stage.evalMle_append, evalMle_map_range, evalMle_map_range]
  have e1 : ∀ k, evalMle [(PField.ofNat (S.u k), [Factor.full (eqTab τ), Factor.full (S.tabQ seg (2 * k)),
      Factor.full (S.tabQ seg (2 * k + 1))])] rs
      = mul (mle (eqTab τ) rs) (mul (PField.ofNat (S.u k))
          (mul (mle (S.tabQ seg (2 * k)) rs) (mle (S.tabQ seg (2 * k + 1)) rs))) := by
    intro k
    show add (mul (PField.ofNat (S.u k)) (mul (mle (eqTab τ) rs) (mul (mle (S.tabQ seg (2 * k)) rs)
      (mul (mle (S.tabQ seg (2 * k + 1)) rs) one)))) zero = _
    field_alg
  have e2 : ∀ j, evalMle [(sub zero (PField.ofNat (S.v j)), [Factor.full (eqTab τ),
      Factor.full (S.tabQ seg (2 * S.K + j))])] rs
      = mul (mle (eqTab τ) rs) (sub zero (mul (PField.ofNat (S.v j)) (mle (S.tabQ seg (2 * S.K + j)) rs))) := by
    intro j
    show add (mul (sub zero (PField.ofNat (S.v j))) (mul (mle (eqTab τ) rs)
      (mul (mle (S.tabQ seg (2 * S.K + j)) rs) one))) zero = _
    field_alg
  rw [sumTo_congr _ (fun k _ => e1 k), sumTo_congr _ (fun j _ => e2 j), sumTo_mul_left', sumTo_mul_left',
    sumTo_neg]
  field_alg

/-- **The family's sum is the residual's extension at `τ`.** -/
theorem cubeSum_fam (τ : List Q) (n : Nat) (hτ : τ.length = n) :
    cubeSum (S.famTerms seg τ) n = mle (S.resid seg) τ := by
  unfold cubeSum
  rw [sumTo_congr _ (fun x _ => S.evalTerms_famTerms seg τ x), ← hτ]
  exact sum_eq_mul_eq_mle τ _

theorem famTerms_valid (τ : List Q) : TermsValid (S.famTerms seg τ) := by
  intro t ht f hf
  unfold famTerms at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem famTerms_deg (τ : List Q) : ∀ t, t ∈ S.famTerms seg τ → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  unfold famTerms at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    simp [termDeg, Factor.full]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    simp [termDeg, Factor.full]

end Shape

namespace Plan

variable (P : Plan) (seg : Nat → BitVec 64)

/-- The shapes' sides stay below `q`, so a row is exact when it holds modulo `q`. Decidable for a
concrete plan. -/
def FitsQ : Prop := ∀ g, g < P.G → (P.grp g).pmax < q ∧ (P.grp g).lmax < q

/-- Global run `v` over the rows, as residues: run `ρ` of group `g` for `(g, ρ) = runOf v`. -/
def gtab (v : Nat) : Nat → Q := (P.grp (P.runOf v).1).tabQ seg (P.runOf v).2

/-- The stage's coins: `G` families. -/
def bq : Nat := clog P.G

variable {C : Type} (φ : C → Q) (dec : List C → List Q) (F : Nat)

/-- The families of the stage from `τ` (drawn). -/
def famsOf (x : Unit × List C) : List (Family Q) :=
  (List.range P.G).map fun g => (P.grp g).fam seg P.n (x.2.map φ)

/-- The receiver's value for group `g`'s family from the sent values: `eq(τ, ρ) r(vals)`. -/
def ysOf (τ' ρ' : List Q) (vals : List Q) : List Q :=
  (List.range P.G).map fun g => mul (eqPoints τ' ρ') ((P.grp g).residAt (fun r => vals.getD (P.rOff g + r) zero))

/-- The state after the sent values: `((τ, ρ), vals)`. -/
abbrev V (C : Type) := (List C × List C) × List Q

/-- Step 2: `|τ| = n`. -/
def tauCheck (x : Unit × List C) (_ : List C) : Option (Unit × List C) :=
  if x.2.length = P.n then some x else none

/-- Step 4, the sent values (message tag `2`): the lengths of the coins, `ρ` and `τ`, and the
stage's final value against the families' values from the sent run values. -/
noncomputable def valCheck (o : ((Unit × List C) × List C) × List C × Q) (msg : List C) : Option (V C) :=
  if o.1.2.length = P.bq ∧ o.2.1.length = P.n ∧ o.1.1.2.length = P.n ∧
    o.2.2 = finalBatch (coefEq (o.1.2.map φ)) (P.famsOf seg φ o.1.1) (o.2.1.map φ)
      (P.ysOf (o.1.1.2.map φ) (o.2.1.map φ) (dec msg))
  then some ((o.1.1.2, o.2.1), dec msg) else none

/-- What the values' state carries: `|τ| = |ρ| = n`. -/
def okV (x : V C) : Bool := decide (x.1.1.length = P.n) && decide (x.1.2.length = P.n)

/-- The sent values' defects `vals_v - A_v~(ρ)`, one per global run. -/
def defects (x : V C) : List Q :=
  (List.range P.Mseg).map fun v => sub (x.2.getD v zero) (mle (P.gtab seg v) (x.1.2.map φ))

/-- **The front** (steps 1 to 5): `τ`, `|τ| = n`, the mapped stage, the sent values, `λ`. -/
noncomputable def frontRed : Red C Unit (V C × Q) :=
  ((((vzeroRedM φ F P.n P.G (fun _ g => (P.grp g).resid seg) (fun _ => true)).comp
    (Red.step 0 P.tauCheck (fun o => true && decide (o.2.length = P.n)
      && (List.range P.G).all (fun g => decide (mle ((P.grp g).resid seg) (o.2.map φ) = zero))))).comp
    (stageRedM φ dec F P.bq P.n (fun _ => 3) (P.famsOf seg φ))).comp
    (Red.step 2 (P.valCheck seg φ dec) (stageOutM φ P.bq P.n (fun _ => 3) (P.famsOf seg φ)))).comp
    ({ powRedM φ P.Mseg (P.defects seg φ) (P.okV) with deg := fun _ => F * (P.Mseg - 1) } :
      Red C (V C) (V C × Q))

/-- The front's input claim: every group's residual vanishes on every row. -/
def frontIn (_ : Unit) : Bool := true && (List.range P.G).all fun g => allZero ((P.grp g).resid seg) P.n

/-- The front's output claim: the lengths, and the defects batched at `λ` vanish. -/
def frontOut (o : V C × Q) : Bool :=
  P.okV o.1 && decide (UniPoly.eval ⟨P.defects seg φ o.1⟩ o.2 = zero)

theorem famsOf_ok (x : Unit × List C) : StageOk P.bq P.n (fun _ => 3) (P.famsOf seg φ x) := by
  refine ⟨?_, fun f hf => ?_⟩
  · simp only [famsOf, List.length_map, List.length_range]; exact le_two_pow_clog _
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨Nat.le_refl _, (P.grp g).famTerms_valid seg _, fun t ht i _ => (P.grp g).famTerms_deg seg _ t ht i⟩

theorem rOff_lt {g r : Nat} (hg : g < P.G) (hr : r < P.Mg g) : P.rOff g + r < P.Mseg :=
  blockOff_lt P.Mg hg hr

theorem runOf_off' {g r : Nat} (hg : g < P.G) (hr : r < P.Mg g) : P.runOf (P.rOff g + r) = (g, r) :=
  blockOf_off P.Mg P.G g r hg hr

/-- Step 4 is sound: a passing check with true values gives the stage's output claim. -/
theorem valCheck_sound (o : ((Unit × List C) × List C) × List C × Q) (msg : List C) (x : V C)
    (hc : P.valCheck seg φ dec o msg = some x)
    (hout : (P.okV x && (P.defects seg φ x).all (fun c => decide (c = zero))) = true) :
    stageOutM φ P.bq P.n (fun _ => 3) (P.famsOf seg φ) o = true := by
  unfold valCheck at hc
  split at hc
  · next hck =>
    cases hc
    obtain ⟨hb, hρ, hτ, hfin⟩ := hck
    simp only [okV, defects, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      List.mem_range, forall_exists_index, and_imp] at hout
    have hdef : ∀ v, v < P.Mseg → (dec msg).getD v zero = mle (P.gtab seg v) (o.2.1.map φ) := fun v hv =>
      eq_of_sub_eq_zero (hout.2 _ v hv rfl)
    have hok := P.famsOf_ok seg φ o.1.1
    have hokB : stageOkB P.bq P.n (fun _ => 3) (P.famsOf seg φ o.1.1) = true := (stageOkB_iff _ _ _ _).2 hok
    unfold stageOutM scOutM Dsig.Spine.MappedSumcheck.stageCtxM Dsig.Spine.MappedSumcheck.stageTermsM
    simp only [hokB, ite_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hb, hρ⟩, ?_⟩
    rw [evalMle_batch _ _ _ (fun f hf => by rw [List.length_map, hρ]; exact (hok.2 f hf).1), hfin]
    congr 1
    unfold famsOf ysOf
    rw [List.map_map]
    apply List.map_congr_left
    intro g hg
    have hg' : g < P.G := List.mem_range.mp hg
    simp only [Function.comp_apply, Shape.fam]
    rw [List.take_of_length_le (by rw [List.length_map, hρ]; exact Nat.le_refl _), Shape.evalMle_famTerms,
      mle_eqTab _ _ (by rw [List.length_map, List.length_map, hρ, hτ])]
    congr 1
    apply Shape.residAt_congr
    intro r hr
    rw [hdef _ (P.rOff_lt hg' hr), gtab, P.runOf_off' hg' hr]
  · cases hc

/-- **The front is round-by-round sound**: from "every group's residual vanishes on every row" to
the lengths and "the sent values' defects batched at `λ` vanish". Hypotheses: `enumQ` enumerates
`F_q` (`IntMulBitzLift.enumQ`); `hfib` bounds `φ`'s fibres (`IntMulBitzLift.fib_phiQ` with
`F = 2^145` at `GF(2^320)`). -/
theorem frontRed_sound (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length) :
    (P.frontRed seg φ dec F).Sound (P.frontIn seg) (P.frontOut seg φ) := by
  have s1 := vzeroRedM_sound (X := Unit) enumQ henum hall φ F hfib P.n P.G (fun _ g => (P.grp g).resid seg) (fun _ => true)
  have s2 := Red.step_sound (R := C) 0 P.tauCheck (fun o => true && decide (o.2.length = P.n)
      && (List.range P.G).all (fun g => decide (mle ((P.grp g).resid seg) (o.2.map φ) = zero)))
    (fun x => stageInM P.bq P.n (fun _ => 3) (P.famsOf seg φ x)) (fun a _ b hb hout => by
      unfold tauCheck at hb
      split at hb
      · next hlen =>
        cases hb
        have hok := P.famsOf_ok seg φ a
        have hall' := (stageIn_iff _ _ _ _ hok).1 hout
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨hlen, fun g hg => ?_⟩
        have hf := hall' _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩)
        unfold Dsig.Spine.Stage.Family.Holds Shape.fam at hf
        dsimp only at hf
        rw [Shape.cubeSum_fam _ _ _ _ (by rw [List.length_map, hlen])] at hf
        exact hf.symm
      · cases hb)
  have s3 := stageRedM_sound enumQ henum hall φ F hfib dec P.bq P.n (fun _ => 3) (fun _ => by decide)
    (P.famsOf seg φ)
  have s4 := Red.step_sound (R := C) 2 (P.valCheck seg φ dec)
    (stageOutM φ P.bq P.n (fun _ => 3) (P.famsOf seg φ))
    (fun x => P.okV x && (P.defects seg φ x).all (fun c => decide (c = zero)))
    (fun o msg x hc hout => P.valCheck_sound seg φ dec o msg x hc hout)
  have s5 := powRedM_sound enumQ henum hall φ F hfib P.Mseg (P.defects seg φ) P.okV
    (fun x => by simp [defects])
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s1 s2) s3) s4) s5

theorem frontRed_degSum :
    degSum (P.frontRed seg φ dec F).deg 0 (P.frontRed seg φ dec F).N
      = F * (P.n + P.bq + 3 * P.n + (P.Mseg - 1)) := by
  simp only [frontRed, stageRedM, Red.comp_degSum, vzeroRedM_degSum]
  show P.n * F + 0 + (degSum (fun _ => F * 1) 0 P.bq + (0 + degSum (fun _ => F * 3) 0 P.n)) + 0
    + degSum (fun _ => F * (P.Mseg - 1)) 0 1 = _
  rw [degSum_const _ (F * 1) P.bq 0 (fun _ _ => rfl), degSum_const _ (F * 3) P.n 0 (fun _ _ => rfl),
    degSum_const _ (F * (P.Mseg - 1)) 1 0 (fun _ _ => rfl)]
  simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_zero, Nat.zero_add]
  rw [Nat.mul_comm P.n F, Nat.mul_comm P.bq F, Nat.mul_left_comm P.n F 3, Nat.mul_comm P.n 3]
  omega

/-- **A row that is not exact makes the front's input claim false**: for a plan whose shapes' sides
stay below `q` (`hq`), whose rows fit `2^n` (`hP`, the shape check of `IntMulCo::new`), a row `x`
of a group `g` whose two sides differ as naturals has a nonzero residual. -/
theorem front_input_false (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ g, g < P.G ∧ ∃ x, x < (P.grp g).count ∧
      prodsVal seg ((P.grp g).row x).prods ≠ linsVal seg ((P.grp g).row x).lins) :
    P.frontIn seg () = false := by
  obtain ⟨g, hg, x, hx, hne⟩ := hbad
  have hn := (hP g hg).1
  have hr : (P.grp g).resid seg x ≠ zero := fun h =>
    hne (((P.grp g).resid_zero_iff seg x hx (hq g hg).1 (hq g hg).2).1 h)
  have hf := allZero_false_of_ne _ P.n x (Nat.lt_of_lt_of_le hx hn) hr
  unfold frontIn
  rw [Bool.true_and]
  cases hall : (List.range P.G).all fun g => allZero ((P.grp g).resid seg) P.n with
  | false => rfl
  | true =>
    have := List.all_eq_true.1 hall g (List.mem_range.2 hg)
    rw [hf] at this
    cases this

end Plan

end Dsig.Spine.IntMulSound



#assert_std_axioms Dsig.Spine.IntMulSound.Red.param_sound Dsig.Spine.IntMulBitzChain.vzeroRedM_sound
  Dsig.Spine.IntMulSound.Shape.resid_zero_iff Dsig.Spine.IntMulSound.Shape.cubeSum_fam
  Dsig.Spine.IntMulSound.Shape.evalMle_famTerms Dsig.Spine.IntMulSound.Plan.valCheck_sound
  Dsig.Spine.IntMulSound.Plan.frontRed_sound Dsig.Spine.IntMulSound.Plan.frontRed_degSum
  Dsig.Spine.IntMulSound.Plan.front_input_false
