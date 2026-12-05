import Hfhss.ConcreteSecurity.Guessing

/-!
# Probability-ordered dual hybrid: a lower bound on the cost (`ConcreteSecurity/Hybrid.lean`)

`Lattice.hybridCost R P C g d β N mass` is the cost of guessing `g` coordinates with `N` candidates of
total probability `mass` and running the dual on the other `n - g`. For any admissible list
(`GuessList w g N mass`), with `ρ = -log2 mass ≥ 0`:

* `cost ≥ ρ + s β + max(0, 2 adv - v β)` (the lattice term), and
* `cost ≥ ρ + log2 N + 2 adv` (the guessing term; `log2 N / 2` under Grover),

where `adv` is the dual advantage exponent on `n - g` coordinates, bounded below for every lattice
dimension by `advLo` (`Dual.lean`), and `N`, `ρ` are tied by `GuessList.tradeoff`.

The checker takes a certificate: a list of **blocks** partitioning `g ∈ [0, ∞)`. A block starting at
`g₀` carries a number `nrmin ≤ n - g` of remaining coordinates valid on the whole block and a list
of **bands** `(ν, Λ)`, increasing in `ν`. On the band `2^ν' ≤ N ≤ 2^ν` the trade-off with that `Λ`
gives `ρ ≥ rhoLo`, and `bandOK` checks `max(lattice, guess) + ρ ≥ T` from `ν'`, `rhoLo` and `advLo`.
The last band (`N ≥ 2^ν'`) uses `ρ ≥ 0`. A block may leave the block sizes below its `βlo` to a
prefilter, the dual bound on `nr0 ≤ nrmin` coordinates. The certificate only has to be accepted: `hybrid_cost_ge`
holds for whatever blocks and bands pass, for every `g`, `d ≥ 1`, `β ≥ 50`, `N` and `mass`.
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/-- A range of guessed-coordinate counts `g ≥ ga` with `n - g ≥ nrmin`, and its bands `(ν, Λ)`. -/
structure Block where
  ga : Nat
  nrmin : Nat
  /-- Block sizes below `βlo` are left to the prefilter. -/
  βlo : Nat
  bands : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- Lower bound for `2^40 · (-log2 mass)` when `N ≤ 2^ν`:
    `mass ≤ (2^ν Λ² + M₂^ga) / (Λ W^ga)`. -/
def rhoLo (w : List Nat) (ga ν Λ : Nat) : Int :=
  (log2Lo (Λ * w.sum ^ ga) : Int) - (log2Hi (2 ^ ν * (Λ * Λ) + (Guess.sq w).sum ^ ga) : Int)

/-- One band at one block size: `T ≤ s β + ρ`, or `T ≤ s β + X - v β + ρ`, or
    `T ≤ ν' - c + X + ρ` (`ν'/2` under Grover), with `X = adv / 2^40`, `ρ = max(rho, 0) / 2^40` and
    `c = credit / 2^40` an amount the model subtracts from the guessing term (`0` unless the cost
    model credits an automorphism orbit). -/
def bandOK (C : CostModel) (credit : Int) (Tnum Tden : Nat) (adv : Int) (νprev : Nat) (rho : Int) (β : Nat) :
    Bool :=
  decide ((2000 * Tnum * scale : Int) ≤ C.sieveNum * β * scale * Tden + 2000 * max rho 0 * Tden) ||
  decide ((2000 * Tnum * scale : Int)
    ≤ ((C.sieveNum : Int) - C.vecNum) * β * scale * Tden + 2000 * (adv + max rho 0) * Tden) ||
  (if C.grover then
      decide ((2 * Tnum * scale : Int) ≤ (νprev * scale - 2 * credit + 2 * adv + 2 * max rho 0) * Tden)
   else decide ((Tnum * scale : Int) ≤ (νprev * scale - credit + adv + max rho 0) * Tden))

def bandsOK (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (ga : Nat) (adv : Int) (β : Nat) :
    Nat → List (Nat × Nat) → Bool
  | νprev, [] => bandOK C credit Tnum Tden adv νprev 0 β
  | νprev, (ν, Λ) :: rest =>
    bandOK C credit Tnum Tden adv νprev (rhoLo w ga ν Λ) β && bandsOK C credit Tnum Tden w ga adv β ν rest

/-- The `Λ` used for the band `N ≤ 2^ν` at `ga`: `⌊√(M₂^ga / 2^ν)⌋`, which balances the two terms
    of the trade-off. Any `Λ` is sound. -/
def bandLam (w : List Nat) (ga ν : Nat) : Nat := isqrt ((Guess.sq w).sum ^ ga / 2 ^ ν)

/-- A block given by its band exponents only. -/
def mkBlock (w : List Nat) (ga nrmin βlo : Nat) (νs : List Nat) : Block :=
  ⟨ga, nrmin, βlo, νs.map (fun ν => (ν, bandLam w ga ν))⟩

/-- A block is checked at every block size in `[βlo, βT)`. Below `βlo` it relies on the prefilter,
    which needs `nr0 ≤ nrmin` and `βlo ≤ β0`. -/
def blockOK (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat) (b : Block) :
    Bool :=
  (decide (b.βlo ≤ 50) || (decide (nr0 ≤ b.nrmin) && decide (b.βlo ≤ β0))) &&
    allFrom (fun β => decide (β < b.βlo) || bandsOK C credit Tnum Tden w b.ga (advLo P C b.nrmin β) β 0 b.bands)
      50 (βT - 50)

/-- Every block passes, consecutive blocks leave `nrmin ≤ n - g` on the earlier one, and the last
    block claims nothing about the lattice (`nrmin = 0`). -/
def blocksOK (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat) :
    List Block → Bool
  | [] => false
  | [b] => decide (b.nrmin = 0) && blockOK P C credit Tnum Tden w βT nr0 β0 b
  | b :: b' :: rest =>
    decide (b.nrmin + b'.ga ≤ P.n + 1) && blockOK P C credit Tnum Tden w βT nr0 β0 b
      && blocksOK P C credit Tnum Tden w βT nr0 β0 (b' :: rest)

/-- The hybrid certificate check. The **prefilter** is the dual bound on `nr0` coordinates at every
    block size below `β0`: where it holds, the lattice term alone reaches `T` on every block with
    `nrmin ≥ nr0`, so those blocks are only examined on `[βlo, βT)`. -/
def hybridOK (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat)
    (blocks : List Block) : Bool :=
  decide (0 < Tden) && decide (2000 * Tnum ≤ C.sieveNum * βT * Tden) && decide (0 < w.sum)
    && decide ((Guess.sq w).sum ≤ w.sum * w.sum)
    && (match blocks with | b :: _ => decide (b.ga = 0) | [] => false)
    && allFrom (fun β => decide (β0 ≤ β) || dualOK P C nr0 Tnum Tden β) 50 (βT - 50)
    && blocksOK P C credit Tnum Tden w βT nr0 β0 blocks

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem rmax_le {x y z : K} (hx : x ≤ z) (hy : y ≤ z) : rmax x y ≤ z := by
  unfold rmax; split <;> assumption

theorem rmax_zero_mono {a b : K} (h : a ≤ b) : rmax 0 a ≤ rmax 0 b :=
  rmax_le (le_rmax_left _ _) (by have := le_rmax_right (0 : K) b; grind)

/-- The two lower bounds on the hybrid cost. -/
theorem hybridCost_ge (R : RealLog K) (P : LweParams) (C : CostModel) (g d β N : Nat) {mass T : K}
    (h : T ≤ Lattice.sieveBits C β
          + rmax 0 (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β) - R.log2 mass
      ∨ T ≤ (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K))
          + 2 * Lattice.dualAdvBits R P C (P.n - g) d β - R.log2 mass) :
    T ≤ Lattice.hybridCost R P C g d β N mass := by
  unfold Lattice.hybridCost
  simp only
  have hln : 0 ≤ R.log2 (rmax 1 (R.log2 (N : K) / R.log2 R.e)) := by
    have := R.log2_mono 1 _ OrderedRing.zero_lt_one (le_rmax_left 1 (R.log2 (N : K) / R.log2 R.e))
    rwa [R.log2_one] at this
  generalize R.log2 (rmax 1 (R.log2 (N : K) / R.log2 R.e)) = ln at *
  generalize Lattice.dualAdvBits R P C (P.n - g) d β = adv at *
  have hmono := rmax_zero_mono (show 2 * adv - Lattice.vecBits C β ≤ 2 * adv + ln - Lattice.vecBits C β by grind)
  generalize rmax 0 (2 * adv + ln - Lattice.vecBits C β) = m1 at *
  generalize rmax 0 (2 * adv - Lattice.vecBits C β) = m0 at *
  generalize (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) = ν at *
  have e1 := R.exp2_pos (Lattice.sieveBits C β + m1)
  have e2 := R.exp2_pos (ν + (2 * adv + ln))
  have l1 := R.log2_mono _ (R.exp2 (Lattice.sieveBits C β + m1) + R.exp2 (ν + (2 * adv + ln))) e1 (by grind)
  have l2 := R.log2_mono _ (R.exp2 (Lattice.sieveBits C β + m1) + R.exp2 (ν + (2 * adv + ln))) e2 (by grind)
  rw [R.log2_exp2] at l1 l2
  grind

/-- The same two lower bounds for the cost with an orbit credit. -/
theorem hybridCostAut_ge (R : RealLog K) (P : LweParams) (C : CostModel) (aut g d β N : Nat) {mass T : K}
    (h : T ≤ Lattice.sieveBits C β
          + rmax 0 (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β) - R.log2 mass
      ∨ T ≤ (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - R.log2 (aut : K)
          + 2 * Lattice.dualAdvBits R P C (P.n - g) d β - R.log2 mass) :
    T ≤ Lattice.hybridCostAut R P C aut g d β N mass := by
  unfold Lattice.hybridCostAut
  simp only
  have hln : 0 ≤ R.log2 (rmax 1 (R.log2 (N : K) / R.log2 R.e)) := by
    have := R.log2_mono 1 _ OrderedRing.zero_lt_one (le_rmax_left 1 (R.log2 (N : K) / R.log2 R.e))
    rwa [R.log2_one] at this
  generalize R.log2 (rmax 1 (R.log2 (N : K) / R.log2 R.e)) = ln at *
  generalize Lattice.dualAdvBits R P C (P.n - g) d β = adv at *
  have hmono := rmax_zero_mono (show 2 * adv - Lattice.vecBits C β ≤ 2 * adv + ln - Lattice.vecBits C β by grind)
  generalize rmax 0 (2 * adv + ln - Lattice.vecBits C β) = m1 at *
  generalize rmax 0 (2 * adv - Lattice.vecBits C β) = m0 at *
  have hg := le_rmax_left ((if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - R.log2 (aut : K)) 0
  generalize rmax ((if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - R.log2 (aut : K)) 0 = ν at *
  generalize (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) = ν0 at *
  have e1 := R.exp2_pos (Lattice.sieveBits C β + m1)
  have e2 := R.exp2_pos (ν + (2 * adv + ln))
  have l1 := R.log2_mono _ (R.exp2 (Lattice.sieveBits C β + m1) + R.exp2 (ν + (2 * adv + ln))) e1 (by grind)
  have l2 := R.log2_mono _ (R.exp2 (Lattice.sieveBits C β + m1) + R.exp2 (ν + (2 * adv + ln))) e2 (by grind)
  rw [R.log2_exp2] at l1 l2
  grind

/-- **One band.** From the integer test and the field facts it encodes. -/
theorem bandOK_sound {C : CostModel} {credit : Int} {Tnum Tden νprev β : Nat} {advs rho : Int}
    {adv ρ lN mx c : K} (hc : (scale : K) * c ≤ (credit : K))
    (hT : 0 < Tden) (h : bandOK C credit Tnum Tden advs νprev rho β = true)
    (hadv : (advs : K) ≤ (scale : K) * (2 * adv)) (hρ0 : 0 ≤ ρ) (hρ : (rho : K) ≤ (scale : K) * ρ)
    (hν : (νprev : K) ≤ lN) (hmx0 : 0 ≤ mx) (hmx1 : 2 * adv - Lattice.vecBits C β ≤ mx) :
    (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β + mx + ρ
      ∨ (Tnum : K) / (Tden : K) ≤ (if C.grover then lN / 2 else lN) - c + 2 * adv + ρ := by
  have hTK : (0 : K) < (Tden : K) := natCast_pos' hT
  have hs := scale_pos (K := K)
  have h2000 : (0 : K) < 2000 := by grind
  have hrp : ((max rho 0 : Int) : K) ≤ (scale : K) * ρ := by
    have hc : max rho 0 = rho ∨ max rho 0 = 0 := by omega
    rcases hc with hc | hc
    · rw [hc]; exact hρ
    · rw [hc]
      have := OrderedRing.mul_nonneg (Preorder.le_of_lt hs) hρ0
      grind
  simp only [bandOK, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize max rho 0 = rp at *
  unfold Lattice.sieveBits
  unfold Lattice.vecBits at hmx1
  have hρT := OrderedRing.mul_le_mul_of_nonneg_right hrp (Preorder.le_of_lt hTK)
  have hadvT := OrderedRing.mul_le_mul_of_nonneg_right hadv (Preorder.le_of_lt hTK)
  have hmxT := OrderedRing.mul_le_mul_of_nonneg_right hmx1 (Preorder.le_of_lt hTK)
  have hmx0T := OrderedRing.mul_nonneg hmx0 (Preorder.le_of_lt hTK)
  have hνT := OrderedRing.mul_le_mul_of_nonneg_right hν (Preorder.le_of_lt hTK)
  have hcT := OrderedRing.mul_le_mul_of_nonneg_right hc (Preorder.le_of_lt hTK)
  rcases h with (h | h) | h
  · left
    have hK := intCast_le' (K := K) h
    simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_natCast] at hK
    rw [show ((2000 : Int) : K) = 2000 by grind] at hK
    apply div_le_of_le_mul hTK
    apply le_of_mul_le_mul_left' (OrderedRing.mul_pos h2000 hs)
    generalize ((rp : Int) : K) = r at *
    generalize (scale : K) = S at *
    generalize (C.sieveNum : K) = sn at *
    generalize (β : K) = b at *
    generalize (Tden : K) = td at *
    generalize (Tnum : K) = tn at *
    have e1 : 2000 * S * ((sn * b / 2000 + mx + ρ) * td)
        = sn * b * S * td + 2000 * (S * (mx * td)) + 2000 * (S * ρ * td) := by grind
    have a1 := OrderedRing.mul_nonneg (Preorder.le_of_lt hs) hmx0T
    rw [e1]; grind
  · left
    have hK := intCast_le' (K := K) h
    simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_natCast] at hK
    rw [show ((2000 : Int) : K) = 2000 by grind] at hK
    apply div_le_of_le_mul hTK
    apply le_of_mul_le_mul_left' (OrderedRing.mul_pos h2000 hs)
    generalize ((rp : Int) : K) = r at *
    generalize ((advs : Int) : K) = al at *
    generalize (scale : K) = S at *
    generalize (C.sieveNum : K) = sn at *
    generalize (C.vecNum : K) = vn at *
    generalize (β : K) = b at *
    generalize (Tden : K) = td at *
    generalize (Tnum : K) = tn at *
    have e1 : 2000 * S * ((sn * b / 2000 + mx + ρ) * td)
        = sn * b * S * td + 2000 * (S * (mx * td)) + 2000 * (S * ρ * td) := by grind
    have e2 : 2000 * (S * ((2 * adv - vn * b / 2000) * td)) = 2000 * (S * (2 * adv) * td) - vn * b * S * td := by
      grind
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left hmxT (Preorder.le_of_lt hs)
    have a2 := OrderedRing.mul_le_mul_of_nonneg_left a1 (Preorder.le_of_lt h2000)
    rw [e1]; grind
  · right
    apply div_le_of_le_mul hTK
    apply le_of_mul_le_mul_left' hs
    cases hg : C.grover
    · simp only [hg, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
      have hK := intCast_le' (K := K) h
      simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_natCast] at hK
      generalize ((rp : Int) : K) = r at *
      generalize ((advs : Int) : K) = al at *
      generalize ((credit : Int) : K) = cr at *
      generalize (scale : K) = S at *
      generalize (νprev : K) = np at *
      generalize (Tden : K) = td at *
      generalize (Tnum : K) = tn at *
      have a1 := OrderedRing.mul_le_mul_of_nonneg_left hνT (Preorder.le_of_lt hs)
      grind
    · simp only [hg, ite_true, decide_eq_true_eq] at h ⊢
      have hK := intCast_le' (K := K) h
      simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_natCast] at hK
      rw [show ((2 : Int) : K) = 2 by grind] at hK
      generalize ((credit : Int) : K) = cr at *
      generalize ((rp : Int) : K) = r at *
      generalize ((advs : Int) : K) = al at *
      generalize (scale : K) = S at *
      generalize (νprev : K) = np at *
      generalize (Tden : K) = td at *
      generalize (Tnum : K) = tn at *
      have a1 := OrderedRing.mul_le_mul_of_nonneg_left hνT (Preorder.le_of_lt hs)
      grind

theorem log2Lo_zero : log2Lo 0 = 0 := by decide +kernel

/-- `T ≤ s β` from the natural-number comparison. -/
theorem sieve_ge_T {C : CostModel} {Tnum Tden β : Nat} (hT : 0 < Tden)
    (h : 2000 * Tnum ≤ C.sieveNum * β * Tden) : (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β := by
  have hTK : (0 : K) < (Tden : K) := natCast_pos' hT
  have h2000 : (0 : K) < 2000 := by grind
  have hK := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ h
  simp only [Semiring.natCast_mul] at hK
  rw [show ((2000 : Nat) : K) = 2000 by grind] at hK
  unfold Lattice.sieveBits
  apply div_le_of_le_mul hTK
  apply le_of_mul_le_mul_left' h2000
  grind

/-- **`ρ = -log2 mass` on a band.** If the list has at most `2^ν` candidates, its mass is at most
    `(2^ν Λ² + M₂^ga) / (Λ W^ga)`. -/
theorem rhoLo_sound (R : RealLog K) {w : List Nat} {g N : Nat} {mass : K} (hG : GuessList w g N mass)
    (hW : 0 < w.sum) (hM : (Guess.sq w).sum ≤ w.sum * w.sum) {ga : Nat} (hga : ga ≤ g) {ν Λ : Nat}
    (hN : N ≤ 2 ^ ν) :
    0 ≤ -R.log2 mass ∧ ((rhoLo w ga ν Λ : Int) : K) ≤ (scale : K) * (-R.log2 mass) := by
  have hs := scale_pos (K := K)
  have hm := hG.mass_pos
  have hρ0 : 0 ≤ -R.log2 mass := by
    have := R.log2_mono _ _ hm (hG.mass_le_one hW)
    rw [R.log2_one] at this; grind
  refine ⟨hρ0, ?_⟩
  have hnn := OrderedRing.mul_nonneg (Preorder.le_of_lt hs) hρ0
  unfold rhoLo
  rcases Nat.eq_zero_or_pos (Λ * w.sum ^ ga) with hz | hA
  · rw [hz, log2Lo_zero]
    have : ((((0 : Nat) : Int) - (log2Hi (2 ^ ν * (Λ * Λ) + (Guess.sq w).sum ^ ga) : Int) : Int) : K) ≤ 0 :=
      OrderedRing.nonpos_intCast_of_nonpos _ (by omega)
    grind
  · have ht := hG.tradeoff hW hM hga Λ
    have hNK : (N : K) ≤ ((2 ^ ν : Nat) : K) := OrderedRing.natCast_le_natCast_of_le _ _ hN
    have hΛΛ : (0 : K) ≤ (Λ : K) * (Λ : K) :=
      OrderedRing.mul_nonneg OrderedRing.natCast_nonneg OrderedRing.natCast_nonneg
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hNK hΛΛ
    have hAK : ((Λ * w.sum ^ ga : Nat) : K) = (Λ : K) * ((w.sum : Nat) : K) ^ ga := by
      rw [Semiring.natCast_mul, Semiring.natCast_pow]
    have hBK : ((2 ^ ν * (Λ * Λ) + (Guess.sq w).sum ^ ga : Nat) : K)
        = ((2 ^ ν : Nat) : K) * ((Λ : K) * (Λ : K)) + (((Guess.sq w).sum : Nat) : K) ^ ga := by
      rw [Semiring.natCast_add, Semiring.natCast_mul, Semiring.natCast_mul,
        Semiring.natCast_pow (Guess.sq w).sum]
    have hApos : (0 : K) < ((Λ * w.sum ^ ga : Nat) : K) := natCast_pos' hA
    have hle : mass * ((Λ * w.sum ^ ga : Nat) : K) ≤ ((2 ^ ν * (Λ * Λ) + (Guess.sq w).sum ^ ga : Nat) : K) := by
      rw [hAK, hBK]; grind
    have hpos : 0 < mass * ((Λ * w.sum ^ ga : Nat) : K) := OrderedRing.mul_pos hm hApos
    have hB : 0 < 2 ^ ν * (Λ * Λ) + (Guess.sq w).sum ^ ga := by
      rcases Nat.eq_zero_or_pos (2 ^ ν * (Λ * Λ) + (Guess.sq w).sum ^ ga) with h0 | h0
      · rw [h0] at hle
        have : ((0 : Nat) : K) = 0 := by grind
        grind
      · exact h0
    have hlog := R.log2_mono _ _ hpos hle
    rw [R.log2_mul _ _ hm hApos] at hlog
    have eA := Iv.Encl.log2 R (K := K) hA
    have eB := Iv.Encl.log2 R (K := K) hB
    unfold Iv.Encl Iv.log2 at eA eB
    simp only [Ring.intCast_natCast] at eA eB
    simp only [Ring.intCast_sub, Ring.intCast_natCast]
    have := OrderedRing.mul_le_mul_of_nonneg_left hlog (Preorder.le_of_lt hs)
    grind

/-- **All bands of a block at one block size.** -/
theorem bandsOK_sound (R : RealLog K) {C : CostModel} {credit : Int} {c : K}
    (hc : (scale : K) * c ≤ (credit : K)) {w : List Nat} {g N : Nat} {mass : K}
    (hG : GuessList w g N mass) (hW : 0 < w.sum) (hM : (Guess.sq w).sum ≤ w.sum * w.sum) {ga : Nat}
    (hga : ga ≤ g) {Tnum Tden β : Nat} (hT : 0 < Tden) {advs : Int} {adv mx : K}
    (hadv : (advs : K) ≤ (scale : K) * (2 * adv)) (hmx0 : 0 ≤ mx)
    (hmx1 : 2 * adv - Lattice.vecBits C β ≤ mx) :
    ∀ (bands : List (Nat × Nat)) (νprev : Nat), 2 ^ νprev ≤ N →
      bandsOK C credit Tnum Tden w ga advs β νprev bands = true →
      (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β + mx + -R.log2 mass
        ∨ (Tnum : K) / (Tden : K)
            ≤ (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - c + 2 * adv + -R.log2 mass
  | [], νprev, hν, h => by
    have hνK : (νprev : K) ≤ R.log2 (N : K) := by
      have := R.log2_natCast_mono (K := K) (Nat.pow_pos (by decide)) hν
      rwa [R.log2_two_pow_nat] at this
    have hρ0 : 0 ≤ -R.log2 mass := by
      have := R.log2_mono _ _ hG.mass_pos (hG.mass_le_one hW)
      rw [R.log2_one] at this; grind
    have hz : ((0 : Int) : K) ≤ (scale : K) * (-R.log2 mass) := by
      have := OrderedRing.mul_nonneg (Preorder.le_of_lt (scale_pos (K := K))) hρ0
      grind
    exact bandOK_sound hc hT h hadv hρ0 hz hνK hmx0 hmx1
  | (ν, Λ) :: rest, νprev, hν, h => by
    simp only [bandsOK, Bool.and_eq_true] at h
    rcases Nat.le_total N (2 ^ ν) with hN | hN
    · have hνK : (νprev : K) ≤ R.log2 (N : K) := by
        have := R.log2_natCast_mono (K := K) (Nat.pow_pos (by decide)) hν
        rwa [R.log2_two_pow_nat] at this
      obtain ⟨hρ0, hρ⟩ := rhoLo_sound R hG hW hM hga (Λ := Λ) hN
      exact bandOK_sound hc hT h.1 hadv hρ0 hρ hνK hmx0 hmx1
    · exact bandsOK_sound R hc hG hW hM hga hT hadv hmx0 hmx1 rest ν hN h.2

/-- **One block.** -/
theorem blockOK_sound (R : RealLog K) {P : LweParams} (C : CostModel) {credit : Int} {c : K}
    (hc : (scale : K) * c ≤ (credit : K)) (hP : P.WF) {w : List Nat}
    {Tnum Tden βT : Nat} (hT : 0 < Tden) (hend : 2000 * Tnum ≤ C.sieveNum * βT * Tden)
    (hW : 0 < w.sum) (hM : (Guess.sq w).sum ≤ w.sum * w.sum) {nr0 β0 : Nat}
    (hpre : allFrom (fun β => decide (β0 ≤ β) || dualOK P C nr0 Tnum Tden β) 50 (βT - 50) = true)
    {b : Block}
    (h : blockOK P C credit Tnum Tden w βT nr0 β0 b = true) {g d β N : Nat} {mass : K} (hga : b.ga ≤ g)
    (hnr : b.nrmin ≤ P.n - g) (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β
          + rmax 0 (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β) - R.log2 mass
      ∨ (Tnum : K) / (Tden : K) ≤ (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - c
          + 2 * Lattice.dualAdvBits R P C (P.n - g) d β - R.log2 mass := by
  have hmx0 := le_rmax_left (0 : K) (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β)
  have hmx1 := le_rmax_right (0 : K) (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β)
  have hρ0' : 0 ≤ -R.log2 mass := by
    have := R.log2_mono _ _ hG.mass_pos (hG.mass_le_one hW)
    rw [R.log2_one] at this; grind
  simp only [blockOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlo, h⟩ := h
  rcases Nat.lt_or_ge β βT with hlt | hge
  · have hb := allFrom_spec h β hβ (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · -- below the block's range: the prefilter
      left
      have hlo' : nr0 ≤ b.nrmin ∧ b.βlo ≤ β0 := by
        rcases hlo with hlo | hlo
        · omega
        · exact hlo
      have hp := allFrom_spec hpre β hβ (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
      have hp' : dualOK P C nr0 Tnum Tden β = true := by
        rcases hp with hp | hp
        · omega
        · exact hp
      have := dualOK_sound R C hP (Nat.le_trans hlo'.1 hnr) (by omega) hT hp' hd
      grind
    · have hadv := advLo_sound R C hP hnr (β := β) (by omega) hd
      have := bandsOK_sound R hc hG hW hM hga hT hadv hmx0 hmx1 b.bands 0 (hG.N_pos hW) hb
      rcases this with h1 | h1
      · left; grind
      · right; grind
  · left
    have h1 : (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β :=
      sieve_ge_T hT (Nat.le_trans hend (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge)))
    have hρ0 : 0 ≤ -R.log2 mass := by
      have := R.log2_mono _ _ hG.mass_pos (hG.mass_le_one hW)
      rw [R.log2_one] at this; grind
    grind

theorem blocksOK_sound (R : RealLog K) {P : LweParams} (C : CostModel) {credit : Int} {c : K}
    (hc : (scale : K) * c ≤ (credit : K)) (hP : P.WF) {w : List Nat}
    {Tnum Tden βT : Nat} (hT : 0 < Tden) (hend : 2000 * Tnum ≤ C.sieveNum * βT * Tden)
    (hW : 0 < w.sum) (hM : (Guess.sq w).sum ≤ w.sum * w.sum) {nr0 β0 : Nat}
    (hpre : allFrom (fun β => decide (β0 ≤ β) || dualOK P C nr0 Tnum Tden β) 50 (βT - 50) = true)
    {g d β N : Nat} {mass : K}
    (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    ∀ (b : Block) (rest : List Block), blocksOK P C credit Tnum Tden w βT nr0 β0 (b :: rest) = true → b.ga ≤ g →
      (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β
            + rmax 0 (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β) - R.log2 mass
        ∨ (Tnum : K) / (Tden : K) ≤ (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - c
            + 2 * Lattice.dualAdvBits R P C (P.n - g) d β - R.log2 mass
  | b, [], h, hga => by
    simp only [blocksOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact blockOK_sound R C hc hP hT hend hW hM hpre h.2 hga (by omega) hd hβ hG
  | b, b' :: rest, h, hga => by
    simp only [blocksOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge g b'.ga with hlt | hge
    · exact blockOK_sound R C hc hP hT hend hW hM hpre h.1.2 hga (by omega) hd hβ hG
    · exact blocksOK_sound R C hc hP hT hend hW hM hpre hd hβ hG b' rest h.2 hge

/-- The disjunction every accepted certificate yields. -/
theorem hybridOK_sound (R : RealLog K) {P : LweParams} (C : CostModel) {credit : Int} {c : K}
    (hc : (scale : K) * c ≤ (credit : K)) (hP : P.WF) {w : List Nat}
    {Tnum Tden βT nr0 β0 : Nat} {blocks : List Block}
    (h : hybridOK P C credit Tnum Tden w βT nr0 β0 blocks = true)
    (g d β N : Nat) (mass : K) (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.sieveBits C β
          + rmax 0 (2 * Lattice.dualAdvBits R P C (P.n - g) d β - Lattice.vecBits C β) - R.log2 mass
      ∨ (Tnum : K) / (Tden : K) ≤ (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - c
          + 2 * Lattice.dualAdvBits R P C (P.n - g) d β - R.log2 mass := by
  simp only [hybridOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, hend⟩, hW⟩, hM⟩, hhead⟩, hpre⟩, hbl⟩ := h
  match blocks, hhead, hbl with
  | b :: rest, hhead, hbl =>
    have h0 : b.ga = 0 := by simpa using hhead
    exact blocksOK_sound R C hc hP hT hend hW hM hpre hd hβ hG b rest hbl (by omega)

/-- **Hybrid cost bound.** If the certificate passes `hybridOK` (with no credit), then for every number
    `g` of guessed coordinates, every lattice dimension `d ≥ 1`, every block size `β ≥ 50` and every
    candidate list (`N` distinct vectors of total probability at least `mass > 0`), the
    probability-ordered dual hybrid costs at least `Tnum / Tden` bits. -/
theorem hybrid_cost_ge (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {w : List Nat}
    {Tnum Tden βT nr0 β0 : Nat} {blocks : List Block}
    (h : hybridOK P C 0 Tnum Tden w βT nr0 β0 blocks = true)
    (g d β N : Nat) (mass : K) (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.hybridCost R P C g d β N mass := by
  apply hybridCost_ge
  have hc : (scale : K) * (0 : K) ≤ ((0 : Int) : K) := by grind
  have := hybridOK_sound R C hc hP h g d β N mass hd hβ hG
  rcases this with h1 | h1
  · left; exact h1
  · right; grind

/-- **Hybrid cost bound with an orbit credit.** The same for `hybridCostAut` with `|Aut| = aut ≥ 1`,
    from a certificate checked with `credit = log2Hi aut`. -/
theorem hybrid_cost_aut_ge (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {w : List Nat}
    {aut Tnum Tden βT nr0 β0 : Nat} {blocks : List Block} (haut : 0 < aut)
    (h : hybridOK P C (log2Hi aut) Tnum Tden w βT nr0 β0 blocks = true)
    (g d β N : Nat) (mass : K) (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.hybridCostAut R P C aut g d β N mass := by
  apply hybridCostAut_ge
  have hc : (scale : K) * R.log2 (aut : K) ≤ (((log2Hi aut : Nat) : Int) : K) := by
    rw [Ring.intCast_natCast]; exact R.log2_upper haut (log2Hi_spec aut)
  exact hybridOK_sound R C hc hP h g d β N mass hd hβ hG

end Field

end Hfhss.ConcreteSecurity
