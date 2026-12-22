import Dsig.Spine.LinearOpening
import Dsig.Spine.Tiling
import Dsig.Spine.Circuit
import Dsig.Spine.Wiring
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.DeployedSpineSound` — coprocessors with their own coins, through the tiled claim batch and the opening

The slab's verifier runs each coprocessor on coins of its own, collects the point claims the
coprocessors return on the logical tables they read, turns each into a linear claim on the
committed table through the layout's tiling (`Dsig.Spine.Tiling.tiled_claim_iff`), reduces those
with the claim batch (`Dsig.Spine.ClaimBatch`, powers of one `η`) to one point claim, and opens
that with `BinPcs` (`Dsig.Spine.Batch.binPcs_opening_sound`).

**Coprocessors with coins.** `CoinCop` is a coprocessor as its receiver runs it: a list of coin
values, an acceptance check, the claims it returns at each coin (tagged with the logical segment
they are about), and the relation it is for, a predicate on the logical tables. Its soundness
(`CoinCop.Sound num den`) is a statement about coins, not an implication: on logical tables where
the relation fails, the coins on which the receiver accepts *and* every claim it returns is true
are at most `num / den` of them. This replaces the deterministic hypothesis `contract` of
`spine_sound` / `spine_binPcs_sound` (claims true ⇒ relation), which no sum-check can give.

* `CoinCop.pair`, `CoinCop.pair_sound`: two coprocessors on independent coins; errors add.
* `wiringCop`, `wiringCop_sound`: the wiring coprocessor (`Dsig.Spine.Wiring`): the zero-test
  coins `r` and the degree-2 sum-check coins `ρ`, one claim on the table at `ρ`; error
  `(b + 2k) / |S|` from `wiring_zero_test` and `wiring_sumcheck_sound`.
* `gateCop`, `gateCop_sound`: the gate-row coprocessor of `crates/dsig-spine/src/circuit.rs`:
  zero-check coins `τ`, then the degree-4 sum-check of `Σ_r eq(τ, r) live(r) (o + c0 + c1x x +
  c1y y + c2 x y)` whose round polynomials are the honest ones of
  `Dsig.Piop.Twist.TwistMultilinear`, three claims (`o`, `x`, `y` at `ρ`); error `5n / |S|` from
  `batched_zero_count` and `circuit_sumcheck_deg4_sound`.
* `circuitCop_rowSat`: on bit columns, the relations of `gateCop` and of a `wiringCop` carrying
  the operand copies and the input pins give `RowSat` (`circuit_contract_on_table`).
* **`deployed_tiled_claimBatch_binPcs_sound`**: any sound `CoinCop` whose relation fails on the
  tiled view of every table in the committed word's list, then the tiled claim batch, then the
  `BinPcs` opening, over the product coin space `(copCoins, ((η, ρ), openingCoins))`.
  `deployed_circuit_binPcs_sound` is its instance at `circuitCop`: the hypothesis is that no listed
  table's bits satisfy the circuit, and the coprocessor's soundness is proved, not assumed.
* Section 5: the hypotheses of `circuitCop_sound` and `circuitCop_rowSat` on a three-gate circuit
  over `GF(2)`, with the relation holding on the honest table and failing on a forged one.

`Dsig.Compiler.SlabPiopSound.slab_unsat_binPcs_bound` is the slab's four coprocessors against
`binPcs_opening_sound` (their contracts still in the deterministic form). What is not here: the
Fiat-Shamir step, and that the Rust receivers are these models.
-/

namespace Dsig.Spine.DeployedSpineSound

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.LinearBatch
open Dsig.Spine.Tiling Dsig.Spine.LinearOpening
open Dsig.BinField Dsig.Crypto.RingSwitchSubfield Dsig.ConcreteSecurity
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing
open Dsig.Spine.Circuit (GateRow noRow b2r rhsR rowDefect)

set_option autoImplicit false

/-! ## 1. Coprocessors with coins -/

section Coins

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- A point claim on logical segment `s`. -/
abbrev SegClaim (R : Type) := Nat × Claim R

/-- Every claim of the list is true of the logical tables `V`. -/
def segTrue (V : Nat → List Bool → R) (cs : List (SegClaim R)) : Bool :=
  cs.all fun sc => decide (mle sc.2.1 (V sc.1) = sc.2.2)

theorem segTrue_append (V : Nat → List Bool → R) (a b : List (SegClaim R)) :
    segTrue V (a ++ b) = (segTrue V a && segTrue V b) := by
  simp [segTrue, List.all_append]

/-- A coprocessor as its receiver runs it: coins, acceptance, the claims returned at each coin,
and the relation it is for, a predicate on the logical tables. -/
structure CoinCop (R U : Type) where
  coins : List U
  accepts : U → Bool
  claims : U → List (SegClaim R)
  relation : (Nat → List Bool → R) → Prop

/-- **Soundness of a coprocessor, over its coins.** Wherever the relation fails, the coins on
which the receiver accepts and every claim it returns is true are at most `num / den` of them. -/
def CoinCop.Sound {U : Type} (c : CoinCop R U) (num den : Nat) : Prop :=
  ∀ V, ¬ c.relation V →
    (c.coins.filter fun u => c.accepts u && segTrue V (c.claims u)).length * den ≤ num * c.coins.length

/-- Two coprocessors on independent coins: both accept, both claim lists, both relations. -/
def CoinCop.pair {U₁ U₂ : Type} (c₁ : CoinCop R U₁) (c₂ : CoinCop R U₂) : CoinCop R (U₁ × U₂) where
  coins := coinPairs c₁.coins c₂.coins
  accepts u := c₁.accepts u.1 && c₂.accepts u.2
  claims u := c₁.claims u.1 ++ c₂.claims u.2
  relation V := c₁.relation V ∧ c₂.relation V

/-- **Errors add.** -/
theorem CoinCop.pair_sound {U₁ U₂ : Type} (c₁ : CoinCop R U₁) (c₂ : CoinCop R U₂) (n₁ n₂ d : Nat)
    (h₁ : c₁.Sound n₁ d) (h₂ : c₂.Sound n₂ d) : (c₁.pair c₂).Sound (n₁ + n₂) d := by
  intro V hV
  have hlen : (c₁.pair c₂).coins.length = c₁.coins.length * c₂.coins.length := length_coinPairs _ _
  rw [hlen]
  by_cases hr₁ : c₁.relation V
  · have hr₂ : ¬ c₂.relation V := fun h => hV ⟨hr₁, h⟩
    have h := two_stage_weighted_le c₁.coins c₂.coins (fun _ => false)
      (fun u => (c₁.pair c₂).accepts u && segTrue V ((c₁.pair c₂).claims u)) 0 n₂ d
      (by simp) (fun a _ _ => by
        refine Nat.le_trans (Nat.mul_le_mul_right d (length_filter_mono c₂.coins _
          (fun b => c₂.accepts b && segTrue V (c₂.claims b)) fun b _ hb => ?_)) (h₂ V hr₂)
        simp only [CoinCop.pair, segTrue_append, Bool.and_eq_true] at hb
        simp [hb.1.2, hb.2.2])
    refine Nat.le_trans h ?_
    rw [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_comm c₁.coins.length n₂, Nat.mul_assoc]
    exact Nat.le_add_left _ _
  · have h := two_stage_weighted_le c₁.coins c₂.coins
      (fun a => c₁.accepts a && segTrue V (c₁.claims a))
      (fun u => (c₁.pair c₂).accepts u && segTrue V ((c₁.pair c₂).claims u))
      (c₁.coins.filter fun a => c₁.accepts a && segTrue V (c₁.claims a)).length 0 d
      (Nat.le_refl _) (fun a _ hbad => by
        have hnil : (c₂.coins.filter fun b =>
            (c₁.pair c₂).accepts (a, b) && segTrue V ((c₁.pair c₂).claims (a, b))) = [] :=
          List.filter_eq_nil_iff.mpr fun b _ hb => by
            simp only [CoinCop.pair, segTrue_append, Bool.and_eq_true] at hb
            simp [hb.1.1, hb.2.1] at hbad
        rw [hnil]; simp)
    refine Nat.le_trans h ?_
    rw [Nat.mul_zero, Nat.add_zero]
    have h1 := h₁ V hr₁
    calc (c₁.coins.filter fun a => c₁.accepts a && segTrue V (c₁.claims a)).length * d * c₂.coins.length
        ≤ n₁ * c₁.coins.length * c₂.coins.length := Nat.mul_le_mul_right _ h1
      _ ≤ (n₁ + n₂) * (c₁.coins.length * c₂.coins.length) := by
        rw [Nat.mul_assoc, Nat.add_mul]; exact Nat.le_add_right _ _

/-! ## 2. The wiring coprocessor -/

/-- Logical segment `f` read as a table of `k`-bit little-endian indices. -/
def segTab (k : Nat) (f : List Bool → R) : Nat → R := fun y => f (lsbBits k y)

omit [DecidableEq R] in
/-- The claim on a segment is the claim on its table (`mle_eq_twist`). -/
theorem mle_segTab (k : Nat) (f : List Bool → R) (ρ : List R) (hρ : ρ.length = k) :
    mle ρ f = Twist.mle (segTab k f) ρ := by
  rw [mle_eq_twist, hρ]; rfl

/-- **The wiring coprocessor** (`crates/dsig-slab/src/wiring.rs`, one block). Coins: the
zero-test point `r` (`b` coordinates, `cs.length ≤ 2^b`) and the sum-check challenges `ρ` (`k`).
The receiver runs the degree-2 sum-check of `Σ_x W_r(x) m(x) = target(r)` against the strategy
`P r` and checks its last claim against `W~_r(ρ) · e r ρ`, `e r ρ` the value the prover gives for
`m~(ρ)`; that value is its one claim, on segment `s`. Relation: every constraint holds on the
segment's table. -/
def wiringCop (S : List R) (b k s : Nat) (cs : List (Wiring.Constraint R))
    (P : List R → List R → UniPoly R) (e : List R → List R → R) : CoinCop R (List R × List R) where
  coins := coinPairs (tuples S b) (tuples S k)
  accepts u := decide (scRun (P u.1) (fun _ => 2) [] (Wiring.wiringTarget cs u.1) u.2 =
    some (mul (Twist.mle (Wiring.wiringWeight cs u.1) u.2) (e u.1 u.2)))
  claims u := [(s, (u.2, e u.1 u.2))]
  relation V := ∀ c ∈ cs, c.Holds (segTab k (V s))

/-- **The wiring coprocessor is sound**, with error `(b + 2k) / |S|`: `wiring_zero_test` for `r`,
then `wiring_sumcheck_sound` at every `r` where the defects' extension is nonzero. -/
theorem wiringCop_sound (S : List R) (hS : S.Nodup) (b k s : Nat) (cs : List (Wiring.Constraint R))
    (P : List R → List R → UniPoly R) (e : List R → List R → R)
    (hlen : cs.length ≤ 2 ^ b) (hb : ∀ c ∈ cs, c.InBounds (2 ^ k)) :
    (wiringCop S b k s cs P e).Sound (b + 2 * k) S.length := by
  intro V hV
  have hbad : ∃ c ∈ cs, ¬ c.Holds (segTab k (V s)) :=
    Classical.byContradiction fun h => hV fun c hc =>
      Classical.byContradiction fun hn => h ⟨c, hc, hn⟩
  let m := segTab k (V s)
  let bad₁ : List R → Bool := fun r => decide (Twist.mle (Wiring.defects m cs) r = zero)
  have hz := Wiring.wiring_zero_test S hS m cs b hlen hbad
  have h := two_stage_weighted_le (tuples S b) (tuples S k) bad₁
    (fun u => (wiringCop S b k s cs P e).accepts u &&
      segTrue V ((wiringCop S b k s cs P e).claims u))
    ((tuples S b).filter bad₁).length (2 * k) S.length (Nat.le_refl _) (fun r hr hgood => by
      have hrl := mem_tuples_length S b r hr
      have hnz : Twist.mle (Wiring.defects m cs) r ≠ zero := by
        simpa [bad₁] using hgood
      have hsc := Wiring.wiring_sumcheck_sound S hS m cs r k (by rw [hrl]; exact hlen) hb hnz (P r)
      rw [length_tuples_eq]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono (tuples S k) _ _
        fun ρ hρ hacc => ?_)) hsc
      have hρl := mem_tuples_length S k ρ hρ
      simp only [wiringCop, segTrue, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨hrun, htrue⟩ := hacc
      apply decide_eq_true
      rw [hrun, ← htrue, mle_segTab k (V s) ρ hρl])
  have hcoins : (wiringCop S b k s cs P e).coins.length = S.length ^ b * S.length ^ k := by
    show (coinPairs (tuples S b) (tuples S k)).length = _
    rw [length_coinPairs, length_tuples_eq, length_tuples_eq]
  rw [hcoins]
  refine Nat.le_trans h ?_
  rw [length_tuples_eq, length_tuples_eq]
  calc (((tuples S b).filter bad₁).length * S.length + S.length ^ b * (2 * k)) * S.length ^ k
      ≤ (b * S.length ^ b + S.length ^ b * (2 * k)) * S.length ^ k :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hz _)
    _ = (b + 2 * k) * (S.length ^ b * S.length ^ k) := by
        rw [Nat.add_mul, Nat.add_mul]
        ac_rfl

/-! ## 3. The gate-row coprocessor -/


/-- A selector column of the gate rows: `f` of row `r`, the empty row past the table. -/
def selTab (rs : List GateRow) (f : GateRow → R) : Nat → R := fun r => f (rs.getD r noRow)

/-- The five selector columns: `live`, `live·c0`, `live·c1x`, `live·c1y`, `live·c2`. -/
def qO (rs : List GateRow) : Nat → R := selTab rs fun g => b2r g.live
def q0 (rs : List GateRow) : Nat → R := selTab rs fun g => mul (b2r g.live) (b2r g.c0)
def qX (rs : List GateRow) : Nat → R := selTab rs fun g => mul (b2r g.live) (b2r g.c1x)
def qY (rs : List GateRow) : Nat → R := selTab rs fun g => mul (b2r g.live) (b2r g.c1y)
def qXY (rs : List GateRow) : Nat → R := selTab rs fun g => mul (b2r g.live) (b2r g.c2)

/-- The row defect on field-valued columns: `live · (o + c0 + c1x x + c1y y + c2 x y)`. On bit
columns it is `Circuit.rowDefect` (`fieldDefect_b2r`). -/
def fieldDefect (rs : List GateRow) (O X Y : Nat → R) (r : Nat) : R :=
  mul (b2r (rs.getD r noRow).live) (add (O r) (rhsR (rs.getD r noRow) (X r) (Y r)))

omit [DecidableEq R] in
theorem fieldDefect_b2r (rs : List GateRow) (o x y : Nat → Bool) (r : Nat) :
    fieldDefect rs (fun i => (b2r (o i) : R)) (fun i => b2r (x i)) (fun i => b2r (y i)) r =
      rowDefect rs o x y r := rfl

/-- The summand of the gate sum-check at the zero-check point `τ`, as products of tables: every
term has at most four factors (`crates/dsig-spine/src/circuit.rs`, `DEGREE = 4`). -/
def gateTerms (rs : List GateRow) (τ : List R) (O X Y : Nat → R) : List (Term R) :=
  [(one, [Factor.full (eqTab τ), Factor.full (qO rs), Factor.full O]),
   (one, [Factor.full (eqTab τ), Factor.full (q0 rs)]),
   (one, [Factor.full (eqTab τ), Factor.full (qX rs), Factor.full X]),
   (one, [Factor.full (eqTab τ), Factor.full (qY rs), Factor.full Y]),
   (one, [Factor.full (eqTab τ), Factor.full (qXY rs), Factor.full X, Factor.full Y])]

omit [DecidableEq R] in
theorem evalTerms_gateTerms (rs : List GateRow) (τ : List R) (O X Y : Nat → R) (r : Nat) :
    evalTerms (gateTerms rs τ O X Y) r = mul (eqTab τ r) (fieldDefect rs O X Y r) := by
  simp only [evalTerms, gateTerms, prodAt, Factor.full, fieldDefect, qO, q0, qX, qY, qXY, selTab,
    rhsR]
  field_alg

omit [DecidableEq R] in
theorem gateTerms_valid (rs : List GateRow) (τ : List R) (O X Y : Nat → R) :
    TermsValid (gateTerms rs τ O X Y) := by
  intro t ht f hf
  simp only [gateTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem gateTerms_deg (rs : List GateRow) (τ : List R) (O X Y : Nat → R) :
    ∀ t ∈ gateTerms rs τ O X Y, ∀ i, termDeg t i ≤ 4 := by
  intro t ht i
  simp only [gateTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [termDeg, Factor.full]

/-- What the receiver compares the last round with: the summand at `ρ` with the prover's values
`vo, vx, vy` for `o~(ρ), x~(ρ), y~(ρ)`, `eq(τ, ρ)` and the selectors' extensions computed. -/
def gateFinal (rs : List GateRow) (τ ρ : List R) (vo vx vy : R) : R :=
  mul (Twist.mle (eqTab τ) ρ)
    (add (add (add (add (mul (Twist.mle (qO rs) ρ) vo) (Twist.mle (q0 rs) ρ))
      (mul (Twist.mle (qX rs) ρ) vx)) (mul (Twist.mle (qY rs) ρ) vy))
      (mul (Twist.mle (qXY rs) ρ) (mul vx vy)))

omit [DecidableEq R] in
theorem evalMle_gateTerms (rs : List GateRow) (τ ρ : List R) (O X Y : Nat → R) :
    evalMle (gateTerms rs τ O X Y) ρ =
      gateFinal rs τ ρ (Twist.mle O ρ) (Twist.mle X ρ) (Twist.mle Y ρ) := by
  simp only [evalMle, gateTerms, prodMle, Factor.full, gateFinal]
  field_alg

/-- **The gate-row coprocessor** (`crates/dsig-spine/src/circuit.rs`). Coins: the zero-check point
`τ` and the sum-check challenges `ρ` (`n` coordinates each, `rs.length ≤ 2^n`). The receiver runs
the degree-4 sum-check of `Σ_r eq(τ, r) · defect(r) = 0` against `P τ` and checks its last claim
against `gateFinal` at the prover's values `eo, ex, ey`; those are its three claims, on the
segments `sO, sX, sY` that hold the output and operand columns. Relation: every row's defect is
zero on those columns. -/
def gateCop (S : List R) (n sO sX sY : Nat) (rs : List GateRow)
    (P : List R → List R → UniPoly R) (eo ex ey : List R → List R → R) :
    CoinCop R (List R × List R) where
  coins := coinPairs (tuples S n) (tuples S n)
  accepts u := decide (scRun (P u.1) (fun _ => 4) [] zero u.2 =
    some (gateFinal rs u.1 u.2 (eo u.1 u.2) (ex u.1 u.2) (ey u.1 u.2)))
  claims u := [(sO, (u.2, eo u.1 u.2)), (sX, (u.2, ex u.1 u.2)), (sY, (u.2, ey u.1 u.2))]
  relation V := ∀ r, r < rs.length →
    fieldDefect rs (segTab n (V sO)) (segTab n (V sX)) (segTab n (V sY)) r = zero

/-- **The gate-row coprocessor is sound**, with error `5n / |S|`: at most `n / |S|` of the points
`τ` hide a nonzero defect (`batched_zero_count`), and at every other `τ` the degree-4 sum-check,
with its honest round polynomials, lets a false sum through on at most `4n / |S|` of the
challenges (`circuit_sumcheck_deg4_sound`). -/
theorem gateCop_sound (S : List R) (hS : S.Nodup) (n sO sX sY : Nat) (rs : List GateRow)
    (P : List R → List R → UniPoly R) (eo ex ey : List R → List R → R)
    (hrs : rs.length ≤ 2 ^ n) :
    (gateCop S n sO sX sY rs P eo ex ey).Sound (5 * n) S.length := by
  intro V hV
  let O := segTab n (V sO)
  let X := segTab n (V sX)
  let Y := segTab n (V sY)
  let D := fieldDefect rs O X Y
  have hbad : ∃ r, r < rs.length ∧ D r ≠ zero :=
    Classical.byContradiction fun h => hV fun r hr =>
      Classical.byContradiction fun hn => h ⟨r, hr, hn⟩
  let bad₁ : List R → Bool := fun τ => decide (Twist.mle D τ = zero)
  have hz : ((tuples S n).filter bad₁).length * S.length ≤ n * S.length ^ n := by
    obtain ⟨r, hr, hD⟩ := hbad
    have hex : ∃ v, v ∈ ([D] : List (Nat → R)) ∧ ∃ i, i < 2 ^ n ∧ v i ≠ zero :=
      ⟨D, List.mem_singleton.mpr rfl, r, Nat.lt_of_lt_of_le hr hrs, hD⟩
    have h := batched_zero_count S hS D [] n hex
    have hcongr : (tuples S n).filter bad₁ =
        (tuples S (n + ([] : List (Nat → R)).length)).filter (fun rs' => decide
          (linComb (Twist.mle D (rs'.take n))
            (([] : List (Nat → R)).map (fun v => Twist.mle v (rs'.take n))) (rs'.drop n) = zero)) := by
      show ((tuples S n).filter _) = (tuples S n).filter _
      apply List.filter_congr
      intro τ hτ
      rw [List.take_of_length_le (Nat.le_of_eq (mem_tuples_length S n τ hτ))]
      rfl
    rw [hcongr]
    exact h
  have h := two_stage_weighted_le (tuples S n) (tuples S n) bad₁
    (fun u => (gateCop S n sO sX sY rs P eo ex ey).accepts u &&
      segTrue V ((gateCop S n sO sX sY rs P eo ex ey).claims u))
    ((tuples S n).filter bad₁).length (4 * n) S.length (Nat.le_refl _) (fun τ hτ hgood => by
      have hτl := mem_tuples_length S n τ hτ
      have hnz : Twist.mle D τ ≠ zero := by simpa [bad₁] using hgood
      let ts := gateTerms rs τ O X Y
      have hvalid := gateTerms_valid rs τ O X Y
      have hsum0 : cubeSum ts n = Twist.mle D τ := by
        unfold cubeSum
        rw [← sum_eq_mul_eq_mle τ D, hτl]
        exact sumTo_congr _ fun r _ => evalTerms_gateTerms rs τ O X Y r
      have hsc := Circuit.circuit_sumcheck_deg4_sound S hS n
        (fun pref => cubeSum (foldTermsAll ts pref) (n - pref.length))
        (fun pref => roundPoly (foldTermsAll ts pref) (n - pref.length - 1))
        (fun pref r hlen => by
          show (roundPoly (foldTermsAll ts pref) (n - pref.length - 1)).eval r
            = cubeSum (foldTermsAll ts (pref ++ [r])) (n - (pref ++ [r]).length)
          rw [roundPoly_eval (foldTermsAll_valid pref hvalid), foldTermsAll_snoc]
          congr 1
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)
        (fun pref _ => roundPoly_length _ _ _ (fun t ht => by
          have := foldTermsAll_deg (D := fun _ => 4) pref (s := 0)
            (fun t ht i => gateTerms_deg rs τ O X Y t ht i) t ht 0
          simpa only [Nat.zero_add, Nat.add_zero] using this))
        (fun pref hlen => by
          obtain ⟨m, hm⟩ : ∃ m, n - pref.length = m + 1 := ⟨n - pref.length - 1, by omega⟩
          have e : ∀ r : R, n - (pref ++ [r]).length = m := fun r => by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          show cubeSum (foldTermsAll ts pref) (n - pref.length)
            = add (cubeSum (foldTermsAll ts (pref ++ [zero])) (n - (pref ++ [zero]).length))
                (cubeSum (foldTermsAll ts (pref ++ [one])) (n - (pref ++ [one]).length))
          rw [hm, e, e, cubeSum_succ, foldTermsAll_snoc, foldTermsAll_snoc])
        (P τ) (by
          show zero ≠ cubeSum (foldTermsAll ts []) (n - 0)
          rw [Nat.sub_zero]
          exact fun h0 => hnz (hsum0 ▸ h0.symm))
      rw [length_tuples_eq]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono (tuples S n) _ _
        fun ρ hρ hacc => ?_)) hsc
      have hρl := mem_tuples_length S n ρ hρ
      simp only [gateCop, segTrue, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨hrun, hO, hX, hY⟩ := hacc
      apply decide_eq_true
      rw [hrun, ← hO, ← hX, ← hY, mle_segTab n (V sO) ρ hρl, mle_segTab n (V sX) ρ hρl,
        mle_segTab n (V sY) ρ hρl, ← evalMle_gateTerms, hρl, Nat.sub_self]
      show _ = some (add zero (evalTerms (foldTermsAll ts ρ) 0))
      rw [evalTerms_foldTermsAll, LawfulCommRing.zero_add])
  have hcoins : (gateCop S n sO sX sY rs P eo ex ey).coins.length = S.length ^ n * S.length ^ n := by
    show (coinPairs (tuples S n) (tuples S n)).length = _
    rw [length_coinPairs, length_tuples_eq]
  rw [hcoins]
  refine Nat.le_trans h ?_
  rw [length_tuples_eq]
  calc (((tuples S n).filter bad₁).length * S.length + S.length ^ n * (4 * n)) * S.length ^ n
      ≤ (n * S.length ^ n + S.length ^ n * (4 * n)) * S.length ^ n :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hz _)
    _ = (5 * n) * (S.length ^ n * S.length ^ n) := by
        rw [Nat.mul_comm (S.length ^ n) (4 * n), ← Nat.add_mul, ← Nat.mul_assoc]
        congr 2
        omega

/-! ## 4. The circuit coprocessor: gate rows and wiring, and `RowSat` -/

/-- The input pins of the gate rows as `fixed` constraints on the output column. -/
def pinConstraints (rs : List GateRow) (posO : Nat → Nat) (pin : Nat → Bool) :
    List (Wiring.Constraint R) :=
  (List.range rs.length).flatMap fun r =>
    if (rs.getD r noRow).live then [] else [.fixed (posO r) (b2r (pin r))]

/-- The constraints the circuit hands the wiring: every operand copy and every input pin. -/
def circuitWiring (rs : List GateRow) (posO posX posY : Nat → Nat) (pin : Nat → Bool) :
    List (Wiring.Constraint R) :=
  Circuit.copyConstraints rs posO posX posY ++ pinConstraints rs posO pin

/-- **The circuit coprocessor**: the gate rows on coins `(τ, ρ)` (segments `sO, sX, sY` of `n`
variables) and the wiring of their operand copies and input pins on coins `(r, ρ')` (segment
`sW`, the bit table on `k` variables, `r` on `b`). -/
def circuitCop (S : List R) (n sO sX sY b k sW : Nat) (rs : List GateRow)
    (posO posX posY : Nat → Nat) (pin : Nat → Bool)
    (Pg : List R → List R → UniPoly R) (eo ex ey : List R → List R → R)
    (Pw : List R → List R → UniPoly R) (ew : List R → List R → R) :
    CoinCop R ((List R × List R) × (List R × List R)) :=
  (gateCop S n sO sX sY rs Pg eo ex ey).pair (wiringCop S b k sW (circuitWiring rs posO posX posY pin) Pw ew)

/-- **The circuit coprocessor is sound**, error `(5n + b + 2k) / |S|`. -/
theorem circuitCop_sound (S : List R) (hS : S.Nodup) (n sO sX sY b k sW : Nat) (rs : List GateRow)
    (posO posX posY : Nat → Nat) (pin : Nat → Bool)
    (Pg : List R → List R → UniPoly R) (eo ex ey : List R → List R → R)
    (Pw : List R → List R → UniPoly R) (ew : List R → List R → R)
    (hrs : rs.length ≤ 2 ^ n)
    (hlen : (circuitWiring rs posO posX posY pin : List (Wiring.Constraint R)).length ≤ 2 ^ b)
    (hb : ∀ c ∈ (circuitWiring rs posO posX posY pin : List (Wiring.Constraint R)), c.InBounds (2 ^ k)) :
    (circuitCop S n sO sX sY b k sW rs posO posX posY pin Pg eo ex ey Pw ew).Sound
      (5 * n + (b + 2 * k)) S.length :=
  CoinCop.pair_sound _ _ _ _ _ (gateCop_sound S hS n sO sX sY rs Pg eo ex ey hrs)
    (wiringCop_sound S hS b k sW _ Pw ew hlen hb)

/-- **The circuit coprocessor's relation is `RowSat`** (`circuit_contract_on_table`). When the
segments the gate rows read are the bit table's output and operand columns (`hO`, `hX`, `hY`)
and the wiring's segment is the bit table (`hW`, on the positions the constraints name), the
relation of `circuitCop` gives `RowSat` of the bit table's columns with the inputs pinned. -/
theorem circuitCop_rowSat (hchar2 : (add one one : R) = zero) (hne : (one : R) ≠ zero)
    (S : List R) (n sO sX sY b k sW : Nat) (rs : List GateRow)
    (posO posX posY : Nat → Nat) (pin : Nat → Bool)
    (Pg : List R → List R → UniPoly R) (eo ex ey : List R → List R → R)
    (Pw : List R → List R → UniPoly R) (ew : List R → List R → R)
    (m : Nat → Bool) (V : Nat → List Bool → R)
    (hO : ∀ r, r < rs.length → segTab n (V sO) r = b2r (m (posO r)))
    (hX : ∀ r, r < rs.length → segTab n (V sX) r = b2r (m (posX r)))
    (hY : ∀ r, r < rs.length → segTab n (V sY) r = b2r (m (posY r)))
    (hW : ∀ q, q < 2 ^ k → segTab k (V sW) q = b2r (m q))
    (hb : ∀ c ∈ (circuitWiring rs posO posX posY pin : List (Wiring.Constraint R)), c.InBounds (2 ^ k))
    (hrel : (circuitCop S n sO sX sY b k sW rs posO posX posY pin Pg eo ex ey Pw ew).relation V) :
    Circuit.RowSat rs pin (m ∘ posO) (m ∘ posX) (m ∘ posY) := by
  obtain ⟨hg, hw⟩ := hrel
  have b2r_inj : ∀ a c : Bool, (b2r a : R) = b2r c → a = c := by
    intro a c h
    cases a <;> cases c
    · rfl
    · simp [b2r] at h; exact absurd h.symm hne
    · simp [b2r] at h; exact absurd h hne
    · rfl
  have transfer : ∀ c ∈ (circuitWiring rs posO posX posY pin : List (Wiring.Constraint R)),
      c.Holds (segTab k (V sW)) → c.Holds (fun q => (b2r (m q) : R)) := by
    intro c hc hh
    have hib := hb c hc
    cases c with
    | equal p q =>
      simp only [Wiring.Constraint.Holds, Wiring.Constraint.InBounds] at hh hib ⊢
      rw [← hW p hib.1, ← hW q hib.2]; exact hh
    | fixed p v =>
      simp only [Wiring.Constraint.Holds, Wiring.Constraint.InBounds] at hh hib ⊢
      rw [← hW p hib]; exact hh
  apply Circuit.circuit_contract_on_table hchar2 hne rs m posO posX posY pin
  · intro r hr
    have h := hg r hr
    simp only [fieldDefect, hO r hr, hX r hr, hY r hr] at h
    exact h
  · intro c hc
    exact transfer c (List.mem_append_left _ hc) (hw c (List.mem_append_left _ hc))
  · intro r hr hl
    have hget : rs.getD r noRow = rs[r] := by simp [List.getD_eq_getElem?_getD, hr]
    have hmem : (Wiring.Constraint.fixed (posO r) (b2r (pin r)) : Wiring.Constraint R) ∈
        pinConstraints rs posO pin :=
      List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, by rw [hget, hl]; simp⟩
    have h := transfer _ (List.mem_append_right _ hmem) (hw _ (List.mem_append_right _ hmem))
    exact b2r_inj _ _ h

end Coins

/-! ## 2. The tiled claim batch and the opening -/

section Deployed

local notation "E" => BinExt320

/-- The logical segments of a committed word: segment `s` is the tiled view of the pieces
`segs s` on the committed bit table. -/
def tiledViews (segs : Nat → List (Piece × List Bool)) (t : Nat → GF2_64) : Nat → List Bool → E :=
  fun s => tiledView (segs s) (committedBitTable t)

/-- The linear claims on the committed table that the tiling makes of segment claims. -/
def tiledLins (segs : Nat → List (Piece × List Bool)) (cs : List (SegClaim E)) : List (LinClaim E) :=
  cs.map fun sc => (tiledTerms (segs sc.1) sc.2.1, sc.2.2)

theorem length_tiledLins (segs : Nat → List (Piece × List Bool)) (cs : List (SegClaim E)) :
    (tiledLins segs cs).length = cs.length := List.length_map _

/-- The claim batch over product weights and powers of `η` is the linear batch of their
`ofLin` forms (the identity inside `claim_batch_sound_of_linear`). -/
theorem accepts_ofLin {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (claims : List (LinClaim R))
    (P : R → List R → UniPoly R) (e : R → List R → R) (η : R) (ρ : List R) :
    accepts pw ((claims.map ofLin).map Prod.fst) P e
        (fun g ρ => comb (pw g) ((claims.map ofLin).map fun c => c.2 ρ)) η ρ =
      batchAccepts claims P e η ρ := by
  unfold accepts batchAccepts
  have hv : comb (pw η) ((claims.map ofLin).map Prod.fst |>.map fun c => c.v) =
      rlc η (claims.map fun c => c.2) := by
    rw [comb_pw]; simp [List.map_map]; rfl
  have hw : comb (pw η) ((claims.map ofLin).map fun c => c.2 ρ) = weightAt η claims ρ := by
    rw [comb_pw]; simp [List.map_map, weightAt]; rfl
  simp only [hv, hw]
  rfl

/-- **A sound coprocessor, the tiled claim batch and the `BinPcs` opening.** `cop` runs on its
coins `u`; its claims on the logical segments become, through the tiling `segs`, linear claims on
the committed table (`tiledLins`), which the claim batch reduces at `(η, ρ)` to the one claim
`(ρ, e u η ρ)` that `BinPcs` opens at its coins. The committed word's list of tables is `tables`
(fixed before any coin); on the tiled view of each of them the coprocessor's relation fails.
Then the accepted triples `(u, ((η, ρ), y))` are bounded as stated: as fractions,

    `l · num/den  +  l ((K - 1) + 2n)/|S|  +  ε`,

`l` the list's length, `K` the number of claims the coprocessor returns, `n = 6 + wordVars`,
`ε = binPcsSoundnessError 320 p l 1`. Every prover strategy (the batch's `P`, `e`, the opening's)
may depend on the coprocessor's coins and on `(η, ρ)`. Hypotheses beyond the opening's own
(`hmem`, `hhonest`, `hbf`, `hnocoll`, those of `linear_binPcs_sound`): `hcop` (the coprocessor's
soundness), `hfail`, the tiling's shape (`hwf`, `hz`, `hn`) and the claim count `hK`. -/
theorem deployed_tiled_claimBatch_binPcs_sound (p : BinPcsShape) {U : Type}
    (cop : CoinCop E U) (num den : Nat) (hcop : cop.Sound num den)
    (segs : Nat → List (Piece × List Bool))
    (hwf : ∀ s, ∀ T ∈ segs s, Piece.WF T.1)
    (hz : ∀ u ∈ cop.coins, ∀ sc ∈ cop.claims u, ∀ T ∈ segs sc.1, sc.2.1.length = Piece.vars T.1)
    (hn : ∀ u ∈ cop.coins, ∀ sc ∈ cop.claims u, ∀ T ∈ segs sc.1,
      (piecePoint T.1 sc.2.1 ++ T.2.map bit).length = 6 + p.wordVars)
    (K : Nat) (hK : ∀ u ∈ cop.coins, (cop.claims u).length = K)
    (tables : List (Nat → GF2_64))
    (hfail : ∀ t ∈ tables, ¬ cop.relation (tiledViews segs t))
    (P : U → E → List E → UniPoly E) (e : U → E → List E → E)
    (laneEvals : U → E → List E → Nat → Nat → E)
    (ringP : U → E → List E → E → E → List (E × E) → UniPoly E × UniPoly E)
    (finalOf : U → E → List E → E → E → List (E × E) → List E)
    (finalEval : List E → List E → E)
    (wEval : U → E → List E → E → E → List E → E)
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (merkleCollision : Prop) (members : U → E → List E → List (BinPcsMember bin320))
    (hmem : ∀ u g ρ, (members u g ρ).map BinPcsMember.wTable = tables)
    (hhonest : ∀ u g ρ, ∀ m ∈ members u g ρ, m.Honest p [(ρ, e u g ρ)] none finalEval (wEval u g ρ))
    (hbf : ∀ u g ρ η α, CWYZ26_AffineBaseFoldSound bin320 p (baseFoldAccepts η α)
      ((members u g ρ).map BinPcsMember.trueFinal) merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let n := 6 + p.wordVars
    let X := coinPairs S (tuples S n)
    let Y := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let ε := binPcsSoundnessError 320 p tables.length 1
    let Nb := ((K - 1) * S.length + S.length * (n * 2)) * S.length ^ n
    let den' := ε.den * S.length * X.length
    let num' := tables.length * Nb * ε.den + X.length * S.length * ε.num
    let acc := (coinPairs cop.coins (coinPairs X Y)).filter fun c =>
      cop.accepts c.1 &&
        (batchAccepts (tiledLins segs (cop.claims c.1)) (P c.1) (e c.1) c.2.1.1 c.2.1.2 &&
          binPcsVerifyAt bin320 p [(c.2.1.2, e c.1 c.2.1.1 c.2.1.2)] none
            (laneEvals c.1 c.2.1.1 c.2.1.2) (ringP c.1 c.2.1.1 c.2.1.2)
            (finalOf c.1 c.2.1.1 c.2.1.2) finalEval (wEval c.1 c.2.1.1 c.2.1.2) baseFoldAccepts
            c.2.2.1.1 c.2.2.1.2 c.2.2.2.1 c.2.2.2.2)
    acc.length * (den' * den)
      ≤ (tables.length * (num * cop.coins.length) * den' + cop.coins.length * den * num') *
          (X.length * Y.length) := by
  intro S n X Y ε Nb den' num' acc
  have hS : 0 < S.length := by
    show 0 < BinExt320.elems.length
    rw [BinExt320.length_elems]; exact Nat.two_pow_pos 320
  have hXpos : 0 < X.length := by
    show 0 < (coinPairs S (tuples S n)).length
    rw [length_coinPairs, length_tuples_eq]
    exact Nat.mul_pos hS (Nat.pow_pos hS)
  have h := batch_then_open cop.coins (coinPairs X Y) tables cop.accepts
    (fun t u => segTrue (tiledViews segs t) (cop.claims u))
    (fun u xy => batchAccepts (tiledLins segs (cop.claims u)) (P u) (e u) xy.1.1 xy.1.2 &&
      binPcsVerifyAt bin320 p [(xy.1.2, e u xy.1.1 xy.1.2)] none
        (laneEvals u xy.1.1 xy.1.2) (ringP u xy.1.1 xy.1.2)
        (finalOf u xy.1.1 xy.1.2) finalEval (wEval u xy.1.1 xy.1.2) baseFoldAccepts
        xy.2.1.1 xy.2.1.2 xy.2.2.1 xy.2.2.2)
    num' den' den (num * cop.coins.length)
    (fun t ht => hcop _ (hfail t ht))
    (fun u hu _ hnone => by
      -- the claims the opening receives are false of every listed table
      let lins := (tiledLins segs (cop.claims u)).map ofLin
      have hlinLen : ∀ c ∈ tiledLins segs (cop.claims u), ∀ T ∈ c.1, T.2.length = n := by
        intro c hc T hT
        obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hc
        obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
        simp only [eqPairs, List.length_map]
        exact hn u hu sc hsc T' hT'
      have hfalse : ∀ t ∈ tables, ∃ c ∈ lins, ¬ c.1.Holds n (committedBitTable t) := by
        intro t ht
        have hf := hnone t ht
        simp only [segTrue, List.all_eq_false] at hf
        obtain ⟨sc, hsc, hbad⟩ := hf
        refine ⟨ofLin (tiledTerms (segs sc.1) sc.2.1, sc.2.2),
          List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨sc, hsc, rfl⟩, rfl⟩, fun hh => hbad ?_⟩
        have hl := (ofLin_holds n (committedBitTable t) (tiledTerms (segs sc.1) sc.2.1, sc.2.2)
          (hlinLen _ (List.mem_map.mpr ⟨sc, hsc, rfl⟩))).mp hh
        have := (tiled_claim_iff (segs sc.1) (committedBitTable t) sc.2.1 sc.2.2
          (hwf sc.1) (hz u hu sc hsc)).mpr hl
        exact decide_eq_true this
      have hev : ∀ c ∈ lins, ∀ ρ : List E, ρ.length = n → mle ρ c.1.w = c.2 ρ := by
        intro c hc ρ hρ
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact mle_termsCube ρ c'.1 (fun T hT => by rw [hlinLen c' hc' T hT, hρ])
      have hbat : ∀ (a b : List E), a.length = lins.length → b.length = lins.length → a ≠ b →
          (S.filter fun g => decide (comb (pw g) a = comb (pw g) b)).length ≤ K - 1 := by
        intro a b ha hb hne
        have hl : lins.length = K := by
          simp only [lins, List.length_map, length_tiledLins]; exact hK u hu
        exact powers_bat S BinExt320.nodup_elems K a b (ha.trans hl) (hb.trans hl) hne
      have hop := linear_binPcs_sound p S pw (K - 1) lins hbat hev tables hfalse (P u) (e u)
        (laneEvals u) (ringP u) (finalOf u) finalEval (wEval u) baseFoldAccepts merkleCollision
        (members u) (hmem u) (hhonest u) (hbf u) hnocoll
      have hcongr : ((coinPairs X Y).filter fun xy =>
            accepts pw (lins.map Prod.fst) (P u) (e u)
                (fun g ρ => comb (pw g) (lins.map fun c => c.2 ρ)) xy.1.1 xy.1.2 &&
              binPcsVerifyAt bin320 p [(xy.1.2, e u xy.1.1 xy.1.2)] none
                (laneEvals u xy.1.1 xy.1.2) (ringP u xy.1.1 xy.1.2)
                (finalOf u xy.1.1 xy.1.2) finalEval (wEval u xy.1.1 xy.1.2) baseFoldAccepts
                xy.2.1.1 xy.2.1.2 xy.2.2.1 xy.2.2.2) =
          (coinPairs X Y).filter fun xy =>
            batchAccepts (tiledLins segs (cop.claims u)) (P u) (e u) xy.1.1 xy.1.2 &&
              binPcsVerifyAt bin320 p [(xy.1.2, e u xy.1.1 xy.1.2)] none
                (laneEvals u xy.1.1 xy.1.2) (ringP u xy.1.1 xy.1.2)
                (finalOf u xy.1.1 xy.1.2) finalEval (wEval u xy.1.1 xy.1.2) baseFoldAccepts
                xy.2.1.1 xy.2.1.2 xy.2.2.1 xy.2.2.2 :=
        List.filter_congr fun xy _ => by rw [accepts_ofLin]
      have hop' := hop
      simp only [] at hop'
      rw [hcongr] at hop'
      rw [length_coinPairs]
      have hd : den' = ε.den * S.length * X.length := rfl
      calc _ * den' = (_ * (ε.den * S.length)) * X.length := by
            rw [hd, ← Nat.mul_assoc]
        _ ≤ (tables.length * Nb * ε.den + X.length * S.length * ε.num) * Y.length * X.length :=
            Nat.mul_le_mul_right _ hop'
        _ = num' * (X.length * Y.length) := by
            rw [Nat.mul_assoc, Nat.mul_comm Y.length])
  rw [length_coinPairs] at h
  exact h

theorem mem_coinPairs {A B : Type} {X : List A} {Y : List B} {a : A} {b : B}
    (h : (a, b) ∈ coinPairs X Y) : a ∈ X ∧ b ∈ Y := by
  obtain ⟨a', ha', hb⟩ := List.mem_flatMap.mp h
  obtain ⟨b', hb', he⟩ := List.mem_map.mp hb
  cases he
  exact ⟨ha', hb'⟩

/-- **The circuit coprocessor, the tiled claim batch and the `BinPcs` opening.** The layout puts
the gate rows' output and operand columns and the bit table on tiled segments (`segs`; `hvars`:
the gate segments have `n` variables and the wiring's `k`; `hpt`: every piece's point and
selector make an opening point); `hO`, `hX`, `hY`, `hW` say that for every table in the committed
word's list these segments are its bits `bits t` at the positions the circuit names. If no listed
table's bits satisfy the circuit (`hunsat`), the accepted coin tuples are bounded as in
`deployed_tiled_claimBatch_binPcs_sound` with `num / den = (5n + b + 2k) / |S|` and `K = 4`
claims: the coprocessor's contract is `circuitCop_sound` and `circuitCop_rowSat`, not a
hypothesis. -/
theorem deployed_circuit_binPcs_sound (p : BinPcsShape) (n sO sX sY b k sW : Nat) (rs : List GateRow)
    (posO posX posY : Nat → Nat) (pin : Nat → Bool)
    (Pg : List E → List E → UniPoly E) (eo ex ey : List E → List E → E)
    (Pw : List E → List E → UniPoly E) (ew : List E → List E → E)
    (hrs : rs.length ≤ 2 ^ n)
    (hlen : (circuitWiring rs posO posX posY pin : List (Wiring.Constraint E)).length ≤ 2 ^ b)
    (hb : ∀ c ∈ (circuitWiring rs posO posX posY pin : List (Wiring.Constraint E)), c.InBounds (2 ^ k))
    (segs : Nat → List (Piece × List Bool))
    (hwf : ∀ s, ∀ T ∈ segs s, Piece.WF T.1)
    (hvars : (∀ s ∈ [sO, sX, sY], ∀ T ∈ segs s, Piece.vars T.1 = n) ∧ ∀ T ∈ segs sW, Piece.vars T.1 = k)
    (hpt : ∀ s ∈ [sO, sX, sY, sW], ∀ T ∈ segs s, ∀ z : List E, z.length = Piece.vars T.1 →
      (piecePoint T.1 z ++ T.2.map bit).length = 6 + p.wordVars)
    (tables : List (Nat → GF2_64)) (bits : (Nat → GF2_64) → Nat → Bool)
    (hO : ∀ t ∈ tables, ∀ r, r < rs.length → segTab n (tiledViews segs t sO) r = b2r (bits t (posO r)))
    (hX : ∀ t ∈ tables, ∀ r, r < rs.length → segTab n (tiledViews segs t sX) r = b2r (bits t (posX r)))
    (hY : ∀ t ∈ tables, ∀ r, r < rs.length → segTab n (tiledViews segs t sY) r = b2r (bits t (posY r)))
    (hW : ∀ t ∈ tables, ∀ q, q < 2 ^ k → segTab k (tiledViews segs t sW) q = b2r (bits t q))
    (hunsat : ∀ t ∈ tables, ¬ Circuit.RowSat rs pin (bits t ∘ posO) (bits t ∘ posX) (bits t ∘ posY))
    (P : (List E × List E) × (List E × List E) → E → List E → UniPoly E)
    (e : (List E × List E) × (List E × List E) → E → List E → E)
    (laneEvals : (List E × List E) × (List E × List E) → E → List E → Nat → Nat → E)
    (ringP : (List E × List E) × (List E × List E) → E → List E → E → E → List (E × E) →
      UniPoly E × UniPoly E)
    (finalOf : (List E × List E) × (List E × List E) → E → List E → E → E → List (E × E) → List E)
    (finalEval : List E → List E → E)
    (wEval : (List E × List E) × (List E × List E) → E → List E → E → E → List E → E)
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (merkleCollision : Prop)
    (members : (List E × List E) × (List E × List E) → E → List E → List (BinPcsMember bin320))
    (hmem : ∀ u g ρ, (members u g ρ).map BinPcsMember.wTable = tables)
    (hhonest : ∀ u g ρ, ∀ m ∈ members u g ρ, m.Honest p [(ρ, e u g ρ)] none finalEval (wEval u g ρ))
    (hbf : ∀ u g ρ η α, CWYZ26_AffineBaseFoldSound bin320 p (baseFoldAccepts η α)
      ((members u g ρ).map BinPcsMember.trueFinal) merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let cop := circuitCop S n sO sX sY b k sW rs posO posX posY pin Pg eo ex ey Pw ew
    let n' := 6 + p.wordVars
    let X := coinPairs S (tuples S n')
    let Y := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let ε := binPcsSoundnessError 320 p tables.length 1
    let Nb := ((4 - 1) * S.length + S.length * (n' * 2)) * S.length ^ n'
    let den' := ε.den * S.length * X.length
    let num' := tables.length * Nb * ε.den + X.length * S.length * ε.num
    let acc := (coinPairs cop.coins (coinPairs X Y)).filter fun c =>
      cop.accepts c.1 &&
        (batchAccepts (tiledLins segs (cop.claims c.1)) (P c.1) (e c.1) c.2.1.1 c.2.1.2 &&
          binPcsVerifyAt bin320 p [(c.2.1.2, e c.1 c.2.1.1 c.2.1.2)] none
            (laneEvals c.1 c.2.1.1 c.2.1.2) (ringP c.1 c.2.1.1 c.2.1.2)
            (finalOf c.1 c.2.1.1 c.2.1.2) finalEval (wEval c.1 c.2.1.1 c.2.1.2) baseFoldAccepts
            c.2.2.1.1 c.2.2.1.2 c.2.2.2.1 c.2.2.2.2)
    acc.length * (den' * S.length)
      ≤ (tables.length * ((5 * n + (b + 2 * k)) * cop.coins.length) * den' +
          cop.coins.length * S.length * num') * (X.length * Y.length) := by
  intro S cop
  have hchar2 : (add one one : E) = zero := add_self_of_challenge bin320 one
  have hne : (one : E) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm
  -- where each claim lives, at each coin
  have hclaim : ∀ u ∈ cop.coins, ∀ sc ∈ cop.claims u,
      (sc.1 ∈ [sO, sX, sY] ∧ sc.2.1.length = n) ∨ (sc.1 = sW ∧ sc.2.1.length = k) := by
    intro u hu sc hsc
    obtain ⟨⟨τ, ρ⟩, ⟨r, ρ'⟩⟩ := u
    obtain ⟨h1, h2⟩ := mem_coinPairs hu
    have hρ := mem_tuples_length S n ρ (mem_coinPairs h1).2
    have hρ' := mem_tuples_length S k ρ' (mem_coinPairs h2).2
    simp only [cop, circuitCop, CoinCop.pair, gateCop, wiringCop, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by simp, hρ⟩
    · exact Or.inl ⟨by simp, hρ⟩
    · exact Or.inl ⟨by simp, hρ⟩
    · exact Or.inr ⟨rfl, hρ'⟩
  have hz : ∀ u ∈ cop.coins, ∀ sc ∈ cop.claims u, ∀ T ∈ segs sc.1, sc.2.1.length = Piece.vars T.1 := by
    intro u hu sc hsc T hT
    rcases hclaim u hu sc hsc with ⟨hs, hl⟩ | ⟨hs, hl⟩
    · rw [hl, hvars.1 sc.1 hs T hT]
    · rw [hs] at hT; rw [hl, hvars.2 T hT]
  have hn : ∀ u ∈ cop.coins, ∀ sc ∈ cop.claims u, ∀ T ∈ segs sc.1,
      (piecePoint T.1 sc.2.1 ++ T.2.map bit).length = 6 + p.wordVars := by
    intro u hu sc hsc T hT
    refine hpt sc.1 ?_ T hT sc.2.1 (hz u hu sc hsc T hT)
    rcases hclaim u hu sc hsc with ⟨hs, _⟩ | ⟨hs, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with h | h | h <;> simp [h]
    · simp [hs]
  have hK : ∀ u ∈ cop.coins, (cop.claims u).length = 4 := fun _ _ => rfl
  have hS : S.Nodup := BinExt320.nodup_elems
  exact deployed_tiled_claimBatch_binPcs_sound p cop (5 * n + (b + 2 * k)) S.length
    (circuitCop_sound S hS n sO sX sY b k sW rs posO posX posY pin Pg eo ex ey Pw ew hrs hlen hb)
    segs hwf hz hn 4 hK tables
    (fun t ht hrel => hunsat t ht (circuitCop_rowSat hchar2 hne S n sO sX sY b k sW rs posO posX posY
      pin Pg eo ex ey Pw ew (bits t) (tiledViews segs t) (hO t ht) (hX t ht) (hY t ht) (hW t ht) hb hrel))
    P e laneEvals ringP finalOf finalEval wEval baseFoldAccepts merkleCollision members hmem hhonest
    hbf hnocoll

end Deployed

/-! ## 5. The circuit coprocessor on a three-gate circuit

The hypotheses of `circuitCop_sound` and `circuitCop_rowSat` hold together on the circuit
`o2 = o0 ∧ o1` with both inputs pinned to `1` (`Circuit.falsifierGates`), its output column at
positions `0 ..`, its operand columns at `4 ..` and `8 ..` of a 16-bit table, over `GF(2)`. On the
honest table the coprocessor's relation holds; on the table whose `o2` is `0` it fails, which is
what `hfail` of the deployed theorem asks of every listed table. -/

section Instance

instance instDecHolds {R : Type} [DecidableEq R] (f : Nat → R) (c : Wiring.Constraint R) :
    Decidable (c.Holds f) := by
  cases c <;> (unfold Wiring.Constraint.Holds; infer_instance)

instance instDecInBounds {R : Type} (N : Nat) (c : Wiring.Constraint R) : Decidable (c.InBounds N) := by
  cases c <;> (unfold Wiring.Constraint.InBounds; infer_instance)

def instRows : List GateRow := Circuit.rows Circuit.falsifierGates
def instS : List GF2 := [false, true]
def instPosX (r : Nat) : Nat := 4 + r
def instPosY (r : Nat) : Nat := 8 + r

/-- The honest table: the output column `1, 1, 1`, the operand copies `1, 1, 1` and `1, 1, 1`. -/
def instHonest (q : Nat) : Bool := q ∈ [0, 1, 2, 4, 5, 6, 8, 9, 10]
/-- The forged table: `o2 = 0`. -/
def instForged (q : Nat) : Bool := q ∈ [0, 1, 4, 5, 6, 8, 9, 10]

/-- The logical segments the coprocessor reads: `0` the output column, `1` and `2` the operand
columns, `3` the whole bit table. -/
def instView (m : Nat → Bool) : Nat → List Bool → GF2 := fun s bs =>
  if s = 0 then b2r (m (bitsNat bs)) else if s = 1 then b2r (m (4 + bitsNat bs))
  else if s = 2 then b2r (m (8 + bitsNat bs)) else b2r (m (bitsNat bs))

abbrev instCop (Pg : List GF2 → List GF2 → UniPoly GF2) (eo ex ey : List GF2 → List GF2 → GF2)
    (Pw : List GF2 → List GF2 → UniPoly GF2) (ew : List GF2 → List GF2 → GF2) :=
  circuitCop instS 2 0 1 2 3 4 3 instRows id instPosX instPosY Circuit.falsifierPin
    Pg eo ex ey Pw ew

theorem inst_shape :
    instRows.length ≤ 2 ^ 2 ∧
    (circuitWiring (R := GF2) instRows id instPosX instPosY Circuit.falsifierPin).length ≤ 2 ^ 3 ∧
    ∀ c ∈ (circuitWiring (R := GF2) instRows id instPosX instPosY Circuit.falsifierPin),
      c.InBounds (2 ^ 4) := by
  decide

theorem inst_layout (m : Nat → Bool) :
    (∀ r, r < instRows.length → segTab 2 (instView m 0) r = b2r (m (id r))) ∧
    (∀ r, r < instRows.length → segTab 2 (instView m 1) r = b2r (m (instPosX r))) ∧
    (∀ r, r < instRows.length → segTab 2 (instView m 2) r = b2r (m (instPosY r))) ∧
    (∀ q, q < 2 ^ 4 → segTab 4 (instView m 3) q = b2r (m q)) := by
  have h3 : instRows.length = 3 := rfl
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun q hq => ?_⟩
  · simp only [segTab, instView, id, ↓reduceIte]
    rw [bitsNat_lsbBits 2 r (by omega)]
  · simp only [segTab, instView, instPosX]
    rw [bitsNat_lsbBits 2 r (by omega)]; simp
  · simp only [segTab, instView, instPosY]
    rw [bitsNat_lsbBits 2 r (by omega)]; simp
  · simp only [segTab, instView]
    rw [bitsNat_lsbBits 4 q (by omega)]; simp

/-- The relation holds on the honest table. -/
theorem inst_honest_relation (Pg : List GF2 → List GF2 → UniPoly GF2) (eo ex ey : List GF2 → List GF2 → GF2)
    (Pw : List GF2 → List GF2 → UniPoly GF2) (ew : List GF2 → List GF2 → GF2) :
    (instCop Pg eo ex ey Pw ew).relation (instView instHonest) := by
  simp only [instCop, circuitCop, CoinCop.pair, gateCop, wiringCop]
  refine ⟨?_, ?_⟩ <;> decide

/-- The forged table fails the relation: its bits do not satisfy the circuit. -/
theorem inst_forged_fails (Pg : List GF2 → List GF2 → UniPoly GF2) (eo ex ey : List GF2 → List GF2 → GF2)
    (Pw : List GF2 → List GF2 → UniPoly GF2) (ew : List GF2 → List GF2 → GF2) :
    ¬ (instCop Pg eo ex ey Pw ew).relation (instView instForged) := by
  intro hrel
  obtain ⟨hO, hX, hY, hW⟩ := inst_layout instForged
  have hrow := circuitCop_rowSat (by decide) (by decide) instS 2 0 1 2 3 4 3 instRows id instPosX
    instPosY Circuit.falsifierPin Pg eo ex ey Pw ew instForged (instView instForged) hO hX hY hW
    inst_shape.2.2 hrel
  obtain ⟨hx, hy, he⟩ := hrow 2 (by decide)
  simp [instRows, Circuit.rows, Circuit.falsifierGates, Circuit.gateRow, Circuit.GateRow.rhs] at hx hy he
  rw [hx, hy] at he
  simp [instForged] at he

/-- The coprocessor is sound on the instance (error `(5 · 2 + 3 + 2 · 4) / 2`). -/
theorem inst_sound (Pg : List GF2 → List GF2 → UniPoly GF2) (eo ex ey : List GF2 → List GF2 → GF2)
    (Pw : List GF2 → List GF2 → UniPoly GF2) (ew : List GF2 → List GF2 → GF2) :
    (instCop Pg eo ex ey Pw ew).Sound (5 * 2 + (3 + 2 * 4)) 2 :=
  circuitCop_sound instS (by decide) 2 0 1 2 3 4 3 instRows id instPosX instPosY
    Circuit.falsifierPin Pg eo ex ey Pw ew inst_shape.1 inst_shape.2.1 inst_shape.2.2

end Instance

#assert_std_axioms CoinCop.pair_sound accepts_ofLin deployed_tiled_claimBatch_binPcs_sound
#assert_std_axioms mle_segTab wiringCop_sound evalTerms_gateTerms evalMle_gateTerms gateCop_sound
#assert_std_axioms circuitCop_sound circuitCop_rowSat deployed_circuit_binPcs_sound
#assert_std_axioms inst_shape inst_layout inst_honest_relation inst_forged_fails inst_sound

end Dsig.Spine.DeployedSpineSound
