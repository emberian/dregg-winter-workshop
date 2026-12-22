import Dsig.Spine.DeployedSpineSound
import Dsig.Spine.IntMulSound

/-!
# `Dsig.Spine.CoinRed` — coprocessors run as counted reductions, lists of them, and linear claims to a point

`Dsig.Spine.DeployedSpineSound.CoinCop` is a coprocessor as its receiver runs it: coins, an
acceptance check, the point claims it returns, the relation it is for. `Dsig.Spine.IntMulSound.Red`
is a public-coin reduction counted round by round. This file joins the two and adds what the slab's
coprocessors share.

* `CoinCop.Fits vars K`: at every coin the coprocessor returns `K` claims, each at a point of the
  variable count `vars s` of its segment `s`. `CoinCop.pair_fits`, `CoinCop.all_fits`.
* `CoinCop.all`: a list of coprocessors on independent coins, the coins a list; `CoinCop.all_sound`
  (errors add), `CoinCop.all_relation`.
* `redCop`, `redCop_sound`: the receiver of a reduction from `Unit` against a fixed strategy. If on
  every table where the relation fails some sound reduction with the same run starts from a false
  claim and ends in the coprocessor's claims, the coprocessor is sound with the reduction's error.
* `linRed`, `linRed_sound`: `L` linear claims `⟨K_c, Q⟩ = v_c` on a table `Q` of `k` variables,
  batched by the powers of one challenge `η`, then the degree-2 sum-check of
  `Σ_q (Σ_c η^c K_c(q)) Q(q)`, and the prover's value `e` at its point `ρ`, checked against
  `K_η~(ρ) · e`. It ends in the point claim `Q~(ρ) = e`, error `(L - 1) + 2k`. Its run does not
  read `Q` (`linRed_run`).
* `deployed_fits_binPcs_sound`: `Dsig.Spine.DeployedSpineSound.deployed_tiled_claimBatch_binPcs_sound`
  for a coprocessor that fits a layout whose pieces have the variable counts of their segments.
-/

namespace Dsig.Spine.DeployedSpineSound

open Dsig.Piop Dsig.Category Dsig.Spine
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing
open Dsig.BinField (npow)

set_option autoImplicit false

/-! ## 1. Fitting claims, and lists of coprocessors -/

section Lists

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- At every coin `K` claims, each at a point with the variable count of its segment. -/
def CoinCop.Fits {U : Type} (c : CoinCop R U) (vars : Nat → Nat) (K : Nat) : Prop :=
  ∀ u ∈ c.coins, (c.claims u).length = K ∧ ∀ sc ∈ c.claims u, sc.2.1.length = vars sc.1

theorem CoinCop.pair_fits {U₁ U₂ : Type} (c₁ : CoinCop R U₁) (c₂ : CoinCop R U₂) (vars : Nat → Nat)
    (K₁ K₂ : Nat) (h₁ : c₁.Fits vars K₁) (h₂ : c₂.Fits vars K₂) :
    (c₁.pair c₂).Fits vars (K₁ + K₂) := by
  intro u hu
  obtain ⟨a, b⟩ := u
  obtain ⟨ha, hb⟩ := mem_coinPairs hu
  obtain ⟨la, pa⟩ := h₁ a ha
  obtain ⟨lb, pb⟩ := h₂ b hb
  refine ⟨by simp only [CoinCop.pair, List.length_append, la, lb], fun sc hsc => ?_⟩
  simp only [CoinCop.pair, List.mem_append] at hsc
  rcases hsc with h | h
  · exact pa sc h
  · exact pb sc h

/-- No coprocessor: the one empty coin tuple, no claims, relation `True`. -/
def CoinCop.nil {U : Type} : CoinCop R (List U) where
  coins := [[]]
  accepts _ := true
  claims _ := []
  relation _ := True

/-- One more coprocessor on coins of its own, the coin tuple extended at the front. -/
def CoinCop.cons {U : Type} (c : CoinCop R U) (cs : CoinCop R (List U)) : CoinCop R (List U) where
  coins := (coinPairs c.coins cs.coins).map fun p => p.1 :: p.2
  accepts us := match us with
    | [] => false
    | u :: us => c.accepts u && cs.accepts us
  claims us := match us with
    | [] => []
    | u :: us => c.claims u ++ cs.claims us
  relation V := c.relation V ∧ cs.relation V

/-- A list of coprocessors on independent coins. -/
def CoinCop.all {U : Type} : List (CoinCop R U) → CoinCop R (List U)
  | [] => CoinCop.nil
  | c :: cs => c.cons (CoinCop.all cs)

theorem CoinCop.nil_sound {U : Type} (d : Nat) : (CoinCop.nil : CoinCop R (List U)).Sound 0 d :=
  fun _ hV => absurd trivial hV

theorem CoinCop.cons_sound {U : Type} (c : CoinCop R U) (cs : CoinCop R (List U)) (n₁ n₂ d : Nat)
    (h₁ : c.Sound n₁ d) (h₂ : cs.Sound n₂ d) : (c.cons cs).Sound (n₁ + n₂) d := by
  intro V hV
  have h := CoinCop.pair_sound c cs n₁ n₂ d h₁ h₂ V hV
  have e1 : ((c.cons cs).coins.filter fun us =>
        (c.cons cs).accepts us && segTrue V ((c.cons cs).claims us)).length =
      ((c.pair cs).coins.filter fun u =>
        (c.pair cs).accepts u && segTrue V ((c.pair cs).claims u)).length := by
    simp only [CoinCop.cons, CoinCop.pair, List.filter_map, List.length_map]
    rfl
  have e2 : (c.cons cs).coins.length = (c.pair cs).coins.length := by
    simp only [CoinCop.cons, CoinCop.pair, List.length_map]
  rw [e1, e2]
  exact h

/-- **Errors add over a list.** -/
theorem CoinCop.all_sound {U : Type} (num : CoinCop R U → Nat) (d : Nat) :
    ∀ cs : List (CoinCop R U), (∀ c ∈ cs, c.Sound (num c) d) →
      (CoinCop.all cs).Sound ((cs.map num).sum) d
  | [], _ => CoinCop.nil_sound d
  | c :: cs, h => by
    simp only [CoinCop.all, List.map_cons, List.sum_cons]
    exact CoinCop.cons_sound c _ _ _ d (h c List.mem_cons_self)
      (CoinCop.all_sound num d cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem CoinCop.all_relation {U : Type} (V : Nat → List Bool → R) :
    ∀ cs : List (CoinCop R U), (CoinCop.all cs).relation V ↔ ∀ c ∈ cs, c.relation V
  | [] => by simp [CoinCop.all, CoinCop.nil]
  | c :: cs => by
    simp only [CoinCop.all, CoinCop.cons, List.mem_cons, forall_eq_or_imp,
      CoinCop.all_relation V cs]

theorem CoinCop.all_fits {U : Type} (vars : Nat → Nat) (K : CoinCop R U → Nat) :
    ∀ cs : List (CoinCop R U), (∀ c ∈ cs, c.Fits vars (K c)) →
      (CoinCop.all cs).Fits vars ((cs.map K).sum)
  | [], _ => by
    intro u hu
    simp only [CoinCop.all, CoinCop.nil, List.mem_singleton] at hu
    subst hu
    simp [CoinCop.all, CoinCop.nil]
  | c :: cs, h => by
    intro u hu
    simp only [CoinCop.all, CoinCop.cons, List.mem_map] at hu
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hu
    obtain ⟨ha, hb⟩ := mem_coinPairs hab
    obtain ⟨la, pa⟩ := h c List.mem_cons_self a ha
    obtain ⟨lb, pb⟩ := CoinCop.all_fits vars K cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) b hb
    refine ⟨?_, fun sc hsc => ?_⟩
    · show (c.claims a ++ (CoinCop.all cs).claims b).length = _
      simp only [List.length_append, la, lb, List.map_cons, List.sum_cons]
    · have hsc' : sc ∈ c.claims a ++ (CoinCop.all cs).claims b := hsc
      rcases List.mem_append.mp hsc' with h' | h'
      · exact pa sc h'
      · exact pb sc h'

end Lists

end Dsig.Spine.DeployedSpineSound

namespace Dsig.Spine.CoinRed

open Dsig.Piop Dsig.Category Dsig.Spine
open Dsig.Piop.Twist hiding mle
open Dsig.Spine.DeployedSpineSound Dsig.Spine.IntMulSound
open CommRingOps LawfulCommRing
open Dsig.BinField (npow)

set_option autoImplicit false


/-! ## 2. The receiver of a reduction -/

section Reduction

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- `l` cut or padded with zeros to length `k`: a claim's point at every coin, the receiver's
own point on every accepting one. -/
def fitLen (k : Nat) (l : List R) : List R := (l ++ List.replicate k zero).take k

theorem fitLen_length (k : Nat) (l : List R) : (fitLen k l).length = k := by
  simp only [fitLen, List.length_take, List.length_append, List.length_replicate]
  omega

theorem fitLen_of_length {k : Nat} {l : List R} (h : l.length = k) : fitLen k l = l := by
  unfold fitLen
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- **A reduction's receiver as a coprocessor.** Coins: the `N` challenges. It accepts when the run
(against the strategy fixed in `run`) completes and its final public check `fin` passes; its claims
are read off the claim the run ends in (`dflt` when it does not complete). -/
def redCop {B : Type} (S : List R) (N : Nat) (run : List R → Option B) (fin : B → Bool)
    (claimsOf : B → List (SegClaim R)) (dflt : List (SegClaim R))
    (rel : (Nat → List Bool → R) → Prop) : CoinCop R (List R) where
  coins := tuples S N
  accepts rs := match run rs with
    | some b => fin b
    | none => false
  claims rs := match run rs with
    | some b => claimsOf b
    | none => dflt
  relation := rel

/-- **A reduction's receiver is sound with the reduction's error.** For every table `V` on which
the relation fails, some reduction from `Unit`, with the receiver's challenges and run against `P`,
is sound from a claim that is false to the receiver's final check and claims being true. -/
theorem redCop_sound {B : Type} (S : List R) (hS : S.Nodup) (N : Nat) (run : List R → Option B)
    (fin : B → Bool) (claimsOf : B → List (SegClaim R)) (dflt : List (SegClaim R))
    (rel : (Nat → List Bool → R) → Prop) (num : Nat) (P : Strat R)
    (h : ∀ V, ¬ rel V → ∃ (ρ : Red R Unit B) (inA : Unit → Bool), ρ.N = N ∧
      (∀ rs, ρ.run P () rs = run rs) ∧ inA () = false ∧
      ρ.Sound inA (fun b => fin b && segTrue V (claimsOf b)) ∧ degSum ρ.deg 0 ρ.N ≤ num) :
    (redCop S N run fin claimsOf dflt rel).Sound num S.length := by
  intro V hV
  obtain ⟨ρ, inA, hN, hrun, hin, hsound, hdeg⟩ := h V hV
  have hc := Red.count hsound S hS P () hin
  subst hN
  show ((tuples S ρ.N).filter _).length * S.length ≤ num * (tuples S ρ.N).length
  rw [length_tuples_eq]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun rs _ hacc => ?_))
    (Nat.le_trans hc (Nat.mul_le_mul_right _ hdeg))
  simp only [Red.accepts, hrun]
  revert hacc
  simp only [redCop]
  cases run rs with
  | none => simp
  | some b => simp

theorem redCop_fits {B : Type} (S : List R) (N : Nat) (run : List R → Option B) (fin : B → Bool)
    (claimsOf : B → List (SegClaim R)) (dflt : List (SegClaim R))
    (rel : (Nat → List Bool → R) → Prop) (vars : Nat → Nat) (K : Nat)
    (hb : ∀ b, (claimsOf b).length = K ∧ ∀ sc ∈ claimsOf b, sc.2.1.length = vars sc.1)
    (hd : dflt.length = K ∧ ∀ sc ∈ dflt, sc.2.1.length = vars sc.1) :
    (redCop S N run fin claimsOf dflt rel).Fits vars K := by
  intro rs _
  simp only [redCop]
  cases run rs with
  | none => exact hd
  | some b => exact hb b

/-- One claim on segment `s` is true when it is the claim on the segment's table. -/
theorem segTrue_single (V : Nat → List Bool → R) (s k : Nat) (z : List R) (e : R)
    (hz : z.length = k) :
    segTrue V [(s, (z, e))] = decide (Twist.mle (segTab k (V s)) z = e) := by
  simp only [segTrue, List.all_cons, List.all_nil, Bool.and_true]
  rw [mle_segTab k (V s) z hz]

end Reduction

/-! ## 3. Linear claims to one point -/

section Linear

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- `⟨K, Q⟩ = Σ_{q < 2^k} K(q) Q(q)`. -/
def ipk (k : Nat) (K Q : Nat → R) : R := sumTo (fun q => mul (K q) (Q q)) (2 ^ k)

/-- Linear claims indexed by `c`: claim `c` is `⟨(cl c).1, Q⟩ = (cl c).2`. -/
abbrev LinClaims (R : Type) := Nat → (Nat → R) × R

/-- The defects `⟨K_c, Q⟩ - v_c` of the first `L` claims. -/
def linDefects (k L : Nat) (Q : Nat → R) (cl : LinClaims R) : List R :=
  (List.range L).map fun c => sub (ipk k (cl c).1 Q) (cl c).2

/-- The batched weight `Σ_{c < L} η^c K_c`. -/
def batchW (L : Nat) (cl : LinClaims R) (η : R) : Nat → R :=
  fun q => sumTo (fun c => mul (npow η c) ((cl c).1 q)) L

/-- The batched value `Σ_{c < L} η^c v_c`. -/
def batchV (L : Nat) (cl : LinClaims R) (η : R) : R :=
  sumTo (fun c => mul (npow η c) (cl c).2) L

/-- The summand of the batched sum-check: `K_η(q) Q(q)`. -/
def linTerms (L : Nat) (Q : Nat → R) (o : LinClaims R × R) : List (Term R) :=
  [(one, [Factor.full (batchW L o.1 o.2), Factor.full Q])]

/-- The receiver's last check: the prover's value `e` (the first entry of its message) against
the sum-check's last claim `K_η~(ρ) · e`, and the point's length; the claim `Q~(ρ) = e`. -/
def linFin (k L : Nat) (o : (LinClaims R × R) × List R × R) (msg : List R) :
    Option (List R × R) :=
  if decide (o.2.2 = mul (Twist.mle (batchW L o.1.1 o.1.2) o.2.1) (msg.headD zero)) &&
      decide (o.2.1.length = k)
  then some (o.2.1, msg.headD zero) else none

/-- **Linear claims to one point.** `η`, the `k` rounds of the sum-check (messages tagged `tSc`),
and the value `e` (tagged `tE`). -/
def linRed (k L tSc tE : Nat) (Q : Nat → R) : Red R (LinClaims R) (List R × R) :=
  (((powRed L (linDefects k L Q) (fun _ => true)).comp
    (Red.step 0 (fun (o : LinClaims R × R) (_ : List R) => some (o, batchV L o.1 o.2))
      (fun o => true && decide (UniPoly.eval ⟨linDefects k L Q o.1⟩ o.2 = zero)))).comp
    (scRed tSc k (fun _ => 2) (linTerms L Q) (fun _ => true))).comp
    (Red.step tE (linFin k L) (scOut k (linTerms L Q) (fun _ => true)))

/-- The run of `linRed` does not read the table. -/
theorem linRed_run (k L tSc tE : Nat) (Q Q' : Nat → R) :
    (linRed k L tSc tE Q).run = (linRed k L tSc tE Q').run := rfl

theorem linRed_N (k L tSc tE : Nat) (Q : Nat → R) : (linRed k L tSc tE Q).N = 1 + 0 + k + 0 := rfl

omit [DecidableEq R] in
theorem eval_linDefects (k L : Nat) (Q : Nat → R) (cl : LinClaims R) (η : R) :
    UniPoly.eval ⟨linDefects k L Q cl⟩ η = sub (ipk k (batchW L cl η) Q) (batchV L cl η) := by
  show UniPoly.evalCoeffs ((List.range L).map _) η = _
  rw [evalCoeffs_range]
  have e1 : ∀ c, mul (npow η c) (sub (ipk k (cl c).1 Q) (cl c).2) =
      sub (mul (npow η c) (ipk k (cl c).1 Q)) (mul (npow η c) (cl c).2) := fun c =>
    LawfulCommRing.mul_sub _ _ _
  rw [sumTo_congr _ (fun c _ => e1 c), sumTo_sub']
  congr 1
  unfold ipk batchW
  have e2 : ∀ c, mul (npow η c) (sumTo (fun q => mul ((cl c).1 q) (Q q)) (2 ^ k)) =
      sumTo (fun q => mul (mul (npow η c) ((cl c).1 q)) (Q q)) (2 ^ k) := fun c => by
    rw [← sumTo_mul_left']
    exact sumTo_congr _ fun q _ => (mul_assoc _ _ _).symm
  rw [sumTo_congr _ (fun c _ => e2 c), sumTo_comm]
  exact sumTo_congr _ fun q _ => (sumTo_mul_right' (Q q) _ L).symm

omit [DecidableEq R] in
theorem cubeSum_linTerms (k L : Nat) (Q : Nat → R) (o : LinClaims R × R) :
    cubeSum (linTerms L Q o) k = ipk k (batchW L o.1 o.2) Q :=
  cubeSum_single _ _ k

/-- **`linRed` is sound**, from "every claim is true" to the point claim `Q~(ρ) = e`. -/
theorem linRed_sound (k L tSc tE : Nat) (Q : Nat → R) :
    (linRed k L tSc tE Q).Sound
      (fun cl => true && (linDefects k L Q cl).all fun c => decide (c = zero))
      (fun o => decide (o.1.length = k) && decide (o.2 = Twist.mle Q o.1)) := by
  have s0 := powRed_sound L (linDefects k L Q) (fun _ => true)
    (fun cl => by simp only [linDefects, List.length_map, List.length_range, Nat.le_refl])
  have s1 := Red.step_sound (R := R) 0
    (fun (o : LinClaims R × R) (_ : List R) => some (o, batchV L o.1 o.2))
    (fun o => true && decide (UniPoly.eval ⟨linDefects k L Q o.1⟩ o.2 = zero))
    (scIn k (linTerms L Q) (fun _ => true)) (fun a _ b hb hout => by
      cases hb
      simp only [scIn, Bool.true_and, decide_eq_true_eq] at hout ⊢
      rw [eval_linDefects, ← cubeSum_linTerms, ← hout, LawfulCommRing.sub_self])
  have s2 := scRed_sound tSc k (fun _ => 2) (linTerms L Q) (fun _ => true)
    (fun _ t ht f hf => by
      simp only [linTerms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _)
    (fun _ t ht i => by
      simp only [linTerms, List.mem_singleton] at ht
      subst ht
      simp [termDeg, Factor.full])
  have s3 := Red.step_sound (R := R) tE (linFin k L) (scOut k (linTerms L Q) (fun _ => true))
    (fun o => decide (o.1.length = k) && decide (o.2 = Twist.mle Q o.1)) (fun o msg b hb hout => by
      unfold linFin at hb
      split at hb
      · rename_i hc
        cases hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc hout
        simp only [scOut, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hc.2, ?_⟩
        rw [hc.1, linTerms, evalMle_single, ← hout.2]
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound s0 s1) s2) s3

theorem linRed_degSum (k L tSc tE : Nat) (Q : Nat → R) :
    degSum (linRed k L tSc tE Q).deg 0 (linRed k L tSc tE Q).N = (L - 1) + 2 * k := by
  have hS : ∀ {A B : Type} (t : Nat) (f : A → List R → Option B) (inA : A → Bool),
      degSum (Red.step (R := R) t f inA).deg 0 (Red.step (R := R) t f inA).N = 0 := fun _ _ _ => rfl
  simp only [linRed, Red.comp_degSum, hS]
  have hp : degSum (powRed (R := R) L (linDefects k L Q) (fun _ => true)).deg 0
      (powRed (R := R) L (linDefects k L Q) (fun _ => true)).N = L - 1 := by
    show L - 1 + 0 = L - 1
    rfl
  have hsc : degSum (scRed (R := R) tSc k (fun _ => 2) (linTerms L Q) (fun _ => true)).deg 0
      (scRed (R := R) tSc k (fun _ => 2) (linTerms L Q) (fun _ => true)).N = 2 * k := by
    show degSum (fun _ => 2) 0 k = 2 * k
    rw [degSum_const (fun _ => 2) 2 k 0 (fun _ _ => rfl), Nat.mul_comm]
  rw [hp, hsc]
  omega

end Linear

/-! ## 4. A coprocessor that fits its layout, through the tiled claim batch and the opening -/

section Deployed

open Dsig.Spine.ClaimBatch Dsig.Spine.LinearBatch Dsig.Spine.Tiling Dsig.Spine.LinearOpening
open Dsig.BinField Dsig.Crypto.RingSwitchSubfield Dsig.ConcreteSecurity

local notation "E" => BinExt320

/-- **`deployed_tiled_claimBatch_binPcs_sound` for a coprocessor that fits its layout.** Segment
`s` has `vars s` variables; every piece of its tiling (`segs s`) has that many (`hvars`) and makes
an opening point (`hpt`). The coprocessor returns `K` claims at points of those lengths (`hfit`).
The rest is `deployed_tiled_claimBatch_binPcs_sound`. -/
theorem deployed_fits_binPcs_sound (p : BinPcsShape) {U : Type}
    (cop : CoinCop E U) (num den : Nat) (hcop : cop.Sound num den)
    (vars : Nat → Nat) (K : Nat) (hfit : cop.Fits vars K)
    (segs : Nat → List (Piece × List Bool))
    (hwf : ∀ s, ∀ T ∈ segs s, Piece.WF T.1)
    (hvars : ∀ s, ∀ T ∈ segs s, Piece.vars T.1 = vars s)
    (hpt : ∀ s, ∀ T ∈ segs s, ∀ z : List E, z.length = vars s →
      (piecePoint T.1 z ++ T.2.map bit).length = 6 + p.wordVars)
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
          (X.length * Y.length) :=
  deployed_tiled_claimBatch_binPcs_sound p cop num den hcop segs hwf
    (fun u hu sc hsc T hT => by rw [(hfit u hu).2 sc hsc, hvars sc.1 T hT])
    (fun u hu sc hsc T hT => hpt sc.1 T hT sc.2.1 ((hfit u hu).2 sc hsc))
    K (fun u hu => (hfit u hu).1) tables hfail P e laneEvals ringP finalOf finalEval wEval
    baseFoldAccepts merkleCollision members hmem hhonest hbf hnocoll

end Deployed

#assert_std_axioms CoinCop.pair_fits CoinCop.cons_sound CoinCop.all_sound CoinCop.all_relation
#assert_std_axioms CoinCop.all_fits redCop_sound redCop_fits segTrue_single
#assert_std_axioms linRed_run eval_linDefects linRed_sound linRed_degSum deployed_fits_binPcs_sound

end Dsig.Spine.CoinRed
