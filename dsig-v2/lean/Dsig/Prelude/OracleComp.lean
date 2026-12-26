-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.CollisionIn
import Dsig.Prelude.CountingGame
import Dsig.Prelude.FinDist
import Dsig.Prelude.ProbabilisticRelationalHoare

/-!
# Computations with oracle access, their handlers and their reductions

An interactive cryptographic experiment is represented here as a free monad (`OracleComp`) over a
polynomial oracle signature (`OracleSpec`): each domain `i : spec.ι` specifies its query inputs
`spec.Ask i` and response fiber `spec.Ans i`, signatures combine by coproduct (`spec₁ ⊕ₒ spec₂`), smaller
interfaces embed into larger ones along effect lenses (`Lens`, `CartesianLens`), and every
adversary carries an explicit decidable per-domain query budget (`Budget`, `WithinBudget`,
`withinBudgetBool`).

Handlers interpret syntax trees directly into finite coin-indexed distributions (`SampleDist`):

* `tv_le_of_coupled_bad` and `tv_le_of_prhl_coupling`: the bad-event total-variation bound over a
  coupled joint coin space `Fin (d₁.card * d₂.card)`, removing the equal-cardinality restriction of
  `FinDist.tv_le_of_bad`;
* `evalUniform_liftCartesian_tv_zero`: lifting along a Cartesian lens preserves output distributions
  at distance zero (`tooth_nonCartesian_lens_breaks_tv_zero` refutes non-Cartesian collapse);
* `lazyRoRun`: lazy-sampling random-oracle handler with adaptive bounds on zero-digest hits
  (`lazyRo_zeroBlock_count_le`), located table collisions (`roCollision_iff_collisionIn`,
  `lazyRo_collision_count_le`), round-by-round Fiat-Shamir bad events (`lazyRo_rbr_fs_count_le`),
  and their union (`lazyRo_union_bad_count_le`);
* `eufCmaReduction`: black-box syntax-tree reduction turning any adversary that produces a
  verifying signature under one of `N` honest `SignsOnce` keys for a message never logged at its
  place into a single-key `EUF-CMA` forger losing only the factor `N`
  (`eufCmaReduction_advantage_bound`);
* `decisionRule_exposure_lt_threshold`, `voteRule_exposure_lt_threshold`, and `kemReleaseReduction`:
  adaptive-corruption BFT share-exposure invariants `f + e < k` (with the six-round natural-rule
  refuter `tooth_naturalRule_six_round_all_shares_leaked`) and the separate exact `M`-slot to
  single-key `IND-CCA` KEM advantage reduction (`kemReleaseReduction_advantage_eq`). The lock
  premise C2 of the vote rule is proved of every execution the four-seat machine `VoteReplay`
  lets through (`VoteReplay.replay_lockC2`, `VoteReplay.replay_exposure_lt_threshold`).
-/

namespace Dsig.Prelude.OracleComp

set_option autoImplicit false

open Dsig (CollisionIn)
open Dsig.Prelude.CountingGame
open Dsig.Prelude.FinDist
open Dsig.Prelude.ProbabilisticRelationalHoare

/-! ## 1. Rational Probability Helpers & Base-`R` Coin Tuples -/

namespace QProbAux

/-- `1 / 1`. -/
def one : QProb := ⟨1, 1, Nat.zero_lt_one⟩

/-- Strict rational inequality `a < b` by cross-multiplication. -/
abbrev lt (a b : QProb) : Prop :=
  a.num * b.den < b.num * a.den

/-- Multiply a rational upper bound by a natural factor `k`. -/
def scaleNat (k : Nat) (a : QProb) : QProb :=
  ⟨k * a.num, a.den, a.denPos⟩

theorem le_refl (a : QProb) : QProb.le a a :=
  Nat.le_refl _

theorem lt_imp_le {a b : QProb} (h : lt a b) : QProb.le a b :=
  Nat.le_of_lt h

end QProbAux

/-- Right-nested product coin count `R ^ k` (`powCoins R (k + 1) = R * powCoins R k` definitionally,
so `finProdSplit` splits the head draw `Fin R` and tail tape `Fin (powCoins R k)` with zero casts). -/
@[reducible] def powCoins (R : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => R * powCoins R k

theorem powCoins_pos {R : Nat} (hR : 0 < R) : (k : Nat) → 0 < powCoins R k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos hR (powCoins_pos hR k)

theorem powCoins_eq_pow (R : Nat) : (k : Nat) → powCoins R k = R ^ k
  | 0 => rfl
  | k + 1 => by
    dsimp [powCoins]
    rw [powCoins_eq_pow R k, Nat.pow_succ, Nat.mul_comm]

/-- Project coordinate `i : Fin N` from a packed `N`-tuple of `Fin K` coins. -/
def tupleGet {K : Nat} : {N : Nat} → Fin (powCoins K N) → Fin N → Fin K
  | 0, _, i => nomatch i
  | _ + 1, ω, ⟨0, _⟩ => (finProdSplit ω).1
  | _ + 1, ω, ⟨i' + 1, hi⟩ => tupleGet (finProdSplit ω).2 ⟨i', Nat.lt_of_succ_lt_succ hi⟩

/-- Swap a target coin `t : Fin K` with coordinate `idx : Fin N` of `ω : Fin (powCoins K N)`,
returning the displaced coin paired with the updated tuple. -/
def tupleSwap {K : Nat} : {N : Nat} → Fin N → Fin K → Fin (powCoins K N) →
    Fin K × Fin (powCoins K N)
  | 0, idx, _, _ => nomatch idx
  | _ + 1, ⟨0, _⟩, t, ω =>
    let p := finProdSplit ω
    (p.1, finProdJoin t p.2)
  | _ + 1, ⟨i' + 1, hi⟩, t, ω =>
    let p := finProdSplit ω
    let res := tupleSwap ⟨i', Nat.lt_of_succ_lt_succ hi⟩ t p.2
    (res.1, finProdJoin p.1 res.2)

/-- `tupleSwap idx` is an exact involution on `Fin K × Fin (powCoins K N)`. -/
theorem tupleSwap_invol {K : Nat} :
    {N : Nat} → (idx : Fin N) → (t : Fin K) → (ω : Fin (powCoins K N)) →
    let res := tupleSwap idx t ω
    tupleSwap idx res.1 res.2 = (t, ω)
  | 0, idx, _, _ => nomatch idx
  | _ + 1, ⟨0, _⟩, t, ω => by
    dsimp only [tupleSwap]
    simp only [finProdSplit_join]
    exact Prod.ext rfl (finProdJoin_split ω)
  | _ + 1, ⟨i' + 1, hi⟩, t, ω => by
    dsimp only [tupleSwap]
    simp only [finProdSplit_join]
    have ih := tupleSwap_invol (K := K) ⟨i', Nat.lt_of_succ_lt_succ hi⟩ t (finProdSplit ω).2
    dsimp only at ih
    rw [Prod.mk.injEq] at ih
    exact Prod.ext ih.1 (by rw [ih.2]; exact finProdJoin_split ω)

/-- Coordinate reading after `tupleSwap idx t ω` sees `t` at `idx` and `tupleGet ω j` elsewhere. -/
theorem tupleGet_tupleSwap {K : Nat} :
    {N : Nat} → (idx : Fin N) → (t : Fin K) → (ω : Fin (powCoins K N)) → (j : Fin N) →
    tupleGet (tupleSwap idx t ω).2 j = (if j = idx then t else tupleGet ω j)
  | 0, idx, _, _, _ => nomatch idx
  | _ + 1, ⟨0, hi⟩, t, ω, ⟨0, hj⟩ => by
    have heq : (⟨0, hj⟩ : Fin _) = ⟨0, hi⟩ := Fin.ext rfl
    dsimp only [tupleSwap, tupleGet]
    simp [finProdSplit_join, heq]
  | _ + 1, ⟨0, hi⟩, t, ω, ⟨j' + 1, hj⟩ => by
    have hne : (⟨j' + 1, hj⟩ : Fin _) ≠ ⟨0, hi⟩ := fun e => Nat.succ_ne_zero j' (congrArg Fin.val e)
    dsimp only [tupleSwap, tupleGet]
    simp only [finProdSplit_join, ite_eq_right hne]
  | _ + 1, ⟨i' + 1, hi⟩, t, ω, ⟨0, hj⟩ => by
    have hne : (⟨0, hj⟩ : Fin _) ≠ ⟨i' + 1, hi⟩ := fun e => Nat.succ_ne_zero i' (congrArg Fin.val e).symm
    dsimp only [tupleSwap, tupleGet]
    simp only [finProdSplit_join, ite_eq_right hne]
  | _ + 1, ⟨i' + 1, hi⟩, t, ω, ⟨j' + 1, hj⟩ => by
    dsimp only [tupleSwap, tupleGet]
    simp only [finProdSplit_join]
    rw [tupleGet_tupleSwap ⟨i', Nat.lt_of_succ_lt_succ hi⟩ t (finProdSplit ω).2
        ⟨j', Nat.lt_of_succ_lt_succ hj⟩]
    by_cases he : j' = i'
    · subst he
      have h1 : (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin _) = ⟨j', Nat.lt_of_succ_lt_succ hi⟩ := Fin.ext rfl
      have h2 : (⟨j' + 1, hj⟩ : Fin _) = ⟨j' + 1, hi⟩ := Fin.ext rfl
      simp [h1, h2]
    · have h1 : (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin _) ≠ ⟨i', Nat.lt_of_succ_lt_succ hi⟩ :=
        fun e => he (congrArg Fin.val e)
      have h2 : (⟨j' + 1, hj⟩ : Fin _) ≠ ⟨i' + 1, hi⟩ :=
        fun e => he (Nat.succ.inj (congrArg Fin.val e))
      simp [h1, h2]

/-! ## 2. Polynomial Oracle Signatures, Coproducts, Free Monad & Lenses -/

/-- A multi-domain polynomial oracle signature: domain index `ι`, query payload `Ask i`, and
response fiber `Ans i`. -/
structure OracleSpec where
  ι   : Type
  Ask : ι → Type
  Ans : ι → Type

namespace OracleSpec

/-- Any dependent polynomial functor `(A, B : A → Type)` embeds as an `OracleSpec` indexed by `A`. -/
abbrev ofPFunctor (A : Type) (B : A → Type) : OracleSpec where
  ι   := A
  Ask := fun _ => Unit
  Ans := B

/-- Single-domain oracle signature `Q →ₒ R`. -/
abbrev single (Q R : Type) : OracleSpec where
  ι   := Unit
  Ask := fun _ => Q
  Ans := fun _ => R

/-- Coproduct of two oracle signatures (`spec₁ ⊕ₒ spec₂`). -/
abbrev sum (spec₁ spec₂ : OracleSpec) : OracleSpec where
  ι   := Sum spec₁.ι spec₂.ι
  Ask := fun
    | .inl i => spec₁.Ask i
    | .inr j => spec₂.Ask j
  Ans := fun
    | .inl i => spec₁.Ans i
    | .inr j => spec₂.Ans j

end OracleSpec

infixr:65 " ⊕ₒ " => OracleSpec.sum

/-- Canonical single-domain Random Oracle specification `Q →ₒ Fin R`. -/
abbrev roSpec (Q : Type) (R : Nat) : OracleSpec :=
  OracleSpec.single Q (Fin R)

/-- Canonical single-domain fair-coin specification `Unit →ₒ Bool`. -/
abbrev coinSpec : OracleSpec :=
  OracleSpec.single Unit Bool

/-- Free monad computation syntax tree over polynomial oracle signature `spec`. -/
inductive OracleComp (spec : OracleSpec) (α : Type) : Type where
  | pure  (val : α) : OracleComp spec α
  | query (dom : spec.ι) (ask : spec.Ask dom) (cont : spec.Ans dom → OracleComp spec α) : OracleComp spec α

namespace OracleComp

/-- Issue one oracle query in domain `dom` and return its response directly. -/
def queryOne {spec : OracleSpec} (dom : spec.ι) (ask : spec.Ask dom) : OracleComp spec (spec.Ans dom) :=
  .query dom ask .pure

/-- Sequential monadic bind on `OracleComp spec`. -/
def bind {spec : OracleSpec} {α β : Type} :
    OracleComp spec α → (α → OracleComp spec β) → OracleComp spec β
  | .pure a, k => k a
  | .query dom ask cont, k => .query dom ask (fun y => bind (cont y) k)

/-- Functorial post-processing on `OracleComp spec`. -/
def map {spec : OracleSpec} {α β : Type} (f : α → β) :
    OracleComp spec α → OracleComp spec β
  | .pure a => .pure (f a)
  | .query dom ask cont => .query dom ask (fun y => map f (cont y))

instance instMonad {spec : OracleSpec} : Monad (OracleComp spec) where
  pure := .pure
  bind := OracleComp.bind
  map  := OracleComp.map

theorem bind_pure_right {spec : OracleSpec} {α : Type} :
    (c : OracleComp spec α) → c.bind .pure = c
  | .pure _ => rfl
  | .query dom ask cont =>
    congrArg (OracleComp.query dom ask) (funext fun y => bind_pure_right (cont y))

theorem bind_assoc_law {spec : OracleSpec} {α β γ : Type}
    (c : OracleComp spec α) (f : α → OracleComp spec β) (g : β → OracleComp spec γ) :
    (c.bind f).bind g = c.bind (fun a => (f a).bind g) := by
  induction c with
  | pure _ => rfl
  | query dom ask cont ih =>
    exact congrArg (OracleComp.query dom ask) (funext ih)

theorem map_eq_bind_pure {spec : OracleSpec} {α β : Type}
    (f : α → β) (c : OracleComp spec α) :
    c.map f = c.bind (fun a => .pure (f a)) := by
  induction c with
  | pure _ => rfl
  | query dom ask cont ih =>
    exact congrArg (OracleComp.query dom ask) (funext ih)

end OracleComp

/-- A polynomial-functor effect lens `spec₁ → spec₂`: maps domains and queries forward, and translates
responses back along each query fiber. -/
structure Lens (spec₁ spec₂ : OracleSpec) where
  onDom  : spec₁.ι → spec₂.ι
  askMap : (i : spec₁.ι) → spec₁.Ask i → spec₂.Ask (onDom i)
  ansMap : (i : spec₁.ι) → spec₁.Ask i → spec₂.Ans (onDom i) → spec₁.Ans i

namespace Lens

abbrev id (spec : OracleSpec) : Lens spec spec where
  onDom  := fun i => i
  askMap := fun _ q => q
  ansMap := fun _ _ y => y

abbrev comp {spec₁ spec₂ spec₃ : OracleSpec} (ℓ₂ : Lens spec₂ spec₃) (ℓ₁ : Lens spec₁ spec₂) : Lens spec₁ spec₃ where
  onDom  := fun i => ℓ₂.onDom (ℓ₁.onDom i)
  askMap := fun i q => ℓ₂.askMap (ℓ₁.onDom i) (ℓ₁.askMap i q)
  ansMap := fun i q z => ℓ₁.ansMap i q (ℓ₂.ansMap (ℓ₁.onDom i) (ℓ₁.askMap i q) z)

abbrev inl (spec₁ spec₂ : OracleSpec) : Lens spec₁ (spec₁ ⊕ₒ spec₂) where
  onDom  := .inl
  askMap := fun _ q => q
  ansMap := fun _ _ y => y

abbrev inr (spec₁ spec₂ : OracleSpec) : Lens spec₂ (spec₁ ⊕ₒ spec₂) where
  onDom  := .inr
  askMap := fun _ q => q
  ansMap := fun _ _ y => y

end Lens

/-- A Cartesian effect lens: every fiberwise backward response map `ansMap i q` is an explicit
bijection, so lifting along the lens preserves uniform response distributions. -/
structure CartesianLens (spec₁ spec₂ : OracleSpec) extends Lens spec₁ spec₂ where
  ansInv    : (i : spec₁.ι) → spec₁.Ask i → spec₁.Ans i → spec₂.Ans (onDom i)
  left_inv  : ∀ i q y, ansInv i q (ansMap i q y) = y
  right_inv : ∀ i q x, ansMap i q (ansInv i q x) = x

namespace CartesianLens

def id (spec : OracleSpec) : CartesianLens spec spec where
  toLens    := Lens.id spec
  ansInv    := fun _ _ x => x
  left_inv  := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl

def comp {spec₁ spec₂ spec₃ : OracleSpec}
    (ℓ₂ : CartesianLens spec₂ spec₃) (ℓ₁ : CartesianLens spec₁ spec₂) : CartesianLens spec₁ spec₃ where
  toLens    := Lens.comp ℓ₂.toLens ℓ₁.toLens
  ansInv    := fun i q x => ℓ₂.ansInv (ℓ₁.onDom i) (ℓ₁.askMap i q) (ℓ₁.ansInv i q x)
  left_inv  := fun i q z => by
    dsimp [Lens.comp]
    rw [ℓ₁.left_inv, ℓ₂.left_inv]
  right_inv := fun i q x => by
    dsimp [Lens.comp]
    rw [ℓ₂.right_inv, ℓ₁.right_inv]

def inl (spec₁ spec₂ : OracleSpec) : CartesianLens spec₁ (spec₁ ⊕ₒ spec₂) where
  toLens    := Lens.inl spec₁ spec₂
  ansInv    := fun _ _ x => x
  left_inv  := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl

def inr (spec₁ spec₂ : OracleSpec) : CartesianLens spec₂ (spec₁ ⊕ₒ spec₂) where
  toLens    := Lens.inr spec₁ spec₂
  ansInv    := fun _ _ x => x
  left_inv  := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl

end CartesianLens

/-- Lift a computation over `spec₁` into `spec₂` along effect lens `ℓ`. -/
def OracleComp.liftLens {spec₁ spec₂ : OracleSpec} {α : Type} (ℓ : Lens spec₁ spec₂) :
    OracleComp spec₁ α → OracleComp spec₂ α
  | .pure a => .pure a
  | .query dom ask cont =>
    .query (ℓ.onDom dom) (ℓ.askMap dom ask) (fun y => (cont (ℓ.ansMap dom ask y)).liftLens ℓ)

theorem liftLens_bind {spec₁ spec₂ : OracleSpec} {α β : Type} (ℓ : Lens spec₁ spec₂)
    (c : OracleComp spec₁ α) (k : α → OracleComp spec₁ β) :
    (c.bind k).liftLens ℓ = (c.liftLens ℓ).bind (fun a => (k a).liftLens ℓ) := by
  induction c with
  | pure _ => rfl
  | query dom ask cont ih =>
    exact congrArg (OracleComp.query (ℓ.onDom dom) (ℓ.askMap dom ask)) (funext fun y => ih (ℓ.ansMap dom ask y))

theorem liftLens_comp {spec₁ spec₂ spec₃ : OracleSpec} {α : Type}
    (ℓ₂ : Lens spec₂ spec₃) (ℓ₁ : Lens spec₁ spec₂) (c : OracleComp spec₁ α) :
    (c.liftLens ℓ₁).liftLens ℓ₂ = c.liftLens (Lens.comp ℓ₂ ℓ₁) := by
  induction c with
  | pure _ => rfl
  | query dom ask cont ih =>
    exact congrArg (OracleComp.query _ _) (funext fun z => ih (ℓ₁.ansMap dom ask (ℓ₂.ansMap _ _ z)))

/-! ## 3. Explicit Decidable Per-Domain Query Budgets (`Budget spec`) -/

/-- Per-domain query cap `(i ↦ max_queries_on_i)` paired with total interaction step cap `steps`. -/
structure Budget (spec : OracleSpec) where
  perDom : spec.ι → Nat
  steps  : Nat

namespace Budget

def consume {spec : OracleSpec} [DecidableEq spec.ι] (b : Budget spec) (dom : spec.ι) : Budget spec where
  perDom := fun j => if j = dom then b.perDom dom - 1 else b.perDom j
  steps  := b.steps - 1

def add {spec : OracleSpec} (b₁ b₂ : Budget spec) : Budget spec where
  perDom := fun i => b₁.perDom i + b₂.perDom i
  steps  := b₁.steps + b₂.steps

def le {spec : OracleSpec} (b₁ b₂ : Budget spec) : Prop :=
  (∀ i, b₁.perDom i ≤ b₂.perDom i) ∧ b₁.steps ≤ b₂.steps

end Budget

/-- Inductive per-domain query budget judgment on `OracleComp spec α`. -/
inductive WithinBudget {spec : OracleSpec} {α : Type} [DecidableEq spec.ι] :
    Budget spec → OracleComp spec α → Prop where
  | pure (b : Budget spec) (a : α) : WithinBudget b (.pure a)
  | query {b : Budget spec} (dom : spec.ι) (ask : spec.Ask dom) (cont : spec.Ans dom → OracleComp spec α)
      (hSteps : 0 < b.steps) (hDom : 0 < b.perDom dom)
      (hCont : ∀ y : spec.Ans dom, WithinBudget (b.consume dom) (cont y)) :
      WithinBudget b (.query dom ask cont)

/-- Computable decidable budget checker over finite answer enumerations `enumAns`. -/
def withinBudgetBool {spec : OracleSpec} {α : Type} [DecidableEq spec.ι]
    (enumAns : (i : spec.ι) → List (spec.Ans i)) (b : Budget spec) : OracleComp spec α → Bool
  | .pure _ => true
  | .query dom _ cont =>
    if b.steps == 0 || b.perDom dom == 0 then false
    else (enumAns dom).all (fun y => withinBudgetBool enumAns (b.consume dom) (cont y))

theorem withinBudget_mono {spec : OracleSpec} {α : Type} [DecidableEq spec.ι]
    {b₁ b₂ : Budget spec} {c : OracleComp spec α}
    (hw : WithinBudget b₁ c) (hle : b₁.le b₂) : WithinBudget b₂ c := by
  induction hw generalizing b₂ with
  | pure _ a => exact .pure b₂ a
  | @query b dom ask _ hSteps hDom _ ih =>
    have hs₂ : 0 < b₂.steps := Nat.lt_of_lt_of_le hSteps hle.2
    have hd₂ : 0 < b₂.perDom dom := Nat.lt_of_lt_of_le hDom (hle.1 dom)
    refine .query dom ask _ hs₂ hd₂ (fun y => ih y ⟨fun j => ?_, ?_⟩)
    · dsimp [Budget.consume]
      by_cases hj : j = dom
      · subst hj; simp; have := hle.1 j; omega
      · simp [hj]; exact hle.1 j
    · dsimp [Budget.consume]; have := hle.2; omega

theorem withinBudget_bind {spec : OracleSpec} {α β : Type} [DecidableEq spec.ι]
    {b₁ b₂ : Budget spec} {c : OracleComp spec α} {k : α → OracleComp spec β}
    (hc : WithinBudget b₁ c) (hk : ∀ a, WithinBudget b₂ (k a)) :
    WithinBudget (b₁.add b₂) (c.bind k) := by
  induction hc with
  | pure b a =>
    exact withinBudget_mono (hk a) ⟨fun i => Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  | @query b dom ask cont hSteps hDom _ ih =>
    refine .query dom ask (fun y => (cont y).bind k)
      (by dsimp [Budget.add]; omega)
      (by dsimp [Budget.add]; omega)
      (fun y => withinBudget_mono (ih y) ⟨fun j => ?_, ?_⟩)
    · dsimp [Budget.add, Budget.consume]
      by_cases hj : j = dom
      · subst hj; simp; omega
      · simp [hj]
    · dsimp [Budget.add, Budget.consume]; omega

/-- Equivalence between computable `withinBudgetBool` and `WithinBudget` whenever `enumAns` covers
every fiber `spec.Ans i`. -/
theorem withinBudgetBool_iff_withinBudget {spec : OracleSpec} {α : Type} [DecidableEq spec.ι]
    (enumAns : (i : spec.ι) → List (spec.Ans i))
    (hCover : ∀ (i : spec.ι) (y : spec.Ans i), y ∈ enumAns i)
    (b : Budget spec) (c : OracleComp spec α) :
    withinBudgetBool enumAns b c = true ↔ WithinBudget b c := by
  induction c generalizing b with
  | pure a =>
    simp only [withinBudgetBool, true_iff]
    exact .pure b a
  | query dom ask cont ih =>
    constructor
    · intro h
      unfold withinBudgetBool at h
      by_cases hZero : (b.steps == 0 || b.perDom dom == 0) = true
      · rw [hZero] at h; cases h
      · simp only [hZero, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
        have hs : 0 < b.steps := by
          cases hs0 : b.steps
          · rw [hs0] at hZero; simp at hZero
          · omega
        have hd : 0 < b.perDom dom := by
          cases hd0 : b.perDom dom
          · rw [hd0] at hZero; simp at hZero
          · omega
        exact .query dom ask cont hs hd (fun y => (ih y (b.consume dom)).mp (h y (hCover dom y)))
    · intro hw
      cases hw with
      | query _ _ _ hSteps hDom hCont =>
        unfold withinBudgetBool
        have hNotZero : (b.steps == 0 || b.perDom dom == 0) = false := by
          cases hs : b.steps
          · rw [hs] at hSteps; omega
          · cases hd : b.perDom dom
            · rw [hd] at hDom; omega
            · rfl
        rw [hNotZero]
        simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
        intro y _
        exact (ih y (b.consume dom)).mpr (hCont y)

/-- Budget-enforcing handler: executes `c` only while per-domain and step budgets remain positive,
returning `none` the instant an adversary exceeds its declared budget. -/
def runWithBudget {spec : OracleSpec} {S α : Type} [DecidableEq spec.ι]
    (step : S → (i : spec.ι) → spec.Ask i → S × spec.Ans i) :
    Budget spec → S → OracleComp spec α → S × Option α
  | _, st, .pure a => (st, some a)
  | b, st, .query dom ask cont =>
    if b.steps == 0 || b.perDom dom == 0 then (st, none)
    else
      let (st', ans) := step st dom ask
      runWithBudget step (b.consume dom) st' (cont ans)

theorem runWithBudget_some_of_withinBudget {spec : OracleSpec} {S α : Type} [DecidableEq spec.ι]
    (step : S → (i : spec.ι) → spec.Ask i → S × spec.Ans i)
    {b : Budget spec} {c : OracleComp spec α} (hw : WithinBudget b c) (st : S) :
    (runWithBudget step b st c).2.isSome = true := by
  induction hw generalizing st with
  | pure _ _ => rfl
  | @query b dom ask _ hSteps hDom _ ih =>
    unfold runWithBudget
    have hNotZero : (b.steps == 0 || b.perDom dom == 0) = false := by
      cases hs : b.steps
      · rw [hs] at hSteps; omega
      · cases hd : b.perDom dom
        · rw [hd] at hDom; omega
        · rfl
    rw [hNotZero]
    exact ih (step st dom ask).2 (step st dom ask).1

/-! ## 4. Coupled Joint-Coin-Space Bad-Event Lemma (`tv_le_of_coupled_bad`) -/

private theorem countIn_vals_eq_qsum {α : Type} [DecidableEq α] (d : SampleDist α) (x : α) :
    countIn x d.vals = qsum d.card (fun i => if d.sample i = x then 1 else 0) := by
  unfold SampleDist.vals
  rw [countIn_map_eq_listSumNat, listSumNat_finRange]

private theorem joint_left_tv_zero {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α)
    (σ₁ : Fin (d₁.card * d₂.card) → Fin (d₁.card * d₂.card))
    (hσ₁ : Function.Injective σ₁) :
    (SampleDist.tv d₁
      ⟨d₁.card * d₂.card, Nat.mul_pos d₁.cardPos d₂.cardPos,
       fun u => d₁.sample (finProdSplit (σ₁ u)).1⟩).num = 0 := by
  apply counts_tv_zero
  intro x
  rw [countIn_vals_eq_qsum, countIn_vals_eq_qsum]
  dsimp only
  rw [qsum_perm (d₁.card * d₂.card)
        (fun u => if d₁.sample (finProdSplit u).1 = x then 1 else 0) σ₁ hσ₁,
      qsum_mul_prod]
  simp only [finProdSplit_join, qsum_const]
  rw [qsum_mul_left]
  calc
    qsum d₁.card (fun i => if d₁.sample i = x then 1 else 0) * (d₁.card * d₂.card)
      = qsum d₁.card (fun i => if d₁.sample i = x then 1 else 0) * (d₂.card * d₁.card) := by
        rw [Nat.mul_comm d₁.card d₂.card]
    _ = d₂.card * qsum d₁.card (fun i => if d₁.sample i = x then 1 else 0) * d₁.card := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ d₂.card]

private theorem joint_right_tv_zero {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α)
    (σ₂ : Fin (d₁.card * d₂.card) → Fin (d₁.card * d₂.card))
    (hσ₂ : Function.Injective σ₂) :
    (SampleDist.tv
      ⟨d₁.card * d₂.card, Nat.mul_pos d₁.cardPos d₂.cardPos,
       fun u => d₂.sample (finProdSplit (σ₂ u)).2⟩
      d₂).num = 0 := by
  apply counts_tv_zero
  intro x
  rw [countIn_vals_eq_qsum, countIn_vals_eq_qsum]
  dsimp only
  rw [qsum_perm (d₁.card * d₂.card)
        (fun u => if d₂.sample (finProdSplit u).2 = x then 1 else 0) σ₂ hσ₂,
      qsum_mul_prod]
  simp only [finProdSplit_join, qsum_const]
  rw [← Nat.mul_assoc, Nat.mul_comm d₁.card (qsum d₂.card _), Nat.mul_assoc]

/-- **Coupled Joint-Coin-Space Bad-Event Lemma (`tv_le_of_coupled_bad`).**
Bounds the total variation distance between two distributions `d₁` and `d₂` of *arbitrary*
(possibly distinct) coin cardinalities `d₁.card` and `d₂.card` via any marginal-preserving coupling
`(σ₁, σ₂)` over their joint product space `Fin (d₁.card * d₂.card)`. -/
theorem tv_le_of_coupled_bad {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α)
    (σ₁ σ₂ : Fin (d₁.card * d₂.card) → Fin (d₁.card * d₂.card))
    (hσ₁ : Function.Injective σ₁) (hσ₂ : Function.Injective σ₂)
    (bad : Fin (d₁.card * d₂.card) → Bool)
    (hAgree : ∀ u : Fin (d₁.card * d₂.card), bad u = false →
      d₁.sample (finProdSplit (σ₁ u)).1 = d₂.sample (finProdSplit (σ₂ u)).2) :
    QProb.le (SampleDist.tv d₁ d₂)
      ⟨countBadFin (d₁.card * d₂.card) bad, d₁.card * d₂.card,
       Nat.mul_pos d₁.cardPos d₂.cardPos⟩ := by
  have hPos := Nat.mul_pos d₁.cardPos d₂.cardPos
  have hL := joint_left_tv_zero d₁ d₂ σ₁ hσ₁
  have hR := joint_right_tv_zero d₁ d₂ σ₂ hσ₂
  have hMid := tv_le_of_bad (d₁.card * d₂.card) hPos
    (fun u => d₁.sample (finProdSplit (σ₁ u)).1)
    (fun u => d₂.sample (finProdSplit (σ₂ u)).2)
    bad hAgree
  exact sampleDist_tv_le_of_zero_left hL (sampleDist_tv_le_of_zero_right hR hMid)

/-- Direct bridge from `ProbabilisticRelationalHoare.PrhlCoupling` (at `R = Eq`) into
`SampleDist.tv`, over arbitrary distinct coin spaces `d₁.card` and `d₂.card`. -/
theorem tv_le_of_prhl_coupling {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α) {eps_num : Nat}
    (hc : PrhlCoupling d₁.card d₂.card d₁.sample d₂.sample Eq eps_num) :
    QProb.le (SampleDist.tv d₁ d₂)
      ⟨eps_num, d₁.card * d₂.card, Nat.mul_pos d₁.cardPos d₂.cardPos⟩ := by
  rcases hc with ⟨σ₁, σ₂, bad, hσ₁, hσ₂, hEq, hBad⟩
  have hCoupled := tv_le_of_coupled_bad d₁ d₂ σ₁ σ₂ hσ₁ hσ₂ bad hEq
  refine QProb.le_trans hCoupled ?_
  unfold QProb.le
  exact Nat.mul_le_mul_right _ hBad

/-! ## 5. Stateful Handlers, Uniform Interpretation & Cartesian Lens Law -/

/-- A finite-coin stateful query handler interpreting `OracleComp spec α` into `SampleDist α`. -/
structure StatefulHandler (spec : OracleSpec) (S : Type) where
  coins    : Nat
  coinsPos : 0 < coins
  init     : Fin coins → S
  handle   : S → (i : spec.ι) → spec.Ask i → S × spec.Ans i

namespace StatefulHandler

/-- Run `c : OracleComp spec α` deterministically from handler state `st`. -/
def runFrom {spec : OracleSpec} {S α : Type} (H : StatefulHandler spec S) :
    S → OracleComp spec α → S × α
  | st, .pure a => (st, a)
  | st, .query dom ask cont =>
    let (st', y) := H.handle st dom ask
    H.runFrom st' (cont y)

/-- Induced output `SampleDist α` of `c` under handler `H`. -/
def evalDist {spec : OracleSpec} {S α : Type} (H : StatefulHandler spec S)
    (c : OracleComp spec α) : SampleDist α where
  card    := H.coins
  cardPos := H.coinsPos
  sample  := fun ω => (H.runFrom (H.init ω) c).2

/-- Coproduct handler `H₁ ⊕ₕ H₂` on `spec₁ ⊕ₒ spec₂` with independent coins. -/
def sum {spec₁ spec₂ : OracleSpec} {S₁ S₂ : Type}
    (H₁ : StatefulHandler spec₁ S₁) (H₂ : StatefulHandler spec₂ S₂) :
    StatefulHandler (spec₁ ⊕ₒ spec₂) (S₁ × S₂) where
  coins    := H₁.coins * H₂.coins
  coinsPos := Nat.mul_pos H₁.coinsPos H₂.coinsPos
  init     := fun ω =>
    let p := finProdSplit ω
    (H₁.init p.1, H₂.init p.2)
  handle   := fun (s₁, s₂) dom ask =>
    match dom, ask with
    | .inl i, q =>
      let (s₁', y) := H₁.handle s₁ i q
      ((s₁', s₂), y)
    | .inr j, q =>
      let (s₂', y) := H₂.handle s₂ j q
      ((s₁, s₂'), y)

/-- Transcript-logging combinator recording every `(dom, query, response)` triple. -/
def withLogging {spec : OracleSpec} {S : Type} (H : StatefulHandler spec S) :
    StatefulHandler spec (S × List ((i : spec.ι) × spec.Ask i × spec.Ans i)) where
  coins    := H.coins
  coinsPos := H.coinsPos
  init     := fun ω => (H.init ω, [])
  handle   := fun (st, log) dom ask =>
    let (st', ans) := H.handle st dom ask
    ((st', ⟨dom, ask, ans⟩ :: log), ans)

end StatefulHandler

/-- Bijective uniform `Fin R` fiber encoding for every domain of `spec`. -/
structure UniformInterp (spec : OracleSpec) (R : Nat) where
  rPos      : 0 < R
  sample    : (i : spec.ι) → Fin R → spec.Ans i
  inv       : (i : spec.ι) → spec.Ans i → Fin R
  left_inv  : ∀ i r, inv i (sample i r) = r
  right_inv : ∀ i y, sample i (inv i y) = y

/-- Evaluate `c : OracleComp spec α` of step depth at most `k` by drawing a fresh `Fin R` coin at
each query node. -/
def evalUniformAux {spec : OracleSpec} {R : Nat} {α : Type} (U : UniformInterp spec R) :
    (k : Nat) → OracleComp spec α → Fin (powCoins R k) → α
  | _, .pure a, _ => a
  | 0, .query dom _ cont, ω =>
    evalUniformAux U 0 (cont (U.sample dom ⟨0, U.rPos⟩)) ω
  | k + 1, .query dom _ cont, ω =>
    let p := finProdSplit ω
    evalUniformAux U k (cont (U.sample dom p.1)) p.2

/-- Distribution of `c` under `k`-step uniform oracle sampling. -/
def evalUniformDist {spec : OracleSpec} {R : Nat} {α : Type} (U : UniformInterp spec R)
    (k : Nat) (c : OracleComp spec α) : SampleDist α where
  card    := powCoins R k
  cardPos := powCoins_pos U.rPos k
  sample  := evalUniformAux U k c

private def liftCoinMap {spec₁ spec₂ : OracleSpec} {R : Nat} {α : Type}
    (U₁ : UniformInterp spec₁ R) (U₂ : UniformInterp spec₂ R) (ℓ : CartesianLens spec₁ spec₂) :
    (k : Nat) → OracleComp spec₁ α → Fin (powCoins R k) → Fin (powCoins R k)
  | 0, _, ω => ω
  | _ + 1, .pure _, ω => ω
  | k + 1, .query dom ask cont, ω =>
    let p := finProdSplit ω
    let r' := U₂.inv (ℓ.onDom dom) (ℓ.ansInv dom ask (U₁.sample dom p.1))
    let tl' := liftCoinMap U₁ U₂ ℓ k (cont (U₁.sample dom p.1)) p.2
    finProdJoin r' tl'

private def liftCoinInv {spec₁ spec₂ : OracleSpec} {R : Nat} {α : Type}
    (U₁ : UniformInterp spec₁ R) (U₂ : UniformInterp spec₂ R) (ℓ : CartesianLens spec₁ spec₂) :
    (k : Nat) → OracleComp spec₁ α → Fin (powCoins R k) → Fin (powCoins R k)
  | 0, _, ω => ω
  | _ + 1, .pure _, ω => ω
  | k + 1, .query dom ask cont, ω' =>
    let p := finProdSplit ω'
    let y₁ := ℓ.ansMap dom ask (U₂.sample (ℓ.onDom dom) p.1)
    let r := U₁.inv dom y₁
    let tl := liftCoinInv U₁ U₂ ℓ k (cont y₁) p.2
    finProdJoin r tl

private theorem liftCoinInv_map {spec₁ spec₂ : OracleSpec} {R : Nat} {α : Type}
    (U₁ : UniformInterp spec₁ R) (U₂ : UniformInterp spec₂ R) (ℓ : CartesianLens spec₁ spec₂) :
    (k : Nat) → (c : OracleComp spec₁ α) → (ω : Fin (powCoins R k)) →
    liftCoinInv U₁ U₂ ℓ k c (liftCoinMap U₁ U₂ ℓ k c ω) = ω
  | 0, _, _ => rfl
  | _ + 1, .pure _, _ => rfl
  | k + 1, .query dom ask cont, ω => by
    dsimp only [liftCoinMap, liftCoinInv]
    simp only [finProdSplit_join, U₂.right_inv, ℓ.right_inv, U₁.left_inv]
    rw [liftCoinInv_map U₁ U₂ ℓ k (cont (U₁.sample dom (finProdSplit ω).1)) (finProdSplit ω).2]
    exact finProdJoin_split ω

private theorem liftCoinMap_inv {spec₁ spec₂ : OracleSpec} {R : Nat} {α : Type}
    (U₁ : UniformInterp spec₁ R) (U₂ : UniformInterp spec₂ R) (ℓ : CartesianLens spec₁ spec₂) :
    (k : Nat) → (c : OracleComp spec₁ α) → (ω' : Fin (powCoins R k)) →
    liftCoinMap U₁ U₂ ℓ k c (liftCoinInv U₁ U₂ ℓ k c ω') = ω'
  | 0, _, _ => rfl
  | _ + 1, .pure _, _ => rfl
  | k + 1, .query dom ask cont, ω' => by
    dsimp only [liftCoinMap, liftCoinInv]
    simp only [finProdSplit_join, U₁.right_inv]
    rw [liftCoinMap_inv U₁ U₂ ℓ k _ (finProdSplit ω').2, ℓ.left_inv, U₂.left_inv]
    exact finProdJoin_split ω'

private theorem evalUniformAux_liftCartesian {spec₁ spec₂ : OracleSpec} {R : Nat} {α : Type}
    [DecidableEq spec₁.ι]
    (U₁ : UniformInterp spec₁ R) (U₂ : UniformInterp spec₂ R) (ℓ : CartesianLens spec₁ spec₂) :
    (k : Nat) → {b : Budget spec₁} → (c : OracleComp spec₁ α) →
    WithinBudget b c → b.steps ≤ k → (ω : Fin (powCoins R k)) →
    evalUniformAux U₂ k (c.liftLens ℓ.toLens) (liftCoinMap U₁ U₂ ℓ k c ω) =
      evalUniformAux U₁ k c ω
  | 0, _, .pure _, _, _, _ => rfl
  | 0, _, .query _ _ _, .query _ _ _ hSteps _ _, hle, _ => by omega
  | _ + 1, _, .pure _, _, _, _ => rfl
  | k + 1, _, .query dom ask cont, .query _ _ _ hSteps _ hCont, hle, ω => by
    dsimp only [OracleComp.liftLens, liftCoinMap, evalUniformAux]
    simp only [finProdSplit_join, U₂.right_inv, ℓ.right_inv]
    exact evalUniformAux_liftCartesian U₁ U₂ ℓ k (cont (U₁.sample dom (finProdSplit ω).1))
      (hCont _) (by dsimp [Budget.consume]; omega) (finProdSplit ω).2

/-- **Cartesian Lens Distribution Preservation (`evalUniform_liftCartesian_tv_zero`).**
Lifting any budgeted computation `c : OracleComp spec₁ α` along a `CartesianLens spec₁ spec₂` preserves its
uniform output distribution at total variation distance `0` (VCVio Proposition 5.1). -/
theorem evalUniform_liftCartesian_tv_zero {spec₁ spec₂ : OracleSpec} {R : Nat} {α : Type}
    [DecidableEq spec₁.ι] [DecidableEq α]
    (U₁ : UniformInterp spec₁ R) (U₂ : UniformInterp spec₂ R) (ℓ : CartesianLens spec₁ spec₂)
    {b : Budget spec₁} {k : Nat} (c : OracleComp spec₁ α)
    (hw : WithinBudget b c) (hk : b.steps ≤ k) :
    (SampleDist.tv (evalUniformDist U₁ k c)
      (evalUniformDist U₂ k (c.liftLens ℓ.toLens))).num = 0 :=
  sampleDist_tv_zero_of_bijection
    (evalUniformDist U₁ k c)
    (evalUniformDist U₂ k (c.liftLens ℓ.toLens))
    rfl
    (liftCoinMap U₁ U₂ ℓ k c)
    (liftCoinInv U₁ U₂ ℓ k c)
    (liftCoinInv_map U₁ U₂ ℓ k c)
    (liftCoinMap_inv U₁ U₂ ℓ k c)
    (evalUniformAux_liftCartesian U₁ U₂ ℓ k c hw hk)

/-- Uniform fair-coin interpretation `Fin 2 ≃ Bool` on `coinSpec`. -/
def coinUniformInterp : UniformInterp coinSpec 2 where
  rPos      := by decide
  sample    := fun _ i => i.val == 1
  inv       := fun _ b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv  := fun _ ⟨v, hv⟩ => by
    apply Fin.ext
    match v with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  right_inv := fun _ b => by cases b <;> rfl

/-- **Refusal `#tooth` (`tooth_nonCartesian_lens_breaks_tv_zero`).**
A non-Cartesian lens that collapses fiber answers (`Bool → true`) strictly breaks distribution
preservation: total variation distance jumps from `0` to `1 / 2` (`num * 2 = den`). -/
#tooth tooth_nonCartesian_lens_breaks_tv_zero :
    let badLens : Lens coinSpec coinSpec := ⟨id, fun _ q => q, fun _ _ _ => true⟩
    let c : OracleComp coinSpec Bool := OracleComp.queryOne () ()
    let dOrig := evalUniformDist coinUniformInterp 1 c
    let dLift := evalUniformDist coinUniformInterp 1 (c.liftLens badLens)
    (SampleDist.tv dLift dOrig).num * 2 = (SampleDist.tv dLift dOrig).den ∧
    (SampleDist.tv dLift dOrig).num ≠ 0 := by
  dsimp only
  have hHalf : (SampleDist.tv
      (evalUniformDist coinUniformInterp 1
        ((OracleComp.queryOne () ()).liftLens ⟨id, fun _ q => q, fun _ _ _ => true⟩))
      (evalUniformDist coinUniformInterp 1 (OracleComp.queryOne () ()))).num * 2 =
    (SampleDist.tv
      (evalUniformDist coinUniformInterp 1
        ((OracleComp.queryOne () ()).liftLens ⟨id, fun _ q => q, fun _ _ _ => true⟩))
      (evalUniformDist coinUniformInterp 1 (OracleComp.queryOne () ()))).den := by
    apply sampleDist_tv_half
    · intro _; rfl
    · decide
  refine ⟨hHalf, ?_⟩
  intro hZero
  rw [hZero, Nat.zero_mul] at hHalf
  exact Nat.ne_of_gt
    (SampleDist.tv
      (evalUniformDist coinUniformInterp 1
        ((OracleComp.queryOne () ()).liftLens ⟨id, fun _ q => q, fun _ _ _ => true⟩))
      (evalUniformDist coinUniformInterp 1 (OracleComp.queryOne () ()))).denPos
    hHalf.symm

/-! ## 6. Lazy-Sampling Random Oracle (`lazyRoRun`) & Adaptive Bad-Event Union Bounds -/

/-- Cached random-oracle table mapping previously queried inputs `Q` to `Fin R`. -/
abbrev RoTable (Q : Type) (R : Nat) := List (Q × Fin R)

/-- Look up `x : Q` in `tab : RoTable Q R`. -/
def roLookup {Q : Type} [DecidableEq Q] {R : Nat} (x : Q) : RoTable Q R → Option (Fin R)
  | [] => none
  | (k, v) :: rest => if x = k then some v else roLookup x rest

theorem roLookup_some_mem {Q : Type} [DecidableEq Q] {R : Nat} {x : Q} {y : Fin R} :
    {tab : RoTable Q R} → roLookup x tab = some y → (x, y) ∈ tab
  | [], h => nomatch h
  | (k, v) :: rest, h => by
    unfold roLookup at h
    by_cases hxk : x = k
    · subst hxk; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact .head _
    · simp only [hxk, ↓reduceIte] at h; exact .tail _ (roLookup_some_mem h)

theorem roLookup_none_not_mem {Q : Type} [DecidableEq Q] {R : Nat} {x : Q} :
    {tab : RoTable Q R} → roLookup x tab = none → ∀ y : Fin R, (x, y) ∉ tab
  | [], _, _, hm => nomatch hm
  | (k, v) :: rest, h, y, hm => by
    unfold roLookup at h
    by_cases hxk : x = k
    · subst hxk; simp at h
    · simp only [hxk, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with heq | htl
      · exact hxk (congrArg Prod.fst heq)
      · exact roLookup_none_not_mem h y htl

/-- Lazy-sampling Random Oracle execution over `Fin (powCoins R k)` coins: repeated queries return
cached responses, while fresh queries consume the next independent `Fin R` coin. -/
def lazyRoRun {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R) :
    (k : Nat) → OracleComp (roSpec Q R) α → RoTable Q R → Fin (powCoins R k) → RoTable Q R × α
  | _, .pure a, tab, _ => (tab, a)
  | 0, .query () x cont, tab, ω =>
    match roLookup x tab with
    | some y => lazyRoRun hR 0 (cont y) tab ω
    | none   => lazyRoRun hR 0 (cont ⟨0, hR⟩) ((x, ⟨0, hR⟩) :: tab) ω
  | k + 1, .query () x cont, tab, ω =>
    let p := finProdSplit ω
    match roLookup x tab with
    | some y => lazyRoRun hR k (cont y) tab p.2
    | none   => lazyRoRun hR k (cont p.1) ((x, p.1) :: tab) p.2

/-- Output and final `RoTable` distribution of `c` under `k`-budget lazy RO sampling. -/
def lazyRoDist {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (k : Nat) (c : OracleComp (roSpec Q R) α) : SampleDist (RoTable Q R × α) where
  card    := powCoins R k
  cardPos := powCoins_pos hR k
  sample  := lazyRoRun hR k c []

/-- Whether value `y` already appears as a digest in `tab`. -/
def roHasVal {Q : Type} {R : Nat} (y : Fin R) : RoTable Q R → Bool
  | [] => false
  | (_, v) :: rest => (v == y) || roHasVal y rest

/-- Located collision indicator on `tab`: two distinct queried inputs share a digest in `tab`. -/
def roCollision {Q : Type} [DecidableEq Q] {R : Nat} : RoTable Q R → Bool
  | [] => false
  | (x, y) :: rest =>
    (rest.any fun p => decide (p.1 ≠ x ∧ p.2 = y)) || roCollision rest

/-- `ZeroBlock` bad-event indicator: some queried input in `tab` received the zero digest `0`. -/
def roZeroHit {Q : Type} {R : Nat} (tab : RoTable Q R) : Bool :=
  tab.any fun p => p.2.val == 0

/-- Round-by-round Fiat-Shamir bad-event indicator: some queried `(x, y) ∈ tab` satisfies
`rbrBad x y = true` (e.g., `y` falls in the degree-`d` polynomial root set fixed by transcript `x`). -/
def roRbrHit {Q : Type} {R : Nat} (rbrBad : Q → Fin R → Bool) (tab : RoTable Q R) : Bool :=
  tab.any fun p => rbrBad p.1 p.2

/-- **Located Collision Characterization (`roCollision_iff_collisionIn`).**
For any table with distinct keys (as maintained by `lazyRoRun`), `roCollision tab = true` holds
if and only if `Dsig.CollisionIn` holds over the finite logged entries `tab` (mapping `p ↦ p.2`). -/
theorem roCollision_iff_collisionIn {Q : Type} [DecidableEq Q] {R : Nat}
    (tab : RoTable Q R) (hDistinctKeys : ∀ p₁ ∈ tab, ∀ p₂ ∈ tab, p₁.1 = p₂.1 → p₁ = p₂) :
    roCollision tab = true ↔ CollisionIn (fun p : Q × Fin R => p.2) tab := by
  induction tab with
  | nil =>
    simp only [roCollision, Bool.false_eq_true, false_iff]
    exact CollisionIn.not_nil
  | cons hd rest ih =>
    rcases hd with ⟨x, y⟩
    have hRestKeys : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest, p₁.1 = p₂.1 → p₁ = p₂ :=
      fun p₁ h₁ p₂ h₂ => hDistinctKeys p₁ (.tail _ h₁) p₂ (.tail _ h₂)
    simp only [roCollision, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨p, hp, hne, heq⟩ | hRest)
      · exact ⟨p, .tail _ hp, (x, y), .head _, fun e => hne (congrArg Prod.fst e), heq⟩
      · exact ((ih hRestKeys).mp hRest).cons (x, y)
    · rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
      rcases List.mem_cons.mp hp₁ with rfl | h₁ <;> rcases List.mem_cons.mp hp₂ with rfl | h₂
      · exact absurd rfl hne
      · refine Or.inl ⟨p₂, h₂, fun hk => hne (hDistinctKeys _ (.head _) p₂ (.tail _ h₂) hk.symm), heq.symm⟩
      · refine Or.inl ⟨p₁, h₁, fun hk => hne (hDistinctKeys p₁ (.tail _ h₁) _ (.head _) hk), heq⟩
      · exact Or.inr ((ih hRestKeys).mpr ⟨p₁, h₁, p₂, h₂, hne, heq⟩)

/-! ### Step-by-step adaptive RBR-FS, `ZeroBlock` & Birthday Collision Counting -/

/-- Recursive RBR bad-coin bound `k * d * R ^ (k - 1)` over `powCoins R k`. -/
def rbrCoinBound (R d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => d * powCoins R k + R * rbrCoinBound R d k

theorem rbrCoinBound_closed (R d : Nat) :
    (k : Nat) → rbrCoinBound R d k * R = (k * d) * powCoins R k
  | 0 => by simp [rbrCoinBound]
  | k + 1 => by
    dsimp [rbrCoinBound, powCoins]
    calc
      (d * powCoins R k + R * rbrCoinBound R d k) * R
        = d * (R * powCoins R k) + R * (rbrCoinBound R d k * R) := by
          rw [Nat.add_mul, Nat.mul_assoc d, Nat.mul_comm (powCoins R k) R, Nat.mul_assoc R]
      _ = d * (R * powCoins R k) + R * ((k * d) * powCoins R k) := by
          rw [rbrCoinBound_closed R d k]
      _ = (k * d + d) * (R * powCoins R k) := by
          rw [Nat.add_mul, Nat.mul_comm d (R * powCoins R k),
              ← Nat.mul_assoc R (k * d), Nat.mul_comm R (k * d), Nat.mul_assoc (k * d) R]
          omega
      _ = ((k + 1) * d) * (R * powCoins R k) := by
          rw [Nat.succ_mul]

private theorem lazyRo_rbr_aux {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (rbrBad : Q → Fin R → Bool) (d : Nat)
    (hDeg : ∀ x : Q, countBadFin R (rbrBad x) ≤ d) :
    (k : Nat) → {b : Budget (roSpec Q R)} → (c : OracleComp (roSpec Q R) α) →
    WithinBudget b c → b.perDom () ≤ k →
    (tab : RoTable Q R) → roRbrHit rbrBad tab = false →
    countBadFin (powCoins R k) (fun ω => roRbrHit rbrBad (lazyRoRun hR k c tab ω).1) ≤
      rbrCoinBound R d k
  | 0, _, .pure _, _, _, tab, hGood => by
    unfold countBadFin countBad lazyRoRun
    simp [qsum, hGood, rbrCoinBound]
  | 0, _, .query () _ _, .query _ _ _ _ hDom _, hle, _, _ => by omega
  | k + 1, _, .pure _, _, _, tab, hGood => by
    unfold countBadFin countBad lazyRoRun
    simp [hGood]
  | k + 1, b, .query () x cont, .query _ _ _ _ _ hCont, hle, tab, hGood => by
    have hk : (b.consume ()).perDom () ≤ k := by dsimp [Budget.consume]; omega
    unfold countBadFin countBad
    simp only [id_eq]
    rw [qsum_mul_prod]
    cases hLook : roLookup x tab with
    | some y =>
      have hStep : qsum R (fun r =>
            qsum (powCoins R k) (fun tl =>
              if roRbrHit rbrBad (lazyRoRun hR (k + 1) (.query () x cont) tab (finProdJoin r tl)).1
              then 1 else 0)) ≤
          qsum R (fun _ => rbrCoinBound R d k) := by
        apply qsum_le_qsum; intro r
        simp only [lazyRoRun, finProdSplit_join, hLook]
        exact lazyRo_rbr_aux hR rbrBad d hDeg k (cont y) (hCont y) hk tab hGood
      rw [qsum_const] at hStep
      dsimp [rbrCoinBound]
      omega
    | none =>
      have hStep : qsum R (fun r =>
            qsum (powCoins R k) (fun tl =>
              if roRbrHit rbrBad (lazyRoRun hR (k + 1) (.query () x cont) tab (finProdJoin r tl)).1
              then 1 else 0)) ≤
          qsum R (fun r => (if rbrBad x r then 1 else 0) * powCoins R k + rbrCoinBound R d k) := by
        apply qsum_le_qsum; intro r
        simp only [lazyRoRun, finProdSplit_join, hLook]
        cases hbr : rbrBad x r
        · have hTab' : roRbrHit rbrBad ((x, r) :: tab) = false := by
            simp [roRbrHit] at hGood ⊢
            exact ⟨hbr, hGood⟩
          have ih := lazyRo_rbr_aux hR rbrBad d hDeg k (cont r) (hCont r) hk ((x, r) :: tab) hTab'
          unfold countBadFin countBad at ih
          simpa using ih
        · have hCap := count_le (powCoins R k) id
            (fun tl => roRbrHit rbrBad (lazyRoRun hR k (cont r) ((x, r) :: tab) tl).1) id
          unfold count at hCap
          simp only [id_eq] at hCap
          simp only [↓reduceIte, Nat.one_mul]
          omega
      rw [qsum_add, qsum_mul_right, qsum_const] at hStep
      have hBadR : qsum R (fun r => if rbrBad x r then 1 else 0) ≤ d := hDeg x
      have hMul := Nat.mul_le_mul_right (powCoins R k) hBadR
      dsimp [rbrCoinBound]
      omega

/-- **Adaptive Round-by-Round Fiat-Shamir Bad-Event Bound (`lazyRo_rbr_fs_count_le`).**
For any adaptive computation `c` making at most `q` Random Oracle queries (`WithinBudget`) and any
per-query RBR failure predicate of weight at most `d` out of `R`, at most `(q * d) / R` of the
`R ^ q` oracle tapes trigger an RBR bad challenge. -/
theorem lazyRo_rbr_fs_count_le {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (rbrBad : Q → Fin R → Bool) (d q : Nat)
    (hDeg : ∀ x : Q, countBadFin R (rbrBad x) ≤ d)
    {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q) :
    countBadFin (powCoins R q) (fun ω => roRbrHit rbrBad (lazyRoRun hR q c [] ω).1) * R ≤
      (q * d) * powCoins R q := by
  have h1 := lazyRo_rbr_aux hR rbrBad d hDeg q c hw hq [] rfl
  have h2 := Nat.mul_le_mul_right R h1
  rwa [rbrCoinBound_closed] at h2

private theorem countBad_eqVal_le_one {R : Nat} (v : Fin R) :
    countBadFin R (fun r : Fin R => v == r) ≤ 1 := by
  induction R with
  | zero => exact nomatch v
  | succ m ih =>
    unfold countBadFin countBad
    simp only [id_eq, qsum]
    by_cases hLast : v = Fin.last m
    · subst hLast
      have hZero : qsum m (fun i : Fin m => if (Fin.last m == i.castSucc) = true then 1 else 0) = 0 := by
        rw [← Nat.mul_zero m, ← qsum_const m 0]
        apply qsum_congr; intro i
        have hne : Fin.last m ≠ i.castSucc := fun e => by
          have hv := congrArg Fin.val e; dsimp [Fin.last] at hv; have := i.isLt; omega
        simp [beq_eq_false_iff_ne.mpr hne]
      rw [hZero]
      simp
    · have hlt : v.val < m := by
        have := v.isLt
        by_cases h : v.val < m
        · exact h
        · exfalso; apply hLast; exact Fin.ext (by dsimp [Fin.last]; omega)
      let v₀ : Fin m := ⟨v.val, hlt⟩
      have hHead : qsum m (fun i : Fin m => if (v == i.castSucc) = true then 1 else 0) =
          countBadFin m (fun i : Fin m => v₀ == i) := by
        unfold countBadFin countBad
        apply qsum_congr; intro i
        by_cases he : v₀ = i
        · have hv : v = i.castSucc := Fin.ext (by have := congrArg Fin.val he; simpa [v₀] using this)
          simp [he, hv]
        · have hv : v ≠ i.castSucc := fun e => he (Fin.ext (by have := congrArg Fin.val e; simpa [v₀] using this))
          simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hv]
      rw [hHead]
      have hFalse : (v == Fin.last m) = false := beq_eq_false_iff_ne.mpr hLast
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih v₀

private theorem countBad_zeroVal_le_one {R : Nat} :
    countBadFin R (fun y : Fin R => y.val == 0) ≤ 1 := by
  cases R with
  | zero => simp [countBadFin, countBad, qsum]
  | succ m =>
    have hEq : (fun y : Fin (m + 1) => y.val == 0) =
        (fun y : Fin (m + 1) => (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) == y) := by
      funext y
      cases h : y.val with
      | zero =>
        have hy0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = y := Fin.ext h.symm
        rw [hy0]; simp
      | succ k =>
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ y :=
          fun e => Nat.noConfusion (h.symm.trans (congrArg Fin.val e).symm)
        rw [beq_eq_false_iff_ne.mpr hne]; rfl
    rw [hEq]
    exact countBad_eqVal_le_one ⟨0, Nat.zero_lt_succ m⟩

/-- **Adaptive `ZeroBlock` Hit Bound (`lazyRo_zeroBlock_count_le`).**
Any adaptive computation `c` making at most `q` RO queries hits the zero digest `0 ∈ Fin R` on at
most `q / R` of the `R ^ q` coins. -/
theorem lazyRo_zeroBlock_count_le {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (q : Nat) {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q) :
    countBadFin (powCoins R q) (fun ω => roZeroHit (lazyRoRun hR q c [] ω).1) * R ≤
      q * powCoins R q := by
  have h := lazyRo_rbr_fs_count_le hR (fun _ (y : Fin R) => y.val == 0) 1 q
    (fun _ => countBad_zeroVal_le_one) c hw hq
  simpa [roZeroHit, roRbrHit] using h

/-- Recursive adaptive birthday collision coin bound starting from `m` distinct cached entries. -/
def collCoinBound (R : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | m, k + 1 => m * powCoins R k + R * collCoinBound R (m + 1) k

theorem collCoinBound_mono_m (R : Nat) :
    (k m : Nat) → collCoinBound R m k ≤ collCoinBound R (m + 1) k
  | 0, _ => Nat.le_refl 0
  | k + 1, m => by
    dsimp only [collCoinBound]
    have ih := collCoinBound_mono_m R k (m + 1)
    have h1 : m * powCoins R k ≤ (m + 1) * powCoins R k :=
      Nat.mul_le_mul_right _ (Nat.le_succ m)
    have h2 : R * collCoinBound R (m + 1) k ≤ R * collCoinBound R (m + 1 + 1) k :=
      Nat.mul_le_mul_left R ih
    exact Nat.add_le_add h1 h2

private theorem lin_comb_factor (a b R P : Nat) :
    a * (R * P) + R * (b * P) = (a + b) * (R * P) := by
  rw [Nat.add_mul, ← Nat.mul_assoc R b P, Nat.mul_comm R b, Nat.mul_assoc b R P]

theorem collCoinBound_closed (R : Nat) :
    (k m : Nat) → 2 * collCoinBound R m k * R = (2 * m * k + k * (k - 1)) * powCoins R k
  | 0, _ => by simp [collCoinBound]
  | k + 1, m => by
    dsimp only [collCoinBound, powCoins]
    have ih := collCoinBound_closed R k (m + 1)
    have hAlg : 2 * m + (2 * (m + 1) * k + k * (k - 1)) =
        2 * m * (k + 1) + (k + 1) * k := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        calc
          2 * m + (2 * (m + 1) * (k' + 1) + (k' + 1) * k')
            = 2 * m + ((2 * m + 2) * (k' + 1) + (k' + 1) * k') := by
              rw [Nat.mul_add 2 m 1, Nat.mul_one]
          _ = 2 * m + (2 * m * (k' + 1) + 2 * (k' + 1) + (k' + 1) * k') := by
              rw [Nat.add_mul (2 * m) 2 (k' + 1)]
          _ = (2 * m * (k' + 1) + 2 * m) + (2 * (k' + 1) + (k' + 1) * k') := by
              omega
          _ = 2 * m * (k' + 1 + 1) + (k' + 1 + 1) * (k' + 1) := by
              have hA : 2 * m * (k' + 1 + 1) = 2 * m * (k' + 1) + 2 * m := by
                rw [Nat.mul_add (2 * m) (k' + 1) 1, Nat.mul_one]
              have hB : (k' + 1 + 1) * (k' + 1) = 2 * (k' + 1) + (k' + 1) * k' := by
                rw [Nat.add_mul (k' + 1) 1 (k' + 1), Nat.one_mul,
                    Nat.mul_add (k' + 1) k' 1, Nat.mul_one]
                omega
              rw [hA, hB]
    calc
      2 * (m * powCoins R k + R * collCoinBound R (m + 1) k) * R
        = (2 * m) * (R * powCoins R k) + R * (2 * collCoinBound R (m + 1) k * R) := by
          rw [Nat.mul_add, Nat.add_mul]
          have hL : 2 * (m * powCoins R k) * R = 2 * m * (R * powCoins R k) := by
            rw [← Nat.mul_assoc 2 m, Nat.mul_assoc (2 * m), Nat.mul_comm (powCoins R k) R]
          have hR : 2 * (R * collCoinBound R (m + 1) k) * R =
              R * (2 * collCoinBound R (m + 1) k * R) := by
            rw [← Nat.mul_assoc 2 R, Nat.mul_comm 2 R, Nat.mul_assoc R 2, Nat.mul_assoc R]
          rw [hL, hR]
      _ = (2 * m) * (R * powCoins R k) + R * ((2 * (m + 1) * k + k * (k - 1)) * powCoins R k) := by
          rw [ih]
      _ = (2 * m + (2 * (m + 1) * k + k * (k - 1))) * (R * powCoins R k) :=
          lin_comb_factor (2 * m) (2 * (m + 1) * k + k * (k - 1)) R (powCoins R k)
      _ = (2 * m * (k + 1) + (k + 1) * k) * (R * powCoins R k) := by
          rw [hAlg]

private theorem countBad_roHasVal_le_length {Q : Type} {R : Nat} :
    (tab : RoTable Q R) → countBadFin R (fun r => roHasVal r tab) ≤ tab.length
  | [] => by simp [roHasVal, countBadFin, countBad, qsum_const]
  | (_, v) :: rest => by
    unfold roHasVal
    have hOr := countBad_or_le R id (fun r => v == r) (fun r => roHasVal r rest)
    have h1 := countBad_eqVal_le_one v
    have h2 := countBad_roHasVal_le_length rest
    unfold countBadFin at h1 h2 ⊢
    simp only [List.length_cons]
    exact Nat.le_trans hOr (by omega)

private theorem mem_imp_roHasVal {Q : Type} {R : Nat} {p : Q × Fin R} :
    {tab : RoTable Q R} → p ∈ tab → roHasVal p.2 tab = true
  | [], hp => nomatch hp
  | hd :: tl, hp => by
    unfold roHasVal
    rcases List.mem_cons.mp hp with rfl | htl
    · simp
    · simp [mem_imp_roHasVal htl]

private theorem roCollision_cons_false {Q : Type} [DecidableEq Q] {R : Nat}
    {x : Q} {r : Fin R} {tab : RoTable Q R}
    (hColl : roCollision tab = false)
    (hVal : roHasVal r tab = false) :
    roCollision ((x, r) :: tab) = false := by
  unfold roCollision
  rw [hColl, Bool.or_false, Bool.eq_false_iff]
  intro hAny
  obtain ⟨p, hp, hDec⟩ := List.any_eq_true.mp hAny
  obtain ⟨_, heq⟩ := of_decide_eq_true hDec
  have hHas := mem_imp_roHasVal hp
  rw [heq, hVal] at hHas
  cases hHas

private theorem lazyRo_coll_aux {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R) :
    (k : Nat) → {b : Budget (roSpec Q R)} → (c : OracleComp (roSpec Q R) α) →
    WithinBudget b c → b.perDom () ≤ k →
    (tab : RoTable Q R) → roCollision tab = false →
    countBadFin (powCoins R k) (fun ω => roCollision (lazyRoRun hR k c tab ω).1) ≤
      collCoinBound R tab.length k
  | 0, _, .pure _, _, _, tab, hGood => by
    unfold countBadFin countBad lazyRoRun
    simp [qsum, hGood, collCoinBound]
  | 0, _, .query () _ _, .query _ _ _ _ hDom _, hle, _, _ => by omega
  | k + 1, _, .pure _, _, _, tab, hGood => by
    unfold countBadFin countBad lazyRoRun
    simp [hGood]
  | k + 1, b, .query () x cont, .query _ _ _ _ _ hCont, hle, tab, hGood => by
    have hk : (b.consume ()).perDom () ≤ k := by dsimp [Budget.consume]; omega
    unfold countBadFin countBad
    simp only [id_eq]
    rw [qsum_mul_prod]
    cases hLook : roLookup x tab with
    | some y =>
      have hStep : qsum R (fun r =>
            qsum (powCoins R k) (fun tl =>
              if roCollision (lazyRoRun hR (k + 1) (.query () x cont) tab (finProdJoin r tl)).1
              then 1 else 0)) ≤
          qsum R (fun _ => collCoinBound R tab.length k) := by
        apply qsum_le_qsum; intro r
        simp only [lazyRoRun, finProdSplit_join, hLook]
        exact lazyRo_coll_aux hR k (cont y) (hCont y) hk tab hGood
      rw [qsum_const] at hStep
      have hMono := Nat.mul_le_mul_left R (collCoinBound_mono_m R k tab.length)
      dsimp [collCoinBound]
      omega
    | none =>
      have hStep : qsum R (fun r =>
            qsum (powCoins R k) (fun tl =>
              if roCollision (lazyRoRun hR (k + 1) (.query () x cont) tab (finProdJoin r tl)).1
              then 1 else 0)) ≤
          qsum R (fun r =>
            (if roHasVal r tab then 1 else 0) * powCoins R k +
            collCoinBound R (tab.length + 1) k) := by
        apply qsum_le_qsum; intro r
        simp only [lazyRoRun, finProdSplit_join, hLook]
        cases hHas : roHasVal r tab
        · have hGood' := roCollision_cons_false (x := x) hGood hHas
          have ih := lazyRo_coll_aux hR k (cont r) (hCont r) hk ((x, r) :: tab) hGood'
          unfold countBadFin countBad at ih
          simpa using ih
        · have hCap := count_le (powCoins R k) id
            (fun tl => roCollision (lazyRoRun hR k (cont r) ((x, r) :: tab) tl).1) id
          unfold count at hCap
          simp only [id_eq] at hCap
          simp only [↓reduceIte, Nat.one_mul]
          omega
      rw [qsum_add, qsum_mul_right, qsum_const] at hStep
      have hMul := Nat.mul_le_mul_right (powCoins R k) (countBad_roHasVal_le_length tab)
      unfold countBadFin countBad at hMul
      simp only [id_eq] at hMul
      dsimp [collCoinBound]
      omega

/-- **Adaptive Random-Oracle Birthday Collision Bound (`lazyRo_collision_count_le`).**
For any adaptive computation `c` making at most `q` RO queries into `Fin R`, the share of oracle
coin tapes triggering a located collision (`roCollision`) is at most `q * (q - 1) / (2 * R)`. -/
theorem lazyRo_collision_count_le {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (q : Nat) {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q) :
    2 * countBadFin (powCoins R q) (fun ω => roCollision (lazyRoRun hR q c [] ω).1) * R ≤
      (q * (q - 1)) * powCoins R q := by
  have h1 := lazyRo_coll_aux hR q c hw hq [] rfl
  have h2 := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 h1)
  have hClosed := collCoinBound_closed R q 0
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at h2 hClosed
  rwa [hClosed] at h2

/-- **Combined Adaptive `ZeroBlock` + Collision + RBR-FS Union Bound (`lazyRo_union_bad_count_le`).**
Bounds the joint bad event `roZeroHit || roCollision || roRbrHit` over `R ^ q` lazy RO tapes by
`(2 * q + q * (q - 1) + 2 * q * d) / (2 * R)`. -/
theorem lazyRo_union_bad_count_le {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (rbrBad : Q → Fin R → Bool) (d q : Nat)
    (hDeg : ∀ x : Q, countBadFin R (rbrBad x) ≤ d)
    {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q) :
    2 * countBadFin (powCoins R q) (fun ω =>
      let tab := (lazyRoRun hR q c [] ω).1
      roZeroHit tab || roCollision tab || roRbrHit rbrBad tab) * R ≤
      (2 * q + q * (q - 1) + 2 * (q * d)) * powCoins R q := by
  have hOr1 := countBad_or_le (powCoins R q) id
    (fun ω => roZeroHit (lazyRoRun hR q c [] ω).1 || roCollision (lazyRoRun hR q c [] ω).1)
    (fun ω => roRbrHit rbrBad (lazyRoRun hR q c [] ω).1)
  have hOr2 := countBad_or_le (powCoins R q) id
    (fun ω => roZeroHit (lazyRoRun hR q c [] ω).1)
    (fun ω => roCollision (lazyRoRun hR q c [] ω).1)
  have hZ := lazyRo_zeroBlock_count_le hR q c hw hq
  have hC := lazyRo_collision_count_le hR q c hw hq
  have hF := lazyRo_rbr_fs_count_le hR rbrBad d q hDeg c hw hq
  unfold countBadFin at hOr1 hOr2 hZ hC hF ⊢
  have hSum := Nat.le_trans hOr1 (Nat.add_le_add_right hOr2 _)
  have hScaled := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 hSum)
  calc
    2 * countBad (powCoins R q) id _ * R
      ≤ 2 * (countBad (powCoins R q) id (fun ω => roZeroHit (lazyRoRun hR q c [] ω).1) +
             countBad (powCoins R q) id (fun ω => roCollision (lazyRoRun hR q c [] ω).1) +
             countBad (powCoins R q) id (fun ω => roRbrHit rbrBad (lazyRoRun hR q c [] ω).1)) * R := hScaled
    _ = 2 * (countBad (powCoins R q) id (fun ω => roZeroHit (lazyRoRun hR q c [] ω).1) * R) +
        (2 * countBad (powCoins R q) id (fun ω => roCollision (lazyRoRun hR q c [] ω).1) * R) +
        2 * (countBad (powCoins R q) id (fun ω => roRbrHit rbrBad (lazyRoRun hR q c [] ω).1) * R) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    _ ≤ 2 * (q * powCoins R q) + (q * (q - 1)) * powCoins R q + 2 * ((q * d) * powCoins R q) := by
        have hZ2 := Nat.mul_le_mul_left 2 hZ
        have hF2 := Nat.mul_le_mul_left 2 hF
        omega
    _ = (2 * q + q * (q - 1) + 2 * (q * d)) * powCoins R q := by
        simp only [Nat.add_mul, Nat.mul_assoc]

/-! ## 7. Black-Box `SignsOnce` → Single-Key `EUF-CMA` Game-Hopping Reduction (`eufCmaReduction`) -/

/-- Abstract finite-coin signature scheme for `EUF-CMA` reductions. -/
structure SigScheme (KCoins : Nat) (PK SK Msg Sig : Type) where
  kPos   : 0 < KCoins
  keygen : Fin KCoins → PK × SK
  sign   : SK → Msg → Sig
  verify : PK → Msg → Sig → Bool

/-- Multi-key `SignsOnce` signing oracle interface: query `(keyIdx, msg)`, receive `some sig` when
that key's WAL at `place keyIdx msg` permits signing and `none` when another message already occupies
that place. The place is the key's own: a key whose places are all distinct signs every message. -/
abbrev multiSignSpec (N : Nat) (Msg Sig : Type) : OracleSpec :=
  OracleSpec.single (Fin N × Msg) (Option Sig)

/-- Single-key `EUF-CMA` signing oracle interface `Msg →ₒ Sig`. -/
abbrev singleSignSpec (Msg Sig : Type) : OracleSpec :=
  OracleSpec.single Msg Sig

/-- `SignsOnce` write-ahead log lookup and transition (`PanZk.Zkvm.SignsOnce.write`). -/
def walLookup {Place Msg : Type} [DecidableEq Place] (r : List (Place × Msg)) (p : Place) :
    Option Msg :=
  match r with
  | [] => none
  | (k, m) :: rest => if k = p then some m else walLookup rest p

def walWrite {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    (place : Msg → Place) (r : List (Place × Msg)) (m : Msg) : List (Place × Msg) × Bool :=
  match walLookup r (place m) with
  | none    => ((place m, m) :: r, true)
  | some m' => (r, decide (m' = m))

def walMemBool {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    (p : Place) (m : Msg) : List (Place × Msg) → Bool
  | [] => false
  | (k, v) :: rest => (decide (k = p ∧ v = m)) || walMemBool p m rest

private theorem walLookup_some_mem {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    {p : Place} {m' : Msg} :
    {r : List (Place × Msg)} → walLookup r p = some m' → walMemBool p m' r = true
  | [], h => nomatch h
  | (k, v) :: rest, h => by
    unfold walLookup at h
    unfold walMemBool
    by_cases hk : k = p
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst hk; subst h; simp
    · simp only [hk, ↓reduceIte] at h
      simp [walLookup_some_mem h]

private theorem walWrite_true_mem {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    (place : Msg → Place) (r : List (Place × Msg)) (m : Msg)
    (hok : (walWrite place r m).2 = true) :
    walMemBool (place m) m (walWrite place r m).1 = true := by
  have h1 : (match walLookup r (place m) with
      | none => ((place m, m) :: r, true)
      | some m' => (r, decide (m' = m))).2 = true := hok
  change walMemBool (place m) m
    (match walLookup r (place m) with
     | none => ((place m, m) :: r, true)
     | some m' => (r, decide (m' = m))).1 = true
  cases hL : walLookup r (place m) with
  | none =>
    simp [walMemBool]
  | some m' =>
    rw [hL] at h1
    have hm : m' = m := of_decide_eq_true h1
    subst hm
    exact walLookup_some_mem hL

private theorem walWrite_mono {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    (place : Msg → Place) (r : List (Place × Msg)) (m : Msg) (p₀ : Place) (m₀ : Msg)
    (hMem : walMemBool p₀ m₀ r = true) :
    walMemBool p₀ m₀ (walWrite place r m).1 = true := by
  unfold walWrite
  cases walLookup r (place m) with
  | none => simp [walMemBool, hMem]
  | some _ => exact hMem

/-- Execute multi-key `SignsOnce` game against `A` with auxiliary oracle handler `H_aux`. -/
def runMultiSignsOnce {KCoins N : Nat} {PK SK Place Msg Sig : Type}
    {specAux : OracleSpec} {St_aux : Type}
    [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (sks : Fin N → SK) (H_aux : StatefulHandler specAux St_aux) :
    (Fin N → List (Place × Msg)) → St_aux →
    OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig) →
    (Fin N → List (Place × Msg)) × (Fin N × Msg × Sig)
  | recs, _, .pure out => (recs, out)
  | recs, stA, .query (.inr dom) ask cont =>
    let (stA', ans) := H_aux.handle stA dom ask
    runMultiSignsOnce S place sks H_aux recs stA' (cont ans)
  | recs, stA, .query (.inl ()) (j, m) cont =>
    let (rj', ok) := walWrite (place j) (recs j) m
    let recs' : Fin N → List (Place × Msg) := fun i => if i = j then rj' else recs i
    let resp : Option Sig := if ok then some (S.sign (sks j) m) else none
    runMultiSignsOnce S place sks H_aux recs' stA (cont resp)

/-- Whether multi-key output `(i*, m*, σ*)` is an unlogged forgery (`SignsOnce.Forged`). -/
def isMultiForged {KCoins N : Nat} {PK SK Place Msg Sig : Type}
    [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place) (pks : Fin N → PK)
    (res : (Fin N → List (Place × Msg)) × (Fin N × Msg × Sig)) : Bool :=
  let (recs, (iStar, mStar, sigStar)) := res
  S.verify (pks iStar) mStar sigStar && !walMemBool (place iStar mStar) mStar (recs iStar)

/-- Execute single-key `EUF-CMA` game on forger `F` under target key `(pk_t, sk_t)`. -/
def runSingleEufCma {KCoins : Nat} {PK SK Msg Sig : Type}
    {specAux : OracleSpec} {St_aux : Type} [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (sk_t : SK) (H_aux : StatefulHandler specAux St_aux) :
    List Msg → St_aux →
    OracleComp (singleSignSpec Msg Sig ⊕ₒ specAux) (Msg × Sig) →
    List Msg × (Msg × Sig)
  | asked, _, .pure out => (asked, out)
  | asked, stA, .query (.inr dom) ask cont =>
    let (stA', ans) := H_aux.handle stA dom ask
    runSingleEufCma S sk_t H_aux asked stA' (cont ans)
  | asked, stA, .query (.inl ()) m cont =>
    runSingleEufCma S sk_t H_aux (m :: asked) stA (cont (S.sign sk_t m))

/-- Whether single-key output `(m*, σ*)` is a valid `EUF-CMA` forgery (`m* ∉ asked`). -/
def isSingleForged {KCoins : Nat} {PK SK Msg Sig : Type} [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (pk_t : PK)
    (res : List Msg × (Msg × Sig)) : Bool :=
  let (asked, (mStar, sigStar)) := res
  S.verify pk_t mStar sigStar && !memBool mStar asked

/-- **Black-Box `SignsOnce` → Single-Key `EUF-CMA` Syntax-Tree Reduction (`eufCmaReductionAux`).**
Simulates `N` `SignsOnce` WAL state machines around `A`: queries to `j ≠ idx` are signed locally
with simulated keys, WAL-rejected double-sign queries at `idx` return `none` without touching the
`EUF-CMA` oracle, and WAL-accepted queries at `idx` forward to `singleSignSpec`. -/
def eufCmaReductionAux {KCoins N : Nat} {PK SK Place Msg Sig : Type}
    {specAux : OracleSpec} [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (idx : Fin N) (simSks : Fin N → SK) :
    (Fin N → List (Place × Msg)) →
    OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig) →
    OracleComp (singleSignSpec Msg Sig ⊕ₒ specAux) (Msg × Sig)
  | _, .pure (_, mStar, sigStar) => .pure (mStar, sigStar)
  | recs, .query (.inr dom) ask cont =>
    .query (.inr dom) ask (fun ans => eufCmaReductionAux S place idx simSks recs (cont ans))
  | recs, .query (.inl ()) (j, m) cont =>
    let (rj', ok) := walWrite (place j) (recs j) m
    let recs' : Fin N → List (Place × Msg) := fun i => if i = j then rj' else recs i
    if ok then
      if j = idx then
        .query (.inl ()) m (fun sig => eufCmaReductionAux S place idx simSks recs' (cont (some sig)))
      else
        eufCmaReductionAux S place idx simSks recs' (cont (some (S.sign (simSks j) m)))
    else
      eufCmaReductionAux S place idx simSks recs' (cont none)

/-- Top-level `eufCmaReduction` forger given guessed slot `idx`, auxiliary key coins `simCoins`,
and challenger target public key `pk_t`. -/
def eufCmaReduction {KCoins N : Nat} {PK SK Place Msg Sig : Type}
    {specAux : OracleSpec} [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (idx : Fin N) (simCoins : Fin (powCoins KCoins N))
    (A : (Fin N → PK) → OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig))
    (pk_t : PK) :
    OracleComp (singleSignSpec Msg Sig ⊕ₒ specAux) (Msg × Sig) :=
  let pks : Fin N → PK := fun j =>
    if j = idx then pk_t else (S.keygen (tupleGet simCoins j)).1
  let simSks : Fin N → SK := fun j => (S.keygen (tupleGet simCoins j)).2
  eufCmaReductionAux S place idx simSks (fun _ => []) (A pks)

private theorem eufCmaReductionAux_simulates {KCoins N : Nat} {PK SK Place Msg Sig : Type}
    {specAux : OracleSpec} {St_aux : Type} [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (idx : Fin N) (simSks : Fin N → SK) (sk_t : SK)
    (H_aux : StatefulHandler specAux St_aux) :
    let fullSks : Fin N → SK := fun j => if j = idx then sk_t else simSks j
    ∀ (c : OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig))
      (recs : Fin N → List (Place × Msg)) (asked : List Msg) (stA : St_aux),
      (∀ m, memBool m asked = true → walMemBool (place idx m) m (recs idx) = true) →
      let multiRes := runMultiSignsOnce S place fullSks H_aux recs stA c
      let singleRes := runSingleEufCma S sk_t H_aux asked stA
        (eufCmaReductionAux S place idx simSks recs c)
      singleRes.2 = (multiRes.2.2.1, multiRes.2.2.2) ∧
      (∀ m, memBool m singleRes.1 = true → walMemBool (place idx m) m (multiRes.1 idx) = true) := by
  intro fullSks c
  induction c with
  | pure out =>
    intro recs asked stA hSub
    exact ⟨rfl, hSub⟩
  | query dom ask cont ih =>
    intro recs asked stA hSub
    cases dom with
    | inr domA =>
      dsimp only [eufCmaReductionAux, runMultiSignsOnce, runSingleEufCma]
      exact ih _ recs asked (H_aux.handle stA domA ask).1 hSub
    | inl u =>
      cases u
      rcases ask with ⟨j, m⟩
      dsimp only [eufCmaReductionAux, runMultiSignsOnce]
      let w := walWrite (place j) (recs j) m
      let recs' : Fin N → List (Place × Msg) := fun i => if i = j then w.1 else recs i
      have hSub' : ∀ q, memBool q asked = true → walMemBool (place idx q) q (recs' idx) = true := by
        intro q hq
        dsimp only [recs', w]
        by_cases hji : idx = j
        · rw [ite_eq_left hji, ← hji]
          exact walWrite_mono (place idx) (recs idx) m (place idx q) q (hSub q hq)
        · rw [ite_eq_right hji]
          exact hSub q hq
      cases hok : w.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih none recs' asked stA hSub'
      · simp only [↓reduceIte]
        by_cases hj : j = idx
        · subst hj
          simp only [↓reduceIte, runSingleEufCma]
          have hAsked' : ∀ q, memBool q (m :: asked) = true →
              walMemBool (place j q) q (recs' j) = true := by
            intro q hq
            unfold memBool at hq
            by_cases hqm : q = m
            · rw [hqm]
              dsimp only [recs', w]
              rw [ite_eq_left rfl]
              exact walWrite_true_mem (place j) (recs j) m hok
            · simp only [hqm, ↓reduceIte] at hq
              exact hSub' q hq
          have hSk : fullSks j = sk_t := by dsimp [fullSks]; simp
          rw [hSk]
          exact ih (some (S.sign sk_t m)) recs' (m :: asked) stA hAsked'
        · simp only [hj, ↓reduceIte]
          have hSk : fullSks j = simSks j := by dsimp [fullSks]; simp [hj]
          rw [hSk]
          exact ih (some (S.sign (simSks j) m)) recs' asked stA hSub'

/-- Probability distribution of `MultiForged` in the `N`-key `SignsOnce` game. -/
def multiSignsOnceForgeProb {KCoins N : Nat} {PK SK Place Msg Sig : Type}
    {specAux : OracleSpec} {St_aux : Type}
    [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (H_aux : StatefulHandler specAux St_aux)
    (A : (Fin N → PK) → OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig)) :
    QProb where
  num := countBadFin (powCoins KCoins N * H_aux.coins) fun ω =>
    let p := finProdSplit ω
    let pks := fun j => (S.keygen (tupleGet p.1 j)).1
    let sks := fun j => (S.keygen (tupleGet p.1 j)).2
    isMultiForged S place pks
      (runMultiSignsOnce S place sks H_aux (fun _ => []) (H_aux.init p.2) (A pks))
  den := powCoins KCoins N * H_aux.coins
  denPos := Nat.mul_pos (powCoins_pos S.kPos N) H_aux.coinsPos

/-- Probability distribution of `SingleForged` when running `eufCmaReduction` over uniform
`(idx : Fin N, targetCoin : Fin KCoins, simCoins : Fin (powCoins KCoins N), auxCoin)`. -/
def reducedSingleEufCmaForgeProb {KCoins N : Nat} (hN : 0 < N)
    {PK SK Place Msg Sig : Type} {specAux : OracleSpec} {St_aux : Type}
    [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (H_aux : StatefulHandler specAux St_aux)
    (A : (Fin N → PK) → OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig)) :
    QProb where
  num := countBadFin (N * (KCoins * powCoins KCoins N * H_aux.coins)) fun ω =>
    let (idx, rest1) := finProdSplit ω
    let (ksPair, auxC) := finProdSplit rest1
    let (tCoin, simCoins) := finProdSplit ksPair
    let (pk_t, sk_t) := S.keygen tCoin
    isSingleForged S pk_t
      (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
        (eufCmaReduction S place idx simCoins A pk_t))
  den := N * (KCoins * powCoins KCoins N * H_aux.coins)
  denPos := Nat.mul_pos hN (Nat.mul_pos (Nat.mul_pos S.kPos (powCoins_pos S.kPos N)) H_aux.coinsPos)

private theorem qsum_swap_2d (A B : Nat) (f : Fin A → Fin B → Nat) :
    qsum A (fun a => qsum B (fun b => f a b)) =
      qsum B (fun b => qsum A (fun a => f a b)) := by
  induction B with
  | zero => simp [qsum_const]
  | succ B' ih =>
    simp only [qsum]
    rw [qsum_add, ih (fun a b => f a b.castSucc)]

/-- **Black-Box `SignsOnce` → Single-Key `EUF-CMA` Reduction Theorem (`eufCmaReduction_advantage_bound`).**
Any adversary `A` forging against `N` honest `SignsOnce` WAL-guarded keys yields an explicit
single-key `EUF-CMA` forger `eufCmaReduction` satisfying
`Pr[MultiForged(A)] ≤ N · Pr[SingleForged(eufCmaReduction(A))]`. -/
theorem eufCmaReduction_advantage_bound {KCoins N : Nat} (hN : 0 < N)
    {PK SK Place Msg Sig : Type} {specAux : OracleSpec} {St_aux : Type}
    [DecidableEq Place] [DecidableEq Msg]
    (S : SigScheme KCoins PK SK Msg Sig) (place : Fin N → Msg → Place)
    (H_aux : StatefulHandler specAux St_aux)
    (A : (Fin N → PK) → OracleComp (multiSignSpec N Msg Sig ⊕ₒ specAux) (Fin N × Msg × Sig)) :
    QProb.le
      (multiSignsOnceForgeProb S place H_aux A)
      (QProbAux.scaleNat N (reducedSingleEufCmaForgeProb hN S place H_aux A)) := by
  let M_coins := powCoins KCoins N
  let multiHit : Fin (M_coins * H_aux.coins) → Bool := fun u =>
    let p := finProdSplit u
    let pks := fun j => (S.keygen (tupleGet p.1 j)).1
    let sks := fun j => (S.keygen (tupleGet p.1 j)).2
    isMultiForged S place pks
      (runMultiSignsOnce S place sks H_aux (fun _ => []) (H_aux.init p.2) (A pks))
  let multiStar : Fin (M_coins * H_aux.coins) → Fin N := fun u =>
    let p := finProdSplit u
    let pks := fun j => (S.keygen (tupleGet p.1 j)).1
    let sks := fun j => (S.keygen (tupleGet p.1 j)).2
    (runMultiSignsOnce S place sks H_aux (fun _ => []) (H_aux.init p.2) (A pks)).2.1
  -- For each fixed `idx : Fin N`, apply `tupleSwap idx` involution on `Fin (KCoins * M_coins)`.
  have hSlice : ∀ idx : Fin N,
      KCoins * qsum (M_coins * H_aux.coins)
        (fun u => if multiHit u && decide (multiStar u = idx) then 1 else 0) ≤
      qsum (KCoins * M_coins * H_aux.coins) (fun rest1 =>
        let (ksPair, auxC) := finProdSplit rest1
        let (tCoin, simCoins) := finProdSplit ksPair
        let (pk_t, sk_t) := S.keygen tCoin
        if isSingleForged S pk_t
          (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
            (eufCmaReduction S place idx simCoins A pk_t))
        then 1 else 0) := by
    intro idx
    let swapKP : Fin (KCoins * M_coins) → Fin (KCoins * M_coins) := fun kp =>
      let (t, sim) := finProdSplit kp
      let (t', sim') := tupleSwap idx t sim
      finProdJoin t' sim'
    have hSwapInvol : ∀ kp, swapKP (swapKP kp) = kp := by
      intro kp
      dsimp [swapKP]
      simp only [finProdSplit_join]
      have hInv := tupleSwap_invol idx (finProdSplit kp).1 (finProdSplit kp).2
      dsimp only at hInv
      rw [Prod.mk.injEq] at hInv
      rw [hInv.1, hInv.2, finProdJoin_split]
    have hSwapInj : Function.Injective swapKP := fun x y h => by
      have := congrArg swapKP h; simpa [hSwapInvol] using this
    rw [qsum_mul_prod (KCoins * M_coins) H_aux.coins]
    simp only [finProdSplit_join]
    rw [qsum_swap_2d (KCoins * M_coins) H_aux.coins]
    have hPerm : ∀ auxC : Fin H_aux.coins,
        qsum (KCoins * M_coins) (fun ksPair =>
          let (tCoin, simCoins) := finProdSplit ksPair
          let (pk_t, sk_t) := S.keygen tCoin
          if isSingleForged S pk_t
            (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
              (eufCmaReduction S place idx simCoins A pk_t))
          then 1 else 0) =
        qsum (KCoins * M_coins) (fun ksPair =>
          let (tCoin, simCoins) := finProdSplit (swapKP ksPair)
          let (pk_t, sk_t) := S.keygen tCoin
          if isSingleForged S pk_t
            (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
              (eufCmaReduction S place idx simCoins A pk_t))
          then 1 else 0) :=
      fun auxC => (qsum_perm _ _ swapKP hSwapInj).symm
    rw [qsum_congr hPerm]
    -- Now `swapKP (finProdJoin dummy fullKeys)` recovers `fullKeys` after `tupleSwap`!
    have hInner : ∀ auxC : Fin H_aux.coins,
        KCoins * qsum M_coins (fun fullKeys =>
          if multiHit (finProdJoin fullKeys auxC) &&
             decide (multiStar (finProdJoin fullKeys auxC) = idx)
          then 1 else 0) ≤
        qsum (KCoins * M_coins) (fun ksPair =>
          let (tCoin, simCoins) := finProdSplit (swapKP ksPair)
          let (pk_t, sk_t) := S.keygen tCoin
          if isSingleForged S pk_t
            (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
              (eufCmaReduction S place idx simCoins A pk_t))
          then 1 else 0) := by
      intro auxC
      rw [qsum_mul_prod KCoins M_coins, ← qsum_const KCoins]
      apply qsum_le_qsum; intro dummy
      apply qsum_le_qsum; intro fullKeys
      dsimp only [swapKP]
      simp only [finProdSplit_join]
      let sw := tupleSwap idx dummy fullKeys
      have hSwBack : tupleSwap idx sw.1 sw.2 = (dummy, fullKeys) := tupleSwap_invol idx dummy fullKeys
      have hCoord : ∀ j : Fin N,
          (if j = idx then sw.1 else tupleGet sw.2 j) = tupleGet fullKeys j := by
        intro j
        have hGet := tupleGet_tupleSwap idx sw.1 sw.2 j
        rw [hSwBack] at hGet
        exact hGet.symm
      have hPks : (fun j : Fin N =>
            if j = idx then (S.keygen sw.1).1 else (S.keygen (tupleGet sw.2 j)).1) =
          (fun j : Fin N => (S.keygen (tupleGet fullKeys j)).1) := by
        funext j; rw [← hCoord j]; by_cases h : j = idx <;> simp [h]
      have hSks : (fun j : Fin N =>
            if j = idx then (S.keygen sw.1).2 else (S.keygen (tupleGet sw.2 j)).2) =
          (fun j : Fin N => (S.keygen (tupleGet fullKeys j)).2) := by
        funext j; rw [← hCoord j]; by_cases h : j = idx <;> simp [h]
      by_cases hHit : (multiHit (finProdJoin fullKeys auxC) &&
                       decide (multiStar (finProdJoin fullKeys auxC) = idx)) = true
      · simp only [hHit, ↓reduceIte]
        rcases Bool.and_eq_true_iff.mp hHit with ⟨hForge, hEqIdxB⟩
        have hEqIdx : multiStar (finProdJoin fullKeys auxC) = idx := of_decide_eq_true hEqIdxB
        have hSim := eufCmaReductionAux_simulates S place idx
          (fun j => (S.keygen (tupleGet sw.2 j)).2) (S.keygen sw.1).2 H_aux
          (A (fun j => (S.keygen (tupleGet fullKeys j)).1)) (fun _ => []) [] (H_aux.init auxC)
          (fun _ hm => nomatch hm)
        dsimp only at hSim
        rw [hSks] at hSim
        dsimp only [multiHit, multiStar] at hForge hEqIdx
        simp only [finProdSplit_join] at hForge hEqIdx
        unfold isMultiForged at hForge
        rcases hMultiRun : runMultiSignsOnce S place (fun j => (S.keygen (tupleGet fullKeys j)).2)
          H_aux (fun _ => []) (H_aux.init auxC) (A (fun j => (S.keygen (tupleGet fullKeys j)).1))
          with ⟨recsOut, iOut, mOut, sigOut⟩
        rw [hMultiRun] at hForge hEqIdx hSim
        dsimp only at hForge hEqIdx hSim
        rcases Bool.and_eq_true_iff.mp hForge with ⟨hVer, hNotWal⟩
        have hSingleTrue : isSingleForged S (S.keygen sw.1).1
            (runSingleEufCma S (S.keygen sw.1).2 H_aux [] (H_aux.init auxC)
              (eufCmaReduction S place idx sw.2 A (S.keygen sw.1).1)) = true := by
          dsimp only [eufCmaReduction]
          rw [hPks]
          rcases hSingleRun : runSingleEufCma S (S.keygen sw.1).2 H_aux [] (H_aux.init auxC)
            (eufCmaReductionAux S place idx (fun j => (S.keygen (tupleGet sw.2 j)).2)
              (fun _ => []) (A (fun j => (S.keygen (tupleGet fullKeys j)).1)))
            with ⟨askedOut, mS, sigS⟩
          rw [hSingleRun] at hSim
          dsimp only at hSim
          injection hSim.1 with hmEq hsigEq
          unfold isSingleForged
          dsimp only
          rw [hmEq, hsigEq]
          apply Bool.and_eq_true_iff.mpr
          refine ⟨?_, ?_⟩
          · have hPkTarget : (S.keygen sw.1).1 = (S.keygen (tupleGet fullKeys idx)).1 := by
              rw [← hCoord idx]; simp
            rw [hPkTarget, ← hEqIdx]
            exact hVer
          · rw [Bool.not_eq_true']
            by_cases hIn : memBool mOut askedOut = true
            · have hWal := hSim.2 mOut hIn
              rw [hEqIdx, hWal] at hNotWal
              cases hNotWal
            · exact Bool.eq_false_iff.mpr hIn
        dsimp only [sw] at hSingleTrue
        simp only [hSingleTrue, ↓reduceIte]
        exact Nat.le_refl 1
      · simp [hHit]
    -- Sum `hInner` over `auxC : Fin H_aux.coins` and commute `M_coins` with `H_aux.coins`.
    have hSumAux := qsum_le_qsum hInner
    rw [qsum_mul_left] at hSumAux
    refine Nat.le_trans ?_ hSumAux
    apply Nat.mul_le_mul_left KCoins
    rw [qsum_mul_prod M_coins H_aux.coins, qsum_swap_2d M_coins H_aux.coins]
    exact Nat.le_refl _
  -- Sum `hSlice idx` over `idx : Fin N`: `qsum_fiber_partition` sums the LHS to `KCoins * countBad`.
  have hTotal := qsum_le_qsum hSlice
  rw [qsum_mul_left] at hTotal
  have hPart : qsum N (fun idx =>
        qsum (M_coins * H_aux.coins)
          (fun u => if multiHit u && decide (multiStar u = idx) then 1 else 0)) =
      qsum (M_coins * H_aux.coins) (fun u => if multiHit u then 1 else 0) := by
    rw [qsum_fiber_partition (M_coins * H_aux.coins) N multiStar]
    apply qsum_congr; intro idx
    apply qsum_congr; intro u
    by_cases h1 : multiStar u = idx <;> simp [h1]
  rw [hPart] at hTotal
  -- Compare `multiSignsOnceForgeProb` and `scaleNat N reducedSingleEufCmaForgeProb` via `QProb.le`.
  unfold QProb.le QProbAux.scaleNat multiSignsOnceForgeProb reducedSingleEufCmaForgeProb
  dsimp only
  unfold countBadFin countBad
  simp only [id_eq]
  rw [qsum_mul_prod N (KCoins * M_coins * H_aux.coins)]
  simp only [finProdSplit_join]
  let multiCnt := qsum (M_coins * H_aux.coins) (fun u => if multiHit u then 1 else 0)
  let singleCnt := qsum N (fun idx =>
    qsum (KCoins * M_coins * H_aux.coins) (fun rest1 =>
      let (ksPair, auxC) := finProdSplit rest1
      let (tCoin, simCoins) := finProdSplit ksPair
      let (pk_t, sk_t) := S.keygen tCoin
      if isSingleForged S pk_t
        (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
          (eufCmaReduction S place idx simCoins A pk_t))
      then 1 else 0))
  have hTotal' : KCoins * multiCnt ≤ singleCnt := hTotal
  have hMul := Nat.mul_le_mul_right (N * (M_coins * H_aux.coins)) hTotal'
  have hLhsEq :
      qsum (M_coins * H_aux.coins) (fun i =>
        let p := finProdSplit i
        let pks := fun j => (S.keygen (tupleGet p.1 j)).1
        let sks := fun j => (S.keygen (tupleGet p.1 j)).2
        if isMultiForged S place pks
          (runMultiSignsOnce S place sks H_aux (fun _ => []) (H_aux.init p.2) (A pks))
        then 1 else 0) = multiCnt := rfl
  have hRhsEq :
      qsum N (fun idx =>
        qsum (KCoins * M_coins * H_aux.coins) (fun rest1 =>
          let (ksPair, auxC) := finProdSplit rest1
          let (tCoin, simCoins) := finProdSplit ksPair
          let (pk_t, sk_t) := S.keygen tCoin
          if isSingleForged S pk_t
            (runSingleEufCma S sk_t H_aux [] (H_aux.init auxC)
              (eufCmaReduction S place idx simCoins A pk_t))
          then 1 else 0)) = singleCnt := rfl
  rw [hLhsEq, hRhsEq]
  calc
    multiCnt * (N * (KCoins * M_coins * H_aux.coins))
      = (KCoins * multiCnt) * (N * (M_coins * H_aux.coins)) := by
        rw [Nat.mul_assoc KCoins M_coins H_aux.coins]
        calc
          multiCnt * (N * (KCoins * (M_coins * H_aux.coins)))
            = multiCnt * (KCoins * (N * (M_coins * H_aux.coins))) := by
              rw [← Nat.mul_assoc N KCoins, Nat.mul_comm N KCoins, Nat.mul_assoc KCoins N]
          _ = (KCoins * multiCnt) * (N * (M_coins * H_aux.coins)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm multiCnt KCoins]
    _ ≤ singleCnt * (N * (M_coins * H_aux.coins)) := hMul
    _ = N * singleCnt * (M_coins * H_aux.coins) := by
        rw [← Nat.mul_assoc, Nat.mul_comm singleCnt N]

/-! ## 8. Adaptive-Corruption BFT Share-Release Exposure (`f + e < k`) & `kemReleaseReduction` -/

/-- State-local snapshot of `n` validators under adaptive corruption and threshold share release
(Ember Arlynx, *When May a Validator Release Its Share?*, 2026-12-23, Section 1–4). -/
structure ShareExposureState (n : Nat) (Slot : Type) where
  isCorrupt : Fin n → Bool
  published : Fin n → Slot → Bool

namespace ShareExposureState

/-- Number of corrupted validators `f' ≤ f`. -/
def corruptCount {n : Nat} {Slot : Type} (st : ShareExposureState n Slot) : Nat :=
  countBadFin n st.isCorrupt

/-- Honest share exposure `e`: validators that published a share of `s` and are *not* corrupt in `st`. -/
def honestExposure {n : Nat} {Slot : Type} (st : ShareExposureState n Slot) (s : Slot) : Nat :=
  countBadFin n (fun v => !st.isCorrupt v && st.published v s)

/-- Total shares of `s` held by the adversary in state `st` (corrupt validators' shares plus
still-honest validators' published shares). -/
def advShares {n : Nat} {Slot : Type} (st : ShareExposureState n Slot) (s : Slot) : Nat :=
  countBadFin n (fun v => st.isCorrupt v || st.published v s)

/-- **Exact Adaptive-Corruption Share Partition (`advShares_eq_corrupt_add_exposure`).**
When a validator that published while honest is later corrupted, its share moves from
`honestExposure` into `corruptCount` and is never counted twice. -/
theorem advShares_eq_corrupt_add_exposure {n : Nat} {Slot : Type}
    (st : ShareExposureState n Slot) (s : Slot) :
    st.advShares s = st.corruptCount + st.honestExposure s := by
  unfold advShares corruptCount honestExposure countBadFin countBad
  rw [← qsum_add]
  apply qsum_congr; intro v
  dsimp only [id_eq]
  by_cases hc : st.isCorrupt v = true <;>
    by_cases hp : st.published v s = true <;>
    simp [hc, hp]

end ShareExposureState

/-- **Decision-Rule Exposure Bound (`decisionRule_exposure_lt_threshold`, Result 3(i) of `pqtr`).**
Under BFT agreement, adaptive corruption budget `corruptCount ≤ f`, and reconstruction threshold
`f < k`, if honest validators publish a share of `s` only after deciding a block that realizes `s`,
then whenever no honest validator has decided any block realizing `s` (covering both undecided slots
and conflicting decisions by agreement), `honestExposure = 0` and `advShares < k` (`f + e < k`). -/
theorem decisionRule_exposure_lt_threshold {n : Nat} {Slot Block : Type}
    (st : ShareExposureState n Slot)
    (decided : Fin n → Option Block)
    (realizes : Block → Slot → Bool)
    (f k : Nat)
    (hCorrupt : st.corruptCount ≤ f)
    (hThresh : f < k)
    (hAgree : ∀ v₁ v₂ b₁ b₂,
      st.isCorrupt v₁ = false → st.isCorrupt v₂ = false →
      decided v₁ = some b₁ → decided v₂ = some b₂ → b₁ = b₂)
    (hRule : ∀ v s, st.isCorrupt v = false → st.published v s = true →
      ∃ b, decided v = some b ∧ realizes b s = true)
    (s : Slot)
    (hCond : (∀ v b, st.isCorrupt v = false → decided v = some b → realizes b s = false) ∨
             (∃ v₀ w, st.isCorrupt v₀ = false ∧ decided v₀ = some w ∧ realizes w s = false)) :
    st.honestExposure s = 0 ∧ st.advShares s < k := by
  have hZeroExp : st.honestExposure s = 0 := by
    unfold ShareExposureState.honestExposure countBadFin countBad
    rw [← Nat.mul_zero n, ← qsum_const n 0]
    apply qsum_congr; intro v
    dsimp only [id_eq]
    by_cases hc : st.isCorrupt v = true
    · simp [hc]
    · have hcf : st.isCorrupt v = false := Bool.eq_false_iff.mpr hc
      by_cases hp : st.published v s = true
      · exfalso
        obtain ⟨b, hdec, hreal⟩ := hRule v s hcf hp
        rcases hCond with hAll | ⟨v₀, w, hc₀, hdec₀, hreal₀⟩
        · rw [hAll v b hcf hdec] at hreal; cases hreal
        · have hbw := hAgree v v₀ b w hcf hc₀ hdec hdec₀
          subst hbw
          rw [hreal₀] at hreal; cases hreal
      · simp [hp]
  rw [st.advShares_eq_corrupt_add_exposure s, hZeroExp]
  omega

/-- Count distinct still-honest locked voters, independently of any publications. -/
def honestVotes {n : Nat} {Round Block : Type} (isCorrupt : Fin n → Bool)
    (voted : Fin n → Round → Block → Bool) (r : Round) (u : Block) : Nat :=
  countBadFin n (fun v => !isCorrupt v && voted v r u)

/-- Each honest publisher must be among the locked voters for this very round and block.
A validator can vote without publishing. -/
theorem ShareExposureState.honestExposure_le_honestVotes {n : Nat} {Round Block : Type}
    (st : ShareExposureState n (Round × Block)) (voted : Fin n → Round → Block → Bool)
    (hRule : ∀ v r u, st.isCorrupt v = false → st.published v (r, u) = true → voted v r u = true)
    (r : Round) (u : Block) :
    st.honestExposure (r, u) ≤ honestVotes st.isCorrupt voted r u := by
  unfold honestExposure honestVotes countBadFin countBad
  apply qsum_le_qsum
  intro v
  dsimp only [id_eq]
  by_cases hc : st.isCorrupt v = true
  · simp [hc]
  by_cases hp : st.published v (r, u) = true
  · simp [hc, hp, hRule v r u (Bool.eq_false_iff.mpr hc) hp]
  · simp [hp]

/-- **Vote-rule exposure bound** (Result 3(ii) of `pqtr`). C2 is a property of votes
and decisions alone. The release rule ties a publication to the sender's locked vote
at the same height, round and block. Only seats still honest in this state count
towards C2, even when they published before a corruption. -/
theorem voteRule_exposure_lt_threshold {n : Nat} {Round Block : Type}
    (st : ShareExposureState n (Round × Block))
    (decided : Fin n → Option Block)
    (voted : Fin n → Round → Block → Bool)
    (f : Nat)
    (hCorrupt : st.corruptCount ≤ f)
    (hRule : ∀ v r u, st.isCorrupt v = false → st.published v (r, u) = true → voted v r u = true)
    (hLockC2 : ∀ r u, f < honestVotes st.isCorrupt voted r u →
      ∀ v b, st.isCorrupt v = false → decided v = some b → b = u)
    (r : Round) (u w : Block) (hConflict : u ≠ w)
    (vDec : Fin n) (hHonestDec : st.isCorrupt vDec = false) (hDecW : decided vDec = some w) :
    st.honestExposure (r, u) ≤ f ∧ st.advShares (r, u) < 2 * f + 1 := by
  have hv : honestVotes st.isCorrupt voted r u ≤ f := Nat.le_of_not_lt fun hGt =>
    hConflict (hLockC2 r u hGt vDec w hHonestDec hDecW).symm
  have he := Nat.le_trans (st.honestExposure_le_honestVotes voted hRule r u) hv
  rw [st.advShares_eq_corrupt_add_exposure (r, u)]
  omega

/-! ### A six-round replay at one height

The strict guards and trace are those of `Tendermint_Model.thy` in
`docs/papers/consensus-release/isabelle/coupling`. We restrict to synchronous
batches of sends, with the proposal supplied externally and validator 3 corrupt.
All three honest validators send one prevote and one precommit per round. An
omitted honest sender sends nil, so both timeout guards (three distinct senders)
hold. Only the non-nil votes below can count towards a lock or a decision.
Validator 0 receives the first decision quorum. -/

namespace VoteReplay

def corrupt (v : Fin 4) : Bool := v == 3

structure Round where
  block : Bool
  validRound : Option Nat
  prevotes : List (Fin 4)
  precommits : List (Fin 4)

def quorum (senders : List (Fin 4)) : Bool :=
  decide (3 ≤ countBadFin 4 senders.contains)

structure State where
  history : List Round := []
  decision : Option (Nat × Bool) := none

/-- The latest non-nil precommit determines the validator's lock. -/
def State.lock (s : State) (v : Fin 4) : Option (Nat × Bool) :=
  (s.history.zipIdx.reverse.find? (fun p => p.1.precommits.contains v)).map
    (fun p => (p.2, p.1.block))

/-- A valid round must precede this round and certify this proposal. Changing
the locked block also requires that the certificate be at least as new as the lock. -/
def mayPrevote (s : State) (r : Round) (v : Fin 4) : Bool :=
  let compatible := match s.lock v with
    | none => true
    | some (j, b) => b == r.block || r.validRound.any (fun i => decide (j ≤ i))
  corrupt v || (compatible && match r.validRound with
    | none => true
    | some i => s.history[i]?.any (fun old => old.block == r.block && quorum old.prevotes))

/-- Only a quorum of this round's prevotes licenses an honest non-nil precommit.
The decision is computed from precommits, never supplied by the trace. -/
def advance (s : State) (r : Round) : Option State :=
  if s.decision.isNone && decide r.prevotes.Nodup && decide r.precommits.Nodup &&
      r.prevotes.all (mayPrevote s r) && (r.precommits.all corrupt || quorum r.prevotes) then
    some ⟨s.history ++ [r], if quorum r.precommits then some (s.history.length, r.block) else none⟩
  else none

def replay (rs : List Round) : Option State := rs.foldlM advance {}

def six : List Round := [
  ⟨false, none,   [0,1,3], [0]⟩,
  ⟨true,  none,   [1,2,3], []⟩,
  ⟨false, some 0, [0,1,3], [1]⟩,
  ⟨true,  some 1, [0,2,3], []⟩,
  ⟨false, some 2, [0,1,3], [2]⟩,
  ⟨true,  some 3, [0,1,3], [0,1,3]⟩]

def State.voted (s : State) (v : Fin 4) (i : Fin 6) (b : Bool) : Bool :=
  s.history[i.val]?.any (fun r => r.block == b && r.precommits.contains v)

def State.decided (s : State) (v : Fin 4) : Option Bool :=
  if v == 0 then s.decision.map Prod.snd else none

def State.byRound (s : State) : ShareExposureState 4 (Fin 6 × Bool) :=
  ⟨corrupt, fun v slot => s.voted v slot.1 slot.2⟩

def State.byBlock (s : State) : ShareExposureState 4 Bool :=
  ⟨corrupt, fun v b => s.history.any (fun r => r.block == b && r.precommits.contains v)⟩

/-- In round 5, the older certificate from round 1 cannot move validator 1's
round-2 lock. Removing the third prevote in round 0 also invalidates the replay. -/
#tooth tooth_replay_guards :
    replay (six.take 5 ++ [⟨true, some 1, [0,1,3], [0,1,3]⟩]) = none ∧
    replay (⟨false, none, [0,1], [0]⟩ :: six.tail) = none := by
  exact ⟨rfl, rfl⟩

/-! #### C2 on every replayed execution

`voteRule_exposure_lt_threshold` takes the lock condition C2 as a premise. For this machine it
follows from the guards of `advance`: once two honest seats have precommitted a block in a round,
every later round with a quorum of prevotes carries that block, and so does a decision. -/

private theorem countFour (f : Fin 4 → Bool) :
    countBadFin 4 f = (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) +
      (if f 3 then 1 else 0) := by
  have h : countBadFin 4 f = 0 + (if f 0 then 1 else 0) + (if f 1 then 1 else 0) +
      (if f 2 then 1 else 0) + (if f 3 then 1 else 0) := rfl
  rw [h, Nat.zero_add]

/-- The still-honest seats among the precommits of a round. -/
def Round.honestPrecommits (R : Round) : Nat :=
  countBadFin 4 fun v => !corrupt v && R.precommits.contains v

private theorem overlap_bits : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
    2 ≤ (if (!corrupt 0 && a0) = true then 1 else 0) + (if (!corrupt 1 && a1) = true then 1 else 0) +
      (if (!corrupt 2 && a2) = true then 1 else 0) + (if (!corrupt 3 && a3) = true then 1 else 0) →
    3 ≤ (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) +
      (if b3 = true then 1 else 0) →
    (a0 = true ∧ b0 = true) ∨ (a1 = true ∧ b1 = true) ∨ (a2 = true ∧ b2 = true) := by
  decide +kernel

/-- Two honest precommitters and a quorum of four seats share an honest seat. -/
private theorem overlap (R R' : Round) (hA : 2 ≤ R.honestPrecommits)
    (hB : quorum R'.prevotes = true) :
    ∃ v, corrupt v = false ∧ R.precommits.contains v = true ∧ R'.prevotes.contains v = true := by
  unfold Round.honestPrecommits at hA
  rw [countFour] at hA
  have hB' : 3 ≤ countBadFin 4 R'.prevotes.contains := of_decide_eq_true hB
  rw [countFour] at hB'
  rcases overlap_bits _ _ _ _ _ _ _ _ hA hB' with h | h | h
  · exact ⟨0, rfl, h.1, h.2⟩
  · exact ⟨1, rfl, h.1, h.2⟩
  · exact ⟨2, rfl, h.1, h.2⟩

private theorem quorum_honest_bits : ∀ b0 b1 b2 b3 : Bool,
    3 ≤ (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) +
      (if b3 = true then 1 else 0) →
    b0 = true ∨ b1 = true ∨ b2 = true := by
  decide

private theorem quorum_honest (l : List (Fin 4)) (h : quorum l = true) :
    ∃ v, corrupt v = false ∧ l.contains v = true := by
  have h' : 3 ≤ countBadFin 4 l.contains := of_decide_eq_true h
  rw [countFour] at h'
  rcases quorum_honest_bits _ _ _ _ h' with h | h | h
  · exact ⟨0, rfl, h⟩
  · exact ⟨1, rfl, h⟩
  · exact ⟨2, rfl, h⟩

private theorem honest_precommit_quorum {x : Round}
    (hg : (∀ v, v ∈ x.precommits → corrupt v = true) ∨ quorum x.prevotes = true)
    {v : Fin 4} (hv : corrupt v = false) (hm : x.precommits.contains v = true) :
    quorum x.prevotes = true := by
  rcases hg with hall | hq
  · have hc := hall v (List.contains_iff_mem.mp hm)
    rw [hv] at hc
    exact absurd hc (by decide)
  · exact hq

private theorem advance_some {s t : State} {x : Round} (h : advance s x = some t) :
    s.decision = none ∧ (∀ v, v ∈ x.prevotes → mayPrevote s x v = true) ∧
    ((∀ v, v ∈ x.precommits → corrupt v = true) ∨ quorum x.prevotes = true) ∧
    t = ⟨s.history ++ [x],
      if quorum x.precommits then some (s.history.length, x.block) else none⟩ := by
  unfold advance at h
  obtain ⟨hg, ht⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq] at hg
  exact ⟨hg.1.1.1.1, hg.1.2, hg.2, (Option.some.inj ht).symm⟩

private theorem mayPrevote_honest {s : State} {x : Round} {v : Fin 4} (hv : corrupt v = false)
    (h : mayPrevote s x v = true) :
    (∀ j b, s.lock v = some (j, b) → b = x.block ∨ ∃ i, x.validRound = some i ∧ j ≤ i) ∧
    (∀ i, x.validRound = some i →
      ∃ old, s.history[i]? = some old ∧ old.block = x.block ∧ quorum old.prevotes = true) := by
  simp only [mayPrevote, hv, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨hc, hval⟩ := h
  constructor
  · intro j b hl
    rw [hl] at hc
    simp only [Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at hc
    exact hc
  · intro i hi
    rw [hi] at hval
    simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hval
    exact hval

private theorem lock_snoc (hs : List Round) (x : Round) (d d' : Option (Nat × Bool)) (v : Fin 4) :
    State.lock ⟨hs ++ [x], d⟩ v =
      if x.precommits.contains v = true then some (hs.length, x.block)
      else State.lock ⟨hs, d'⟩ v := by
  show (List.find? (fun p => p.1.precommits.contains v) (hs ++ [x]).zipIdx.reverse).map
      (fun p => (p.2, p.1.block)) =
    if x.precommits.contains v = true then some (hs.length, x.block)
    else (List.find? (fun p => p.1.precommits.contains v) hs.zipIdx.reverse).map
      (fun p => (p.2, p.1.block))
  rw [List.zipIdx_append, List.zipIdx_singleton, List.reverse_append, Nat.zero_add]
  show (List.find? (fun p => p.1.precommits.contains v)
      ((x, hs.length) :: hs.zipIdx.reverse)).map (fun p : Round × Nat => (p.2, p.1.block)) = _
  rw [List.find?_cons]
  show (match x.precommits.contains v with
      | true => some (x, hs.length)
      | false => List.find? (fun p => p.1.precommits.contains v) hs.zipIdx.reverse).map
        (fun p : Round × Nat => (p.2, p.1.block)) = _
  cases x.precommits.contains v <;> rfl

/-- What the guards of `advance` leave true of a history. -/
private structure Guarded (s : State) : Prop where
  lock : ∀ (v : Fin 4) (r : Nat) (R : Round), s.history[r]? = some R → R.precommits.contains v = true →
    ∃ (j : Nat) (Rj : Round), s.lock v = some (j, Rj.block) ∧ r ≤ j ∧ s.history[j]? = some Rj ∧
      Rj.precommits.contains v = true
  polka : ∀ (j : Nat) (R : Round) (v : Fin 4), s.history[j]? = some R → corrupt v = false →
    R.precommits.contains v = true → quorum R.prevotes = true
  stays : ∀ (r : Nat) (R : Round) (r' : Nat) (R' : Round), s.history[r]? = some R → 2 ≤ R.honestPrecommits → r < r' →
    s.history[r']? = some R' → quorum R'.prevotes = true → R'.block = R.block
  final : ∀ (d : Nat) (b : Bool), s.decision = some (d, b) → d + 1 = s.history.length ∧
    ∃ R : Round, s.history[d]? = some R ∧ R.block = b ∧ quorum R.prevotes = true

private theorem inv_init : Guarded {} where
  lock := fun _ _ _ h => by simp at h
  polka := fun _ _ _ h => by simp at h
  stays := fun _ _ _ _ h => by simp at h
  final := fun _ _ h => by simp at h

private theorem snoc_index {hs : List Round} {x : Round} {r : Nat} {R : Round}
    (hr : (hs ++ [x])[r]? = some R) :
    (r < hs.length ∧ hs[r]? = some R) ∨ (r = hs.length ∧ R = x) := by
  by_cases hlt : r < hs.length
  · rw [List.getElem?_append_left hlt] at hr
    exact Or.inl ⟨hlt, hr⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hr
    by_cases h0 : r - hs.length = 0
    · rw [h0] at hr
      have e : some x = some R := hr
      exact Or.inr ⟨by omega, (Option.some.inj e).symm⟩
    · obtain ⟨k, hk⟩ : ∃ k, r - hs.length = k + 1 := ⟨r - hs.length - 1, by omega⟩
      rw [hk] at hr
      simp at hr

private theorem snoc_old {hs : List Round} {x : Round} {r : Nat} {R : Round}
    (hr : hs[r]? = some R) : (hs ++ [x])[r]? = some R ∧ r < hs.length := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hr
  exact ⟨(List.getElem?_append_left hlt).trans hr, hlt⟩

private theorem inv_advance {s t : State} {x : Round} (inv : Guarded s) (h : advance s x = some t) :
    Guarded t := by
  obtain ⟨_, hpre, hg, rfl⟩ := advance_some h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v r R hr hc
    have hl := lock_snoc s.history x
      (if quorum x.precommits then some (s.history.length, x.block) else none) s.decision v
    by_cases hx : x.precommits.contains v = true
    · rw [ite_eq_left hx] at hl
      refine ⟨s.history.length, x, hl, ?_, List.getElem?_concat_length, hx⟩
      rcases snoc_index hr with ⟨hlt, _⟩ | ⟨he, _⟩ <;> omega
    · rw [ite_eq_right hx] at hl
      rcases snoc_index hr with ⟨_, hrOld⟩ | ⟨_, he⟩
      · obtain ⟨j, Rj, h1, h2, h3, h4⟩ := inv.lock v r R hrOld hc
        exact ⟨j, Rj, hl.trans h1, h2, (snoc_old h3).1, h4⟩
      · rw [he] at hc
        exact absurd hc hx
  · intro j R v hj hv hc
    rcases snoc_index hj with ⟨_, hjOld⟩ | ⟨_, he⟩
    · exact inv.polka j R v hjOld hv hc
    · rw [he] at hc ⊢
      exact honest_precommit_quorum hg hv hc
  · intro r R r' R' hr hA hlt hr' hq
    rcases snoc_index hr' with ⟨hlt', hr'Old⟩ | ⟨he', hR'⟩
    · rcases snoc_index hr with ⟨_, hrOld⟩ | ⟨he, _⟩
      · exact inv.stays r R r' R' hrOld hA hlt hr'Old hq
      · omega
    · rcases snoc_index hr with ⟨_, hrOld⟩ | ⟨he, _⟩
      · rw [hR'] at hq ⊢
        obtain ⟨v, hv, hvR, hvx⟩ := overlap R x hA hq
        obtain ⟨hcompat, hvalid⟩ := mayPrevote_honest hv (hpre v (List.contains_iff_mem.mp hvx))
        obtain ⟨j, Rj, hlock, hrj, hj, hvj⟩ := inv.lock v r R hrOld hvR
        rcases hcompat j Rj.block hlock with hb | ⟨i, hvr, hji⟩
        · by_cases hjr : j = r
          · rw [hjr] at hj
            have e : Rj = R := Option.some.inj (hj.symm.trans hrOld)
            exact hb.symm.trans (congrArg Round.block e)
          · exact hb.symm.trans
              (inv.stays r R j Rj hrOld hA (by omega) hj (inv.polka j Rj v hj hv hvj))
        · obtain ⟨old, ho, hob, hoq⟩ := hvalid i hvr
          by_cases hir : i = r
          · rw [hir] at ho
            have e : old = R := Option.some.inj (ho.symm.trans hrOld)
            exact hob.symm.trans (congrArg Round.block e)
          · exact hob.symm.trans (inv.stays r R i old hrOld hA (by omega) ho hoq)
      · omega
  · intro d b hd
    obtain ⟨hq, he⟩ := Option.ite_none_right_eq_some.mp hd
    cases he
    obtain ⟨v, hv, hc⟩ := quorum_honest x.precommits hq
    exact ⟨(List.length_append (as := s.history) (bs := [x])).symm,
      x, List.getElem?_concat_length, rfl,
      honest_precommit_quorum hg hv hc⟩

private theorem inv_foldl : ∀ (rs : List Round) (s t : State),
    Guarded s → rs.foldlM advance s = some t → Guarded t
  | [], s, t, inv, h => by
    rw [List.foldlM_nil] at h
    cases h
    exact inv
  | x :: rs, s, t, inv, h => by
    rw [List.foldlM_cons] at h
    cases ha : advance s x with
    | none =>
      rw [ha] at h
      cases h
    | some s' =>
      rw [ha] at h
      exact inv_foldl rs s' t (inv_advance inv ha) h

/-- **Two honest precommits fix the decision, on every replayed execution (`replay_lock`)**: in a
state `replay` reaches, a round in which two still-honest seats precommitted carries the block of
any decision. Nothing is assumed of the execution but that the guards of `advance` let it through. -/
theorem replay_lock {rs : List Round} {s : State} (h : replay rs = some s) (r : Nat) (R : Round)
    (hr : s.history[r]? = some R) (hA : 2 ≤ R.honestPrecommits) (d : Nat) (b : Bool)
    (hd : s.decision = some (d, b)) : b = R.block := by
  have inv : Guarded s := inv_foldl rs {} s inv_init h
  obtain ⟨hlen, Rd, hRd, hb, hq⟩ := inv.final d b hd
  obtain ⟨hrlt, _⟩ := List.getElem?_eq_some_iff.mp hr
  by_cases hrd : d = r
  · rw [hrd] at hRd
    have e : Rd = R := Option.some.inj (hRd.symm.trans hr)
    exact hb.symm.trans (congrArg Round.block e)
  · exact hb.symm.trans (inv.stays r R d Rd hr hA (by omega) hRd hq)

/-- A seat's precommit of a block in a round, by round number. -/
def State.votedAt (s : State) (v : Fin 4) (i : Nat) (b : Bool) : Bool :=
  s.history[i]?.any (fun r => r.block == b && r.precommits.contains v)

/-- Shares indexed by round and block, over every round of the execution. -/
def State.rounds (s : State) : ShareExposureState 4 (Nat × Bool) :=
  ⟨corrupt, fun v slot => s.votedAt v slot.1 slot.2⟩

private theorem two_honest_bits : ∀ e a0 a1 a2 a3 : Bool,
    1 < (if (!corrupt 0 && (e && a0)) = true then 1 else 0) +
        (if (!corrupt 1 && (e && a1)) = true then 1 else 0) +
        (if (!corrupt 2 && (e && a2)) = true then 1 else 0) +
        (if (!corrupt 3 && (e && a3)) = true then 1 else 0) →
    e = true ∧
      2 ≤ (if (!corrupt 0 && a0) = true then 1 else 0) + (if (!corrupt 1 && a1) = true then 1 else 0) +
        (if (!corrupt 2 && a2) = true then 1 else 0) + (if (!corrupt 3 && a3) = true then 1 else 0) := by
  decide

/-- **C2 holds of every replayed execution (`replay_lockC2`)**: the lock premise of
`voteRule_exposure_lt_threshold` at `f = 1`, with votes read from the execution. -/
theorem replay_lockC2 {rs : List Round} {s : State} (h : replay rs = some s) (r : Nat) (u : Bool)
    (hv : 1 < honestVotes corrupt s.votedAt r u) (v : Fin 4) (b : Bool)
    (hdec : s.decided v = some b) : b = u := by
  unfold honestVotes at hv
  rw [countFour] at hv
  cases hR : s.history[r]? with
  | none => simp [State.votedAt, hR] at hv
  | some R =>
    simp only [State.votedAt, hR, Option.any_some] at hv
    obtain ⟨he, hA⟩ := two_honest_bits _ _ _ _ _ hv
    have hA' : 2 ≤ R.honestPrecommits := by
      unfold Round.honestPrecommits
      rw [countFour]
      exact hA
    unfold State.decided at hdec
    split at hdec
    · cases hd : s.decision with
      | none =>
        rw [hd] at hdec
        cases hdec
      | some p =>
        obtain ⟨d, b'⟩ := p
        rw [hd] at hdec
        have hb : b' = b := Option.some.inj hdec
        exact hb.symm.trans ((replay_lock h r R hR hA' d b' hd).trans (beq_iff_eq.mp he))
    · cases hdec

/-- **The exposure bound on every replayed execution (`replay_exposure_lt_threshold`)**:
`voteRule_exposure_lt_threshold` with its lock premise discharged by `replay_lockC2`. Whatever
legal sequence of rounds led to a decision of `w`, a conflicting block has at most one honest
share out in any single round, and the adversary holds fewer than three of its shares there. -/
theorem replay_exposure_lt_threshold {rs : List Round} {s : State} (h : replay rs = some s)
    (r : Nat) (u w : Bool) (hne : u ≠ w) (hdec : s.decided 0 = some w) :
    s.rounds.honestExposure (r, u) ≤ 1 ∧ s.rounds.advShares (r, u) < 3 :=
  voteRule_exposure_lt_threshold s.rounds s.decided s.votedAt 1
    (show countBadFin 4 corrupt ≤ 1 by decide)
    (fun _ _ _ _ hp => hp) (fun r u hv v b _ hd => replay_lockC2 h r u hv v b hd)
    r u w hne 0 rfl hdec

/-- Two honest precommits of `false` in round 0 shut out a decision of `true` in round 1, with or
without a certificate named for it: the guards refuse both traces. With one honest precommit per
round (`six`) the other block is decided. -/
#tooth tooth_two_locks_refuse_other_decision :
    replay [⟨false, none, [0,1,3], [0,1]⟩, ⟨true, none, [0,1,3], [0,1,3]⟩] = none ∧
    replay [⟨false, none, [0,1,3], [0,1]⟩, ⟨true, some 0, [0,1,3], [0,1,3]⟩] = none ∧
    (∃ s, replay [⟨false, none, [0,1,3], [0,1]⟩, ⟨false, some 0, [0,1,3], [0,1,3]⟩] = some s ∧
      s.decision = some (1, false)) := by
  exact ⟨rfl, rfl, _, rfl, rfl⟩

end VoteReplay

open VoteReplay in
/-- The same checked execution has all four shares for the losing block when
rounds are pooled, but stays below three for every separate losing slot. -/
#tooth tooth_naturalRule_six_round_all_shares_leaked :
    ∃ s, replay six = some s ∧ s.history.length = 6 ∧
      s.decision = some (5, true) ∧ s.decided 0 = some true ∧
      s.voted 0 0 false = true ∧ s.voted 1 2 false = true ∧ s.voted 2 4 false = true ∧
      s.byBlock.corruptCount = 1 ∧ s.byBlock.honestExposure false = 3 ∧
      s.byBlock.advShares false = 4 ∧
      (∀ k : Nat, k ≤ 4 → ¬ (s.byBlock.advShares false < k)) ∧
      (∀ r : Fin 6, s.byRound.honestExposure (r, false) ≤ 1 ∧
        s.byRound.advShares (r, false) < 3) := by
  let s : State := ⟨six, some (5, true)⟩
  have hfour : s.byBlock.advShares false = 4 := by decide
  refine ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, hfour, ?_, ?_⟩
  · intro k hk hlt
    omega
  · intro r
    exact voteRule_exposure_lt_threshold s.byRound s.decided s.voted 1 (by decide)
      (fun _ _ _ _ h => h) (by decide) r false true (by decide) 0 rfl rfl

/-! ### Multi-Slot Threshold Key-Release Game → Single-Key `IND-CCA` KEM Reduction -/

/-- Abstract finite-coin KEM with degree-`d` (`k = d + 1`) uniform below-threshold shares. -/
structure KemScheme (KCoins ECoins SCoins : Nat) (EK DK CT Key : Type) where
  kPos    : 0 < KCoins
  ePos    : 0 < ECoins
  sPos    : 0 < SCoins
  keygen  : Fin KCoins → EK × DK
  encap   : EK → Fin ECoins → CT × Key
  randKey : Fin ECoins → Key
  decap   : DK → CT → Key

/-- Queries available in the `M`-slot threshold key-release `IND-CCA` game. -/
inductive MultiKemAsk (M : Nat) (CT : Type) : Type where
  /-- Request the next validator share of slot `m` (refused if `m` is the challenge slot and
  revealing another share would reach threshold `k`, or if `f + e < k` already caps shares at `k - 1`). -/
  | share     (slot : Fin M)
  /-- Corrupt / open full secret key of a non-challenge slot `m ≠ s*`. -/
  | openSlot  (slot : Fin M)
  /-- Decapsulate any ciphertext `ct` other than the challenge ciphertext `ct*` on `s*`. -/
  | decap     (slot : Fin M) (ct : CT)
  /-- Issue the single `IND-CCA` challenge on slot `s*` (must have `< k` revealed shares and not be
  full-opened). -/
  | challenge (slot : Fin M)

/-- Responses of the `M`-slot threshold key-release `IND-CCA` game. -/
inductive MultiKemAns (SCoins : Nat) (DK CT Key : Type) : Type where
  | shareAns     (sh : Option (Fin SCoins))
  | openSlotAns  (dk : Option DK)
  | decapAns     (k : Option Key)
  | challengeAns (chal : Option (CT × Key))

abbrev multiKemSpec (M SCoins : Nat) (DK CT Key : Type) : OracleSpec :=
  OracleSpec.single (MultiKemAsk M CT) (MultiKemAns SCoins DK CT Key)

/-- Queries of the single-key `IND-CCA` KEM game. -/
inductive SingleKemAsk (CT : Type) : Type where
  | decap     (ct : CT)
  | challenge

/-- Responses of the single-key `IND-CCA` KEM game. -/
inductive SingleKemAns (CT Key : Type) : Type where
  | decapAns     (k : Option Key)
  | challengeAns (chal : Option (CT × Key))

abbrev singleKemSpec (CT Key : Type) : OracleSpec :=
  OracleSpec.single (SingleKemAsk CT) (SingleKemAns CT Key)

/-- Mutable game state of the `M`-slot threshold release game (at reconstruction threshold `k`). -/
structure MultiKemState (M : Nat) (CT : Type) where
  sharesGiven : Fin M → Nat
  slotOpened  : Fin M → Bool
  challenged  : Option (Fin M × CT)

def MultiKemState.init (M : Nat) (CT : Type) : MultiKemState M CT where
  sharesGiven := fun _ => 0
  slotOpened  := fun _ => false
  challenged  := none

def MultiKemState.isShareBlocked {M : Nat} {CT : Type}
    (st : MultiKemState M CT) (k : Nat) (m : Fin M) : Bool :=
  match st.challenged with
  | some (sStar, _) => decide (m = sStar) && decide (k ≤ st.sharesGiven m + 1)
  | none            => decide (k ≤ st.sharesGiven m + 1)

def MultiKemState.isChalSlot {M : Nat} {CT : Type}
    (st : MultiKemState M CT) (m : Fin M) : Bool :=
  match st.challenged with
  | some (sStar, _) => decide (m = sStar)
  | none            => false

def MultiKemState.isForbiddenDecap {M : Nat} {CT : Type} [DecidableEq CT]
    (st : MultiKemState M CT) (m : Fin M) (ct : CT) : Bool :=
  match st.challenged with
  | some (sStar, ctStar) => decide (m = sStar ∧ ct = ctStar)
  | none                 => false

def MultiKemState.cannotChallenge {M : Nat} {CT : Type}
    (st : MultiKemState M CT) (k : Nat) (m : Fin M) : Bool :=
  st.challenged.isSome || st.slotOpened m || decide (k ≤ st.sharesGiven m)

private def popShareTape {SCoins : Nat} (hPos : 0 < SCoins) :
    (q : Nat) → Fin (powCoins SCoins q) → (q' : Nat) × Fin SCoins × Fin (powCoins SCoins q')
  | 0, sTape => ⟨0, ⟨0, hPos⟩, sTape⟩
  | q' + 1, sTape =>
    let p := finProdSplit sTape
    ⟨q', p.1, p.2⟩

/-- Run the `M`-slot threshold release game at threshold `k` (`0 < k`) and challenge bit `b` over
`q` share-coin draws `Fin (powCoins SCoins q)`. -/
def runMultiKemGame {KCoins ECoins SCoins M : Nat} {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat) (b : Bool)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins)
    (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)) :
    OracleComp (multiKemSpec M SCoins DK CT Key) Bool → Bool
  | .pure bit => bit
  | .query _ ask cont =>
    match ask with
    | .share m =>
      if st.isShareBlocked k m then
        runMultiKemGame K k b eks dks eCoin rCoin q st sTape (cont (.shareAns none))
      else
        let nxt := popShareTape K.sPos q sTape
        let st' := { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
        runMultiKemGame K k b eks dks eCoin rCoin nxt.1 st' nxt.2.2 (cont (.shareAns (some nxt.2.1)))
    | .openSlot m =>
      if st.isChalSlot m then
        runMultiKemGame K k b eks dks eCoin rCoin q st sTape (cont (.openSlotAns none))
      else
        let st' := { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
        runMultiKemGame K k b eks dks eCoin rCoin q st' sTape (cont (.openSlotAns (some (dks m))))
    | .decap m ct =>
      if st.isForbiddenDecap m ct then
        runMultiKemGame K k b eks dks eCoin rCoin q st sTape (cont (.decapAns none))
      else
        runMultiKemGame K k b eks dks eCoin rCoin q st sTape
          (cont (.decapAns (some (K.decap (dks m) ct))))
    | .challenge m =>
      if st.cannotChallenge k m then
        runMultiKemGame K k b eks dks eCoin rCoin q st sTape (cont (.challengeAns none))
      else
        let (ctStar, realK) := K.encap (eks m) eCoin
        let chalK := if b then K.randKey rCoin else realK
        let st' := { st with challenged := some (m, ctStar) }
        runMultiKemGame K k b eks dks eCoin rCoin q st' sTape
          (cont (.challengeAns (some (ctStar, chalK))))

/-- Run the single-key `IND-CCA` KEM game at challenge bit `b`. -/
def runSingleKemGame {KCoins ECoins SCoins : Nat} {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (b : Bool)
    (ek_t : EK) (dk_t : DK) (eCoin rCoin : Fin ECoins)
    (chalCt : Option CT) : OracleComp (singleKemSpec CT Key) Bool → Bool
  | .pure bit => bit
  | .query _ ask cont =>
    match ask with
    | .decap ct =>
      let forbidden :=
        match chalCt with
        | some ctStar => decide (ct = ctStar)
        | none        => false
      if forbidden then
        runSingleKemGame K b ek_t dk_t eCoin rCoin chalCt (cont (.decapAns none))
      else
        runSingleKemGame K b ek_t dk_t eCoin rCoin chalCt (cont (.decapAns (some (K.decap dk_t ct))))
    | .challenge =>
      if chalCt.isSome then
        runSingleKemGame K b ek_t dk_t eCoin rCoin chalCt (cont (.challengeAns none))
      else
        let (ctStar, realK) := K.encap ek_t eCoin
        let chalK := if b then K.randKey rCoin else realK
        runSingleKemGame K b ek_t dk_t eCoin rCoin (some ctStar)
          (cont (.challengeAns (some (ctStar, chalK))))

/-- **Black-Box `M`-Slot Key-Release → Single-Key `IND-CCA` KEM Reduction (`kemReleaseReductionAux`).**
Guesses target slot `idx : Fin M`: simulates shares `< k` on `idx` using `sTape` (degree-`d` Shamir
uniformity under `f + e < k`), forwards `decap` and `challenge` on `idx` to `singleKemSpec`, and
aborts with deterministic `false` (zero distinguishing contribution!) if `A` opens `idx` or issues
its valid challenge on a different slot `m ≠ idx`, or finishes without challenging `idx`. -/
def kemReleaseReductionAux {KCoins ECoins SCoins M : Nat} {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat)
    (idx : Fin M) (simDks : Fin M → DK)
    (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)) :
    OracleComp (multiKemSpec M SCoins DK CT Key) Bool →
    OracleComp (singleKemSpec CT Key) Bool
  | .pure bit =>
    match st.challenged with
    | some (sStar, _) => if sStar = idx then .pure bit else .pure false
    | none            => .pure false
  | .query _ ask cont =>
    match ask with
    | .share m =>
      if st.isShareBlocked k m then
        kemReleaseReductionAux K k idx simDks q st sTape (cont (.shareAns none))
      else
        let nxt := popShareTape K.sPos q sTape
        let st' := { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
        kemReleaseReductionAux K k idx simDks nxt.1 st' nxt.2.2 (cont (.shareAns (some nxt.2.1)))
    | .openSlot m =>
      if st.isChalSlot m then
        kemReleaseReductionAux K k idx simDks q st sTape (cont (.openSlotAns none))
      else if m = idx then
        .pure false
      else
        let st' := { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
        kemReleaseReductionAux K k idx simDks q st' sTape (cont (.openSlotAns (some (simDks m))))
    | .decap m ct =>
      if st.isForbiddenDecap m ct then
        kemReleaseReductionAux K k idx simDks q st sTape (cont (.decapAns none))
      else if m = idx then
        .query () (.decap ct) (fun ans =>
          match ans with
          | .decapAns kOpt => kemReleaseReductionAux K k idx simDks q st sTape (cont (.decapAns kOpt))
          | .challengeAns _ => .pure false)
      else
        kemReleaseReductionAux K k idx simDks q st sTape
          (cont (.decapAns (some (K.decap (simDks m) ct))))
    | .challenge m =>
      if st.cannotChallenge k m then
        kemReleaseReductionAux K k idx simDks q st sTape (cont (.challengeAns none))
      else if m = idx then
        .query () .challenge (fun ans =>
          match ans with
          | .challengeAns (some (ctStar, chalK)) =>
            let st' := { st with challenged := some (idx, ctStar) }
            kemReleaseReductionAux K k idx simDks q st' sTape
              (cont (.challengeAns (some (ctStar, chalK))))
          | _ => .pure false)
      else
        .pure false

/-- Top-level `kemReleaseReduction` adversary against `singleKemSpec`. -/
def kemReleaseReduction {KCoins ECoins SCoins M : Nat} {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k q : Nat)
    (idx : Fin M) (simCoins : Fin (powCoins KCoins M)) (sTape : Fin (powCoins SCoins q))
    (A : (Fin M → EK) → OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
    (ek_t : EK) : OracleComp (singleKemSpec CT Key) Bool :=
  let eks : Fin M → EK := fun j =>
    if j = idx then ek_t else (K.keygen (tupleGet simCoins j)).1
  let simDks : Fin M → DK := fun j => (K.keygen (tupleGet simCoins j)).2
  kemReleaseReductionAux K k idx simDks q (MultiKemState.init M CT) sTape (A eks)

/-- Extract the final state and output bit of `runMultiKemGame` together, to track which slot `s*`
(if any) was challenged. -/
def runMultiKemWithState {KCoins ECoins SCoins M : Nat} {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat) (b : Bool)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins)
    (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)) :
    OracleComp (multiKemSpec M SCoins DK CT Key) Bool → MultiKemState M CT × Bool
  | .pure bit => (st, bit)
  | .query _ ask cont =>
    match ask with
    | .share m =>
      if st.isShareBlocked k m then
        runMultiKemWithState K k b eks dks eCoin rCoin q st sTape (cont (.shareAns none))
      else
        let nxt := popShareTape K.sPos q sTape
        let st' := { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
        runMultiKemWithState K k b eks dks eCoin rCoin nxt.1 st' nxt.2.2 (cont (.shareAns (some nxt.2.1)))
    | .openSlot m =>
      if st.isChalSlot m then
        runMultiKemWithState K k b eks dks eCoin rCoin q st sTape (cont (.openSlotAns none))
      else
        let st' := { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
        runMultiKemWithState K k b eks dks eCoin rCoin q st' sTape (cont (.openSlotAns (some (dks m))))
    | .decap m ct =>
      if st.isForbiddenDecap m ct then
        runMultiKemWithState K k b eks dks eCoin rCoin q st sTape (cont (.decapAns none))
      else
        runMultiKemWithState K k b eks dks eCoin rCoin q st sTape
          (cont (.decapAns (some (K.decap (dks m) ct))))
    | .challenge m =>
      if st.cannotChallenge k m then
        runMultiKemWithState K k b eks dks eCoin rCoin q st sTape (cont (.challengeAns none))
      else
        let (ctStar, realK) := K.encap (eks m) eCoin
        let chalK := if b then K.randKey rCoin else realK
        let st' := { st with challenged := some (m, ctStar) }
        runMultiKemWithState K k b eks dks eCoin rCoin q st' sTape
          (cont (.challengeAns (some (ctStar, chalK))))

private theorem runMultiKemWithState_snd {KCoins ECoins SCoins M : Nat} {EK DK CT Key : Type}
    [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat) (b : Bool)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins) :
    ∀ (c : OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
      (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)),
      (runMultiKemWithState K k b eks dks eCoin rCoin q st sTape c).2 =
        runMultiKemGame K k b eks dks eCoin rCoin q st sTape c := by
  intro c
  induction c with
  | pure _ => intros; rfl
  | query _ ask cont ih =>
    intro q st sTape
    cases ask <;> dsimp only [runMultiKemWithState, runMultiKemGame] <;> split <;> exact ih _ _ _ _

/-- Once `st.challenged = some p`, `challenged` never changes and `p.1` was not `slotOpened` when
challenged. -/
private theorem runMultiKemWithState_preserves_chal {KCoins ECoins SCoins M : Nat}
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat) (b : Bool)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins) :
    ∀ (c : OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
      (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)) (p : Fin M × CT),
      st.challenged = some p →
      (runMultiKemWithState K k b eks dks eCoin rCoin q st sTape c).1.challenged = some p := by
  intro c
  induction c with
  | pure _ => intro _ _ _ _ h; exact h
  | query _ ask cont ih =>
    intro q st sTape p hCh
    cases ask with
    | share m =>
      dsimp only [runMultiKemWithState]
      split <;> exact ih _ _ _ _ p hCh
    | openSlot m =>
      dsimp only [runMultiKemWithState]
      split <;> exact ih _ _ _ _ p hCh
    | decap m ct =>
      dsimp only [runMultiKemWithState]
      split <;> exact ih _ _ _ _ p hCh
    | challenge m =>
      dsimp only [runMultiKemWithState]
      have hCannot : st.cannotChallenge k m = true := by
        unfold MultiKemState.cannotChallenge; rw [hCh]; rfl
      rw [hCannot]; simp only [↓reduceIte]
      exact ih _ q st sTape p hCh

private theorem runMultiKemWithState_opened_not_chal {KCoins ECoins SCoins M : Nat}
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat) (b : Bool)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins) :
    ∀ (c : OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
      (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)) (idx : Fin M),
      st.challenged = none → st.slotOpened idx = true →
      ∀ ct, (runMultiKemWithState K k b eks dks eCoin rCoin q st sTape c).1.challenged ≠ some (idx, ct) := by
  intro c
  induction c with
  | pure _ =>
    intro _ _ _ _ hNone _ ct hEq
    dsimp only [runMultiKemWithState] at hEq
    rw [hNone] at hEq; nomatch hEq
  | query _ ask cont ih =>
    intro q st sTape idx hNone hOpen ct
    cases ask with
    | share m =>
      dsimp only [runMultiKemWithState]
      cases hB : st.isShareBlocked k m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ (popShareTape K.sPos q sTape).1
          { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
          (popShareTape K.sPos q sTape).2.2 idx hNone hOpen ct
      · simp only [↓reduceIte]
        exact ih _ q st sTape idx hNone hOpen ct
    | openSlot m =>
      dsimp only [runMultiKemWithState]
      have hNotC : st.isChalSlot m = false := by unfold MultiKemState.isChalSlot; rw [hNone]
      rw [hNotC]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih _ q { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
        sTape idx hNone ?_ ct
      by_cases hm : idx = m
      · simp [hm]
      · simp [hm, hOpen]
    | decap m ct' =>
      dsimp only [runMultiKemWithState]
      cases hF : st.isForbiddenDecap m ct'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ q st sTape idx hNone hOpen ct
      · simp only [↓reduceIte]
        exact ih _ q st sTape idx hNone hOpen ct
    | challenge m =>
      dsimp only [runMultiKemWithState]
      by_cases hmi : m = idx
      · subst hmi
        have hCannot : st.cannotChallenge k m = true := by
          unfold MultiKemState.cannotChallenge; rw [hNone, hOpen]; rfl
        rw [hCannot]; simp only [↓reduceIte]
        exact ih _ q st sTape m hNone hOpen ct
      · cases hCan : st.cannotChallenge k m
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hPres := runMultiKemWithState_preserves_chal K k b eks dks eCoin rCoin
            (cont (.challengeAns (some ((K.encap (eks m) eCoin).1,
              if b then K.randKey rCoin else (K.encap (eks m) eCoin).2))))
            q { st with challenged := some (m, (K.encap (eks m) eCoin).1) } sTape
            (m, (K.encap (eks m) eCoin).1) rfl
          rw [hPres]
          intro hEq
          injection hEq with hPair
          exact hmi (congrArg Prod.fst hPair)
        · simp only [↓reduceIte]
          exact ih _ q st sTape idx hNone hOpen ct

/-- When `runMultiKemWithState` never issues a challenge (`challenged = none`), its output bit and
challenged status are completely independent of the challenge bit `b`! -/
private theorem runMultiKemWithState_unChallenged_indep_b {KCoins ECoins SCoins M : Nat}
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins) :
    ∀ (c : OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
      (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)),
      st.challenged = none →
      (∀ b : Bool, (runMultiKemWithState K k b eks dks eCoin rCoin q st sTape c).1.challenged = none) ∨
      (∃ sStar : Fin M, ∀ b : Bool,
        ∃ ct, (runMultiKemWithState K k b eks dks eCoin rCoin q st sTape c).1.challenged = some (sStar, ct)) := by
  intro c
  induction c with
  | pure _ =>
    intro _ _ _ hNone
    exact Or.inl (fun _ => hNone)
  | query _ ask cont ih =>
    intro q st sTape hNone
    cases ask with
    | share m =>
      dsimp only [runMultiKemWithState]
      have hBlkIndep : st.isShareBlocked k m = decide (k ≤ st.sharesGiven m + 1) := by
        unfold MultiKemState.isShareBlocked; rw [hNone]
      rw [hBlkIndep]
      cases hBlk : decide (k ≤ st.sharesGiven m + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ (popShareTape K.sPos q sTape).1
          { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
          (popShareTape K.sPos q sTape).2.2 hNone
      · simp only [↓reduceIte]
        exact ih _ q st sTape hNone
    | openSlot m =>
      dsimp only [runMultiKemWithState]
      have hNotC : st.isChalSlot m = false := by unfold MultiKemState.isChalSlot; rw [hNone]
      rw [hNotC]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ q { st with slotOpened := fun i => if i = m then true else st.slotOpened i } sTape hNone
    | decap m ct =>
      dsimp only [runMultiKemWithState]
      have hNotF : st.isForbiddenDecap m ct = false := by unfold MultiKemState.isForbiddenDecap; rw [hNone]
      rw [hNotF]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ q st sTape hNone
    | challenge m =>
      dsimp only [runMultiKemWithState]
      cases hCannot : st.cannotChallenge k m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Or.inr ⟨m, fun b => ⟨(K.encap (eks m) eCoin).1, ?_⟩⟩
        exact runMultiKemWithState_preserves_chal K k b eks dks eCoin rCoin _ q
          { st with challenged := some (m, (K.encap (eks m) eCoin).1) } sTape _ rfl
      · simp only [↓reduceIte]
        exact ih _ q st sTape hNone

private theorem runMultiKemWithState_eq_when_none {KCoins ECoins SCoins M : Nat}
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat)
    (eks : Fin M → EK) (dks : Fin M → DK) (eCoin rCoin : Fin ECoins) :
    ∀ (c : OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
      (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q)),
      st.challenged = none →
      (runMultiKemWithState K k false eks dks eCoin rCoin q st sTape c).1.challenged = none →
      runMultiKemWithState K k false eks dks eCoin rCoin q st sTape c =
        runMultiKemWithState K k true eks dks eCoin rCoin q st sTape c := by
  intro c
  induction c with
  | pure _ => intros; rfl
  | query _ ask cont ih =>
    intro q st sTape hNone hResNone
    cases ask with
    | share m =>
      dsimp only [runMultiKemWithState] at hResNone ⊢
      cases hB : st.isShareBlocked k m
      · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hResNone ⊢
        exact ih _ (popShareTape K.sPos q sTape).1
          { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
          (popShareTape K.sPos q sTape).2.2 hNone hResNone
      · simp only [hB, ↓reduceIte] at hResNone ⊢
        exact ih _ q st sTape hNone hResNone
    | openSlot m =>
      dsimp only [runMultiKemWithState] at hResNone ⊢
      cases hC : st.isChalSlot m
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hResNone ⊢
        exact ih _ q { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
          sTape hNone hResNone
      · simp only [hC, ↓reduceIte] at hResNone ⊢
        exact ih _ q st sTape hNone hResNone
    | decap m ct =>
      dsimp only [runMultiKemWithState] at hResNone ⊢
      cases hF : st.isForbiddenDecap m ct
      · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hResNone ⊢
        exact ih _ q st sTape hNone hResNone
      · simp only [hF, ↓reduceIte] at hResNone ⊢
        exact ih _ q st sTape hNone hResNone
    | challenge m =>
      dsimp only [runMultiKemWithState] at hResNone ⊢
      cases hCan : st.cannotChallenge k m
      · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hResNone
        have hPres := runMultiKemWithState_preserves_chal K k false eks dks eCoin rCoin
          (cont (.challengeAns (some ((K.encap (eks m) eCoin).1, (K.encap (eks m) eCoin).2))))
          q { st with challenged := some (m, (K.encap (eks m) eCoin).1) } sTape
          (m, (K.encap (eks m) eCoin).1) rfl
        rw [hPres] at hResNone
        nomatch hResNone
      · simp only [hCan, ↓reduceIte] at hResNone ⊢
        exact ih _ q st sTape hNone hResNone

/-- **Pointwise Exact Simulation of `kemReleaseReductionAux` (`kemReleaseReductionAux_exact`).**
Under the swapped key tuple `fullEks / fullDks` (`ek_t = fullEks idx`, `dk_t = fullDks idx`),
running `kemReleaseReductionAux` inside `runSingleKemGame` outputs `multiRes.2` when
`multiRes.1.challenged = some (idx, _)` and `false` otherwise! -/
private theorem kemReleaseReductionAux_exact {KCoins ECoins SCoins M : Nat}
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k : Nat) (b : Bool)
    (idx : Fin M) (simDks : Fin M → DK) (ek_t : EK) (dk_t : DK) (eCoin rCoin : Fin ECoins)
    (eks : Fin M → EK) (hEkIdx : eks idx = ek_t) :
    ∀ (c : OracleComp (multiKemSpec M SCoins DK CT Key) Bool)
      (q : Nat) (st : MultiKemState M CT) (sTape : Fin (powCoins SCoins q))
      (chalCt : Option CT),
      (st.slotOpened idx = false) →
      ((st.challenged = none ∧ chalCt = none) ∨
       (∃ ct₀, st.challenged = some (idx, ct₀) ∧ chalCt = some ct₀)) →
      runSingleKemGame K b ek_t dk_t eCoin rCoin chalCt
        (kemReleaseReductionAux K k idx simDks q st sTape c) =
      (match (runMultiKemWithState K k b eks (fun j => if j = idx then dk_t else simDks j)
                eCoin rCoin q st sTape c).1.challenged with
       | some (sStar, _) =>
         if sStar = idx then
           (runMultiKemWithState K k b eks (fun j => if j = idx then dk_t else simDks j)
             eCoin rCoin q st sTape c).2
         else false
       | none            => false) := by
  intro c
  induction c with
  | pure bit =>
    intro q st sTape chalCt _ _
    dsimp only [kemReleaseReductionAux, runMultiKemWithState]
    cases st.challenged with
    | none => rfl
    | some p =>
      by_cases hp : p.1 = idx <;> simp [hp, runSingleKemGame]
  | query _ ask cont ih =>
    intro q st sTape chalCt hNotOpen hSync
    cases ask with
    | share m =>
      simp only [kemReleaseReductionAux, runMultiKemWithState]
      cases hBlk : st.isShareBlocked k m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ (popShareTape K.sPos q sTape).1
          { st with sharesGiven := fun i => if i = m then st.sharesGiven m + 1 else st.sharesGiven i }
          (popShareTape K.sPos q sTape).2.2 chalCt hNotOpen hSync
      · simp only [↓reduceIte]
        exact ih _ q st sTape chalCt hNotOpen hSync
    | openSlot m =>
      simp only [kemReleaseReductionAux, runMultiKemWithState]
      cases hChal : st.isChalSlot m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hmi : m = idx
        · subst hmi
          simp only [↓reduceIte, runSingleKemGame]
          rcases hSync with ⟨hStNone, _⟩ | ⟨ct₀, hStSome, _⟩
          · have hNev := runMultiKemWithState_opened_not_chal K k b eks
              (fun j => if j = m then dk_t else simDks j) eCoin rCoin
              (cont (.openSlotAns (some dk_t))) q
              { st with slotOpened := fun i => if i = m then true else st.slotOpened i } sTape m
              hStNone (by simp)
            cases hOut : (runMultiKemWithState K k b eks (fun j => if j = m then dk_t else simDks j)
                eCoin rCoin q { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
                sTape (cont (.openSlotAns (some dk_t)))).1.challenged with
            | none => rfl
            | some p =>
              by_cases hp : p.1 = m
              · exfalso; exact hNev p.2 (by rw [hOut]; cases p; subst hp; rfl)
              · exact (ite_eq_right hp).symm
          · unfold MultiKemState.isChalSlot at hChal
            rw [hStSome] at hChal
            simp at hChal
        · simp only [hmi, ↓reduceIte]
          refine ih _ q { st with slotOpened := fun i => if i = m then true else st.slotOpened i }
            sTape chalCt ?_ hSync
          have hne : idx ≠ m := fun e => hmi e.symm
          simp [hne, hNotOpen]
      · simp only [↓reduceIte]
        exact ih _ q st sTape chalCt hNotOpen hSync
    | decap m ct =>
      simp only [kemReleaseReductionAux, runMultiKemWithState]
      cases hForb : st.isForbiddenDecap m ct
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hmi : m = idx
        · subst hmi
          simp only [↓reduceIte, runSingleKemGame]
          rcases hSync with ⟨hStNone, rfl⟩ | ⟨ct₀, hStSome, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih _ q st sTape none hNotOpen (Or.inl ⟨hStNone, rfl⟩)
          · unfold MultiKemState.isForbiddenDecap at hForb
            rw [hStSome] at hForb
            have hCtNe : decide (ct = ct₀) = false := by simpa using hForb
            simp only [hCtNe, Bool.false_eq_true, ↓reduceIte]
            exact ih _ q st sTape (some ct₀) hNotOpen (Or.inr ⟨ct₀, hStSome, rfl⟩)
        · simp only [hmi, ↓reduceIte]
          exact ih _ q st sTape chalCt hNotOpen hSync
      · simp only [↓reduceIte]
        exact ih _ q st sTape chalCt hNotOpen hSync
    | challenge m =>
      simp only [kemReleaseReductionAux, runMultiKemWithState]
      cases hCan : st.cannotChallenge k m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hStNone : st.challenged = none := by
          unfold MultiKemState.cannotChallenge at hCan
          cases hc : st.challenged with
          | none => rfl
          | some _ => rw [hc] at hCan; simp at hCan
        have hCNone : chalCt = none := by
          rcases hSync with ⟨_, hC⟩ | ⟨_, hS, _⟩
          · exact hC
          · rw [hStNone] at hS; nomatch hS
        by_cases hmi : m = idx
        · subst hmi
          rw [hCNone, hEkIdx]
          simp only [↓reduceIte, runSingleKemGame, Option.isSome_none, Bool.false_eq_true]
          exact ih _ q { st with challenged := some (m, (K.encap ek_t eCoin).1) }
            sTape (some (K.encap ek_t eCoin).1) hNotOpen
            (Or.inr ⟨(K.encap ek_t eCoin).1, rfl, rfl⟩)
        · simp only [hmi, ↓reduceIte, runSingleKemGame]
          have hPres := runMultiKemWithState_preserves_chal K k b eks
            (fun j => if j = idx then dk_t else simDks j) eCoin rCoin
            (cont (.challengeAns (some ((K.encap (eks m) eCoin).1,
              if b then K.randKey rCoin else (K.encap (eks m) eCoin).2))))
            q { st with challenged := some (m, (K.encap (eks m) eCoin).1) } sTape
            (m, (K.encap (eks m) eCoin).1) rfl
          rw [hPres]
          exact (ite_eq_right hmi).symm
      · simp only [↓reduceIte]
        exact ih _ q st sTape chalCt hNotOpen hSync

/-- Distinguishing advantage `|Pr[A = true | b = false] - Pr[A = true | b = true]|` in the
`M`-slot threshold release game. -/
def multiKemReleaseAdv {KCoins ECoins SCoins M : Nat} {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k q : Nat)
    (A : (Fin M → EK) → OracleComp (multiKemSpec M SCoins DK CT Key) Bool) : QProb :=
  let C_game := powCoins KCoins M * (ECoins * (ECoins * powCoins SCoins q))
  let cnt (b : Bool) : Nat :=
    countBadFin C_game fun ω =>
      let (kTuple, r1) := finProdSplit ω
      let (eCoin, r2) := finProdSplit r1
      let (rCoin, sTape) := finProdSplit r2
      let eks := fun j => (K.keygen (tupleGet kTuple j)).1
      let dks := fun j => (K.keygen (tupleGet kTuple j)).2
      runMultiKemGame K k b eks dks eCoin rCoin q (MultiKemState.init M CT) sTape (A eks)
  ⟨natAbsDiff (cnt false) (cnt true),
   C_game,
   Nat.mul_pos (powCoins_pos K.kPos M) (Nat.mul_pos K.ePos (Nat.mul_pos K.ePos (powCoins_pos K.sPos q)))⟩

/-- Distinguishing advantage of `kemReleaseReduction` in the single-key `IND-CCA` KEM game. -/
def reducedSingleKemCcaAdv {KCoins ECoins SCoins M : Nat} (hM : 0 < M)
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k q : Nat)
    (A : (Fin M → EK) → OracleComp (multiKemSpec M SCoins DK CT Key) Bool) : QProb :=
  let C_tail := ECoins * (ECoins * powCoins SCoins q)
  let C_single := M * ((KCoins * powCoins KCoins M) * C_tail)
  let cnt (b : Bool) : Nat :=
    countBadFin C_single fun ω =>
      let (idx, rest0) := finProdSplit ω
      let (ksPair, r1) := finProdSplit rest0
      let (tCoin, simCoins) := finProdSplit ksPair
      let (eCoin, r2) := finProdSplit r1
      let (rCoin, sTape) := finProdSplit r2
      let (ek_t, dk_t) := K.keygen tCoin
      runSingleKemGame K b ek_t dk_t eCoin rCoin none
        (kemReleaseReduction K k q idx simCoins sTape A ek_t)
  ⟨natAbsDiff (cnt false) (cnt true),
   C_single,
   Nat.mul_pos hM (Nat.mul_pos (Nat.mul_pos K.kPos (powCoins_pos K.kPos M))
     (Nat.mul_pos K.ePos (Nat.mul_pos K.ePos (powCoins_pos K.sPos q))))⟩

private theorem int_natAbs_eq {a b c d : Nat}
    (h : (a : Int) - (b : Int) = (c : Int) - (d : Int)) :
    natAbsDiff a b = natAbsDiff c d := by
  unfold natAbsDiff
  omega

/-- **Exact `M`-Slot Key-Release → Single-Key `IND-CCA` KEM Advantage Equality
(`kemReleaseReduction_advantage_eq`, Result 4 of `pqtr`).**
Cross-multiplied exact rational equality `Adv^{rel}_M(A) = M · Adv^{cca}_{KEM}(R(A))` (hence mutual
`QProb.le` in both directions!). -/
theorem kemReleaseReduction_advantage_eq {KCoins ECoins SCoins M : Nat} (hM : 0 < M)
    {EK DK CT Key : Type} [DecidableEq CT]
    (K : KemScheme KCoins ECoins SCoins EK DK CT Key) (k q : Nat)
    (A : (Fin M → EK) → OracleComp (multiKemSpec M SCoins DK CT Key) Bool) :
    QProb.le (multiKemReleaseAdv K k q A)
      (QProbAux.scaleNat M (reducedSingleKemCcaAdv hM K k q A)) ∧
    QProb.le (QProbAux.scaleNat M (reducedSingleKemCcaAdv hM K k q A))
      (multiKemReleaseAdv K k q A) := by
  let M_keys := powCoins KCoins M
  let C_tail := ECoins * (ECoins * powCoins SCoins q)
  let multiOut (b : Bool) (fullKeys : Fin M_keys) (tail : Fin C_tail) : MultiKemState M CT × Bool :=
    let (eCoin, r2) := finProdSplit tail
    let (rCoin, sTape) := finProdSplit r2
    let eks := fun j => (K.keygen (tupleGet fullKeys j)).1
    let dks := fun j => (K.keygen (tupleGet fullKeys j)).2
    runMultiKemWithState K k b eks dks eCoin rCoin q (MultiKemState.init M CT) sTape (A eks)
  -- For each `idx : Fin M` and `b : Bool`, permute `Fin (KCoins * M_keys)` via `tupleSwap idx`.
  have hSingleCount : ∀ (b : Bool) (idx : Fin M),
      qsum ((KCoins * M_keys) * C_tail) (fun rest0 =>
        let (ksPair, tail) := finProdSplit rest0
        let (tCoin, simCoins) := finProdSplit ksPair
        let (eCoin, r2) := finProdSplit tail
        let (rCoin, sTape) := finProdSplit r2
        let (ek_t, dk_t) := K.keygen tCoin
        if runSingleKemGame K b ek_t dk_t eCoin rCoin none
          (kemReleaseReduction K k q idx simCoins sTape A ek_t)
        then 1 else 0) =
      KCoins * qsum (M_keys * C_tail) (fun u =>
        let (fullKeys, tail) := finProdSplit u
        let res := multiOut b fullKeys tail
        match res.1.challenged with
        | some (sStar, _) => if sStar = idx && res.2 then 1 else 0
        | none            => 0) := by
    intro b idx
    let swapKP : Fin (KCoins * M_keys) → Fin (KCoins * M_keys) := fun kp =>
      let (t, sim) := finProdSplit kp
      let (t', sim') := tupleSwap idx t sim
      finProdJoin t' sim'
    have hSwapInvol : ∀ kp, swapKP (swapKP kp) = kp := by
      intro kp; dsimp [swapKP]; simp only [finProdSplit_join]
      have hInv := tupleSwap_invol idx (finProdSplit kp).1 (finProdSplit kp).2
      dsimp only at hInv; rw [Prod.mk.injEq] at hInv
      rw [hInv.1, hInv.2, finProdJoin_split]
    have hSwapInj : Function.Injective swapKP := fun x y h => by
      have := congrArg swapKP h; simpa [hSwapInvol] using this
    let liftPerm : Fin ((KCoins * M_keys) * C_tail) → Fin ((KCoins * M_keys) * C_tail) :=
      fun w =>
        let p := finProdSplit w
        finProdJoin (swapKP p.1) p.2
    have hLiftInj : Function.Injective liftPerm :=
      finProdJoin_injective_fiber swapKP (fun _ t => t) hSwapInj (fun _ _ _ h => h)
    rw [← qsum_perm _ _ liftPerm hLiftInj]
    rw [qsum_mul_prod (KCoins * M_keys) C_tail]
    have hEach : ∀ kp : Fin (KCoins * M_keys),
        qsum C_tail (fun tail =>
          let (ksPair, tail') := finProdSplit (liftPerm (finProdJoin kp tail))
          let (tCoin, simCoins) := finProdSplit ksPair
          let (eCoin, r2) := finProdSplit tail'
          let (rCoin, sTape) := finProdSplit r2
          let (ek_t, dk_t) := K.keygen tCoin
          if runSingleKemGame K b ek_t dk_t eCoin rCoin none
            (kemReleaseReduction K k q idx simCoins sTape A ek_t)
          then 1 else 0) =
        qsum C_tail (fun tail =>
          let fullKeys := (finProdSplit kp).2
          let res := multiOut b fullKeys tail
          match res.1.challenged with
          | some (sStar, _) => if sStar = idx && res.2 then 1 else 0
          | none            => 0) := by
      intro kp
      apply qsum_congr; intro tail
      dsimp only [liftPerm, swapKP]
      simp only [finProdSplit_join]
      let dummy := (finProdSplit kp).1
      let fullKeys := (finProdSplit kp).2
      let sw := tupleSwap idx dummy fullKeys
      have hSwBack : tupleSwap idx sw.1 sw.2 = (dummy, fullKeys) := tupleSwap_invol idx dummy fullKeys
      have hCoord : ∀ j : Fin M,
          (if j = idx then sw.1 else tupleGet sw.2 j) = tupleGet fullKeys j := by
        intro j
        have hGet := tupleGet_tupleSwap idx sw.1 sw.2 j
        rw [hSwBack] at hGet
        exact hGet.symm
      have hEks : (fun j : Fin M =>
            if j = idx then (K.keygen sw.1).1 else (K.keygen (tupleGet sw.2 j)).1) =
          (fun j : Fin M => (K.keygen (tupleGet fullKeys j)).1) := by
        funext j; rw [← hCoord j]; by_cases h : j = idx <;> simp [h]
      have hDks : (fun j : Fin M =>
            if j = idx then (K.keygen sw.1).2 else (K.keygen (tupleGet sw.2 j)).2) =
          (fun j : Fin M => (K.keygen (tupleGet fullKeys j)).2) := by
        funext j; rw [← hCoord j]; by_cases h : j = idx <;> simp [h]
      have hEkAtIdx : (K.keygen (tupleGet fullKeys idx)).1 = (K.keygen sw.1).1 := by
        rw [← hCoord idx]; simp
      have hExact := kemReleaseReductionAux_exact K k b idx
        (fun j => (K.keygen (tupleGet sw.2 j)).2) (K.keygen sw.1).1 (K.keygen sw.1).2
        (finProdSplit tail).1 (finProdSplit (finProdSplit tail).2).1
        (fun j => (K.keygen (tupleGet fullKeys j)).1) hEkAtIdx
        (A (fun j => (K.keygen (tupleGet fullKeys j)).1))
        q (MultiKemState.init M CT) (finProdSplit (finProdSplit tail).2).2 none
        rfl (Or.inl ⟨rfl, rfl⟩)
      rw [hDks] at hExact
      have hRedRun : runSingleKemGame K b (K.keygen sw.1).1 (K.keygen sw.1).2
          (finProdSplit tail).1 (finProdSplit (finProdSplit tail).2).1 none
          (kemReleaseReduction K k q idx sw.2 (finProdSplit (finProdSplit tail).2).2 A (K.keygen sw.1).1) =
        (match (multiOut b fullKeys tail).1.challenged with
         | some (sStar, _) => if sStar = idx then (multiOut b fullKeys tail).2 else false
         | none            => false) := by
        dsimp only [kemReleaseReduction, multiOut]
        rw [hEks]
        exact hExact
      dsimp only [sw] at hRedRun
      rw [hRedRun]
      cases (multiOut b fullKeys tail).1.challenged with
      | none => rfl
      | some p =>
        by_cases hp : p.1 = idx <;>
          cases (multiOut b fullKeys tail).2 <;>
          simp [hp]
    rw [qsum_congr hEach, qsum_mul_prod KCoins M_keys]
    simp only [finProdSplit_join]
    have hConst : qsum KCoins (fun _ : Fin KCoins =>
          qsum M_keys (fun fullKeys =>
            qsum C_tail (fun tail =>
              let res := multiOut b fullKeys tail
              match res.1.challenged with
              | some (sStar, _) => if sStar = idx && res.2 then 1 else 0
              | none            => 0))) =
        KCoins * qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut b fullKeys tail
          match res.1.challenged with
          | some (sStar, _) => if sStar = idx && res.2 then 1 else 0
          | none            => 0) := by
      rw [qsum_const, qsum_mul_prod M_keys C_tail]
      simp only [finProdSplit_join]
    exact hConst
  -- Sum over `idx : Fin M`: for every `u`, at most one `idx` equals `sStar`, so summing over `idx`
  -- yields `1` iff `res.1.challenged.isSome && res.2`.
  have hSumIdx : ∀ b : Bool,
      qsum (M * ((KCoins * M_keys) * C_tail)) (fun ω =>
        let (idx, rest0) := finProdSplit ω
        let (ksPair, tail) := finProdSplit rest0
        let (tCoin, simCoins) := finProdSplit ksPair
        let (eCoin, r2) := finProdSplit tail
        let (rCoin, sTape) := finProdSplit r2
        let (ek_t, dk_t) := K.keygen tCoin
        if runSingleKemGame K b ek_t dk_t eCoin rCoin none
          (kemReleaseReduction K k q idx simCoins sTape A ek_t)
        then 1 else 0) =
      KCoins * qsum (M_keys * C_tail) (fun u =>
        let (fullKeys, tail) := finProdSplit u
        let res := multiOut b fullKeys tail
        if res.1.challenged.isSome && res.2 then 1 else 0) := by
    intro b
    rw [qsum_mul_prod M ((KCoins * M_keys) * C_tail)]
    simp only [finProdSplit_join]
    rw [qsum_congr (hSingleCount b), qsum_mul_left]
    apply congrArg (KCoins * ·)
    -- Swap outer `qsum M` and inner `qsum (M_keys * C_tail)` via `qsum_fiber_partition` / induction.
    have hPoint : ∀ u : Fin (M_keys * C_tail),
        qsum M (fun idx =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut b fullKeys tail
          match res.1.challenged with
          | some (sStar, _) => if sStar = idx && res.2 then 1 else 0
          | none            => 0) =
        (let (fullKeys, tail) := finProdSplit u
         let res := multiOut b fullKeys tail
         if res.1.challenged.isSome && res.2 then 1 else 0) := by
      intro u
      dsimp only
      cases hCh : (multiOut b (finProdSplit u).1 (finProdSplit u).2).1.challenged with
      | none => simp [qsum_const]
      | some p =>
        cases hBit : (multiOut b (finProdSplit u).1 (finProdSplit u).2).2
        · simp [qsum_const]
        · simp only [Option.isSome_some, Bool.and_true, ↓reduceIte]
          -- Exact sum of `if p.1 = idx then 1 else 0` over `Fin M` is `1`:
          have hPart1 := qsum_fiber_partition 1 M (fun _ => p.1) (fun _ => 1)
          simp only [qsum_const, Nat.one_mul] at hPart1
          exact (qsum_congr fun idx => by by_cases hpi : p.1 = idx <;> simp [hpi]).trans hPart1.symm
    have hSwapSums : ∀ (L : Nat) (g : Fin M → Fin L → Nat),
        qsum M (fun idx => qsum L (fun u => g idx u)) =
          qsum L (fun u => qsum M (fun idx => g idx u)) := by
      intro L
      induction L with
      | zero => intros; simp [qsum_const]
      | succ L' ihL =>
        intro g
        simp only [qsum]
        rw [qsum_add, ihL (fun idx u => g idx u.castSucc)]
    rw [hSwapSums, qsum_congr hPoint]
  -- On every `u` where `challenged = none`, `multiOut false = multiOut true`, so unchallenged runs
  -- cancel identically between `b = false` and `b = true`!
  have hDiffEq :
      natAbsDiff
        (qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut false fullKeys tail
          if res.1.challenged.isSome && res.2 then 1 else 0))
        (qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut true fullKeys tail
          if res.1.challenged.isSome && res.2 then 1 else 0)) =
      natAbsDiff
        (qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          if (multiOut false fullKeys tail).2 then 1 else 0))
        (qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          if (multiOut true fullKeys tail).2 then 1 else 0)) := by
    apply int_natAbs_eq
    have hSplitUnchal : ∀ b : Bool,
        qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          if (multiOut b fullKeys tail).2 then 1 else 0) =
        qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut b fullKeys tail
          if res.1.challenged.isSome && res.2 then 1 else 0) +
        qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut b fullKeys tail
          if !res.1.challenged.isSome && res.2 then 1 else 0) := by
      intro b
      rw [← qsum_add]
      apply qsum_congr; intro u
      dsimp only
      cases (multiOut b (finProdSplit u).1 (finProdSplit u).2).1.challenged <;>
        cases (multiOut b (finProdSplit u).1 (finProdSplit u).2).2 <;> rfl
    have hUnchalSame :
        qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut false fullKeys tail
          if !res.1.challenged.isSome && res.2 then 1 else 0) =
        qsum (M_keys * C_tail) (fun u =>
          let (fullKeys, tail) := finProdSplit u
          let res := multiOut true fullKeys tail
          if !res.1.challenged.isSome && res.2 then 1 else 0) := by
      apply qsum_congr; intro u
      dsimp only
      let fk := (finProdSplit u).1
      let tl := (finProdSplit u).2
      have hOr := runMultiKemWithState_unChallenged_indep_b K k
        (fun j => (K.keygen (tupleGet fk j)).1) (fun j => (K.keygen (tupleGet fk j)).2)
        (finProdSplit tl).1 (finProdSplit (finProdSplit tl).2).1
        (A (fun j => (K.keygen (tupleGet fk j)).1))
        q (MultiKemState.init M CT) (finProdSplit (finProdSplit tl).2).2 rfl
      rcases hOr with hBothNone | ⟨sStar, hBothSome⟩
      · have hEqOut :
            multiOut false (finProdSplit u).1 (finProdSplit u).2 =
              multiOut true (finProdSplit u).1 (finProdSplit u).2 :=
          runMultiKemWithState_eq_when_none K k
            (fun j => (K.keygen (tupleGet fk j)).1) (fun j => (K.keygen (tupleGet fk j)).2)
            (finProdSplit tl).1 (finProdSplit (finProdSplit tl).2).1
            (A (fun j => (K.keygen (tupleGet fk j)).1))
            q (MultiKemState.init M CT) (finProdSplit (finProdSplit tl).2).2 rfl (hBothNone false)
        rw [hEqOut]
      · obtain ⟨ct0, h0⟩ := hBothSome false
        obtain ⟨ct1, h1⟩ := hBothSome true
        have h0' : (multiOut false (finProdSplit u).1 (finProdSplit u).2).1.challenged = some (sStar, ct0) := h0
        have h1' : (multiOut true (finProdSplit u).1 (finProdSplit u).2).1.challenged = some (sStar, ct1) := h1
        have hL0 : (!(multiOut false (finProdSplit u).1 (finProdSplit u).2).1.challenged.isSome &&
                    (multiOut false (finProdSplit u).1 (finProdSplit u).2).2) = false := by
          rw [h0']; rfl
        have hR0 : (!(multiOut true (finProdSplit u).1 (finProdSplit u).2).1.challenged.isSome &&
                    (multiOut true (finProdSplit u).1 (finProdSplit u).2).2) = false := by
          rw [h1']; rfl
        simp only [hL0, hR0]
    rw [hSplitUnchal false, hSplitUnchal true, hUnchalSame]
    omega
  -- Put numerator and denominator together!
  unfold QProb.le QProbAux.scaleNat multiKemReleaseAdv reducedSingleKemCcaAdv
  dsimp only
  unfold countBadFin countBad
  simp only [id_eq]
  have hMultiSnd : ∀ b : Bool,
      qsum (M_keys * C_tail) (fun ω =>
        let (kTuple, r1) := finProdSplit ω
        let (eCoin, r2) := finProdSplit r1
        let (rCoin, sTape) := finProdSplit r2
        let eks := fun j => (K.keygen (tupleGet kTuple j)).1
        let dks := fun j => (K.keygen (tupleGet kTuple j)).2
        if runMultiKemGame K k b eks dks eCoin rCoin q (MultiKemState.init M CT) sTape (A eks)
        then 1 else 0) =
      qsum (M_keys * C_tail) (fun u =>
        let (fullKeys, tail) := finProdSplit u
        if (multiOut b fullKeys tail).2 then 1 else 0) := by
    intro b
    apply qsum_congr; intro u
    have hEqSnd : runMultiKemGame K k b
        (fun j => (K.keygen (tupleGet (finProdSplit u).1 j)).1)
        (fun j => (K.keygen (tupleGet (finProdSplit u).1 j)).2)
        (finProdSplit (finProdSplit u).2).1
        (finProdSplit (finProdSplit (finProdSplit u).2).2).1
        q (MultiKemState.init M CT)
        (finProdSplit (finProdSplit (finProdSplit u).2).2).2
        (A (fun j => (K.keygen (tupleGet (finProdSplit u).1 j)).1)) =
      (multiOut b (finProdSplit u).1 (finProdSplit u).2).2 :=
      (runMultiKemWithState_snd K k b _ _ _ _ _ _ _ _).symm
    dsimp only
    rw [hEqSnd]
  rw [hSumIdx false, hSumIdx true, hMultiSnd false, hMultiSnd true]
  have hScaleDiff : ∀ x y : Nat, natAbsDiff (KCoins * x) (KCoins * y) = KCoins * natAbsDiff x y := by
    intro x y; unfold natAbsDiff
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
  rw [hScaleDiff, hDiffEq]
  let D := natAbsDiff
    (qsum (M_keys * C_tail) (fun u => if (multiOut false (finProdSplit u).1 (finProdSplit u).2).2 then 1 else 0))
    (qsum (M_keys * C_tail) (fun u => if (multiOut true (finProdSplit u).1 (finProdSplit u).2).2 then 1 else 0))
  have hCross : D * (M * (KCoins * M_keys * C_tail)) =
      M * (KCoins * D) * (M_keys * C_tail) := by
    calc
      D * (M * (KCoins * M_keys * C_tail))
        = D * (M * KCoins * (M_keys * C_tail)) := by
          rw [Nat.mul_assoc KCoins M_keys C_tail, ← Nat.mul_assoc M KCoins (M_keys * C_tail)]
      _ = (M * KCoins * D) * (M_keys * C_tail) := by
          rw [← Nat.mul_assoc D (M * KCoins), Nat.mul_comm D (M * KCoins)]
      _ = M * (KCoins * D) * (M_keys * C_tail) := by
          rw [Nat.mul_assoc M KCoins D]
  exact ⟨Nat.le_of_eq hCross, Nat.le_of_eq hCross.symm⟩

/-! ## 9. Non-Vacuity Witnesses (`0 < ε < 1`, Non-Empty Traces) & Negative Refusal Probes -/

/-- **Refusal `#tooth` (`tooth_overBudget_adversary_refused`).**
An adversary querying a random oracle twice when budgeted for only `1` query evaluates
`withinBudgetBool` to `false` and is deterministically halted with `none` by `runWithBudget`. -/
#tooth tooth_overBudget_adversary_refused :
    let twoQueries : OracleComp (roSpec Nat 4) (Fin 4 × Fin 4) := do
      let a ← OracleComp.queryOne (spec := roSpec Nat 4) () 10
      let b ← OracleComp.queryOne (spec := roSpec Nat 4) () 20
      return (a, b)
    let budget1 : Budget (roSpec Nat 4) := ⟨fun _ => 1, 1⟩
    let budget2 : Budget (roSpec Nat 4) := ⟨fun _ => 2, 2⟩
    withinBudgetBool (fun _ => finRange 4) budget1 twoQueries = false ∧
    withinBudgetBool (fun _ => finRange 4) budget2 twoQueries = true ∧
    (runWithBudget (fun (_ : Unit) _ _ => ((), (⟨0, by decide⟩ : Fin 4))) budget1 () twoQueries).2 = none ∧
    (runWithBudget (fun (_ : Unit) _ _ => ((), (⟨0, by decide⟩ : Fin 4))) budget2 () twoQueries).2.isSome = true := by
  decide

/-- **Inhabited Non-Vacuity Witness (`nonvacuous_lazyRo_strict_probability_and_caching`).**
On a non-empty 2-query adaptive Random Oracle trace over `Fin 4`:
1. Repeating the same query returns the cached digest with `0` collision probability;
2. Querying two distinct inputs hits a located collision with exact probability `1 / 4`, strictly
   between `0` and `1` (`0 < ε < 1`), matching `lazyRo_collision_count_le` sharply! -/
theorem nonvacuous_lazyRo_strict_probability_and_caching :
    let cachedProg : OracleComp (roSpec Bool 4) Bool := do
      let a ← OracleComp.queryOne (spec := roSpec Bool 4) () false
      let b ← OracleComp.queryOne (spec := roSpec Bool 4) () false
      return (a == b)
    let distinctProg : OracleComp (roSpec Bool 4) Unit := do
      let _ ← OracleComp.queryOne (spec := roSpec Bool 4) () false
      let _ ← OracleComp.queryOne (spec := roSpec Bool 4) () true
      return ()
    let h4 : 0 < 4 := by decide
    let collProb : QProb :=
      ⟨countBadFin (powCoins 4 2) (fun ω => roCollision (lazyRoRun h4 2 distinctProg [] ω).1),
       powCoins 4 2, powCoins_pos h4 2⟩
    (∀ ω : Fin (powCoins 4 2), (lazyRoRun h4 2 cachedProg [] ω).2 = true) ∧
    QProbAux.lt QProb.zero collProb ∧
    QProbAux.lt collProb QProbAux.one := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- Concrete inhabited toy MAC-like signature scheme over `Fin 2` keys (`0 < ε < 1` forgery witness). -/
def inhabitedSigScheme : SigScheme 2 Bool Bool Bool Bool where
  kPos   := by decide
  keygen := fun k => (k.val == 1, k.val == 1)
  sign   := fun sk m => xor sk m
  verify := fun pk m sig => sig == xor pk m

/-- **Inhabited Non-Vacuity Witness for `eufCmaReduction` (`nonvacuous_eufCmaReduction_strict`).**
In a 2-key `SignsOnce` game with a non-empty honest signing trace (key `0` legitimately signs
`false` at place `0`, refuses conflicting sign requests at place `0` via WAL, and the adversary
guesses the tag on `true` at place `1` with probability `1 / 2`), both the multi-key forgery
probability (`1 / 2`) and the `eufCmaReduction` single-key forgery probability (`1 / 4`) satisfy
`0 < ε < 1` and `eufCmaReduction_advantage_bound` holds with non-zero probabilities on both sides! -/
theorem nonvacuous_eufCmaReduction_strict :
    let unitAux : StatefulHandler coinSpec Unit := ⟨1, Nat.zero_lt_one, fun _ => (), fun _ _ _ => ((), false)⟩
    let place : Fin 2 → Bool → Nat := fun _ b => if b then 1 else 0
    let adv : (Fin 2 → Bool) → OracleComp (multiSignSpec 2 Bool Bool ⊕ₒ coinSpec) (Fin 2 × Bool × Bool) :=
      fun _ => do
        -- Legitimate honest signature on `false` at place `0` for key `0`:
        let _ ← OracleComp.queryOne (spec := multiSignSpec 2 Bool Bool ⊕ₒ coinSpec) (.inl ()) (⟨0, by decide⟩, false)
        -- Conflicting message at place `1` (`true`) guessed without querying `(0, true)`:
        return (⟨0, by decide⟩, true, false)
    let pMulti := multiSignsOnceForgeProb inhabitedSigScheme place unitAux adv
    let pSingle := reducedSingleEufCmaForgeProb (by decide : 0 < 2) inhabitedSigScheme place unitAux adv
    QProbAux.lt QProb.zero pMulti ∧
    QProbAux.lt pMulti QProbAux.one ∧
    QProbAux.lt QProb.zero pSingle ∧
    QProbAux.lt pSingle QProbAux.one ∧
    QProb.le pMulti (QProbAux.scaleNat 2 pSingle) := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide,
    eufCmaReduction_advantage_bound (by decide) inhabitedSigScheme _ _ _⟩

/-- Concrete inhabited toy KEM over `Fin 2` keys (`XOR` encapsulation) where a perfect distinguisher
against unmasked ciphertext has non-zero `IND-CCA` advantage (`1 / 2`, `0 < ε < 1`). -/
def inhabitedKemScheme : KemScheme 2 2 1 Bool Bool Bool Bool where
  kPos    := by decide
  ePos    := by decide
  sPos    := by decide
  keygen  := fun k => (k.val == 1, k.val == 1)
  encap   := fun ek e => (xor ek (e.val == 1), e.val == 1)
  randKey := fun r => r.val == 1
  decap   := fun dk ct => xor dk ct

/-- **Inhabited Non-Vacuity Witness for `kemReleaseReduction` (`nonvacuous_kemReleaseReduction_strict`).**
In a 2-slot threshold release game (`M = 2, k = 2`, so `1` honest share `f + e = 1 < 2` is allowed
and issued on slot `0` before challenging slot `0`!), the adversary requests `1` share, opens slot `1`,
and challenges slot `0`; both `multiKemReleaseAdv` (`1 / 2`) and `reducedSingleKemCcaAdv` (`1 / 4`)
satisfy `0 < ε < 1` and `Adv^{rel} = 2 · Adv^{cca}`! -/
theorem nonvacuous_kemReleaseReduction_strict :
    let adv : (Fin 2 → Bool) → OracleComp (multiKemSpec 2 1 Bool Bool Bool) Bool :=
      fun eks => do
        -- Query 1 allowed share on slot 0 (`1 < k = 2`):
        let _ ← OracleComp.queryOne (spec := multiKemSpec 2 1 Bool Bool Bool) () (.share ⟨0, by decide⟩)
        -- Corrupt/open non-challenge slot 1:
        let _ ← OracleComp.queryOne (spec := multiKemSpec 2 1 Bool Bool Bool) () (.openSlot ⟨1, by decide⟩)
        -- Challenge slot 0:
        let resp ← OracleComp.queryOne (spec := multiKemSpec 2 1 Bool Bool Bool) () (.challenge ⟨0, by decide⟩)
        match resp with
        | .challengeAns (some (ct, kChal)) =>
          return (xor (eks ⟨0, by decide⟩) ct == kChal)
        | _ => return false
    let advMulti := multiKemReleaseAdv inhabitedKemScheme 2 1 adv
    let advSingle := reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 adv
    QProbAux.lt QProb.zero advMulti ∧
    QProbAux.lt advMulti QProbAux.one ∧
    QProbAux.lt QProb.zero advSingle ∧
    QProbAux.lt advSingle QProbAux.one ∧
    QProb.le advMulti (QProbAux.scaleNat 2 advSingle) ∧
    QProb.le (QProbAux.scaleNat 2 advSingle) advMulti := by
  dsimp only
  let advFn : (Fin 2 → Bool) → OracleComp (multiKemSpec 2 1 Bool Bool Bool) Bool :=
    fun eks => do
      let _ ← OracleComp.queryOne (spec := multiKemSpec 2 1 Bool Bool Bool) () (.share ⟨0, by decide⟩)
      let _ ← OracleComp.queryOne (spec := multiKemSpec 2 1 Bool Bool Bool) () (.openSlot ⟨1, by decide⟩)
      let resp ← OracleComp.queryOne (spec := multiKemSpec 2 1 Bool Bool Bool) () (.challenge ⟨0, by decide⟩)
      match resp with
      | .challengeAns (some (ct, kChal)) =>
        return (xor (eks ⟨0, by decide⟩) ct == kChal)
      | _ => return false
  have hEq := kemReleaseReduction_advantage_eq (by decide) inhabitedKemScheme 2 1 advFn
  have hM0 : QProbAux.lt QProb.zero (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn) := by decide
  have hM1 : QProbAux.lt (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn) QProbAux.one := by decide
  have hLe1 := hEq.1
  have hLe2 := hEq.2
  have hDenM : (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).den = 16 := rfl
  have hDenS : (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).den = 64 := rfl
  have hPosM : 0 < (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num := by
    change 0 * (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).den <
      (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num * 1 at hM0
    omega
  have hLtM : (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num < 16 := by
    change (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num * 1 <
      1 * (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).den at hM1
    rw [hDenM] at hM1
    omega
  have hCross1 :
      (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num * 64 ≤
        (2 * (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).num) * 16 := by
    change (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num *
      (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).den ≤
      (2 * (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).num) *
      (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).den at hLe1
    rwa [hDenM, hDenS] at hLe1
  have hCross2 :
      (2 * (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).num) * 16 ≤
        (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num * 64 := by
    change (2 * (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).num) *
      (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).den ≤
      (multiKemReleaseAdv inhabitedKemScheme 2 1 advFn).num *
      (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).den at hLe2
    rwa [hDenM, hDenS] at hLe2
  have hS0 : QProbAux.lt QProb.zero (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn) := by
    change 0 * (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).den <
      (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).num * 1
    rw [hDenS]
    omega
  have hS1 : QProbAux.lt (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn) QProbAux.one := by
    change (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).num * 1 <
      1 * (reducedSingleKemCcaAdv (by decide : 0 < 2) inhabitedKemScheme 2 1 advFn).den
    rw [hDenS]
    omega
  exact ⟨hM0, hM1, hS0, hS1, hEq.1, hEq.2⟩

/-- **Inhabited Non-Vacuity Witness for `tv_le_of_coupled_bad` (`nonvacuous_coupled_bad_unequal_cards`).**
Couples `d₁` (`card = 2`) and `d₂` (`card = 3`) over their unequal joint space `Fin 6` with bad count
`2 / 6 = 1 / 3` (`0 < ε < 1`). -/
theorem nonvacuous_coupled_bad_unequal_cards :
    let d₁ : SampleDist Bool := ⟨2, by decide, fun i => i.val == 0⟩
    let d₂ : SampleDist Bool := ⟨3, by decide, fun j => j.val == 0⟩
    let bad : Fin 6 → Bool := fun u =>
      let p := finProdSplit (n₁ := 2) (n₂ := 3) u
      (p.1.val == 0) != (p.2.val == 0)
    let bound : QProb := ⟨countBadFin 6 bad, 6, by decide⟩
    QProb.le (SampleDist.tv d₁ d₂) bound ∧
    QProbAux.lt QProb.zero (SampleDist.tv d₁ d₂) ∧
    QProbAux.lt bound QProbAux.one := by
  dsimp only
  exact ⟨tv_le_of_coupled_bad
      ⟨2, by decide, fun i => i.val == 0⟩
      ⟨3, by decide, fun j => j.val == 0⟩
      id id (fun _ _ h => h) (fun _ _ h => h)
      (fun u =>
        let p := finProdSplit (n₁ := 2) (n₂ := 3) u
        (p.1.val == 0) != (p.2.val == 0))
      (by decide),
    by decide, by decide⟩

end Dsig.Prelude.OracleComp

#assert_std_axioms
  Dsig.Prelude.OracleComp.powCoins_pos
  Dsig.Prelude.OracleComp.powCoins_eq_pow
  Dsig.Prelude.OracleComp.tupleSwap_invol
  Dsig.Prelude.OracleComp.tupleGet_tupleSwap
  Dsig.Prelude.OracleComp.OracleComp.bind_pure_right
  Dsig.Prelude.OracleComp.OracleComp.bind_assoc_law
  Dsig.Prelude.OracleComp.OracleComp.map_eq_bind_pure
  Dsig.Prelude.OracleComp.liftLens_bind
  Dsig.Prelude.OracleComp.liftLens_comp
  Dsig.Prelude.OracleComp.withinBudget_mono
  Dsig.Prelude.OracleComp.withinBudget_bind
  Dsig.Prelude.OracleComp.withinBudgetBool_iff_withinBudget
  Dsig.Prelude.OracleComp.runWithBudget_some_of_withinBudget
  Dsig.Prelude.OracleComp.tv_le_of_coupled_bad
  Dsig.Prelude.OracleComp.tv_le_of_prhl_coupling
  Dsig.Prelude.OracleComp.evalUniform_liftCartesian_tv_zero
  Dsig.Prelude.OracleComp.tooth_nonCartesian_lens_breaks_tv_zero
  Dsig.Prelude.OracleComp.roLookup_some_mem
  Dsig.Prelude.OracleComp.roLookup_none_not_mem
  Dsig.Prelude.OracleComp.roCollision_iff_collisionIn
  Dsig.Prelude.OracleComp.rbrCoinBound_closed
  Dsig.Prelude.OracleComp.lazyRo_rbr_fs_count_le
  Dsig.Prelude.OracleComp.lazyRo_zeroBlock_count_le
  Dsig.Prelude.OracleComp.collCoinBound_closed
  Dsig.Prelude.OracleComp.lazyRo_collision_count_le
  Dsig.Prelude.OracleComp.lazyRo_union_bad_count_le
  Dsig.Prelude.OracleComp.eufCmaReduction_advantage_bound
  Dsig.Prelude.OracleComp.ShareExposureState.advShares_eq_corrupt_add_exposure
  Dsig.Prelude.OracleComp.decisionRule_exposure_lt_threshold
  Dsig.Prelude.OracleComp.ShareExposureState.honestExposure_le_honestVotes
  Dsig.Prelude.OracleComp.voteRule_exposure_lt_threshold
  Dsig.Prelude.OracleComp.VoteReplay.tooth_replay_guards
  Dsig.Prelude.OracleComp.VoteReplay.replay_lock
  Dsig.Prelude.OracleComp.VoteReplay.replay_lockC2
  Dsig.Prelude.OracleComp.VoteReplay.replay_exposure_lt_threshold
  Dsig.Prelude.OracleComp.VoteReplay.tooth_two_locks_refuse_other_decision
  Dsig.Prelude.OracleComp.tooth_naturalRule_six_round_all_shares_leaked
  Dsig.Prelude.OracleComp.kemReleaseReduction_advantage_eq
  Dsig.Prelude.OracleComp.tooth_overBudget_adversary_refused
  Dsig.Prelude.OracleComp.nonvacuous_lazyRo_strict_probability_and_caching
  Dsig.Prelude.OracleComp.nonvacuous_eufCmaReduction_strict
  Dsig.Prelude.OracleComp.nonvacuous_kemReleaseReduction_strict
  Dsig.Prelude.OracleComp.nonvacuous_coupled_bad_unequal_cards
