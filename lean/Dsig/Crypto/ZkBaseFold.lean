import Dsig.Crypto.ZkSumcheckChar2

/-!
# `Dsig.Crypto.ZkBaseFold`

The zero-knowledge argument of the hiding BaseFold of Diamond [Dia25, Cons. 4.1], as built in
`crates/dsig-binfield/src/zk_pcs.rs`: the simulator as a bijection of the prover's randomness.

A message `t` (low coefficients, `m` of them) is committed with `κ` uniform **pads** `p` (high
coefficients): the codeword at a domain point `u` is `Σ_j t_j B_j(u) + Σ_j p_j H_j(u)`, with `B_j`
and `H_j` the basis polynomials of the two halves. An opening draws a uniform **mask** `(a, b)`
of the same shape, reveals `s' = λ(a)` (the linear query on the mask's low half, the same query
`λ` whose value on `t` is the claim `s`), receives `α`, and continues on the combined oracle
`G = α (t, p) + (a, b)`. The verifier sees: the opened symbols of both codewords at the queried
points `Q_0, …, Q_{q-1}`, `s'`, and `G` (everything later in the protocol is a function of `G`, the
coins and the public data).

* `basefold_simulator_bijection`: if the map `A : pads ↦ (Σ_j p_j H_j(Q_i))_i` has a right
  inverse `Ainv`, then for two messages `t₁, t₂` with the same claim `λ(t₁) = λ(t₂)` and every
  `α`, the map `φ(p, a, b) = (p + Ainv δ, a + α (t₁ - t₂), b - α Ainv δ)`, `δ` the difference of
  the messages' low halves at the queried points, sends the view of `t₁` under `(p, a, b)` to the
  view of `t₂` under `φ (p, a, b)`, and has the inverse `φ⁻¹(p', a', b') = (p' - Ainv δ, …)`. Under
  uniform pads and mask the two views are identically distributed, for every `α`: the view
  depends on the message only through its claim.
* `simulator_view`: the same statement read as a simulator. The real view of `t` equals the
  view of any fixed message `t₀` with the same claim under randomness `φ (p, a, b)`; running the
  honest prover on `t₀` is the simulator.

**Model.** This is honest-verifier zero knowledge of the interactive protocol in the ideal
vector-oracle model in which [Dia25, Thm. 4.3] is stated: commitments are receipts that reveal
nothing, and the challenges `α` and the queried points are verifier coins, fixed for the
bijection. Not modelled, and each a separate argument: the hiding of the salted Merkle
compilation (the roots and authentication paths; a random-oracle argument), zero knowledge after
Fiat–Shamir (the simulator programs the random oracle), and the BaseFold folding and query phase
after `G` (simulated by running them honestly on `G`). The message `t` may be in any basis in
which the encoding and the query are both linear; `zk_pcs.rs` takes hypercube values and folds
its Möbius transform into the basis values `B`, `H`.

The right inverse `Ainv` is [Dia25, Lemma 4.4] and is a hypothesis here; `Dsig.Crypto.PadsInterpolation`
constructs and proves it (together with `WindowedRightInverse`, zeroing pad indices `j ≥ κ`) for the
concrete Lin–Chung–Han novel basis on the affine domain, and instantiates it on `BinExt320`.

Falsifiers: `falsifier_no_pads_reveals_message` (without pads, `κ = 0`, the opened symbol of the committed
codeword is a function of the message, so two messages with the same claim are told apart) and
`falsifier_coin_map_must_shift_mask` (with pads, the coin map that keeps the mask as it is does not
match the views of two messages with the same claim, so the mask shift in `phi` is needed; this is a
falsifier of the bijection, not a leak, since a uniform mask stays uniform under a shift).

[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.ZkBaseFold

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_sub psum_mul_left psum_congr)

section Simulator

variable {F : Type} [CommRing F]

/-- The public shape: `m` low coefficients, `κ` pads, `q` queried points; the low and high
basis values at each queried point; the linear query. -/
structure Shape (F : Type) where
  m : Nat
  κ : Nat
  q : Nat
  /-- `B j i`: low basis polynomial `j` at queried point `i`. -/
  B : Nat → Nat → F
  /-- `H j i`: high basis polynomial `j` at queried point `i`. -/
  H : Nat → Nat → F
  /-- The linear query `λ(t) = Σ_j T_j t_j`. -/
  T : Nat → F

variable (S : Shape F)

/-- The low half of a codeword at queried point `i`. -/
def low (t : Nat → F) (i : Nat) : F := psum S.m (fun j => t j * S.B j i)

/-- The pads' part at queried point `i`: the map `A`. -/
def high (p : Nat → F) (i : Nat) : F := psum S.κ (fun j => p j * S.H j i)

/-- The codeword's opened symbol at queried point `i`. -/
def opened (t p : Nat → F) (i : Nat) : F := low S t i + high S p i

/-- The linear query. -/
def query (t : Nat → F) : F := psum S.m (fun j => S.T j * t j)

/-- What the verifier sees: the opened symbols of the committed codeword and of the mask, the
mask's query value `s'`, and the combined oracle `G` (low and high halves). -/
structure View (F : Type) where
  committed : Nat → F
  mask : Nat → F
  sPrime : F
  gLow : Nat → F
  gHigh : Nat → F

/-- The view of message `t` under pads `p`, mask `(a, b)` and challenge `α`, on the coordinates
that exist (`i < q`, `j < m`, `j < κ`; outside them every component is `0`). -/
def view (α : F) (t p a b : Nat → F) : View F where
  committed := fun i => if i < S.q then opened S t p i else 0
  mask := fun i => if i < S.q then opened S a b i else 0
  sPrime := query S a
  gLow := fun j => if j < S.m then α * t j + a j else 0
  gHigh := fun j => if j < S.κ then α * p j + b j else 0

/-- The prover's randomness. -/
structure Coins (F : Type) where
  p : Nat → F
  a : Nat → F
  b : Nat → F

theorem low_sub (t₁ t₂ : Nat → F) (i : Nat) :
    low S (fun j => t₁ j - t₂ j) i = low S t₁ i - low S t₂ i := by
  unfold low
  rw [← psum_sub]
  exact psum_congr _ _ _ fun j _ => by grind

theorem high_add (p d : Nat → F) (i : Nat) :
    high S (fun j => p j + d j) i = high S p i + high S d i := by
  unfold high
  rw [← psum_add]
  exact psum_congr _ _ _ fun j _ => by grind

theorem high_smul (c : F) (d : Nat → F) (i : Nat) :
    high S (fun j => c * d j) i = c * high S d i := by
  unfold high
  rw [← psum_mul_left]
  exact psum_congr _ _ _ fun j _ => by grind

theorem low_add (t d : Nat → F) (i : Nat) :
    low S (fun j => t j + d j) i = low S t i + low S d i := by
  unfold low
  rw [← psum_add]
  exact psum_congr _ _ _ fun j _ => by grind

theorem low_smul (c : F) (d : Nat → F) (i : Nat) :
    low S (fun j => c * d j) i = c * low S d i := by
  unfold low
  rw [← psum_mul_left]
  exact psum_congr _ _ _ fun j _ => by grind

theorem query_add (t d : Nat → F) : query S (fun j => t j + d j) = query S t + query S d := by
  unfold query
  rw [← psum_add]
  exact psum_congr _ _ _ fun j _ => by grind

theorem query_smul (c : F) (d : Nat → F) : query S (fun j => c * d j) = c * query S d := by
  unfold query
  rw [← psum_mul_left]
  exact psum_congr _ _ _ fun j _ => by grind

theorem query_sub (t₁ t₂ : Nat → F) : query S (fun j => t₁ j - t₂ j) = query S t₁ - query S t₂ := by
  unfold query
  rw [← psum_sub]
  exact psum_congr _ _ _ fun j _ => by grind

/-- `Ainv` is a right inverse of the pads map on the queried points: for every target `v`, the
pads `Ainv v` open to `v`. This is [Dia25, Lemma 4.4]. -/
def RightInverse (Ainv : (Nat → F) → Nat → F) : Prop :=
  ∀ (v : Nat → F) (i : Nat), i < S.q → high S (Ainv v) i = v i

/-- Truncate a pad assignment to the `κ` pad slots (`0` for `j ≥ κ`). -/
def windowPads (κ : Nat) (Ainv : (Nat → F) → Nat → F) : (Nat → F) → Nat → F :=
  fun v j => if j < κ then Ainv v j else 0

theorem windowPads_zero_of_le (κ : Nat) (Ainv : (Nat → F) → Nat → F) (v : Nat → F) (j : Nat)
    (hj : κ ≤ j) : windowPads κ Ainv v j = 0 := by
  have : ¬ j < κ := by omega
  simp [windowPads, this]

theorem rightInverse_windowPads (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv) :
    RightInverse S (windowPads S.κ Ainv) := by
  intro v i hi
  rw [← hA v i hi]
  unfold high windowPads
  exact psum_congr _ _ _ fun j hj => by simp [hj]

/-- A right inverse whose output pads are supported on `j < κ`. -/
def WindowedRightInverse (Ainv : (Nat → F) → Nat → F) : Prop :=
  RightInverse S Ainv ∧ ∀ v j, S.κ ≤ j → Ainv v j = 0

theorem windowedRightInverse_windowPads (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv) :
    WindowedRightInverse S (windowPads S.κ Ainv) :=
  ⟨rightInverse_windowPads S Ainv hA, windowPads_zero_of_le S.κ Ainv⟩

/-- The randomness translation of the simulator, for messages `t₁ ↦ t₂`. -/
def phi (Ainv : (Nat → F) → Nat → F) (α : F) (t₁ t₂ : Nat → F) (c : Coins F) : Coins F :=
  let δ := Ainv (fun i => low S t₁ i - low S t₂ i)
  { p := fun j => c.p j + δ j
    a := fun j => c.a j + α * (t₁ j - t₂ j)
    b := fun j => c.b j - α * δ j }

/-- Its inverse. -/
def phiInv (Ainv : (Nat → F) → Nat → F) (α : F) (t₁ t₂ : Nat → F) (c : Coins F) : Coins F :=
  let δ := Ainv (fun i => low S t₁ i - low S t₂ i)
  { p := fun j => c.p j - δ j
    a := fun j => c.a j - α * (t₁ j - t₂ j)
    b := fun j => c.b j + α * δ j }

theorem phi_left_inverse (Ainv : (Nat → F) → Nat → F) (α : F) (t₁ t₂ : Nat → F) (c : Coins F) :
    phiInv S Ainv α t₁ t₂ (phi S Ainv α t₁ t₂ c) = c := by
  cases c with
  | mk p a b =>
    simp only [phi, phiInv, Coins.mk.injEq]
    refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;> grind

theorem phi_right_inverse (Ainv : (Nat → F) → Nat → F) (α : F) (t₁ t₂ : Nat → F) (c : Coins F) :
    phi S Ainv α t₁ t₂ (phiInv S Ainv α t₁ t₂ c) = c := by
  cases c with
  | mk p a b =>
    simp only [phi, phiInv, Coins.mk.injEq]
    refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;> grind

/-- **The simulator bijection.** For two messages with the same claim, `φ` sends the view of the
first under any randomness to the view of the second under the translated randomness, for every
challenge `α`; `φ` is a bijection of the randomness (`phi_left_inverse`, `phi_right_inverse`). -/
theorem basefold_simulator_bijection (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv)
    (t₁ t₂ : Nat → F) (hclaim : query S t₁ = query S t₂) (α : F) (c : Coins F) :
    view S α t₁ c.p c.a c.b =
      view S α t₂ (phi S Ainv α t₁ t₂ c).p (phi S Ainv α t₁ t₂ c).a (phi S Ainv α t₁ t₂ c).b := by
  have hδq : ∀ i, i < S.q →
      high S (Ainv (fun i => low S t₁ i - low S t₂ i)) i = low S t₁ i - low S t₂ i :=
    fun i hi => hA _ i hi
  simp only [view, phi, View.mk.injEq]
  refine ⟨funext fun i => ?_, funext fun i => ?_, ?_, funext fun j => ?_, funext fun j => ?_⟩
  · by_cases hi : i < S.q
    · simp only [hi, ↓reduceIte, opened]
      rw [high_add, hδq i hi]
      grind
    · simp [hi]
  · by_cases hi : i < S.q
    · simp only [hi, ↓reduceIte, opened]
      have e1 : low S (fun j => c.a j + α * (t₁ j - t₂ j)) i =
          low S c.a i + α * (low S t₁ i - low S t₂ i) := by
        rw [low_add, low_smul, low_sub]
      have e2 : high S (fun j => c.b j - α * Ainv (fun i => low S t₁ i - low S t₂ i) j) i =
          high S c.b i - α * (low S t₁ i - low S t₂ i) := by
        have : (fun j => c.b j - α * Ainv (fun i => low S t₁ i - low S t₂ i) j) =
            fun j => c.b j + (-α) * Ainv (fun i => low S t₁ i - low S t₂ i) j := by
          funext j; grind
        rw [this, high_add, high_smul, hδq i hi]
        grind
      rw [e1, e2]
      grind
    · simp [hi]
  · rw [query_add, query_smul, query_sub, hclaim]
    grind
  · by_cases hj : j < S.m
    · simp only [hj, ↓reduceIte]; grind
    · simp [hj]
  · by_cases hj : j < S.κ
    · simp only [hj, ↓reduceIte]; grind
    · simp [hj]

/-- **The simulator.** The real view of `t` equals the view of the honest prover on a fixed
message `t₀` with the same claim, under the randomness `φ (p, a, b)`; since `φ` is a bijection
of the randomness, running the honest prover on `t₀` with uniform randomness is a perfect
simulator, for every `α`. -/
theorem simulator_view (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv)
    (t t₀ : Nat → F) (hclaim : query S t = query S t₀) (α : F) (c : Coins F) :
    ∃ c' : Coins F, view S α t c.p c.a c.b = view S α t₀ c'.p c'.a c'.b ∧
      phiInv S Ainv α t t₀ c' = c :=
  ⟨phi S Ainv α t t₀ c, basefold_simulator_bijection S Ainv hA t t₀ hclaim α c, phi_left_inverse S Ainv α t t₀ c⟩

end Simulator

/-! ## Falsifiers

Over `Int`: two low coefficients, one queried point with `B_0 = 1`, `B_1 = 2`, and the query
`λ(t) = t_0 + t_1`. The messages `(1, 0)` and `(0, 1)` have the same claim `1`. -/

/-- The shape with `κ` pads, each high basis value `1`. -/
def falsifierShape (κ : Nat) : Shape Int where
  m := 2
  κ := κ
  q := 1
  B := fun j _ => (j : Int) + 1
  H := fun _ _ => 1
  T := fun _ => 1

def t₁ : Nat → Int := fun j => if j = 0 then 1 else 0
def t₂ : Nat → Int := fun j => if j = 1 then 1 else 0

theorem falsifier_same_claim : query (falsifierShape 0) t₁ = query (falsifierShape 0) t₂ := by
  simp [query, falsifierShape, psum, t₁, t₂]

/-- **Without pads the view reveals the message.** With `κ = 0` the opened symbol of the
committed codeword is `1` for `t₁` and `2` for `t₂`, whatever the randomness: no simulator from
the claim alone exists. -/
theorem falsifier_no_pads_reveals_message (α : Int) (p a b p' a' b' : Nat → Int) :
    (view (falsifierShape 0) α t₁ p a b).committed 0 = 1 ∧
      (view (falsifierShape 0) α t₂ p' a' b').committed 0 = 2 := by
  simp [view, opened, low, high, falsifierShape, psum, t₁, t₂]

/-- Without pads the pads map has no right inverse: [Dia25, Lemma 4.4] is a real hypothesis. -/
theorem falsifier_no_pads_no_right_inverse (Ainv : (Nat → Int) → Nat → Int) :
    ¬ RightInverse (falsifierShape 0) Ainv := by
  intro h
  have := h (fun _ => 1) 0 (by decide)
  simp [high, falsifierShape, psum] at this

/-- **The coin map must shift the mask.** With one pad (so the opened symbols can be matched) but
the mask's low half kept as it is, the combined oracle's low half differs between the two messages
at `α = 1` for every mask. So the shift `a ↦ a + α (t₁ - t₂)` of `phi` is needed for the
bijection.

This does not show that a scheme leaks: the views at the same mask differ, but a uniform mask
shifted by a fixed amount is still uniform. Leakage without pads is `falsifier_no_pads_reveals_message`. -/
theorem falsifier_coin_map_must_shift_mask (p a b p' b' : Nat → Int) :
    (view (falsifierShape 1) 1 t₁ p a b).gLow 0 ≠ (view (falsifierShape 1) 1 t₂ p' a b').gLow 0 := by
  simp [view, falsifierShape, t₁, t₂]
  omega

/-- With one pad the right inverse exists (`Ainv v = (v_0, 0, …)`), and the simulator applies. -/
theorem falsifier_one_pad_right_inverse :
    RightInverse (falsifierShape 1) (fun v j => if j = 0 then v 0 else 0) := by
  intro v i hi
  have : i = 0 := by simpa [falsifierShape] using hi
  subst this
  simp [high, falsifierShape, psum]

end Dsig.Crypto.ZkBaseFold
