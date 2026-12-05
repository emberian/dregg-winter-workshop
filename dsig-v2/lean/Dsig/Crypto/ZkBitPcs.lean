import Dsig.Crypto.ZkBaseFold

/-!
# `Dsig.Crypto.ZkBitPcs`

The zero-knowledge argument of the hiding bit-table commitment of
`crates/dsig-binfield/src/zk_bitpcs.rs`.

An opening of `m~(z) = v` reveals the 64 ring-switch lanes and the view of the zero-knowledge
BaseFold on the packed table. With the blinding variable last, lane `u` is
`s_u = (1 + z_b) D_u + z_b β(B_u)`, where `D_u` is the data half's contribution (a function of
the data bits) and `β(c) = Σ_y [c_y] e_y` the blinding half's, `e_y = eq(z', y)` and `B_u` the
blinding bits of lane `u`.

* `beta_xor`: in characteristic 2, `β` turns `XOR` of bit vectors into `+`.
* `lanes_blinding_bijection`: if `z_b` is invertible and the `e_y` span the field over `GF(2)`
  (`Spans`, what `blinding_spans` checks), then for two data halves there is a flip `c_u` (one
  bit vector per lane, depending only on the data) with
  `s_u(D, B) = s_u(D', B ⊕ c)` for every blinding half `B`; `B ↦ B ⊕ c` is an involution.
* `zk_bitpcs_simulator`: composed with `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`.
  If the packed table's linear query equals the value `σ` computed from the lanes (the ring
  switch's identity for honest packing, [DP24, §3]), then for two data halves and every `α` the
  map `(B, coins) ↦ (B ⊕ c, φ coins)` sends the whole view of one table (lanes and BaseFold view)
  to the other's, and has an explicit inverse. Under uniform blinding bits and coins the view
  depends on the data only through the lanes' common value, i.e. not at all beyond the claim.

Hypotheses not discharged here: `Spans` (decided at run time by `blinding_spans`, which the
verifier enforces), `RightInverse` ([Dia25, Lemma 4.4]), and the ring-switch identity (that `σ`
of the lanes is the linear query on the packed table, an algebraic fact about honest packing
[DP24, §3] that `pack`, `D` and `sigma` are left abstract for). The model is that of
`Dsig.Crypto.ZkBaseFold`: interactive, ideal commitments, fixed verifier coins.

Falsifiers: `falsifier_no_blinding_lanes_differ` (with `z_b = 0`, two data halves with different
contributions give different lanes under every choice of blinding bits, so no flip exists) and
`falsifier_without_char2_xor_is_not_additive` (over `Int`, `XOR` of the bit vectors is not `+` of their
`β`, so the flip argument needs characteristic 2).

[DP24] Diamond, Posen. Polylogarithmic proofs for multilinears over binary towers. ePrint 2024/504.
[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.ZkBitPcs

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_congr)
open Dsig.Crypto.ZkBaseFold

section Lanes

variable {F : Type} [CommRing F]

/-- The blinding data of a claim point: `z_b`, and the `Y` values `e_y = eq(z', y)`. -/
structure Blind (F : Type) where
  zb : F
  e : Nat → F
  Y : Nat

variable (bl : Blind F)

/-- `β(c) = Σ_{y < Y} [c_y] e_y`. -/
def beta (c : Nat → Bool) : F := psum bl.Y (fun y => if c y then bl.e y else 0)

/-- Lane value from the data half's contribution `D` and the lane's blinding bits `c`. -/
def lane (D : F) (c : Nat → Bool) : F := (1 + bl.zb) * D + bl.zb * beta bl c

/-- The `e_y` span `F` over `GF(2)`. -/
def Spans : Prop := ∀ k : F, ∃ c : Nat → Bool, beta bl c = k

theorem beta_xor (h2 : (2 : F) = 0) (c c' : Nat → Bool) :
    beta bl (fun y => xor (c y) (c' y)) = beta bl c + beta bl c' := by
  unfold beta
  rw [← psum_add]
  refine psum_congr _ _ _ fun y _ => ?_
  rcases hc : c y <;> rcases hc' : c' y <;> simp only [hc, hc', Bool.xor_false, Bool.xor_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · grind
  · grind
  · grind
  · have : bl.e y + bl.e y = 2 * bl.e y := by grind
    rw [this, h2]; grind

/-- The flip of lane `u`: blinding bits whose `β` is `zb⁻¹ (1 + zb) (D_u - D'_u)`. -/
noncomputable def flip (zbInv : F) (hspan : Spans bl) (D D' : Nat → F) (u : Nat) : Nat → Bool :=
  Classical.choose (hspan (zbInv * ((1 + bl.zb) * (D u - D' u))))

theorem flip_spec (zbInv : F) (hspan : Spans bl) (D D' : Nat → F) (u : Nat) :
    beta bl (flip bl zbInv hspan D D' u) = zbInv * ((1 + bl.zb) * (D u - D' u)) :=
  Classical.choose_spec (hspan _)

/-- XOR with the flip. -/
def xorWith (B c : Nat → Nat → Bool) : Nat → Nat → Bool := fun u y => xor (B u y) (c u y)

theorem xorWith_involutive (B c : Nat → Nat → Bool) : xorWith (xorWith B c) c = B := by
  funext u y; simp [xorWith]

/-- **The blinded lanes.** With `z_b` invertible and the `e_y` spanning `F`, XOR with the flip
of `(D, D')` matches every lane of data `D` under any blinding half `B` with the same lane of
data `D'` under `B ⊕ flip`. -/
theorem lanes_blinding_bijection (h2 : (2 : F) = 0) (zbInv : F) (hz : zbInv * bl.zb = 1)
    (hspan : Spans bl) (D D' : Nat → F) (B : Nat → Nat → Bool) (u : Nat) :
    lane bl (D u) (B u) = lane bl (D' u) (xorWith B (flip bl zbInv hspan D D') u) := by
  unfold lane xorWith
  rw [beta_xor bl h2, flip_spec]
  have : bl.zb * (zbInv * ((1 + bl.zb) * (D u - D' u))) = (1 + bl.zb) * (D u - D' u) := by
    have e : bl.zb * (zbInv * ((1 + bl.zb) * (D u - D' u))) = (zbInv * bl.zb) * ((1 + bl.zb) * (D u - D' u)) := by
      grind
    rw [e, hz]; grind
  grind

end Lanes

section Composition

variable {F : Type} [CommRing F]

/-- An opening's view: the lanes, and the zero-knowledge BaseFold's view. -/
structure View (F : Type) where
  lanes : Nat → F
  pcs : ZkBaseFold.View F

variable (bl : Blind F) (S : Shape F)

/-- The view of data `x` (with data lanes `D x`, packed message `pack x B`) under blinding half
`B`, BaseFold coins `c` and challenge `α`. -/
def view {X : Type} (D : X → Nat → F) (pack : X → (Nat → Nat → Bool) → Nat → F) (α : F)
    (x : X) (B : Nat → Nat → Bool) (c : Coins F) : View F where
  lanes := fun u => lane bl (D x u) (B u)
  pcs := ZkBaseFold.view S α (pack x B) c.p c.a c.b

/-- **The hiding opening's simulator.** Under the hypotheses of `lanes_blinding_bijection` and
`basefold_simulator_bijection`, and the ring-switch identity `hring` (the packed message's
linear query is a function `sigma` of the lanes), the map
`Ψ(B, c) = (B ⊕ flip, φ c)` sends the view of data `x` to the view of data `x'`, and
`Ψ⁻¹(B', c') = (B' ⊕ flip, φ⁻¹ c')` undoes it. -/
theorem zk_bitpcs_simulator {X : Type} (D : X → Nat → F) (pack : X → (Nat → Nat → Bool) → Nat → F)
    (sigma : (Nat → F) → F)
    (hring : ∀ x B, query S (pack x B) = sigma (fun u => lane bl (D x u) (B u)))
    (h2 : (2 : F) = 0) (zbInv : F) (hz : zbInv * bl.zb = 1) (hspan : Spans bl)
    (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv)
    (x x' : X) (α : F) (B : Nat → Nat → Bool) (c : Coins F) :
    let fl := flip bl zbInv hspan (D x) (D x')
    let B' := xorWith B fl
    let c' := phi S Ainv α (pack x B) (pack x' B') c
    view bl S D pack α x B c = view bl S D pack α x' B' c' ∧
      xorWith B' fl = B ∧ phiInv S Ainv α (pack x B) (pack x' B') c' = c := by
  intro fl B' c'
  have hl : (fun u => lane bl (D x u) (B u)) = fun u => lane bl (D x' u) (B' u) :=
    funext fun u => lanes_blinding_bijection bl h2 zbInv hz hspan (D x) (D x') B u
  have hq : query S (pack x B) = query S (pack x' B') := by rw [hring, hring, hl]
  refine ⟨?_, xorWith_involutive B fl, phi_left_inverse S Ainv α _ _ c⟩
  simp only [view, View.mk.injEq]
  exact ⟨hl, basefold_simulator_bijection S Ainv hA _ _ hq α c⟩

end Composition

/-! ## Falsifiers -/

/-- **Without blinding the lanes reveal the data.** With `z_b = 0` two data halves whose lane
contributions differ give different lanes under every pair of blinding bit vectors: no flip can
match them, and the lane tells the two apart. -/
theorem falsifier_no_blinding_lanes_differ {F : Type} [CommRing F] (e : Nat → F) (Y : Nat)
    (D D' : F) (hD : D ≠ D') (c c' : Nat → Bool) : lane ⟨0, e, Y⟩ D c ≠ lane ⟨0, e, Y⟩ D' c' := by
  have h : ∀ (X : F) (b : Nat → Bool), lane ⟨0, e, Y⟩ X b = X := fun X b => by unfold lane; grind
  rw [h, h]; exact hD

/-- Over `Int` the flip argument fails: `β` of the XOR of two equal bit vectors is `0`, not the
sum of their `β`. -/
theorem falsifier_without_char2_xor_is_not_additive :
    let bl : Blind Int := ⟨1, fun _ => 1, 1⟩
    beta bl (fun y => xor ((fun _ => true) y) ((fun _ => true) y)) ≠
      beta bl (fun _ => true) + beta bl (fun _ => true) := by
  simp [beta, psum]

end Dsig.Crypto.ZkBitPcs
