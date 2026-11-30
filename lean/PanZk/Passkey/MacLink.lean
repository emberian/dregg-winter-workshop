/-! # The MAC that links the passkey's two proofs

The zero-knowledge passkey proves its binary half by VOLE-in-the-head and P-256 over `F_p`, and
both commit the bits P-256 reads: the key `(x, y)` and the digest `e`, 768 bits in six blocks
`X_1 .. X_6` of a binary field `F` (`GF(2^128)` in the design). Each proof also commits a mask
`b ∈ F`. After both commitments the verifier draws `a_1 .. a_6`, the prover reveals
`m = Σ a_j X_j + b`, and each proof checks it against its own copy of the blocks and the mask
(Frigo and shelat, ePrint 2024/2010, Protocol 3.8, with the key's multiplier public).

* `mac_change_one` (binding): if the two proofs hold different blocks at `j`, two challenge
  vectors that differ only at `j` do not both make the MACs agree. So for `a_j` uniform with the
  others fixed, at most one value of it does: the MACs agree with probability at most `1 / |F|`.
  This has the shape of `VoleQs.batch_change_one`.
* `mac_hiding`: for fixed `a` and blocks, `b ↦ m` is a bijection, so a uniform mask makes `m`
  uniform and independent of the blocks.
* `parity_eq_xor`: how the `F_p` proof computes a bit of `m` without binary arithmetic. A bit of
  `Σ a_j X_j + b` is a XOR of bits, and the XOR of bits `c_k ∧ x_k` is the parity of the integer
  `S = Σ c_k x_k`; if `S = 2 q + m` with `m ≤ 1`, then `m` is that XOR.

The link runs three such MACs with independent challenges and masks (`crates/panzk-passkey/src/
mac.rs`, `REPS`): `mac_change_one` bounds each by `1 / |F|`, and their independence (not
formalised here) gives `|F|^-3 = 2^-384` per query, above the `2^-265` of the QROM parameter sets.

Not here: the composition with each proof's soundness (that each proof's copy of the blocks is
what its relation reads), which needs the link itself, not built. -/

namespace PanZk.Passkey.MacLink

set_option autoImplicit false

section field

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

/-- `Σ a_j X_j + b` over paired lists. -/
def mac : List F → List F → F → F
  | a :: as, x :: xs, b => a * x + mac as xs b
  | _, _, b => b

theorem mac_add_index (as as' xs : List F) (b : F) (j : Nat) (hj : j < xs.length)
    (hl : as.length = xs.length) (hl' : as'.length = xs.length)
    (hsame : ∀ i (hi : i < xs.length), i ≠ j → as[i]'(by omega) = as'[i]'(by omega)) :
    mac as xs b + mac as' xs b = (as[j]'(by omega) + as'[j]'(by omega)) * xs[j] := by
  induction xs generalizing as as' j with
  | nil => simp at hj
  | cons x xs ih =>
    match as, as', hl, hl' with
    | a :: as, a' :: as', hl, hl' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
      simp only [mac]
      match j with
      | 0 =>
        have heq : as = as' := List.ext_getElem (by omega) fun i h1 h2 =>
          hsame (i + 1) (by simp; omega) (by omega)
        have hrest : mac as xs b = mac as' xs b := by rw [heq]
        simp only [List.getElem_cons_zero, hrest]
        grind
      | j + 1 =>
        have ha : a = a' := hsame 0 (by simp) (by omega)
        have := ih as as' j (by simp at hj; omega) hl hl' fun i hi hne => hsame (i + 1) (by simp; omega) (by omega)
        simp only [List.getElem_cons_succ, ha] at this ⊢
        grind

/-- **Binding.** Blocks that differ at `j`, under masks fixed before the challenge: two
challenge vectors that differ only at `j` do not both make the MACs agree. -/
theorem mac_change_one (as as' xs xs' : List F) (b b' : F) (j : Nat) (hj : j < xs.length)
    (hlx : xs'.length = xs.length) (hl : as.length = xs.length) (hl' : as'.length = xs.length)
    (hdiff : xs[j] ≠ xs'[j]'(by omega))
    (hsame : ∀ i (hi : i < xs.length), i ≠ j → as[i]'(by omega) = as'[i]'(by omega))
    (hne : as[j]'(by omega) ≠ as'[j]'(by omega)) :
    ¬ (mac as xs b = mac as xs' b' ∧ mac as' xs b = mac as' xs' b') := by
  intro ⟨h, h'⟩
  have e1 := mac_add_index as as' xs b j hj hl hl' hsame
  have e2 := mac_add_index as as' xs' b' j (by omega) (by omega) (by omega)
    fun i hi hne => hsame i (by omega) hne
  have hsum : (as[j]'(by omega) + as'[j]'(by omega)) * (xs[j] + xs'[j]'(by omega)) = 0 := by
    rw [Lean.Grind.Semiring.left_distrib, ← e1, ← e2, h, h']
    grind
  have ha : as[j]'(by omega) + as'[j]'(by omega) ≠ 0 := fun e => hne (by grind)
  have hx : xs[j] + xs'[j]'(by omega) ≠ 0 := fun e => hdiff (by grind)
  exact hx (by
    have := congrArg (fun z => (as[j]'(by omega) + as'[j]'(by omega))⁻¹ * z) hsum
    simp only at this
    grind)

/-- **Hiding.** For fixed challenges and blocks, the mask determines the MAC one to one. -/
theorem mac_hiding (as xs : List F) (b b' : F) : mac as xs b = mac as xs b' ↔ b = b' := by
  induction as generalizing xs with
  | nil => simp [mac]
  | cons a as ih =>
    cases xs with
    | nil => simp [mac]
    | cons x xs => simp only [mac]; constructor <;> intro h <;> grind

end field

/-! ## Parity -/

/-- The XOR of `c_k ∧ x_k`. -/
def xorAnd : List (Bool × Bool) → Bool
  | [] => false
  | (c, x) :: rest => (c && x) ^^ xorAnd rest

/-- The integer `Σ c_k x_k`. -/
def countAnd : List (Bool × Bool) → Nat
  | [] => 0
  | (c, x) :: rest => (if c && x then 1 else 0) + countAnd rest

theorem countAnd_mod_two (l : List (Bool × Bool)) : countAnd l % 2 = (xorAnd l).toNat := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, x⟩ := p
    simp only [countAnd, xorAnd]
    generalize xorAnd rest = r at ih ⊢
    generalize countAnd rest = n at ih ⊢
    cases c <;> cases x <;> cases r <;> simp [Bool.toNat] at ih ⊢ <;> omega

/-- **Parity.** If the integer sum of the selected bits is `2 q + m` with `m ≤ 1`, then `m` is
their XOR. -/
theorem parity_eq_xor (l : List (Bool × Bool)) (q m : Nat) (hm : m ≤ 1) (h : countAnd l = 2 * q + m) :
    m = (xorAnd l).toNat := by
  rw [← countAnd_mod_two, h]
  omega

end PanZk.Passkey.MacLink
