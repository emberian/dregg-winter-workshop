import Hfhss.GdnChunk

/-!
# Gated DeltaNet over a token forest: the ancestor-restricted unrolled form is the recurrence along parents

`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/layer.rs` (`Ancestry`, `run_block_tree`) verifies a draft tree in
one pass. Its tokens form a forest: token `i` follows `par i < i`, or, with no parent, the pass's start state `S₀`.
Every token-mixing sum of the chunked delta rule runs over `(i, r)` with `r` a strict ancestor of `i`, and the decay
of a pair is the product of the gates on the path from `r` (exclusive) to `i` (inclusive): `exp(c_i - c_r)` with
`c` the cumulative log-gate along the path. This file proves, over any commutative ring, that those sums are the
model's recurrence along parents, `S_i = α_i S_{par i} + k_i δ_iᵀ` with `u_i = (α_i S_{par i})ᵀ k_i`:

* `state_unrolled`: `S_i = (∏_{path} α) S₀ + Σ_{r ∈ path i} decayTo r i · k_r δ_rᵀ`;
* `u_unrolled`: `u_i = (∏_{path} α) S₀ᵀ k_i + Σ_{r strict ancestor of i} decayTo r i · (k_r · k_i) δ_r`.

So on a chain (`par i = i - 1`) these are `Hfhss.GdnChunk`'s formulas, and on a tree each token gets the chain
recurrence over its own root path, whatever the other branches hold. `sibling_term_changes_u` is a forest where
adding one non-ancestor term to the sum changes `u`: the restriction to ancestors is needed, not a convenience.

What this does not cover: the fixed-point rounding and the forward substitution's arithmetic in the dark protocol,
which the binary checks against a per-path `f64` reference (`model::reference_forward_tree`).
-/

namespace Hfhss.GdnForest

open Lean.Grind
open Hfhss.GdnChunk (sumTo contract mul_sumTo sumTo_congr sumTo_mul sumTo_add)

variable {R : Type} [CommRing R]

/-- Tokens as a forest: `par i = some p` with `p < i`, or `none` (the token follows the pass's start state). -/
structure Forest where
  par : Nat → Option Nat
  lt : ∀ i p, par i = some p → p < i

/-- The root path of `i`: `i`, its parent, ..., its root. -/
def path (F : Forest) (i : Nat) : List Nat :=
  match _h : F.par i with
  | none => [i]
  | some p => i :: path F p
termination_by i
decreasing_by exact F.lt i p _h

/-- The strict ancestors of `i`. -/
def anc (F : Forest) (i : Nat) : List Nat :=
  match F.par i with
  | none => []
  | some p => path F p

/-- `Σ_{r ∈ l} f r`. -/
def lsum (f : Nat → R) : List Nat → R
  | [] => 0
  | r :: l => f r + lsum f l

/-- `∏` of `α` over the whole root path of `i`: the decay applied to `S₀`. -/
def rootDecay (F : Forest) (α : Nat → R) (i : Nat) : R :=
  match _h : F.par i with
  | none => α i
  | some p => α i * rootDecay F α p
termination_by i
decreasing_by exact F.lt i p _h

/-- `∏` of `α` over the path from `r` (exclusive) to `i` (inclusive), for `r` on the root path of `i`; `1` at `r = i`. -/
def decayTo (F : Forest) (α : Nat → R) (r i : Nat) : R :=
  if i = r then 1 else
    match _h : F.par i with
    | none => 1
    | some p => α i * decayTo F α r p
termination_by i
decreasing_by exact F.lt i p _h

/-- The recurrence along parents: the state after token `i`, entrywise. -/
def state (F : Forest) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) (i a b : Nat) : R :=
  match _h : F.par i with
  | none => α i * S0 a b + k i a * δ i b
  | some p => α i * state F S0 α k δ p a b + k i a * δ i b
termination_by i
decreasing_by exact F.lt i p _h

/-- The state token `i` reads: its parent's, or `S₀`. -/
def before (F : Forest) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) (i a b : Nat) : R :=
  match F.par i with
  | none => S0 a b
  | some p => state F S0 α k δ p a b

theorem mem_path_le (F : Forest) (i : Nat) : ∀ r, r ∈ path F i → r ≤ i := by
  intro r hr
  rw [path] at hr
  split at hr
  · simp at hr; omega
  · rename_i p h
    simp only [List.mem_cons] at hr
    rcases hr with hr | hr
    · omega
    · have := mem_path_le F p r hr
      have := F.lt i p h
      omega
termination_by i
decreasing_by exact F.lt i _ (by assumption)

theorem decayTo_self (F : Forest) (α : Nat → R) (i : Nat) : decayTo F α i i = 1 := by
  rw [decayTo]; simp

theorem decayTo_of_par (F : Forest) (α : Nat → R) {i p r : Nat} (h : F.par i = some p) (hne : i ≠ r) :
    decayTo F α r i = α i * decayTo F α r p := by
  rw [decayTo]
  simp only [hne, ↓reduceIte]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i p' h'; rw [h] at h'; cases h'; rfl

theorem decayTo_of_root (F : Forest) (α : Nat → R) {i r : Nat} (h : F.par i = none) (hne : i ≠ r) :
    decayTo F α r i = 1 := by
  rw [decayTo]
  simp only [hne, ↓reduceIte]
  split
  · rfl
  · rename_i p' h'; rw [h] at h'; cases h'

theorem path_of_root (F : Forest) {i : Nat} (h : F.par i = none) : path F i = [i] := by
  rw [path]; split
  · rfl
  · rename_i p' h'; rw [h] at h'; cases h'

theorem path_of_par (F : Forest) {i p : Nat} (h : F.par i = some p) : path F i = i :: path F p := by
  rw [path]; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i p' h'; rw [h] at h'; cases h'; rfl

theorem rootDecay_of_root (F : Forest) (α : Nat → R) {i : Nat} (h : F.par i = none) : rootDecay F α i = α i := by
  rw [rootDecay]; split
  · rfl
  · rename_i p' h'; rw [h] at h'; cases h'

theorem rootDecay_of_par (F : Forest) (α : Nat → R) {i p : Nat} (h : F.par i = some p) :
    rootDecay F α i = α i * rootDecay F α p := by
  rw [rootDecay]; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i p' h'; rw [h] at h'; cases h'; rfl

theorem state_of_root (F : Forest) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) {i : Nat} (h : F.par i = none)
    (a b : Nat) : state F S0 α k δ i a b = α i * S0 a b + k i a * δ i b := by
  rw [state]; split
  · rfl
  · rename_i p' h'; rw [h] at h'; cases h'

theorem state_of_par (F : Forest) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) {i p : Nat}
    (h : F.par i = some p) (a b : Nat) : state F S0 α k δ i a b = α i * state F S0 α k δ p a b + k i a * δ i b := by
  rw [state]; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i p' h'; rw [h] at h'; cases h'; rfl

theorem lsum_congr (f g : Nat → R) : ∀ l : List Nat, (∀ r, r ∈ l → f r = g r) → lsum f l = lsum g l
  | [], _ => rfl
  | r :: l, h => by
    simp only [lsum]
    rw [h r (by simp), lsum_congr f g l (fun x hx => h x (by simp [hx]))]

theorem mul_lsum (c : R) (f : Nat → R) : ∀ l : List Nat, c * lsum f l = lsum (fun r => c * f r) l
  | [] => by simp only [lsum]; grind
  | r :: l => by simp only [lsum]; rw [Semiring.left_distrib, mul_lsum c f l]

theorem lsum_mul (c : R) (f : Nat → R) : ∀ l : List Nat, lsum f l * c = lsum (fun r => f r * c) l
  | [] => by simp only [lsum]; grind
  | r :: l => by simp only [lsum]; rw [Semiring.right_distrib, lsum_mul c f l]

theorem lsum_add (f g : Nat → R) : ∀ l : List Nat, lsum (fun r => f r + g r) l = lsum f l + lsum g l
  | [] => by simp only [lsum]; grind
  | r :: l => by simp only [lsum]; rw [lsum_add f g l]; grind

theorem sumTo_lsum_comm (f : Nat → Nat → R) (n : Nat) : ∀ l : List Nat,
    sumTo (fun a => lsum (fun r => f a r) l) n = lsum (fun r => sumTo (fun a => f a r) n) l
  | [] => by
    simp only [lsum]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumTo]; rw [ih]; grind
  | r :: l => by
    simp only [lsum]
    rw [sumTo_add, sumTo_lsum_comm f n l]

/-- **The state is the ancestor-restricted unrolled sum**: `S_i = (∏_{path i} α) S₀ + Σ_{r ∈ path i} decayTo r i · k_r δ_rᵀ`. -/
theorem state_unrolled (F : Forest) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) (i a b : Nat) :
    state F S0 α k δ i a b =
      rootDecay F α i * S0 a b + lsum (fun r => decayTo F α r i * (k r a * δ r b)) (path F i) := by
  cases h : F.par i with
  | none =>
    rw [state_of_root F S0 α k δ h, rootDecay_of_root F α h, path_of_root F h]
    simp only [lsum, decayTo_self]
    grind
  | some p =>
    have hlt := F.lt i p h
    rw [state_of_par F S0 α k δ h, rootDecay_of_par F α h, path_of_par F h, state_unrolled F S0 α k δ p a b]
    simp only [lsum, decayTo_self]
    have hs : lsum (fun r => decayTo F α r i * (k r a * δ r b)) (path F p) =
        α i * lsum (fun r => decayTo F α r p * (k r a * δ r b)) (path F p) := by
      rw [mul_lsum]
      apply lsum_congr
      intro r hr
      have := mem_path_le F p r hr
      rw [decayTo_of_par F α h (by omega)]
      grind
    rw [hs]
    grind
termination_by i
decreasing_by all_goals (subst_vars; simp_wf; exact F.lt _ _ ‹_›)

/-- **`u_i` is the recurrence's**: `(α_i S_{par i})ᵀ k_i = (∏_{path i} α) S₀ᵀ k_i + Σ_{r ∈ anc i} decayTo r i (k_r · k_i) δ_r`,
the sum the dark layer forms over (token, strict ancestor) pairs. -/
theorem u_unrolled (F : Forest) (dk : Nat) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) (i j : Nat) :
    contract dk (fun a b => α i * before F S0 α k δ i a b) (k i) j =
      rootDecay F α i * contract dk S0 (k i) j +
        lsum (fun r => decayTo F α r i * (contract dk (fun a _ => k r a) (k i) 0 * δ r j)) (anc F i) := by
  unfold contract
  cases h : F.par i with
  | none =>
    simp only [before, anc, h, lsum, rootDecay_of_root F α h]
    rw [mul_sumTo]
    have : ∀ a, a < dk → α i * S0 a j * k i a = α i * (S0 a j * k i a) := fun _ _ => by grind
    rw [sumTo_congr _ _ dk this]
    grind
  | some p =>
    simp only [before, anc, h, rootDecay_of_par F α h]
    have hlt := F.lt i p h
    have e1 : ∀ a, a < dk → α i * state F S0 α k δ p a j * k i a =
        α i * rootDecay F α p * (S0 a j * k i a) +
          lsum (fun r => decayTo F α r i * (k r a * k i a * δ r j)) (path F p) := by
      intro a _
      rw [state_unrolled]
      have hs : lsum (fun r => decayTo F α r i * (k r a * k i a * δ r j)) (path F p) =
          α i * k i a * lsum (fun r => decayTo F α r p * (k r a * δ r j)) (path F p) := by
        rw [mul_lsum]
        apply lsum_congr
        intro r hr
        have := mem_path_le F p r hr
        rw [decayTo_of_par F α h (by omega)]
        grind
      rw [hs]
      grind
    rw [sumTo_congr _ _ dk e1, sumTo_add, ← mul_sumTo]
    have e2 : sumTo (fun a => lsum (fun r => decayTo F α r i * (k r a * k i a * δ r j)) (path F p)) dk =
        lsum (fun r => decayTo F α r i * (sumTo (fun a => k r a * k i a) dk * δ r j)) (path F p) := by
      rw [sumTo_lsum_comm]
      apply lsum_congr
      intro r _
      rw [sumTo_mul, mul_sumTo]
    rw [e2]

/-! ## A non-ancestor term changes `u`

Three tokens: `0` a root, `1` and `2` both children of `0` (siblings). Over `Int`, `d_k = 1`, `S₀ = 0`, every gate
`1`, every key and delta `1`: token 2's `u` sums over its strict ancestors `[0]` and is `1`. A mask that also let
token 2 see its sibling `1` adds `decayTo 1 2 · (k_1 · k_2) δ_1 = 1`, giving `2`. -/

/-- Tokens 1 and 2 hang off token 0. -/
def siblings : Forest where
  par := fun i => if i = 1 ∨ i = 2 then some 0 else none
  lt := by
    intro i p h
    by_cases hi : i = 1 ∨ i = 2
    · simp only [hi, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hi, ↓reduceIte] at h; cases h

theorem siblings_anc_two : anc siblings 2 = [0] := by
  have h0 : siblings.par 0 = none := by simp [siblings]
  have h2 : siblings.par 2 = some 0 := by simp [siblings]
  simp only [anc, h2, path_of_root siblings h0]

theorem sibling_term_changes_u :
    lsum (R := Int) (fun r => decayTo siblings (fun _ => 1) r 2 * (contract 1 (fun _ _ => 1) (fun _ => 1) 0 * 1))
        (anc siblings 2) = 1 ∧
      lsum (R := Int) (fun r => decayTo siblings (fun _ => 1) r 2 * (contract 1 (fun _ _ => 1) (fun _ => 1) 0 * 1))
        (anc siblings 2 ++ [1]) = 2 := by
  have h0 : siblings.par 0 = none := by simp [siblings]
  have h2 : siblings.par 2 = some 0 := by simp [siblings]
  have d02 : decayTo siblings (fun _ => (1 : Int)) 0 2 = 1 := by
    rw [decayTo_of_par siblings _ h2 (by omega), decayTo_self]; rfl
  have d12 : decayTo siblings (fun _ => (1 : Int)) 1 2 = 1 := by
    rw [decayTo_of_par siblings _ h2 (by omega), decayTo_of_root siblings _ h0 (by omega)]; rfl
  rw [siblings_anc_two]
  simp only [List.cons_append, List.nil_append, lsum, d02, d12, contract, sumTo]
  decide

end Hfhss.GdnForest
