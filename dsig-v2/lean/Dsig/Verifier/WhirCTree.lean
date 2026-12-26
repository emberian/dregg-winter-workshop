-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCCommit

/-! # Extract both kinds of WHIR openings from recomputed roots

The verifier indexes the root by 1 and the leaves by 2^height + q.
Compute this heap from the round data. Only its root has to be compared
with the proof. Collision alternatives use the actual child pairs of
this heap and of the verifier's climb. -/

namespace Dsig.Verifier.WhirCModel

open Dsig.Verifier.WhirC Dsig.Piop CommRingOps
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
  (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

def roundTree (i : Nat) (leaf : Nat → Dg) (p : Nat) : Dg :=
  if 1 ≤ p ∧ p < 2 ^ (dN words i - kN words i) then
    W.node (roundTree i leaf (2 * p)) (roundTree i leaf (2 * p + 1))
  else leaf (p - 2 ^ (dN words i - kN words i))
termination_by 2 ^ (dN words i - kN words i) - p
decreasing_by all_goals omega

theorem roundTree_commits (i : Nat) (leaf : Nat → Dg)
    (root : roundTree W words i leaf 1 = rootM W pf (UInt64.ofNat i)) :
    CommitsAt W words pf i (roundTree W words i leaf) leaf := by
  refine ⟨fun p hp hlt => ?_, root, fun q _ => ?_⟩
  · rw [roundTree, if_pos ⟨hp, hlt⟩]
  · rw [roundTree, if_neg (by omega), Nat.add_sub_cancel_left]

variable (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (g : Nat → Nat → F)

def wordTrees (i : Nat) : Nat → Dg :=
  roundTree W words i
    (if i = 0 then leafOfBase W words b σ maskW else leafOfWord W words i (g i))

/-- Compute all the trees from the base word, salts, mask and later words. Comparing
only their roots with the proof is enough to obtain the full commitment, including
the hash equation at every internal node and the value of every leaf in every round. -/
theorem wordTrees_committed
    (roots : ∀ i, i < nR words → wordTrees W words b σ maskW g i 1 = rootM W pf (UInt64.ofNat i)) :
    Committed W words pf b σ maskW g (wordTrees W words b σ maskW g) := by
  intro i hi
  exact roundTree_commits W words pf i _ (roots i hi)

namespace CallerExample

/-- The successful custom opening has a concrete witness for the full commitment. -/
theorem merkle_committed :
    Committed (model 0) spec opening (fun _ => 0) (fun _ => []) (fun _ => zero) (fun _ _ => zero)
      (wordTrees (model 0) spec (fun _ => 0) (fun _ => []) (fun _ => zero) (fun _ _ => zero)) := by
  apply wordTrees_committed
  intro i hi
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  decide +kernel

/-- Changing only the claimed root destroys every possible commitment to the same
words. In this one-fiber example the required leaf occupies the root itself. -/
#tooth changed_root_no_commitment :
    ¬ ∃ trees, Committed (model 1) spec opening (fun _ => 0) (fun _ => [])
      (fun _ => zero) (fun _ _ => zero) trees := by
  rintro ⟨trees, hc⟩
  obtain ⟨_, hr, hleaf⟩ := hc 0 (by decide +kernel)
  have h₁ : trees 0 1 = 1 := hr
  have h₀ : trees 0 1 = 0 := hleaf 0 (by decide +kernel)
  exact (show (1 : UInt64) ≠ 0 by decide) (h₁.symm.trans h₀)

#assert_std_axioms merkle_committed changed_root_no_commitment

end CallerExample

/-- Extract values on every queried fiber, including the masked base
round and the last round with reconstructed pivots. A custom first
round supplies the authenticated fold, while built-in openings also
recover all the individual leaf values. -/
theorem verifyC_tree_openings (hW : EmbHom W) (hcb : CallerBinds W words claims pf)
    (hK : claims.length < 2 ^ 64) (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (h2 : (add one one : F) ≠ zero)
    (t₀ : Tok F Dg S) (hscap : t₀.s.length < cap) (hdsc : t₀.ds.length = t₀.ws.length)
    (hwcap : t₀.ws.length + ((List.range (nR words)).map fun j => grindsN words + tN words j).sum < cap)
    (hl : (verifyC (H := V W words claims pf) t₀).err = 0)
    (hg : g 0 = fun x => W.emb (b x))
    (roots : ∀ i, i < nR words → wordTrees W words b σ maskW g i 1 = rootM W pf (UInt64.ofNat i)) :
    ∃ (E : List F) (Wd : List UInt64),
      (coins (H := V W words claims pf) t₀).s = t₀.s ++ E ∧
      (coins (H := V W words claims pf) t₀).ws = t₀.ws ++ Wd ∧
      ∀ i, i < nR words →
        (wholeB W words claims pf i = true →
          ¬ RoundBroken W words pf Wd b σ maskW g (wordTrees W words b σ maskW g) i →
          OpensChecked W words claims pf E Wd (g i) maskW i ∧
            ∀ j, j < (qsOf words Wd i).length →
              checkedFiber W words claims pf E Wd i j =
                virtOf W words claims pf E maskW i (g i) ((qsOf words Wd i).getD j 0)) ∧
        (wholeB W words claims pf i = false →
          ¬ CmpBroken W words claims pf Wd E g (wordTrees W words b σ maskW g) i →
          OpensCmp W words claims pf E Wd (g i) i) := by
  have hw : wordsOk (V W words claims pf) = true := by
    unfold verifyC at hl
    cases h : wordsOk (V W words claims pf)
    · simp only [h, Bool.not_false, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
    · rfl
  obtain ⟨_, hn, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨E, Wd, he, hw', hb, hc, _⟩ :=
    verifyC_accepts W words claims pf hW hK hpt h2 t₀ hscap hdsc hwcap hl
  refine ⟨E, Wd, he, hw', fun i hi => ?_⟩
  obtain ⟨hk1, hk2, hk3, hk4, _⟩ := hk i hi
  have com : CommitsAt W words pf i (wordTrees W words b σ maskW g i)
      (if i = 0 then leafOfBase W words b σ maskW else leafOfWord W words i (g i)) :=
    wordTrees_committed W words pf b σ maskW g roots i hi
  constructor
  · intro whole
    have ht : (qsOf words Wd i).length ≤ 1048575 := by
      unfold qsOf
      exact Nat.le_trans (rnd_sortDedup_length _) (by simp [rawQs]; omega)
    intro hnb
    have hopen := round_opens_checked W words claims pf Wd E hcb b σ maskW g _ i
      (by omega) hk1 hk2 hk3 ht hg (hb i hi whole) com hnb
    exact ⟨hopen, checkedFiber_eq_virt W words claims pf E Wd g maskW i (hb i hi whole) hopen hk2⟩
  · intro cmp
    have hi0 : i ≠ 0 := by
      intro h
      subst i
      simp [wholeB] at cmp
    rw [if_neg hi0] at com
    exact round_opens_cmp W words claims pf Wd E g _ i (by omega) hk2 hk3 (hc i hi cmp) com

#assert_std_axioms roundTree_commits wordTrees_committed verifyC_tree_openings

end Dsig.Verifier.WhirCModel
