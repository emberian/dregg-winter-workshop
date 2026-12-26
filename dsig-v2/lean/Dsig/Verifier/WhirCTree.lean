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

/-- Extract values on every queried fiber, including the masked base
round and the last round with reconstructed pivots. -/
theorem verifyC_tree_openings (hW : EmbHom W)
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
          OpensWhole W words pf Wd (g i) maskW i) ∧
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
    roundTree_commits W words pf i _ (roots i hi)
  constructor
  · intro whole
    have ht : (qsOf words Wd i).length ≤ 1048575 := by
      unfold qsOf
      exact Nat.le_trans (rnd_sortDedup_length _) (by simp [rawQs]; omega)
    exact round_opens W words pf Wd b σ maskW g _ i (by omega) hk1 hk2 hk3 ht hg (hb i hi whole) com
  · intro cmp
    have hi0 : i ≠ 0 := by
      intro h
      subst i
      simp [wholeB] at cmp
    rw [if_neg hi0] at com
    exact round_opens_cmp W words claims pf Wd E g _ i (by omega) hk2 hk3 (hc i hi cmp) com

#assert_std_axioms roundTree_commits verifyC_tree_openings

end Dsig.Verifier.WhirCModel
