-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCAccept

/-! # The compiled WHIR verifier accepts only words committed under the roots, or a hash collides

`verifyC_accepts` speaks of round words that have the opened values. This module speaks of words
committed under the proof's roots: a Merkle tree per round whose root is the round's root, whose
inner nodes are the hashes of their children, and whose leaf at fiber `q` is the leaf hash of the
word's `2^k` values on that fiber (round `0`: of the committed base words, with a salt and, in
zero-knowledge mode, the mask word's value).

* `leafOfWord`, `leafOfBase`, `CommitsAt`, `Committed`: the commitment.
* `RoundBroken i`: a collision the round's opening names: of the node hash among the tree's child
  pairs and the pairs the climb hashed, or of the leaf hash between an opened leaf and the
  committed leaf at its fiber.
* `round_opens`: a round whose opened leaves bind to its root, with a committed word and no such
  collision, opens to that word (`OpensWhole`).
* `verifyC_commits`: when `verifyC` ends live at the model instance, for every commitment of the
  round words (the last round's, when sent without pivot values, the leaves the verifier recovers)
  the protocol's verifier `whirVerifyAt` accepts the run the data names, or one round's opening
  names a collision of the node or the leaf hash.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- The values of a round-`i` word `f` on fiber `q`: at `q + s 2^(d - k)`, `s < 2^k`. -/
def fiberOf (i : Nat) (f : Nat → F) (q : Nat) : List F :=
  (List.range (2 ^ kN words i)).map fun s => f (q + s * 2 ^ (dN words i - kN words i))

/-- The leaf of a later round's committed word `f` at fiber `q`. -/
def leafOfWord (i : Nat) (f : Nat → F) (q : Nat) : Dg := W.leaf (fiberOf words i f q)

/-- The leaf hash's input of round `0`'s committed base words `b` at fiber `q`: in
zero-knowledge mode the leaf's salt `σ q` and the mask word's value `maskW q`. -/
def baseIn (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (q : Nat) :
    Option (List UInt8) × List UInt64 × Option F :=
  (if words.getD 1 0 = 1 then some (σ q) else none,
    (List.range (2 ^ kN words 0)).map (fun s => b (q + s * 2 ^ (dN words 0 - kN words 0))),
    if words.getD 1 0 = 1 then some (maskW q) else none)

/-- The leaf hash's input of the `j`-th opened leaf of round `0`, from the proof. -/
def openedIn0 (j : Nat) : Option (List UInt8) × List UInt64 × Option F :=
  (if words.getD 1 0 = 1 then some ((pf.rd 0).salts.getD j []) else none,
    ((pf.rd 0).base.drop (j * 2 ^ kN words 0)).take (2 ^ kN words 0),
    if words.getD 1 0 = 1 then some ((pf.rd 0).ext.getD j zero) else none)

/-- The values of the `j`-th opened leaf of a later round `i`, from the proof. -/
def openedVals (i j : Nat) : List F :=
  (List.range (2 ^ kN words i)).map fun s => pextM W pf 5 (UInt64.ofNat i) (UInt64.ofNat (j * 2 ^ kN words i + s))

/-- The first tree's leaf hash, on one input. -/
def leaf0U (x : Option (List UInt8) × List UInt64 × Option F) : Dg := W.leaf0 x.1 x.2.1 x.2.2

/-- The leaf of round `0`'s committed base words at fiber `q`. -/
def leafOfBase (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (q : Nat) : Dg :=
  leaf0U W (baseIn words b σ maskW q)

/-- **A tree committing round `i`'s leaves `leafOf`**: its root is the round's root, every inner
node is the hash of its children, and its leaf at fiber `q` is `leafOf q`. -/
def CommitsAt (i : Nat) (tree : Nat → Dg) (leafOf : Nat → Dg) : Prop :=
  (∀ p, 1 ≤ p → p < 2 ^ (dN words i - kN words i) → tree p = W.node (tree (2 * p)) (tree (2 * p + 1)))
  ∧ tree 1 = rootM W pf (UInt64.ofNat i)
  ∧ ∀ q, q < 2 ^ (dN words i - kN words i) → tree (2 ^ (dN words i - kN words i) + q) = leafOf q

/-- **The round words committed under the roots**: round `0`'s word is the base words `b` with the
salts `σ` and the mask word `maskW`, round `i`'s word is `g i`, each under a tree `trees i`. -/
def Committed (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (g : Nat → Nat → F)
    (trees : Nat → Nat → Dg) : Prop :=
  ∀ i, i < nR words →
    CommitsAt W words pf i (trees i) (if i = 0 then leafOfBase W words b σ maskW else leafOfWord W words i (g i))

variable (Wd : List UInt64)

/-- **A collision round `i`'s opening names**: of the node hash among the tree's child pairs and
the pairs the climb from the opened leaves hashed, or of the leaf hash between the `j`-th opened
leaf and the committed leaf at its fiber. -/
def RoundBroken (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (g : Nat → Nat → F)
    (trees : Nat → Nat → Dg) (i : Nat) : Prop :=
  Dsig.CollisionIn (fun p : Dg × Dg => W.node p.1 p.2)
      (treePairs (trees i) (dN words i - kN words i)
        ++ openedPairs W.node (dN words i - kN words i)
          ((List.range (qsOf words Wd i).length).map fun j =>
            ((qsOf words Wd i).getD j 0, leafDig W words pf (UInt64.ofNat i) j))
          (mrkSibs W pf (UInt64.ofNat i)))
  ∨ ∃ j, j < (qsOf words Wd i).length ∧
      if i = 0 then Dsig.CollisionIn (leaf0U W)
        [openedIn0 words pf j, baseIn words b σ maskW ((qsOf words Wd i).getD j 0)]
      else Dsig.CollisionIn W.leaf
        [openedVals W words pf i j, fiberOf words i (g i) ((qsOf words Wd i).getD j 0)]

variable (E : List F) in
/-- **A collision the last round's opening names, its leaves sent without their pivot values**: of
the node hash among the tree's child pairs and the pairs the climb from the recovered leaves hashed,
or of the leaf hash between the `j`-th recovered leaf and the committed leaf at its fiber. -/
def CmpBroken (g : Nat → Nat → F) (trees : Nat → Nat → Dg) (i : Nat) : Prop :=
  Dsig.CollisionIn (fun p : Dg × Dg => W.node p.1 p.2)
      (treePairs (trees i) (dN words i - kN words i)
        ++ openedPairs W.node (dN words i - kN words i)
          ((List.range (qsOf words Wd i).length).map fun j =>
            ((qsOf words Wd i).getD j 0, W.leaf (recoveredOf W words claims pf E Wd i j)))
          (mrkSibs W pf (UInt64.ofNat i)))
  ∨ ∃ j, j < (qsOf words Wd i).length ∧ Dsig.CollisionIn W.leaf
      [recoveredOf W words claims pf E Wd i j, fiberOf words i (g i) ((qsOf words Wd i).getD j 0)]

theorem cmt_leafDig0 (j : Nat) : leafDig W words pf (UInt64.ofNat 0) j = leaf0U W (openedIn0 words pf j) := rfl

theorem cmt_leafDig (i j : Nat) (hi : i < 2 ^ 64) (hi0 : i ≠ 0) :
    leafDig W words pf (UInt64.ofNat i) j = W.leaf (openedVals W words pf i j) := by
  unfold leafDig openedVals
  rw [mrk_ofNat_toNat i hi, if_neg hi0]

theorem cmt_pext6 (r i : UInt64) :
    pextM W pf 6 r i = (match (pf.rd r).base[i.toNat]? with | some w => W.emb w | none => zero) := rfl

theorem cmt_pext5 (r i : UInt64) : pextM W pf 5 r i = (pf.rd r).ext.getD i.toNat zero := rfl

theorem cmt_slice {α : Type} (l : List α) (a n s : Nat) (f : Nat → α) (hs : s < n)
    (h : (l.drop a).take n = (List.range n).map f) : l[a + s]? = some (f s) := by
  have e : ((l.drop a).take n)[s]? = some (f s) := by rw [h]; simp [hs]
  rw [List.getElem?_take_of_lt hs, List.getElem?_drop] at e
  exact e

/-- **A round opens to its committed word.** When round `i`'s opened leaves bind to its root
(`OpenBindsAt`), its word is committed under a tree, and the opening names no collision
(`RoundBroken`), the word has the opened values on every opened fiber (`OpensWhole`). -/
theorem round_opens (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (g : Nat → Nat → F)
    (trees : Nat → Nat → Dg) (i : Nat) (hi : i ≤ 54) (hk : kN words i ≤ 16) (hkd : kN words i ≤ dN words i)
    (hd : dN words i ≤ 54) (htn : (qsOf words Wd i).length ≤ 1048575)
    (hg0 : g 0 = fun x => W.emb (b x))
    (hb : OpenBindsAt W words pf (UInt64.ofNat i) (fun j => (qsOf words Wd i).getD j 0) (qsOf words Wd i).length)
    (hc : CommitsAt W words pf i (trees i)
      (if i = 0 then leafOfBase W words b σ maskW else leafOfWord W words i (g i)))
    (hnb : ¬ RoundBroken W words pf Wd b σ maskW g trees i) :
    OpensWhole W words pf Wd (g i) maskW i := by
  have hiv : (UInt64.ofNat i).toNat = i := mrk_ofNat_toNat i (by omega)
  obtain ⟨ht, hr, hleaf⟩ := hc
  have hb' := hb (trees i) (by rw [hiv]; exact ht) hr
  rw [hiv] at hb'
  rcases hb' with hall | hcoll
  · intro j hj
    have hq : (qsOf words Wd i).getD j 0 < 2 ^ (dN words i - kN words i) := by
      rw [getD_lt _ _ _ hj]
      exact qsOf_lt words Wd i hkd hd _ (List.getElem_mem _)
    have hdig := (hall j hj).trans (hleaf _ hq)
    have hwp : 2 ^ kN words i ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
    have hjw := Nat.mul_le_mul (show j ≤ 1048575 by omega) hwp
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos (rfl : (0 : Nat) = 0), cmt_leafDig0] at hdig
      have hin : openedIn0 words pf j = baseIn words b σ maskW ((qsOf words Wd 0).getD j 0) := by
        rcases Dsig.eq_or_collisionIn_pair (H := leaf0U W) hdig with e | c
        · exact e
        · exact absurd (Or.inr ⟨j, hj, by rw [if_pos (rfl : (0 : Nat) = 0)]; exact c⟩) hnb
      unfold openedIn0 baseIn at hin
      simp only [Prod.mk.injEq] at hin
      obtain ⟨_, hvals, hmask⟩ := hin
      refine ⟨fun s hs => ?_, fun hm => ?_⟩
      · have e := cmt_slice _ _ _ s _ hs hvals
        have h00 : (UInt64.ofNat 0 : UInt64) = 0 := rfl
        rw [hg0, if_pos (rfl : (0 : Nat) = 0), cmt_pext6, h00, mrk_ofNat_toNat _ (by omega), e]
      · have hz : words.getD 1 0 = 1 := by
          unfold maskN at hm
          by_cases h : words.getD 1 0 = 1 ∧ 0 = 0
          · exact h.1
          · rw [if_neg h] at hm; exact absurd hm (by decide)
        rw [if_pos hz, if_pos hz, Option.some.injEq] at hmask
        rw [cmt_pext5, mrk_ofNat_toNat j (by omega)]
        exact hmask.symm
    · rw [if_neg hi0, cmt_leafDig W words pf i j (by omega) hi0] at hdig
      have hin : openedVals W words pf i j = fiberOf words i (g i) ((qsOf words Wd i).getD j 0) := by
        rcases Dsig.eq_or_collisionIn_pair (H := W.leaf) hdig with e | c
        · exact e
        · exact absurd (Or.inr ⟨j, hj, by rw [if_neg hi0]; exact c⟩) hnb
      refine ⟨fun s hs => ?_, fun hm => ?_⟩
      · have e := congrArg (fun l => l[s]?) hin
        simp only [openedVals, fiberOf, List.getElem?_map, List.getElem?_range hs, Option.map_some,
          Option.some.injEq] at e
        rw [if_neg hi0]
        exact e.symm
      · unfold maskN at hm
        exact absurd hm (by rw [if_neg (fun h => hi0 h.2)]; decide)
  · exact absurd (Or.inl hcoll) hnb

variable (E : List F) in
/-- **A last round opens to its committed word.** When its recovered leaves bind to its root
(`CmpBindsAt`), its word is committed under a tree, and the opening names no collision
(`CmpBroken`), the word has the recovered values on every opened fiber (`OpensCmp`). -/
theorem round_opens_cmp (g : Nat → Nat → F) (trees : Nat → Nat → Dg) (i : Nat) (hi : i ≤ 54)
    (hkd : kN words i ≤ dN words i) (hd : dN words i ≤ 54)
    (hb : CmpBindsAt W words claims pf E Wd (UInt64.ofNat i) (fun j => (qsOf words Wd i).getD j 0)
      (qsOf words Wd i).length)
    (hc : CommitsAt W words pf i (trees i) (leafOfWord W words i (g i)))
    (hnb : ¬ CmpBroken W words claims pf Wd E g trees i) :
    OpensCmp W words claims pf E Wd (g i) i := by
  have hiv : (UInt64.ofNat i).toNat = i := mrk_ofNat_toNat i (by omega)
  obtain ⟨ht, hr, hleaf⟩ := hc
  have hb' := hb (trees i) (by rw [hiv]; exact ht) hr
  rw [hiv] at hb'
  rcases hb' with hall | hcoll
  · intro j hj s hs
    have hq : (qsOf words Wd i).getD j 0 < 2 ^ (dN words i - kN words i) := by
      rw [getD_lt _ _ _ hj]
      exact qsOf_lt words Wd i hkd hd _ (List.getElem_mem _)
    have hdig := (hall j hj).trans (hleaf _ hq)
    have hin : recoveredOf W words claims pf E Wd i j = fiberOf words i (g i) ((qsOf words Wd i).getD j 0) := by
      rcases Dsig.eq_or_collisionIn_pair (H := W.leaf) hdig with e | c
      · exact e
      · exact absurd (Or.inr ⟨j, hj, c⟩) hnb
    rw [hin]
    unfold fiberOf
    rw [List.getD_eq_getElem?_getD]
    simp [hs]
  · exact absurd (Or.inl hcoll) hnb

/-- **The compiled verifier accepts only words committed under the proof's roots, or a hash
collides.** For a world whose base field on words is a subfield through `emb`, odd
characteristic, claims and lists that fit, and a token whose digest list is beside its word list:
when `verifyC` ends live at the model instance, with `E` and `Wd` the elements and words its
transcript's replay drew, then for every commitment of the round words under the rounds' roots
(round `0`'s word the base words `b` with salts `σ` and mask word `maskW`, round `i`'s word `g i`;
the last round's when its leaves are sent without their pivot values hashed as the leaves the
verifier recovers), the protocol's verifier `whirVerifyAt` accepts the run the data names on the
parameters the statement's words name and the claims, or a round's opening names a collision of
the node hash or of the leaf hash (`RoundBroken`; in a last round whose leaves are sent without
their pivot values, `CmpBroken`). -/
theorem verifyC_commits (hW : EmbHom W)
    (hK : claims.length < 2 ^ 64) (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (h2 : (add one one : F) ≠ zero)
    (t₀ : Tok F Dg S) (hscap : t₀.s.length < cap) (hdsc : t₀.ds.length = t₀.ws.length)
    (hwcap : t₀.ws.length + ((List.range (nR words)).map fun j => grindsN words + tN words j).sum < cap)
    (hl : (verifyC (H := V W words claims pf) t₀).err = 0) :
    ∃ (E : List F) (Wd : List UInt64),
      (coins (H := V W words claims pf) t₀).s = t₀.s ++ E
      ∧ (coins (H := V W words claims pf) t₀).ws = t₀.ws ++ Wd
      ∧ ∀ (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (g : Nat → Nat → F)
          (trees : Nat → Nat → Dg),
        g 0 = (fun x => W.emb (b x)) →
        Committed W words pf b σ maskW g trees →
        Whir.whirVerifyAt (paramsW W words claims pf) ⟨g 0, maskW, claims⟩ (trOf W words pf E Wd g) = true
        ∨ ∃ i, i < nR words ∧ ((wholeB W words claims pf i = true ∧ RoundBroken W words pf Wd b σ maskW g trees i)
            ∨ (wholeB W words claims pf i = false ∧ CmpBroken W words claims pf Wd E g trees i)) := by
  have hw : wordsOk (V W words claims pf) = true := by
    unfold verifyC at hl
    cases h : wordsOk (V W words claims pf)
    · simp only [h, Bool.not_false, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
    · rfl
  obtain ⟨_, hr54, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨E, Wd, hs, hws, hbind, hcbind, hacc⟩ := verifyC_accepts W words claims pf hW hK hpt h2 t₀ hscap hdsc hwcap hl
  refine ⟨E, Wd, hs, hws, fun b σ maskW g trees hg0 hcom => ?_⟩
  by_cases hB : ∃ i, i < nR words ∧ ((wholeB W words claims pf i = true ∧ RoundBroken W words pf Wd b σ maskW g trees i)
      ∨ (wholeB W words claims pf i = false ∧ CmpBroken W words claims pf Wd E g trees i))
  · exact Or.inr hB
  · left
    apply hacc g maskW
    intro i hi
    obtain ⟨k1, k2, k3, k4, _⟩ := hk i hi
    by_cases hwb : wholeB W words claims pf i = true
    · rw [if_pos hwb]
      have htn : (qsOf words Wd i).length ≤ 1048575 := by
        unfold qsOf
        exact Nat.le_trans (rnd_sortDedup_length _) (by simp [rawQs]; omega)
      exact round_opens W words pf Wd b σ maskW g trees i (by omega) k1 k2 k3 htn hg0 (hbind i hi hwb)
        (hcom i hi) (fun h => hB ⟨i, hi, Or.inl ⟨hwb, h⟩⟩)
    · rw [if_neg hwb]
      have hwf : wholeB W words claims pf i = false := by simpa using hwb
      have hi0 : i ≠ 0 := by
        intro h
        subst h
        simp [wholeB] at hwf
      have hc := hcom i hi
      rw [if_neg hi0] at hc
      exact round_opens_cmp W words claims pf Wd E g trees i (by omega) k2 k3 (hcbind i hi hwf) hc
        (fun h => hB ⟨i, hi, Or.inr ⟨hwf, h⟩⟩)

end model

#assert_std_axioms verifyC_commits round_opens round_opens_cmp

end Dsig.Verifier.WhirCModel
