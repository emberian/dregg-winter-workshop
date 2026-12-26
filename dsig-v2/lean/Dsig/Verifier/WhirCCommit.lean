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
* `merkleCaller` implements an authenticated round-zero caller. Its `CallerBinds` obligation is
  proved in `callerBinds_merkle` by climbing from the actual leaves to the claimed root.
* `verifyC_commits`: given `CallerBinds` when a caller checks the opening, if `verifyC` ends
  live at the model instance, for every commitment of the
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

/-- A caller handling a Merkle commitment is responsible for authenticating the folds
of the committed first word. The remaining rounds and the rest of the protocol are
independent of that obligation. -/
def CallerBinds : Prop :=
  custom (V W words claims pf) 0 = true →
  ∀ (E : List F) (Wd : List UInt64) (b : Nat → UInt64) (σ : Nat → List UInt8)
    (maskW : Nat → F) (g : Nat → Nat → F) (trees : Nat → Nat → Dg), g 0 = (fun x => W.emb (b x)) →
    CommitsAt W words pf 0 (trees 0) (leafOfBase W words b σ maskW) →
    ¬ RoundBroken W words pf Wd b σ maskW g trees 0 →
    CallbackAuth W words claims pf E Wd (g 0) maskW 0

theorem callerBinds_builtin (h : custom (V W words claims pf) 0 = false) :
    CallerBinds W words claims pf := by
  intro hc
  rw [h] at hc
  contradiction

/-- A concrete callback can authenticate the first round directly from the proof. Prepare
the same sorted query words and leaf digests as the ordinary opening, in a fresh arena. -/
def callerLeaves (tr : S) (qs : List Nat) : Tok F Dg S :=
  ⟨tr, [], [], qs.map UInt64.ofNat, (List.range qs.length).map (leafDig W words pf 0), 0⟩

def callerClimb (tr : S) (qs : List Nat) : Tok F Dg S :=
  rootCheck (H := V W words claims pf) 0 (UInt64.ofNat (dN words 0 - kN words 0))
    0 (UInt64.ofNat qs.length) (callerLeaves W words pf tr qs)

/-- Authentication uses the actual sibling cursor and digest check. On success the
callback sends one fold per query, using its incoming challenges and optional mask. -/
def merkleCaller (tr : S) : World F Dg S :=
  { W with
    round0 := fun qs rs β =>
      if kN words 0 ≤ 16 ∧ kN words 0 ≤ dN words 0 ∧ dN words 0 ≤ 54 ∧ qs.length ≤ 1048575 ∧
          openShapeOk (V W words claims pf) 0 (UInt64.ofNat qs.length) = true ∧
          (callerClimb W words claims pf tr qs).err = 0 then
        .ok ((List.range qs.length).map fun j =>
          fiberVal rs
            (LawfulField.inv (ringPow (genN W words claims pf (dN words 0)) (qs.getD j 0)))
            (LawfulField.inv (ringPow (genN W words claims pf (dN words 0)) (2 ^ (dN words 0 - kN words 0))))
            (sl (openedOf W words pf 0 qs.length) (j * 2 ^ kN words 0) (2 ^ kN words 0))
            (β.map fun b => (b, pextM W pf 5 0 (UInt64.ofNat j))))
      else .error (eMerkle 0) }

theorem callerClimb_binds (tr : S) (hkd : kN words 0 ≤ dN words 0) (hd : dN words 0 ≤ 54)
    (hn : (qsOf words Wd 0).length ≤ 1048575)
    (hl : (callerClimb W words claims pf tr (qsOf words Wd 0)).err = 0) :
    OpenBindsAt W words pf 0 (fun j => (qsOf words Wd 0).getD j 0) (qsOf words Wd 0).length := by
  let qs := qsOf words Wd 0
  let t := callerLeaves W words pf tr qs
  let h := dN words 0 - kN words 0
  have hh : (UInt64.ofNat h).toNat = h := mrk_ofNat_toNat _ (by unfold h; omega)
  have hm : (UInt64.ofNat qs.length).toNat = qs.length := mrk_ofNat_toNat _ (by unfold qs; omega)
  have ht : ∀ x ∈ qs, x < 2 ^ h := qsOf_lt words Wd 0 hkd hd
  have hpow : 2 ^ h ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) (by unfold h; omega)
  have hw : t.ws.length = qs.length := List.length_map _
  have hws : (sl t.ws 0 qs.length).map (·.toNat) = qs := by
    rw [sl, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hw)]
    change (qs.map UInt64.ofNat).map _ = _
    rw [List.map_map]
    apply Eq.trans _ (List.map_id qs)
    apply List.map_congr_left
    intro x hx
    have := ht x hx
    exact mrk_ofNat_toNat x (by omega)
  have hq (j : Nat) (hj : j < qs.length) : (t.ws.getD j 0).toNat = qs.getD j 0 := by
    change ((qs.map UInt64.ofNat).getD j 0).toNat = _
    rw [getD_lt _ _ _ (by rw [List.length_map]; exact hj), List.getElem_map, getD_lt _ _ _ hj]
    have := ht qs[j] (List.getElem_mem _)
    exact mrk_ofNat_toNat _ (by omega)
  have hdg (j : Nat) (hj : j < qs.length) : t.ds.getD j W.noDg = leafDig W words pf 0 j := by
    change ((List.range qs.length).map _).getD j _ = _
    rw [getD_lt _ _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  intro tree htree hr
  have hb := rootCheck_bind W words claims pf 0 (UInt64.ofNat h) 0 (UInt64.ofNat qs.length)
    t tree hl (by rw [hh]; unfold h; omega)
    (by rw [hm, hw]; exact Nat.le_of_eq (Nat.zero_add _))
    (by simp [t, callerLeaves])
    (by rw [hm, show (0 : UInt64).toNat = 0 from rfl, hws]; exact qsOf_strict words Wd 0)
    (by
      rw [hh, hm, show (0 : UInt64).toNat = 0 from rfl]
      intro w hw'
      exact ht _ (by rw [← hws]; exact List.mem_map_of_mem hw'))
    (by rw [hh]; exact htree) hr
  have hc := hb.2.2
  simp only [hh, hm, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at hc
  rcases hc with hall | hcoll
  · left
    intro j hj
    have hj' := hall j hj
    rw [hq j hj, hdg j hj] at hj'
    exact hj'
  · right
    have e : ((List.range qs.length).map fun j => ((t.ws.getD j 0).toNat, t.ds.getD j W.noDg))
        = ((List.range qs.length).map fun j => (qs.getD j 0, leafDig W words pf 0 j)) := by
      apply List.map_congr_left
      intro j hj
      rw [hq j (List.mem_range.mp hj), hdg j (List.mem_range.mp hj)]
    rw [e] at hcoll
    exact hcoll

/-- A producer of the caller obligation for arbitrary roots, words and proofs. No trust in
pre-authenticated values is needed. The only exception is a collision on the checked inputs,
the very same exception as for the ordinary first-round opening. -/
theorem callerBinds_merkle (tr : S) : CallerBinds (merkleCaller W words claims pf tr) words claims pf := by
  intro _ E Wd b σ maskW g trees hg hc hnb vs hv _
  unfold callbackOf merkleCaller at hv
  dsimp only at hv
  split at hv
  case isFalse => contradiction
  case isTrue h =>
    obtain ⟨hk, hkd, hd, hn, _, hl⟩ := h
    have hb := callerClimb_binds W words claims pf Wd tr hkd hd hn hl
    have ho := round_opens W words pf Wd b σ maskW g trees 0 (by decide) hk hkd hd hn hg hb hc hnb
    rw [← Except.ok.inj hv]
    unfold merkleCaller
    rw [virtOf_callback]
    rw [← map_getD_range (qsOf words Wd 0) 0 (virtOf W words claims pf E maskW 0 (g 0))]
    apply List.map_congr_left
    intro j hj
    rw [← fvOf_eq_virt W words claims pf E Wd g maskW 0 ho hkd j (List.mem_range.mp hj)]
    unfold fvOf
    by_cases hm : maskN words 0 = 1 <;> simp only [hm, ↓reduceIte] <;> rfl

/-- Use the actual mode of the round. A caller can only handle round zero. -/
theorem round_opens_checked (E : List F) (hcb : CallerBinds W words claims pf)
    (b : Nat → UInt64) (σ : Nat → List UInt8) (maskW : Nat → F) (g : Nat → Nat → F)
    (trees : Nat → Nat → Dg) (i : Nat) (hi : i ≤ 54) (hk : kN words i ≤ 16) (hkd : kN words i ≤ dN words i)
    (hd : dN words i ≤ 54) (htn : (qsOf words Wd i).length ≤ 1048575)
    (hg0 : g 0 = fun x => W.emb (b x))
    (hb : OpenEvidence W words claims pf E Wd i)
    (hc : CommitsAt W words pf i (trees i)
      (if i = 0 then leafOfBase W words b σ maskW else leafOfWord W words i (g i)))
    (hnb : ¬ RoundBroken W words pf Wd b σ maskW g trees i) :
    OpensChecked W words claims pf E Wd (g i) maskW i := by
  unfold OpensChecked
  by_cases h : custom (V W words claims pf) (UInt64.ofNat i) = true
  · rw [ite_eq_left h]
    have h0 : UInt64.ofNat i = 0 := by
      simp only [custom, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    have hi0 : i = 0 := by
      have := congrArg UInt64.toNat h0
      rw [mrk_ofNat_toNat _ (by omega)] at this
      exact this
    subst i
    exact hcb h E Wd b σ maskW g trees hg0 hc hnb
  · unfold OpenEvidence at hb
    rw [ite_eq_right h] at hb ⊢
    exact round_opens W words pf Wd b σ maskW g trees i hi hk hkd hd htn hg0 hb hc hnb

/-- **The compiled verifier accepts only words committed under the proof's roots, or a hash
collides.** Assume the four laws of `EmbHom`, odd
characteristic, claims and lists that fit, paired words and digests, and `CallerBinds`
(automatic for built-in openings). When `verifyC` ends live at the model instance, with `E` and `Wd` the elements and words its
transcript's replay drew, then for every commitment of the round words under the rounds' roots
(round `0`'s word the base words `b` with salts `σ` and mask word `maskW`, round `i`'s word `g i`;
the last round's when its leaves are sent without their pivot values hashed as the leaves the
verifier recovers), the protocol's verifier `whirVerifyAt` accepts the run the data names on the
parameters the statement's words name and the claims, or a round's opening names a collision of
the node hash or of the leaf hash (`RoundBroken`; in a last round whose leaves are sent without
their pivot values, `CmpBroken`). -/
theorem verifyC_commits (hW : EmbHom W) (hcb : CallerBinds W words claims pf)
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
      exact round_opens_checked W words claims pf Wd E hcb b σ maskW g trees i (by omega) k1 k2 k3 htn hg0 (hbind i hi hwb)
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

#assert_std_axioms callerClimb_binds callerBinds_merkle
#assert_std_axioms callerBinds_builtin round_opens_checked verifyC_commits round_opens round_opens_cmp

/-! ## Execution check

A one-variable hiding opening with one queried fiber. The challenge and the mask
challenge are both one, and the toy digest is the first base word. -/
namespace CallerExample

def spec : List UInt64 := [1, 1, 1, 0, 1, 0, 1, 0, 4, 1, 1, 1, 0]

def stmt : List (List Fp61 × Fp61) := [([zero], zero)]

def opening : Proof Fp61 UInt64 :=
  ⟨[], [⟨[(zero, zero)], some zero, none, [], [0, 0], [zero], [[]], []⟩], [zero], []⟩

def world (root : UInt64) : World Fp61 UInt64 Nat where
  emb a := Fp61.ofNat a.toNat
  fmul a b := UInt64.ofNat (Fp61.mul (Fp61.ofNat a.toNat) (Fp61.ofNat b.toNat)).val
  finv a := UInt64.ofNat (Fp61.inv (Fp61.ofNat a.toNat)).val
  limbs a := [UInt64.ofNat a.val]
  leaf0 _ xs _ := xs.getD 0 0
  leaf xs := UInt64.ofNat (xs.getD 0 zero).val
  node a b := a + b
  root0 := root
  noDg := 0
  absorbW s _ _ := s
  absorbD s _ := s
  drawE s := (one, s)
  drawW s := (0, s)

def model (r : UInt64) := merkleCaller (world r) spec stmt opening 0

theorem emb (r : UInt64) : EmbHom (model r) := by
  have e (a : Fp61) : Fp61.ofNat (UInt64.ofNat a.val).toNat = a := by
    apply Fp61.ext
    exact (congrArg (· % p61) (mrk_ofNat_toNat a.val
      (Nat.lt_trans a.isLt (show p61 < 2 ^ 64 by decide)))).trans (Nat.mod_eq_of_lt a.isLt)
  exact ⟨fun _ _ => e _, fun _ => e _, rfl, by
    change Fp61.ofNat inv2W.toNat = (Whir.inv2 : Fp61)
    decide +kernel⟩

def run (w : World Fp61 UInt64 Nat) : UInt64 :=
  (verifyC (H := V w spec stmt opening) (⟨0, [], [], [], [], 0⟩ : Tok Fp61 UInt64 Nat)).err

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
#tooth custom_verify_live :
    custom (V (model 0) spec stmt opening) 0 = true ∧ run (model 0) = 0 ∧
    run (model 1) = eMerkle 0 ∧
    run { model 0 with round0 := fun _ _ _ => .ok [one] } = eFinalFold := by
  decide +kernel

#assert_std_axioms emb custom_verify_live

end CallerExample

end Dsig.Verifier.WhirCModel
