-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.Audit
import Dsig.ConcreteSecurity.BinPcsShipped

/-!
# Audit of the `BinPcs` plan table

`#concrete_security_audit` (`Dsig.ConcreteSecurity.Audit`) on the plan table's theorems, pinned with
`#guard_msgs`: every row meets its target (`shippedRows_meet`), one query fewer misses it
(`shippedRows_tight`), the verifier statement holds at every row (`shippedRows_opening_sound`), and
a wider challenge field only lowers a row's error from 128 bits on (`rbrAt_antitone`).

`Row.OpeningSound` is a definition, so the audit of `shippedRows_opening_sound` shows none of its
premises. `shippedRows_opening_sound_stated` is that theorem with the definition written out, and
its audit lists each premise and names `CWYZ26_AffineBaseFoldSound`.

The audit is in a module of its own so that `Dsig.ConcreteSecurity.Audit`, which other projects
import for the command, does not import the opening's model.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

open Dsig.ConcreteSecurity
open Dsig.Spine
open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

set_option exponentiation.threshold 1024

/-- `shippedRows_opening_sound` with `Row.OpeningSound` written out. -/
theorem shippedRows_opening_sound_stated (r : Row) (hr : r ∈ shippedRows)
    (F : ChallengeField) (hF : r.target.fieldBits ≤ F.bits) (N : Nat) (hN : 0 < N)
    (claims : List (Claim F.E)) (wc : Option (WordClaimOn F.E))
    (hK : claims.length + wordCount wc ≤ Row.maxClaims)
    (hlen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) → UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E → List Nat → Bool)
    (merkleCollision : Prop) (members : List (BinPcsMember F))
    (hhonest : ∀ m ∈ members, m.Honest r.shape claims wc finalEval wEval)
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound F r.shape (baseFoldAccepts η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (hfalse : ∀ m ∈ members, (∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) ∨
      ∃ w ∈ wc, w.2 ≠ wordTrue m.wTable w.1)
    (hnocoll : ¬ merkleCollision) :
    let p := r.shape
    let S := F.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits :=
  shippedRows_opening_sound r hr F hF N hN claims wc hK hlen laneEvals ringP finalOf finalEval wEval
    baseFoldAccepts merkleCollision members hhonest hbf hfalse hnocoll

end Dsig.ConcreteSecurity.BinPcsPlan

/--
info: BinPcs plan table: every row meets its target
  theorem: Dsig.ConcreteSecurity.BinPcsPlan.shippedRows_meet
  proved: shippedRows.all Row.meets = true
  named hypotheses: none
  axioms: std
BinPcs plan table: one query fewer misses the target
  theorem: Dsig.ConcreteSecurity.BinPcsPlan.shippedRows_tight
  proved: shippedRows.all Row.tight = true
  named hypotheses: none
  axioms: std
BinPcs plan table: the opening at every row
  theorem: Dsig.ConcreteSecurity.BinPcsPlan.shippedRows_opening_sound
  for all: (r : Row)
  given: r ∈ shippedRows
  proved: r.OpeningSound
  named hypotheses: none
  axioms: std
BinPcs plan table: the opening at every row, written out
  theorem: Dsig.ConcreteSecurity.BinPcsPlan.shippedRows_opening_sound_stated
  for all: (r : Row) (F : Dsig.BinField.ChallengeField) (N : Nat) (claims : List (Dsig.Spine.Claim F.E)) (wc : Option (Dsig.Spine.WordClaimOn F.E)) (laneEvals : Nat → Nat → F.E) (ringP : F.E → F.E → List (F.E × F.E) → Dsig.Piop.UniPoly F.E × Dsig.Piop.UniPoly F.E) (finalOf : F.E → F.E → List (F.E × F.E) → List F.E) (finalEval : List F.E → List F.E → F.E) (wEval : F.E → F.E → List F.E → F.E) (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E → List Nat → Bool) (merkleCollision : Prop) (members : List (Dsig.Spine.BinPcsMember F))
  given: r ∈ shippedRows
  given: r.target.fieldBits ≤ F.bits
  given: 0 < N
  given: claims.length + Dsig.Spine.wordCount wc ≤ Row.maxClaims
  given: ∀ (cl : Dsig.Spine.Claim F.E), cl ∈ claims → cl.fst.length = 6 + r.shape.wordVars
  given: ∀ (m : Dsig.Spine.BinPcsMember F), m ∈ members → Dsig.Spine.BinPcsMember.Honest r.shape claims wc finalEval wEval m
  given: ∀ (η α : F.E), Dsig.Spine.CWYZ26_AffineBaseFoldSound F r.shape (baseFoldAccepts η α) (List.map Dsig.Spine.BinPcsMember.trueFinal members) merkleCollision
  given: ∀ (m : Dsig.Spine.BinPcsMember F), m ∈ members → (∃ cl, cl ∈ claims ∧ ¬Dsig.Spine.Claim.Holds (Dsig.Spine.committedBitTable m.wTable) cl) ∨ ∃ w, w ∈ wc ∧ w.snd ≠ Dsig.Spine.wordTrue m.wTable w.fst
  given: ¬merkleCollision
  proved: have p := r.shape;
have S := F.elems;
have AllCoins := Dsig.Spine.coinPairs (Dsig.Spine.coinPairs S S) (Dsig.Spine.coinPairs (Dsig.Piop.Twist.tuples (Dsig.Spine.coinPairs S S) p.wordVars) (words p.numFibers p.queries));
have AllCoinsPow := Dsig.Spine.coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins;
have accPow := List.filter (fun c => c.fst % 2 ^ r.powBits == 0 && Dsig.Spine.binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts c.snd.fst.fst c.snd.fst.snd c.snd.snd.fst c.snd.snd.snd) AllCoinsPow;
Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits
  named hypotheses: Dsig.Spine.CWYZ26_AffineBaseFoldSound
  axioms: std
BinPcs: a wider field only lowers the error, from 128 bits
  theorem: Dsig.ConcreteSecurity.BinPcsPlan.rbrAt_antitone
  for all: (r : Row) (b : Nat) (b' : Nat)
  given: 128 ≤ b
  given: b ≤ b'
  proved: rbrAt b' r ≤ rbrAt b r
  named hypotheses: none
  axioms: std
-/
#guard_msgs in
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinPcsPlan in
#concrete_security_audit
  "BinPcs plan table: every row meets its target" shippedRows_meet
  "BinPcs plan table: one query fewer misses the target" shippedRows_tight
  "BinPcs plan table: the opening at every row" shippedRows_opening_sound
  "BinPcs plan table: the opening at every row, written out" shippedRows_opening_sound_stated
  "BinPcs: a wider field only lowers the error, from 128 bits" rbrAt_antitone
