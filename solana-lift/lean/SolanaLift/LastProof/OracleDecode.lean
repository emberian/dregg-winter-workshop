-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Front
import SolanaLift.LastProof.OpenSpec

/-!
# Decoding the oracle opening transcript from a verifier input

The challenges, round polynomials, final table, and ordering of the queried
rows are determined by the input. The oracle words are supplied separately.
`LastProof.OracleView` joins this decoder with the emitted verifier run to
prove `View.agrees`.
-/

namespace SolanaLift.LastProof

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (weightH combine valuesH)
open PanZk.Zkvm.LastProofSteps (pubOf)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- The words visible to the vault starting at byte 136 of the state account. -/
def copiedStatement (state : Bytes) (base : UInt64) : List Nat :=
  (List.range statementWords).map fun j => (get64 state (base + adr (saidAt + 8 * j))).toNat

/-- The node's TAKE operation discards words 32 through 38 only after
checking that each is zero. This preserves every public row of the proof. -/
theorem pubOf_batch (state : Bytes) (base : UInt64)
    (padding : ∀ j, 32 ≤ j → j < statementWords → get64 state (base + adr (saidAt + 8 * j)) = 0) :
    pubOf ((copiedStatement state base).take 32) = pubOf (copiedStatement state base) := by
  have same (j : Nat) : ((copiedStatement state base).take 32).getD j 0 =
      (copiedStatement state base).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    split
    · rfl
    · by_cases h : j < statementWords
      · rw [copiedStatement, List.getElem?_map, List.getElem?_range h]
        simp only [Option.map_some, Option.getD_none, Option.getD_some, padding j (by omega) h]
        rfl
      · rw [List.getElem?_eq_none (by simp [copiedStatement, Nat.le_of_not_lt h])]
  funext i
  match i with
  | 0 | 1 | 2 => rfl
  | i + 3 => simp only [pubOf, same]

namespace OracleView

open Opening (Msg Coin Phase)
open OpenSpec (rNext rNonce rValue)

abbrev Words := Nat → Nat → List Ext
abbrev Message := Msg Ext × Coin Ext

def roots (i : Nat) : Ext := natToRing (root i)

def absorb (I : Bytes) (d : List UInt8) (a n : Nat) : List UInt8 :=
  sha (d ++ bytesAt I (adr a) n)

def foldMsg (I : Bytes) (d : List UInt8) (a : Nat) : Message × List UInt8 :=
  let d' := absorb I d a 48
  ((.poly (elt I a) (elt I (a + 24)), .fe (coinOf d')), d')

/-- A query uses the order of the supplied rows. Their one-byte indices
select the corresponding draws from the digest. -/
def draw (p : Plan) (I : Bytes) (i : Nat) (d : List UInt8) : Coin Ext × List UInt8 :=
  let d' := absorb I d (rNonce p proofAt i) 8
  let m := memOfDigest d'
  let work := (get64 m (adr state) &&& adr (2 ^ p.grind - 1)).toNat
  let t := (p.rounds[i]!).t
  let xs := (List.range t).map fun q => placeOf p i m (numOf (rNonce p proofAt i + 8) I q)
  (.q work xs, shaN ((t + 7) / 8) d')

/-- Decode one phase, taking a committed oracle word at the point its cap
enters the transcript. The last table and every polynomial are in the input. -/
def read (p : Plan) (I : Bytes) (words : Words) (d : List UInt8) : Phase → Message × List UInt8
  | .fold i j => foldMsg I d (proofAt + p.roundAt i + 48 * j)
  | .ood i =>
    let d' := absorb I d (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap)
    ((.word (words (i + 1)), .fe (coinOf d')), d')
  | .query i =>
    let a := rNext p proofAt i
    let (m, d') : Msg Ext × List UInt8 :=
      match p.rounds[i + 1]? with
      | some _ => (.val (elt I (rValue p proofAt i)), absorb I d (rValue p proofAt i) 24)
      | none => (.final ((List.range (2 ^ p.fin)).map fun j => elt I (a + 24 * j)), absorb I d a (24 <<< p.fin))
    let (coin, after) := draw p I i d'
    ((m, coin), after)
  | .gam _ => ((.none, .fe (coinOf (sha d))), sha d)
  | .fin j => foldMsg I (if j = 0 then sha d else d) (proofAt + p.roundAt p.rounds.length + 48 * j)

def decode (p : Plan) (I : Bytes) (words : Words) : List Phase → List UInt8 → List Message
  | [], _ => []
  | phase :: phases, d =>
    let (x, d') := read p I words d phase
    x :: decode p I words phases d'

def transcript (p : Plan) (name : List UInt64) (I : Bytes) (words : Words) : List Message :=
  let d := Front.afterHash p I (digRows p I (digCells p name I))
  decode p I words (Opening.phases p) (digWires p I (digReads p I d))

def weight (p : Plan) (name : List UInt64) (I : Bytes) : Nat → Ext :=
  weightH p.k p.nch p.cols (Front.coins p name I)

def value (p : Plan) (name : List UInt64) (I : Bytes) : Ext :=
  let c := Front.coins p name I
  combine c.gamma (valuesH p.nch (pubOf (stmtOf I)) p.cols c (Front.sent p name I))

end OracleView
end SolanaLift.LastProof

#assert_std_axioms SolanaLift.LastProof.pubOf_batch
