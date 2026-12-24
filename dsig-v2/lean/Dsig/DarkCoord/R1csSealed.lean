import Dsig.DarkCoord.R1csGadgets
import Dsig.DarkCoord.R1csSubst

/-! # `Dsig.DarkCoord.R1csSealed` — salts, parameter wires and sums, for relations over sealed openings -/

namespace Dsig.DarkCoord.R1csBuilder

open Dsig.Piop
open Dsig.DarkCoord

set_option autoImplicit false

/-- Eight salt limbs as four limb pairs. -/
def saltPairs : List R1csLin → List (R1csLin × R1csLin)
  | a :: b :: rest => (a, b) :: saltPairs rest
  | _ => []

/-- Wires `start .. start + n` as forms (parameter blocks). -/
def paramWires (start n : Nat) : List R1csLin := (List.range n).map fun l => R1csLin.wire (start + l)

def saltPairsNat : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: saltPairsNat rest
  | _ => []

theorem saltPairs_map (f : R1csLin → Nat) :
    ∀ l : List R1csLin, (saltPairs l).map (fun p => (f p.1, f p.2)) = saltPairsNat (l.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [saltPairs, saltPairsNat, List.map, saltPairs_map f rest]

theorem allocBases_length : ∀ (n : Nat) (b : TB), (allocBases n b).1.length = n
  | 0, _ => rfl
  | n + 1, b => by simp only [allocBases, List.length_cons, allocBases_length n]

theorem saltPairs_length : ∀ l : List R1csLin, (saltPairs l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [saltPairs]
  | _ :: _ :: rest => by
    simp only [saltPairs, List.length_cons, saltPairs_length rest]
    omega

theorem paramWires_at {start n l : Nat} (hl : l < n) :
    atLin (paramWires start n) l = R1csLin.wire (start + l) := by
  simp only [paramWires, atLin, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hl, Option.map_some, Option.getD_some]

end Dsig.DarkCoord.R1csBuilder
