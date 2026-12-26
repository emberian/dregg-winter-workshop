import Dsig.Logic.WfsDualRank

/-! Word values shared by the atom block and the per-rule extension proof.
The order columns can be arbitrary, in particular equal. -/
namespace Dsig.Logic.WfsDualRank

def bitW (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

def validT (t f : AtomSet) (sigma : Nat → BitVec 64) (r : GroundRule) : Bool :=
  r.pos.all (fun b => t b && decide ((sigma b).toNat < (sigma r.head).toNat)) &&
  r.neg.all (fun c => f c && decide ((sigma c).toNat < (sigma r.head).toNat))

def validS (t f : AtomSet) (ellS : Nat → BitVec 64) (r : GroundRule) : Bool :=
  r.neg.all (fun c => !t c) &&
  r.pos.all (fun b => !f b && decide ((ellS b).toNat < (ellS r.head).toNat))

/-- Initial values the flat rule rows read from the atom and rule tables. -/
structure PrefixData (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → BitVec 64)
    (w : Nat → BitVec 64) : Prop where
  atom : ∀ a, a < P.numAtoms → w (atomT a) = bitW (t a) ∧ w (atomF a) = bitW (f a) ∧
    w (atomSigma a) = sigma a ∧ w (atomEllS a) = ellS a
  arena : ∀ (r : GroundRule) (i : Nat), (r,i) ∈ P.rules.zipIdx →
    w (ruleArenaOff P + i) = packRuleSummary r.head (validT t f sigma r) (validS t f ellS r)

end Dsig.Logic.WfsDualRank
