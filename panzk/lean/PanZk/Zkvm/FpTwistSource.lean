import PanZk.Zkvm.FixedPointSemVmSpec
import PanZk.Zkvm.FpPcs
import PanZk.Zkvm.SemVmRefine
import Dsig.Tactics.StdAxioms

/-! The committed `umem` Twist companion of a parallel fixed-point leaf.
`verify_umem_turn` constructs one `UmemTwistCo` from two boundary roots,
registers its hidden shape, runs the continuation verifier and then finishes
the hiding PCS. The fixed-point book currently records this companion but
does not execute that entire verifier. The predicates below name the exact
source facts that a book extraction must establish. -/

namespace PanZk.Zkvm.FpTwistSource

set_option autoImplicit false

/-- Six-word Qrom148 root; the native `UmemRoot::D48` wire tag is 48. -/
structure Root48 where
  words : List Nat
  sixWords : words.length = 6
  deriving DecidableEq

/-- The registered `Init::Committed` Twist continuation shape, from
`continuation_hidden_sends/products` with `WORD_CLAIMS = 4` and
`LANE_VARS = 6`. `d` is the number of address digits. -/
def committedSends (logK logT d : Nat) : Nat :=
  3 + 2*logK + 2*logT*(d+2) + 3*d + 4 + 2 + 2*6 + (4+2)

def committedProducts (d : Nat) : Nat := 3*d - 1

def committedSlots (logK logT d : Nat) : Nat :=
  committedSends logK logT d + 3 * committedProducts d

/-- For any valid digit count, the native hidden mask shape has this
closed form. This is the value the receiver must bind in the uniform-plan
shape vector for the Twist companion. -/
theorem committed_slots_formula (logK logT d : Nat) (hd : 1 ≤ d) :
    committedSlots logK logT d =
      24 + 2*logK + 2*logT*(d+2) + 12*d := by
  unfold committedSlots committedSends committedProducts
  omega

/-- Logical boundary and registered-shape data for one Qrom148 turn. -/
structure Turn where
  index : Nat
  initRoot : Root48
  finalRoot : Root48
  twistFinal : Root48
  receiverInitRoot : Root48
  receiverFinalRoot : Root48
  initClaimPresent : Bool
  profileId : Nat
  logK : Nat
  logT : Nat
  digits : Nat
  bitVars : Nat
  sends : Nat
  products : Nat
  numMasks : Nat

/-- These are necessary source checks performed by `verify_umem_turn` and
`extract_twist_turn_trace`: the final root agrees, a committed initial
boundary claim is present, the uniform Qrom148 profile is selected, and
the registered shape accounts for every mask. -/
def Turn.sourcePinned (t : Turn) : Prop :=
  t.twistFinal = t.finalRoot ∧
  t.initRoot = t.receiverInitRoot ∧
  t.finalRoot = t.receiverFinalRoot ∧
  t.initClaimPresent = true ∧
  t.profileId = 2 ∧
  1 ≤ t.digits ∧
  t.sends = committedSends t.logK t.logT t.digits ∧
  t.products = committedProducts t.digits ∧
  t.numMasks = committedSlots t.logK t.logT t.digits + 2*t.bitVars

/-! No theorem here relates `Turn.sourcePinned` to an accepted book. The
registered parallel book checks only the Twist run's position, family and
seal locator (`FpBank.checkRegisteredWithTwist`, `FpBank.checkSeal`). The
turn's hidden run, its claim batch and its opening are verified by
`dsig_slab::twist::verify_umem_turn` on the prover's side. The statement a
book would have to enforce is `sourcePinned` of a turn *read from the
parent's arena*, together with the bank relation of
`PanZk.Zkvm.FpBankRelation` for the turn's own mask bank. -/

#assert_std_axioms committed_slots_formula

end PanZk.Zkvm.FpTwistSource
