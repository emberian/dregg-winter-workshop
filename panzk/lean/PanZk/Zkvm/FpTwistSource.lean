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

/-- Two parallel RAM leaves expose their own committed final roots, while
each registered shape determines its own mask count. This theorem makes no
claim that the continuation equations or PCS have been verified. -/
theorem parallel_source_relation (first second : Turn)
    (hfirst : first.sourcePinned) (hsecond : second.sourcePinned) :
    first.initRoot = first.receiverInitRoot ∧
    second.initRoot = second.receiverInitRoot ∧
    first.twistFinal = first.receiverFinalRoot ∧
    second.twistFinal = second.receiverFinalRoot ∧
    first.numMasks =
      24 + 2*first.logK + 2*first.logT*(first.digits+2) +
        12*first.digits + 2*first.bitVars ∧
    second.numMasks =
      24 + 2*second.logK + 2*second.logT*(second.digits+2) +
        12*second.digits + 2*second.bitVars := by
  rcases hfirst with ⟨hfroot, hfinit, hffinal, _, _, hfd, _, _, hfmask⟩
  rcases hsecond with ⟨hsroot, hsinit, hsfinal, _, _, hsd, _, _, hsmask⟩
  constructor
  · exact hfinit
  constructor
  · exact hsinit
  constructor
  · exact hfroot.trans hffinal
  constructor
  · exact hsroot.trans hsfinal
  constructor
  · rw [hfmask, committed_slots_formula _ _ _ hfd]
  · rw [hsmask, committed_slots_formula _ _ _ hsd]

/-- Exact missing book-to-source cut for the emitted q22 two-leaf book.
The current source does not establish this predicate. The independent Twist
verifier's `run_hidden` and `finish_slab` checks must also be extracted
before its host `verify_umem_turn` call can be removed. -/
def Q22TwistExtraction
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (first second : Turn) : Prop :=
  ∀ rec : PanZk.Zkvm.SemVmRefine.SRec,
    PanZk.Zkvm.SemVmRefine.BookSem
      (PanZk.Zkvm.FpPcs.inlineBook r [] .parallel false [] [r]) heap sponge rec →
    rec.region = 0#64 → rec.status = 0#64 →
    first.sourcePinned ∧ second.sourcePinned ∧
    first.index = 0 ∧ second.index = 0

theorem q22_extracted_parallel_source
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (first second : Turn)
    (hbook : Q22TwistExtraction r heap sponge first second)
    (rec : PanZk.Zkvm.SemVmRefine.SRec)
    (hsem : PanZk.Zkvm.SemVmRefine.BookSem
      (PanZk.Zkvm.FpPcs.inlineBook r [] .parallel false [] [r]) heap sponge rec)
    (hregion : rec.region = 0#64) (hstatus : rec.status = 0#64) :
    first.initRoot = first.receiverInitRoot ∧
    second.initRoot = second.receiverInitRoot ∧
    first.twistFinal = first.receiverFinalRoot ∧
    second.twistFinal = second.receiverFinalRoot ∧
    first.numMasks =
      24 + 2*first.logK + 2*first.logT*(first.digits+2) +
        12*first.digits + 2*first.bitVars ∧
    second.numMasks =
      24 + 2*second.logK + 2*second.logT*(second.digits+2) +
        12*second.digits + 2*second.bitVars := by
  obtain ⟨hf, hs, _, _⟩ := hbook rec hsem hregion hstatus
  exact parallel_source_relation first second hf hs

#assert_std_axioms committed_slots_formula
#assert_std_axioms parallel_source_relation
#assert_std_axioms q22_extracted_parallel_source

end PanZk.Zkvm.FpTwistSource
