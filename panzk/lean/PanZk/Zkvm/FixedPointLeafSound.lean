import PanZk.Zkvm.FixedPointSemVmSpec
import PanZk.Zkvm.FpRaggedAlgebra
import PanZk.Zkvm.FpPcs
import PanZk.Zkvm.SemVmRefine
import Dsig.Spine.ClaimBatch
import Dsig.Tactics.StdAxioms

/-! Two child openings of the production fixed-point verifier.  The semantic
extraction from `FpPcs.inlineBook` is an explicit boundary: `book_sound`
supplies `BookSem`, while no weakest-precondition proof yet extracts every
field below from that large book.  In particular, a PCS acceptance bit alone
does not prove a child transition or a batch of claims. -/

namespace PanZk.Zkvm.FixedPointLeafSound

open PanZk.Zkvm.FixedPointSemVmVerifier
open Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield CommRingOps LawfulCommRing

set_option autoImplicit false

/-- Repeated multiplication used by the registered bank schedule. -/
def powersFrom {R : Type} [CommRingOps R] (eta initial : R) : Nat → R
  | 0 => initial
  | n + 1 => mul (powersFrom eta initial n) eta

def fieldPower {R : Type} [CommRingOps R] (eta : R) : Nat → R
  | 0 => one
  | n + 1 => mul (fieldPower eta n) eta

theorem powersFrom_one {R : Type} [LawfulIntegralDomain R] (eta : R) (n : Nat) :
    powersFrom eta (one : R) n = fieldPower eta n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powersFrom, fieldPower, ih]

/-- The book-checked batch equation includes *all* ClaimBatch terms in
their absorbed order.  `batchSum_eq_rlc` makes the reverse coefficient
relation an equality of the true and claimed full linear combinations. -/
structure RawBatch (R : Type) [LawfulIntegralDomain R] where
  n : Nat
  table : List Bool → R
  eta : R
  claims : List (LinClaim R)
  terminal : R
  scale : R
  pcsAccepted : Prop

def BookBatchChecks {R : Type} [LawfulIntegralDomain R] (b : RawBatch R) : Prop :=
  (∀ c ∈ b.claims, ∀ t ∈ c.1, t.2.length = b.n) ∧
  b.terminal = rlc b.eta (b.claims.map Prod.snd) ∧
  b.scale = powersFrom b.eta one b.claims.length ∧
  b.pcsAccepted

theorem checkedBatch_full_relation {R : Type} [LawfulIntegralDomain R]
    (b : RawBatch R) (hbook : BookBatchChecks b)
    (hprimitive : b.terminal = batchSum b.n b.table b.eta b.claims) :
    rlc b.eta (b.claims.map fun c => termsVal b.table c.1) =
      rlc b.eta (b.claims.map Prod.snd) ∧ b.scale = fieldPower b.eta b.claims.length := by
  obtain ⟨hlen, hterminal, hpower, _⟩ := hbook
  constructor
  · rw [← batchSum_eq_rlc b.n b.table b.eta b.claims hlen,
      ← hprimitive, hterminal]
  · rw [hpower, powersFrom_one]

/-- Two actual child roles, with one receiver-pinned leaf book.  These are
the individual checks performed by the child-plan row: book identity,
outcome, uniform plan and contiguous frontier.  `opening₀` and `opening₁`
are the two bank-tail/PCS relations selected by their routes. -/
structure RawTwoLeaves (Vk State R : Type) [LawfulIntegralDomain R] where
  selfVk : Vk
  leafVk : Vk
  budget : FixedPointSecurityBudget
  rootPlan : UniformPlanConfig
  rootPre : State
  rootPost : State
  firstVk : Vk
  secondVk : Vk
  firstOutcome : Nat
  secondOutcome : Nat
  firstPlan : UniformPlanConfig
  secondPlan : UniformPlanConfig
  firstPre : State
  firstPost : State
  secondPre : State
  secondPost : State
  opening₀ : RawBatch R
  opening₁ : RawBatch R

/-- Exact child-plan facts to extract from the successful root record. -/
def BookFieldChecks {Vk State R : Type} [LawfulIntegralDomain R]
    (e : RawTwoLeaves Vk State R) : Prop :=
  e.firstVk = e.leafVk ∧ e.secondVk = e.leafVk ∧
  e.firstOutcome = 0 ∧ e.secondOutcome = 0 ∧
  uniformPlanGuard e.budget e.firstPlan = true ∧
  uniformPlanGuard e.budget e.secondPlan = true ∧
  e.firstPre = e.rootPre ∧ e.firstPost = e.secondPre ∧
  e.secondPost = e.rootPost

def RawTwoLeaves.tree {Vk State R : Type} [LawfulIntegralDomain R]
    (e : RawTwoLeaves Vk State R) : FixedPointTree Vk State :=
  .recFold e.selfVk 0 e.rootPlan
    ⟨e.selfVk, e.leafVk, e.budget, e.rootPre, e.rootPost⟩
    [.baseLeaf e.firstVk e.firstOutcome e.firstPlan e.firstPre e.firstPost,
     .baseLeaf e.secondVk e.secondOutcome e.secondPlan e.secondPre e.secondPost]

/-- Deterministic child-plan consequence.  Neither `TreeVerified` nor
`childStepValid` is a premise. -/
theorem checked_two_leaves_tree_verified {Vk State R : Type}
    [DecidableEq Vk] [DecidableEq State] [LawfulIntegralDomain R]
    (e : RawTwoLeaves Vk State R) (hfields : BookFieldChecks e) :
    FixedPointTree.TreeVerified e.tree := by
  obtain ⟨hvk₀, hvk₁, ho₀, ho₁, hp₀, hp₁, hf₀, hfm, hf₁⟩ := hfields
  simp [RawTwoLeaves.tree, FixedPointTree.TreeVerified,
    FixedPointTree.childrenChainOk, FixedPointTree.childStepValid,
    FixedPointTree.preState, FixedPointTree.postState,
    hvk₀, hvk₁, ho₀, ho₁, hp₀, hp₁, hf₀, hfm, hf₁]

/-- The primitive opening/sumcheck assumption is local to each checked
PCS relation.  It does not assert any child state or verifier outcome. -/
def PrimitiveOpeningSound {R : Type} [LawfulIntegralDomain R]
    (b : RawBatch R) : Prop :=
  b.pcsAccepted → b.terminal = batchSum b.n b.table b.eta b.claims

/-- The Fiat–Shamir good-event premise excludes a challenge at which a
false absorbed claim cancels in the full random linear combination. -/
def FiatShamirGood {R : Type} [LawfulIntegralDomain R]
    (b : RawBatch R) : Prop :=
  rlc b.eta (b.claims.map fun c => termsVal b.table c.1) =
    rlc b.eta (b.claims.map Prod.snd) →
    ∀ c ∈ b.claims, c.Holds b.table

theorem two_leaf_claims_and_tree {Vk State R : Type}
    [DecidableEq Vk] [DecidableEq State] [LawfulIntegralDomain R]
    (e : RawTwoLeaves Vk State R)
    (hfields : BookFieldChecks e)
    (hbook₀ : BookBatchChecks e.opening₀)
    (hbook₁ : BookBatchChecks e.opening₁)
    (hp₀ : PrimitiveOpeningSound e.opening₀)
    (hp₁ : PrimitiveOpeningSound e.opening₁)
    (hfs₀ : FiatShamirGood e.opening₀)
    (hfs₁ : FiatShamirGood e.opening₁) :
    FixedPointTree.TreeVerified e.tree ∧
    (∀ c ∈ e.opening₀.claims, c.Holds e.opening₀.table) ∧
    (∀ c ∈ e.opening₁.claims, c.Holds e.opening₁.table) ∧
    e.opening₀.scale = fieldPower e.opening₀.eta e.opening₀.claims.length ∧
    e.opening₁.scale = fieldPower e.opening₁.eta e.opening₁.claims.length := by
  obtain ⟨h₀, hpow₀⟩ := checkedBatch_full_relation e.opening₀ hbook₀ (hp₀ hbook₀.2.2.2)
  obtain ⟨h₁, hpow₁⟩ := checkedBatch_full_relation e.opening₁ hbook₁ (hp₁ hbook₁.2.2.2)
  exact ⟨checked_two_leaves_tree_verified e hfields, hfs₀ h₀, hfs₁ h₁, hpow₀, hpow₁⟩

/-- The emitted two-position q22 leaf book: positional routes, the registered
grammars and the receiver's source table, as `FpPcs.main --positional
--parallel` builds it. -/
def q22TwoLeafBook (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (grammars : List PanZk.Zkvm.FpPcs.Grammar)
    (specs : List PanZk.Zkvm.FpRaggedSourceRow.RegionSpec) :=
  PanZk.Zkvm.FpPcs.inlineBook r [] .parallel true grammars [r] specs

/-- Weakest-precondition obligation for the production book. `extract` reads
the two child records out of the parent's heap; the obligation is that every
accepted root record of the book forces the child-plan and batch checks on
*those* records. Nobody discharges it. `FpBatchTailRegionContract` proves the
read and field steps of one of the book's 49 regions. -/
def Q22BookExtraction {Vk State R : Type} [LawfulIntegralDomain R]
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (grammars : List PanZk.Zkvm.FpPcs.Grammar)
    (specs : List PanZk.Zkvm.FpRaggedSourceRow.RegionSpec)
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (extract : (BitVec 64 → BitVec 64 × BitVec 64) → RawTwoLeaves Vk State R) : Prop :=
  ∀ rec : PanZk.Zkvm.SemVmRefine.SRec,
    PanZk.Zkvm.SemVmRefine.BookSem (q22TwoLeafBook r grammars specs) heap sponge rec →
    rec.region = 0#64 → rec.status = 0#64 →
    BookFieldChecks (extract heap) ∧ BookBatchChecks (extract heap).opening₀ ∧
      BookBatchChecks (extract heap).opening₁

/-- Rust lowering must produce the same accepted root record, heap and
registered q22 book used by the Lean semantics. This is a correspondence
between the Rust interpreter and `BookSem`; no Lean theorem can discharge it,
and `book_sound` supplies `BookSem` only from satisfied compiled circuits. -/
def RustLowering {Native : Type}
    (accepted : Native → Prop)
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (grammars : List PanZk.Zkvm.FpPcs.Grammar)
    (specs : List PanZk.Zkvm.FpRaggedSourceRow.RegionSpec)
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) : Prop :=
  ∀ trace, accepted trace →
    ∃ rec : PanZk.Zkvm.SemVmRefine.SRec,
      PanZk.Zkvm.SemVmRefine.BookSem (q22TwoLeafBook r grammars specs) heap sponge rec ∧
      rec.region = 0#64 ∧ rec.status = 0#64

/-- Conditional consequence for the records `extract` reads from the heap.
Undischarged premises, all four needed: `hlower` (Rust to `BookSem`),
`hextract` (the book's weakest precondition), `hp₀`/`hp₁` (an accepted opening
forces the batch terminal value) and `hfs₀`/`hfs₁` (the challenge avoids the
exceptional set of the random linear combination).

`hp₀`/`hp₁` do not hold for the present book. The terminal weight and offset
of the claim batch are advice (`fpChildPlanRowWith`), and all but 82 of a
leaf's 3493 bank coefficients are advice, so by
`FpBankRelation.pinned_agreement_admits_any_value` an accepted opening does
not determine the terminal value. The theorem states what would follow once
the book derives them. -/
theorem q22_native_two_leaf_consequence {Native Vk State R : Type}
    [DecidableEq Vk] [DecidableEq State] [LawfulIntegralDomain R]
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row)
    (grammars : List PanZk.Zkvm.FpPcs.Grammar)
    (specs : List PanZk.Zkvm.FpRaggedSourceRow.RegionSpec)
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (accepted : Native → Prop) (trace : Native)
    (extract : (BitVec 64 → BitVec 64 × BitVec 64) → RawTwoLeaves Vk State R)
    (hlower : RustLowering accepted r grammars specs heap sponge)
    (hextract : Q22BookExtraction r grammars specs heap sponge extract)
    (hp₀ : PrimitiveOpeningSound (extract heap).opening₀)
    (hp₁ : PrimitiveOpeningSound (extract heap).opening₁)
    (hfs₀ : FiatShamirGood (extract heap).opening₀)
    (hfs₁ : FiatShamirGood (extract heap).opening₁)
    (haccepted : accepted trace) :
    FixedPointTree.TreeVerified (extract heap).tree ∧
    (∀ c ∈ (extract heap).opening₀.claims, c.Holds (extract heap).opening₀.table) ∧
    (∀ c ∈ (extract heap).opening₁.claims, c.Holds (extract heap).opening₁.table) ∧
    (extract heap).opening₀.scale =
      fieldPower (extract heap).opening₀.eta (extract heap).opening₀.claims.length ∧
    (extract heap).opening₁.scale =
      fieldPower (extract heap).opening₁.eta (extract heap).opening₁.claims.length := by
  obtain ⟨rec, hsem, hregion, hstatus⟩ := hlower trace haccepted
  obtain ⟨hfields, hbook₀, hbook₁⟩ := hextract rec hsem hregion hstatus
  exact two_leaf_claims_and_tree (extract heap) hfields hbook₀ hbook₁ hp₀ hp₁ hfs₀ hfs₁

#assert_std_axioms powersFrom_one checkedBatch_full_relation
#assert_std_axioms checked_two_leaves_tree_verified two_leaf_claims_and_tree
#assert_std_axioms q22_native_two_leaf_consequence

end PanZk.Zkvm.FixedPointLeafSound
