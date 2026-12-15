import PanZk.Zkvm.SheetpanStepSound

/-!
# Sheetpan extraction in one fixed query log

The recursive step must link a decoded witness to the actual committed
table. Quantifying over arbitrary query logs *after* fixing the opening
bundle loses that connection. The first lemma isolates the problem in
the older abstract interface. It concerns the statement of a Lean
hypothesis only.

Here the contract applies to accepted statements in one log, with one
registered key, genesis and choice of verifier coins. It must supply a
matching logged query and prove its linkage and transition. We retain the
upstream framed-XOF collision and bad-opening branches. Bounding those
events additionally requires a security reduction for the deployed system.
-/

namespace PanZk.Zkvm.ScopedSheetpan

open PanZk.Zkvm.StraightlineIvcReduction
open PanZk.Zkvm.SheetpanStepSound
open Dsig.Spine

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {S D : Type} [DecidableEq S] [DecidableEq D]

def Holds (b : SheetpanPcsBundle) : Prop :=
  ∀ cl ∈ b.claims, cl.Holds (committedBitTable b.wTable)

/-- In the original interface an arbitrary singleton log could assign
a witness with the wrong key to this root. Consequently no all-true
bundle can satisfy its global contract when a different key exists. -/
theorem global_contract_excludes_honest_bundle
    (sys : SheetpanStepSystem S D) (coin : SheetpanCoin)
    (vk other : D) (hne : other ≠ vk) (g cur : S) (h : Nat) (root : D) :
    ¬ Holds (sys.pcsOf vk g cur h root) := by
  intro hall
  let q : FramedXofQuery S D := ⟨[], [], ⟨other, g, cur, none⟩⟩
  have sat := sys.stepContract [(q, root)] coin vk g cur h root q List.mem_cons_self hall
  cases h with
  | zero => exact hne sat.1
  | succ h => exact hne sat.1

abbrev Pcs (S D : Type) := D → S → S → Nat → D → SheetpanPcsBundle
abbrev Log (S D : Type) := List (FramedXofQuery S D × D)

def Accepts (pcs : Pcs S D) (coin : SheetpanCoin)
    (vk : D) (g cur : S) (h : Nat) (root : D) : Prop :=
  sheetpanVerifyWithPow (pcs vk g cur h root) coin = true

def Bad (pcs : Pcs S D) (log : Log S D) (coin : SheetpanCoin) (vk : D) (g : S)
    (h : Nat) (cur : S) (root : D) : Prop :=
  Accepts pcs coin vk g cur h root ∧
    ((∀ q, (q, root) ∉ log) ∨ ¬ Holds (pcs vk g cur h root))

/-- A fixed-log contract. The decoded witness, its predecessor and the
transition all refer to the same query. The parent must be accepted at
the previous height under the same key and genesis. -/
def Contract (pcs : Pcs S D) (log : Log S D) (coin : SheetpanCoin)
    (vk : D) (g : S) (step : S → S → Bool) : Prop :=
  ∀ cur h root, Accepts pcs coin vk g cur h root →
    (∃ q, (q, root) ∈ log) → Holds (pcs vk g cur h root) →
    ∃ q, (q, root) ∈ log ∧
      StepLinkage (Accepts pcs coin) vk g cur (decodeSheetpan q) h ∧
      step (decodeSheetpan q).prev (decodeSheetpan q).next = true

variable {pcs : Pcs S D} {log : Log S D} {coin : SheetpanCoin}
    {vk : D} {g : S} {step : S → S → Bool}

theorem local_step (link : Contract pcs log coin vk g step) :
    StepSound log decodeSheetpan step (Accepts pcs coin) (Bad pcs log coin vk g) vk g := by
  intro cur h root ok
  by_cases logged : ∃ q, (q, root) ∈ log
  · by_cases holds : Holds (pcs vk g cur h root)
    · obtain ⟨q, hq, hl, hok⟩ := link cur h root ok logged holds
      exact Or.inl ⟨q, hq, stepSat_of_linkage step _ vk g cur (decodeSheetpan q) h hl hok⟩
    · exact Or.inr ⟨ok, Or.inr holds⟩
  · exact Or.inr ⟨ok, Or.inl fun q hq => logged ⟨q, hq⟩⟩

theorem knowledge_sound (Xof : List Nat → D)
    (consistent : LogConsistentWithXof Xof log)
    (link : Contract pcs log coin vk g step)
    {cur : S} {h : Nat} {root : D} (ok : Accepts pcs coin vk g cur h root) :
    (∃ ss, (extractIvcChain log decodeSheetpan step vk g h cur root).1 = .chain ss ∧
      ValidChain step g cur h ss) ∨
    Nonempty (FramedXofCollision Xof) ∨
    ∃ k c r, k ≤ h ∧ Bad pcs log coin vk g k c r := by
  rcases straightline_ivc_knowledge_sound log decodeSheetpan step
      (Accepts pcs coin) (Bad pcs log coin vk g) vk g (local_step link) h cur root ok with
    chain | ⟨q, q', digest, _, ne, a, b⟩ | ⟨_, bad⟩
  · exact Or.inl chain
  · exact Or.inr (Or.inl (framedXof_collision_of_log_collision Xof log consistent ne a b))
  · exact Or.inr (Or.inr bad)

section Receipt

open Dsig.Spine.SheetpanReceiptSlabEmit
open Dsig.Compiler.SlabPiopSound

variable {B : Nat} {P : SlabPlan} {bundles : Pcs ReceiptChainState D}
    {entries : Log ReceiptChainState D} {genesis : ReceiptChainState}

/-- Receipt-specific lowering assumptions. The first three are the same
ones used by `receipt_hslab`. The final field requires one matching query
for this accepted statement in the fixed log, and relates both states
to the actual lowered receipt trace. -/
structure ReceiptLowering (B : Nat) (P : SlabPlan) (bundles : Pcs ReceiptChainState D)
    (entries : Log ReceiptChainState D) (coin : SheetpanCoin) (vk : D)
    (genesis : ReceiptChainState)
    (claims : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims) : Prop where
  plan : P.Lowers (sheetpanReceiptBatchCircuit B)
  split : ReceiptClaimsSplit B P bundles claims
  coprocessors : ReceiptCoprocessorsSound B P bundles claims
  link : ∀ cur h root, Accepts bundles coin vk genesis cur h root →
    (∃ q, (q, root) ∈ entries) → Holds (bundles vk genesis cur h root) →
    ∃ q, (q, root) ∈ entries ∧
      (decodeSheetpan q).prev =
        receiptStateAt (slabTrace P (bundles vk genesis cur h root).wTable) 0 ∧
      (decodeSheetpan q).next =
        receiptStateAt (slabTrace P (bundles vk genesis cur h root).wTable) B ∧
      StepLinkage (Accepts bundles coin) vk genesis cur (decodeSheetpan q) h

theorem receipt_contract
    {claims : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims}
    (lower : ReceiptLowering B P bundles entries coin vk genesis claims) :
    Contract bundles entries coin vk genesis (receiptStepOk B) := by
  intro cur h root ok logged holds
  obtain ⟨q, mem, prev, next, parent⟩ := lower.link cur h root ok logged holds
  have sat := receipt_hslab B P lower.plan bundles claims lower.split lower.coprocessors
    vk genesis cur h root holds
  obtain ⟨_, len, step⟩ := sheetpanReceiptBatchCircuit_sound B _ _ sat
  refine ⟨q, mem, parent, ?_⟩
  rw [receiptStepOk_iff, prev, next]
  exact ⟨_, _, _, len, step⟩

end Receipt

#assert_std_axioms receipt_contract
#assert_std_axioms global_contract_excludes_honest_bundle
#assert_std_axioms knowledge_sound

end PanZk.Zkvm.ScopedSheetpan
