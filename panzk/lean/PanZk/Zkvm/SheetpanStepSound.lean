import Dsig.Spine.SheetpanIvcBridge
import Dsig.Spine.SheetpanReceiptSlabEmit
import Dsig.Compiler.SlabPiopSound
import PanZk.Zkvm.StraightlineIvcReduction
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SheetpanStepSound` — `StraightlineIvcReduction.StepSound` for `dsig-sheetpan`

**Scope of the step contract.** New consumers should import
`PanZk.Zkvm.ScopedSheetpan`. The historical `SheetpanStepSystem.stepContract`
below quantifies over all logs, allowing an unrelated decoded witness under
the same root. With two possible keys this precludes an all-true opening
bundle, as proved by `ScopedSheetpan.global_contract_excludes_honest_bundle`.
The parts depending on that contract are conditional implications only.
The fixed-log extraction in `ScopedSheetpan.knowledge_sound` restricts the
linkage obligation to matching queries in one authenticated log.

Instantiates the parameters `Accepts`, `decode`, `RbrBad` and `badAt` of
`PanZk.Zkvm.StraightlineIvcReduction` with `Dsig.Spine.Batch`'s `BinPcs` verifier
(`binPcsVerifyAt`, `binPcs_opening_sound`) and `[HKKTW26]` PoW query counting at the deployed
`dsig-sheetpan` step (`Dsig.Spine.sheetpanRow`: `bit_vars = 28, log_inv_rate = 3, folds [6, 4],
final_vars = 12, Q = 116, pow_bits = 20`),
and derives `StepSound` from a step contract (part 3). Part 4 builds that contract for the receipt
step, from the Lean-emitted receipt circuit, the soundness of the `SLBC` lowering and stated
hypotheses:

1. **Concrete Framed-XOF Queries & Constructive Collision Extractor (`FramedXofQuery`,
   `decodeSheetpan`, `framedXof_collision_of_log_collision`)**:
   Instantiates `StraightlineIvcReduction`'s query type `Q` and `decode` with length-prefixed
   framed XOF queries matching `dsig-sheetpan/src/transcript_tape.rs`, upgrading every RO-log
   collision returned by `extractIvcChain` to a constructive `FramedXofCollision` witness
   (`Dsig.Spine.encodeFramed_inj`) without assuming hash injectivity.
2. **The deployed step opening (`sheetpan_pow_binPcs_opening_sound`)**: the accounting at the step
   is `Dsig.Spine.SheetpanIvcBridge` (`sheetpan_meets`, `sheetpan_queries_116_minimal`,
   `sheetpan_pow_required_for_q116`); here the PoW + `binPcsVerifyAt` step verifier accepts a
   bundle whose decoded table fails a claim on at most a `2^-184` fraction of its coins. The bundle
   carries one list member: its `CWYZ26` hypothesis is the single-member restriction of the list
   form `Dsig.Spine.sheetpan_binPcs_pow_opening_sound`.
3. **`StepSound` from a step contract & end-to-end straight-line IVC extraction (`sheetpan_stepSound`,
   `sheetpan_ivc_knowledge_sound`, `sheetpan_ivc_unreachable_accept_bound`,
   `sheetpan_ivc_q_query_union_budget`)**:
   `SheetpanStepSystem.stepContract` is a field: "if every `BinPcs` claim of a logged step holds on
   its committed table, the decoded step table satisfies `StepSat`". Given a system, `StepSound`
   follows by a case split and plugs into `straightline_ivc_knowledge_sound` and
   `extractIvcChain_unreachable_accept_bound`, with the `Q`-query union factor and a
   `FramedXofCollision` witness accounted for. Nothing in this part says which step is proved.
4. **The receipt step (`ReceiptStepRel`, `receiptStepOk`, `receipt_hslab`, `receipt_stepContract`,
   `receiptStepSystem`, `receipt_ivc_knowledge_sound`)**:
   Fixes the step to a batch of `B` receipts and builds `stepContract` for it. A step is
   `ReceiptStepRel B prev next`: some `B` receipts, for some asset and anchor era, satisfy
   `ReceiptStepOk` from `prev` to `next` (strict nullifier ascent, one asset, the era bound, exact
   running conservation in the chain state's `net`, all eleven receipt fields bound into the
   digest). The word trace of a step is `slabTrace P wTable`, the words the lowering plan `P` reads
   off the committed bit table.
   * Derived, `receipt_hslab`: when the `BinPcs` claims of a step hold on its committed table,
     that trace satisfies `sheetpanReceiptBatchCircuit B`. This is `slabSpine_sound` of
     `Dsig.Compiler.SlabPiopSound` (the four coprocessor relations give `Sat`, from the wiring
     obligations of the interpreter), with `sheetpanReceiptBatchCircuit_wf`.
     `sheetpanReceiptBatchCircuit_sound` then gives `ReceiptStepOk`.
   * Assumed, `hP`: `P` is a lowering of the circuit (`SlabPlan.Lowers`). `SlabPlan` models the
     output of the Rust loader; no theorem relates it to the Rust code.
   * Assumed, `hsplit` (`ReceiptClaimsSplit`): the public statement of a step has fourteen words,
     and the claims of the four coprocessors of the lowered circuit are among the step's `BinPcs`
     claims.
   * Assumed, `hco` (`ReceiptCoprocessorsSound`): for each of the four coprocessors, its own
     claims holding on the committed table give its relation. This is the claim-to-relation
     soundness of the WordAnd, IntMul, SelfShout and Wiring sumchecks.
   * Assumed, `hlink`: the logged step table carries the trace's previous and next chain states,
     the pinned verification key and the statement's current state, and at height `k + 1` a
     previous root whose step proof is accepted. This is what the recursive verifier part of the
     step circuit enforces; that part is not Lean-emitted.
   Not covered: that the object step proof named by a receipt's `stepProofTag` verifies under its
   `vkDigest`. The receipt circuit only binds that commitment.
-/

namespace PanZk.Zkvm.SheetpanStepSound

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Dsig.Spine
open Dsig.ConcreteSecurity
open Dsig.BinField
open Dsig.Piop
open Dsig.Piop.Twist
open Dsig.Crypto.RingSwitchSubfield
open CommRingOps
open PanZk.Zkvm.StraightlineIvcReduction

/-! ## 1. Framed-XOF Queries, Concrete `decode`, and Constructive `FramedXofCollision` -/

/-- Concrete framed XOF query logged by a `dsig-sheetpan` prover: carries domain `label`,
serialized commitment `data`, and decoded committed step table `wit : StepWit S D`. -/
structure FramedXofQuery (S D : Type) where
  label : List Nat
  data : List Nat
  wit : StepWit S D
  deriving DecidableEq, Repr

/-- Concrete `decode` instantiating `StraightlineIvcReduction`: extracts the committed `StepWit`. -/
def decodeSheetpan {S D : Type} (q : FramedXofQuery S D) : StepWit S D := q.wit

/-- A query log is oracle-consistent with `Xof` if every logged `(q, d)` satisfies
`d = Xof (encodeFramed q.label q.data)` and `(label, data)` functionally determines `wit`. -/
def LogConsistentWithXof {S D : Type} (Xof : List Nat → D)
    (log : List (FramedXofQuery S D × D)) : Prop :=
  (∀ q d, (q, d) ∈ log → d = Xof (encodeFramed q.label q.data)) ∧
  (∀ q₁ q₂ d₁ d₂, (q₁, d₁) ∈ log → (q₂, d₂) ∈ log →
    q₁.label = q₂.label → q₁.data = q₂.data → q₁.wit = q₂.wit)

/-- **Constructive `FramedXofCollision` extractor**: any RO-log collision `(a, r), (b, r) ∈ log`
with `a ≠ b` produces an explicit `FramedXofCollision Xof` witness. -/
theorem framedXof_collision_of_log_collision {S D : Type}
    (Xof : List Nat → D) (log : List (FramedXofQuery S D × D))
    (hcons : LogConsistentWithXof Xof log)
    {a b : FramedXofQuery S D} {r : D}
    (hne : a ≠ b) (ha : (a, r) ∈ log) (hb : (b, r) ∈ log) :
    Nonempty (FramedXofCollision Xof) := by
  have hra : r = Xof (encodeFramed a.label a.data) := hcons.1 a r ha
  have hrb : r = Xof (encodeFramed b.label b.data) := hcons.1 b r hb
  have hpairNe : (a.label, a.data) ≠ (b.label, b.data) := by
    intro hpair
    have hl : a.label = b.label := (Prod.mk.inj hpair).1
    have hd : a.data = b.data := (Prod.mk.inj hpair).2
    have hw : a.wit = b.wit := hcons.2 a b r r ha hb hl hd
    cases a; cases b
    simp only at hl hd hw
    subst hl; subst hd; subst hw
    exact hne rfl
  exact ⟨⟨a.label, a.data, b.label, b.data, hpairNe, hra.symm.trans hrb⟩⟩

/-! ## 2. The deployed `dsig-sheetpan` step opening (`Dsig.Spine.sheetpanRow`: `bit_vars = 28, Q = 116, pow_bits = 20`) -/

section Parameters

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-- Deployed `dsig-sheetpan` pre-query PoW grinding bits (`STEP_POW_BITS = 20`). -/
def sheetpanPowBits : Nat := sheetpanRow.powBits

/-- Concrete `(PoW word × BinPcs verifier coins)` space for one `dsig-sheetpan` step. -/
abbrev BinPcsCoin := (BinExt320 × BinExt320) × (List (BinExt320 × BinExt320) × List Nat)
abbrev SheetpanCoin := Nat × BinPcsCoin

/-- Complete finite verifier coin space of `BinPcs` at the step's shape. A probability space for
the statements below, never evaluated (`noncomputable`: built from `BinExt320.elems`). -/
noncomputable def sheetpanBinPcsCoins : List BinPcsCoin :=
  let S := BinExt320.elems
  coinPairs (coinPairs S S)
    (coinPairs (Dsig.Piop.Twist.tuples (coinPairs S S) sheetpanShape.wordVars)
      (words sheetpanShape.numFibers sheetpanShape.queries))

/-- Complete joint `(PoW word × BinPcs coins)` space for `N · 2^20` uniform PoW words. -/
noncomputable def sheetpanStepCoins (N : Nat) : List SheetpanCoin :=
  coinPairs (List.range (N * 2 ^ sheetpanPowBits)) sheetpanBinPcsCoins

/-- Concrete `BinPcs` prover/opening bundle for one `dsig-sheetpan` step: the claims, the prover's
strategy, and the committed word's member `member` (its table and honest sum-check data). -/
structure SheetpanPcsBundle where
  claims : List (Claim BinExt320)
  laneEvals : Nat → Nat → BinExt320
  ringP : BinExt320 → BinExt320 → List (BinExt320 × BinExt320) →
    UniPoly BinExt320 × UniPoly BinExt320
  finalOf : BinExt320 → BinExt320 → List (BinExt320 × BinExt320) → List BinExt320
  finalEval : List BinExt320 → List BinExt320 → BinExt320
  wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320
  baseFoldAccepts : BinExt320 → BinExt320 → List (BinExt320 × BinExt320) → List BinExt320 →
    List Nat → Bool
  member : BinPcsMember

/-- The committed word table the step's claims are read on. -/
def SheetpanPcsBundle.wTable (b : SheetpanPcsBundle) : Nat → GF2_64 := b.member.wTable

/-- Well-formedness hypotheses of `Dsig.Spine.binPcs_opening_sound` for a `SheetpanPcsBundle`. The
`CWYZ26` hypothesis is taken at the one member `[b.member.trueFinal]`: the restriction of the
list-form opening (`Dsig.Spine.sheetpan_binPcs_pow_opening_sound`) to a committed word with a single
list member, which is what lets a step contract speak of one decoded table. -/
def SheetpanPcsBundle.WellFormed (b : SheetpanPcsBundle) (merkleCollision : Prop) : Prop :=
  b.claims.length ≤ 1024 ∧
  (∀ cl ∈ b.claims, cl.1.length = 6 + sheetpanShape.wordVars) ∧
  b.member.Honest sheetpanShape b.claims b.finalEval b.wEval ∧
  (∀ η α, CWYZ26_AffineBaseFoldSound sheetpanShape (b.baseFoldAccepts η α) [b.member.trueFinal]
    merkleCollision)

/-- Concrete `dsig-sheetpan` step verifier on coin `(powWord, (η, α, rs, qIdx))`:
checks BOTH the `20`-bit pre-query PoW gate (`powWord % 2^20 == 0`) AND `binPcsVerifyAt`. -/
def sheetpanVerifyWithPow (b : SheetpanPcsBundle) (coin : SheetpanCoin) : Bool :=
  (coin.1 % 2 ^ sheetpanPowBits == 0) &&
  binPcsVerifyAt sheetpanShape b.claims b.laneEvals b.ringP b.finalOf b.finalEval b.wEval
    b.baseFoldAccepts coin.2.1.1 coin.2.1.2 coin.2.2.1 coin.2.2.2

private theorem frac_ofDiv_le_twoNeg_mul (n d k : Nat) (hd : 0 < d)
    (h : Frac.ofDiv n d ≤ Frac.twoNeg k) : n * 2 ^ k ≤ d := by
  have hdiv : Frac.ofDiv n d = ⟨n, d, hd⟩ := by
    unfold Frac.ofDiv; split
    · rfl
    · next h' => exact absurd hd h'
  rw [hdiv, Frac.le_def] at h
  show n * 2 ^ k ≤ d
  have h' : n * 2 ^ k ≤ 1 * d := h
  rwa [Nat.one_mul] at h'

/-- **`dsig-sheetpan` PoW + `binPcsVerifyAt` soundness for one decoded table
(`sheetpan_pow_binPcs_opening_sound`)**: if some claim in `b.claims` is false on
`committedBitTable b.wTable` and `¬ merkleCollision`, then `sheetpanVerifyWithPow b` accepts on at
most a `2^-184` fraction of `sheetpanStepCoins N` (`0 < N`). `Dsig.Spine.sheetpan_binPcs_pow_opening_sound`
at the one-member list `[b.member]`. -/
theorem sheetpan_pow_binPcs_opening_sound
    (N : Nat) (hN : 0 < N) (b : SheetpanPcsBundle) (merkleCollision : Prop)
    (hwf : b.WellFormed merkleCollision)
    (hfalse : ∃ cl ∈ b.claims, ¬ cl.Holds (committedBitTable b.wTable))
    (hnocoll : ¬ merkleCollision) :
    ((sheetpanStepCoins N).filter (sheetpanVerifyWithPow b)).length * 2 ^ 184 ≤
      (sheetpanStepCoins N).length := by
  obtain ⟨hK, hclLen, hhon, hbf⟩ := hwf
  have h := Dsig.Spine.sheetpan_binPcs_pow_opening_sound N hN b.claims hK hclLen b.laneEvals b.ringP
    b.finalOf b.finalEval b.wEval b.baseFoldAccepts merkleCollision [b.member]
    (fun m hm => by rw [List.mem_singleton.mp hm]; exact hhon) hbf
    (fun m hm => by rw [List.mem_singleton.mp hm]; exact hfalse) hnocoll
  have hTotPos : 0 < (sheetpanStepCoins N).length := by
    unfold sheetpanStepCoins sheetpanBinPcsCoins
    dsimp only
    rw [length_coinPairs, List.length_range, length_coinPairs, length_coinPairs, length_coinPairs,
      length_tuples_eq, length_words, length_coinPairs, BinExt320.length_elems]
    have hQpos : 0 < 2 ^ 320 := Nat.two_pow_pos 320
    have hfib : 0 < sheetpanShape.numFibers ^ sheetpanShape.queries := Nat.pow_pos (Nat.two_pow_pos _)
    exact Nat.mul_pos (Nat.mul_pos hN (Nat.two_pow_pos _)) (Nat.mul_pos (Nat.mul_pos hQpos hQpos)
      (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hQpos hQpos)) hfib))
  exact frac_ofDiv_le_twoNeg_mul _ _ 184 hTotPos h

end Parameters

/-! ## 3. `StraightlineIvcReduction.StepSound` from a step contract & end-to-end IVC soundness -/

section StepSoundDischarge

set_option exponentiation.threshold 4096

variable {S D : Type} [DecidableEq S] [DecidableEq D]

/-- A `Sheetpan` IVC step verifier together with its step contract. The contract is supplied by
whoever builds the system; `receiptStepSystem` builds one for the receipt step. -/
structure SheetpanStepSystem (S D : Type) where
  stepOk : S → S → Bool
  pcsOf : D → S → S → Nat → D → SheetpanPcsBundle
  /-- Legacy all-log assumption. It forces an arbitrary singleton log to
  have the correct VK whenever all claims hold. New applications should
  use the fixed-log `ScopedSheetpan.Contract` instead.

  The step contract: if a logged framed query `(q, root)` has all its `BinPcs` claims true on
  its committed word table `wTable`, then its decoded step table `decodeSheetpan q` satisfies
  `StepSat`. -/
  stepContract :
    ∀ (log : List (FramedXofQuery S D × D)) (coin : SheetpanCoin) (vk : D) (g cur : S) (h : Nat) (root : D)
      (q : FramedXofQuery S D),
      (q, root) ∈ log →
      (∀ cl ∈ (pcsOf vk g cur h root).claims, cl.Holds (committedBitTable (pcsOf vk g cur h root).wTable)) →
      StepSat stepOk
        (fun v g0 c0 h0 r0 => sheetpanVerifyWithPow (pcsOf v g0 c0 h0 r0) coin = true)
        vk g cur h (decodeSheetpan q)

/-- Concrete `Accepts` predicate instantiating `StraightlineIvcReduction`:
acceptance of the real `dsig-sheetpan` PoW + `binPcsVerifyAt` step verifier at `coin`. -/
def sheetpanAccepts (sys : SheetpanStepSystem S D) (coin : SheetpanCoin)
    (vk : D) (g cur : S) (h : Nat) (root : D) : Prop :=
  sheetpanVerifyWithPow (sys.pcsOf vk g cur h root) coin = true

/-- Concrete `RbrBad` predicate instantiating `StraightlineIvcReduction`:
the concrete PoW + `binPcsVerifyAt` verifier accepted `(vk, g, cur, h, root)` on `coin`,
yet EITHER `root` was never queried in `log` OR some multilinear claim of the step proof
is false on the committed word table `wTable`! -/
def sheetpanRbrBad (sys : SheetpanStepSystem S D) (log : List (FramedXofQuery S D × D))
    (coin : SheetpanCoin) (vk : D) (g : S) (h : Nat) (cur : S) (root : D) : Prop :=
  sheetpanVerifyWithPow (sys.pcsOf vk g cur h root) coin = true ∧
    ((∀ q, (q, root) ∉ log) ∨
      ∃ cl ∈ (sys.pcsOf vk g cur h root).claims,
        ¬ cl.Holds (committedBitTable (sys.pcsOf vk g cur h root).wTable))

/-- **`StepSound` from the step contract (`sheetpan_stepSound`)**: `StepSound` for
`decodeSheetpan`, `sheetpanAccepts` and `sheetpanRbrBad`. `sheetpanRbrBad` is defined as "accepted,
and the root is unlogged or some claim is false", so this is a case split; the content is
`sys.stepContract`. -/
theorem sheetpan_stepSound (sys : SheetpanStepSystem S D)
    (log : List (FramedXofQuery S D × D)) (coin : SheetpanCoin) (vk : D) (g : S) :
    StepSound log decodeSheetpan sys.stepOk (sheetpanAccepts sys coin)
      (sheetpanRbrBad sys log coin vk g) vk g := by
  intro cur h root hacc
  by_cases hlog : ∃ q, (q, root) ∈ log
  · obtain ⟨q, hq⟩ := hlog
    by_cases hall : ∀ cl ∈ (sys.pcsOf vk g cur h root).claims,
        cl.Holds (committedBitTable (sys.pcsOf vk g cur h root).wTable)
    · exact Or.inl ⟨q, hq, sys.stepContract log coin vk g cur h root q hq hall⟩
    · refine Or.inr ⟨hacc, Or.inr ?_⟩
      exact Classical.not_forall.mp hall |>.imp fun cl hcl =>
        Classical.not_imp.mp hcl
  · refine Or.inr ⟨hacc, Or.inl ?_⟩
    intro q hq
    exact hlog ⟨q, hq⟩

/-- **Concrete Straight-Line IVC Knowledge Soundness (`sheetpan_ivc_knowledge_sound`)**:
Instantiates `StraightlineIvcReduction.straightline_ivc_knowledge_sound` with `decodeSheetpan`,
`sheetpanAccepts`, `sheetpanRbrBad`, and `sheetpan_stepSound`, and upgrades any RO-log collision
to a constructive `FramedXofCollision Xof` witness! -/
theorem sheetpan_ivc_knowledge_sound (sys : SheetpanStepSystem S D)
    (Xof : List Nat → D) (log : List (FramedXofQuery S D × D))
    (hcons : LogConsistentWithXof Xof log)
    (coin : SheetpanCoin) (vk : D) (g cur : S) (H : Nat) (root : D)
    (hacc : sheetpanAccepts sys coin vk g cur H root) :
    (∃ ss, (extractIvcChain log decodeSheetpan sys.stepOk vk g H cur root).1 = .chain ss ∧
      ValidChain sys.stepOk g cur H ss) ∨
    Nonempty (FramedXofCollision Xof) ∨
    ((∃ k c r, (extractIvcChain log decodeSheetpan sys.stepOk vk g H cur root).1 = .bad k c r) ∧
      ∃ k c r, k ≤ H ∧ sheetpanRbrBad sys log coin vk g k c r) := by
  rcases straightline_ivc_knowledge_sound log decodeSheetpan sys.stepOk
      (sheetpanAccepts sys coin) (sheetpanRbrBad sys log coin vk g) vk g
      (sheetpan_stepSound sys log coin vk g) H cur root hacc with
    hchain | ⟨a, b, r, _, hne, ha, hb⟩ | hbad
  · exact Or.inl hchain
  · exact Or.inr (Or.inl (framedXof_collision_of_log_collision Xof log hcons hne ha hb))
  · exact Or.inr (Or.inr hbad)

private theorem ivcCoinPairs_filter_snd_length {A B : Type} (la : List A) (lb : List B) (p : B → Bool) :
    ((ivcCoinPairs la lb).filter fun c => p c.2).length = la.length * (lb.filter p).length := by
  unfold ivcCoinPairs
  induction la with
  | nil => simp
  | cons a la ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    have e : (lb.filter ((fun c : A × B => p c.2) ∘ fun b => (a, b))) = lb.filter p :=
      List.filter_congr fun _ _ => rfl
    rw [e, List.length_cons, Nat.succ_mul]
    omega

private theorem filter_or_length_le {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter fun x => p x || q x).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

private theorem filter_any_range_le {α : Type} (L : List α) (f : Nat → α → Bool) (M B : Nat)
    (hf : ∀ j, j < M → (L.filter (f j)).length * B ≤ L.length) :
    (L.filter fun x => (List.range M).any (fun j => f j x)).length * B ≤ M * L.length := by
  induction M with
  | zero =>
    have hnil : L.filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
    simp [hnil]
  | succ M ih =>
    have hsplit : (L.filter fun x => (List.range (M + 1)).any (fun j => f j x)) =
        L.filter (fun x => (List.range M).any (fun j => f j x) || f M x) := by
      refine List.filter_congr fun x _ => ?_
      rw [List.range_succ, List.any_append]
      simp
    rw [hsplit]
    have hor := filter_or_length_le L (fun x => (List.range M).any (fun j => f j x)) (f M)
    have hmul := Nat.mul_le_mul_right B hor
    rw [Nat.add_mul] at hmul
    have hprev := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hcur := hf M (Nat.lt_succ_self M)
    have hsum := Nat.add_le_add hprev hcur
    have hrhs : M * L.length + L.length = (M + 1) * L.length := by
      rw [Nat.succ_mul]
    exact Nat.le_trans hmul (by rwa [hrhs] at hsum)

/-- **End-to-End Concrete Unreachable-State Acceptance Bound with Explicit `Q_ro`-Query Union Factor
(`sheetpan_ivc_unreachable_accept_bound`)**:
Over `AllCoins = ivcCoinPairs (StraightlineIvcReduction.tuples digests Q_ro) (sheetpanStepCoins N)`
(`Q_ro` uniform RO digest draws from `digests` paired with `N · 2^20` uniform PoW words and full
`BinPcs` verifier coins at `bit_vars = 28, Q = 116, pow_bits = 20`), if at each height `k < H + 1`
an adaptive prover may select among up to `Q_ro` well-formed candidate `SheetpanPcsBundle`s
`bundleAt k j` (`j < Q_ro`, under `¬ merkleCollision`) whenever a step is unqueried or has a false
claim, then an unreachable tip state `cur` is accepted on at most:
`(H + 1) · Q_ro · 2^-184 + Q_ro · (Q_ro - 1) / (2 · |digests|)` of `AllCoins`! -/
theorem sheetpan_ivc_unreachable_accept_bound
    (digests : List D) (hNodup : digests.Nodup) (Q_ro N : Nat) (hN : 0 < N)
    (sys : SheetpanStepSystem S D)
    (queriesOf : List D × SheetpanCoin → List (FramedXofQuery S D))
    (rootOf : List D × SheetpanCoin → D)
    (bundleAt : Nat → Nat → SheetpanPcsBundle)
    (merkleCollision : Prop) (hnocoll : ¬ merkleCollision)
    (vk : D) (g cur : S) (H : Nat)
    (hwfAt : ∀ k, k < H + 1 → ∀ j, j < Q_ro → (bundleAt k j).WellFormed merkleCollision)
    (hfalseAt : ∀ k, k < H + 1 → ∀ j, j < Q_ro →
      ∃ cl ∈ (bundleAt k j).claims, ¬ cl.Holds (committedBitTable (bundleAt k j).wTable))
    (hbadLink : ∀ ω k c r, k < H + 1 →
      sheetpanRbrBad sys (List.zip (queriesOf ω) ω.1) ω.2 vk g k c r →
      ∃ j, j < Q_ro ∧ sheetpanVerifyWithPow (bundleAt k j) ω.2 = true)
    (hunreach : ∀ ss, ¬ ValidChain sys.stepOk g cur H ss) :
    let AllCoins := ivcCoinPairs (StraightlineIvcReduction.tuples digests Q_ro) (sheetpanStepCoins N)
    (AllCoins.filter fun ω => sheetpanVerifyWithPow (sys.pcsOf vk g cur H (rootOf ω)) ω.2).length *
      (2 ^ 184 * (2 * digests.length)) ≤
      ((H + 1) * Q_ro * (2 * digests.length) + Q_ro * (Q_ro - 1) * 2 ^ 184) * AllCoins.length := by
  intro AllCoins
  let badAt : Nat → List D × SheetpanCoin → Bool := fun k ω =>
    if k < H + 1 then (List.range Q_ro).any (fun j => sheetpanVerifyWithPow (bundleAt k j) ω.2)
    else true
  have hstep : ∀ ω, StepSound (List.zip (queriesOf ω) ω.1) decodeSheetpan sys.stepOk
      (fun v g0 c0 h r => sheetpanVerifyWithPow (sys.pcsOf v g0 c0 h r) ω.2 = true)
      (fun k _ _ => badAt k ω = true) vk g := by
    intro ω cur' h' root' hacc
    rcases sheetpan_stepSound sys (List.zip (queriesOf ω) ω.1) ω.2 vk g cur' h' root' hacc with
      hsat | hbad
    · exact Or.inl hsat
    · refine Or.inr ?_
      dsimp only [badAt]
      by_cases hlt : h' < H + 1
      · simp only [hlt, ↓reduceIte]
        obtain ⟨j, hj, haccJ⟩ := hbadLink ω h' cur' root' hlt hbad
        exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, haccJ⟩
      · simp only [hlt, ↓reduceIte]
  have hbad : ∀ k, k < H + 1 →
      (AllCoins.filter (badAt k)).length * 2 ^ 184 ≤ Q_ro * AllCoins.length := by
    intro k hk
    have hfiltEq : AllCoins.filter (badAt k) =
        AllCoins.filter (fun ω => (List.range Q_ro).any (fun j => sheetpanVerifyWithPow (bundleAt k j) ω.2)) :=
      List.filter_congr fun ω _ => by simp [badAt, hk]
    rw [hfiltEq]
    dsimp only [AllCoins]
    rw [ivcCoinPairs_filter_snd_length _ _
      (fun c => (List.range Q_ro).any fun j => sheetpanVerifyWithPow (bundleAt k j) c),
      ivcCoinPairs_length]
    have hstepBound := filter_any_range_le (sheetpanStepCoins N)
      (fun j c => sheetpanVerifyWithPow (bundleAt k j) c) Q_ro (2 ^ 184)
      (fun j hj => sheetpan_pow_binPcs_opening_sound N hN (bundleAt k j) merkleCollision
        (hwfAt k hk j hj) (hfalseAt k hk j hj) hnocoll)
    have hmul := Nat.mul_le_mul_left (StraightlineIvcReduction.tuples digests Q_ro).length hstepBound
    have hlhs : (StraightlineIvcReduction.tuples digests Q_ro).length *
        ((sheetpanStepCoins N).filter fun c =>
          (List.range Q_ro).any fun j => sheetpanVerifyWithPow (bundleAt k j) c).length * 2 ^ 184 =
        (StraightlineIvcReduction.tuples digests Q_ro).length *
          (((sheetpanStepCoins N).filter fun c =>
            (List.range Q_ro).any fun j => sheetpanVerifyWithPow (bundleAt k j) c).length * 2 ^ 184) := by
      ac_rfl
    have hrhs : Q_ro * ((StraightlineIvcReduction.tuples digests Q_ro).length * (sheetpanStepCoins N).length) =
        (StraightlineIvcReduction.tuples digests Q_ro).length * (Q_ro * (sheetpanStepCoins N).length) := by
      ac_rfl
    rw [hlhs, hrhs]
    exact hmul
  exact extractIvcChain_unreachable_accept_bound digests hNodup Q_ro (sheetpanStepCoins N)
    decodeSheetpan sys.stepOk queriesOf
    (fun ω v g0 c0 h r => sheetpanVerifyWithPow (sys.pcsOf v g0 c0 h r) ω.2)
    badAt rootOf vk g cur H hunreach hstep Q_ro (2 ^ 184) hbad

/-- **Explicit `Q_ro`-query classical-128 union budget (`sheetpan_ivc_q_query_union_budget`)**:
For `Q_ro ≤ 2^64` RO queries and `H + 1` IVC steps over `384`-bit `TurboSHAKE256` digests, the
single-step classical ROM budget `Q_ro · rbr + 4 Q_ro^2 / 2^384 ≤ 2^-128` and the `(H + 1)`-height
RBR union budget `(H + 1) · Q_ro · rbr ≤ (H + 1) · 2^-128`, `rbr` the step's round-by-round error
(`Dsig.Spine.sheetpan_q_query_union_bound`). -/
theorem sheetpan_ivc_q_query_union_budget (H Q_ro : Nat) (hQ : Q_ro ≤ 2 ^ 64) :
    (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) * sheetpanRow.rbr +
      ⟨4 * Q_ro ^ 2, 2 ^ 384, Nat.two_pow_pos 384⟩ ≤ Frac.twoNeg 128 ∧
    (⟨(H + 1) * Q_ro, 1, Nat.one_pos⟩ : Frac) * sheetpanRow.rbr ≤
      (⟨H + 1, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg 128 :=
  sheetpan_q_query_union_bound H Q_ro hQ

end StepSoundDischarge

/-! ## 4. The receipt step: `stepOk` and `stepContract` from the Lean-emitted circuit -/

section ReceiptStep

open Dsig.Spine.SheetpanReceiptSlabEmit
open Dsig.Compiler.SlabPiopSound

variable {S D : Type} [DecidableEq S] [DecidableEq D]

/-- One IVC step over receipts: some batch of exactly `B` receipts, for some asset and anchor era,
satisfies `ReceiptStepOk` from `prev` to `next`. -/
def ReceiptStepRel (B : Nat) (prev next : ReceiptChainState) : Prop :=
  ∃ (asset anchorEra : BitVec 64) (rs : List BushelReceipt),
    rs.length = B ∧ ReceiptStepOk asset anchorEra prev next rs

open Classical in
/-- `ReceiptStepRel` as the Boolean `stepOk` of the IVC reduction. -/
noncomputable def receiptStepOk (B : Nat) (prev next : ReceiptChainState) : Bool :=
  decide (ReceiptStepRel B prev next)

open Classical in
theorem receiptStepOk_iff (B : Nat) (prev next : ReceiptChainState) :
    receiptStepOk B prev next = true ↔ ReceiptStepRel B prev next := by
  unfold receiptStepOk
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Everything `StepSat` asks of a step table except the transition itself: the pinned key, the
current state, and either the genesis start or an accepted previous step. -/
def StepLinkage (Accepts : D → S → S → Nat → D → Prop) (vk : D) (g cur : S)
    (wit : StepWit S D) : Nat → Prop
  | 0 => wit.vk = vk ∧ wit.next = cur ∧ wit.prev = g ∧ wit.prevRoot = none
  | k + 1 => wit.vk = vk ∧ wit.next = cur ∧ ∃ r, wit.prevRoot = some r ∧ Accepts vk g wit.prev k r

theorem stepSat_of_linkage (stepOk : S → S → Bool) (Accepts : D → S → S → Nat → D → Prop)
    (vk : D) (g cur : S) (wit : StepWit S D) :
    ∀ h, StepLinkage Accepts vk g cur wit h → stepOk wit.prev wit.next = true →
      StepSat stepOk Accepts vk g cur h wit
  | 0, hl, hok => by
    obtain ⟨a, b, c, d⟩ := hl
    exact ⟨a, b, hok, c, d⟩
  | k + 1, hl, hok => by
    obtain ⟨a, b, c⟩ := hl
    exact ⟨a, b, hok, c⟩

/-- The public words of a step and the claim lists of the four coprocessors of its lowered
circuit. -/
structure SlabStepClaims where
  pubIo : List (BitVec 64)
  wordClaims : List (Claim BinExt320)
  mulClaims : List (Claim BinExt320)
  shoutClaims : List (Claim BinExt320)
  wiringClaims : List (Claim BinExt320)

/-- The four coprocessors of the lowered receipt circuit on the committed table of `b`. -/
def receiptCoprocessors (B : Nat) (P : SlabPlan) (b : SheetpanPcsBundle) (sc : SlabStepClaims) :
    List (Coprocessor BinExt320) :=
  slabCoprocessors (sheetpanReceiptBatchCircuit B) P sc.pubIo b.wTable sc.wordClaims sc.mulClaims
    sc.shoutClaims sc.wiringClaims

/-- `hsplit`: the statement of a step has twenty-six words (400-bit `Digest50` nullifiers), and
every claim of the four coprocessors is one of the step's `BinPcs` claims. -/
def ReceiptClaimsSplit (B : Nat) (P : SlabPlan)
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims) : Prop :=
  ∀ (vk : D) (g cur : ReceiptChainState) (h : Nat) (root : D),
    (claimsOf vk g cur h root).pubIo.length = 26 ∧
      ∀ cl ∈ allClaims (receiptCoprocessors B P (pcsOf vk g cur h root) (claimsOf vk g cur h root)),
        cl ∈ (pcsOf vk g cur h root).claims

/-- `hco`: for each of the four coprocessors of a step, its own claims being true of the
committed table give its relation. -/
def ReceiptCoprocessorsSound (B : Nat) (P : SlabPlan)
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims) : Prop :=
  ∀ (vk : D) (g cur : ReceiptChainState) (h : Nat) (root : D),
    ∀ co ∈ receiptCoprocessors B P (pcsOf vk g cur h root) (claimsOf vk g cur h root),
      (∀ cl ∈ co.claims, cl.Holds (committedBitTable (pcsOf vk g cur h root).wTable)) →
        co.relation

/-- `hlink`: the logged step table carries the chain states of the committed trace and the
recursive linkage. -/
def ReceiptStepLinked (B : Nat) (P : SlabPlan)
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle) : Prop :=
  ∀ (log : List (FramedXofQuery ReceiptChainState D × D)) (coin : SheetpanCoin)
    (vk : D) (g cur : ReceiptChainState) (h : Nat) (root : D)
    (q : FramedXofQuery ReceiptChainState D),
    (q, root) ∈ log →
    (∀ cl ∈ (pcsOf vk g cur h root).claims,
      cl.Holds (committedBitTable (pcsOf vk g cur h root).wTable)) →
    (decodeSheetpan q).prev = receiptStateAt (slabTrace P (pcsOf vk g cur h root).wTable) 0 ∧
      (decodeSheetpan q).next = receiptStateAt (slabTrace P (pcsOf vk g cur h root).wTable) B ∧
      StepLinkage (fun v g0 c0 h0 r0 => sheetpanVerifyWithPow (pcsOf v g0 c0 h0 r0) coin = true)
        vk g cur (decodeSheetpan q) h

/-- **Claims on the committed table give a satisfying trace of the receipt circuit.** From the
soundness of the lowering (`slabSpine_sound`) and the well-formedness of the circuit. -/
theorem receipt_hslab (B : Nat) (P : SlabPlan) (hP : P.Lowers (sheetpanReceiptBatchCircuit B))
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims)
    (hsplit : ReceiptClaimsSplit B P pcsOf claimsOf)
    (hco : ReceiptCoprocessorsSound B P pcsOf claimsOf)
    (vk : D) (g cur : ReceiptChainState) (h : Nat) (root : D)
    (hall : ∀ cl ∈ (pcsOf vk g cur h root).claims,
      cl.Holds (committedBitTable (pcsOf vk g cur h root).wTable)) :
    (sheetpanReceiptBatchCircuit B).Sat (claimsOf vk g cur h root).pubIo
      (slabTrace P (pcsOf vk g cur h root).wTable) :=
  slabSpine_sound (sheetpanReceiptBatchCircuit B) (sheetpanReceiptBatchCircuit_wf B) P hP
    (claimsOf vk g cur h root).pubIo (hsplit vk g cur h root).1 (pcsOf vk g cur h root).wTable
    (claimsOf vk g cur h root).wordClaims (claimsOf vk g cur h root).mulClaims
    (claimsOf vk g cur h root).shoutClaims (claimsOf vk g cur h root).wiringClaims
    (hco vk g cur h root) (fun cl hcl => hall cl ((hsplit vk g cur h root).2 cl hcl))

/-- **The step contract of the receipt step.** The transition `receiptStepOk B` of the decoded
step table is proved from satisfaction of `sheetpanReceiptBatchCircuit B`, which `receipt_hslab`
derives from the coprocessor contracts. `hP`, `hsplit`, `hco` and `hlink` are hypotheses. -/
theorem receipt_stepContract (B : Nat) (P : SlabPlan)
    (hP : P.Lowers (sheetpanReceiptBatchCircuit B))
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims)
    (hsplit : ReceiptClaimsSplit B P pcsOf claimsOf)
    (hco : ReceiptCoprocessorsSound B P pcsOf claimsOf)
    (hlink : ReceiptStepLinked B P pcsOf) :
    ∀ (log : List (FramedXofQuery ReceiptChainState D × D)) (coin : SheetpanCoin) (vk : D)
      (g cur : ReceiptChainState) (h : Nat) (root : D) (q : FramedXofQuery ReceiptChainState D),
      (q, root) ∈ log →
      (∀ cl ∈ (pcsOf vk g cur h root).claims,
        cl.Holds (committedBitTable (pcsOf vk g cur h root).wTable)) →
      StepSat (receiptStepOk B)
        (fun v g0 c0 h0 r0 => sheetpanVerifyWithPow (pcsOf v g0 c0 h0 r0) coin = true)
        vk g cur h (decodeSheetpan q) := by
  intro log coin vk g cur h root q hq hall
  have hsat := receipt_hslab B P hP pcsOf claimsOf hsplit hco vk g cur h root hall
  obtain ⟨_, hlen, hstep⟩ := sheetpanReceiptBatchCircuit_sound B _ _ hsat
  obtain ⟨hprev, hnext, hl⟩ := hlink log coin vk g cur h root q hq hall
  have hok : receiptStepOk B (decodeSheetpan q).prev (decodeSheetpan q).next = true := by
    rw [receiptStepOk_iff, hprev, hnext]
    exact ⟨_, _, _, hlen, hstep⟩
  exact stepSat_of_linkage (receiptStepOk B) _ vk g cur (decodeSheetpan q) h hl hok

/-- The receipt step as a `SheetpanStepSystem`: `stepOk` is the receipt transition and
`stepContract` is `receipt_stepContract`. -/
noncomputable def receiptStepSystem (B : Nat) (P : SlabPlan)
    (hP : P.Lowers (sheetpanReceiptBatchCircuit B))
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims)
    (hsplit : ReceiptClaimsSplit B P pcsOf claimsOf)
    (hco : ReceiptCoprocessorsSound B P pcsOf claimsOf)
    (hlink : ReceiptStepLinked B P pcsOf) :
    SheetpanStepSystem ReceiptChainState D where
  stepOk := receiptStepOk B
  pcsOf := pcsOf
  stepContract := receipt_stepContract B P hP pcsOf claimsOf hsplit hco hlink

/-- **Straight-line IVC knowledge soundness of the receipt step.** An accepted tip yields a chain
of chain states in which every adjacent pair is a `ReceiptStepRel B` step from genesis to the tip,
or an explicit framed-XOF collision, or a round-by-round bad event. -/
theorem receipt_ivc_knowledge_sound (B : Nat)
    (sys : SheetpanStepSystem ReceiptChainState D) (hsys : sys.stepOk = receiptStepOk B)
    (Xof : List Nat → D) (log : List (FramedXofQuery ReceiptChainState D × D))
    (hcons : LogConsistentWithXof Xof log)
    (coin : SheetpanCoin) (vk : D) (g cur : ReceiptChainState) (H : Nat) (root : D)
    (hacc : sheetpanAccepts sys coin vk g cur H root) :
    (∃ ss, ValidChain (receiptStepOk B) g cur H ss) ∨
    Nonempty (FramedXofCollision Xof) ∨
    ∃ k c r, k ≤ H ∧ sheetpanRbrBad sys log coin vk g k c r := by
  rcases sheetpan_ivc_knowledge_sound sys Xof log hcons coin vk g cur H root hacc with
    ⟨ss, _, hv⟩ | hcoll | ⟨_, hbad⟩
  · rw [hsys] at hv
    exact Or.inl ⟨ss, hv⟩
  · exact Or.inr (Or.inl hcoll)
  · exact Or.inr (Or.inr hbad)

end ReceiptStep

section AxiomAudit

#assert_std_axioms encodeFramed_inj

#assert_std_axioms framedXof_collision_of_log_collision

#assert_std_axioms sheetpan_pow_binPcs_opening_sound

#assert_std_axioms sheetpan_stepSound

#assert_std_axioms sheetpan_ivc_knowledge_sound

#assert_std_axioms sheetpan_ivc_unreachable_accept_bound

#assert_std_axioms sheetpan_ivc_q_query_union_budget

#assert_std_axioms receipt_hslab

#assert_std_axioms receipt_stepContract

#assert_std_axioms receipt_ivc_knowledge_sound

end AxiomAudit

end PanZk.Zkvm.SheetpanStepSound
