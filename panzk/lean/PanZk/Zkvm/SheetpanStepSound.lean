import Dsig.Spine.SheetpanIvcBridge
import Dsig.Spine.SheetpanReceiptSlabEmit
import Dsig.Compiler.SlabPiopSound
import PanZk.Zkvm.StraightlineIvcReduction
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SheetpanStepSound` — the `dsig-sheetpan` step: framed queries, opening, receipt relation

The pieces of one `dsig-sheetpan` step that the fixed-log extraction in `PanZk.Zkvm.ScopedSheetpan`
is stated over. Extraction itself (`StepSound`, knowledge soundness, the acceptance bound) lives
there.

1. **Framed-XOF queries and the collision extractor (`FramedXofQuery`, `decodeSheetpan`,
   `LogConsistentWithXof`, `framedXof_collision_of_log_collision`)**: the query type `Q` and
   `decode` of `PanZk.Zkvm.StraightlineIvcReduction`, as length-prefixed framed XOF queries
   matching `dsig-sheetpan/src/transcript_tape.rs`. Every RO-log collision returned by
   `extractIvcChain` becomes a constructive `FramedXofCollision` (`Dsig.Spine.encodeFramed_inj`),
   with no hash-injectivity assumption.
2. **The step opening (`SheetpanPcsBundle`, `sheetpanVerifyWithPow`,
   `sheetpan_pow_binPcs_opening_sound`)** at `Dsig.Spine.sheetpanRow` (`bit_vars = 28,
   log_inv_rate = 3, folds [6, 4], final_vars = 12, Q = 116, pow_bits = 20`): the PoW +
   `binPcsVerifyAt` step verifier accepts a bundle whose decoded table fails a claim on at most a
   `2^-184` fraction of its coins. The accounting is `Dsig.Spine.SheetpanIvcBridge`
   (`sheetpan_meets`, `sheetpan_q_query_union_bound`). The bundle carries one list member: its
   `CWYZ26` hypothesis is the single-member restriction of the list form
   `Dsig.Spine.sheetpan_binPcs_pow_opening_sound`.
3. **The receipt step (`ReceiptStepRel`, `receiptStepOk`, `StepLinkage`, `stepSat_of_linkage`,
   `receipt_hslab`)**: a step is `ReceiptStepRel B prev next`: some `B` receipts, for some asset
   and anchor era, satisfy `ReceiptStepOk` from `prev` to `next` (strict nullifier ascent, one
   asset, the era bound, exact running conservation in the chain state's `net`, all eleven
   receipt fields bound into the digest). The word trace of a step is `slabTrace P wTable`, the
   words the lowering plan `P` reads off the committed bit table. `receipt_hslab` derives that,
   when the step's `BinPcs` claims hold, this trace satisfies `sheetpanReceiptBatchCircuit B`
   (`slabSpine_sound` with `sheetpanReceiptBatchCircuit_wf`), from three hypotheses the caller
   supplies: `hP : P.Lowers` (`SlabPlan` is a hand model of the Rust loader's output),
   `ReceiptClaimsSplit` and `ReceiptCoprocessorsSound` (their docstrings say why neither is
   proved here). `ScopedSheetpan.receipt_contract` adds the recursion linkage and gives the
   fixed-log contract. Not covered: that the object step proof named by a receipt's
   `stepProofTag` verifies under its `vkDigest`; the receipt circuit only binds that commitment.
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

/-- The framed inputs a log queried. -/
def loggedInputs {S D : Type} (log : List (FramedXofQuery S D × D)) : List (List Nat × List Nat) :=
  log.map fun e => (e.1.label, e.1.data)

/-- **Constructive `FramedXofCollision` extractor**: any RO-log collision `(a, r), (b, r) ∈ log`
with `a ≠ b` is a `FramedXofCollision` among the log's inputs. -/
theorem framedXof_collision_of_log_collision {S D : Type}
    (Xof : List Nat → D) (log : List (FramedXofQuery S D × D))
    (hcons : LogConsistentWithXof Xof log)
    {a b : FramedXofQuery S D} {r : D}
    (hne : a ≠ b) (ha : (a, r) ∈ log) (hb : (b, r) ∈ log) :
    Nonempty (FramedXofCollision Xof (loggedInputs log)) := by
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
  exact ⟨⟨a.label, a.data, b.label, b.data, List.mem_map.mpr ⟨_, ha, rfl⟩, List.mem_map.mpr ⟨_, hb, rfl⟩, hpairNe, hra.symm.trans hrb⟩⟩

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
  member : BinPcsMember bin320

/-- The committed word table the step's claims are read on. -/
def SheetpanPcsBundle.wTable (b : SheetpanPcsBundle) : Nat → GF2_64 := b.member.wTable

/-- Well-formedness hypotheses of `Dsig.Spine.binPcs_opening_sound` for a `SheetpanPcsBundle`. The
`CWYZ26` hypothesis is taken at the one member `[b.member.trueFinal]`: the restriction of the
list-form opening (`Dsig.Spine.sheetpan_binPcs_pow_opening_sound`) to a committed word with a single
list member, which is what lets a step contract speak of one decoded table. -/
def SheetpanPcsBundle.WellFormed (b : SheetpanPcsBundle) (merkleCollision : Prop) : Prop :=
  b.claims.length ≤ 1024 ∧
  (∀ cl ∈ b.claims, cl.1.length = 6 + sheetpanShape.wordVars) ∧
  b.member.Honest sheetpanShape b.claims none b.finalEval b.wEval ∧
  (∀ η α, CWYZ26_AffineBaseFoldSound bin320 sheetpanShape (b.baseFoldAccepts η α)
    [b.member.trueFinal] merkleCollision)

/-- Concrete `dsig-sheetpan` step verifier on coin `(powWord, (η, α, rs, qIdx))`:
checks BOTH the `20`-bit pre-query PoW gate (`powWord % 2^20 == 0`) AND `binPcsVerifyAt`. -/
def sheetpanVerifyWithPow (b : SheetpanPcsBundle) (coin : SheetpanCoin) : Bool :=
  (coin.1 % 2 ^ sheetpanPowBits == 0) &&
  binPcsVerifyAt bin320 sheetpanShape b.claims none b.laneEvals b.ringP b.finalOf b.finalEval
    b.wEval b.baseFoldAccepts coin.2.1.1 coin.2.1.2 coin.2.2.1 coin.2.2.2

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
at the one-member list `[b.member]`.

Hypotheses: `hwf` is the caller's: `b.member.Honest` describes the member's true sum-check data,
which exists for every committed word, and the `CWYZ26` part is the affine-combiner proximity
statement (`Dsig.Spine.CWYZ26_AffineBaseFoldSound`), taken as an assumption of the main tree (the
paper's Theorem 4.10 is kernel-checked separately in `dsig-v2/lean-proximity`, not yet bridged to
this predicate). `hfalse` is the case being bounded. `hnocoll` excludes the Merkle collision event
the caller names. -/
theorem sheetpan_pow_binPcs_opening_sound
    (N : Nat) (hN : 0 < N) (b : SheetpanPcsBundle) (merkleCollision : Prop)
    (hwf : b.WellFormed merkleCollision)
    (hfalse : ∃ cl ∈ b.claims, ¬ cl.Holds (committedBitTable b.wTable))
    (hnocoll : ¬ merkleCollision) :
    ((sheetpanStepCoins N).filter (sheetpanVerifyWithPow b)).length * 2 ^ 184 ≤
      (sheetpanStepCoins N).length := by
  obtain ⟨hK, hclLen, hhon, hbf⟩ := hwf
  have h := Dsig.Spine.sheetpan_binPcs_pow_opening_sound bin320 (by decide) N hN b.claims none hK hclLen
    b.laneEvals b.ringP b.finalOf b.finalEval b.wEval b.baseFoldAccepts merkleCollision [b.member]
    (fun m hm => by rw [List.mem_singleton.mp hm]; exact hhon) hbf
    (fun m hm => by rw [List.mem_singleton.mp hm]; exact Or.inl hfalse) hnocoll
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

/-! ## 3. The receipt step: its relation and the hypotheses that give it from the claims -/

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
every claim of the four coprocessors is one of the step's `BinPcs` claims.

Discharged by: the caller, for its `pcsOf` and `claimsOf`. It is a fact about how the step
verifier assembles its one `BinPcs` opening from the coprocessors' claims. That assembly is Rust
(`dsig-sheetpan`'s receipt step); no Lean definition of it exists, so `pcsOf` and `claimsOf` stay
parameters and this cannot be proved here. -/
def ReceiptClaimsSplit (B : Nat) (P : SlabPlan)
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims) : Prop :=
  ∀ (vk : D) (g cur : ReceiptChainState) (h : Nat) (root : D),
    (claimsOf vk g cur h root).pubIo.length = 26 ∧
      ∀ cl ∈ allClaims (receiptCoprocessors B P (pcsOf vk g cur h root) (claimsOf vk g cur h root)),
        cl ∈ (pcsOf vk g cur h root).claims

/-- `hco`: for each of the four coprocessors of a step, its own claims being true of the
committed table give its relation.

Discharged by: the caller, per execution. A coprocessor's claims are the evaluation claims its
sum-check verifier (WordAnd, IntMul, SelfShout, Wiring) reduces to at random points, so their
truth gives the relation only outside that sum-check's bad event: proved, this is a bound over
the verifier's coins (the shape of `Dsig.Compiler.SlabPiopSound.slab_unsat_opening_bound`), not
an implication at every coin. The per-coprocessor sum-check soundness lemmas are not assembled
into `Coprocessor` relations anywhere in the Lean, so this stays a hypothesis. -/
def ReceiptCoprocessorsSound (B : Nat) (P : SlabPlan)
    (pcsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SheetpanPcsBundle)
    (claimsOf : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims) : Prop :=
  ∀ (vk : D) (g cur : ReceiptChainState) (h : Nat) (root : D),
    ∀ co ∈ receiptCoprocessors B P (pcsOf vk g cur h root) (claimsOf vk g cur h root),
      (∀ cl ∈ co.claims, cl.Holds (committedBitTable (pcsOf vk g cur h root).wTable)) →
        co.relation

/-- **Claims on the committed table give a satisfying trace of the receipt circuit.** From the
soundness of the lowering (`slabSpine_sound`) and the well-formedness of the circuit.

Hypotheses: `hP` (`SlabPlan.Lowers`): `SlabPlan` is a hand model of the Rust `SLBC` loader's
output, so the caller supplies it; `hsplit` and `hco`: see `ReceiptClaimsSplit` and
`ReceiptCoprocessorsSound`; `hall`: the step's `BinPcs` claims hold, which is the non-bad branch
of `ScopedSheetpan.Bad`. -/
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

end ReceiptStep

section AxiomAudit

#assert_std_axioms encodeFramed_inj

#assert_std_axioms framedXof_collision_of_log_collision

#assert_std_axioms sheetpan_pow_binPcs_opening_sound

#assert_std_axioms receiptStepOk_iff

#assert_std_axioms stepSat_of_linkage

#assert_std_axioms receipt_hslab

end AxiomAudit

end PanZk.Zkvm.SheetpanStepSound
