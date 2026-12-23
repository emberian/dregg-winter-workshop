import PanZk.Zkvm.SheetpanStepSound

/-!
# Sheetpan extraction in one fixed query log

`StraightlineIvcReduction.StepSound`, straight-line knowledge soundness and the acceptance bound
for the `dsig-sheetpan` step, over the framed queries, opening and receipt relation of
`PanZk.Zkvm.SheetpanStepSound`.

The step obligation is `Contract`: for one query log, one registered key, one genesis and one
choice of verifier coins, every accepted, logged statement whose claims hold has a matching logged
query whose decoded witness links to its parent and makes the transition. An earlier interface
stated this obligation for every log at once; a singleton log could then pair the root with a
witness under another key, so no bundle whose claims all hold could meet it, and the theorems over
it were vacuous for the real step. They were removed in favour of this one.

* `local_step`: `Contract` gives `StepSound` (a case split).
* `knowledge_sound`: an accepted tip has a valid chain, or a framed-XOF collision, or a bad step.
* `unreachable_accept_bound`: the fraction of coins on which an unreachable tip is accepted.
* `receipt_contract`: `Contract` for the receipt step from `ReceiptLowering`.

The collision and bad-step branches are bounded only in `unreachable_accept_bound`, under the
hypotheses its docstring names.
-/

namespace PanZk.Zkvm.ScopedSheetpan

open PanZk.Zkvm.StraightlineIvcReduction
open PanZk.Zkvm.SheetpanStepSound
open Dsig.Spine

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {S D : Type} [DecidableEq S] [DecidableEq D]

/-- Every `BinPcs` claim of a bundle holds on its committed table. -/
def Holds (b : SheetpanPcsBundle) : Prop :=
  ∀ cl ∈ b.claims, cl.Holds (committedBitTable b.wTable)

/-- The bundle the step verifier checks for a statement `(vk, g, cur, h, root)`. -/
abbrev Pcs (S D : Type) := D → S → S → Nat → D → SheetpanPcsBundle
/-- A random-oracle query log: framed queries and the digests they returned. -/
abbrev Log (S D : Type) := List (FramedXofQuery S D × D)

/-- The PoW-gated step verifier accepts the statement's bundle at `coin`. -/
def Accepts (pcs : Pcs S D) (coin : SheetpanCoin)
    (vk : D) (g cur : S) (h : Nat) (root : D) : Prop :=
  sheetpanVerifyWithPow (pcs vk g cur h root) coin = true

/-- The step's bad event: accepted, and either the root is not in the log or some claim of its
bundle is false. -/
def Bad (pcs : Pcs S D) (log : Log S D) (coin : SheetpanCoin) (vk : D) (g : S)
    (h : Nat) (cur : S) (root : D) : Prop :=
  Accepts pcs coin vk g cur h root ∧
    ((∀ q, (q, root) ∉ log) ∨ ¬ Holds (pcs vk g cur h root))

/-- A fixed-log contract. The decoded witness, its predecessor and the
transition all refer to the same query. The parent must be accepted at
the previous height under the same key and genesis.

Produced by `receipt_contract` for the receipt step, from `ReceiptLowering`. -/
def Contract (pcs : Pcs S D) (log : Log S D) (coin : SheetpanCoin)
    (vk : D) (g : S) (step : S → S → Bool) : Prop :=
  ∀ cur h root, Accepts pcs coin vk g cur h root →
    (∃ q, (q, root) ∈ log) → Holds (pcs vk g cur h root) →
    ∃ q, (q, root) ∈ log ∧
      StepLinkage (Accepts pcs coin) vk g cur (decodeSheetpan q) h ∧
      step (decodeSheetpan q).prev (decodeSheetpan q).next = true

section Extraction

variable {pcs : Pcs S D} {log : Log S D} {coin : SheetpanCoin}
    {vk : D} {g : S} {step : S → S → Bool}

/-- `StepSound` for the step from its fixed-log contract: an accepted step either has a logged
query whose decoded witness satisfies `StepSat`, or is `Bad`. `link` is the caller's (for
receipts, `receipt_contract`). -/
theorem local_step (link : Contract pcs log coin vk g step) :
    StepSound log decodeSheetpan step (Accepts pcs coin) (Bad pcs log coin vk g) vk g := by
  intro cur h root ok
  by_cases logged : ∃ q, (q, root) ∈ log
  · by_cases holds : Holds (pcs vk g cur h root)
    · obtain ⟨q, hq, hl, hok⟩ := link cur h root ok logged holds
      exact Or.inl ⟨q, hq, stepSat_of_linkage step _ vk g cur (decodeSheetpan q) h hl hok⟩
    · exact Or.inr ⟨ok, Or.inr holds⟩
  · exact Or.inr ⟨ok, Or.inl fun q hq => logged ⟨q, hq⟩⟩

/-- **Straight-line knowledge soundness in one log.** An accepted tip at height `h` gives a chain
of `step` transitions from `g` to `cur` read off the log by `extractIvcChain`, or a framed-XOF
collision between two of the log's queries, or a `Bad` step at some height `≤ h`.

Hypotheses: `consistent` (`LogConsistentWithXof`) holds for the log of any prover that queries
the oracle `Xof`; `link` (`Contract`) is the caller's, for receipts from `receipt_contract`;
`ok` is the accepted tip. -/
theorem knowledge_sound (Xof : List Nat → D)
    (consistent : LogConsistentWithXof Xof log)
    (link : Contract pcs log coin vk g step)
    {cur : S} {h : Nat} {root : D} (ok : Accepts pcs coin vk g cur h root) :
    (∃ ss, (extractIvcChain log decodeSheetpan step vk g h cur root).1 = .chain ss ∧
      ValidChain step g cur h ss) ∨
    Nonempty (FramedXofCollision Xof (loggedInputs log)) ∨
    ∃ k c r, k ≤ h ∧ Bad pcs log coin vk g k c r := by
  rcases straightline_ivc_knowledge_sound log decodeSheetpan step
      (Accepts pcs coin) (Bad pcs log coin vk g) vk g (local_step link) h cur root ok with
    chain | ⟨q, q', digest, _, ne, a, b⟩ | ⟨_, bad⟩
  · exact Or.inl chain
  · exact Or.inr (Or.inl (framedXof_collision_of_log_collision Xof log consistent ne a b))
  · exact Or.inr (Or.inr bad)

end Extraction

section Bound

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

/-- **Acceptance bound for an unreachable tip.** Over
`AllCoins = ivcCoinPairs (tuples digests Q_ro) (sheetpanStepCoins N)` (`Q_ro` uniform oracle digests
from `digests`, paired with `N · 2^20` PoW words and the full `BinPcs` verifier coins), a tip `cur`
that no `step` chain of height `H` reaches from `g` is accepted on at most
`(H + 1) · Q_ro · 2^-184 + Q_ro · (Q_ro - 1) / (2 · |digests|)` of `AllCoins`.

Hypotheses and who discharges them:
* `link`: the fixed-log contract at every coin, the caller's (for receipts, `receipt_contract`
  applied to a `ReceiptLowering` at each coin).
* `hwfAt`, `hfalseAt`: the candidate bundles `bundleAt k j` are well formed (see
  `sheetpan_pow_binPcs_opening_sound`) and each has a false claim; the caller chooses them.
* `hbadLink`: the caller's model of the prover. Every `Bad` step at height `k ≤ H` (unlogged root
  or a false claim) is accepted at that coin by one of `Q_ro` candidate bundles fixed per height.
  This is where the oracle-query budget enters; nothing in the tree derives it from a prover's
  query count.
* `hnocoll`: no Merkle collision; `hunreach`: the case being bounded. -/
theorem unreachable_accept_bound
    (digests : List D) (hNodup : digests.Nodup) (Q_ro N : Nat) (hN : 0 < N)
    (pcs : Pcs S D) (step : S → S → Bool)
    (queriesOf : List D × SheetpanCoin → List (FramedXofQuery S D))
    (rootOf : List D × SheetpanCoin → D)
    (bundleAt : Nat → Nat → SheetpanPcsBundle)
    (merkleCollision : Prop) (hnocoll : ¬ merkleCollision)
    (vk : D) (g cur : S) (H : Nat)
    (link : ∀ ω, Contract pcs (List.zip (queriesOf ω) ω.1) ω.2 vk g step)
    (hwfAt : ∀ k, k < H + 1 → ∀ j, j < Q_ro → (bundleAt k j).WellFormed merkleCollision)
    (hfalseAt : ∀ k, k < H + 1 → ∀ j, j < Q_ro →
      ∃ cl ∈ (bundleAt k j).claims, ¬ cl.Holds (committedBitTable (bundleAt k j).wTable))
    (hbadLink : ∀ ω k c r, k < H + 1 →
      Bad pcs (List.zip (queriesOf ω) ω.1) ω.2 vk g k c r →
      ∃ j, j < Q_ro ∧ sheetpanVerifyWithPow (bundleAt k j) ω.2 = true)
    (hunreach : ∀ ss, ¬ ValidChain step g cur H ss) :
    let AllCoins := ivcCoinPairs (StraightlineIvcReduction.tuples digests Q_ro) (sheetpanStepCoins N)
    (AllCoins.filter fun ω => sheetpanVerifyWithPow (pcs vk g cur H (rootOf ω)) ω.2).length *
      (2 ^ 184 * (2 * digests.length)) ≤
      ((H + 1) * Q_ro * (2 * digests.length) + Q_ro * (Q_ro - 1) * 2 ^ 184) * AllCoins.length := by
  intro AllCoins
  let badAt : Nat → List D × SheetpanCoin → Bool := fun k ω =>
    if k < H + 1 then (List.range Q_ro).any (fun j => sheetpanVerifyWithPow (bundleAt k j) ω.2)
    else true
  have hstep : ∀ ω, StepSound (List.zip (queriesOf ω) ω.1) decodeSheetpan step
      (fun v g0 c0 h r => sheetpanVerifyWithPow (pcs v g0 c0 h r) ω.2 = true)
      (fun k _ _ => badAt k ω = true) vk g := by
    intro ω cur' h' root' hacc
    rcases local_step (link ω) cur' h' root' hacc with hsat | hbad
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
    decodeSheetpan step queriesOf
    (fun ω v g0 c0 h r => sheetpanVerifyWithPow (pcs v g0 c0 h r) ω.2)
    badAt rootOf vk g cur H hunreach hstep Q_ro (2 ^ 184) hbad

end Bound

section Receipt

open Dsig.Spine.SheetpanReceiptSlabEmit
open Dsig.Compiler.SlabPiopSound

variable {B : Nat} {P : SlabPlan} {bundles : Pcs ReceiptChainState D}
    {entries : Log ReceiptChainState D} {genesis : ReceiptChainState}
    {coin : SheetpanCoin} {vk : D}

/-- What the receipt step needs to meet `Contract`, and who supplies each field:
* `plan` (`SlabPlan.Lowers`): `SlabPlan` is a hand model of the Rust `SLBC` loader's output; the
  caller supplies the plan and its proof.
* `split` (`ReceiptClaimsSplit`) and `coprocessors` (`ReceiptCoprocessorsSound`): the caller's;
  their docstrings in `PanZk.Zkvm.SheetpanStepSound` say why neither is proved in Lean.
* `link`: one matching query for each accepted statement in the fixed log, whose states are the
  first and last chain states of the lowered receipt trace and whose parent is accepted. This is
  what the recursive verifier inside the step circuit enforces; that verifier is not
  Lean-emitted, so the caller supplies it. -/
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

/-- **The receipt step meets the fixed-log contract** with `receiptStepOk B` as its transition:
`receipt_hslab` gives a satisfying trace of `sheetpanReceiptBatchCircuit B`,
`sheetpanReceiptBatchCircuit_sound` gives `ReceiptStepOk` on it, and `lower.link` ties the
decoded states to that trace. Every field of `ReceiptLowering` is the caller's (see its
docstring). -/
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

#assert_std_axioms local_step
#assert_std_axioms knowledge_sound
#assert_std_axioms unreachable_accept_bound
#assert_std_axioms receipt_contract

end PanZk.Zkvm.ScopedSheetpan
