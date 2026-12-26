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
set_option exponentiation.threshold 512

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

/-- The step's bad event: accepted, and either the root is not in the log, some `BinPcs` claim of
its bundle is false, or a coprocessor sum-check bad event (`copBad`) occurred. -/
def Bad (pcs : Pcs S D) (copBad : S → Nat → D → Prop) (log : Log S D) (coin : SheetpanCoin)
    (vk : D) (g : S) (h : Nat) (cur : S) (root : D) : Prop :=
  Accepts pcs coin vk g cur h root ∧
    ((∀ q, (q, root) ∉ log) ∨ ¬ Holds (pcs vk g cur h root) ∨ copBad cur h root)

/-- A fixed-log contract off both the `BinPcs` opening bad event (`¬ Holds`) and the coprocessor
sum-check bad event (`copBad`). The decoded witness, its predecessor and the transition all refer
to the same query, and the parent is accepted at the previous height under the same key and genesis.

Produced by `receipt_contract` for the receipt step, from `ReceiptLowering` (with `copBad` the
four-coprocessor sum-check bad event `ReceiptCopBad`, bounded by `receipt_copBad_count_le`). -/
def Contract (pcs : Pcs S D) (copBad : S → Nat → D → Prop) (log : Log S D) (coin : SheetpanCoin)
    (vk : D) (g : S) (step : S → S → Bool) : Prop :=
  ∀ cur h root, Accepts pcs coin vk g cur h root →
    (∃ q, (q, root) ∈ log) → Holds (pcs vk g cur h root) → ¬ copBad cur h root →
    ∃ q, (q, root) ∈ log ∧
      StepLinkage (Accepts pcs coin) vk g cur (decodeSheetpan q) h ∧
      step (decodeSheetpan q).prev (decodeSheetpan q).next = true

section Extraction

variable {pcs : Pcs S D} {copBad : S → Nat → D → Prop} {log : Log S D} {coin : SheetpanCoin}
    {vk : D} {g : S} {step : S → S → Bool}

/-- `StepSound` for the step from its fixed-log contract: an accepted step either has a logged
query whose decoded witness satisfies `StepSat`, or is `Bad` (unlogged root, false `BinPcs` claim,
or coprocessor sum-check bad event `copBad`). `link` is the caller's (for receipts,
`receipt_contract`). -/
theorem local_step (link : Contract pcs copBad log coin vk g step) :
    StepSound log decodeSheetpan step (Accepts pcs coin) (Bad pcs copBad log coin vk g) vk g := by
  intro cur h root ok
  by_cases logged : ∃ q, (q, root) ∈ log
  · by_cases holds : Holds (pcs vk g cur h root)
    · by_cases hcb : copBad cur h root
      · exact Or.inr ⟨ok, Or.inr (Or.inr hcb)⟩
      · obtain ⟨q, hq, hl, hok⟩ := link cur h root ok logged holds hcb
        exact Or.inl ⟨q, hq, stepSat_of_linkage step _ vk g cur (decodeSheetpan q) h hl hok⟩
    · exact Or.inr ⟨ok, Or.inr (Or.inl holds)⟩
  · exact Or.inr ⟨ok, Or.inl fun q hq => logged ⟨q, hq⟩⟩

/-- **Straight-line knowledge soundness in one log.** An accepted tip at height `h` gives a chain
of `step` transitions from `g` to `cur` read off the log by `extractIvcChain`, or a framed-XOF
collision between two of the log's queries, or a `Bad` step at some height `≤ h`.

Hypotheses: `consistent` (`LogConsistentWithXof`) holds for the log of any prover that queries
the oracle `Xof`; `link` (`Contract`) is the caller's, for receipts from `receipt_contract`;
`ok` is the accepted tip. -/
theorem knowledge_sound (Xof : List Nat → D)
    (consistent : LogConsistentWithXof Xof log)
    (link : Contract pcs copBad log coin vk g step)
    {cur : S} {h : Nat} {root : D} (ok : Accepts pcs coin vk g cur h root) :
    (∃ ss, (extractIvcChain log decodeSheetpan step vk g h cur root).1 = .chain ss ∧
      ValidChain step g cur h ss) ∨
    Nonempty (FramedXofCollision Xof (loggedInputs log)) ∨
    ∃ k c r, k ≤ h ∧ Bad pcs copBad log coin vk g k c r := by
  rcases straightline_ivc_knowledge_sound log decodeSheetpan step
      (Accepts pcs coin) (Bad pcs copBad log coin vk g) vk g (local_step link) h cur root ok with
    chain | ⟨q, q', digest, _, ne, a, b⟩ | ⟨_, bad⟩
  · exact Or.inl chain
  · exact Or.inr (Or.inl (framedXof_collision_of_log_collision Xof log consistent ne a b))
  · exact Or.inr (Or.inr bad)

end Extraction

section Bound

private theorem ivcCoinPairs_filter_fst_length {A B : Type} (la : List A) (lb : List B) (p : A → Bool) :
    ((ivcCoinPairs la lb).filter fun c => p c.1).length = (la.filter p).length * lb.length := by
  unfold ivcCoinPairs
  induction la with
  | nil => simp
  | cons a la ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    simp only [List.filter_cons]
    cases hp : p a
    · have e : lb.filter ((fun c : A × B => p c.1) ∘ fun b => (a, b)) = [] :=
        List.filter_eq_nil_iff.mpr fun _ _ => by simp [hp]
      rw [e]; simp
    · have e : lb.filter ((fun c : A × B => p c.1) ∘ fun b => (a, b)) = lb :=
        List.filter_eq_self.mpr fun _ _ => by simp [hp]
      rw [e]
      simp only [ite_true, List.length_cons, Nat.succ_mul]
      omega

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

private theorem filter_any_range_weighted_le {α : Type} (L : List α) (f : Nat → α → Bool)
    (M E B : Nat) (hf : ∀ j, j < M → (L.filter (f j)).length * B ≤ E * L.length) :
    (L.filter fun x => (List.range M).any (fun j => f j x)).length * B ≤ (M * E) * L.length := by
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
    have hrhs : M * E * L.length + E * L.length = (M + 1) * E * L.length := by
      rw [Nat.succ_mul, Nat.add_mul]
    exact Nat.le_trans hmul (by rwa [hrhs] at hsum)

/-- **Acceptance bound for an unreachable tip, including coprocessor sum-check errors.** Over
`AllCoins = ivcCoinPairs (tuples digests Q_ro) (ivcCoinPairs copCoins (sheetpanStepCoins N))`
(`Q_ro` uniform oracle digests from `digests`, paired with the four coprocessors' coins `copCoins`,
`N · 2^20` PoW words, and the full `BinPcs` verifier coins), a tip `cur` that no `step` chain of
height `H` reaches from `g` is accepted on at most
`(H + 1) · Q_ro · (2^-184 + copErr / 2^320) + Q_ro · (Q_ro - 1) / (2 · |digests|)` of `AllCoins`.

Hypotheses and who discharges them:
* `link`: the fixed-log contract at every coin, off `copBad` (for receipts, `receipt_contract`
  applied to `ReceiptLowering` with `copBad := ReceiptCopBad`).
* `hwfAt`, `hfalseAt`: the candidate opening bundles `bundleAt k j` are well formed and each has
  a false claim.
* `hcopBound`: each candidate coprocessor bad event `copCheckAt k j` holds on at most
  `copErr / 2^320` of `copCoins` (for receipts, `SheetpanStepSound.receipt_copBad_count_le` from
  `DeployedSlabSound.slabCop_sound`).
* `hbadLink`: every `Bad` step at height `k ≤ H` (unlogged root, false `BinPcs` claim, or
  coprocessor sum-check bad event `copBad`) triggers either one of `Q_ro` candidate opening
  bundles or one of `Q_ro` candidate coprocessor bad checks fixed per height.
* `hnocoll`: no Merkle collision; `hunreach`: the case being bounded. -/
theorem unreachable_accept_bound
    {CopCoin : Type}
    (digests : List D) (hNodup : digests.Nodup) (Q_ro N : Nat) (hN : 0 < N)
    (copCoins : List CopCoin) (copErr : Nat)
    (pcs : Pcs S D) (copBad : CopCoin → S → Nat → D → Prop) (step : S → S → Bool)
    (queriesOf : List D × (CopCoin × SheetpanCoin) → List (FramedXofQuery S D))
    (rootOf : List D × (CopCoin × SheetpanCoin) → D)
    (bundleAt : Nat → Nat → SheetpanPcsBundle)
    (copCheckAt : Nat → Nat → CopCoin → Bool)
    (merkleCollision : Prop) (hnocoll : ¬ merkleCollision)
    (vk : D) (g cur : S) (H : Nat)
    (link : ∀ ω, Contract pcs (copBad ω.2.1) (List.zip (queriesOf ω) ω.1) ω.2.2 vk g step)
    (hwfAt : ∀ k, k < H + 1 → ∀ j, j < Q_ro → (bundleAt k j).WellFormed merkleCollision)
    (hfalseAt : ∀ k, k < H + 1 → ∀ j, j < Q_ro →
      ∃ cl ∈ (bundleAt k j).claims, ¬ cl.Holds (committedBitTable (bundleAt k j).wTable))
    (hcopBound : ∀ k, k < H + 1 → ∀ j, j < Q_ro →
      (copCoins.filter (copCheckAt k j)).length * 2 ^ 320 ≤ copErr * copCoins.length)
    (hbadLink : ∀ ω k c r, k < H + 1 →
      Bad pcs (copBad ω.2.1) (List.zip (queriesOf ω) ω.1) ω.2.2 vk g k c r →
      (∃ j, j < Q_ro ∧ sheetpanVerifyWithPow (bundleAt k j) ω.2.2 = true) ∨
      (∃ j, j < Q_ro ∧ copCheckAt k j ω.2.1 = true))
    (hunreach : ∀ ss, ¬ ValidChain step g cur H ss) :
    let AllCoins := ivcCoinPairs (StraightlineIvcReduction.tuples digests Q_ro)
      (ivcCoinPairs copCoins (sheetpanStepCoins N))
    (AllCoins.filter fun ω => sheetpanVerifyWithPow (pcs vk g cur H (rootOf ω)) ω.2.2).length *
      (2 ^ 320 * (2 * digests.length)) ≤
      ((H + 1) * (Q_ro * (2 ^ 136 + copErr)) * (2 * digests.length) +
        Q_ro * (Q_ro - 1) * 2 ^ 320) * AllCoins.length := by
  intro AllCoins
  let badOpen : Nat → CopCoin × SheetpanCoin → Bool := fun k c =>
    (List.range Q_ro).any (fun j => sheetpanVerifyWithPow (bundleAt k j) c.2)
  let badCop : Nat → CopCoin × SheetpanCoin → Bool := fun k c =>
    (List.range Q_ro).any (fun j => copCheckAt k j c.1)
  let badAt : Nat → List D × (CopCoin × SheetpanCoin) → Bool := fun k ω =>
    if k < H + 1 then badOpen k ω.2 || badCop k ω.2
    else true
  have hstep : ∀ ω, StepSound (List.zip (queriesOf ω) ω.1) decodeSheetpan step
      (fun v g0 c0 h r => sheetpanVerifyWithPow (pcs v g0 c0 h r) ω.2.2 = true)
      (fun k _ _ => badAt k ω = true) vk g := by
    intro ω cur' h' root' hacc
    rcases local_step (link ω) cur' h' root' hacc with hsat | hbad
    · exact Or.inl hsat
    · refine Or.inr ?_
      dsimp only [badAt, badOpen, badCop]
      by_cases hlt : h' < H + 1
      · simp only [hlt, ↓reduceIte, Bool.or_eq_true]
        rcases hbadLink ω h' cur' root' hlt hbad with ⟨j, hj, haccJ⟩ | ⟨j, hj, hcopJ⟩
        · exact Or.inl (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, haccJ⟩)
        · exact Or.inr (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, hcopJ⟩)
      · simp only [hlt, ↓reduceIte]
  have hbad : ∀ k, k < H + 1 →
      (AllCoins.filter (badAt k)).length * 2 ^ 320 ≤
        (Q_ro * (2 ^ 136 + copErr)) * AllCoins.length := by
    intro k hk
    have hfiltEq : AllCoins.filter (badAt k) =
        AllCoins.filter (fun ω => badOpen k ω.2 || badCop k ω.2) :=
      List.filter_congr fun ω _ => by simp [badAt, hk]
    rw [hfiltEq]
    dsimp only [AllCoins]
    rw [ivcCoinPairs_filter_snd_length _ _ (fun c => badOpen k c || badCop k c),
      ivcCoinPairs_length]
    have hOr := filter_or_length_le (ivcCoinPairs copCoins (sheetpanStepCoins N))
      (badOpen k) (badCop k)
    have hOpenStep :
        ((ivcCoinPairs copCoins (sheetpanStepCoins N)).filter (badOpen k)).length * 2 ^ 320 ≤
          (Q_ro * 2 ^ 136) * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length := by
      rw [ivcCoinPairs_filter_snd_length copCoins (sheetpanStepCoins N)
        (fun sc => (List.range Q_ro).any fun j => sheetpanVerifyWithPow (bundleAt k j) sc),
        ivcCoinPairs_length]
      have h184 := filter_any_range_le (sheetpanStepCoins N)
        (fun j c => sheetpanVerifyWithPow (bundleAt k j) c) Q_ro (2 ^ 184)
        (fun j hj => sheetpan_pow_binPcs_opening_sound N hN (bundleAt k j) merkleCollision
          (hwfAt k hk j hj) (hfalseAt k hk j hj) hnocoll)
      have hpow : (2 : Nat) ^ 320 = 2 ^ 184 * 2 ^ 136 := by rw [← Nat.pow_add]
      rw [hpow]
      have hmul := Nat.mul_le_mul_left copCoins.length (Nat.mul_le_mul_right (2 ^ 136) h184)
      calc copCoins.length *
            ((sheetpanStepCoins N).filter fun sc =>
              (List.range Q_ro).any fun j => sheetpanVerifyWithPow (bundleAt k j) sc).length *
              (2 ^ 184 * 2 ^ 136)
          = copCoins.length * (((sheetpanStepCoins N).filter fun sc =>
              (List.range Q_ro).any fun j => sheetpanVerifyWithPow (bundleAt k j) sc).length *
              2 ^ 184 * 2 ^ 136) := by ac_rfl
        _ ≤ copCoins.length * (Q_ro * (sheetpanStepCoins N).length * 2 ^ 136) := hmul
        _ = Q_ro * 2 ^ 136 * (copCoins.length * (sheetpanStepCoins N).length) := by ac_rfl
    have hCopStep :
        ((ivcCoinPairs copCoins (sheetpanStepCoins N)).filter (badCop k)).length * 2 ^ 320 ≤
          (Q_ro * copErr) * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length := by
      rw [ivcCoinPairs_filter_fst_length copCoins (sheetpanStepCoins N)
        (fun cc => (List.range Q_ro).any fun j => copCheckAt k j cc),
        ivcCoinPairs_length]
      have h320 := filter_any_range_weighted_le copCoins (fun j cc => copCheckAt k j cc)
        Q_ro copErr (2 ^ 320) (fun j hj => hcopBound k hk j hj)
      have hmul := Nat.mul_le_mul_right (sheetpanStepCoins N).length h320
      calc (copCoins.filter fun cc => (List.range Q_ro).any fun j => copCheckAt k j cc).length *
            (sheetpanStepCoins N).length * 2 ^ 320
          = ((copCoins.filter fun cc => (List.range Q_ro).any fun j => copCheckAt k j cc).length *
              2 ^ 320) * (sheetpanStepCoins N).length := by ac_rfl
        _ ≤ (Q_ro * copErr * copCoins.length) * (sheetpanStepCoins N).length := hmul
        _ = Q_ro * copErr * (copCoins.length * (sheetpanStepCoins N).length) := by ac_rfl
    have hPair :
        ((ivcCoinPairs copCoins (sheetpanStepCoins N)).filter
          fun c => badOpen k c || badCop k c).length * 2 ^ 320 ≤
        (Q_ro * (2 ^ 136 + copErr)) * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length := by
      have h1 := Nat.mul_le_mul_right (2 ^ 320) hOr
      rw [Nat.add_mul] at h1
      have h2 := Nat.add_le_add hOpenStep hCopStep
      have hrhs : Q_ro * 2 ^ 136 * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length +
          Q_ro * copErr * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length =
          Q_ro * (2 ^ 136 + copErr) * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length := by
        rw [Nat.mul_add, Nat.add_mul]
      exact Nat.le_trans h1 (by rwa [hrhs] at h2)
    have hmul := Nat.mul_le_mul_left (StraightlineIvcReduction.tuples digests Q_ro).length hPair
    calc (StraightlineIvcReduction.tuples digests Q_ro).length *
          ((ivcCoinPairs copCoins (sheetpanStepCoins N)).filter
            fun c => badOpen k c || badCop k c).length * 2 ^ 320
        = (StraightlineIvcReduction.tuples digests Q_ro).length *
            (((ivcCoinPairs copCoins (sheetpanStepCoins N)).filter
              fun c => badOpen k c || badCop k c).length * 2 ^ 320) := by ac_rfl
      _ ≤ (StraightlineIvcReduction.tuples digests Q_ro).length *
            (Q_ro * (2 ^ 136 + copErr) * (ivcCoinPairs copCoins (sheetpanStepCoins N)).length) := hmul
      _ = Q_ro * (2 ^ 136 + copErr) *
            ((StraightlineIvcReduction.tuples digests Q_ro).length *
              (ivcCoinPairs copCoins (sheetpanStepCoins N)).length) := by ac_rfl
  exact extractIvcChain_unreachable_accept_bound digests hNodup Q_ro
    (ivcCoinPairs copCoins (sheetpanStepCoins N))
    decodeSheetpan step queriesOf
    (fun ω v g0 c0 h r => sheetpanVerifyWithPow (pcs v g0 c0 h r) ω.2.2)
    badAt rootOf vk g cur H hunreach hstep (Q_ro * (2 ^ 136 + copErr)) (2 ^ 320) hbad

end Bound

section Receipt

open Dsig.Spine.SheetpanReceiptSlabEmit
open Dsig.Compiler.SlabPiopSound

variable {B : Nat} {P : SlabPlan} {bundles : Pcs ReceiptChainState D}
    {entries : Log ReceiptChainState D} {genesis : ReceiptChainState}
    {coin : SheetpanCoin} {vk : D}

/-- What the receipt step needs to meet `Contract` off the coprocessor sum-check bad event
`ReceiptCopBad`:
* `plan` (`SlabPlan.Lowers`): `SlabPlan` is a hand model of the Rust `SLBC` loader's output;
* `split` (`ReceiptClaimsSplit`): the 26 public words and coprocessor claims of each step;
* `copAccepts` and the `DeployedSlabSound.slabCop_relation_sat` segment layout fields (no
  deterministic sum-check soundness assumption — coprocessor soundness enters as `ReceiptCopBad`
  in `ScopedSheetpan.Bad` and is bounded by `SheetpanStepSound.receipt_copBad_count_le`);
* `link`: one matching query for each accepted statement in the fixed log whose states are the
  first and last chain states of the lowered receipt trace and whose parent is accepted. -/
structure ReceiptLowering (B : Nat) (P : SlabPlan) (bundles : Pcs ReceiptChainState D)
    (entries : Log ReceiptChainState D) (coin : SheetpanCoin) (vk : D)
    (genesis : ReceiptChainState)
    (claims : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims)
    (copData : ReceiptCopData) (copCoin : Dsig.Compiler.DeployedSlabSound.SlabCoin) : Prop where
  plan : P.Lowers (sheetpanReceiptBatchCircuit B)
  split : ReceiptClaimsSplit B P bundles claims
  rowsW : (Dsig.Compiler.SlabWordAndCop.andRowsOf (sheetpanReceiptBatchCircuit B) P).length * 64 ≤
    2 ^ copData.nW
  termsW : Dsig.Compiler.SlabWordAndCop.TermsIn copData.kW
    (Dsig.Compiler.SlabWordAndCop.andRowsOf (sheetpanReceiptBatchCircuit B) P)
  countM : P.mulSlots.length ≤ 2 ^ copData.nM
  nQ : ∀ col, col < P.columns.length →
    Dsig.Compiler.SlabShoutCop.colQueries P col ≤ 2 ^ copData.lnOf col
  win : ∀ cur h root,
    ∀ k ∈ (Dsig.Compiler.DeployedSlabSound.wiringE (sheetpanReceiptBatchCircuit B) P
      (claims vk genesis cur h root).pubIo : List (Dsig.Spine.Wiring.Constraint Dsig.BinField.BinExt320)),
      k.InBounds (2 ^ copData.kI)
  layW : ∀ cur h root idx β, β < 64 → 64 * idx + 64 ≤ 2 ^ copData.kW →
    Dsig.Spine.DeployedSpineSound.segTab copData.kW
      (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable copData.sW)
      (64 * idx + β) =
      Dsig.Piop.Twist.bitVal
        (tableBit (bundles vk genesis cur h root).wTable (P.wordPos idx β))
  mulMask : ∀ cur h root,
    ∃ mulBit maskBit : Nat → Bool,
      (∀ y, y < 2 ^ (6 + (Dsig.Compiler.SlabIntMulCop.slotPlan P.mulSlots.length copData.nM).m) →
        Dsig.Spine.DeployedSpineSound.segTab
          (6 + (Dsig.Compiler.SlabIntMulCop.slotPlan P.mulSlots.length copData.nM).m)
          (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable copData.sM) y =
          Dsig.Piop.Twist.bitVal (mulBit y)) ∧
      (∀ y, y < 2 ^ (6 + (Dsig.Compiler.SlabIntMulCop.slotPlan P.mulSlots.length copData.nM).mm) →
        Dsig.Spine.DeployedSpineSound.segTab
          (6 + (Dsig.Compiler.SlabIntMulCop.slotPlan P.mulSlots.length copData.nM).mm)
          (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable copData.sK) y =
          Dsig.Piop.Twist.bitVal (maskBit y)) ∧
      (∀ x, x < P.mulSlots.length → ∀ ρ, ρ < 3 →
        ∀ b, b < Dsig.Compiler.SlabIntMulCop.slotBits ρ →
          mulBit (64 * (16 * x + Dsig.Compiler.SlabIntMulCop.slotOff ρ + b / 64) + b % 64) =
            tableBit (bundles vk genesis cur h root).wTable (P.mulPos x ρ b))
  arena : ∀ cur h root col, col < P.columns.length →
    ∀ k b, k < 2 ^ Dsig.Compiler.SlabShoutCop.colBits (sheetpanReceiptBatchCircuit B) P col → b < 64 →
      Dsig.Spine.DeployedSpineSound.segTab
        (6 + Dsig.Compiler.SlabShoutCop.colBits (sheetpanReceiptBatchCircuit B) P col)
        (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable (copData.sAOf col))
        (b + 64 * k) =
        Dsig.Piop.Twist.bitVal
          (tableBit (bundles vk genesis cur h root).wTable (P.arenaPos col k b))
  val : ∀ cur h root col, col < P.columns.length →
    ∀ q b, q < Dsig.Compiler.SlabShoutCop.colQueries P col → b < 64 →
      Dsig.Spine.DeployedSpineSound.segTab (7 + copData.lnOf col)
        (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable (copData.sQOf col))
        (128 * q + b) =
        Dsig.Piop.Twist.bitVal
          (tableBit (bundles vk genesis cur h root).wTable (P.valPos col q b))
  addr : ∀ cur h root col, col < P.columns.length →
    ∀ q a, q < Dsig.Compiler.SlabShoutCop.colQueries P col →
      a < Dsig.Compiler.SlabShoutCop.colBits (sheetpanReceiptBatchCircuit B) P col →
      Dsig.Spine.DeployedSpineSound.segTab (7 + copData.lnOf col)
        (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable (copData.sQOf col))
        (128 * q + 64 + a) =
        Dsig.Piop.Twist.bitVal
          (tableBit (bundles vk genesis cur h root).wTable (P.addrPos col q a))
  layI : ∀ cur h root q, q < 2 ^ copData.kI →
    Dsig.Spine.DeployedSpineSound.segTab copData.kI
      (Dsig.Spine.DeployedSpineSound.tiledViews copData.segs (bundles vk genesis cur h root).wTable copData.sI) q =
      Dsig.Piop.Twist.bitVal (tableBit (bundles vk genesis cur h root).wTable q)
  copAccepts : ∀ cur h root, Accepts bundles coin vk genesis cur h root →
    Holds (bundles vk genesis cur h root) →
    receiptCopAcceptsTrue copData B P (claims vk genesis cur h root).pubIo
      (bundles vk genesis cur h root).wTable copCoin = true
  link : ∀ cur h root, Accepts bundles coin vk genesis cur h root →
    (∃ q, (q, root) ∈ entries) → Holds (bundles vk genesis cur h root) →
    ∃ q, (q, root) ∈ entries ∧
      (decodeSheetpan q).prev =
        receiptStateAt (slabTrace P (bundles vk genesis cur h root).wTable) 0 ∧
      (decodeSheetpan q).next =
        receiptStateAt (slabTrace P (bundles vk genesis cur h root).wTable) B ∧
      StepLinkage (Accepts bundles coin) vk genesis cur (decodeSheetpan q) h

/-- **The receipt step meets the fixed-log contract off `ReceiptCopBad`** with `receiptStepOk B`
as its transition: `receipt_hslab_or_copBad` gives a satisfying trace of
`sheetpanReceiptBatchCircuit B` whenever `¬ ReceiptCopBad`, `sheetpanReceiptBatchCircuit_sound`
gives `ReceiptStepOk` on it, and `lower.link` ties the decoded states to that trace. -/
theorem receipt_contract
    {claims : D → ReceiptChainState → ReceiptChainState → Nat → D → SlabStepClaims}
    {copData : ReceiptCopData} {copCoin : Dsig.Compiler.DeployedSlabSound.SlabCoin}
    (lower : ReceiptLowering B P bundles entries coin vk genesis claims copData copCoin) :
    Contract bundles
      (fun cur h root => ReceiptCopBad copData B P (claims vk genesis cur h root).pubIo
        (bundles vk genesis cur h root).wTable copCoin)
      entries coin vk genesis (receiptStepOk B) := by
  intro cur h root ok logged holds noCopBad
  obtain ⟨q, mem, prev, next, parent⟩ := lower.link cur h root ok logged holds
  obtain ⟨mulBit, maskBit, hsegM, hmaskM, hposM⟩ := lower.mulMask cur h root
  rcases receipt_hslab_or_copBad B P lower.plan (claims vk genesis cur h root).pubIo
      (lower.split vk genesis cur h root).1 copData lower.rowsW lower.termsW lower.countM
      lower.nQ (lower.win cur h root) (bundles vk genesis cur h root).wTable
      (lower.layW cur h root) mulBit maskBit hsegM hmaskM hposM
      (lower.arena cur h root) (lower.val cur h root) (lower.addr cur h root)
      (lower.layI cur h root) copCoin (lower.copAccepts cur h root ok holds) with
    hbad | sat
  · exact absurd hbad noCopBad
  · obtain ⟨_, len, step⟩ := sheetpanReceiptBatchCircuit_sound B _ _ sat
    refine ⟨q, mem, parent, ?_⟩
    rw [receiptStepOk_iff, prev, next]
    exact ⟨_, _, _, len, step⟩

end Receipt

#assert_std_axioms local_step
#assert_std_axioms knowledge_sound
#assert_std_axioms unreachable_accept_bound
#assert_std_axioms receipt_contract

end PanZk.Zkvm.ScopedSheetpan
