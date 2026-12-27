-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FixedPointSemVmSpec
import Dsig.Crypto.TensorZoda
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# A hierarchy of instances conserves, the ZODA header, committee hand-offs and stakers' bonds

1. That a ledger below another is settled by its own proof, at any depth, is `SolanaSquaredBook/ChildSettles`, over the step book. Nothing here says it.

2. **Conservation across the hierarchy** (`Inst`, `fractal_conservation_all_depths`), of a model of escrows with no ledger's
   program in it. An instance
   is either `live` (it runs the registered program and settles proofs, so its parent knows its
   balances) or `foreign` (halted, uncooperative, or registered under another key; it reports
   whatever it likes). Every parent keeps an `escrowedBalance` port per child slot and clamps each
   withdrawal claim against that port. For every run of deposits, withdrawal claims, foreign
   self-reports and events inside children, at any depth: the root's per-asset total never moves,
   every live child is backed exactly by its parent's port, and the balances on all live instances
   plus the ports held for foreign subtrees add up to the root's total. A child that halts or claims
   anything over any number of steps never releases more than was escrowed for it.
   `tooth_trusting_self_reported_supply_mints` and `tooth_trusting_self_report_double_sells` show
   what a port that reads the child's own report instead of the escrow does.

3. **The 144-byte ZODA header is both data availability and the stage-0 opening**
   (`zoda_header_stage0_weld`, `zoda_header_is_da_and_pcs`). The header `(rt_x, rt_y, rt_z)`
   (`zoda.rs`, three 48-byte roots) carries the batch's state-diff / stripped-transaction matrix.
   Its sampling gives withholding detection `≤ 2^-128` at the `Das128` parameters
   (`TensorZoda.zoda_das_128_rate4_bound`); the same samples, through unique decoding
   (`zoda_matrix_vector_exact`), bind the prover's partial-evaluation vector, so the verifier's
   tensor check value IS the multilinear evaluation of the committed matrix
   (`zoda_tensor_check_equals_mle_eval`). The batch matrix enters the SemVM stage-0 table as its
   prefix rows (`split_prefix_fold_equals_unified`), so the circuit reads the header and one value
   and never hashes the blob again.

4. **Committee hand-offs and round-bound release** (from the pqois atomic-commit design and the
   pqtr release rule). A hand-off entry signs `(instanceId, epoch, prevEntryDigest,
   prevClosingBatchDigest, membersRoot, committeeSize, faultBound, quorum)`; a roster's numbers are
   sound when `quorum ≤ committeeSize` and `committeeSize + faultBound + 1 ≤ 2 * quorum`
   (`twoThirdsRule` meets this for every `f < n`). Two walks from one trusted anchor never fork
   unless an honest member is shown signing two hand-offs of one roster among the certificates
   the walks carry (`handoff_chain_from_anchor_unique`). A release share rides on a precommit and is tagged
   `(instanceId, height, round, batchDigest)`; a key opens only on a single-round precommit quorum,
   at most one batch per round opens, and at least `t - f` honest validators precommitted it
   (`round_bound_release_blocks_cross_round_harvest`). Teeth: a fixed count of 21 on a roster that
   grew to 100 certifies two hand-offs with 21 corrupt members; leaving `committeeSize`,
   `prevClosingBatchDigest` or the round out of the signed bytes or tag lets one signature or one
   pile of shares serve a different roster, a different history or a batch no round decided.

5. **Stakers' bonds** (`honest_staker_convicted_only_by_forgery`, `operator_bond_deterrence`). The judge
   reads one transaction's evidence, which is a staker's own signatures, and what the vault settled: two blocks
   for one slot, two promises for one slot or one `(instanceId, seq)`, one promise whose number settled another batch
   (`broken_promise_is_convicted`, from the digests the vault keeps of its last batches, `History.at_settled`), or a
   ZODA strip that fails its opening. No fault is about silence, and a block that lost its slot to another winner's is
   none. An honest staker is convicted only through a forged signature. A slash takes `bonded + unbonding`, burns
   `s - s / 10` and pays `s / 10` as bounty, so a cheater that challenges itself keeps at most a
   tenth. The capacity law `inflightPreconfVaR ≤ pAudit * (bonded + unbonding)` is sufficient when
   no bounty can reach the cheater (victim routing); with finder-routed bounties the sufficient law
   is `inflightPreconfVaR ≤ pAudit * burn` (`tooth_full_bond_law_with_self_finder_profits`), and a
   50/50 open bounty returns half (`tooth_open_bounty_5050_recovers_half`). The vault with its many stakers
   is `Samasika.Slashing`.
-/

namespace PanZk.Zkvm.FractalSolanaSquared

set_option autoImplicit false

/-! ## 2. Conservation across a hierarchy of instances -/

section Hierarchy

/-- An asset id. -/
abbrev Asset := Nat

/-- An amount per asset: a `DeltaVec` with nonnegative entries. -/
abbrev Amounts := Asset → Nat

/-- Add `v` of asset `a`. -/
def bump (f : Amounts) (a : Asset) (v : Nat) : Amounts := fun b => if b = a then f b + v else f b

/-- Take `v` of asset `a` (truncating; every caller checks `v ≤ f a` first). -/
def take (f : Amounts) (a : Asset) (v : Nat) : Amounts := fun b => if b = a then f b - v else f b

mutual
/-- A rollup instance as its parent sees it. -/
inductive Inst where
  /-- Runs the registered program and settles proofs on its parent: `free a` is the sum of its
      accounts' balances of `a`, and each child slot holds this instance's escrow port. -/
  | live (free : Amounts) (kids : Kids)
  /-- Halted, uncooperative, or registered under another key; `claimed` is its own report. -/
  | foreign (claimed : Amounts)
/-- The child slots of a live instance: the parent's `escrowedBalance` port and the child. -/
inductive Kids where
  | nil
  | cons (port : Amounts) (kid : Inst) (rest : Kids)
end

def Inst.isLive : Inst → Bool
  | .live .. => true
  | .foreign _ => false

/-- The sum of the ports of a slot list. -/
def Kids.ports : Kids → Asset → Nat
  | .nil, _ => 0
  | .cons p _ rest, a => p a + rest.ports a

/-- What an instance holds against its parent: its balances plus everything it escrows for its
children; for an foreign instance, whatever it reports. -/
def Inst.total : Inst → Asset → Nat
  | .live free ks, a => free a + ks.ports a
  | .foreign c, a => c a

mutual
/-- Every live child at every depth is backed exactly by its parent's port. -/
def Inst.Backed : Inst → Prop
  | .live _ ks => ks.Backed
  | .foreign _ => True
def Kids.Backed : Kids → Prop
  | .nil => True
  | .cons p k rest => ((k.isLive = true → ∀ a, k.total a = p a) ∧ k.Backed) ∧ rest.Backed
end

mutual
/-- The balances on every live instance reachable from here through live links. -/
def Inst.liveFree : Inst → Asset → Nat
  | .live free ks, a => free a + ks.liveFree a
  | .foreign _, _ => 0
def Kids.liveFree : Kids → Asset → Nat
  | .nil, _ => 0
  | .cons _ k rest, a => k.liveFree a + rest.liveFree a
end

mutual
/-- The ports that reachable live instances hold for their foreign children. -/
def Inst.foreignEscrow : Inst → Asset → Nat
  | .live _ ks, a => ks.foreignEscrow a
  | .foreign _, _ => 0
def Kids.foreignEscrow : Kids → Asset → Nat
  | .nil, _ => 0
  | .cons p k rest, a => (if k.isLive then k.foreignEscrow a else p a) + rest.foreignEscrow a
end

mutual
theorem Inst.decompose : (t : Inst) → t.isLive = true → t.Backed →
    ∀ a, t.liveFree a + t.foreignEscrow a = t.total a
  | .live free ks, _, hb, a => by
    have := Kids.decompose ks hb a
    simp only [Inst.liveFree, Inst.foreignEscrow, Inst.total]
    omega
  | .foreign _, h, _, _ => by simp [Inst.isLive] at h
theorem Kids.decompose : (ks : Kids) → ks.Backed →
    ∀ a, ks.liveFree a + ks.foreignEscrow a = ks.ports a
  | .nil, _, _ => rfl
  | .cons p k rest, hb, a => by
    have hrest := Kids.decompose rest hb.2 a
    simp only [Kids.liveFree, Kids.foreignEscrow, Kids.ports]
    cases hk : k.isLive with
    | true =>
      have hk' := Inst.decompose k hk hb.1.2 a
      have hp := hb.1.1 hk a
      simp only [↓reduceIte]
      omega
    | false =>
      cases k with
      | live => simp [Inst.isLive] at hk
      | foreign c =>
        simp only [Inst.liveFree, Bool.false_eq_true, ↓reduceIte]
        omega
end

/-- A bridge event, addressed by the path of child slots from the acting instance. -/
inductive Event where
  /-- The acting instance moves `v` of `a` from its accounts into child slot `j`'s port and
      credits the child. -/
  | deposit (j : Nat) (a : Asset) (v : Nat)
  /-- Child `j` claims `v` of `a` back. -/
  | withdraw (j : Nat) (a : Asset) (v : Nat)
  /-- Opaque child `j` changes its own report to anything. -/
  | churn (j : Nat) (claimed : Amounts)
  /-- An event inside child `j`. -/
  | inside (j : Nat) (e : Event)

/-- Rewrite slot `j` with `g`, or fail. -/
def Kids.update : Kids → Nat → (Amounts → Inst → Option (Amounts × Inst)) → Option Kids
  | .nil, _, _ => none
  | .cons p k rest, 0, g => (g p k).map fun pk => .cons pk.1 pk.2 rest
  | .cons p k rest, j + 1, g => (rest.update j g).map (.cons p k ·)

/-- Credit a deposit to a child: a live child mints the bridged balance, an foreign one may report
it or not (it reports it here; nothing below depends on what it reports). -/
def Inst.credit (a : Asset) (v : Nat) : Inst → Inst
  | .live free ks => .live (bump free a v) ks
  | .foreign c => .foreign (bump c a v)

/-- Debit a withdrawal from a child: a live child's settled proof shows the burn, which needs the
balance; an foreign child's word is not checked. -/
def Inst.debit (a : Asset) (v : Nat) : Inst → Option Inst
  | .live free ks => if v ≤ free a then some (.live (take free a v) ks) else none
  | .foreign c => some (.foreign c)

/-- One event at a live instance; `none` is a rejected transaction. The withdrawal is clamped
against the port: `v ≤ port a`. -/
def Inst.apply : Inst → Event → Option Inst
  | .foreign _, _ => none
  | .live free ks, .deposit j a v =>
      if v ≤ free a then
        (ks.update j fun p k => some (bump p a v, k.credit a v)).map (.live (take free a v) ·)
      else none
  | .live free ks, .withdraw j a v =>
      (ks.update j fun p k =>
        if v ≤ p a then (k.debit a v).map fun k' => (take p a v, k') else none).map
        (.live (bump free a v) ·)
  | .live free ks, .churn j c =>
      (ks.update j fun p k => if k.isLive then none else some (p, .foreign c)).map (.live free ·)
  | .live free ks, .inside j e =>
      (ks.update j fun p k => (k.apply e).map fun k' => (p, k')).map (.live free ·)

/-- A run: rejected transactions leave the state as it was. -/
def Inst.run (t : Inst) : List Event → Inst
  | [] => t
  | e :: es => ((t.apply e).getD t).run es

/-- A slot is in good order: a live child is backed by its port, and is itself backed. -/
def SlotOk (p : Amounts) (k : Inst) : Prop := (k.isLive = true → ∀ a, k.total a = p a) ∧ k.Backed

theorem Kids.update_spec {g : Amounts → Inst → Option (Amounts × Inst)} :
    ∀ (ks : Kids) (j : Nat) (ks' : Kids), ks.update j g = some ks' →
    ∃ p k p' k', g p k = some (p', k') ∧ (∀ a, ks'.ports a + p a = ks.ports a + p' a) ∧
      (ks.Backed → SlotOk p k) ∧ (ks.Backed → SlotOk p' k' → ks'.Backed)
  | .nil, _, _, h => by simp [Kids.update] at h
  | .cons p k rest, 0, ks', h => by
    simp only [Kids.update, Option.map_eq_some_iff] at h
    obtain ⟨⟨p', k'⟩, hg, rfl⟩ := h
    refine ⟨p, k, p', k', hg, fun a => ?_, fun hb => hb.1, fun hb hs => ⟨hs, hb.2⟩⟩
    simp only [Kids.ports]; omega
  | .cons p k rest, j + 1, ks', h => by
    simp only [Kids.update, Option.map_eq_some_iff] at h
    obtain ⟨rest', hr, rfl⟩ := h
    obtain ⟨q, c, q', c', hg, hports, hok, hback⟩ := Kids.update_spec rest j rest' hr
    refine ⟨q, c, q', c', hg, fun a => ?_, fun hb => hok hb.2,
      fun hb hs => ⟨hb.1, hback hb.2 hs⟩⟩
    have := hports a
    simp only [Kids.ports]; omega

theorem Inst.credit_isLive (a : Asset) (v : Nat) (k : Inst) : (k.credit a v).isLive = k.isLive := by
  cases k <;> rfl

theorem Inst.credit_Backed (a : Asset) (v : Nat) (k : Inst) (h : k.Backed) : (k.credit a v).Backed := by
  cases k <;> exact h

theorem Inst.credit_total (a : Asset) (v : Nat) (k : Inst) (hk : k.isLive = true) (b : Asset) :
    (k.credit a v).total b = k.total b + (if b = a then v else 0) := by
  cases k with
  | live free ks =>
    simp only [Inst.credit, Inst.total, bump]
    split <;> omega
  | foreign => simp [Inst.isLive] at hk

theorem Inst.debit_spec (a : Asset) (v : Nat) (k k' : Inst) (h : k.debit a v = some k') :
    k'.isLive = k.isLive ∧ (k.Backed → k'.Backed) ∧
    (k.isLive = true → ∀ b, k'.total b + (if b = a then v else 0) = k.total b) := by
  cases k with
  | live free ks =>
    simp only [Inst.debit] at h
    split at h
    · next hv =>
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨rfl, id, fun _ b => ?_⟩
      simp only [Inst.total, take]
      by_cases hb : b = a
      · subst hb; simp only [↓reduceIte]; omega
      · simp only [hb, ↓reduceIte]; omega
    · simp at h
  | foreign c =>
    simp only [Inst.debit, Option.some.injEq] at h
    subst h
    exact ⟨rfl, id, fun hk => by simp [Inst.isLive] at hk⟩

/-- **One event.** An accepted event leaves the acting instance's total unchanged for every asset,
keeps it live, and keeps every live child at every depth backed by its port. -/
theorem Inst.apply_preserves : ∀ (e : Event) (t t' : Inst), t.apply e = some t' →
    t'.isLive = t.isLive ∧ (∀ a, t'.total a = t.total a) ∧ (t.Backed → t'.Backed)
  | _, .foreign _, _, h => by simp [Inst.apply] at h
  | .deposit j a v, .live free ks, t', h => by
    simp only [Inst.apply] at h
    split at h
    · next hv =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks', hu, rfl⟩ := h
      obtain ⟨p, k, p', k', hg, hports, hok, hback⟩ := Kids.update_spec ks j ks' hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      refine ⟨rfl, fun b => ?_, fun hb => hback hb ⟨fun hl b => ?_, ?_⟩⟩
      · have := hports b
        simp only [Inst.total, take, bump] at this ⊢
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte] at this ⊢; omega
        · simp only [hba, ↓reduceIte] at this ⊢; omega
      · rw [Inst.credit_isLive] at hl
        rw [Inst.credit_total a v k hl, (hok hb).1 hl b]
        simp only [bump]
        split <;> omega
      · exact Inst.credit_Backed a v k (hok hb).2
    · simp at h
  | .withdraw j a v, .live free ks, t', h => by
    simp only [Inst.apply, Option.map_eq_some_iff] at h
    obtain ⟨ks', hu, rfl⟩ := h
    obtain ⟨p, k, p', k', hg, hports, hok, hback⟩ := Kids.update_spec ks j ks' hu
    split at hg
    · next hv =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hg
      obtain ⟨k'', hd, rfl, rfl⟩ := hg
      obtain ⟨hlive, hbk, htot⟩ := Inst.debit_spec a v k k'' hd
      refine ⟨rfl, fun b => ?_, fun hb => hback hb ⟨fun hl b => ?_, hbk (hok hb).2⟩⟩
      · have := hports b
        simp only [Inst.total, take, bump] at this ⊢
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte] at this ⊢; omega
        · simp only [hba, ↓reduceIte] at this ⊢; omega
      · rw [hlive] at hl
        have h1 := htot hl b
        have h2 := (hok hb).1 hl b
        simp only [take]
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte] at h1 ⊢; omega
        · simp only [hba, ↓reduceIte] at h1 ⊢; omega
    · simp at hg
  | .churn j c, .live free ks, t', h => by
    simp only [Inst.apply, Option.map_eq_some_iff] at h
    obtain ⟨ks', hu, rfl⟩ := h
    obtain ⟨p, k, p', k', hg, hports, hok, hback⟩ := Kids.update_spec ks j ks' hu
    split at hg
    · simp at hg
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      refine ⟨rfl, fun b => ?_, fun hb => hback hb ⟨fun hl => by simp [Inst.isLive] at hl, trivial⟩⟩
      have := hports b
      simp only [Inst.total]; omega
  | .inside j e, .live free ks, t', h => by
    simp only [Inst.apply, Option.map_eq_some_iff] at h
    obtain ⟨ks', hu, rfl⟩ := h
    obtain ⟨p, k, p', k', hg, hports, hok, hback⟩ := Kids.update_spec ks j ks' hu
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hg
    obtain ⟨k'', hk, rfl, rfl⟩ := hg
    obtain ⟨hlive, htot, hbk⟩ := Inst.apply_preserves e k k'' hk
    refine ⟨rfl, fun b => ?_, fun hb => hback hb ⟨fun hl b => ?_, hbk (hok hb).2⟩⟩
    · have := hports b
      simp only [Inst.total]; omega
    · rw [hlive] at hl
      rw [htot b]
      exact (hok hb).1 hl b

theorem Inst.run_preserves : ∀ (es : List Event) (t : Inst),
    (t.run es).isLive = t.isLive ∧ (∀ a, (t.run es).total a = t.total a) ∧
      (t.Backed → (t.run es).Backed)
  | [], _ => ⟨rfl, fun _ => rfl, id⟩
  | e :: es, t => by
    have hstep : ((t.apply e).getD t).isLive = t.isLive ∧
        (∀ a, ((t.apply e).getD t).total a = t.total a) ∧
        (t.Backed → ((t.apply e).getD t).Backed) := by
      cases h : t.apply e with
      | none => exact ⟨rfl, fun _ => rfl, id⟩
      | some t' => exact Inst.apply_preserves e t t' h
    obtain ⟨h1, h2, h3⟩ := Inst.run_preserves es ((t.apply e).getD t)
    exact ⟨h1.trans hstep.1, fun a => (h2 a).trans (hstep.2.1 a), fun hb => h3 (hstep.2.2 hb)⟩

/-- Child slots as they are registered: each port with what its child holds in all. -/
def Kids.registered : List Inst → Kids
  | [] => .nil
  | k :: l => .cons k.total k (Kids.registered l)

/-- **Registered children are backed**, when each is backed within. -/
theorem Kids.registered_backed : ∀ (l : List Inst), (∀ k ∈ l, k.Backed) → (Kids.registered l).Backed
  | [], _ => trivial
  | k :: l, h => ⟨⟨fun _ _ => rfl, h k List.mem_cons_self⟩, Kids.registered_backed l fun j m => h j (List.mem_cons_of_mem _ m)⟩

/-- An instance with accounts of its own and children as they are registered. -/
theorem Inst.registered_backed (free : Amounts) {l : List Inst} (h : ∀ k ∈ l, k.Backed) : (Inst.live free (Kids.registered l)).Backed :=
  Kids.registered_backed l h

/-- Reserve the sum over slots, counting repeated reports separately. -/
def foreignCost (reports : List Amounts) (a : Asset) : Nat :=
  (reports.map fun report => report a).sum

/-- Debit the parent's existing accounts for the ports it opens. The budget test below
is essential because subtraction of natural numbers truncates. -/
def Inst.registerForeign (funds : Amounts) (reports : List Amounts) : Inst :=
  .live (fun a => funds a - foreignCost reports a) (Kids.registered (reports.map Inst.foreign))

theorem Kids.foreign_ports (reports : List Amounts) (a : Asset) :
    let ks := Kids.registered (reports.map Inst.foreign)
    ks.ports a = foreignCost reports a ∧ ks.foreignEscrow a = foreignCost reports a := by
  induction reports with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.map_cons, Kids.registered, Kids.ports, Kids.foreignEscrow, Inst.isLive,
      Inst.total, Bool.false_eq_true, ↓reduceIte, foreignCost, List.sum_cons] at ih ⊢
    exact ⟨congrArg (r a + ·) ih.1, congrArg (r a + ·) ih.2⟩

/-- The parent can register the requested amounts without changing supply exactly when
its pre-registration balances suffice across all the requested slots together. -/
theorem Inst.foreign_budget_iff (funds : Amounts) (reports : List Amounts) :
    (∀ a, (Inst.registerForeign funds reports).total a = funds a) ↔
      ∀ a, foreignCost reports a ≤ funds a := by
  constructor <;> intro h a <;> specialize h a
  · rw [Inst.registerForeign, Inst.total, (Kids.foreign_ports reports a).1] at h
    omega
  · rw [Inst.registerForeign, Inst.total, (Kids.foreign_ports reports a).1]
    omega

/-- Registration escrows the full reported amounts out of independently available funds.
After any subsequent run, even with arbitrary new reports, the remaining escrow and
live balances still account for exactly those original funds. -/
theorem Inst.registered_foreign_backed (funds : Amounts) (reports : List Amounts)
    (funded : ∀ a, foreignCost reports a ≤ funds a) :
    let t := Inst.registerForeign funds reports
    t.Backed ∧ (∀ a, t.foreignEscrow a = foreignCost reports a ∧ t.total a = funds a) ∧
      ∀ es a, (t.run es).liveFree a + (t.run es).foreignEscrow a = funds a := by
  intro t
  have backed : t.Backed := Inst.registered_backed _ fun k hk => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hk
    trivial
  have budget := (Inst.foreign_budget_iff funds reports).mpr funded
  refine ⟨backed, fun a => ⟨(Kids.foreign_ports reports a).2, budget a⟩, fun es a => ?_⟩
  obtain ⟨live, total, keeps⟩ := Inst.run_preserves es t
  exact (Inst.decompose _ (live.trans rfl) (keeps backed) a).trans ((total a).trans (budget a))

/-- Both reports fit on their own. Charging both against the same ten would mint two. -/
#tooth tooth_foreign_registration_cannot_reuse_funds :
    let funds : Amounts := fun _ => 10
    let report : Amounts := fun _ => 6
    (∀ a, (Inst.registerForeign funds [report]).total a = funds a) ∧
      (Inst.registerForeign funds [report, report]).total 0 = 12 ∧
      ¬ (∀ a, foreignCost [report, report] a ≤ funds a) := by
  exact ⟨fun _ => rfl, rfl, fun h => absurd (h 0) (by decide)⟩

/-- **Conservation at every depth.** Start from a live root whose live children are backed by
their ports (the root's `total` is the L1 supply of each asset). After any run of deposits,
withdrawal claims of any size, foreign children's self-reports and events inside children at any
depth:
1. the root's total of every asset is unchanged;
2. every live child at every depth is still backed exactly by its parent's port;
3. the balances on all live instances at every depth plus the ports held for foreign subtrees add
   up to the root's total, so in particular live balances never exceed the supply: an foreign child
   never releases into the hierarchy more than was escrowed for it, over any number of steps. -/
theorem fractal_conservation_all_depths (t : Inst) (hlive : t.isLive = true) (hb : t.Backed)
    (es : List Event) :
    (∀ a, (t.run es).total a = t.total a) ∧ (t.run es).Backed ∧
    (∀ a, (t.run es).liveFree a + (t.run es).foreignEscrow a = t.total a) ∧
    (∀ a, (t.run es).liveFree a ≤ t.total a) := by
  obtain ⟨hl, htot, hback⟩ := Inst.run_preserves es t
  have hb' := hback hb
  have hdec : ∀ a, (t.run es).liveFree a + (t.run es).foreignEscrow a = t.total a := fun a =>
    (Inst.decompose (t.run es) (hl.trans hlive) hb' a).trans (htot a)
  exact ⟨htot, hb', hdec, fun a => by have := hdec a; omega⟩

/-! ### Teeth: a port that trusts the child's own report -/

/-- A withdrawal port that checks the claim against the foreign child's self-reported supply
instead of its own escrow. -/
def trustingWithdraw (t : Inst) (j : Nat) (a : Asset) (v : Nat) : Option Inst :=
  match t with
  | .foreign _ => none
  | .live free ks =>
      (ks.update j fun p k =>
        match k with
        | .foreign c => if v ≤ c a then some (take p a v, k) else none
        | .live .. => none).map (.live (bump free a v) ·)

/-- A root with nothing in its own accounts and `10` of asset `0` escrowed for one foreign child
that reports a supply of `1000`. -/
def toyRoot : Inst := .live (fun _ => 0) (.cons (fun _ => 10) (.foreign (fun _ => 1000)) .nil)

/-- The clamped port rejects a claim of `1000` against `10` escrowed; the trusting port pays it,
and the root's total of asset `0` goes from `10` to `1000`. -/
#tooth tooth_trusting_self_reported_supply_mints :
    (toyRoot.apply (.withdraw 0 0 1000)).isNone = true ∧
    toyRoot.total 0 = 10 ∧
    ((trustingWithdraw toyRoot 0 0 1000).map (·.total 0)) = some 1000 := by
  decide

/-- One escrowed `10`, sold twice: a child that keeps reporting `10` passes the trusting port on
both withdrawals, and the root's accounts end with `20` from an escrow of `10`. The clamped port
pays the first and rejects the second. -/
#tooth tooth_trusting_self_report_double_sells :
    let t₀ : Inst := .live (fun _ => 0) (.cons (fun _ => 10) (.foreign (fun _ => 10)) .nil)
    ((trustingWithdraw t₀ 0 0 10).bind (trustingWithdraw · 0 0 10)).map (·.total 0) = some 20 ∧
    (((t₀.apply (.withdraw 0 0 10)).bind (·.apply (.withdraw 0 0 10))).isNone = true) ∧
    ((t₀.apply (.withdraw 0 0 10)).map (·.total 0)) = some 10 := by
  decide

end Hierarchy

#assert_std_axioms Inst.decompose
  Inst.apply_preserves Inst.run_preserves fractal_conservation_all_depths
  Kids.foreign_ports Inst.foreign_budget_iff Inst.registered_foreign_backed tooth_foreign_registration_cannot_reuse_funds
  tooth_trusting_self_reported_supply_mints tooth_trusting_self_report_double_sells

/-! ## 3. The 144-byte ZODA header: availability and the stage-0 opening -/

section ZodaHeader

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.Tiling
open Dsig.ConcreteSecurity Dsig.Crypto.TensorZoda
open CommRingOps LawfulCommRing

/-- Bytes of one addressed `BinDigest` root (`zoda.rs`, `BIN_DIGEST_BYTES`). -/
def zodaRootBytes : Nat := 48

/-- The ZODA commitment a SolanaSquared batch header carries (`ZodaCommitment::to_bytes`):
`rt_x` commits the row encoding, `rt_y` the column encoding, `rt_z` the tensor encoding. -/
structure ZodaHeader where
  rtX : List UInt8
  rtY : List UInt8
  rtZ : List UInt8
  deriving DecidableEq

def ZodaHeader.WellFormed (h : ZodaHeader) : Prop :=
  h.rtX.length = zodaRootBytes ∧ h.rtY.length = zodaRootBytes ∧ h.rtZ.length = zodaRootBytes

def ZodaHeader.bytes (h : ZodaHeader) : List UInt8 := h.rtX ++ h.rtY ++ h.rtZ

theorem ZodaHeader.bytes_length (h : ZodaHeader) (hw : h.WellFormed) : h.bytes.length = 144 := by
  obtain ⟨h1, h2, h3⟩ := hw
  simp [ZodaHeader.bytes, h1, h2, h3, zodaRootBytes]

/-- The 144 bytes determine the three roots (`from_bytes ∘ to_bytes`). -/
theorem ZodaHeader.bytes_injective (h₁ h₂ : ZodaHeader) (hw₁ : h₁.WellFormed)
    (hw₂ : h₂.WellFormed) (heq : h₁.bytes = h₂.bytes) : h₁ = h₂ := by
  obtain ⟨x₁, y₁, z₁⟩ := h₁
  obtain ⟨x₂, y₂, z₂⟩ := h₂
  obtain ⟨a₁, b₁, -⟩ := hw₁
  obtain ⟨a₂, b₂, -⟩ := hw₂
  simp only [ZodaHeader.bytes] at heq a₁ b₁ a₂ b₂
  have hxy := List.append_inj heq (by simp [a₁, b₁, a₂, b₂])
  have hx := List.append_inj hxy.1 (by rw [a₁, a₂])
  rw [hx.1, hx.2, hxy.2]

/-- Split the fixed-size packet only after checking that there are exactly three roots. -/
def ZodaHeader.decode (raw : List UInt8) : Option ZodaHeader :=
  if raw.length = 3 * zodaRootBytes then
    some ⟨raw.take zodaRootBytes, (raw.drop zodaRootBytes).take zodaRootBytes, raw.drop (2 * zodaRootBytes)⟩
  else none

theorem ZodaHeader.decode_spec {raw : List UInt8} {h : ZodaHeader} (ok : decode raw = some h) :
    h.WellFormed ∧ h.bytes = raw := by
  unfold decode at ok
  split at ok
  · rename_i len
    cases ok
    constructor
    · simp [WellFormed, len, zodaRootBytes]
    · simp only [bytes, List.append_assoc]
      rw [show 2 * zodaRootBytes = zodaRootBytes + zodaRootBytes by decide,
        ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · cases ok

theorem ZodaHeader.decode_bytes {raw : List UInt8} {h : ZodaHeader} (ok : decode raw = some h) :
    decode h.bytes = some h ∧ h.bytes.length = 144 := by
  obtain ⟨wf, e⟩ := decode_spec ok
  exact ⟨by rwa [e], h.bytes_length wf⟩

#guard (ZodaHeader.decode (List.replicate 143 1)).isNone
#guard (ZodaHeader.decode (List.replicate 144 1)).isSome
#guard (ZodaHeader.decode (List.replicate 145 1)).isNone

/-- The values of `f` on the cube `{0,1}^n`, in the order `cubeSum` adds them. -/
def cubeVals {R : Type} : Nat → (List Bool → R) → List R
  | 0, f => [f []]
  | n + 1, f => cubeVals n (fun bs => f (false :: bs)) ++ cubeVals n (fun bs => f (true :: bs))

theorem cubeVals_length {R : Type} : ∀ (n : Nat) (f : List Bool → R), (cubeVals n f).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, f => by
    simp only [cubeVals, List.length_append, cubeVals_length n, Nat.pow_succ]
    omega

theorem cubeVals_inj {R : Type} : ∀ (n : Nat) (f g : List Bool → R), cubeVals n f = cubeVals n g →
    ∀ bs : List Bool, bs.length = n → f bs = g bs
  | 0, f, g, h, bs, hl => by
    match bs, hl with
    | [], _ => simpa [cubeVals] using h
  | n + 1, f, g, h, bs, hl => by
    simp only [cubeVals] at h
    have hs := List.append_inj h (by rw [cubeVals_length, cubeVals_length])
    match bs, hl with
    | b :: bs', hl' =>
      have hl'' : bs'.length = n := by simpa using hl'
      cases b
      · exact cubeVals_inj n _ _ hs.1 bs' hl''
      · exact cubeVals_inj n _ _ hs.2 bs' hl''

/-- **The header's samples are the stage-0 opening.** `X` is the batch's `2^kr × 2^kc` matrix,
`GY` its column encoding (the one `rt_y` commits) folded by the verifier's column tensor `g`
for the point `r`, `Y` what the samples show of it, and `yClaim` the prover's partial-evaluation
vector. If the sampled rows are within `q` of the encoding and the folded samples within `q` of the
encoding of `yClaim`, with `2q ≤ d`, then the verifier's tensor-check value computed from
`yClaim` is the multilinear evaluation of the committed matrix at `r ++ r'`: no second commitment
of the matrix and no in-circuit hash of the blob. -/
theorem zoda_header_stage0_weld {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    {m d q kr kc : Nat} (G : LinearCode R m (2 ^ kr) d)
    (X : List Bool → List Bool → R) (r' r : List R) (hr' : r'.length = kr) (hr : r.length = kc)
    (Y GY : List (List R)) (g : List R) (yClaim : List Bool → R)
    (hYlen : Y.length = m) (hGYlen : GY.length = m)
    (hcomm : matVecMul GY g = G.encode (cubeVals kr (zodaPartialY kc X r)))
    (hmat_close : matDist Y GY < q)
    (hvec_close : vecDist (matVecMul Y g) (G.encode (cubeVals kr yClaim)) < q)
    (hq : 2 * q ≤ d) :
    cubeSum kr (fun i => mul (eqTensor r' i) (yClaim i)) =
      Dsig.Category.mle (r ++ r') (flatMatrix kc X) := by
  have hbind := zoda_matrix_vector_exact G Y GY g (cubeVals kr (zodaPartialY kc X r))
    (cubeVals kr yClaim) hYlen hGYlen (cubeVals_length _ _) (cubeVals_length _ _) hcomm
    hmat_close hvec_close hq
  have hpt := cubeVals_inj kr _ _ hbind
  rw [← (zoda_tensor_check_equals_mle_eval X r' r hr' hr).2]
  unfold zodaCheckLhs
  exact cubeSum_congr kr _ _ (fun i hi => by rw [hpt i hi])

/-- **The header is availability and the stage-0 opening at once.** Under the hypotheses of
`zoda_header_stage0_weld`: withholding escapes `Das128` sampling (312 row and 312 column samples
at rate 1/4 over `GF(2^320)`) with probability at most `2^-128`; the verifier's tensor-check value
is the batch matrix's multilinear evaluation; and the SemVM stage-0 table whose rows `[0, lDa)`
are the header's matrix and `[lDa, lTotal)` the trace folds to the sum of the two parts, so the
trace commitment covers only the trace rows. -/
theorem zoda_header_is_da_and_pcs {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    {m d q kr kc : Nat} (G : LinearCode R m (2 ^ kr) d)
    (X : List Bool → List Bool → R) (r' r : List R) (hr' : r'.length = kr) (hr : r.length = kc)
    (Y GY : List (List R)) (g : List R) (yClaim : List Bool → R)
    (hYlen : Y.length = m) (hGYlen : GY.length = m)
    (hcomm : matVecMul GY g = G.encode (cubeVals kr (zodaPartialY kc X r)))
    (hmat_close : matDist Y GY < q)
    (hvec_close : vecDist (matVecMul Y g) (G.encode (cubeVals kr yClaim)) < q)
    (hq : 2 * q ≤ d) (lDa lTotal : Nat) (hl : lDa ≤ lTotal) (rowVal : Nat → R) (rRow : List R) :
    zodaTotalErr 1024 256 312 1024 256 312 8 8 binExtCard ≤ Frac.twoNeg 128 ∧
    cubeSum kr (fun i => mul (eqTensor r' i) (yClaim i)) =
      Dsig.Category.mle (r ++ r') (flatMatrix kc X) ∧
    add (Dsig.Category.mle rRow (fun u => if bitsNat u < lDa then rowVal (bitsNat u) else zero))
        (Dsig.Category.mle rRow
          (fun u => if lDa ≤ bitsNat u ∧ bitsNat u < lTotal then rowVal (bitsNat u) else zero)) =
      Dsig.Category.mle rRow (fun u => if bitsNat u < lTotal then rowVal (bitsNat u) else zero) :=
  ⟨zoda_das_128_rate4_bound,
   zoda_header_stage0_weld G X r' r hr' hr Y GY g yClaim hYlen hGYlen hcomm hmat_close hvec_close hq,
   split_prefix_fold_equals_unified lDa lTotal hl rowVal rRow⟩

/-- Without the sampled check on the partial-evaluation vector, a prover that sends `5` for a
matrix of ones moves the stage-0 value from `1` to `5`. -/
#tooth tooth_unsampled_partial_vector_forges_stage0 :
    let X : List Bool → List Bool → Int := fun _ _ => 1
    cubeSum 1 (fun i => mul (eqTensor [(0 : Int)] i) ((fun _ => (5 : Int)) i)) = 5 ∧
    Dsig.Category.mle [(0 : Int), 0] (flatMatrix 1 X) = 1 := by
  decide

end ZodaHeader

#assert_std_axioms ZodaHeader.bytes_length ZodaHeader.bytes_injective cubeVals_inj
  zoda_header_stage0_weld zoda_header_is_da_and_pcs tooth_unsampled_partial_vector_forges_stage0

/-! ## 4. Committee hand-offs and round-bound release -/

section Handoff

/-- The number of `i < n` with `s i`: the size of a signer or holder set of a roster of `n`. -/
def cnt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, s => cnt n s + (if s n then 1 else 0)

theorem cnt_le : ∀ (n : Nat) (s : Nat → Bool), cnt n s ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, s => by
    have := cnt_le n s
    simp only [cnt]
    split <;> omega

theorem cnt_congr : ∀ (n : Nat) (s s' : Nat → Bool), (∀ i, i < n → s i = s' i) → cnt n s = cnt n s'
  | 0, _, _, _ => rfl
  | n + 1, s, s', h => by
    simp only [cnt]
    rw [cnt_congr n s s' (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem cnt_and_or : ∀ (n : Nat) (s t : Nat → Bool),
    cnt n (fun i => s i && t i) + cnt n (fun i => s i || t i) = cnt n s + cnt n t
  | 0, _, _ => rfl
  | n + 1, s, t => by
    have := cnt_and_or n s t
    simp only [cnt]
    rcases Bool.eq_false_or_eq_true (s n) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (t n) with h₂ | h₂ <;>
      simp only [h₁, h₂, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem cnt_split : ∀ (n : Nat) (s c : Nat → Bool),
    cnt n s ≤ cnt n (fun i => s i && !c i) + cnt n c
  | 0, _, _ => Nat.le_refl 0
  | n + 1, s, c => by
    have := cnt_split n s c
    simp only [cnt]
    rcases Bool.eq_false_or_eq_true (s n) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (c n) with h₂ | h₂ <;>
      simp only [h₁, h₂, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem exists_of_cnt_pos : ∀ (n : Nat) (s : Nat → Bool), 0 < cnt n s → ∃ i, i < n ∧ s i = true
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, s, h => by
    cases hs : s n with
    | true => exact ⟨n, Nat.lt_succ_self n, hs⟩
    | false =>
      simp only [cnt, hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨i, hi, hsi⟩ := exists_of_cnt_pos n s h
      exact ⟨i, Nat.lt_succ_of_lt hi, hsi⟩

/-- Two sets of at least `q` of `n` members, with at most `f` corrupt and `n + f + 1 ≤ 2q`, share
an honest member. -/
theorem quorum_honest_overlap (n q f : Nat) (A B C : Nat → Bool)
    (hA : q ≤ cnt n A) (hB : q ≤ cnt n B) (hC : cnt n C ≤ f) (hq : n + f + 1 ≤ 2 * q) :
    ∃ i, i < n ∧ A i = true ∧ B i = true ∧ C i = false := by
  have h1 := cnt_and_or n A B
  have h2 := cnt_le n (fun i => A i || B i)
  have h3 := cnt_split n (fun i => A i && B i) C
  obtain ⟨i, hi, hs⟩ := exists_of_cnt_pos n (fun i => A i && B i && !C i) (by omega)
  refine ⟨i, hi, ?_, ?_, ?_⟩ <;> revert hs <;> cases A i <;> cases B i <;> cases C i <;> simp

/-- A hand-off entry as the outgoing roster signs it. -/
structure HandoffEntry where
  instanceId : Nat
  epoch : Nat
  prevEntryDigest : Nat
  prevClosingBatchDigest : Nat
  membersRoot : Nat
  committeeSize : Nat
  faultBound : Nat
  quorum : Nat
  deriving DecidableEq, Repr

namespace HandoffEntry

/-- The signed bytes: every field. -/
def signedBytes (e : HandoffEntry) : List Nat :=
  [e.instanceId, e.epoch, e.prevEntryDigest, e.prevClosingBatchDigest, e.membersRoot,
   e.committeeSize, e.faultBound, e.quorum]

theorem signedBytes_injective (e₁ e₂ : HandoffEntry) (h : e₁.signedBytes = e₂.signedBytes) :
    e₁ = e₂ := by
  cases e₁; cases e₂
  simp only [signedBytes, List.cons.injEq] at h
  simp only [h]

/-- The roster's numbers are sound: two quorums share more than `faultBound` members. -/
abbrev NumbersSound (e : HandoffEntry) : Prop :=
  e.quorum ≤ e.committeeSize ∧ e.committeeSize + e.faultBound + 1 ≤ 2 * e.quorum

/-- The signed bytes without the roster's numbers. -/
def bytesNoNumbers (e : HandoffEntry) : List Nat :=
  [e.instanceId, e.epoch, e.prevEntryDigest, e.prevClosingBatchDigest, e.membersRoot]

/-- The signed bytes without the closing digest of the epoch before. -/
def bytesNoClosing (e : HandoffEntry) : List Nat :=
  [e.instanceId, e.epoch, e.prevEntryDigest, e.membersRoot, e.committeeSize, e.faultBound, e.quorum]

end HandoffEntry

/-- The threshold rule: the least `κ` with `n + f + 1 ≤ 2κ`. -/
def twoThirdsRule (n f : Nat) : Nat := (n + f + 2) / 2

theorem twoThirdsRule_sound (n f : Nat) (hf : f < n) :
    twoThirdsRule n f ≤ n ∧ n + f + 1 ≤ 2 * twoThirdsRule n f := by
  unfold twoThirdsRule; omega

theorem twoThirdsRule_mono {n n' f f' : Nat} (hn : n ≤ n') (hf : f ≤ f') :
    twoThirdsRule n f ≤ twoThirdsRule n' f' := by
  unfold twoThirdsRule; omega

/-- `sig e i e'`: member `i` of the roster of `e` is shown signing `e'`. It is a view of the
signatures a reader was shown (`shownBy`), not of every signature that would verify: one that
verifies exists on every entry, whether or not the member signed it. -/
abbrev SigView := HandoffEntry → Nat → HandoffEntry → Bool

/-- `verify e i e' σ`: the signature `σ` verifies as member `i` of the roster of `e` signing `e'`. -/
abbrev SigCheck (Sig : Type) := HandoffEntry → Nat → HandoffEntry → Sig → Bool

/-- The view of the signatures `shown`: member `i` of the roster of `e` signed `e'` by one of them. -/
def shownBy {Sig : Type} (verify : SigCheck Sig) (shown : List Sig) : SigView :=
  fun e i e' => shown.any (verify e i e')

/-- `corrupt e i`: member `i` of the roster of `e` is corrupt. -/
abbrev CorruptView := HandoffEntry → Nat → Bool

/-- `e'` is certified by the roster of `e`, counted under `e`'s own numbers. -/
abbrev Certified (sig : SigView) (e e' : HandoffEntry) : Prop :=
  e.quorum ≤ cnt e.committeeSize (sig e · e')

/-- `e'` is recorded as the successor of `e`. -/
def Follows (H : List Nat → Nat) (e e' : HandoffEntry) : Prop :=
  e'.instanceId = e.instanceId ∧ e'.epoch = e.epoch + 1 ∧ e'.prevEntryDigest = H e.signedBytes ∧
    e'.NumbersSound

/-- An honest member of a roster signs one successor of its entry, of the signatures `shown`: no two of
them verify as one honest member of a roster signing two different entries that follow it. Of every
signature that would verify it would be false, and so it would be of all entries: a key that has a seat in
two epochs signs the entry after each (`CommitteeHandoverProgram.tooth_a_key_of_two_epochs`). -/
def HonestOnce {Sig : Type} (H : List Nat → Nat) (verify : SigCheck Sig) (corrupt : CorruptView) (shown : List Sig) : Prop :=
  ∀ e i e₁ e₂ σ₁ σ₂, σ₁ ∈ shown → σ₂ ∈ shown → i < e.committeeSize → corrupt e i = false →
    Follows H e e₁ → Follows H e e₂ → verify e i e₁ σ₁ = true → verify e i e₂ σ₂ = true → e₁ = e₂

/-- The roster of `e` has at most its stated number of corrupt members. -/
abbrev RosterOk (corrupt : CorruptView) (e : HandoffEntry) : Prop :=
  cnt e.committeeSize (corrupt e) ≤ e.faultBound

/-- A light client's walk from its anchor: each entry follows the one before and is certified by
that one's roster. -/
inductive Walk (H : List Nat → Nat) (sig : SigView) : HandoffEntry → List HandoffEntry → Prop
  | nil (a : HandoffEntry) : Walk H sig a []
  | cons {a e : HandoffEntry} {rest : List HandoffEntry} :
      Follows H a e → Certified sig a e → Walk H sig e rest → Walk H sig a (e :: rest)

/-- **Walks from one anchor do not fork.** Two walks certified by the signatures `shown₁` and
`shown₂` they carry: if the anchor's numbers are sound, the rosters along the first keep within
their fault bounds, and no honest member is shown signing two hand-offs of one roster among those
signatures, the walks are one a prefix of the other. -/
theorem handoff_chain_from_anchor_unique {Sig : Type} (H : List Nat → Nat) (verify : SigCheck Sig)
    (corrupt : CorruptView) (shown₁ shown₂ : List Sig)
    (hhon : HonestOnce H verify corrupt (shown₁ ++ shown₂)) :
    ∀ (w₁ w₂ : List HandoffEntry) (a : HandoffEntry), a.NumbersSound → RosterOk corrupt a →
      (∀ e ∈ w₁, RosterOk corrupt e) → Walk H (shownBy verify shown₁) a w₁ →
      Walk H (shownBy verify shown₂) a w₂ → w₁ <+: w₂ ∨ w₂ <+: w₁
  | [], _, _, _, _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _, _, _, _, _ => Or.inr List.nil_prefix
  | e₁ :: r₁, e₂ :: r₂, a, hsound, hok, hoks, hw₁, hw₂ => by
    cases hw₁ with
    | cons hf₁ hc₁ hr₁ =>
      cases hw₂ with
      | cons hf₂ hc₂ hr₂ =>
        obtain ⟨i, hi, hs₁, hs₂, hci⟩ :=
          quorum_honest_overlap a.committeeSize a.quorum a.faultBound
            (shownBy verify shown₁ a · e₁) (shownBy verify shown₂ a · e₂)
            (corrupt a) hc₁ hc₂ hok hsound.2
        have hs₁' : shown₁.any (verify a i e₁) = true := hs₁
        have hs₂' : shown₂.any (verify a i e₂) = true := hs₂
        obtain ⟨σ₁, m₁, v₁⟩ := List.any_eq_true.mp hs₁'
        obtain ⟨σ₂, m₂, v₂⟩ := List.any_eq_true.mp hs₂'
        have heq : e₁ = e₂ := hhon a i e₁ e₂ σ₁ σ₂ (List.mem_append_left _ m₁)
          (List.mem_append_right _ m₂) hi hci hf₁ hf₂ v₁ v₂
        subst heq
        have ih := handoff_chain_from_anchor_unique H verify corrupt shown₁ shown₂ hhon r₁ r₂ e₁
          hf₁.2.2.2
          (hoks e₁ List.mem_cons_self) (fun e he => hoks e (List.mem_cons_of_mem _ he)) hr₁ hr₂
        rcases ih with h | h
        · exact Or.inl ((List.prefix_cons_inj e₁).2 h)
        · exact Or.inr ((List.prefix_cons_inj e₁).2 h)

/-- With the numbers left out of the signed bytes, every signature on one entry is a signature on
any entry that differs only in its numbers. -/
theorem certified_without_numbers_transfers (σ : HandoffEntry → Nat → List Nat → Bool)
    (a e₁ e₂ : HandoffEntry) (h : e₁.bytesNoNumbers = e₂.bytesNoNumbers) :
    (fun i => σ a i e₁.bytesNoNumbers) = (fun i => σ a i e₂.bytesNoNumbers) := by
  funext i; simp only [h]

/-- With the closing digest left out, a certificate on a hand-off after one history is a
certificate on the same hand-off after any other. -/
theorem certified_without_closing_transfers (σ : HandoffEntry → Nat → List Nat → Bool)
    (a e₁ e₂ : HandoffEntry) (h : e₁.bytesNoClosing = e₂.bytesNoClosing) :
    Certified (fun e i e' => σ e i e'.bytesNoClosing) a e₁ ↔
      Certified (fun e i e' => σ e i e'.bytesNoClosing) a e₂ := by
  simp only [Certified, h]

/-- The first `21` members of a roster. -/
def first21 : Nat → Bool := fun i => decide (i < 21)

/-- A toy digest for the teeth. -/
def toyDigest (l : List Nat) : Nat := l.foldl (fun h x => 31 * h + x) 0

/-- A roster of `100` with fault bound `33` that counts a fixed `21` signatures. -/
def fixedAnchor : HandoffEntry := ⟨7, 3, 0, 0, 0, 100, 33, 21⟩

/-- **A fixed count splits.** The roster grew to `100` with `21` corrupt members, within its fault
bound of `33`; under a fixed count of `21` the corrupt members alone certify two different
hand-offs, so two walks from one anchor fork. The rule gives `67`, which they cannot reach. -/
#tooth tooth_fixed_count_split_quorum :
    let e₁ : HandoffEntry := ⟨7, 4, toyDigest fixedAnchor.signedBytes, 11, 1, 100, 33, 67⟩
    let e₂ : HandoffEntry := ⟨7, 4, toyDigest fixedAnchor.signedBytes, 11, 2, 100, 33, 67⟩
    let sig : SigView := fun _ i _ => first21 i
    Walk toyDigest sig fixedAnchor [e₁] ∧ Walk toyDigest sig fixedAnchor [e₂] ∧ e₁ ≠ e₂ ∧
    RosterOk (fun _ => first21) fixedAnchor ∧ ¬ fixedAnchor.NumbersSound ∧
    twoThirdsRule 100 33 = 67 ∧ ¬ (67 ≤ cnt 100 first21) := by
  refine ⟨.cons ⟨rfl, rfl, rfl, by decide⟩ (by decide) (.nil _),
    .cons ⟨rfl, rfl, rfl, by decide⟩ (by decide) (.nil _), by decide, by decide, by decide,
    by decide, by decide⟩

/-- **Numbers outside the signed bytes.** The real roster (`100`, fault bound `33`, quorum `67`)
and a forged one (`31`, `10`, `21`) sign the same bytes; the forged numbers are sound on their
face, and the `21` corrupt members of the real roster reach the forged quorum but not the real
one. A roster that shrank below the count certifies nothing. -/
#tooth tooth_numbers_outside_signature_spoof :
    let eTrue : HandoffEntry := ⟨7, 4, 5, 11, 1, 100, 33, 67⟩
    let eFake : HandoffEntry := ⟨7, 4, 5, 11, 1, 31, 10, 21⟩
    eTrue.bytesNoNumbers = eFake.bytesNoNumbers ∧ eTrue ≠ eFake ∧ eFake.NumbersSound ∧
    eFake.quorum ≤ cnt eFake.committeeSize first21 ∧
    ¬ (eTrue.quorum ≤ cnt eTrue.committeeSize first21) ∧
    (∀ s : Nat → Bool, ¬ (21 ≤ cnt 15 s)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun s h => ?_⟩
  have := cnt_le 15 s
  omega

/-- **The closing digest outside the signed bytes.** Two hand-offs after different closing batches
sign the same bytes. -/
#tooth tooth_closing_digest_outside_signature :
    let e₁ : HandoffEntry := ⟨7, 4, 5, 11, 1, 100, 33, 67⟩
    let e₂ : HandoffEntry := ⟨7, 4, 5, 12, 1, 100, 33, 67⟩
    e₁.bytesNoClosing = e₂.bytesNoClosing ∧ e₁ ≠ e₂ ∧ e₁.signedBytes ≠ e₂.signedBytes := by
  decide

/-- A release share's tag. -/
structure ReleaseTag where
  instanceId : Nat
  height : Nat
  round : Nat
  batchDigest : Nat
  deriving DecidableEq, Repr

/-- `pc inst h r i`: the batch member `i` precommitted at `(inst, h, r)`; an honest member
precommits at most one batch per round, and its release share rides on that precommit. -/
abbrev Precommits := Nat → Nat → Nat → Nat → Option Nat

/-- The shares corrupt members hand out, for any tag. -/
abbrev AdvShares := ReleaseTag → Nat → Bool

/-- Member `i` has handed out a share for tag `T`. -/
def holds (corrupt : Nat → Bool) (pc : Precommits) (adv : AdvShares) (T : ReleaseTag) (i : Nat) :
    Bool :=
  if corrupt i then adv T i else decide (pc T.instanceId T.height T.round i = some T.batchDigest)

/-- The key of tag `T` opens: `t` of the `n` members handed out a share for exactly `T`. -/
abbrev Opens (n t : Nat) (corrupt : Nat → Bool) (pc : Precommits) (adv : AdvShares)
    (T : ReleaseTag) : Prop :=
  t ≤ cnt n (holds corrupt pc adv T)

/-- **Round-bound release.** With at most `f` corrupt of `n` and `n + f + 1 ≤ 2t`: a key that opens
for `(instanceId, height, round, batchDigest)` was opened by a precommit quorum of that one
round, at least `t - f` of whose members are honest and precommitted that batch at that round;
and no other batch opens at the same round. Shares from other rounds, heights or instances count
toward nothing. -/
theorem round_bound_release_blocks_cross_round_harvest (n t f : Nat) (corrupt : Nat → Bool)
    (pc : Precommits) (adv : AdvShares) (hC : cnt n corrupt ≤ f) (ht : n + f + 1 ≤ 2 * t)
    (T : ReleaseTag) (hT : Opens n t corrupt pc adv T) :
    t - f ≤ cnt n (fun i => !corrupt i &&
      decide (pc T.instanceId T.height T.round i = some T.batchDigest)) ∧
    ∀ b, Opens n t corrupt pc adv { T with batchDigest := b } → b = T.batchDigest := by
  constructor
  · have hs := cnt_split n (holds corrupt pc adv T) corrupt
    have hcg : cnt n (fun i => holds corrupt pc adv T i && !corrupt i) =
        cnt n (fun i => !corrupt i &&
          decide (pc T.instanceId T.height T.round i = some T.batchDigest)) :=
      cnt_congr n _ _ (fun i _ => by
        unfold holds; cases corrupt i <;> simp)
    unfold Opens at hT
    omega
  · intro b hb
    obtain ⟨i, _, h₁, h₂, hci⟩ :=
      quorum_honest_overlap n t f _ _ corrupt hT hb hC ht
    simp only [holds, hci, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h₁ h₂
    rw [h₁] at h₂
    exact (Option.some.inj h₂).symm

/-- A share tagged without the round: member `i` hands out a share for `(inst, h, b)` if it
precommitted `b` at any of the first `rounds` rounds. -/
def holdsRoundFree (rounds : Nat) (corrupt : Nat → Bool) (pc : Precommits)
    (adv : Nat → Nat → Nat → Nat → Bool) (inst h b i : Nat) : Bool :=
  if corrupt i then adv inst h b i
  else (List.range rounds).any fun r => decide (pc inst h r i = some b)

/-- Four validators, one corrupt (`f = 1`, `t = 3`). Round 0: member 0 precommits batch `7`,
members 1 and 2 batch `8`; round 1: member 1 precommits `7`, members 0 and 2 `8`. -/
def toyPrecommits : Precommits := fun _ _ r i =>
  if r = 0 then (if i = 0 then some 7 else if i ≤ 2 then some 8 else none)
  else if r = 1 then (if i = 1 then some 7 else if i ≤ 2 then some 8 else none)
  else none

/-- **A round-free tag harvests an undecided batch.** Batch `7` has two shares in each round (one
honest precommit and the corrupt member's), never the `3` that open it; with the round left out
of the tag, the honest shares of rounds 0 and 1 and the corrupt one add up to `3` and open it. -/
#tooth tooth_round_free_tag_harvests_undecided_batch :
    let corrupt : Nat → Bool := fun i => decide (i = 3)
    cnt 4 corrupt ≤ 1 ∧ 4 + 1 + 1 ≤ 2 * 3 ∧
    ¬ Opens 4 3 corrupt toyPrecommits (fun T i => decide (T.batchDigest = 7 ∧ i = 3)) ⟨0, 0, 0, 7⟩ ∧
    ¬ Opens 4 3 corrupt toyPrecommits (fun T i => decide (T.batchDigest = 7 ∧ i = 3)) ⟨0, 0, 1, 7⟩ ∧
    3 ≤ cnt 4 (holdsRoundFree 2 corrupt toyPrecommits (fun _ _ b i => decide (b = 7 ∧ i = 3)) 0 0 7) := by
  decide

end Handoff

#assert_std_axioms quorum_honest_overlap HandoffEntry.signedBytes_injective twoThirdsRule_sound
  handoff_chain_from_anchor_unique certified_without_numbers_transfers
  certified_without_closing_transfers tooth_fixed_count_split_quorum
  tooth_numbers_outside_signature_spoof tooth_closing_digest_outside_signature
  round_bound_release_blocks_cross_round_harvest tooth_round_free_tag_harvests_undecided_batch

/-! ## 5. Stakers' bonds: one-transaction attribution and the slash split -/

section OperatorBond

/-- The block with which a slot's winner answers for the slot. -/
structure SlotBlock where
  instanceId : Nat
  slot : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- A fast pre-confirmation: the staker promises digest `digest`, of the batch whose last block is in `slot`, at `(instanceId, seq)`. -/
structure Preconf where
  instanceId : Nat
  slot : Nat
  seq : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- That a block is certified as the `number`-th (`Samasika.Finality.Statement`): `name` is of the block and of all that were certified before it. -/
structure FinalBlock where
  instanceId : Nat
  number : Nat
  name : Nat
  deriving DecidableEq, Repr

/-- A statement under a staker's key. -/
inductive Signed where
  | block (b : SlotBlock)
  | preconf (p : Preconf)
  | final (f : FinalBlock)
  /-- A served ZODA strip: header, strip index, strip data. -/
  | strip (header strip data : Nat)
  deriving DecidableEq, Repr

/-- The evidence one transaction carries: what a staker signed. That it said nothing, or came late, is no evidence and has no name here. -/
inductive Fault where
  | twoBlocks (b₁ b₂ : SlotBlock)
  | equivocation (p₁ p₂ : Preconf)
  | twoFinals (f₁ f₂ : FinalBlock)
  /-- One promise, of a batch other than the one that settled. -/
  | brokenPreconf (p : Preconf)
  | zodaStrip (header strip data : Nat)

/-- What the judge reads from the chain. -/
structure ChainView where
  /-- The digest of the batch settled at `(instanceId, seq)`, where the vault still has it. -/
  settledDigest : Nat → Nat → Option Nat

/-- The judge: a function of one transaction's evidence, the staker's verification, the strip
check and the chain. -/
def judge (verify : Signed → Bool) (stripOk : Nat → Nat → Nat → Bool) (c : ChainView) :
    Fault → Bool
  | .twoBlocks b₁ b₂ =>
      verify (.block b₁) && verify (.block b₂) && decide (b₁.instanceId = b₂.instanceId) &&
        decide (b₁.slot = b₂.slot) && !decide (b₁.digest = b₂.digest)
  | .equivocation p₁ p₂ =>
      verify (.preconf p₁) && verify (.preconf p₂) && decide (p₁.instanceId = p₂.instanceId) &&
        decide (p₁.slot = p₂.slot ∨ p₁.seq = p₂.seq) && !decide (p₁.digest = p₂.digest)
  | .twoFinals f₁ f₂ =>
      verify (.final f₁) && verify (.final f₂) && decide (f₁.instanceId = f₂.instanceId) &&
        decide (f₁.number = f₂.number) && !decide (f₁.name = f₂.name)
  | .brokenPreconf p =>
      verify (.preconf p) &&
        (match c.settledDigest p.instanceId p.seq with
         | none => false
         | some d => !decide (d = p.digest))
  | .zodaStrip h j x => verify (.strip h j x) && !stripOk h j x

/-- An honest staker: one block for a slot, one certified block for a number, one digest for a slot and for an `(instanceId, seq)`, of the batch that settles there if one
does (`BlindSequencing.promise_of_the_lock_is_kept` is how it can know), and only strips that open. Nothing is asked of it when it says
nothing. `log` is what its key signed. -/
structure HonestStaker (log : List Signed) (stripOk : Nat → Nat → Nat → Bool) (c : ChainView) :
    Prop where
  block_once : ∀ b₁ b₂, Signed.block b₁ ∈ log → Signed.block b₂ ∈ log →
    b₁.instanceId = b₂.instanceId → b₁.slot = b₂.slot → b₁.digest = b₂.digest
  preconf_once : ∀ p₁ p₂, Signed.preconf p₁ ∈ log → Signed.preconf p₂ ∈ log →
    p₁.instanceId = p₂.instanceId → p₁.slot = p₂.slot ∨ p₁.seq = p₂.seq → p₁.digest = p₂.digest
  final_once : ∀ f₁ f₂, Signed.final f₁ ∈ log → Signed.final f₂ ∈ log →
    f₁.instanceId = f₂.instanceId → f₁.number = f₂.number → f₁.name = f₂.name
  preconf_kept : ∀ p d, Signed.preconf p ∈ log → c.settledDigest p.instanceId p.seq = some d → d = p.digest
  strips_ok : ∀ h j x, Signed.strip h j x ∈ log → stripOk h j x = true

/-- **An honest staker is convicted only through a forgery.** Every fault the judge accepts
against it names a statement that verifies under its key and that it never signed. -/
theorem honest_staker_convicted_only_by_forgery (log : List Signed) (verify : Signed → Bool)
    (stripOk : Nat → Nat → Nat → Bool) (c : ChainView) (hh : HonestStaker log stripOk c)
    (F : Fault) (hj : judge verify stripOk c F = true) :
    ∃ m, verify m = true ∧ m ∉ log := by
  cases F with
  | twoBlocks b₁ b₂ =>
    simp only [judge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hj
    obtain ⟨⟨⟨⟨hv₁, hv₂⟩, hi⟩, hs⟩, hd⟩ := hj
    by_cases h₁ : Signed.block b₁ ∈ log
    · by_cases h₂ : Signed.block b₂ ∈ log
      · exact absurd (hh.block_once b₁ b₂ h₁ h₂ hi hs) hd
      · exact ⟨_, hv₂, h₂⟩
    · exact ⟨_, hv₁, h₁⟩
  | equivocation p₁ p₂ =>
    simp only [judge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hj
    obtain ⟨⟨⟨⟨hv₁, hv₂⟩, hi⟩, hs⟩, hd⟩ := hj
    by_cases h₁ : Signed.preconf p₁ ∈ log
    · by_cases h₂ : Signed.preconf p₂ ∈ log
      · exact absurd (hh.preconf_once p₁ p₂ h₁ h₂ hi hs) hd
      · exact ⟨_, hv₂, h₂⟩
    · exact ⟨_, hv₁, h₁⟩
  | twoFinals f₁ f₂ =>
    simp only [judge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hj
    obtain ⟨⟨⟨⟨hv₁, hv₂⟩, hi⟩, hs⟩, hd⟩ := hj
    by_cases h₁ : Signed.final f₁ ∈ log
    · by_cases h₂ : Signed.final f₂ ∈ log
      · exact absurd (hh.final_once f₁ f₂ h₁ h₂ hi hs) hd
      · exact ⟨_, hv₂, h₂⟩
    · exact ⟨_, hv₁, h₁⟩
  | brokenPreconf p =>
    simp only [judge, Bool.and_eq_true] at hj
    refine ⟨_, hj.1, fun hm => ?_⟩
    have hd := hj.2
    split at hd
    · cases hd
    · next d hs => simp [hh.preconf_kept p d hm hs] at hd
  | zodaStrip h j x =>
    simp only [judge, Bool.and_eq_true, Bool.not_eq_true'] at hj
    by_cases hm : Signed.strip h j x ∈ log
    · rw [hh.strips_ok h j x hm] at hj; simp at hj
    · exact ⟨_, hj.1, hm⟩

/-- **A slot may have two winners**, and the chain takes one's block. A rule that convicts whoever signed another block for the slot than the one that
settled takes the bond of the other, who signed once; the judge convicts it of nothing. -/
#tooth tooth_the_other_winner_did_nothing_wrong :
    let mine : SlotBlock := ⟨0, 5, 7⟩
    let settledInSlot : Nat → Option Nat := fun s => if s = 5 then some 9 else none
    let bySlot (b : SlotBlock) : Bool := settledInSlot b.slot != some b.digest && (settledInSlot b.slot).isSome
    bySlot mine = true ∧ ∀ (c : ChainView) (F : Fault), judge (fun m => decide (m = .block mine)) (fun _ _ _ => true) c F = false := by
  refine ⟨by decide, fun c F => ?_⟩
  cases F with
  | twoBlocks b₁ b₂ =>
    simp only [judge, Signed.block.injEq]
    by_cases h₁ : b₁ = ⟨0, 5, 7⟩ <;> by_cases h₂ : b₂ = ⟨0, 5, 7⟩ <;> simp [h₁, h₂]
  | _ => simp [judge]

/-- The digests of settled batches as the vault keeps them: that of batch `seq` at place `seq % N`. -/
structure History where
  next : Nat
  slot : Nat → Nat

/-- Batch `next` settles, with digest `d`. -/
def History.settle (N : Nat) (h : History) (d : Nat) : History :=
  ⟨h.next + 1, fun i => if i = h.next % N then d else h.slot i⟩

/-- What the vault has of batch `seq`. -/
def History.at (N : Nat) (h : History) (seq : Nat) : Option Nat :=
  if seq < h.next ∧ h.next - seq ≤ N then some (h.slot (seq % N)) else none

/-- The history of a vault that settled `ds` in their order. -/
def History.of (N : Nat) (ds : List Nat) : History := ds.foldl (History.settle N) ⟨0, fun _ => 0⟩

/-- **The vault has the last `N` digests, each at its number**, and says nothing of an older one. -/
theorem History.at_settled {N : Nat} (ds : List Nat) (seq : Nat) :
    (History.of N ds).at N seq = if ds.length - seq ≤ N then ds[seq]? else none := by
  have run : ∀ (es pre : List Nat) (h : History), h.next = pre.length →
      (∀ s, s < pre.length → pre.length - s ≤ N → pre[s]? = some (h.slot (s % N))) →
      (es.foldl (History.settle N) h).next = (pre ++ es).length ∧
        ∀ s, s < (pre ++ es).length → (pre ++ es).length - s ≤ N →
          (pre ++ es)[s]? = some ((es.foldl (History.settle N) h).slot (s % N)) := by
    intro es
    induction es with
    | nil => intro pre h hn hs; rw [List.append_nil]; exact ⟨hn, hs⟩
    | cons d es ih =>
      intro pre h hn hs
      have := ih (pre ++ [d]) (h.settle N d) (by simp [History.settle, hn]) fun s lt near => by
        simp only [List.length_append, List.length_singleton] at lt near
        by_cases e : s = pre.length
        · subst e; simp [History.settle, hn]
        · have ne : s % N ≠ h.next % N := fun e' => by
            have dvd := Nat.sub_mod_eq_zero_of_mod_eq (hn ▸ e'.symm)
            have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero dvd)
            omega
          rw [List.getElem?_append_left (by omega), hs s (by omega) (by omega)]
          simp [History.settle, ne]
      simpa using this
  obtain ⟨hn, hs⟩ := run ds [] ⟨0, fun _ => 0⟩ rfl (by simp)
  simp only [List.nil_append] at hn hs
  unfold History.at
  rw [show (History.of N ds).next = ds.length from hn]
  by_cases lt : seq < ds.length
  · by_cases near : ds.length - seq ≤ N
    · rw [ite_eq_left ⟨lt, near⟩, ite_eq_left near, hs seq lt near]; rfl
    · rw [ite_eq_right (fun h => near h.2), ite_eq_right near]
  · rw [ite_eq_right (fun h => lt h.1), List.getElem?_eq_none (by omega)]; simp

/-- **One broken promise convicts**, for as long as fewer than `N` batches settled after it: `ds` are the digests that the
instance settled, and the operator signed another at `p.seq`. -/
theorem broken_promise_is_convicted {N : Nat} (verify : Signed → Bool) (stripOk : Nat → Nat → Nat → Bool)
    (c : ChainView) (ds : List Nat) (p : Preconf) (d : Nat) (signed : verify (.preconf p) = true)
    (vault : c.settledDigest p.instanceId p.seq = (History.of N ds).at N p.seq) (settled : ds[p.seq]? = some d)
    (near : ds.length - p.seq ≤ N) (broken : d ≠ p.digest) : judge verify stripOk c (.brokenPreconf p) = true := by
  rw [History.at_settled, ite_eq_left near, settled] at vault
  simp [judge, signed, vault, broken]

/-- **Two promises convict nobody who makes one.** A staker promises `7` at `(0, 0)` and settles `9`: no pair of what it
signed conflicts, and the one promise convicts it. -/
#tooth tooth_one_promise_is_broken_for_free :
    let log : List Signed := [.preconf ⟨0, 1, 0, 7⟩]
    let c : ChainView := ⟨fun _ => (History.of 256 [9]).at 256⟩
    (∀ p₁ p₂, judge (fun m => decide (m ∈ log)) (fun _ _ _ => true) c (.equivocation p₁ p₂) = false) ∧
      judge (fun m => decide (m ∈ log)) (fun _ _ _ => true) c (.brokenPreconf ⟨0, 1, 0, 7⟩) = true := by
  refine ⟨fun p₁ p₂ => ?_, by decide⟩
  simp only [judge, List.mem_singleton, Signed.preconf.injEq]
  by_cases h₁ : p₁ = ⟨0, 1, 0, 7⟩ <;> by_cases h₂ : p₂ = ⟨0, 1, 0, 7⟩ <;> simp [h₁, h₂]

/-- **The last digest alone is no evidence for long**: the operator settles one more batch, and a vault that keeps one digest has
forgotten the one it broke its promise with. -/
#tooth tooth_one_digest_is_soon_overwritten :
    (History.of 1 [9]).at 1 0 = some 9 ∧ (History.of 1 [9, 8]).at 1 0 = none ∧ (History.of 256 [9, 8]).at 256 0 = some 9 := by
  decide

/-- A staker's bond. -/
structure Bond where
  bonded : Nat
  unbonding : Nat

/-- A slash takes the bonded and the unbonding stake. -/
def Bond.slashable (b : Bond) : Nat := b.bonded + b.unbonding

/-- The burned part of a slash of `s`. -/
def burnOf (s : Nat) : Nat := s - s / 10

/-- The bounty part of a slash of `s`. -/
def bountyOf (s : Nat) : Nat := s / 10

/-- The split is exact, the burn is at least nine tenths, the bounty at most one tenth. -/
theorem slash_split (s : Nat) :
    burnOf s + bountyOf s = s ∧ 9 * s ≤ 10 * burnOf s ∧ 10 * bountyOf s ≤ s := by
  unfold burnOf bountyOf; omega

/-- What a convicted cheater loses for good after `recovered` comes back to it. -/
def netLoss (s recovered : Nat) : Nat := s - recovered

/-- The capacity law: the in-flight pre-confirmation value at risk is covered by the audit
probability (basis points) times what a convicted cheater loses for good. -/
abbrev CapacityLaw (vaR pAuditBps : Nat) (b : Bond) (recovered : Nat) : Prop :=
  10000 * vaR ≤ pAuditBps * netLoss b.slashable recovered

/-- **Deterrence.** Under the capacity law, cheating for a gain within the value at risk has
nonpositive expected value: `gain ≤ pAudit · netLoss`. -/
theorem operator_bond_deterrence (vaR gain pAuditBps recovered : Nat) (b : Bond)
    (hlaw : CapacityLaw vaR pAuditBps b recovered) (hgain : gain ≤ vaR) :
    10000 * gain ≤ pAuditBps * netLoss b.slashable recovered :=
  Nat.le_trans (Nat.mul_le_mul_left 10000 hgain) hlaw

/-- When no bounty can reach the cheater, the law is `VaR ≤ pAudit · (bonded + unbonding)`. -/
theorem capacity_law_no_recovery (vaR pAuditBps : Nat) (b : Bond) :
    CapacityLaw vaR pAuditBps b 0 ↔ 10000 * vaR ≤ pAuditBps * (b.bonded + b.unbonding) := by
  simp [CapacityLaw, netLoss, Bond.slashable]

/-- When the cheater can file its own evidence and take the bounty, the law on the burn suffices:
`VaR ≤ pAudit · burn` covers every recovery up to the tenth. -/
theorem capacity_law_on_burn (vaR pAuditBps recovered : Nat) (b : Bond)
    (hlaw : 10000 * vaR ≤ pAuditBps * burnOf b.slashable) (hr : recovered ≤ bountyOf b.slashable) :
    CapacityLaw vaR pAuditBps b recovered := by
  refine Nat.le_trans hlaw (Nat.mul_le_mul_left pAuditBps ?_)
  unfold netLoss burnOf bountyOf at *
  omega

/-- **A 50/50 open bounty returns half.** A cheater slashed `100` that files its own evidence
keeps `50` under an even split and `10` under the 90/10 split; a gain of `60` is deterred by the
one and profitable under the other. -/
#tooth tooth_open_bounty_5050_recovers_half :
    netLoss 100 (100 / 2) = 50 ∧ netLoss 100 (bountyOf 100) = 90 ∧
    10000 * 60 ≤ 10000 * netLoss 100 (bountyOf 100) ∧ ¬ (10000 * 60 ≤ 10000 * netLoss 100 (100 / 2)) := by
  decide

/-- **The full-bond law is not enough when the cheater can be its own finder.** A bond of `100`,
certain audit and `100` at risk satisfy `VaR ≤ pAudit · (bonded + unbonding)`; a cheater that
files its own evidence loses `90` for a gain of `100`. -/
#tooth tooth_full_bond_law_with_self_finder_profits :
    let b : Bond := ⟨100, 0⟩
    CapacityLaw 100 10000 b 0 ∧ ¬ (10000 * 100 ≤ 10000 * netLoss b.slashable (bountyOf b.slashable)) := by
  decide

end OperatorBond

#assert_std_axioms honest_staker_convicted_only_by_forgery tooth_the_other_winner_did_nothing_wrong
  History.at_settled broken_promise_is_convicted tooth_one_promise_is_broken_for_free tooth_one_digest_is_soon_overwritten
  slash_split operator_bond_deterrence capacity_law_no_recovery capacity_law_on_burn
  tooth_open_bounty_5050_recovers_half tooth_full_bond_law_with_self_finder_profits

end PanZk.Zkvm.FractalSolanaSquared
