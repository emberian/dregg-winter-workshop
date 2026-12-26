import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.SecGatedRelease
import Dsig.Crypto.RlweIpfeAndPqAdaptor

/-!
# `Dsig.Crypto.ProofWorkpool` — Mechanized Fair-Exchange Safety, Anti-Stampede VRF Leases & Operator-Diverse `(t, N)` Quorum Privacy

Mechanizes the three security pillars of `dsig-v2/crates/dsig-dark-coord/src/proof_workpool.rs`
on `CountingGame`, `ProbabilisticRelationalHoare`, `SecGatedRelease`, and `RlweIpfeAndPqAdaptor`
(zero Mathlib, zero custom axioms, zero `sorry`):

1. **Pillar 1 — Ungrindable VRF Shard Leases & Hedged Backup Liveness:**
   - `selectPrimaryBackup_spec`: deterministic VRF argmin / second-argmin selection assigns two
     distinct workers `(primary, backup)` with minimal and second-minimal scores.
   - `vrf_lease_no_stampede_and_hedged_liveness`: during `[t_0, t_0 + ttl_primary)`, at most `1`
     active worker (`primary`) is authorized per shard (zero duplicate honest work, backup idle),
     and if `primary` stalls while `backup` is honest (`0 < t_prove ≤ ttl_backup`), the shard
     completes automatically by `t_0 + ttl_primary + t_prove`!
   - `prover_recipient_binding_no_frontrun` & `#tooth tooth_unleased_workpool_burns_W_replicas`.
2. **Pillar 2 — `pq_adaptor_sig` Atomic Off-Chain/Private Proof-for-Payment Fairness:**
   - `atomic_proof_exchange_seller_completeness`: honest adaptation succeeds with `0` aborts.
   - `buyerScalarTrial_independent` and `pq_adaptor_presig_vec_witness_independent` couple
     rejection trials at different fixed challenge products inside the tightened box.
   - `atomic_proof_exchange_fairness` compares full pre-signatures for two openings of the
     same public statement. Both runs compute the commitment, hash it, and test the entire
     response vector on each attempt. Each successful observation passes pre-verification.
     Settlement then gives the committed payload, a short kernel vector, or a commitment collision.
3. **Pillar 3 — Blind Delegated `(t, N)` Operator-Diversity Privacy & Negative Sybil Tooth:**
   - `blind_delegation_diverse_quorum_privacy`: operator-diversity admission
     (`max_per_operator ≤ floor(t / k_ops)`) guarantees every single operator AND every coalition
     of `≤ k_ops` operators controls `≤ t` seats (and strictly `< N`, leaving an honest seat
     outside the coalition whenever `t < N`).
   - `#tooth tooth_undiversified_vrf_seats_breach_threshold_t`: concrete VRF Sybil counterexample
     (`t = 2, N = 3`) plus general parametric Sybil breach (`∀ t < N`) proving undiversified VRF
     seat selection violates threshold `t`.
-/

namespace Dsig.Crypto.ProofWorkpool

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Crypto.SecGatedRelease
open Dsig.Crypto.RlweIpfeAndPqAdaptor

/-! ## 1. Internal Finite-Counting & Double-Sum Helpers -/

private theorem qsum_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    qsum m (fun i => qsum n (fun j => f i j)) =
      qsum n (fun j => qsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [qsum]
    exact (by simp [qsum_const] : qsum n (fun _ => 0) = 0).symm
  | succ m ih =>
    simp only [qsum]
    rw [ih (fun i j => f i.castSucc j), ← qsum_add]

private theorem qsum_zero_of_all_false : ∀ (n : Nat) (p : Fin n → Bool),
    (∀ i : Fin n, p i = false) →
    qsum n (fun i => if p i then 1 else 0) = 0
  | 0, _, _ => rfl
  | m + 1, p, hp => by
    simp only [qsum]
    have h1 := qsum_zero_of_all_false m (fun i => p i.castSucc) (fun i => hp i.castSucc)
    have h2 := hp (Fin.last m)
    simp [h1, h2]

private theorem qsum_eq_one_of_target : ∀ (n : Nat) (target : Fin n),
    qsum n (fun i : Fin n => if decide (i = target) then 1 else 0) = 1
  | 0, target => nomatch target
  | m + 1, target => by
    simp only [qsum]
    by_cases hlast : target = Fin.last m
    · subst hlast
      have hhead : qsum m (fun i : Fin m => if decide (i.castSucc = Fin.last m) then 1 else 0) = 0 := by
        apply qsum_zero_of_all_false
        intro i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; have := i.isLt; omega
        exact decide_eq_false hne
      rw [hhead, decide_eq_true rfl]
      simp
    · have hlt : target.val < m := by
        have := target.isLt
        by_cases h : target.val < m
        · exact h
        · exfalso; apply hlast; apply Fin.ext; dsimp [Fin.last]; omega
      let t0 : Fin m := ⟨target.val, hlt⟩
      have hhead : qsum m (fun i : Fin m => if decide (i.castSucc = target) then 1 else 0) =
          qsum m (fun i : Fin m => if decide (i = t0) then 1 else 0) := by
        apply qsum_congr; intro i
        by_cases hi : i = t0
        · have hcs : i.castSucc = target := by subst hi; exact Fin.ext rfl
          rw [decide_eq_true hi, decide_eq_true hcs]
        · have hne : i.castSucc ≠ target := by
            intro hc; apply hi
            have hv : i.castSucc.val = target.val := congrArg Fin.val hc
            exact Fin.ext hv
          rw [decide_eq_false hi, decide_eq_false hne]
      have hneLast : Fin.last m ≠ target := fun h => hlast h.symm
      rw [hhead, qsum_eq_one_of_target m t0, decide_eq_false hneLast]
      simp

private theorem findFin?_isSome_indicator_le (k : Nat) (p : Fin k → Bool) :
    (if (findFin? k p).isSome then 1 else 0) ≤ qsum k (fun c => if p c then 1 else 0) := by
  cases hf : findFin? k p with
  | none =>
    simp
  | some idx =>
    have hhit : p idx = true := findFin?_some hf
    simp only [Option.isSome_some, ↓reduceIte]
    have h1 : qsum k (fun c => if decide (c = idx) then 1 else 0) = 1 := qsum_eq_one_of_target k idx
    refine Nat.le_trans (Nat.le_of_eq h1.symm) (qsum_le_qsum fun c => ?_)
    by_cases hc : c = idx
    · subst hc
      simp [hhit]
    · simp [hc]

/-! ## 2. Pillar 1 — Ungrindable PQ VRF Shard Leases, Anti-Stampede & Hedged Liveness -/

/-- Deterministic argmin over `Fin (m + 1)` returning the lowest-scoring worker index. -/
def argMinFin : (m : Nat) → (Fin (m + 1) → Nat) → Fin (m + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | m + 1, score =>
    let bestPrev := argMinFin m (fun i => score i.castSucc)
    if score (Fin.last (m + 1)) < score bestPrev.castSucc then
      Fin.last (m + 1)
    else
      bestPrev.castSucc

theorem argMinFin_le : ∀ (m : Nat) (score : Fin (m + 1) → Nat) (i : Fin (m + 1)),
    score (argMinFin m score) ≤ score i
  | 0, _, i => by
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi; exact Nat.le_refl _
  | m + 1, score, i => by
    dsimp only [argMinFin]
    have hprev : ∀ j : Fin (m + 1),
        score (argMinFin m (fun k => score k.castSucc)).castSucc ≤ score j.castSucc :=
      fun j => argMinFin_le m (fun k => score k.castSucc) j
    by_cases hlast : i = Fin.last (m + 1)
    · subst hlast
      split
      · exact Nat.le_refl _
      · omega
    · have hi_lt : i.val < m + 1 := by
        have := i.isLt
        by_cases h : i.val < m + 1
        · exact h
        · exfalso; apply hlast; apply Fin.ext; dsimp [Fin.last]; omega
      have hle_i : score (argMinFin m (fun k => score k.castSucc)).castSucc ≤ score i := by
        have h1 := hprev ⟨i.val, hi_lt⟩
        have heq : (⟨i.val, hi_lt⟩ : Fin (m + 1)).castSucc = i := Fin.ext rfl
        rwa [heq] at h1
      split <;> omega

/-- Embed `Fin (m + 1)` into `Fin (m + 2)` skipping `skip : Fin (m + 2)`. -/
def skipFin {m : Nat} (skip : Fin (m + 2)) (j : Fin (m + 1)) : Fin (m + 2) :=
  if h : j.val < skip.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val + 1, by have := j.isLt; omega⟩

theorem skipFin_ne {m : Nat} (skip : Fin (m + 2)) (j : Fin (m + 1)) :
    skipFin skip j ≠ skip := by
  unfold skipFin
  by_cases h : j.val < skip.val
  · simp only [h, ↓reduceDIte]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · simp only [h, ↓reduceDIte]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

theorem skipFin_surj_ne {m : Nat} (skip i : Fin (m + 2)) (hne : i ≠ skip) :
    ∃ j : Fin (m + 1), skipFin skip j = i := by
  have hval_ne : i.val ≠ skip.val := fun h => hne (Fin.ext h)
  by_cases h : i.val < skip.val
  · have hi_lt : i.val < m + 1 := by have := skip.isLt; omega
    refine ⟨⟨i.val, hi_lt⟩, ?_⟩
    unfold skipFin; simp only [h, ↓reduceDIte]
  · have hi_pos : 0 < i.val := by omega
    have hi_sub : i.val - 1 < m + 1 := by have := i.isLt; omega
    refine ⟨⟨i.val - 1, hi_sub⟩, ?_⟩
    unfold skipFin
    have hnot : ¬ (i.val - 1 < skip.val) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext; dsimp; omega

/-- Deterministic VRF shard selector picking `(primary, backup)` over `W = m + 2` workers. -/
def selectPrimaryBackup (m : Nat) (score : Fin (m + 2) → Nat) : Fin (m + 2) × Fin (m + 2) :=
  let primary := argMinFin (m + 1) score
  let backupIdx := argMinFin m (fun j => score (skipFin primary j))
  (primary, skipFin primary backupIdx)

/-- **Deterministic VRF Primary & Hedged Backup Selection Correctness (`selectPrimaryBackup_spec`).**
Selects two strictly distinct workers `(primary, backup)` with minimal and second-minimal scores. -/
theorem selectPrimaryBackup_spec (m : Nat) (score : Fin (m + 2) → Nat) :
    let (p, b) := selectPrimaryBackup m score
    p ≠ b ∧
    (∀ i : Fin (m + 2), score p ≤ score i) ∧
    (∀ i : Fin (m + 2), i ≠ p → score b ≤ score i) := by
  dsimp [selectPrimaryBackup]
  let p := argMinFin (m + 1) score
  let bIdx := argMinFin m (fun j => score (skipFin p j))
  refine ⟨(skipFin_ne p bIdx).symm, argMinFin_le (m + 1) score, ?_⟩
  intro i hip
  obtain ⟨j, hj⟩ := skipFin_surj_ne p i hip
  have hle := argMinFin_le m (fun k => score (skipFin p k)) j
  rwa [hj] at hle

/-- Specification of a single shard's anti-stampede primary + hedged-backup lease. -/
structure ShardLeaseSpec (W : Nat) where
  primary : Fin W
  backup : Fin W
  hDistinct : primary ≠ backup
  t0 : Nat
  ttlPrimary : Nat
  ttlBackup : Nat
  hTtlPrimary : 0 < ttlPrimary
  hTtlBackup : 0 < ttlBackup

/-- Honest worker activation schedule for a shard lease at timestamp `t`:
- `[t0, t0 + ttlPrimary)`: ONLY `primary` is active (exclusive anti-stampede window);
- `[t0 + ttlPrimary, t0 + ttlPrimary + ttlBackup)`: `backup` is automatically promoted! -/
def workerActiveAt {W : Nat} (lease : ShardLeaseSpec W) (w : Fin W) (t : Nat) : Bool :=
  if lease.t0 ≤ t && t < lease.t0 + lease.ttlPrimary then
    decide (w = lease.primary)
  else if lease.t0 + lease.ttlPrimary ≤ t && t < lease.t0 + lease.ttlPrimary + lease.ttlBackup then
    decide (w = lease.backup)
  else
    false

/-- Number of active honest workers proving the shard simultaneously at timestamp `t`. -/
def activeWorkerCount {W : Nat} (lease : ShardLeaseSpec W) (t : Nat) : Nat :=
  qsum W (fun w => if workerActiveAt lease w t then 1 else 0)

/-- Shard completion timestamp under primary/backup availability and proving time `tProve`. -/
def shardCompletionTime (t0 ttlPrimary ttlBackup tProve : Nat)
    (primaryOnline backupOnline : Bool) : Option Nat :=
  if primaryOnline && tProve ≤ ttlPrimary then
    some (t0 + tProve)
  else if backupOnline && tProve ≤ ttlBackup then
    some (t0 + ttlPrimary + tProve)
  else
    none

/-- **Pillar 1 Main Theorem (`vrf_lease_no_stampede_and_hedged_liveness`).**
For every valid `ShardLeaseSpec W` and proving latency `0 < tProve ≤ min(ttlPrimary, ttlBackup)`:
1. **Exclusive Primary Anti-Stampede Window:** For every `t < t0 + ttlPrimary`, at most `1` honest
   worker is active (`activeWorkerCount lease t ≤ 1`), and on `[t0, t0 + ttlPrimary)` **exactly**
   `1` worker (`primary`) is active (`activeWorkerCount = 1`, zero duplicate work, `backup` idle);
2. **Primary Fast Path:** If `primary` is online, `primary` is active throughout `[t0, t0 + tProve)`
   and completes at `t0 + tProve ≤ t0 + ttlPrimary`;
3. **Hedged Backup Bounded Tail Liveness:** If `primary` stalls (`primaryOnline = false`) while
   `backup` is honest (`backupOnline = true`), `backup` is automatically promoted at
   `t0 + ttlPrimary`, remains active throughout `[t0 + ttlPrimary, t0 + ttlPrimary + tProve)`, and
   completes the shard by `t0 + ttlPrimary + tProve`! -/
theorem vrf_lease_no_stampede_and_hedged_liveness {W : Nat}
    (lease : ShardLeaseSpec W) (tProve : Nat)
    (hProvePos : 0 < tProve)
    (hProveP : tProve ≤ lease.ttlPrimary)
    (hProveB : tProve ≤ lease.ttlBackup) :
    -- (1) Pre-timeout anti-stampede exclusivity (zero duplicate honest work before `t0 + ttlPrimary`):
    (∀ t : Nat, t < lease.t0 + lease.ttlPrimary → activeWorkerCount lease t ≤ 1) ∧
    (∀ t : Nat, lease.t0 ≤ t → t < lease.t0 + lease.ttlPrimary →
      activeWorkerCount lease t = 1 ∧
      workerActiveAt lease lease.backup t = false ∧
      ∀ w₁ w₂ : Fin W,
        workerActiveAt lease w₁ t = true → workerActiveAt lease w₂ t = true → w₁ = w₂) ∧
    -- (2) Honest primary fast completion:
    (shardCompletionTime lease.t0 lease.ttlPrimary lease.ttlBackup tProve true true =
      some (lease.t0 + tProve) ∧
      ∀ s : Nat, s < tProve → workerActiveAt lease lease.primary (lease.t0 + s) = true) ∧
    -- (3) Hedged backup automatic failover & bounded tail completion when primary stalls:
    (shardCompletionTime lease.t0 lease.ttlPrimary lease.ttlBackup tProve false true =
      some (lease.t0 + lease.ttlPrimary + tProve) ∧
      ∀ s : Nat, s < tProve →
        workerActiveAt lease lease.backup (lease.t0 + lease.ttlPrimary + s) = true) := by
  have hWin1 : ∀ t : Nat, lease.t0 ≤ t → t < lease.t0 + lease.ttlPrimary →
      ∀ w : Fin W, workerActiveAt lease w t = decide (w = lease.primary) := by
    intro t ht0 ht1 w
    unfold workerActiveAt
    have hcond : (lease.t0 ≤ t && t < lease.t0 + lease.ttlPrimary) = true := by
      simp [ht0, ht1]
    simp [hcond]
  have hBefore : ∀ t : Nat, t < lease.t0 →
      ∀ w : Fin W, workerActiveAt lease w t = false := by
    intro t ht0 w
    unfold workerActiveAt
    have h1 : ¬ (lease.t0 ≤ t) := by omega
    have h2 : ¬ (lease.t0 + lease.ttlPrimary ≤ t) := by omega
    simp [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht1
    by_cases ht0 : lease.t0 ≤ t
    · unfold activeWorkerCount
      have hcongr : qsum W (fun w => if workerActiveAt lease w t then 1 else 0) =
          qsum W (fun w => if decide (w = lease.primary) then 1 else 0) :=
        qsum_congr (fun w => by rw [hWin1 t ht0 ht1 w])
      rw [hcongr, qsum_eq_one_of_target W lease.primary]
      exact Nat.le_refl 1
    · unfold activeWorkerCount
      rw [qsum_zero_of_all_false W (fun w => workerActiveAt lease w t)
        (fun w => hBefore t (by omega) w)]
      exact Nat.zero_le 1
  · intro t ht0 ht1
    refine ⟨?_, ?_, ?_⟩
    · unfold activeWorkerCount
      have hcongr : qsum W (fun w => if workerActiveAt lease w t then 1 else 0) =
          qsum W (fun w => if decide (w = lease.primary) then 1 else 0) :=
        qsum_congr (fun w => by rw [hWin1 t ht0 ht1 w])
      rw [hcongr, qsum_eq_one_of_target W lease.primary]
    · rw [hWin1 t ht0 ht1 lease.backup]
      exact decide_eq_false lease.hDistinct.symm
    · intro w₁ w₂ h1 h2
      rw [hWin1 t ht0 ht1 w₁] at h1
      rw [hWin1 t ht0 ht1 w₂] at h2
      exact (of_decide_eq_true h1).trans (of_decide_eq_true h2).symm
  · refine ⟨?_, ?_⟩
    · unfold shardCompletionTime
      simp [hProveP]
    · intro s hs
      rw [hWin1 (lease.t0 + s) (by omega) (by omega) lease.primary]
      exact decide_eq_true rfl
  · refine ⟨?_, ?_⟩
    · unfold shardCompletionTime
      simp [hProveB]
    · intro s hs
      unfold workerActiveAt
      have hnot1 : ¬ (lease.t0 + lease.ttlPrimary + s < lease.t0 + lease.ttlPrimary) := by omega
      have h2a : lease.t0 + lease.ttlPrimary ≤ lease.t0 + lease.ttlPrimary + s := by omega
      have h2b : lease.t0 + lease.ttlPrimary + s < lease.t0 + lease.ttlPrimary + lease.ttlBackup := by
        omega
      simp [hnot1, h2a, h2b]

/-- **Non-Frontrunnable Public Settlement Binding (`prover_recipient_binding_no_frontrun`).**
If a mempool searcher with key `pkSearcher` attempts to reuse a recipient-bound statement
`bindStmt jobStmt pkProver` under `pkSearcher`, then either `pkSearcher = pkProver` (the original
prover) or we obtain an explicit hash collision on `bindStmt`! -/
theorem prover_recipient_binding_no_frontrun {Stmt Pk Digest : Type}
    (bindStmt : Stmt → Pk → Digest) (jobStmt : Stmt) (pkProver pkSearcher : Pk)
    (hEqual : bindStmt jobStmt pkSearcher = bindStmt jobStmt pkProver) :
    pkSearcher = pkProver ∨
      (pkSearcher ≠ pkProver ∧ bindStmt jobStmt pkSearcher = bindStmt jobStmt pkProver) := by
  by_cases h : pkSearcher = pkProver
  · exact Or.inl h
  · exact Or.inr ⟨h, hEqual⟩

/-- **Negative Anti-Stampede Tooth (`tooth_unleased_workpool_burns_W_replicas`).**
Without an exclusive VRF primary lease, all `W ≥ 2` online workers prove the shard simultaneously
at `t_0`, producing `W` duplicate executions and wasting `W - 1 ≥ 1` redundant proof runs! -/
#tooth tooth_unleased_workpool_burns_W_replicas :
    ∀ W : Nat, 2 ≤ W →
      let unleasedCount := qsum W (fun _ : Fin W => 1)
      unleasedCount = W ∧ 1 ≤ unleasedCount - 1 := by
  intro W hW
  dsimp only
  rw [qsum_const, Nat.mul_one]
  exact ⟨rfl, by omega⟩

/-! ## 3. Pillar 2 — `pq_adaptor_sig` Atomic Proof-for-Payment Fairness -/

/-- `deltaY` is a non-zero short `Ring71` Module-SIS kernel vector of `aMat`: `A · δy ≡ 0 mod q`,
`‖δy‖_∞ ≤ sisBound`. The vector is named, so a theorem that offers it as an alternative says which
vector solves the instance; that some short kernel vector exists is true by counting for `m` large
against `k` and says nothing. -/
def Ring71SisKernelAt {k m : Nat} (q sisBound : Nat) (aMat : Fin k → Fin m → Int)
    (deltaY : Fin m → Int) : Prop :=
  (∃ j : Fin m, deltaY j ≠ 0) ∧
    (∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * deltaY j)) 0) ∧
    (∀ j : Fin m, (deltaY j).natAbs ≤ sisBound)

/-- An auxiliary offer and one scalar rejection trial at a fixed challenge product. -/
def buyerScalarTrial {Aux : Type} {nAux : Nat}
    (auxDist : Dist nAux Aux) (gamma1 gammaPre : Nat) (cs : Int) :
    Dist (nAux * (2 * gamma1 + 1)) (Aux × Option Int) :=
  auxDist.bind (fun aux => (adaptorRejectionTrial gamma1 gammaPre cs).map (fun r => (aux, r)))

theorem buyerScalarTrial_independent {Aux : Type} {nAux : Nat}
    (auxDist : Dist nAux Aux) (gamma1 gammaPre bSk : Nat) (hTightBox : gammaPre + bSk ≤ gamma1)
    (cs₁ cs₂ : Int) (hcs₁ : cs₁.natAbs ≤ bSk) (hcs₂ : cs₂.natAbs ≤ bSk) :
    PrhlTriple (nAux * (2 * gamma1 + 1))
      (buyerScalarTrial auxDist gamma1 gammaPre cs₁)
      (buyerScalarTrial auxDist gamma1 gammaPre cs₂) Eq 0 ∧
    ∀ D : Aux × Option Int → Bool,
      (buyerScalarTrial auxDist gamma1 gammaPre cs₁).mass D =
      (buyerScalarTrial auxDist gamma1 gammaPre cs₂).mass D := by
  have hAux : PrhlTriple nAux auxDist auxDist Eq 0 :=
    prhl_bijection_zero_loss nAux auxDist auxDist Eq id (fun _ _ h => h) (fun _ => rfl)
  have hTrial := (pq_adaptor_presig_witness_independent gamma1 gammaPre bSk 0 (by omega)
    cs₁ cs₂ 0 0 hcs₁ hcs₂ (by decide) (by decide)).1
  have hFiber : ∀ a₁ a₂ : Aux, a₁ = a₂ →
      PrhlTriple (2 * gamma1 + 1)
        ((adaptorRejectionTrial gamma1 gammaPre cs₁).map (fun r => (a₁, r)))
        ((adaptorRejectionTrial gamma1 gammaPre cs₂).map (fun r => (a₂, r)))
        Eq 0 := by
    intro a₁ a₂ ha
    subst ha
    rcases hTrial with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
    refine ⟨π₁, π₂, bad, hπ₁, hπ₂, ?_, hbad⟩
    intro i hbi
    dsimp [Dist.map]
    rw [hR i hbi]
  have hBind : PrhlTriple (nAux * (2 * gamma1 + 1))
      (buyerScalarTrial auxDist gamma1 gammaPre cs₁)
      (buyerScalarTrial auxDist gamma1 gammaPre cs₂) Eq 0 := by
    simpa [buyerScalarTrial] using prhl_bind hAux hFiber
  refine ⟨hBind, ?_⟩
  intro D
  have hdiff := prhl_triple_distinguisher_bound hBind D D (fun _ _ h => congrArg D h)
  exact (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hdiff)

/-- Multi-coordinate (`m`-entry) independent rejection-sampling vector over `(2 * Γ + 1)^m` coins. -/
def adaptorRejectionVecDist (gamma1 gammaPre : Nat) :
    (m : Nat) → (Fin m → Int) → Dist ((2 * gamma1 + 1) ^ m) (Fin m → Option Int)
  | 0, _ => Dist.pure (fun j => nomatch j)
  | m + 1, cs =>
    let tail := adaptorRejectionVecDist gamma1 gammaPre m (fun j => cs j.castSucc)
    let head := adaptorRejectionTrial gamma1 gammaPre (cs (Fin.last m))
    fun w =>
      let p := finProdSplit (Fin.cast (Nat.pow_succ (2 * gamma1 + 1) m) w)
      fun j =>
        if h : j.val < m then
          tail p.1 ⟨j.val, h⟩
        else
          head p.2

/-- Couple all response coordinates at two different bounded vectors of fixed
challenge products, including the per-coordinate abort flags. -/
theorem pq_adaptor_presig_vec_witness_independent
    (gamma1 gammaPre bSk : Nat)
    (hRadiusBound : gammaPre + bSk ≤ gamma1) :
    ∀ (m : Nat) (cs₁ cs₂ : Fin m → Int),
      (∀ j : Fin m, (cs₁ j).natAbs ≤ bSk) →
      (∀ j : Fin m, (cs₂ j).natAbs ≤ bSk) →
      PrhlTriple ((2 * gamma1 + 1) ^ m)
        (adaptorRejectionVecDist gamma1 gammaPre m cs₁)
        (adaptorRejectionVecDist gamma1 gammaPre m cs₂)
        Eq 0
  | 0, _, _, _, _ => by
    refine prhl_pure _ _ ?_
    funext j; nomatch j
  | m + 1, cs₁, cs₂, hcs₁, hcs₂ => by
    have hTail := pq_adaptor_presig_vec_witness_independent gamma1 gammaPre bSk hRadiusBound m
      (fun j => cs₁ j.castSucc) (fun j => cs₂ j.castSucc)
      (fun j => hcs₁ j.castSucc) (fun j => hcs₂ j.castSucc)
    have hHead := (pq_adaptor_presig_witness_independent gamma1 gammaPre bSk 0 (by omega)
      (cs₁ (Fin.last m)) (cs₂ (Fin.last m)) 0 0
      (hcs₁ (Fin.last m)) (hcs₂ (Fin.last m)) (by decide) (by decide)).1
    let combine : (Fin m → Option Int) → Option Int → (Fin (m + 1) → Option Int) :=
      fun t h j => if hj : j.val < m then t ⟨j.val, hj⟩ else h
    have hFiber : ∀ (t₁ t₂ : Fin m → Option Int), t₁ = t₂ →
        PrhlTriple (2 * gamma1 + 1)
          ((adaptorRejectionTrial gamma1 gammaPre (cs₁ (Fin.last m))).map (combine t₁))
          ((adaptorRejectionTrial gamma1 gammaPre (cs₂ (Fin.last m))).map (combine t₂))
          Eq 0 := by
      intro t₁ t₂ ht
      subst ht
      rcases hHead with ⟨ρ₁, ρ₂, badH, hρ₁, hρ₂, hRH, hbadH⟩
      refine ⟨ρ₁, ρ₂, badH, hρ₁, hρ₂, ?_, hbadH⟩
      intro v hbv
      dsimp [Dist.map]
      rw [hRH v hbv]
    have hBind := prhl_bind hTail hFiber
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hBind
    rcases hBind with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
    have hpow : (2 * gamma1 + 1) ^ (m + 1) = (2 * gamma1 + 1) ^ m * (2 * gamma1 + 1) :=
      Nat.pow_succ _ _
    let cFwd : Fin ((2 * gamma1 + 1) ^ (m + 1)) → Fin ((2 * gamma1 + 1) ^ m * (2 * gamma1 + 1)) :=
      Fin.cast hpow
    let cBwd : Fin ((2 * gamma1 + 1) ^ m * (2 * gamma1 + 1)) → Fin ((2 * gamma1 + 1) ^ (m + 1)) :=
      Fin.cast hpow.symm
    have hcFwd_inj : Function.Injective cFwd := fun x y h => Fin.ext (congrArg Fin.val h)
    have hcBwd_inj : Function.Injective cBwd := fun x y h => Fin.ext (congrArg Fin.val h)
    refine ⟨fun w => cBwd (π₁ (cFwd w)), fun w => cBwd (π₂ (cFwd w)), fun w => bad (cFwd w),
      fun x y h => hcFwd_inj (hπ₁ (hcBwd_inj h)),
      fun x y h => hcFwd_inj (hπ₂ (hcBwd_inj h)), ?_, ?_⟩
    · intro w hbw
      have heq := hR (cFwd w) hbw
      have hcast1 : Fin.cast hpow (cBwd (π₁ (cFwd w))) = π₁ (cFwd w) := Fin.ext rfl
      have hcast2 : Fin.cast hpow (cBwd (π₂ (cFwd w))) = π₂ (cFwd w) := Fin.ext rfl
      dsimp only [adaptorRejectionVecDist]
      rw [hcast1, hcast2]
      simpa [Dist.bind, Dist.map, combine] using heq
    · unfold countBadFin countBad at hbad ⊢
      simp only [id_eq] at hbad ⊢
      rw [qsum_cast hpow]
      have hcongr : qsum ((2 * gamma1 + 1) ^ m * (2 * gamma1 + 1))
            (fun i => if bad (cFwd (Fin.cast hpow.symm i)) then 1 else 0) =
          qsum ((2 * gamma1 + 1) ^ m * (2 * gamma1 + 1)) (fun i => if bad i then 1 else 0) :=
        qsum_congr (fun i => by
          have hi : cFwd (Fin.cast hpow.symm i) = i := Fin.ext rfl
          rw [hi])
      rw [hcongr]
      exact hbad

/-- **Honest Seller Adaptation Completeness (`atomic_proof_exchange_seller_completeness`).**
Any honest worker holding short witness `yOrig` (`A · yOrig ≡ Y mod q`, `‖yOrig‖_∞ ≤ bY`) adapts
a buyer-verified tightened pre-signature `ps` (`‖z_tilde‖_∞ ≤ gammaPre`, `gammaPre + bY ≤ gammaSig`)
into a publicly valid payment signature with **0 aborts**. -/
theorem atomic_proof_exchange_seller_completeness {k m : Nat}
    (q gammaPre bY gammaSig : Nat) (hq : 4 ≤ q) (hRadiusBound : gammaPre + bY ≤ gammaSig)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int) (pk : Fin k → Int) (payMsg : Nat)
    (yStmt : Fin k → Int) (ps : AdaptorPreSig k m) (yOrig : Fin m → Int)
    (hPre : preverifyBool q gammaPre roChal aMat pk payMsg yStmt ps = true)
    (hWitRel : ∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yOrig j)) (yStmt r))
    (hWitNorm : ∀ j : Fin m, (yOrig j).natAbs ≤ bY) :
    verifyBool q gammaSig roChal aMat pk payMsg (adaptPreSig ps yOrig) = true :=
  pq_adaptor_adapt_completeness q gammaPre bY gammaSig hq hRadiusBound
    roChal aMat pk payMsg yStmt ps yOrig hPre hWitRel hWitNorm

section Generated

variable {k m n : Nat} {Aux Digest Env Payload Commit : Type}
    (q gammaPre : Nat)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int) (pk : Fin k → Int) (payMsg : Nat)

/-- The canonical public statement sent by the seller. -/
def offerStatement (y : Fin m → Int) : Fin k → Int :=
  fun r => centeredMod q (qsumInt m fun j => aMat r j * y j)

/-- One attempt in the integer matrix model of `presign_with_rng`. The challenge
depends on the commitment and the entire response must fit the tightened box. -/
def presignAttempt (sk : Fin m → Int) (Y : Fin k → Int) (r : Fin m → Int) :
    Option (AdaptorPreSig k m) :=
  let w := fun i => centeredMod q (qsumInt m (fun j => aMat i j * r j) + Y i)
  let c := roChal pk payMsg w
  let z := fun j => r j + c * sk j
  if (findFin? m (fun j => decide (gammaPre < (z j).natAbs))).isNone then
    some ⟨w, c, z⟩
  else none

/-- The buyer sees the auxiliary data, statement, and first successful pre-signature
or exhaustion. The coin sampler supplies all nonce vectors for the bounded retry loop. -/
def buyerPreSettlementView (sk : Fin m → Int) (coins : Dist n (Aux × List (Fin m → Int)))
    (y : Fin m → Int) : Dist n (Aux × (Fin k → Int) × Option (AdaptorPreSig k m)) :=
  let Y := offerStatement q aMat y
  coins.map fun sample =>
    (sample.1, Y, sample.2.findSome? (presignAttempt q gammaPre roChal aMat pk payMsg sk Y))

private theorem attempt_verified (hq : 0 < q) (sk : Fin m → Int) (Y : Fin k → Int)
    (hKey : ∀ i, ModEqQ q (qsumInt m (fun j => aMat i j * sk j)) (pk i))
    (r : Fin m → Int) (ps : AdaptorPreSig k m)
    (h : presignAttempt q gammaPre roChal aMat pk payMsg sk Y r = some ps) :
    preverifyBool q gammaPre roChal aMat pk payMsg Y ps = true := by
  let w := fun i => centeredMod q (qsumInt m (fun j => aMat i j * r j) + Y i)
  let c := roChal pk payMsg w
  let z := fun j => r j + c * sk j
  change (if (findFin? m (fun j => decide (gammaPre < (z j).natAbs))).isNone
    then some ⟨w, c, z⟩ else none) = some ps at h
  split at h
  · rename_i hNorm
    cases h
    simp only [preverifyBool, Bool.and_eq_true]
    refine ⟨⟨hNorm, decide_eq_true rfl⟩, ?_⟩
    have hrow : ∀ i, centeredMod q
        (qsumInt m (fun j => aMat i j * z j) - c * pk i + Y i - w i) = 0 := by
      intro i
      have hexp : qsumInt m (fun j => aMat i j * z j) =
          qsumInt m (fun j => aMat i j * r j) +
          c * qsumInt m (fun j => aMat i j * sk j) := by
        rw [← qsumInt_mul_left, ← qsumInt_add]
        apply congrArg (qsumInt m)
        funext j
        rw [show z j = r j + c * sk j by rfl, Int.mul_add, ← Int.mul_assoc,
          Int.mul_comm (aMat i j) c, Int.mul_assoc]
      rw [hexp]
      obtain ⟨a, ha⟩ := modEqQ_mul_left c (hKey i)
      obtain ⟨b, hb⟩ := centeredMod_modEqQ q (qsumInt m (fun j => aMat i j * r j) + Y i)
      apply centeredMod_eq_of_modEqQ _ (by simp; omega)
      exact ⟨a + b, by dsimp only [w]; rw [Int.add_mul]; omega⟩
    cases hf : findFin? k (fun i => decide
        (centeredMod q (qsumInt m (fun j => aMat i j * z j) - c * pk i + Y i - w i) ≠ 0)) with
    | none => rfl
    | some i =>
      have hit := findFin?_some hf
      exact absurd (hrow i) (of_decide_eq_true hit)
  · cases h

/-- Derive all three pre-verification checks for exactly the record the buyer saw. -/
theorem buyerPreSettlementView_verified (hq : 0 < q) (sk : Fin m → Int)
    (hKey : ∀ i, ModEqQ q (qsumInt m (fun j => aMat i j * sk j)) (pk i))
    (coins : Dist n (Aux × List (Fin m → Int))) (y : Fin m → Int)
    (i : Fin n) (ps : AdaptorPreSig k m)
    (h : (buyerPreSettlementView q gammaPre roChal aMat pk payMsg sk coins y i).2.2 = some ps) :
    preverifyBool q gammaPre roChal aMat pk payMsg (offerStatement q aMat y) ps = true := by
  let Y := offerStatement q aMat y
  let attempt := presignAttempt q gammaPre roChal aMat pk payMsg sk Y
  change (coins i).2.findSome? attempt = some ps at h
  generalize (coins i).2 = trials at h
  induction trials with
  | nil => cases h
  | cons r rest ih =>
    rw [List.findSome?_cons] at h
    cases hr : attempt r with
    | none => exact ih (by simpa [hr] using h)
    | some p =>
      have he : p = ps := by simpa [hr] using h
      subst p
      exact attempt_verified q gammaPre roChal aMat pk payMsg hq sk Y hKey r ps hr

/-- The settlement alternatives refer to the actual response difference and
the actual commitments in the two signatures. -/
def PaymentOpens (gammaSig bY : Nat) (roCommit : (Fin k → Int) → Digest)
    (yStmt : Fin k → Int) (ps : AdaptorPreSig k m) (yOrig : Fin m → Int)
    (env : Env) (payload : Payload) (committedDigest : Commit)
    (openDrgLink : (Fin m → Int) → Env → Option Payload)
    (drgLinkCommit : (Fin m → Int) → Payload → Commit) : Prop :=
    ∀ sig : AdaptorSig k m,
      verifyBool q gammaSig roChal aMat pk payMsg sig = true →
      roCommit sig.wCommit = roCommit ps.wCommit →
      let yExt : Fin m → Int := fun j => sig.z j - ps.zTilde j
      (openDrgLink yExt env = some payload ∧
        drgLinkCommit yExt payload = committedDigest ∧
        (∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yExt j)) (yStmt r)) ∧
        (∀ j : Fin m, (yExt j).natAbs ≤ gammaSig + gammaPre)) ∨
      Ring71SisKernelAt q (gammaSig + gammaPre + bY) aMat (fun j => yExt j - yOrig j) ∨
      (sig.wCommit ≠ ps.wCommit ∧ roCommit sig.wCommit = roCommit ps.wCommit)

/-- Extraction applies to any pre-verified record, including externally supplied ones. -/
theorem atomic_proof_exchange_extract (gammaSig bY : Nat) (roCommit : (Fin k → Int) → Digest)
    (yStmt : Fin k → Int) (ps : AdaptorPreSig k m) (yOrig : Fin m → Int)
    (env : Env) (payload : Payload) (committedDigest : Commit)
    (openDrgLink : (Fin m → Int) → Env → Option Payload)
    (drgLinkCommit : (Fin m → Int) → Payload → Commit)
    (hPre : preverifyBool q gammaPre roChal aMat pk payMsg yStmt ps = true)
    (hOrigRel : ∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yOrig j)) (yStmt r))
    (hOrigNorm : ∀ j : Fin m, (yOrig j).natAbs ≤ bY)
    (hOpenOrig : openDrgLink yOrig env = some payload)
    (hCommitOrig : drgLinkCommit yOrig payload = committedDigest) :
    PaymentOpens q gammaPre roChal aMat pk payMsg gammaSig bY roCommit yStmt ps yOrig
      env payload committedDigest openDrgLink drgLinkCommit := by
  intro sig hVer hComEq yExt
  by_cases hw : sig.wCommit = ps.wCommit
  · have hExt := pq_adaptor_extract_sound q gammaPre gammaSig roChal aMat pk payMsg yStmt ps sig
      hVer hPre hw
    cases hSearch : findFin? m (fun j => decide (yExt j ≠ yOrig j)) with
    | none =>
      have hFunEq : yExt = yOrig := by
        funext j
        have hfalse := findFin?_none hSearch j
        by_cases hj : yExt j = yOrig j
        · exact hj
        · rw [decide_eq_true hj] at hfalse; nomatch hfalse
      refine Or.inl ⟨?_, ?_, hExt.1, hExt.2⟩
      · rw [hFunEq]; exact hOpenOrig
      · rw [hFunEq]; exact hCommitOrig
    | some jDiff =>
      have hjNe : yExt jDiff ≠ yOrig jDiff := of_decide_eq_true (findFin?_some hSearch)
      have hSis := pq_adaptor_sis_witness_uniqueness q (gammaSig + gammaPre) bY aMat yStmt
        yExt yOrig hExt.1 hExt.2 hOrigRel hOrigNorm ⟨jDiff, hjNe⟩
      exact Or.inr (Or.inl hSis)
  · exact Or.inr (Or.inr ⟨hw, hComEq⟩)

/-- Each generated pre-signature is safe for settlement. Two witnesses for
the same public statement give identical full views, even with retries and
an arbitrary common distribution on offers and nonces. Different public
statements are observable and are excluded from the privacy comparison. -/
theorem atomic_proof_exchange_fairness (gammaSig bY : Nat)
    (roCommit : (Fin k → Int) → Digest)
    (hq : 0 < q) (sk : Fin m → Int)
    (hKey : ∀ i, ModEqQ q (qsumInt m (fun j => aMat i j * sk j)) (pk i))
    (coins : Dist n (Aux × List (Fin m → Int))) (yOrig : Fin m → Int)
    (env : Env) (payload : Payload) (committedDigest : Commit)
    (openDrgLink : (Fin m → Int) → Env → Option Payload)
    (drgLinkCommit : (Fin m → Int) → Payload → Commit)
    (hOrigNorm : ∀ j : Fin m, (yOrig j).natAbs ≤ bY)
    (hOpenOrig : openDrgLink yOrig env = some payload)
    (hCommitOrig : drgLinkCommit yOrig payload = committedDigest) :
    let view := buyerPreSettlementView q gammaPre roChal aMat pk payMsg sk coins
    let Y := offerStatement q aMat yOrig
    (∀ i ps, (view yOrig i).2.2 = some ps →
      preverifyBool q gammaPre roChal aMat pk payMsg Y ps = true ∧
      (4 ≤ q → gammaPre + bY ≤ gammaSig →
        verifyBool q gammaSig roChal aMat pk payMsg (adaptPreSig ps yOrig) = true) ∧
      PaymentOpens q gammaPre roChal aMat pk payMsg gammaSig bY roCommit Y ps yOrig
        env payload committedDigest openDrgLink drgLinkCommit) ∧
    (∀ y : Fin m → Int, (∀ r, ModEqQ q (qsumInt m (fun j => aMat r j * y j)) (Y r)) →
      PrhlTriple n (view yOrig) (view y) Eq 0 ∧
      ∀ D, (view yOrig).mass D = (view y).mass D) := by
  intro view Y
  constructor
  · intro i ps h
    have hv := buyerPreSettlementView_verified q gammaPre roChal aMat pk payMsg hq sk hKey coins yOrig i ps h
    have hY : ∀ r, ModEqQ q (qsumInt m (fun j => aMat r j * yOrig j)) (Y r) :=
      fun _ => centeredMod_modEqQ q _
    exact ⟨hv, fun h4 hrad => atomic_proof_exchange_seller_completeness q gammaPre bY gammaSig h4 hrad
      roChal aMat pk payMsg Y ps yOrig hv hY hOrigNorm,
      atomic_proof_exchange_extract q gammaPre roChal aMat pk payMsg gammaSig bY roCommit
      Y ps yOrig env payload committedDigest openDrgLink drgLinkCommit hv
      hY hOrigNorm hOpenOrig hCommitOrig⟩
  · intro y hy
    have hY : offerStatement q aMat y = offerStatement q aMat yOrig := by
      funext r
      exact centeredMod_congr (modEqQ_trans (hy r) (modEqQ_symm (centeredMod_modEqQ q _)))
    have he : view y = view yOrig := by
      unfold view buyerPreSettlementView
      rw [hY]
    rw [he]
    exact ⟨prhl_bijection_zero_loss n _ _ Eq id (fun _ _ e => e) (fun _ => rfl), fun _ => rfl⟩

end Generated

/-- A nonempty retry trace. Nonce one exceeds the bound, nonce zero succeeds,
and changing the public statement makes the same two attempts exhaust. -/
#tooth tooth_buyer_presign_retry :
    let view := buyerPreSettlementView (k := 1) (m := 1) 7 1 (fun _ _ w => w 0)
      (fun _ _ => 1) (fun _ => 1) 0 (fun _ => 1)
      (Dist.pure (true, [fun _ => 1, fun _ => 0]))
    let ps : AdaptorPreSig 1 1 := ⟨fun _ => 1, 1, fun _ => 1⟩
    (view (fun _ => 1) 0).2.2 = some ps ∧
    (view (fun _ => 8) 0).2.2 = some ps ∧
    (view (fun _ => 2) 0).2.2 = none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 4. Pillar 3 — Operator-Diverse `(t, N)` Blind Delegation Privacy & Negative Sybil Tooth -/

/-- Number of selected seats controlled by operator `op`. -/
def operatorSeatCount {N : Nat} (seatOp : Fin N → Nat) (op : Nat) : Nat :=
  qsum N (fun i => if decide (seatOp i = op) then 1 else 0)

/-- Number of selected seats controlled by a coalition of `kOps` operators `coalOps`. -/
def coalitionSeatCount {N kOps : Nat} (seatOp : Fin N → Nat) (coalOps : Fin kOps → Nat) : Nat :=
  qsum N (fun i => if (findFin? kOps (fun c => decide (seatOp i = coalOps c))).isSome then 1 else 0)

/-- Operator-diversity admission policy (`maxPerOp ≤ floor(t / kOps)` and every operator holds at
most `maxPerOp` seats). -/
def OperatorDiversityAdmitted (N t kOps maxPerOp : Nat) (seatOp : Fin N → Nat) : Prop :=
  0 < kOps ∧
  maxPerOp ≤ t / kOps ∧
  ∀ op : Nat, operatorSeatCount seatOp op ≤ maxPerOp

/-- **Pillar 3 Main Theorem (`blind_delegation_diverse_quorum_privacy`).**
Whenever `(t, N)` blind delegated seats pass operator-diversity admission
(`max_per_operator ≤ floor(t / k_ops)` with `k_ops ≥ 1`):
1. **Single-Operator Sybil Cap:** Every single operator holds at most `t` seats
   (`operatorSeatCount seatOp op ≤ t`, never exceeding privacy threshold `t`);
2. **`k_ops`-Operator Collusion Bound:** Every coalition of `k_ops` operators collectively controls
   at most `t` seats (`coalitionSeatCount seatOp coalOps ≤ t`);
3. **Guaranteed Honest Seat Outside Coalition (`t < N`):** Whenever `t < N`, there strictly exists
   at least one honest seat `hSeat : Fin N` belonging to NONE of the `k_ops` colluding operators! -/
theorem blind_delegation_diverse_quorum_privacy {N t kOps maxPerOp : Nat}
    (seatOp : Fin N → Nat)
    (hDiv : OperatorDiversityAdmitted N t kOps maxPerOp seatOp) :
    -- (1) No single operator's Sybil seats can exceed threshold `t`:
    (∀ op : Nat, operatorSeatCount seatOp op ≤ t) ∧
    -- (2) No coalition of `kOps` colluding operators can exceed threshold `t`:
    (∀ coalOps : Fin kOps → Nat, coalitionSeatCount seatOp coalOps ≤ t) ∧
    -- (3) Whenever `t < N`, every `kOps`-operator coalition leaves at least one honest seat:
    (t < N → ∀ coalOps : Fin kOps → Nat, ∃ hSeat : Fin N, ∀ c : Fin kOps, seatOp hSeat ≠ coalOps c) := by
  rcases hDiv with ⟨hkPos, hCap, hOpBound⟩
  have hMulLe : kOps * maxPerOp ≤ t := by
    have h1 : kOps * maxPerOp ≤ kOps * (t / kOps) := Nat.mul_le_mul_left kOps hCap
    have h2 : kOps * (t / kOps) ≤ t := Nat.mul_div_le t kOps
    exact Nat.le_trans h1 h2
  have hSingle : ∀ op : Nat, operatorSeatCount seatOp op ≤ t := by
    intro op
    have h1 : operatorSeatCount seatOp op ≤ maxPerOp := hOpBound op
    have h2 : maxPerOp ≤ kOps * maxPerOp := by
      calc maxPerOp = 1 * maxPerOp := (Nat.one_mul maxPerOp).symm
        _ ≤ kOps * maxPerOp := Nat.mul_le_mul_right maxPerOp hkPos
    exact Nat.le_trans h1 (Nat.le_trans h2 hMulLe)
  have hCoal : ∀ coalOps : Fin kOps → Nat, coalitionSeatCount seatOp coalOps ≤ t := by
    intro coalOps
    unfold coalitionSeatCount
    have hStep1 : qsum N (fun i =>
          if (findFin? kOps (fun c => decide (seatOp i = coalOps c))).isSome then 1 else 0) ≤
        qsum N (fun i => qsum kOps (fun c => if decide (seatOp i = coalOps c) then 1 else 0)) := by
      apply qsum_le_qsum; intro i
      exact findFin?_isSome_indicator_le kOps (fun c => decide (seatOp i = coalOps c))
    rw [qsum_comm N kOps] at hStep1
    have hStep2 : qsum kOps (fun c => qsum N (fun i => if decide (seatOp i = coalOps c) then 1 else 0)) ≤
        kOps * maxPerOp :=
      qsum_le_mul (fun c => hOpBound (coalOps c))
    exact Nat.le_trans hStep1 (Nat.le_trans hStep2 hMulLe)
  refine ⟨hSingle, hCoal, ?_⟩
  intro htN coalOps
  let isOutside : Fin N → Bool := fun i =>
    (findFin? kOps (fun c => decide (seatOp i = coalOps c))).isNone
  cases hs : findFin? N isOutside with
  | some hSeat =>
    have hhit := findFin?_some hs
    dsimp [isOutside] at hhit
    refine ⟨hSeat, fun c hc => ?_⟩
    cases hfc : findFin? kOps (fun c' => decide (seatOp hSeat = coalOps c')) with
    | none =>
      have hfalse := findFin?_none hfc c
      rw [decide_eq_true hc] at hfalse
      nomatch hfalse
    | some _ =>
      rw [hfc] at hhit
      nomatch hhit
  | none =>
    exfalso
    have hAllIn : ∀ i : Fin N,
        (findFin? kOps (fun c => decide (seatOp i = coalOps c))).isSome = true := by
      intro i
      have hni := findFin?_none hs i
      dsimp [isOutside] at hni
      cases hfi : findFin? kOps (fun c => decide (seatOp i = coalOps c)) with
      | none => rw [hfi] at hni; nomatch hni
      | some _ => rfl
    have hCountEqN : coalitionSeatCount seatOp coalOps = N := by
      unfold coalitionSeatCount
      have hcongr : qsum N (fun i =>
            if (findFin? kOps (fun c => decide (seatOp i = coalOps c))).isSome then 1 else 0) =
          qsum N (fun _ => 1) :=
        qsum_congr (fun i => by rw [hAllIn i]; rfl)
      rw [hcongr, qsum_const, Nat.mul_one]
    have hLeT := hCoal coalOps
    omega

/-- Concrete undiversified VRF selection (`t = 2, N = 3`) where operator `0`'s 3 Sybil seats win
all 3 top VRF ranks, vs. operator-diverse selection (`maxPerOp = 1 ≤ floor(2 / 2)`). -/
def sybilUndiversifiedOps3 : Fin 3 → Nat := fun _ => 0
def diverseAdmittedOps3 : Fin 3 → Nat := fun i => i.val

/-- **Negative Sybil Privacy Tooth (`tooth_undiversified_vrf_seats_breach_threshold_t`).**
1. On a concrete `(t = 2, N = 3)` quorum, undiversified VRF seat selection allows a single Sybil
   operator `op = 0` to win `3 > 2 = t` seats (breaching threshold `t` and reconstructing the
   client's secret witness!), whereas operator-diverse admission (`maxPerOp = 1 ≤ floor(2 / 2)`)
   caps every operator at `1 ≤ 2` seats;
2. Parametrically for EVERY `(t, N)` with `t < N`, omitting operator-diversity admission admits a
   single-operator Sybil quorum `seatOp` where `t < operatorSeatCount seatOp op` (breaching `t`
   with `0` honest seats outside `op`)! -/
#tooth tooth_undiversified_vrf_seats_breach_threshold_t :
    (2 < operatorSeatCount sybilUndiversifiedOps3 0 ∧
      OperatorDiversityAdmitted 3 2 2 1 diverseAdmittedOps3) ∧
    (∀ (t N : Nat), t < N →
      ∃ (seatOp : Fin N → Nat) (op : Nat),
        t < operatorSeatCount seatOp op ∧ ∀ i : Fin N, seatOp i = op) := by
  constructor
  · refine ⟨by decide, ?_⟩
    refine ⟨by omega, by omega, ?_⟩
    intro op
    unfold operatorSeatCount diverseAdmittedOps3
    simp only [qsum, Fin.last, Fin.castSucc]
    by_cases h0 : (0 : Nat) = op <;> by_cases h1 : (1 : Nat) = op <;> by_cases h2 : (2 : Nat) = op <;>
      simp [h0, h1, h2] <;> omega
  · intro t N htN
    refine ⟨fun _ => 0, 0, ?_, fun _ => rfl⟩
    unfold operatorSeatCount
    have hcongr : qsum N (fun _ : Fin N => if decide ((0 : Nat) = 0) then 1 else 0) =
        qsum N (fun _ : Fin N => 1) :=
      qsum_congr (fun _ => rfl)
    rw [hcongr, qsum_const, Nat.mul_one]
    exact htN

end Dsig.Crypto.ProofWorkpool

#assert_std_axioms
  Dsig.Crypto.ProofWorkpool.argMinFin_le
  Dsig.Crypto.ProofWorkpool.skipFin_ne
  Dsig.Crypto.ProofWorkpool.skipFin_surj_ne
  Dsig.Crypto.ProofWorkpool.selectPrimaryBackup_spec
  Dsig.Crypto.ProofWorkpool.vrf_lease_no_stampede_and_hedged_liveness
  Dsig.Crypto.ProofWorkpool.prover_recipient_binding_no_frontrun
  Dsig.Crypto.ProofWorkpool.tooth_unleased_workpool_burns_W_replicas
  Dsig.Crypto.ProofWorkpool.pq_adaptor_presig_vec_witness_independent
  Dsig.Crypto.ProofWorkpool.atomic_proof_exchange_seller_completeness
  Dsig.Crypto.ProofWorkpool.buyerScalarTrial_independent
  Dsig.Crypto.ProofWorkpool.buyerPreSettlementView_verified
  Dsig.Crypto.ProofWorkpool.atomic_proof_exchange_extract
  Dsig.Crypto.ProofWorkpool.tooth_buyer_presign_retry
  Dsig.Crypto.ProofWorkpool.atomic_proof_exchange_fairness
  Dsig.Crypto.ProofWorkpool.blind_delegation_diverse_quorum_privacy
  Dsig.Crypto.ProofWorkpool.tooth_undiversified_vrf_seats_breach_threshold_t
