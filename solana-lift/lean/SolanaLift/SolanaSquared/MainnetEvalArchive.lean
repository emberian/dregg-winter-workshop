-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCustodyLayouts

/-!
# Which writes can change a vault's inbox journal?

Watch a vault at *any* position of the account walk, including aliases.
Every dispatched handler preserves its owner, length and tag. Only enqueue
at this vault may change the five words of the inbox tip, in which case
the actual returned record extends the journal by one.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean Clean.Inbox AccountScan Clean.Watch
open PanZk.Zkvm.SolanaSquared.Book (Dg Record w64)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

/-- The same vault header in a world, independent of guest addresses. -/
structure Header (I : Dg) (x : Acc) : Prop where
  own : x.own I
  len : x.hw aLen = some (.ofNat vaultV3Len)
  tag : x.w 0 = some (word "SSQVAULT")

theorem Header.size {I : Dg} {x : Acc} (v : Header I x) : x.len = vaultV3Len := by
  unfold Acc.len
  rw [v.len]
  rfl

private def watch (c : Nat) (tip : Bool) (self : Option Nat) (no : List Nat) (amt : HV)
    (fresh : List (Nat × Nat) := []) : Asked :=
  { vault c self no amt [] fresh false with
    fixed := (aOwner, some 32) :: (aLen, some 16) ::
      if tip then [(aData + v3InboxSeq, some 40)] else [] }

private def check (c : Nat) (b : Stm) (k : Nat) (amt : HV)
    (fresh : List (Nat × Nat) := []) (tip := true) :=
  ends (watch c true none [k] none_) Clean.statements b (fun _ => true) &&
  ends (watch c tip (some k) [] amt fresh) Clean.statements b (fun _ => true)

private theorem init_ok : ends (watch 3 true none [] none_) Clean.statements initVault (fun _ => true) = true := by decide +kernel
private theorem enqueue_ok : ([4, 8].all fun c => check c enqueue 1 (.ix 33) [] false) = true := by decide +kernel
private theorem settle_ok : check 7 settle 1 (.old 2 (aData + 304)) [(2, aData + 304)] = true := by decide +kernel
private theorem claim_ok : ([4, 5, 8].all fun c => check c claimExit 0 (.ix cxAmount)) = true := by decide +kernel
private theorem close_ok : ends (watch 4 true none [] none_) Clean.statements closeConsumedInbox (fun _ => true) = true := by decide +kernel
private theorem reclaim_ok : ([3, 7].all fun c =>
    check c reclaimUnconsumedInbox 0 (.old 1 (aData + inAmount)) [(1, aData + inAmount)]) = true := by decide +kernel
private theorem escape_ok : ([6, 10].all fun c =>
    check c escapeFrozen 1 (.old 2 (aData + 304)) [(2, aData + 304)]) = true := by decide +kernel

/-- A store even one byte across the end of the link fails this scan. -/
theorem write_control :
    let P := watch 4 true (some 1) [] (.ix 33)
    ends P Clean.statements (.st .b8 (Vault.acct 1) (aData + v3ConsumedSeq - 1) (.lit 0)) (fun _ => true) = false ∧
    ends P Clean.statements (.st .b8 (Vault.acct 1) (aData + v3ConsumedSeq) (.lit 0)) (fun _ => true) = true := by
  decide +kernel

section
variable {S : Runtime} {g₀ g m : GuestMem} {op c D l i : Nat} {A L : Nat → Nat} {I : Dg}

private def Fixed (g m : GuestMem) (a : Nat) : Prop :=
  wd m (a + (aData + v3InboxSeq)) = wd g (a + (aData + v3InboxSeq)) ∧
  digest m a v3InboxChain = digest g a v3InboxChain

private theorem watched (T : Calls S) (B : Began g₀ g c A L D l) (hi : i < c)
    (v : Clean.IsVault g (D + l) (A i)) (own : (Acc.mk g (A i)).own I)
    {body : Stm} {n : Nat} (run : body.eval S Clean.statements (n + 1) 1 g = .ok m)
    {tip : Bool} {self : Option Nat} {no : List Nat} {amt : HV} {fresh : List (Nat × Nat)} {N : UInt64}
    (h : ends (watch c tip self no amt fresh) Clean.statements body (fun _ => true) = true)
    (hs : ∀ k, self = some k → k < c ∧ A k = A i) (hn : ∀ j ∈ no, j < c → A j ≠ A i)
    (ha : ∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) :
    Header I ⟨m, A i⟩ ∧ (tip = true → Fixed g m (A i)) := by
  have F : Fits (watch c tip self no amt fresh) (ctx S g c A L D l i N) := by
    refine ⟨B.flat, B.walked, rfl, hi, fun k h => ⟨trivial, hs k h⟩, fun _ => hn, ?_,
      (fun h => by cases h), ?_, (fun _ h => by cases h), ha, (Bool.and_eq_true_iff.mp h).1⟩
    · intro _ j hj
      obtain ⟨_, a, b⟩ := v.owner j hj
      exact a.trans b.symm
    · intro x hx
      simp only [watch, vault, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact v.len
      · exact v.name
  obtain ⟨_, _, inv⟩ := ends_ok (Γ := ctx S g c A L D l i N) T (fun h => by cases h) h (fun _ => F) run
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨y, read, key⟩ := own
    refine ⟨y, fun j hj => ?_, key⟩
    rw [← read j hj]
    exact has_ok F inv.core trivial (a := aOwner) (n := 32) (by rfl) (by omega)
      (by omega) (by rw [aOwner_eq, least_eq]; omega)
  · exact (has_ok F inv.core trivial (a := aLen) (n := 16) (o := aLen) (by rfl)
      (by decide) (by decide) (by decide)).trans v.len
  · exact (has_ok F inv.core trivial (a := aLen) (n := 16) (o := aData) (by rfl)
      (by decide) (by decide) (by decide)).trans v.name
  · intro eq
    subst tip
    have chain : ∀ o, aData + v3InboxSeq ≤ o → o + 8 ≤ aData + v3InboxSeq + 40 →
        wd m (A i + o) = wd g (A i + o) := fun o lo up =>
      has_ok F inv.core trivial (by rfl) lo up (Nat.le_trans up (by decide))
    refine ⟨chain _ (by decide) (by decide), ?_⟩
    apply Life.dg4_congr
    intro j hj
    rw [chain _ (by unfold v3InboxChain v3InboxSeq; omega) (by unfold v3InboxChain v3InboxSeq; omega)]

private theorem both (T : Calls S) (B : Began g₀ g c A L D l) (hi : i < c)
    (v : Clean.IsVault g (D + l) (A i)) (own : (Acc.mk g (A i)).own I)
    {body : Stm} {n k : Nat} (run : body.eval S Clean.statements (n + 1) 1 g = .ok m) (hk : k < c)
    {tip : Bool} {amt : HV} {fresh : List (Nat × Nat)} {N : UInt64}
    (h : check c body k amt fresh tip = true)
    (ha : ∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) :
    Header I ⟨m, A i⟩ ∧ ((tip = false ∧ A i = A k) ∨ Fixed g m (A i)) := by
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
  by_cases eq : A k = A i
  · obtain ⟨header, fix⟩ := watched T B hi v own run right
      (fun _ q => by cases q; exact ⟨hk, eq⟩) (fun _ h => by cases h) ha
    exact ⟨header, by cases tip; exact .inl ⟨rfl, eq.symm⟩; exact .inr (fix rfl)⟩
  · obtain ⟨header, fix⟩ := watched T B hi v own run left (fun _ q => by cases q)
      (fun _ h _ => by cases List.mem_singleton.mp h; exact eq) ix_amt
    exact ⟨header, .inr (fix rfl)⟩

private theorem vault_fixed (T : Calls S) (B : Began g₀ g c A L D l) (hi : i < c)
    (v : Clean.IsVault g (D + l) (A i)) (own : (Acc.mk g (A i)).own I)
    (run : Dispatched S g m op) :
    Header I ⟨m, A i⟩ ∧ ((op = opEnqueue ∧ A i = A 1) ∨ Fixed g m (A i)) := by
  have hc := run.counts B
  have h1 : 1 < c := by have := (run.count B).1; omega
  have h0 : 0 < c := by omega
  cases run with
  | initVault r =>
    cases List.mem_singleton.mp hc
    obtain ⟨header, fix⟩ := watched T B hi v own r init_ok (fun _ h => by cases h)
      (fun _ h => by cases h) ix_amt
    exact ⟨header, .inr (fix rfl)⟩
  | enqueue r =>
    obtain ⟨header, e⟩ := both T B hi v own r h1 (List.all_eq_true.mp enqueue_ok c hc) ix_amt
    exact ⟨header, e.imp_left (fun h => ⟨rfl, h.2⟩)⟩
  | settle r =>
    cases List.mem_singleton.mp hc
    obtain ⟨header, e⟩ := both T B hi v own r h1 settle_ok old_amt
    exact ⟨header, .inr (e.resolve_left (fun h => by cases h.1))⟩
  | claimExit r =>
    obtain ⟨header, e⟩ := both T B hi v own r h0 (List.all_eq_true.mp claim_ok c hc) ix_amt
    exact ⟨header, .inr (e.resolve_left (fun h => by cases h.1))⟩
  | closeConsumedInbox r =>
    cases List.mem_singleton.mp hc
    obtain ⟨header, fix⟩ := watched T B hi v own r close_ok (fun _ h => by cases h)
      (fun _ h => by cases h) ix_amt
    exact ⟨header, .inr (fix rfl)⟩
  | reclaimUnconsumedInbox r =>
    obtain ⟨header, e⟩ := both T B hi v own r h0 (List.all_eq_true.mp reclaim_ok c hc) old_amt
    exact ⟨header, .inr (e.resolve_left (fun h => by cases h.1))⟩
  | escapeFrozen r =>
    obtain ⟨header, e⟩ := both T B hi v own r h1 (List.all_eq_true.mp escape_ok c hc) old_amt
    exact ⟨header, .inr (e.resolve_left (fun h => by cases h.1))⟩

/-- The journal grows exactly on enqueues of this vault. The account at
index 2 of *that run's output* supplies both the record and its saved link. -/
theorem vault_step {K : List UInt8 → Nat → UInt64} (T : Calls S) (H : Hashes S K) (C : Compatible K)
    (B : Began g₀ g c A L D l) (hi : i < c) (v : Clean.IsVault g (D + l) (A i))
    (own : (Acc.mk g (A i)).own I) (run : Dispatched S g m op)
    {start : Nat} {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (journal : Chained start before rs saved g (A i)) :
    Header I ⟨m, A i⟩ ∧
    (if op = opEnqueue ∧ A i = A 1 then
      (atRecord m (A 2)).seq = w64 (start + rs.length) ∧
      Chained start before (rs ++ [atRecord m (A 2)])
        (save saved rs.length (digest m (A 2) inChain)) m (A i)
    else Chained start before rs saved m (A i)) := by
  obtain ⟨header, e⟩ := vault_fixed T B hi v own run
  refine ⟨header, ?_⟩
  split
  · rename_i h
    rw [h.1] at run
    rw [h.2] at v journal ⊢
    exact enqueue_chained T H C B v run journal
  · rename_i h
    obtain ⟨seq, link⟩ := e.resolve_left h
    exact ⟨journal.room, seq.trans journal.tip, link.trans journal.last, journal.history⟩

end
#assert_std_axioms write_control vault_step
end SolanaLift.SolanaSquared.Whole.Archive
