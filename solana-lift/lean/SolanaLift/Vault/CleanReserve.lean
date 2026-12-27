-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Vault.CleanKept
import SolanaLift.Vault.AccountScanRuntime

/-!
# What each instruction does to a vault's lamports and to its `sol_reserve`

`Accounted` has it for each of the seven instructions and any vault among their accounts, as numbers that do not go round. `clean_vault_sol_reserve_accounting_sound` proves it. `clean_vault_surplus` is what follows for the
lamports that a vault holds beyond its reserve: a settlement adds what its receipt sets aside for exits, a claim in lamports takes its amount, an account may be paid by another vault's instruction, and nothing else moves them.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan Watch

set_option autoImplicit false
set_option maxRecDepth 8000

/-- The `sol_reserve` and the lamports of the vault at `a`. -/
def reserveOf (g : GuestMem) (a : Nat) : Nat := num g (a + (aData + v3SolReserve))
def lamportsOf (g : GuestMem) (a : Nat) : Nat := num g (a + aLamports)

/-- The 32 bytes at `p` are zero, as the mint of lamports is, or the call of an exit that calls nobody. -/
def Zero32At (g : GuestMem) (p : Nat) : Prop := ∀ j, j < 4 → wd g (p + 8 * j) = some 0

/-- Neither has changed. -/
def Untouched (g m : GuestMem) (a : Nat) : Prop := reserveOf m a = reserveOf g a ∧ lamportsOf m a = lamportsOf g a

/-- The places of the accounts that an instruction pays: the recipient and the opener of a claim, who has a record's rent and refund, who has the fee of a forced entry that was taken, and the recipient of an escape. -/
def payees (op : Nat) : List Nat :=
  if op = opClaimExit ∨ op = opCloseConsumedInbox then [2, 3] else if op = opReclaimUnconsumedInbox then [2] else if op = opEscapeFrozen then [4] else []

/-- The place of the vault that the instruction is for. -/
def vaultPlace (op : Nat) : Nat := if op = opClaimExit ∨ op = opCloseConsumedInbox ∨ op = opReclaimUnconsumedInbox then 0 else 1

/-- The exit is paid in lamports: it calls a program, or its mint is none. `D` is where the instruction's data are. -/
def PaysLamports (g : GuestMem) (D : Nat) : Prop := ¬ Zero32At g (D + cxCallHash) ∨ Zero32At g (D + cxMint)

/-- What became of the reserve and the lamports of the vault at `A i`. -/
structure Accounted (S : Runtime) (g m : GuestMem) (A : Nat → Nat) (D op i : Nat) : Prop where
  init : op = opInitVault → Untouched g m (A i)
  /-- A deposit of lamports adds its amount to both, one of tokens to neither. -/
  enqueue : op = opEnqueue → A i = A 1 →
    (Zero32At g (D + 1) → reserveOf m (A i) = reserveOf g (A i) + num g (D + 33) ∧ lamportsOf m (A i) = lamportsOf g (A i) + num g (D + 33)) ∧ (¬ Zero32At g (D + 1) → Untouched g m (A i))
  /-- What the receipt sets aside for exits leaves the reserve and stays in the vault. -/
  settle : op = opSettle → A i = A 1 → num g (A 2 + (aData + 304)) ≤ reserveOf g (A i) ∧ reserveOf m (A i) = reserveOf g (A i) - num g (A 2 + (aData + 304)) ∧ lamportsOf m (A i) = lamportsOf g (A i)
  /-- An exit in lamports takes its amount, and leaves the rent of the vault, as this run was told it, and the reserve. Where the amount is zero nothing is asked of the lamports. -/
  claim : op = opClaimExit → A i = A 0 →
    (PaysLamports g D → reserveOf m (A i) = reserveOf g (A i) ∧ num g (D + cxAmount) ≤ lamportsOf g (A i) ∧ lamportsOf m (A i) = lamportsOf g (A i) - num g (D + cxAmount) ∧
      (num g (D + cxAmount) ≠ 0 → ∃ per, RentSaid S per ∧ ((.ofNat vaultV3Len + 128) * per).toNat + reserveOf m (A i) ≤ lamportsOf m (A i))) ∧
    (¬ PaysLamports g D → Untouched g m (A i))
  close : op = opCloseConsumedInbox → A i = A 0 → Untouched g m (A i)
  /-- A refund of lamports takes its amount from both. -/
  reclaim : op = opReclaimUnconsumedInbox → A i = A 0 →
    (Zero32At g (A 1 + (aData + inMint)) → num g (A 1 + (aData + inAmount)) ≤ reserveOf g (A i) ∧ num g (A 1 + (aData + inAmount)) ≤ lamportsOf g (A i) ∧
      reserveOf m (A i) = reserveOf g (A i) - num g (A 1 + (aData + inAmount)) ∧ lamportsOf m (A i) = lamportsOf g (A i) - num g (A 1 + (aData + inAmount))) ∧
    (¬ Zero32At g (A 1 + (aData + inMint)) → Untouched g m (A i))
  escape : op = opEscapeFrozen → A i = A 1 →
    (Zero32At g (A 2 + (aData + 232)) → num g (A 2 + (aData + 304)) ≤ reserveOf g (A i) ∧ num g (A 2 + (aData + 304)) ≤ lamportsOf g (A i) ∧
      reserveOf m (A i) = reserveOf g (A i) - num g (A 2 + (aData + 304)) ∧ lamportsOf m (A i) = lamportsOf g (A i) - num g (A 2 + (aData + 304))) ∧
    (¬ Zero32At g (A 2 + (aData + 232)) → Untouched g m (A i))
  /-- A vault that the instruction is not for has the reserve that it had, and the lamports too, unless it is one of those that are paid. -/
  other : A i ≠ A (vaultPlace op) → reserveOf m (A i) = reserveOf g (A i) ∧ (lamportsOf m (A i) = lamportsOf g (A i) ∨ (∃ k ∈ payees op, A i = A k) ∧ lamportsOf g (A i) ≤ lamportsOf m (A i))

/-! ## The scans -/

namespace Watch

def isQ (r l : Q) (s : AccountScan.St) : Bool := decide (s.res = r ∧ s.lam = l)
def noLess (s : AccountScan.St) : Bool := decide (s.res = .same ∧ (s.lam = .same ∨ s.lam = .up))
def paid (s : AccountScan.St) : Bool := decide (s.res = .same ∧ s.lam = .minus) && s.covered

def solMint : Test := eq (any32 ixd 1) 0
def isCall : Test := ne (any32 ixd cxCallHash) 0
def exitSol : Test := eq (any32 ixd cxMint) 0
def recordSol : Test := eq (any32 (acct 1) (aData + inMint)) 0
def escapeSol : Test := eq (any32 (acct 2) (aData + 232)) 0

def pay (c : Nat) (self : Option Nat) (no : List Nat) (amt : HV) (held : List (Test × Bool)) (fresh : List (Nat × Nat)) : Asked := vault c self no amt held fresh false

theorem init_books : ends (pay 3 none [] none_ [] []) statements Clean.initVault (isQ .same .same) = true := by decide +kernel
theorem enqueue_books : ([4, 8].all fun c => ends (pay c none [1] none_ [] []) statements Clean.enqueue (isQ .same .same) &&
    (ends (pay c (some 1) [] (.ix 33) [(solMint, true)] []) statements Clean.enqueue (isQ .plus .plus) && ends (pay c (some 1) [] (.ix 33) [(solMint, false)] []) statements Clean.enqueue (isQ .same .same))) = true := by decide +kernel
theorem settle_books : (ends (pay 7 none [1] none_ [] []) statements Clean.settle (isQ .same .same) && ends (pay 7 (some 1) [] (.old 2 (aData + 304)) [] [(2, aData + 304)]) statements Clean.settle (isQ .minus .same)) = true := by
  decide +kernel
theorem claim_others : ([4, 5, 8].all fun c => ends (pay c none [0] none_ [] []) statements Clean.claimExit noLess && ends (pay c none [0, 2, 3] none_ [] []) statements Clean.claimExit (isQ .same .same)) = true := by decide +kernel
theorem claim_books : ([4, 5, 8].all fun c => ends (pay c (some 0) [] (.ix cxAmount) [(isCall, true)] []) statements Clean.claimExit paid &&
    (ends (pay c (some 0) [] (.ix cxAmount) [(isCall, false), (exitSol, true)] []) statements Clean.claimExit paid &&
      ends (pay c (some 0) [] (.ix cxAmount) [(isCall, false), (exitSol, false)] []) statements Clean.claimExit (isQ .same .same))) = true := by decide +kernel
theorem close_books : (ends (pay 4 none [] none_ [] []) statements Clean.closeConsumedInbox noLess && (ends (pay 4 none [2, 3] none_ [] []) statements Clean.closeConsumedInbox (isQ .same .same) &&
    ends (pay 4 (some 0) [] none_ [] []) statements Clean.closeConsumedInbox (isQ .same .same))) = true := by decide +kernel
theorem reclaim_others : ([3, 7].all fun c => ends (pay c none [0] none_ [] []) statements Clean.reclaimUnconsumedInbox noLess && ends (pay c none [0, 2] none_ [] []) statements Clean.reclaimUnconsumedInbox (isQ .same .same)) = true := by
  decide +kernel
theorem reclaim_books : ([3, 7].all fun c => ends (pay c (some 0) [] (.old 1 (aData + inAmount)) [(recordSol, true)] [(1, aData + inAmount)]) statements Clean.reclaimUnconsumedInbox (isQ .minus .minus) &&
    ends (pay c (some 0) [] (.old 1 (aData + inAmount)) [(recordSol, false)] [(1, aData + inAmount)]) statements Clean.reclaimUnconsumedInbox (isQ .same .same)) = true := by decide +kernel
theorem escape_others : ([6, 10].all fun c => ends (pay c none [1] none_ [] []) statements Clean.escapeFrozen noLess && ends (pay c none [1, 4] none_ [] []) statements Clean.escapeFrozen (isQ .same .same)) = true := by decide +kernel
theorem escape_books : ([6, 10].all fun c => ends (pay c (some 1) [] (.old 2 (aData + 304)) [(escapeSol, true)] [(2, aData + 304)]) statements Clean.escapeFrozen (isQ .minus .minus) &&
    ends (pay c (some 1) [] (.old 2 (aData + 304)) [(escapeSol, false)] [(2, aData + 304)]) statements Clean.escapeFrozen (isQ .same .same)) = true := by decide +kernel

/-! ## Tests that are known when a handler begins -/

theorem or_zero {a b c e : UInt64} : a ||| b ||| c ||| e = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := ⟨xors, by rintro ⟨rfl, rfl, rfl, rfl⟩; decide⟩

/-- Whether 32 bytes are zero, as the text asks it. -/
theorem zero_test {g : GuestMem} {e : E} {a o : Nat} (he : e.val g = some (.ofNat a)) (ho : o < 32000) (there : ∀ j, j < 4 → ∃ x, wd g (a + o + 8 * j) = some x) (b : Bool) :
    (b = true ↔ Zero32At g (a + o)) → (eq (any32 e o) 0).val g = some b ∧ (ne (any32 e o) 0).val g = some (!b) := by
  intro hb
  obtain ⟨x0, h0⟩ := there 0 (by decide)
  obtain ⟨x1, h1⟩ := there 1 (by decide)
  obtain ⟨x2, h2⟩ := there 2 (by decide)
  obtain ⟨x3, h3⟩ := there 3 (by decide)
  have ld : ∀ {k : Nat} {x : UInt64}, k < 32768 → wd g (a + k) = some x → (w8 e k).val g = some x := fun hk h => by
    show (e.val g).bind (fun a => g.load .b8 (a + off (.ofNat _))) = _
    rw [he, Option.bind_some, ofNat_off _ hk]; exact h
  have v : (any32 e o).val g = some (x0 ||| x1 ||| x2 ||| x3) := by
    unfold any32
    simp only [E.val, ld (k := o) (by omega) (by simpa using h0), ld (k := o + 8) (by omega) (by rw [← Nat.add_assoc]; simpa using h1), ld (k := o + 16) (by omega) (by rw [← Nat.add_assoc]; simpa using h2),
      ld (k := o + 24) (by omega) (by rw [← Nat.add_assoc]; simpa using h3), Option.bind_some, Option.map_some, Bop.val]
  have iff_ : (x0 ||| x1 ||| x2 ||| x3 = 0) ↔ Zero32At g (a + o) := by
    rw [or_zero]
    refine ⟨fun ⟨a0, a1, a2, a3⟩ j hj => ?_, fun z => ?_⟩
    · rcases quarter hj with rfl | rfl | rfl | rfl
      · rw [h0, a0]
      · rw [h1, a1]
      · rw [h2, a2]
      · rw [h3, a3]
    · exact ⟨Option.some.inj (h0.symm.trans (z 0 (by decide))), Option.some.inj (h1.symm.trans (z 1 (by decide))), Option.some.inj (h2.symm.trans (z 2 (by decide))), Option.some.inj (h3.symm.trans (z 3 (by decide)))⟩
  have z0 : (0 : E).val g = some 0 := rfl
  constructor
  · simp only [Test.val, Kit.eq, v, z0, Option.bind_some, Option.map_some, evalJcc64, Option.some.injEq]
    rw [Bool.eq_iff_iff, hb, ← iff_]; simp
  · simp only [Test.val, Kit.ne, v, z0, Option.bind_some, Option.map_some, evalJcc64, Option.some.injEq]
    cases b
    · have : ¬ (x0 ||| x1 ||| x2 ||| x3 = 0) := fun h => by have := hb.2 (iff_.1 h); cases this
      simpa using this
    · simpa using iff_.2 (hb.1 rfl)

end Watch

theorem rel_minus {n a b : Nat} (h : Q.minus.rel n a b) : n ≤ a ∧ b = a - n := by
  have h : b + n = a := h
  omega

theorem isQ_ok {r l : Q} {s : AccountScan.St} (h : isQ r l s = true) : s.res = r ∧ s.lam = l := of_decide_eq_true h

/-- The scan must classify both fields as unchanged. Its two numeric
relations then recover the actual reserve and lamports at the same vault. -/
theorem rel_same {s : AccountScan.St} {g m : GuestMem} {a n : Nat}
    (ok : isQ .same .same s = true)
    (r : s.res.rel n (reserveOf g a) (reserveOf m a))
    (l : s.lam.rel n (lamportsOf g a) (lamportsOf m a)) : Untouched g m a := by
  obtain ⟨hr, hl⟩ := isQ_ok ok
  rw [hr] at r
  rw [hl] at l
  exact ⟨r, l⟩

/-- Changing either stored quantity defeats every unchanged scan, even
if the amount or the rest of the scan state can be chosen afresh. -/
#tooth changed_vault_refutes_same : ∀ (g m : GuestMem) (a : Nat),
    (reserveOf m a ≠ reserveOf g a ∨ lamportsOf m a ≠ lamportsOf g a) →
    ¬ ∃ (s : AccountScan.St) (n : Nat), isQ .same .same s = true ∧
      s.res.rel n (reserveOf g a) (reserveOf m a) ∧
      s.lam.rel n (lamportsOf g a) (lamportsOf m a) := by
  rintro g m a changed ⟨s, n, ok, r, l⟩
  have h := rel_same ok r l
  exact changed.elim (fun ne => ne h.1) (fun ne => ne h.2)

section
variable {S : Runtime} {g₀ g m : GuestMem} {op c D l i : Nat} {A L : Nat → Nat}

/-- **The lamports and the `sol_reserve` of every vault that an instruction is given**, after it. -/
theorem clean_vault_sol_reserve_accounting_sound (H : AccountScan.Calls S) (B : Began g₀ g c A L D l) (r : Dispatched S g m op) (hi : i < c) (v : IsVault g (D + l) (A i)) : Accounted S g m A D op i := by
  have hc := r.counts B
  have w := B.walked
  have high := w.high; have low := w.low; have ci := input_eq; have d5 := aData_eq
  -- One scan and what it says of the two numbers.
  have go : ∀ {body : Stm} {n : Nat}, body.eval S statements (n + 1) 1 g = .ok m → ∀ {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {ok : AccountScan.St → Bool} {N : UInt64},
      ends (pay c self no amt held fresh) statements body ok = true → (∀ k, self = some k → k < c ∧ A k = A i) → (∀ j ∈ no, j < c → A j ≠ A i) → (∀ x ∈ held, x.1.val g = some x.2) →
      (∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) → ∃ s, ok s = true ∧ s.res.rel N.toNat (reserveOf g (A i)) (reserveOf m (A i)) ∧ s.lam.rel N.toNat (lamportsOf g (A i)) (lamportsOf m (A i)) ∧
        (s.covered = true → N = 0 ∨ Covered S m (A i)) := fun r _ _ _ _ _ _ _ h hs hn hh ha => by
    obtain ⟨s, k, I⟩ := ran H B hi v r h hs hn hh ha
    exact ⟨s, k, (I.track trivial).res, (I.track trivial).lam, (I.track trivial).covered⟩
  have still : ∀ {body : Stm} {n : Nat}, body.eval S statements (n + 1) 1 g = .ok m → ∀ {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {N : UInt64},
      ends (pay c self no amt held fresh) statements body (isQ .same .same) = true → (∀ k, self = some k → k < c ∧ A k = A i) → (∀ j ∈ no, j < c → A j ≠ A i) → (∀ x ∈ held, x.1.val g = some x.2) →
      (∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) → Untouched g m (A i) := fun r _ _ _ _ _ _ h hs hn hh ha => by
    obtain ⟨s, k, h1, h2, -⟩ := go r h hs hn hh ha
    exact rel_same k h1 h2
  have taken : ∀ {body : Stm} {n : Nat}, body.eval S statements (n + 1) 1 g = .ok m → ∀ {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {N : UInt64},
      ends (pay c self no amt held fresh) statements body (isQ .minus .minus) = true → (∀ k, self = some k → k < c ∧ A k = A i) → (∀ j ∈ no, j < c → A j ≠ A i) → (∀ x ∈ held, x.1.val g = some x.2) →
      (∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) → N.toNat ≤ reserveOf g (A i) ∧ N.toNat ≤ lamportsOf g (A i) ∧ reserveOf m (A i) = reserveOf g (A i) - N.toNat ∧ lamportsOf m (A i) = lamportsOf g (A i) - N.toNat :=
      fun r _ _ _ _ _ _ h hs hn hh ha => by
    obtain ⟨s, k, h1, h2, -⟩ := go r h hs hn hh ha
    obtain ⟨e1, e2⟩ := isQ_ok k
    rw [e1] at h1; rw [e2] at h2
    exact ⟨(rel_minus h1).1, (rel_minus h2).1, (rel_minus h1).2, (rel_minus h2).2⟩
  have paid_ : ∀ {body : Stm} {n : Nat}, body.eval S statements (n + 1) 1 g = .ok m → ∀ {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {N : UInt64},
      ends (pay c self no amt held fresh) statements body paid = true → (∀ k, self = some k → k < c ∧ A k = A i) → (∀ j ∈ no, j < c → A j ≠ A i) → (∀ x ∈ held, x.1.val g = some x.2) →
      (∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) → reserveOf m (A i) = reserveOf g (A i) ∧ N.toNat ≤ lamportsOf g (A i) ∧ lamportsOf m (A i) = lamportsOf g (A i) - N.toNat ∧
        (N.toNat ≠ 0 → ∃ per, RentSaid S per ∧ ((.ofNat vaultV3Len + 128) * per).toNat + reserveOf m (A i) ≤ lamportsOf m (A i)) := fun r _ _ _ _ _ _ h hs hn hh ha => by
    obtain ⟨s, k, h1, h2, h3⟩ := go r h hs hn hh ha
    obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
    obtain ⟨e1, e2⟩ := of_decide_eq_true k1
    rw [e1] at h1; rw [e2] at h2
    exact ⟨h1, (rel_minus h2).1, (rel_minus h2).2, fun nz => (h3 k2).resolve_left fun e => nz (by rw [e]; rfl)⟩
  -- Another vault, that may be paid.
  have aside : ∀ {body : Stm} {n k : Nat} {ps : List Nat}, body.eval S statements (n + 1) 1 g = .ok m → A i ≠ A k →
      (ends (pay c none [k] none_ [] []) statements body noLess && ends (pay c none (k :: ps) none_ [] []) statements body (isQ .same .same)) = true →
      reserveOf m (A i) = reserveOf g (A i) ∧ (lamportsOf m (A i) = lamportsOf g (A i) ∨ (∃ k ∈ ps, A i = A k) ∧ lamportsOf g (A i) ≤ lamportsOf m (A i)) := fun {body n k ps} r ne h => by
    rw [Bool.and_eq_true] at h
    by_cases p : ∃ k ∈ ps, A i = A k
    · obtain ⟨s, q, h1, h2, -⟩ := go r h.1 (fun _ q => (by cases q)) (fun j hj _ => by cases List.mem_singleton.1 hj; exact ne.symm) (fun _ h => (by cases h)) ix_amt
      obtain ⟨e1, e2⟩ := of_decide_eq_true q
      rw [e1] at h1
      refine ⟨h1, ?_⟩
      rcases e2 with e2 | e2 <;> rw [e2] at h2
      · exact .inl h2
      · exact .inr ⟨p, h2⟩
    · have := still r h.2 (fun _ q => (by cases q)) (fun j hj _ => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ne.symm
        · exact fun e => p ⟨j, hj, e.symm⟩) (fun _ h => (by cases h)) ix_amt
      exact ⟨this.1, .inl this.2⟩
  have aside0 : ∀ {body : Stm} {n k : Nat}, body.eval S statements (n + 1) 1 g = .ok m → A i ≠ A k → ends (pay c none [k] none_ [] []) statements body (isQ .same .same) = true →
      reserveOf m (A i) = reserveOf g (A i) ∧ (lamportsOf m (A i) = lamportsOf g (A i) ∨ (∃ k ∈ payees op, A i = A k) ∧ lamportsOf g (A i) ≤ lamportsOf m (A i)) := fun r ne h => by
    have := still r h (fun _ q => (by cases q)) (fun j hj _ => by cases List.mem_singleton.1 hj; exact ne.symm) (fun _ h => (by cases h)) ix_amt
    exact ⟨this.1, .inl this.2⟩
  -- The instruction's data and the accounts can be read, for the program's address after them can.
  obtain ⟨px, -, hp⟩ := v.owner 3 (by decide)
  have data : ∀ {o j : Nat}, o + 8 * j ≤ l + 24 → ∃ x, wd g (D + o + 8 * j) = some x := fun h => there_before B.flat hp (by omega) (by omega) (by omega)
  have acc : ∀ {k o j : Nat}, k < c → o + 8 * j ≤ 10000 → ∃ x, wd g (A k + o + 8 * j) = some x := fun {k o j} hk h => by
    have t := w.walk.top k hk; have lo := w.walk.low k hk; have s := span_ge (L k); rw [least_eq] at s
    exact there_before B.flat hp (by omega) (by omega) (by omega)
  have vd : ixd.val g = some (.ofNat D) := (at_val ..).trans w.data
  have va : ∀ {k : Nat}, k < c → (acct k).val g = some (.ofNat (A k)) := fun hk => (at_val ..).trans (w.walk.table _ hk)
  have selfs : ∀ {k : Nat}, k < c → A i = A k → ∀ k', some k = some k' → k' < c ∧ A k' = A i := fun hk e _ q => by cases q; exact ⟨hk, e.symm⟩
  have nobody : ∀ j ∈ ([] : List Nat), j < c → A j ≠ A i := fun _ h => by cases h
  cases r with
  | initVault r =>
    cases List.mem_singleton.1 hc
    have u := still r init_books (fun _ q => (by cases q)) nobody (fun _ h => (by cases h)) ix_amt
    exact ⟨fun _ => u, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ => ⟨u.1, .inl u.2⟩⟩
  | enqueue r =>
    have bk := List.all_eq_true.mp enqueue_books c hc
    simp only [Bool.and_eq_true] at bk
    have c1 : 1 < c := by simp only [accountCounts, opEnqueue, List.mem_cons, List.not_mem_nil, or_false] at hc; omega
    have long : 113 ≤ l := by
      obtain ⟨m1, h1, r1⟩ := all_ok r
      rw [need_same h1] at r1
      obtain ⟨m2, h2, -⟩ := all_ok r1
      obtain ⟨x, y, hx, hy, le⟩ := le_held (must_ok h2).1
      cases hx
      cases ((at_val ..).trans w.long).symm.trans hy
      rwa [lit_toNat (n := l) (by omega), show (UInt64.ofNat enqueueHeaderIxLen).toNat = 113 from rfl] at le
    refine ⟨fun e => (by cases e), fun _ e => ?_, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun ne => aside0 r ne bk.1⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain ⟨s, k, h1, h2, -⟩ := go r bk.2.1 (selfs c1 e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact (zero_test vd (by decide) (fun j hj => data (by omega)) true (by simp [z])).1) ix_amt
      obtain ⟨e1, e2⟩ := isQ_ok k
      rw [e1] at h1; rw [e2] at h2
      exact ⟨h1, h2⟩
    · exact still r bk.2.2 (selfs c1 e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact (zero_test vd (by decide) (fun j hj => data (by omega)) false (by simp [z])).1) ix_amt
  | settle r =>
    cases List.mem_singleton.1 hc
    have bk := settle_books
    simp only [Bool.and_eq_true] at bk
    refine ⟨fun e => (by cases e), fun e => (by cases e), fun _ e => ?_, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun ne => aside0 r ne bk.1⟩
    obtain ⟨s, k, h1, h2, -⟩ := go r bk.2 (selfs (by decide) e) nobody (fun _ h => (by cases h)) old_amt
    obtain ⟨e1, e2⟩ := isQ_ok k
    rw [e1] at h1; rw [e2] at h2
    exact ⟨(rel_minus h1).1, (rel_minus h1).2, h2⟩
  | claimExit r =>
    have c0 : 0 < c := by omega
    have bk := List.all_eq_true.mp claim_books c hc
    simp only [Bool.and_eq_true] at bk
    have long : l = 481 := by
      obtain ⟨m1, h1, r1⟩ := all_ok r
      rw [need_same h1] at r1
      obtain ⟨m2, h2, -⟩ := all_ok r1
      obtain ⟨x, hx, hy⟩ := eq_held (must_ok h2).1
      cases hy
      have e := congrArg UInt64.toNat (Option.some.inj (((at_val ..).trans w.long).symm.trans hx))
      rwa [lit_toNat (n := l) (by omega), show (UInt64.ofNat claimExitIxLen).toNat = 481 from rfl] at e
    refine ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ e => ?_, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun ne => aside r ne (List.all_eq_true.mp claim_others c hc)⟩
    have call : ∀ b : Bool, (b = true ↔ Zero32At g (D + cxCallHash)) → isCall.val g = some (!b) := fun b hb => (zero_test vd (by decide) (fun j hj => data (by have : cxCallHash = 97 := rfl; omega)) b hb).2
    have mint : ∀ b : Bool, (b = true ↔ Zero32At g (D + cxMint)) → exitSol.val g = some b := fun b hb => (zero_test vd (by decide) (fun j hj => data (by have : cxMint = 17 := rfl; omega)) b hb).1
    by_cases z : Zero32At g (D + cxCallHash)
    · have h1 := call true (by simp [z])
      by_cases y : Zero32At g (D + cxMint)
      · have h2 := mint true (by simp [y])
        refine ⟨fun _ => paid_ r bk.2.1 (selfs c0 e) nobody (fun x hx => ?_) ix_amt, fun no => absurd (.inr y) no⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h1
        · exact h2
      · have h2 := mint false (by simp [y])
        refine ⟨fun yes => absurd yes fun h => h.elim (fun h => h z) y, fun _ => still r bk.2.2 (selfs c0 e) nobody (fun x hx => ?_) ix_amt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h1
        · exact h2
    · have h1 := call false (by simp [z])
      exact ⟨fun _ => paid_ r bk.1 (selfs c0 e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact h1) ix_amt, fun no => absurd (.inl z) no⟩
  | closeConsumedInbox r =>
    cases List.mem_singleton.1 hc
    have bk := close_books
    simp only [Bool.and_eq_true] at bk
    refine ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ e => ?_, fun e => (by cases e), fun e => (by cases e), fun ne => ?_⟩
    · exact still r bk.2.2 (selfs (by decide) e) nobody (fun _ h => (by cases h)) ix_amt
    · by_cases p : A i = A 2 ∨ A i = A 3
      · obtain ⟨s, q, h1, h2, -⟩ := go r bk.1 (fun _ q => (by cases q)) nobody (fun _ h => (by cases h)) ix_amt
        obtain ⟨e1, e2⟩ := of_decide_eq_true q
        rw [e1] at h1
        refine ⟨h1, ?_⟩
        rcases e2 with e2 | e2 <;> rw [e2] at h2
        · exact .inl h2
        · refine .inr ⟨?_, h2⟩
          rcases p with p | p
          · exact ⟨2, by decide, p⟩
          · exact ⟨3, by decide, p⟩
      · have := still r bk.2.1 (fun _ q => (by cases q)) (fun j hj _ e => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl
            · exact p (.inl e.symm)
            · exact p (.inr e.symm)) (fun _ h => (by cases h)) ix_amt
        exact ⟨this.1, .inl this.2⟩
  | reclaimUnconsumedInbox r =>
    have c1 : 1 < c := by simp only [accountCounts, opReclaimUnconsumedInbox, List.mem_cons, List.not_mem_nil, or_false] at hc; omega
    have bk := List.all_eq_true.mp reclaim_books c hc
    simp only [Bool.and_eq_true] at bk
    refine ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ e => ?_, fun e => (by cases e), fun ne => aside r ne (List.all_eq_true.mp reclaim_others c hc)⟩
    have mint : ∀ b : Bool, (b = true ↔ Zero32At g (A 1 + (aData + inMint))) → recordSol.val g = some b := fun b hb => (zero_test (va c1) (by decide) (fun j hj => acc c1 (by have : inMint = 24 := rfl; omega)) b hb).1
    refine ⟨fun z => taken r bk.1 (selfs (by omega) e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact mint true (by simp [z])) old_amt,
      fun z => still r bk.2 (selfs (by omega) e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact mint false (by simp [z])) old_amt⟩
  | escapeFrozen r =>
    have c2 : 2 < c := by simp only [accountCounts, opEscapeFrozen, List.mem_cons, List.not_mem_nil, or_false] at hc; omega
    have bk := List.all_eq_true.mp escape_books c hc
    simp only [Bool.and_eq_true] at bk
    refine ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ e => ?_, fun ne => aside r ne (List.all_eq_true.mp escape_others c hc)⟩
    have mint : ∀ b : Bool, (b = true ↔ Zero32At g (A 2 + (aData + 232))) → escapeSol.val g = some b := fun b hb => (zero_test (va c2) (by decide) (fun j hj => acc c2 (by omega)) b hb).1
    refine ⟨fun z => taken r bk.1 (selfs (by omega) e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact mint true (by simp [z])) old_amt,
      fun z => still r bk.2 (selfs (by omega) e) nobody (fun x hx => by cases List.mem_singleton.1 hx; exact mint false (by simp [z])) old_amt⟩

open Classical in
/-- **The lamports that a vault holds beyond its reserve.** A settlement for the vault adds the total of its exits, a claim in lamports for the vault takes the exit's amount, and `rise` is what it was paid as one of the `payees` of an
instruction. So they fall by claims alone, and `Accounted.claim` says what each of those leaves. -/
theorem clean_vault_surplus (H : AccountScan.Calls S) (B : Began g₀ g c A L D l) (r : Dispatched S g m op) (hi : i < c) (v : IsVault g (D + l) (A i)) :
    ∃ rise : Nat, (rise ≠ 0 → ∃ k ∈ payees op, A i = A k) ∧
      (lamportsOf m (A i) : Int) - reserveOf m (A i) = (lamportsOf g (A i) : Int) - reserveOf g (A i) + (if op = opSettle ∧ A i = A 1 then (num g (A 2 + (aData + 304)) : Int) else 0)
        - (if op = opClaimExit ∧ A i = A 0 ∧ PaysLamports g D then (num g (D + cxAmount) : Int) else 0) + rise := by
  have K := clean_vault_sol_reserve_accounting_sound H B r hi v
  have flat : Untouched g m (A i) → (lamportsOf m (A i) : Int) - reserveOf m (A i) = (lamportsOf g (A i) : Int) - reserveOf g (A i) := fun ⟨a, b⟩ => by rw [a, b]
  by_cases e : A i = A (vaultPlace op)
  · refine ⟨0, fun h => absurd rfl h, ?_⟩
    cases r with
    | initVault => simpa [opInitVault, opSettle, opClaimExit] using flat (K.init rfl)
    | closeConsumedInbox => simpa [opCloseConsumedInbox, opSettle, opClaimExit] using flat (K.close rfl e)
    | settle =>
      obtain ⟨a, b, d⟩ := K.settle rfl e
      have e : A i = A 1 := e
      rw [ite_eq_left (show opSettle = opSettle ∧ A i = A 1 from ⟨rfl, e⟩), ite_eq_right (fun h => absurd h.1 (by decide)), b, d]; omega
    | enqueue =>
      obtain ⟨a, b⟩ := K.enqueue rfl e
      rw [ite_eq_right (fun h => absurd h.1 (by decide)), ite_eq_right (fun h => absurd h.1 (by decide))]
      by_cases z : Zero32At g (D + 1)
      · obtain ⟨x, y⟩ := a z; rw [x, y]; omega
      · have := flat (b z); omega
    | claimExit =>
      obtain ⟨a, b⟩ := K.claim rfl e
      have e : A i = A 0 := e
      rw [ite_eq_right (fun h => absurd h.1 (by decide))]
      by_cases z : PaysLamports g D
      · obtain ⟨x, y, t, -⟩ := a z
        rw [ite_eq_left ⟨rfl, e, z⟩, x, t]; omega
      · have := flat (b z)
        rw [ite_eq_right (fun h => z h.2.2)]; omega
    | reclaimUnconsumedInbox =>
      obtain ⟨a, b⟩ := K.reclaim rfl e
      rw [ite_eq_right (fun h => absurd h.1 (by decide)), ite_eq_right (fun h => absurd h.1 (by decide))]
      by_cases z : Zero32At g (A 1 + (aData + inMint))
      · obtain ⟨x, y, t, u⟩ := a z; rw [t, u]; omega
      · have := flat (b z); omega
    | escapeFrozen =>
      obtain ⟨a, b⟩ := K.escape rfl e
      rw [ite_eq_right (fun h => absurd h.1 (by decide)), ite_eq_right (fun h => absurd h.1 (by decide))]
      by_cases z : Zero32At g (A 2 + (aData + 232))
      · obtain ⟨x, y, t, u⟩ := a z; rw [t, u]; omega
      · have := flat (b z); omega
  · obtain ⟨a, b⟩ := K.other e
    have n1 : ¬ (op = opSettle ∧ A i = A 1) := fun ⟨h, h'⟩ => e (by rw [h]; exact h')
    have n2 : ¬ (op = opClaimExit ∧ A i = A 0 ∧ PaysLamports g D) := fun ⟨h, h', _⟩ => e (by rw [h]; exact h')
    rw [ite_eq_right n1, ite_eq_right n2, a]
    rcases b with b | ⟨p, b⟩
    · exact ⟨0, fun h => absurd rfl h, by rw [b]; omega⟩
    · exact ⟨lamportsOf m (A i) - lamportsOf g (A i), fun _ => p, by omega⟩

/-- The premises about the runtime are met: on the chains of `OneRuntime` the books are so for every program. -/
theorem clean_vault_accounting_on_a_chain (ch : Chain) (I : PanZk.Zkvm.SolanaSquared.Book.Dg) (B : Began g₀ g c A L D l) (r : Dispatched (ch.run I) g m op) (hi : i < c) (v : IsVault g (D + l) (A i)) :
    Accounted (ch.run I) g m A D op i := clean_vault_sol_reserve_accounting_sound (run_calls ch I) B r hi v
end

#assert_std_axioms rel_same changed_vault_refutes_same
#assert_std_axioms clean_vault_sol_reserve_accounting_sound clean_vault_surplus clean_vault_accounting_on_a_chain

end SolanaLift.Vault.Clean
