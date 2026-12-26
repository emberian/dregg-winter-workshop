-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Asked
import SolanaLift.Vault.Invokes
import SolanaLift.Vault.NodeEnds
import SolanaLift.Vault.TrampolineOrder

/-!
# The deployed pair: the node's vault program and its trampoline

`vault_node.so` (`Node.build`) and `trampoline.so` (`Trampoline.build`), and any other programs, written by anybody. What is said here is of runs of those files on trjitt's machine that end with success, whatever
accounts and data they were given; a transaction of which one instruction fails leaves nothing.

* **Nobody comes back.** `node_invokes`: whoever `vault_node.so` invokes is the System program or a token program. So while it runs, no program is invoked that could call it (`never_within_itself`): with Solana's rule
  that a program is called again from below by itself alone, whatever the other programs do; and without that rule, when the System program and the token programs invoke nobody (`never_within_itself'`).
  `CLAIM`, which the trampoline asks for, invokes nobody at all (`claim_invokes_nobody`).
* **The trampoline claims first.** `Trampoline.trampoline_claims_first`: before anything else is invoked the program of its sixth account came back, and what it invokes then, the program of its seventh, is the last thing
  that it does. The two are not one, and neither is the trampoline (`Trampoline.trampoline_apart`).
* **Every run, of every vault.** `node_run`: a run is one of the 23 instructions, was given as many accounts and as much data as that names, and leaves every vault among its accounts, wherever it was given, as `Kept`
  says: the terms are as they were, the counts of the queue and of the input log do not go down, nor does the slot of the last settlement, and the ledger's state changes by a settlement alone, by a finished check
  of the program's own that is of this vault, its next batch and its state. A vault that was none before was opened (`Born`), and says when it ends and what its proofs are of.
  `terms_stay`: so if every vault said so before, every one does after.

What is not said. An escape for an account of a key (`Out.escapeKey`, `ESCAPE` with a second byte other than zero) runs a program that the account brings, on a stack of its own, and the run on symbols does not follow
it: `node_run` says of it who is invoked and what is asked, and not what it leaves. Of the record that `ESCAPE` marks (`Way.derived`) nothing is said: it is at an address of seeds that no vault has.
-/

namespace SolanaLift.Vault.Node
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## Whom the program invokes -/

def numbers : List Nat := List.range Node.statements.length
theorem outside_alone (f : Nat) (_ : numbers.contains f = true) (b : Stm) (e : Node.statements[f]? = some b) : (b.only outside numbers.contains []).isSome = true :=
  List.all_eq_true.mp node_only_system_or_token_cpi b (List.mem_of_getElem? e)

section
variable {S : Runtime} {h : SyscallHandler} {vm v : VmState} {k : Nat}

/-- **Whoever `vault_node.so` invokes, in a run that ends with success, is the System program or a token program.** Nothing is asked of its input. -/
theorem node_invokes (K : LaysOut S) (F : Flat vm.mem) {n : Nat} {q : List UInt64} (i : InvokedIn S Node.statements n 0 Node.main vm.mem q) : outside q = true :=
  invokes_only K outside_alone (outside_alone 0 (by decide) _ rfl) F i

/-- The functions that a claim calls, and none of them invokes anybody. -/
def claimFns : List Nat := [1, 2, 3, 9]
theorem claim_alone : (claimFns.all fun f => match Node.statements[f]? with | some b => (b.only (fun _ => false) claimFns.contains []).isSome | none => true) = true ∧
    (claim.only (fun _ => false) claimFns.contains []).isSome = true := by decide +kernel

/-- **A claim invokes nobody**: not the account that is paid, nor whoever asked for it. -/
theorem claim_invokes_nobody (K : LaysOut S) {n d : Nat} {g : GuestMem} (F : Flat g) (q : List UInt64) : ¬ InvokedIn S Node.statements n d claim g q := fun i => by
  have := invokes_only K (fun f hf b e => all_only claim_alone.1 f hf b e) claim_alone.2 F i
  cases this
end

/-! ## Who is running

A stack of programs, the one that runs first and below it those that wait for it. `invokes p q` is that `p` may invoke `q`. Every stack that there is in a transaction, at any moment, is one that calls alone lead to: one that
returns leaves the stack that was there. -/

/-- `vault_node.so`, at the address `I`, invokes `q` in some run. -/
def NodeInvokes (q : List UInt64) : Prop :=
  ∃ (S : Runtime) (out : Assembled) (h : SyscallHandler) (vm v : VmState) (k : Nat), Node.build = .ok out ∧ LaysOut S ∧ Answers h S ∧ Entry vm ∧ Flat vm.mem ∧ Accepts out.prog h k vm v ∧ InvokedIn S Node.statements k 0 Node.main vm.mem q

/-- With Solana's rule: a program that waits is invoked by itself alone (`ReentrancyNotAllowed`). Of a program other than `I` nothing is asked. -/
inductive Stack (I : List UInt64) : List (List UInt64) → Prop where
  | sent (p : List UInt64) : Stack I [p]
  | call {p q : List UInt64} {below : List (List UInt64)} (s : Stack I (p :: below)) (may : p = I → NodeInvokes q) (rule : q ∈ p :: below → q = p) : Stack I (q :: p :: below)

/-- Without it, where the System program and the token programs invoke nobody. -/
inductive Stack' (I : List UInt64) : List (List UInt64) → Prop where
  | sent (p : List UInt64) : Stack' I [p]
  | call {p q : List UInt64} {below : List (List UInt64)} (s : Stack' I (p :: below)) (may : p = I → NodeInvokes q) (leaf : outside p = false) : Stack' I (q :: p :: below)

theorem NodeInvokes.outside {q : List UInt64} (i : NodeInvokes q) : outside q = true := by
  obtain ⟨S, out, h, vm, v, k, -, K, -, -, F, -, i⟩ := i
  exact node_invokes K F i

/-- **No program that the vault's program waits for can have it run again**, whatever the others are: it is on no stack twice. -/
theorem never_within_itself {I : List UInt64} (own : outside I = false) {st : List (List UInt64)} (s : Stack I st) : st.count I ≤ 1 := by
  induction s with
  | sent p => by_cases h : p = I <;> simp [h]
  | @call p q below s may rule ih =>
    rw [List.count_cons]
    by_cases h : q = I
    · subst h
      by_cases m : q ∈ p :: below
      · have e := rule m
        have := (may e.symm).outside
        rw [own] at this; cases this
      · rw [List.count_eq_zero.2 m]; simp
    · simp only [beq_iff_eq, h, ite_false]; exact ih

/-- **The same without Solana's rule.** Under a run of it that waits there is at most one more, of the System program or of a token program. -/
theorem never_within_itself' {I : List UInt64} (own : outside I = false) {st : List (List UInt64)} (s : Stack' I st) : st.count I ≤ 1 := by
  have all : ∀ {st : List (List UInt64)}, Stack' I st → (I ∉ st) ∨ (∃ below, st = I :: below ∧ I ∉ below) ∨ ∃ q below, st = q :: I :: below ∧ Node.outside q = true ∧ I ∉ below := by
    intro st s
    induction s with
    | sent p =>
      by_cases h : p = I
      · exact .inr (.inl ⟨[], by rw [h], by simp⟩)
      · exact .inl (by simpa using fun e => h e.symm)
    | @call p q below s may leaf ih =>
      rcases ih with no | ⟨b, e, no⟩ | ⟨q', b, e, o, -⟩
      · by_cases h : q = I
        · exact .inr (.inl ⟨_, by rw [h], no⟩)
        · exact .inl fun m => (List.mem_cons.1 m).elim (fun e => h e.symm) no
      · cases e
        exact .inr (.inr ⟨q, _, rfl, (may rfl).outside, no⟩)
      · cases e; rw [o] at leaf; cases leaf
  rcases all s with no | ⟨b, rfl, no⟩ | ⟨q, b, rfl, o, no⟩
  · rw [List.count_eq_zero.2 no]; decide
  · rw [List.count_cons_self, List.count_eq_zero.2 no]; decide
  · have ne : q ≠ I := by rintro rfl; rw [own] at o; cases o
    rw [List.count_cons_of_ne ne, List.count_cons_self, List.count_eq_zero.2 no]; decide

/-- A guest that the trampoline invokes, from a claim that the vault's program is still at: there is no such stack. -/
theorem tooth_reentrant_guest_rejected {I : List UInt64} (own : outside I = false) (guest : List UInt64) (below : List (List UInt64)) : ¬ Stack I (I :: guest :: I :: below) := fun s => by
  have := never_within_itself own s
  by_cases h : guest = I
  · subst h; simp only [List.count_cons_self] at this; omega
  · rw [List.count_cons_self, List.count_cons_of_ne h, List.count_cons_self] at this; omega

/-! ## What each instruction asks for -/

/-- How many accounts and how many bytes of data each asks for before anything else. -/
def asks : List (Nat × Nat × Nat) := [
  (32, 4, Life.openLen), (33, 4, 59), (34, 8, Settle.headerLen + 1), (35, 4, Crossing.claimLen), (37, 10, Stakers.bondLen), (38, 4, 9), (39, 6, 1), (40, 8, 2), (41, 6, 66), (48, 2, 1), (49, 3, 2), (50, 3, 33), (60, 1, 1),
  (61, 4, 1), (62, 5, 2 + Life.openingLen), (66, 3, 1), (69, 8, 1), (77, 10, 1), (78, 6, 1), (80, 4, 46), (82, 1, 2), (84, 5, 74), (100, 3, 1)]

theorem asks_first : (handlers.zip asks).all (fun (x, a) => decide (x.1 = a.1) && x.2.atLeast countAt a.2.1 && x.2.atLeast lenAt a.2.2) = true ∧ handlers.length = asks.length := by decide +kernel

/-! ## Every run -/

/-- Each is of the instruction in its place, and of accounts that the instruction asks for. -/
theorem ways_are : ((handlers.zip asks).zip ways).all (fun ((x, a), w) => decide (x.1 = w.op) && w.accounts.all (· < a.2.1) && (decide (x.1 = Life.opEscape) || decide (x.2 = w.handler))) = true ∧ ways.length = asks.length := by decide +kernel

section
variable {S : Runtime} {h : SyscallHandler} {vm v : VmState} {k : Nat} {g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {out : Assembled}

/-- A success of the file is that of one of its instructions, from the accounts that it was given. -/
theorem node_began (b : Node.build = .ok out) (hS : Answers h S) (V : Entry vm) (F : Flat vm.mem) (e : Accepts out.prog h k vm v) :
    ∃ n g c A L D l, Began vm.mem g c A L D l ∧ ∃ x ∈ handlers, wd g tagAt = some (.ofNat x.1) ∧ ∃ m, x.2.eval S Node.statements n 1 g = .ok m ∧ (wd m tagAt = some (.ofNat x.1) → v.mem = m) := by
  have r := node_accepted b hS V e
  cases k with
  | zero => cases r
  | succ n =>
    have r : (mainOf handlers fNodeHandlers).eval S Node.statements (n + 1) 0 vm.mem = .ok v.mem := r
    obtain ⟨m0, m1, tag, F1, h0, -, K1, t, x, hx, rfl, m, r, fin⟩ := table_runs (fun j x hx => by
      have small : (handlers.zipIdx.all fun (x, j) => decide (Node.statements[fNodeHandlers + (0 + j)]? = some x.2)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp small (x, j) (List.mem_zipIdx_iff_getElem?.2 hx))) node_opcodes_nodup
      (fun x hx => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide +kernel) x hx)) F r
    obtain ⟨c, A, L, D, l, K0, w⟩ := walked F h0
    have t0 : tagAt = heap + 1176 := rfl
    refine ⟨n, m1, c, A, L, D, l, ⟨F1, w.keeps K0.flat K1 ?_, K0.trans (K1.widen ?_)⟩, x, hx, by rw [← at_val]; exact t, m, r, fun e => fin (by rw [at_val]; exact e)⟩
    · intro x hx; cases List.mem_singleton.1 hx; simp only [t0, heap, input]; omega
    · intro x hx; cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩

/-- What was asked first was there. -/
theorem asked_there (B : Began vm.mem g c A L D l) {x : Nat × Stm} {a : Nat × Nat × Nat} (hx : (x, a) ∈ handlers.zip asks) {n : Nat} (r : x.2.eval S Node.statements (n + 1) 1 g = .ok g') : a.2.1 ≤ c ∧ a.2.2 ≤ l := by
  have q := List.all_eq_true.mp asks_first.1 (x, a) hx
  simp only [Bool.and_eq_true] at q
  have few := B.walked.few; have := B.walked.high
  obtain ⟨u, h1, h2⟩ := atLeast_ok B.flat r (by decide) q.1.2
  obtain ⟨w, h3, h4⟩ := atLeast_ok B.flat r (by decide) q.2
  rw [B.walked.count] at h1; cases h1
  rw [B.walked.long] at h3; cases h3
  rw [lit_toNat (by omega)] at h2 h4
  exact ⟨h2, h4⟩

/-- The run of an instruction, by its way. -/
theorem says_of (T : Tidy' S) (Y : SystemDoes S) (W : Whole g D l) (B : Began vm.mem g c A L D l) {x : Nat × Stm} {a : Nat × Nat × Nat} {w : Way} (hx : ((x, a), w) ∈ (handlers.zip asks).zip ways) {n : Nat}
    (r : x.2.eval S Node.statements (n + 1) 1 g = .ok g') (key : x.1 = Life.opEscape → g.load .b1 (.ofNat (D + 1)) = some 0) : w.op = x.1 ∧ w.Says g g' c A D l := by
  have q := List.all_eq_true.mp ways_are.1 _ hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at q
  obtain ⟨⟨op, few⟩, is⟩ := q
  have hw := (List.of_mem_zip hx).2
  have there := asked_there B (List.of_mem_zip hx).1 r
  have go := fun {g'} r => Way.sound (g' := g') T Y W B w (List.all_eq_true.mp ways_fit w hw) (ways_end w hw) (fun i hi => Nat.lt_of_lt_of_le (few i hi) there.1) (n := n) r
  refine ⟨op.symm, ?_⟩
  by_cases esc : x.1 = Life.opEscape
  · -- It is not by a key.
    have ew : w = leaveWay := by
      have one : (ways.all fun w => decide (w.op ≠ Life.opEscape) || decide (w.op = leaveWay.op ∧ w.accounts = leaveWay.accounts)) = true := by decide +kernel
      have uniq : ∀ w ∈ ways, w.op = Life.opEscape → w = leaveWay := by
        simp only [ways, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun e => absurd e (by decide)
      exact uniq w hw (op.symm.trans esc)
    subst ew
    have hh : x.2 = Out.escape := by
      have : (handlers.all fun x => decide (x.1 ≠ Life.opEscape) || decide (x.2 = Out.escape)) = true := by decide +kernel
      have := List.all_eq_true.mp this x (List.of_mem_zip (List.of_mem_zip hx).1).1
      simpa [esc] using this
    rw [hh] at r
    have z := key esc
    obtain ⟨m1, r1, r3⟩ := all_ok r
    obtain ⟨m2, r2, r4⟩ := all_ok r3
    have e1 := need_same r1
    obtain ⟨-, e2⟩ := must_ok r2
    subst e1; subst e2
    have t : (Kit.eq (w1 ixd 1) 0).val m2 = some true := by
      have h1 : (w1 ixd 1).val m2 = some 0 := by
        show ((at_ dataAt).val m2).bind (fun a => m2.load .b1 (a + off (.ofNat 1))) = _
        rw [at_val, B.walked.data]
        show m2.load .b1 (.ofNat D + off (.ofNat 1)) = _
        rw [off_nat (by decide), ofNat_add]; exact z
      show ((w1 ixd 1).val m2).bind _ = _
      rw [h1]; rfl
    refine go ?_
    have r5 : (match (Kit.eq (w1 ixd 1) 0).val m2 with | none => Res.no | some true => Life.escape.eval S Node.statements (n + 1) 1 m2 | some false => Out.escapeKey.eval S Node.statements (n + 1) 1 m2) = .ok g' := r4
    rw [t] at r5; exact r5
  · rcases is with e | e
    · exact absurd e esc
    · exact go (by rw [← e]; exact r)

/-- What a run of `vault_node.so` was, and what it left. `g` is the memory after the program walked its accounts, which is what it was given but for words of the heap (`Began.kept`); `v` is where it ended. -/
structure Ran (S : Runtime) (vm v : VmState) (k : Nat) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) (op : Nat) : Prop where
  /-- It is one of the 23, by the first byte of the data. -/
  is : op ∈ handlers.map (·.1)
  /-- And was given what that asks for. -/
  given : ∀ a ∈ asks, a.1 = op → a.2.1 ≤ c ∧ a.2.2 ≤ l
  invoked : ∀ q, InvokedIn S Node.statements k 0 Node.main vm.mem q → outside q = true
  says : (op = Life.opEscape → g.load .b1 (.ofNat (D + 1)) = some 0) → ∃ w ∈ ways, w.op = op ∧ w.Says g v.mem c A D l

/-- **Every run of `vault_node.so` that ends with success.** -/
theorem node_run (b : Node.build = .ok out) (hS : Answers h S) (T : Tidy' S) (Y : SystemDoes S) (K : LaysOut S) (V : Entry vm) (F : Flat vm.mem) (whole : ∀ {g c A L D l}, Began vm.mem g c A L D l → Whole g D l)
    (e : Accepts out.prog h k vm v) : ∃ g c A L D l op, Began vm.mem g c A L D l ∧ Ran S vm v k g c A D l op := by
  obtain ⟨n, g, c, A, L, D, l, B, x, hx, tag, m, r, fin⟩ := node_began b hS V F e
  cases n with
  | zero => cases r
  | succ n =>
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    have len := asks_first.2
    have wl := ways_are.2
    have jl : j < handlers.length := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨a, ha⟩ : ∃ a, asks[j]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨w, hw⟩ : ∃ w, ways[j]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have m1 : (x, a) ∈ handlers.zip asks := List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hj, ha⟩⟩
    have m2 : ((x, a), w) ∈ (handlers.zip asks).zip ways := List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]; exact ⟨⟨hj, ha⟩, hw⟩⟩
    refine ⟨g, c, A, L, D, l, x.1, B, List.mem_map_of_mem hx, fun a' ha' e' => ?_, fun q i => node_invokes K F i, fun key => ?_⟩
    · have : a' = a := by
        have q := List.all_eq_true.mp asks_first.1 (x, a) m1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at q
        exact (by decide +kernel : ∀ a ∈ asks, ∀ b ∈ asks, a.1 = b.1 → a = b) a' ha' a (List.mem_of_getElem? ha) (e'.trans q.1.1)
      subst this
      exact asked_there B m1 r
    · obtain ⟨op, s⟩ := says_of T Y (whole B) B m2 r key
      have := fin (s.tag _ tag)
      exact ⟨w, List.mem_of_getElem? hw, op, by rw [this]; exact s⟩

/-! ## What stays so from run to run -/

/-- The vault says when it ends, and what its proofs are of. -/
def Termed (g : GuestMem) (a : Nat) : Prop := fld g a vWindSlots ≠ 0 ∧ ∃ j, j < 4 ∧ fld g a (vExecution + 8 * j) ≠ 0

/-- **No run leaves a vault that cannot be frozen, or that settles without a proof**, when there was none among its accounts. -/
theorem terms_stay {w : Way} (s : w.Says g g' c A D l) (all : ∀ i, i < c → VaultAt g (D + l) (A i) → Termed g (A i)) {i : Nat} (hi : i < c) (no : ∀ j ∈ w.derived, A i ≠ A j) (is : VaultAt g' (D + l) (A i)) : Termed g' (A i) := by
  rcases s.born i hi is with v | n
  · obtain ⟨wind, j, hj, ex⟩ := all i hi v
    have t := (s.kept i hi v no).terms
    exact ⟨by rw [t _ (by decide)]; exact wind, j, hj, by rw [t _ ((by decide : ∀ j, j < 4 → vExecution + 8 * j ∈ Node.terms) j hj)]; exact ex⟩
  · exact ⟨n.wind, n.execution⟩

/-- **The counts do not go down.** Of the queue's that is so while it has not come to its last number, which needs as many lamports (`enqueueCrossingF`, 32). -/
theorem counts_grow {op p a q : Nat} (s : Kept op g g' p a q) (room_ : fld g a vDeposits ≠ 0xffffffffffffffff) :
    (fld g a vDeposits).toNat ≤ (fld g' a vDeposits).toNat ∧ (fld g a vLogSeq).toNat ≤ (fld g' a vLogSeq).toNat ∧ (fld g a vConsumedLogSeq).toNat ≤ (fld g' a vConsumedLogSeq).toNat ∧
      (fld g a vSettled).toNat ≤ (fld g' a vSettled).toNat ∧ (fld g a vSeq).toNat ≤ (fld g' a vSeq).toNat := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases s.deposits with e | ⟨-, e⟩
    · rw [e]; exact Nat.le_refl _
    · rw [e, one_more room_]; omega
  · rcases s.logSeq with e | ⟨-, e⟩
    · rw [e]; exact Nat.le_refl _
    · omega
  · rcases s.consumed with e | ⟨-, e, -⟩
    · rw [e]; exact Nat.le_refl _
    · exact e
  · rcases s.settledAt with e | ⟨-, e⟩
    · rw [e]; exact Nat.le_refl _
    · exact e
  · rcases s.ledger with e | ⟨-, e⟩
    · rw [e _ (by decide)]; exact Nat.le_refl _
    · exact Nat.le_of_lt e.onward

/-- **The state of a ledger changes by a proof alone.** -/
theorem state_by_proof {op p a q : Nat} (s : Kept op g g' p a q) {j : Nat} (hj : j < 4) (ne : fld g' a (vState + 8 * j) ≠ fld g a (vState + 8 * j)) : op = Settle.opSettle ∧ Proof g g' p a q :=
  s.ledger.resolve_left fun e => ne (e _ ((by decide : ∀ j, j < 4 → vState + 8 * j ∈ Node.ledger) j hj))
end

/-! ## Checks that refuse -/

section
variable {S : Runtime} {g g' : GuestMem} {g0 : GuestMem} {c D l n : Nat} {A L : Nat → Nat}

/-- An account of the other verifier that is shorter than what is read of it is not taken. -/
theorem tooth_truncated_decider_account_rejected (B : Began g0 g c A L D l) (short_ : L 1 < 448) : takeDecider.eval S Node.statements (n + 1) 1 g ≠ .ok g' := fun r => by
  have a : (takeDecider.asked.1.contains [Kit.eq (at_ countAt) 3] && takeDecider.asked.1.contains [.mk .ge (w8 (acct 1) aLen) 448]) = true := by decide +kernel
  rw [Bool.and_eq_true] at a
  obtain ⟨f1, f2⟩ := asked_first B.flat r
  have count : 3 ≤ c := by
    obtain ⟨u, h1, h2⟩ := atLeast_ok B.flat r (x := countAt) (N := 3) (by decide) (by decide +kernel)
    have few := B.walked.few
    rw [B.walked.count] at h1; cases h1
    rwa [lit_toNat (by omega)] at h2
  obtain ⟨t, ht, m, f, e⟩ := f2 _ (List.contains_iff_mem.1 a.2)
  cases List.mem_singleton.1 ht
  have P := B.walked.acct_points (i := 1) (by omega)
  obtain ⟨x, y, hx, hy, ge⟩ := Test.held e
  rw [show (Test.mk .ge (w8 (acct 1) aLen) 448).a = .ld .b8 (at_ (table + 8 * 1)) aLen from rfl, OrderFill.sees_val f B.flat (P.sees_ld .b8 (by decide)), P.ld, off_nat (by decide), ofNat_add] at hx
  rw [show g.load .b8 (.ofNat (A 1 + aLen)) = some (.ofNat (L 1)) from B.walked.walk.len 1 (by omega)] at hx; cases hx; cases hy
  have := B.walked.walk.most 1 (by omega); simp only [maxLen] at this
  have ge : (448 : UInt64) ≤ .ofNat (L 1) := by simpa [evalJcc64] using ge
  rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)] at ge
  have : (448 : UInt64).toNat = 448 := rfl
  omega

/-- A vault that names nothing that its proofs would be of is not opened. -/
theorem tooth_zero_execution_open_rejected (B : Began g0 g c A L D l) (none_ : ∀ j, j < 4 → wd g (D + (Life.iExecution + 8 * j)) = some 0) : open_.eval S Node.statements (n + 1) 1 g ≠ .ok g' := fun r => by
  have a : openChecks.asked.1.contains ((pieces 32).map fun (w, o) => Kit.ne (.ld w ixd (Life.iExecution + o)) 0) = true := by decide +kernel
  obtain ⟨m1, r1, -⟩ := Res.bind_ok (show (openChecks.eval S Node.statements (n + 1) 1 g).bind (fun g => (Stm.all _).eval S Node.statements (n + 1) 1 g) = .ok g' from r)
  obtain ⟨t, ht, m, f, e⟩ := (asked_first B.flat r1).2 _ (List.contains_iff_mem.1 a)
  have P := B.walked.data_points
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 4 ∧ t = Kit.ne (.ld .b8 ixd (Life.iExecution + 8 * j)) 0 := by
    have all : (pieces 32).map (fun (w, o) => Kit.ne (.ld w ixd (Life.iExecution + o)) 0) = (List.range 4).map fun j => Kit.ne (.ld .b8 ixd (Life.iExecution + 8 * j)) 0 := by decide +kernel
    rw [all] at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    exact ⟨j, List.mem_range.1 hj, rfl⟩
  obtain ⟨x, y, hx, hy, ne⟩ := ne_held e
  have small : Life.iExecution + 32 < 32768 := by decide
  rw [show ixd = at_ dataAt from rfl, OrderFill.sees_val f B.flat (P.sees_ld .b8 (by omega)), P.ld, off_nat (by omega), ofNat_add] at hx
  rw [show g.load .b8 (.ofNat (D + (Life.iExecution + 8 * j))) = some 0 from none_ j hj] at hx
  cases hx; cases hy
  exact ne rfl
end

#assert_std_axioms node_invokes claim_invokes_nobody never_within_itself never_within_itself' tooth_reentrant_guest_rejected node_run terms_stay counts_grow state_by_proof
  tooth_truncated_decider_account_rejected tooth_zero_execution_open_rejected
end SolanaLift.Vault.Node
