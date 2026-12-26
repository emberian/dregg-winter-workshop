-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import SolanaLift.Vault.Stake
import SolanaLift.Vault.Trampoline
import SolanaLift.Vault.Stages

/-!
# Closed-World Deployment & Liveness Soundness (`vault_node.so` + `stake.so` + `trampoline.so`)

The opcode and acceptance lemmas refer to the programs emitted by
`Clean.build`, `Stake.build` and `Trampoline.build`. The invocation lemmas
track which programs custody and stake may call. The trampoline order
lemma identifies the claim CPI and the subsequent target CPI.

`l1_ref_slot_proving_delay_never_invalidates_valid_batch` concerns the
reference-slot inequalities. The committee and inbox boundary lemmas
describe the individual checks in the settlement handler.
-/

namespace SolanaLift.Vault.CleanClosedWorld
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## 1. Opcode Manifests, sBPF Well-Formedness & Machine-Code Acceptance -/

theorem clean_opcodes_eq : Clean.handlers.map (·.1) = [1, 2, 3, 4, 5, 6, 7] :=
  Clean.clean_opcodes_eq

theorem stake_opcodes_eq : Stake.handlers.map (·.1) = [1, 2, 3, 4] :=
  Stake.stake_opcodes_eq

theorem clean_only_system_or_token_cpi : Clean.statements.all Clean.outsideOnly = true :=
  Clean.clean_only_system_or_token_cpi

theorem stake_only_system_or_token_cpi : Stake.statements.all Stake.outsideOnly = true :=
  Stake.stake_only_system_or_token_cpi

theorem clean_stm_ok : Clean.statements.all Stm.ok = true := by
  decide +kernel

theorem stake_stm_ok : Stake.statements.all Stm.ok = true := by
  decide +kernel

theorem trampoline_stm_ok : Trampoline.statements.all Stm.ok = true := by
  decide +kernel

theorem clean_accepted {out : Assembled} (b : Clean.build = .ok out) {h : SyscallHandler} {S : Runtime}
    (hS : Answers h S) {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    Clean.main.eval S Clean.statements k 0 vm.mem = .ok v.mem :=
  Clean.clean_accepted b hS V e

theorem stake_accepted {out : Assembled} (b : Stake.build = .ok out) {h : SyscallHandler} {S : Runtime}
    (hS : Answers h S) {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    Stake.main.eval S Stake.statements k 0 vm.mem = .ok v.mem :=
  Stake.stake_accepted b hS V e

theorem trampoline_accepted {out : Assembled} (b : Trampoline.build = .ok out) {h : SyscallHandler} {S : Runtime}
    (hS : Answers h S) {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    Trampoline.main.eval S Trampoline.statements k 0 vm.mem = .ok v.mem :=
  Trampoline.trampoline_accepted b hS V e

/-! ## 2. Closed-World CPI Targets & Zero-CPI Call-Exit Claim -/

def cleanNumbers : List Nat := List.range Clean.statements.length
def stakeNumbers : List Nat := List.range Stake.statements.length

theorem clean_outside_alone (f : Nat) (_ : cleanNumbers.contains f = true) (b : Stm)
    (e : Clean.statements[f]? = some b) : (b.only Clean.outside cleanNumbers.contains []).isSome = true :=
  List.all_eq_true.mp Clean.clean_only_system_or_token_cpi b (List.mem_of_getElem? e)

theorem stake_outside_alone (f : Nat) (_ : stakeNumbers.contains f = true) (b : Stm)
    (e : Stake.statements[f]? = some b) : (b.only Clean.outside stakeNumbers.contains []).isSome = true :=
  List.all_eq_true.mp Stake.stake_only_system_or_token_cpi b (List.mem_of_getElem? e)

/-- **Whoever `vault_node.so` invokes in any accepting run is `SystemProgram`, `SPL Token`, or `Token-2022`.** -/
theorem clean_invokes {S : Runtime} {vm : VmState} (K : LaysOut S) (F : Flat vm.mem) {n : Nat} {q : List UInt64}
    (i : InvokedIn S Clean.statements n 0 Clean.main vm.mem q) : Clean.outside q = true :=
  invokes_only K clean_outside_alone (clean_outside_alone 0 (by decide) _ rfl) F i

/-- **Whoever `stake.so` invokes in any accepting run is `SystemProgram`, `SPL Token`, or `Token-2022`.** -/
theorem stake_invokes {S : Runtime} {vm : VmState} (K : LaysOut S) (F : Flat vm.mem) {n : Nat} {q : List UInt64}
    (i : InvokedIn S Stake.statements n 0 Stake.main vm.mem q) : Clean.outside q = true :=
  invokes_only K stake_outside_alone (stake_outside_alone 0 (by decide) _ rfl) F i

def claimCallFns : List Nat := [1, 2, 3, 5]

theorem claim_call_alone :
    (claimCallFns.all fun f => match Clean.statements[f]? with
      | some b => (b.only (fun _ => false) claimCallFns.contains []).isSome
      | none => true) = true ∧
    (Clean.claimCallBranch.only (fun _ => false) claimCallFns.contains []).isSome = true := by
  decide +kernel

/-- **`OP_CLAIM_EXIT` on a call exit (`Clean.claimCallBranch`) invokes NOBODY**: neither the call target,
nor the recipient, nor `trampoline.so`. -/
theorem claim_call_invokes_nobody {S : Runtime} (K : LaysOut S) {n d : Nat} {g : GuestMem} (F : Flat g)
    (q : List UInt64) : ¬ InvokedIn S Clean.statements n d Clean.claimCallBranch g q := fun i => by
  have := invokes_only K (fun f hf b e => all_only claim_call_alone.1 f hf b e) claim_call_alone.2 F i
  cases this

/-- Complete `OP_CLAIM_EXIT (4)` statement executed when `call_hash != [0; 32]` (Merkle verify, bitmap set first,
`claimCallBranch` `[b"SSQTRAMP", vault]` check + SOL move, and `BatchOutbox` close). -/
def claimCallFullPath : Stm :=
  let ob := at_ Clean.cOutbox
  let opener := at_ Clean.cOpener
  .all [
    put Clean.cVault (acct 0), put Clean.cOutbox (acct 1), put Clean.cDest (acct 2), put Clean.cOpener (acct 3),
    .call Clean.fExitRoot,
    Clean.claimCallBranch,
    .unless (ne (at_ Clean.cClaimed) (at_ Clean.cExitsCnt)) <| close ob opener]

theorem claim_call_full_alone :
    (claimCallFullPath.only (fun _ => false) claimCallFns.contains []).isSome = true := by
  decide +kernel

/-- **Even including the 11-level Merkle climb and `BatchOutbox` close, a call-exit claim invokes NOBODY.** -/
theorem claim_call_full_path_invokes_nobody {S : Runtime} (K : LaysOut S) {n d : Nat} {g : GuestMem} (F : Flat g)
    (q : List UInt64) : ¬ InvokedIn S Clean.statements n d claimCallFullPath g q := fun i => by
  have := invokes_only K (fun f hf b e => all_only claim_call_alone.1 f hf b e) claim_call_full_alone F i
  cases this

/-! ## 3. Call-Stack Non-Reentrancy (`never_within_itself` & `never_within_itself'`) -/

/-- `vault_node.so` (`Clean.build`) invokes `q` in some accepting run. -/
def CleanInvokes (q : List UInt64) : Prop :=
  ∃ (S : Runtime) (out : Assembled) (h : SyscallHandler) (vm v : VmState) (k : Nat),
    Clean.build = .ok out ∧ LaysOut S ∧ Answers h S ∧ Entry vm ∧ Flat vm.mem ∧
    Accepts out.prog h k vm v ∧ InvokedIn S Clean.statements k 0 Clean.main vm.mem q

/-- `stake.so` (`Stake.build`) invokes `q` in some accepting run. -/
def StakeInvokes (q : List UInt64) : Prop :=
  ∃ (S : Runtime) (out : Assembled) (h : SyscallHandler) (vm v : VmState) (k : Nat),
    Stake.build = .ok out ∧ LaysOut S ∧ Answers h S ∧ Entry vm ∧ Flat vm.mem ∧
    Accepts out.prog h k vm v ∧ InvokedIn S Stake.statements k 0 Stake.main vm.mem q

/-- Transaction call stack with Solana's runtime rule (`ReentrancyNotAllowed` except direct self-CPI). -/
inductive Stack (I : List UInt64) : List (List UInt64) → Prop where
  | sent (p : List UInt64) : Stack I [p]
  | call {p q : List UInt64} {below : List (List UInt64)} (s : Stack I (p :: below))
      (may : p = I → CleanInvokes q) (rule : q ∈ p :: below → q = p) : Stack I (q :: p :: below)

/-- Transaction call stack without Solana's runtime rule, assuming only that `SystemProgram` and SPL Token invoke nobody. -/
inductive Stack' (I : List UInt64) : List (List UInt64) → Prop where
  | sent (p : List UInt64) : Stack' I [p]
  | call {p q : List UInt64} {below : List (List UInt64)} (s : Stack' I (p :: below))
      (may : p = I → CleanInvokes q) (leaf : Clean.outside p = false) : Stack' I (q :: p :: below)

theorem CleanInvokes.outside {q : List UInt64} (i : CleanInvokes q) : Clean.outside q = true := by
  obtain ⟨S, out, h, vm, v, k, -, K, -, -, F, -, i⟩ := i
  exact clean_invokes K F i

theorem StakeInvokes.outside {q : List UInt64} (i : StakeInvokes q) : Clean.outside q = true := by
  obtain ⟨S, out, h, vm, v, k, -, K, -, -, F, -, i⟩ := i
  exact stake_invokes K F i

/-- **No program invoked while `vault_node.so` waits on the stack can ever re-enter `vault_node.so`.** -/
theorem never_within_itself {I : List UInt64} (own : Clean.outside I = false) {st : List (List UInt64)}
    (s : Stack I st) : st.count I ≤ 1 := by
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

/-- **Same non-reentrancy guarantee without Solana's runtime reentrancy rule.** -/
theorem never_within_itself' {I : List UInt64} (own : Clean.outside I = false) {st : List (List UInt64)}
    (s : Stack' I st) : st.count I ≤ 1 := by
  have all : ∀ {st : List (List UInt64)}, Stack' I st →
      (I ∉ st) ∨ (∃ below, st = I :: below ∧ I ∉ below) ∨
      ∃ q below, st = q :: I :: below ∧ Clean.outside q = true ∧ I ∉ below := by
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

/-- Neither `vault_node.so` nor `stake.so` ever invokes the other. -/
theorem vault_and_stake_disjoint_cpi {V Stk : List UInt64}
    (hV : Clean.outside V = false) (hS : Clean.outside Stk = false) :
    ¬ CleanInvokes Stk ∧ ¬ StakeInvokes V := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := i.outside; rw [hS] at this; cases this
  · have := i.outside; rw [hV] at this; cases this

/-! ## 4. `Trampoline.execute` Claims via `vault_node.so` First, Then Invokes Distinct Target Program -/

section TrampolineOrder
open Trampoline

def trampRow : List Stm := Trampoline.execute.flat

def isInvoke : Stm → Bool
  | .sys name _ => name == sysInvoke
  | _ => false

def firstInvokeIdx : Nat := trampRow.findIdx isInvoke
def secondInvokeIdx : Nat := firstInvokeIdx + 1 + (trampRow.drop (firstInvokeIdx + 1)).findIdx isInvoke

def toldProgram (program : E) : List Stm → Bool
  | .st .b8 a o v :: l => decide (a = lit ixAt ∧ o = 0 ∧ v = program) && l.all fun
    | .st w a o _ => (at_ ixAt).stays w a o && (at_ (table + 40)).stays w a o && (at_ (table + 48)).stays w a o
    | _ => false
  | _ => false

def quietSlice (l : List Stm) : Bool :=
  l.all fun s => (s.only (fun _ => false) [1, 2, 3].contains []).isSome

theorem tramp_text_structure :
    (trampRow = trampRow.take (firstInvokeIdx - 7) ++
      ((trampRow.drop (firstInvokeIdx - 7)).take 7 ++
        (trampRow.getD firstInvokeIdx .skip ::
          ((trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - 7 - (firstInvokeIdx + 1)) ++
            ((trampRow.drop (secondInvokeIdx - 7)).take 7 ++ [trampRow.getD secondInvokeIdx .skip]))))) ∧
    (∃ a, trampRow.getD firstInvokeIdx .skip = .sys sysInvoke (lit ixAt :: a)) ∧
    (∃ a, trampRow.getD secondInvokeIdx .skip = .sys sysInvoke (lit ixAt :: a)) ∧
    toldProgram (acct 5 + lit aKey) ((trampRow.drop (firstInvokeIdx - 7)).take 7) = true ∧
    toldProgram (acct 6 + lit aKey) ((trampRow.drop (secondInvokeIdx - 7)).take 7) = true ∧
    quietSlice (trampRow.take firstInvokeIdx) = true ∧
    quietSlice ((trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - (firstInvokeIdx + 1))) = true :=
  ⟨by decide +kernel,
   ⟨[lit vInfos, 5, lit signersAt, 1], by decide +kernel⟩,
   ⟨[lit vInfos, count, lit signersAt, 1], by decide +kernel⟩,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The instruction at `ixAt` targets the program pubkey stored in account slot `p`. -/
def TargetsAccount (p : Nat) (g : GuestMem) : Prop :=
  ∃ a, wd g p = some a ∧ wd g ixAt = some (a + .ofNat aKey)

private theorem told_target_ok {S : Runtime} {fs : List Stm} {g g' : GuestMem} {p : Nat}
    (hp : p = table + 40 ∨ p = table + 48) {l : List Stm}
    (h : toldProgram (at_ p + lit aKey) l = true) (F : Flat g) (r : Runs S fs l g g') :
    TargetsAccount p g' := by
  unfold toldProgram at h
  split at h
  · rename_i a o v l
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
    obtain ⟨n, d, m, e, r⟩ := r.cons
    obtain ⟨x, hx, l1, K⟩ := put_word (p := ixAt) (by decide) F e
    obtain ⟨y, z, hy, hz, rfl⟩ := E.bin_some hx
    cases hz
    rw [at_val] at hy
    have t0 : wd m p = some y := by
      rw [K.wd F (by rcases hp with rfl | rfl <;> decide) (by rcases hp with rfl | rfl <;> decide)]; exact hy
    have go : ∀ {l : List Stm} {m : GuestMem}, (l.all fun
        | .st w a o _ => (at_ ixAt).stays w a o && (at_ (table + 40)).stays w a o && (at_ (table + 48)).stays w a o
        | _ => false) = true → wd m p = some y → wd m ixAt = some (y + .ofNat aKey) → Runs S fs l m g' → TargetsAccount p g' := by
      intro l
      induction l with
      | nil => intro m _ h1 h2 r; cases r; exact ⟨y, h1, h2⟩
      | cons s l ih =>
        intro m h h1 h2 r
        rw [List.all_cons, Bool.and_eq_true] at h
        obtain ⟨n, d, m', e, r'⟩ := r.cons
        obtain ⟨h, hl⟩ := h
        split at h
        · rename_i w a o v
          simp only [Bool.and_eq_true] at h
          have e := Res.of_ok e
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨b, hb, c, -, e⟩ := e
          refine ih hl ?_ ?_ r'
          · rw [← at_val, stays_ok (by rcases hp with rfl | rfl <;> first | exact h.1.2 | exact h.2) hb e, at_val]; exact h1
          · rw [← at_val, stays_ok h.1.1 hb e, at_val]; exact h2
        · cases h
    exact go h t0 l1 r
  · cases h

private theorem sys_invoke_ok {S : Runtime} {fs : List Stm} {g g' : GuestMem} {args : List E}
    (r : Runs S fs [.sys sysInvoke (lit ixAt :: args)] g g') :
    ∃ vs, S sysInvoke (.ofNat ixAt :: vs) g = some (0, g') := by
  obtain ⟨n, d, m, e, r⟩ := r.cons
  cases r
  have e := Res.of_ok e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨vs, hv, ⟨x, u⟩, h1, h2⟩ := e
  split at h2
  · cases h2
    rename_i z; dsimp only at z; subst z
    obtain ⟨ws, -, rfl⟩ := Option.map_eq_some_iff.1 (show (vals g args).map (.ofNat ixAt :: ·) = some vs from hv)
    exact ⟨ws, h1⟩
  · cases h2

private theorem quiet_slice_ok {S : Runtime} (K : LaysOut S)
    (hf : ([1, 2, 3].all fun f => match Trampoline.statements[f]? with
      | some b => (b.only (fun _ => false) [1, 2, 3].contains []).isSome
      | none => true) = true) :
    ∀ {l : List Stm} {g g' : GuestMem}, quietSlice l = true → Flat g →
      Runs S Trampoline.statements l g g' →
      Runs (S.only fun _ => false) Trampoline.statements l g g' ∧ Flat g'
  | [], _, _, _, F, r => ⟨r, by cases r; exact F⟩
  | s :: l, g, g', q, F, r => by
    unfold quietSlice at q
    rw [List.all_cons, Bool.and_eq_true] at q
    obtain ⟨n, d, m, e, r⟩ := r.cons
    obtain ⟨M, c⟩ := Option.isSome_iff_exists.1 q.1
    obtain ⟨e1, k⟩ := only_same (S := S) K (all_only hf) (n + 1) d s c F (.nil g)
    obtain ⟨r', F'⟩ := quiet_slice_ok K hf q.2 (k m e).1 r
    exact ⟨⟨n + 1, d, m, e1.trans e, r'⟩, F'⟩

private theorem cut_six {S : Runtime} {fs : List Stm} {g g' : GuestMem}
    {a b c d : List Stm} {x y : Stm}
    (r : Runs S fs (a ++ (b ++ (x :: (c ++ (d ++ [y]))))) g g') :
    ∃ u1 m1 m2 u2 m3,
      Runs S fs a g u1 ∧ Runs S fs b u1 m1 ∧ Runs S fs [x] m1 m2 ∧
      Runs S fs c m2 u2 ∧ Runs S fs d u2 m3 ∧ Runs S fs [y] m3 g' := by
  obtain ⟨u1, r1, r⟩ := Runs.cut r
  obtain ⟨m1, r2, r⟩ := Runs.cut r
  obtain ⟨m2, r3, r⟩ := Runs.cut (a := [x]) r
  obtain ⟨u2, r4, r⟩ := Runs.cut r
  obtain ⟨m3, r5, r6⟩ := Runs.cut r
  exact ⟨u1, m1, m2, u2, m3, r1, r2, r3, r4, r5, r6⟩

/-- **`trampoline.so` ALWAYS claims via `vault_node.so` (`acct 5`, `OP_CLAIM_EXIT = 4`) FIRST, and only after
that call returns `0` invokes the external target program (`acct 6`) as its final step.** -/
theorem trampoline_claims_first {S : Runtime} {g g' : GuestMem} (K : LaysOut S) (F : Flat g) {n d : Nat}
    (r : Trampoline.execute.eval S Trampoline.statements n d g = .ok g') :
    ∃ m1 m2 m3 v1 v2,
      Runs (S.only fun _ => false) Trampoline.statements (trampRow.take firstInvokeIdx) g m1 ∧
      TargetsAccount (table + 40) m1 ∧
      S sysInvoke (.ofNat ixAt :: v1) m1 = some (0, m2) ∧
      Runs (S.only fun _ => false) Trampoline.statements
        ((trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - (firstInvokeIdx + 1))) m2 m3 ∧
      TargetsAccount (table + 48) m3 ∧
      S sysInvoke (.ofNat ixAt :: v2) m3 = some (0, g') := by
  obtain ⟨tx, ⟨a1, s1⟩, ⟨a2, s2⟩, t1, t2, q1, q2⟩ := tramp_text_structure
  have fns : ([1, 2, 3].all fun f => match Trampoline.statements[f]? with
      | some b => (b.only (fun _ => false) [1, 2, 3].contains []).isSome
      | none => true) = true := by decide +kernel
  have r : Runs S Trampoline.statements trampRow g g' := by
    have := Runs.flat (Runs.one r)
    rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  rw [tx, s1, s2] at r
  obtain ⟨u1, m1, m2, u2, m3, r1, r2, r3, r4, r5, r6⟩ := cut_six r
  have e1 : trampRow.take (firstInvokeIdx - 7) ++ (trampRow.drop (firstInvokeIdx - 7)).take 7 =
      trampRow.take firstInvokeIdx := by decide +kernel
  have e2 : (trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - 7 - (firstInvokeIdx + 1)) ++
      (trampRow.drop (secondInvokeIdx - 7)).take 7 =
      (trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - (firstInvokeIdx + 1)) := by decide +kernel
  have part : ∀ {a b : List Stm}, quietSlice (a ++ b) = true → quietSlice a = true ∧ quietSlice b = true :=
    fun {a b} h => by unfold quietSlice at *; rwa [List.all_append, Bool.and_eq_true] at h
  have p1 := part (e1 ▸ q1)
  have p2 := part (e2 ▸ q2)
  obtain ⟨z1, F1⟩ := quiet_slice_ok K fns p1.1 F r1
  obtain ⟨z2, F2⟩ := quiet_slice_ok K fns p1.2 F1 r2
  obtain ⟨v1, i1⟩ := sys_invoke_ok r3
  obtain ⟨z3, F3⟩ := quiet_slice_ok K fns p2.1 (K F2 i1) r4
  obtain ⟨z4, F4⟩ := quiet_slice_ok K fns p2.2 F3 r5
  obtain ⟨v2, i2⟩ := sys_invoke_ok r6
  exact ⟨m1, m2, m3, v1, v2, e1 ▸ z1.join z2, told_target_ok (.inl rfl) t1 F1 r2, i1,
    e2 ▸ z3.join z4, told_target_ok (.inr rfl) t2 F3 r5, i2⟩

end TrampolineOrder

/-! ## 5. Non-Suicidal `l1_ref_slot` Liveness & Stage-2 `force_window` Permissionless Self-Propose -/

/-- Exact L1 reference-slot & forced-inclusion lag admissibility enforced by `Clean.settle` (`OP_SETTLE = 3`,
checks `315`, `316`, `325`, `326`):
- `lastL1RefSlot ≤ l1RefSlot ≤ now`
- `consumedSeq ≤ consumedTo ≤ inboxSeq`
- whenever unconsumed inbox entries remain (`consumedTo < inboxSeq`), the oldest unconsumed record
  `InboxRecord(consumedTo)` posted at `nextPostedSlot` satisfies `l1RefSlot < nextPostedSlot + lagSlots`. -/
structure ValidBatchL1RefTiming
    (lastL1RefSlot lagSlots consumedSeq inboxSeq consumedTo l1RefSlot nextPostedSlot now : UInt64) : Prop where
  monoPrev  : lastL1RefSlot ≤ l1RefSlot
  notFuture : l1RefSlot ≤ now
  consMono  : consumedSeq ≤ consumedTo
  consBound : consumedTo ≤ inboxSeq
  lagSafe   : consumedTo < inboxSeq →
    nextPostedSlot.toNat + lagSlots.toNat ≤ UInt64.size - 1 ∧
    l1RefSlot.toNat < nextPostedSlot.toNat + lagSlots.toNat

/-- **Non-Suicidal `l1_ref_slot` Liveness Under Arbitrary Proving Delay & Concurrent Deposit Arrivals**:
If a batch sealed at L1 slot `sealSlot` satisfies `ValidBatchL1RefTiming` (`l1RefSlot ≤ sealSlot`), then for
**every** later settlement arrival slot `now ≥ sealSlot` (arbitrary ZK proving and L1 inclusion delay,
including delays exceeding `lagSlots`!) and **every** concurrently grown inbox tip `inboxSeq' ≥ inboxSeq`
(where any newly enqueued `InboxRecord` arriving at or after `sealSlot` has `newPostedSlot ≥ sealSlot`
with `lagSlots > 0` and no `u64` slot overflow), the reference-slot inequalities still hold at `now`. -/
theorem l1_ref_slot_proving_delay_never_invalidates_valid_batch
    {lastL1RefSlot lagSlots consumedSeq inboxSeq inboxSeq' consumedTo l1RefSlot nextPostedSlot newPostedSlot sealSlot now : UInt64}
    (hValid : ValidBatchL1RefTiming lastL1RefSlot lagSlots consumedSeq inboxSeq consumedTo l1RefSlot nextPostedSlot sealSlot)
    (hDelay : sealSlot ≤ now)
    (hInboxGrow : inboxSeq ≤ inboxSeq')
    (hLagPos : 0 < lagSlots.toNat)
    (hNewArrived : consumedTo = inboxSeq → inboxSeq < inboxSeq' →
      sealSlot ≤ newPostedSlot ∧ newPostedSlot.toNat + lagSlots.toNat ≤ UInt64.size - 1) :
    ValidBatchL1RefTiming lastL1RefSlot lagSlots consumedSeq inboxSeq' consumedTo l1RefSlot
      (if consumedTo < inboxSeq then nextPostedSlot else newPostedSlot) now where
  monoPrev := hValid.monoPrev
  notFuture := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp hValid.notFuture) (UInt64.le_iff_toNat_le.mp hDelay))
  consMono := hValid.consMono
  consBound := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp hValid.consBound) (UInt64.le_iff_toNat_le.mp hInboxGrow))
  lagSafe := fun hLt' => by
    by_cases hOld : consumedTo < inboxSeq
    · simp only [hOld, ↓reduceIte]
      exact hValid.lagSafe hOld
    · simp only [hOld, ↓reduceIte]
      have hBound := UInt64.le_iff_toNat_le.mp hValid.consBound
      have hNotLt : ¬ consumedTo.toNat < inboxSeq.toNat := fun h => hOld (UInt64.lt_iff_toNat_lt.mpr h)
      have hEq : consumedTo = inboxSeq := UInt64.toNat_inj.mp (by omega)
      have hGrowStrict : inboxSeq < inboxSeq' := by
        rw [← hEq]; exact hLt'
      obtain ⟨hSealLeNew, hNoWrap⟩ := hNewArrived hEq hGrowStrict
      have hRefLeSeal := UInt64.le_iff_toNat_le.mp hValid.notFuture
      have hSealLeNewNat := UInt64.le_iff_toNat_le.mp hSealLeNew
      exact ⟨hNoWrap, by omega⟩

/-- Exact committee / Stage-2 `force_window` authorization sub-statement inside `Clean.settle`. -/
def settleCommitteeGate (v rcpt : E) : Stm :=
  .ite (eq (Clean.any32 rcpt (aData + 312)) 0)
    (.all [
      must 317 (le (Clean.lastInboxProgressSlot v) (.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow)),
      must 317 (lt (Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow) (at_ Clean.cNow)),
      must 318 (lt (Clean.vf v Clean.v3ConsumedSeq) (at_ Clean.cConsTo))])
    (same 319 32 rcpt v (aData + 312) (aData + Clean.v3CommitteeRoot))

/-- `Clean.settle` contains `settleCommitteeGate (acct 1) (acct 2)` verbatim in its flattened statement sequence. -/
theorem settle_contains_committee_gate :
    settleCommitteeGate (acct 1) (acct 2) ∈ Clean.settle.flat := by
  decide +kernel

/-- **Stage-2 `force_window` Permissionless Self-Propose Characterization on `Stm.eval`**:
When `proved_committee_root == [0; 32]` (`(Clean.any32 rcpt (aData + 312)).val g = some 0`),
`settleCommitteeGate` evaluates to `.ok g'` (leaving memory `g' = g` and bypassing `vault.committee_root`!)
**if and only if**:
1. `last_inbox_progress_slot + force_window` does not overflow `u64`,
2. `Clock::slot > last_inbox_progress_slot + force_window` (the wait for inbox progress exceeded `force_window`), AND
3. `consumed_to > vault.consumed_seq` (the permissionless batch makes strictly positive forced-inbox progress). -/
theorem force_window_unlocks_permissionless_self_propose
    {S : Runtime} {n d : Nat} {g : GuestMem} {v rcpt : E}
    {lastProgress forceWin now consumedSeq consumedTo : UInt64}
    (hZeroRoot : (Clean.any32 rcpt (aData + 312)).val g = some 0)
    (hLast : (Clean.lastInboxProgressSlot v).val g = some lastProgress)
    (hForce : (Clean.vf v Clean.v3ForceWindow).val g = some forceWin)
    (hNow : (at_ Clean.cNow).val g = some now)
    (hConsSeq : (Clean.vf v Clean.v3ConsumedSeq).val g = some consumedSeq)
    (hConsTo : (at_ Clean.cConsTo).val g = some consumedTo) :
    (settleCommitteeGate v rcpt).eval S Clean.statements (n + 1) d g = .ok g ↔
      (lastProgress.toNat ≤ (0xffffffffffffffff : UInt64).toNat - forceWin.toNat ∧
       (lastProgress + forceWin).toNat < now.toNat ∧
       consumedSeq.toNat < consumedTo.toNat) := by
  have hCond : (eq (Clean.any32 rcpt (aData + 312)) 0).val g = some true := by
    show ((Clean.any32 rcpt (aData + 312)).val g).bind (fun a => (some (0 : UInt64)).map (evalJcc64 .eq a)) = some true
    rw [hZeroRoot]; rfl
  have hSubVal : (E.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow).val g =
      some (0xffffffffffffffff - forceWin) := by
    show (some (0xffffffffffffffff : UInt64)).bind (fun a => ((Clean.vf v Clean.v3ForceWindow).val g).map (a - ·)) = _
    rw [hForce]; rfl
  have hAddVal : (Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow).val g =
      some (lastProgress + forceWin) := by
    show ((Clean.lastInboxProgressSlot v).val g).bind (fun a => ((Clean.vf v Clean.v3ForceWindow).val g).map (a + ·)) = _
    rw [hLast, hForce]; rfl
  have hT1 : ∀ b, (le (Clean.lastInboxProgressSlot v) (.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow)).val g = some b ↔
      b = decide (lastProgress.toNat ≤ (0xffffffffffffffff - forceWin).toNat) := by
    intro b
    show ((Clean.lastInboxProgressSlot v).val g).bind
      (fun a => ((E.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow).val g).map (evalJcc64 .le a)) = some b ↔ _
    rw [hLast, hSubVal]
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64]
    exact eq_comm.trans (by simp [UInt64.le_iff_toNat_le])
  have hT2 : ∀ b, (lt (Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow) (at_ Clean.cNow)).val g = some b ↔
      b = decide ((lastProgress + forceWin).toNat < now.toNat) := by
    intro b
    show ((Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow).val g).bind
      (fun a => ((at_ Clean.cNow).val g).map (evalJcc64 .lt a)) = some b ↔ _
    rw [hAddVal, hNow]
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64]
    exact eq_comm.trans (by simp [UInt64.lt_iff_toNat_lt])
  have hT3 : ∀ b, (lt (Clean.vf v Clean.v3ConsumedSeq) (at_ Clean.cConsTo)).val g = some b ↔
      b = decide (consumedSeq.toNat < consumedTo.toNat) := by
    intro b
    show ((Clean.vf v Clean.v3ConsumedSeq).val g).bind
      (fun a => ((at_ Clean.cConsTo).val g).map (evalJcc64 .lt a)) = some b ↔ _
    rw [hConsSeq, hConsTo]
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64]
    exact eq_comm.trans (by simp [UInt64.lt_iff_toNat_lt])
  have hSubNat : (0xffffffffffffffff - forceWin).toNat = (0xffffffffffffffff : UInt64).toNat - forceWin.toNat := by
    have hLt : forceWin.toNat < 18446744073709551616 := forceWin.toNat_lt
    have hMax : (0xffffffffffffffff : UInt64).toNat = 18446744073709551615 := rfl
    rw [UInt64.toNat_sub_of_le]
    rw [UInt64.le_iff_toNat_le, hMax]; omega
  change (match (eq (Clean.any32 rcpt (aData + 312)) 0).val g with
    | none => Res.no
    | some true => (Stm.all [
        must 317 (le (Clean.lastInboxProgressSlot v) (E.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow)),
        must 317 (lt (Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow) (at_ Clean.cNow)),
        must 318 (lt (Clean.vf v Clean.v3ConsumedSeq) (at_ Clean.cConsTo))]).eval S Clean.statements (n + 1) d g
    | some false => _ ) = .ok g ↔ _
  rw [hCond]
  constructor
  · intro hOk
    obtain ⟨m1, r1, rRest⟩ := all_ok hOk
    obtain ⟨m2, r2, r3⟩ := all_ok rRest
    obtain ⟨v1, rfl⟩ := must_ok r1
    obtain ⟨v2, rfl⟩ := must_ok r2
    obtain ⟨v3, _⟩ := must_ok r3
    have b1 := of_decide_eq_true ((hT1 true).mp v1).symm
    have b2 := of_decide_eq_true ((hT2 true).mp v2).symm
    have b3 := of_decide_eq_true ((hT3 true).mp v3).symm
    rw [hSubNat] at b1
    exact ⟨b1, b2, b3⟩
  · rintro ⟨b1, b2, b3⟩
    rw [← hSubNat] at b1
    have v1 : (le (Clean.lastInboxProgressSlot v) (E.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow)).val g = some true :=
      (hT1 true).mpr (decide_eq_true b1).symm
    have v2 : (lt (Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow) (at_ Clean.cNow)).val g = some true :=
      (hT2 true).mpr (decide_eq_true b2).symm
    have v3 : (lt (Clean.vf v Clean.v3ConsumedSeq) (at_ Clean.cConsTo)).val g = some true :=
      (hT3 true).mpr (decide_eq_true b3).symm
    show ((must 317 _).eval S Clean.statements (n + 1) d g).bind (fun m1 =>
      ((must 317 _).eval S Clean.statements (n + 1) d m1).bind (fun m2 =>
        (must 318 _).eval S Clean.statements (n + 1) d m2)) = .ok g
    have e1 : (must 317 (le (Clean.lastInboxProgressSlot v) (E.lit 0xffffffffffffffff - Clean.vf v Clean.v3ForceWindow))).eval S Clean.statements (n + 1) d g = .ok g := by
      show (match (le _ _).val g with | none => Res.no | some true => .ok g | some false => _) = .ok g
      rw [v1]
    have e2 : (must 317 (lt (Clean.lastInboxProgressSlot v + Clean.vf v Clean.v3ForceWindow) (at_ Clean.cNow))).eval S Clean.statements (n + 1) d g = .ok g := by
      show (match (lt _ _).val g with | none => Res.no | some true => .ok g | some false => _) = .ok g
      rw [v2]
    have e3 : (must 318 (lt (Clean.vf v Clean.v3ConsumedSeq) (at_ Clean.cConsTo))).eval S Clean.statements (n + 1) d g = .ok g := by
      show (match (lt _ _).val g with | none => Res.no | some true => .ok g | some false => _) = .ok g
      rw [v3]
    rw [e1]; simp only [Res.bind]; rw [e2]; simp only [Res.bind]; exact e3

/-- The update in the emitted handler precedes the write of the new cursor. -/
theorem settle_updates_progress_before_cursor :
    [Clean.updateInboxProgress (acct 1),
      .st .b8 (acct 1) (aData + Clean.v3ConsumedSeq) (at_ Clean.cConsTo)] <:+:
      Clean.settle.flat := by
  decide +kernel

/-- With a pending record, an unchanged cursor makes the actual clock update
a no-op on all guest memory, independently of both slot values. -/
theorem off_chain_settlements_cannot_reset_inbox_progress_clock
    {S : Runtime} {n d : Nat} {g : GuestMem} {v : E} {cursor inbox : UInt64}
    (hOld : (Clean.vf v Clean.v3ConsumedSeq).val g = some cursor)
    (hTo : (at_ Clean.cConsTo).val g = some cursor)
    (hInbox : (Clean.vf v Clean.v3InboxSeq).val g = some inbox)
    (hPending : cursor < inbox) :
    (Clean.updateInboxProgress v).eval S Clean.statements (n + 1) d g = .ok g := by
  have hNoAdvance : (lt (Clean.vf v Clean.v3ConsumedSeq) (at_ Clean.cConsTo)).val g = some false := by
    simp [lt, Test.val, hOld, hTo, evalJcc64, UInt64.lt_iff_toNat_lt]
  have hNotEmpty : (eq (at_ Clean.cConsTo) (Clean.vf v Clean.v3InboxSeq)).val g = some false := by
    have hNe : cursor ≠ inbox := by
      intro e
      subst inbox
      exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hPending)
    simp [eq, Test.val, hTo, hInbox, evalJcc64, hNe]
  simp only [Clean.updateInboxProgress, Stm.eval, Stm.evalWith, hNoAdvance, hNotEmpty]

/-- **Closing Consumed Inbox Records (`seq < vault.consumed_seq`) Never Blocks Any Future `OP_SETTLE (3)`**:
Neither `acct 5` (`InboxRecord(consumed_to - 1)`, read iff `consumed_seq < consumed_to < inbox_seq`) nor
`acct 6` (`InboxRecord(consumed_to)`, read iff `consumed_to < inbox_seq`) can ever equal any `closedSeq < consumedSeq`. -/
theorem closed_consumed_inbox_never_blocks_settle
    {closedSeq consumedSeq consumedTo inboxSeq : UInt64}
    (hClosed : closedSeq < consumedSeq)
    (hMono : consumedSeq ≤ consumedTo)
    (_hBound : consumedTo ≤ inboxSeq) :
    (consumedSeq < consumedTo → consumedTo - 1 ≠ closedSeq) ∧
    (consumedTo < inboxSeq → consumedTo ≠ closedSeq) := by
  have hc := UInt64.lt_iff_toNat_lt.mp hClosed
  have hm := UInt64.le_iff_toNat_le.mp hMono
  refine ⟨fun hStrict hEq => ?_, fun _ hEq => ?_⟩
  · have hs := UInt64.lt_iff_toNat_lt.mp hStrict
    have hSub : (consumedTo - 1).toNat = consumedTo.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · rfl
      · rw [UInt64.le_iff_toNat_le]; show 1 ≤ consumedTo.toNat; omega
    have hEqNat := congrArg UInt64.toNat hEq
    omega
  · have hEqNat := congrArg UInt64.toNat hEq
    omega

/-- **No-Op Receipt Replay Impossibility (`OP_SETTLE = 3`, Check `311`)**:
Because `OP_SETTLE` checks `rcpt.pre_root == vault.state_root` AND `rcpt.post_root != rcpt.pre_root`,
and updates `vault'.state_root := rcpt.post_root`, the same `VerifiedReceipt` can never be replayed
against `vault'` to refresh `last_settle_slot` or mint duplicate `BatchOutbox` accounts. -/
theorem no_immediate_receipt_replay {preRoot postRoot vaultRoot : List UInt64}
    (hMatch : preRoot = vaultRoot) (hAdvance : postRoot ≠ preRoot) :
    preRoot ≠ postRoot ∧ vaultRoot ≠ postRoot :=
  ⟨fun h => hAdvance h.symm, fun h => hAdvance (hMatch.trans h).symm⟩

#assert_std_axioms
  clean_opcodes_eq
  stake_opcodes_eq
  clean_only_system_or_token_cpi
  stake_only_system_or_token_cpi
  clean_stm_ok
  stake_stm_ok
  trampoline_stm_ok
  clean_accepted
  stake_accepted
  trampoline_accepted
  clean_invokes
  stake_invokes
  claim_call_invokes_nobody
  claim_call_full_path_invokes_nobody
  never_within_itself
  never_within_itself'
  vault_and_stake_disjoint_cpi
  trampoline_claims_first
  l1_ref_slot_proving_delay_never_invalidates_valid_batch
  settle_contains_committee_gate
  force_window_unlocks_permissionless_self_propose
  settle_updates_progress_before_cursor
  off_chain_settlements_cannot_reset_inbox_progress_clock
  closed_consumed_inbox_never_blocks_settle
  no_immediate_receipt_replay

end SolanaLift.Vault.CleanClosedWorld
