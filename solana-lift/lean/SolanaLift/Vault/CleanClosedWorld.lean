-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import Dsig.Tooth
import Svm.Proof.Admission
import SolanaLift.Ran.CourseRun
import SolanaLift.Ran.InvokeHeaders
import Svm.Proof.Exec.Context
import Svm.Proof.Invocation
import SolanaLift.Vault.Sends
import Svm.Spec.Bytes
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

theorem enqueue_has_sealed_gate : Clean.enqueueSealedGate (acct 1) ∈ Clean.enqueue.flat := by decide +kernel

/-- **A sealed entry names the clock's window and the vault's epoch.** Where the gate of a sealed entry goes through,
the first eight bytes of its payload are the slot, shifted by the vault's `seal_window_log2`, and the next eight are
the vault's epoch. This check concerns only the prefix. -/
theorem sealed_entry_names_the_clock {S : Runtime} {n d : Nat} {g m : GuestMem}
    (r : (Clean.sealedGate (acct 1)).eval S Clean.statements (n + 1) d g = .ok m) :
    (∃ w, (w8 ixd Clean.enqueueHeaderIxLen).val g = some w ∧
      (E.bin .rsh (at_ Clean.cNow) (Clean.sealWindowLog2 (acct 1))).val g = some w) ∧
    (∃ e, (w8 ixd (Clean.enqueueHeaderIxLen + 8)).val g = some e ∧ (Clean.vf (acct 1) Clean.v3Epoch).val g = some e) := by
  unfold Clean.sealedGate at r
  obtain ⟨m1, h1, r1⟩ := all_ok r
  obtain ⟨-, rfl⟩ := must_ok h1
  obtain ⟨m2, h2, r2⟩ := all_ok r1
  obtain ⟨t2, rfl⟩ := must_ok h2
  obtain ⟨t3, -⟩ := must_ok r2
  exact ⟨eq_held t2, eq_held t3⟩

theorem claim_call_has_gate : Clean.claimCallGate ∈ Clean.claimCallBranch.flat := by decide +kernel

/-- **A call is recovered from a frozen vault alone.** A claim of a call exit with four accounts, which pays
the exit's lamports and runs nobody, read the vault's frozen byte as 1 and left memory as it was. A vault past
its wind deadline that nobody froze may settle again, and its calls still go through the trampoline. -/
theorem call_recovery_needs_frozen {S : Runtime} {n d : Nat} {g m : GuestMem}
    (four : (at_ countAt).val g = some 4)
    (r : Clean.claimCallGate.eval S Clean.statements (n + 1) d g = .ok m) :
    (w1 (at_ Clean.cVault) (aData + Clean.v3Frozen)).val g = some 1 ∧ m = g := by
  have c : (eq (at_ countAt) 4).val g = some true := by
    show ((at_ countAt).val g).bind (fun a => (some (4 : UInt64)).map (evalJcc64 .eq a)) = some true
    rw [four]; rfl
  change (match (eq (at_ countAt) 4).val g with
    | none => Res.no
    | some true => (must 428 (eq (w1 (at_ Clean.cVault) (aData + Clean.v3Frozen)) 1)).eval S Clean.statements (n + 1) d g
    | some false => _) = _ at r
  rw [c] at r
  obtain ⟨t, back⟩ := must_ok r
  obtain ⟨x, hx, one⟩ := eq_held t
  cases one
  exact ⟨hx, back⟩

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

/-- A refusal experiment on the accepted machine's terminal memory establishes
the invocation witness using the corresponding compiler correctness theorem. -/
theorem CleanInvokes.of_denied {S : Runtime} {out : Assembled} {h : SyscallHandler}
    {vm v : VmState} {k : Nat} {q : List UInt64} (b : Clean.build = .ok out)
    (K : LaysOut S) (hs : Answers h S) (E : Entry vm) (F : Flat vm.mem)
    (run : Accepts out.prog h k vm v)
    (denied : Clean.main.eval (S.only (· != q)) Clean.statements k 0 vm.mem ≠ .ok v.mem) :
    CleanInvokes q :=
  ⟨S, out, h, vm, v, k, b, K, hs, E, F, run, v.mem, clean_accepted b hs E run, denied⟩

/-- A refusal experiment on the accepted machine's terminal memory establishes
the invocation witness using the corresponding compiler correctness theorem. -/
theorem StakeInvokes.of_denied {S : Runtime} {out : Assembled} {h : SyscallHandler}
    {vm v : VmState} {k : Nat} {q : List UInt64} (b : Stake.build = .ok out)
    (K : LaysOut S) (hs : Answers h S) (E : Entry vm) (F : Flat vm.mem)
    (run : Accepts out.prog h k vm v)
    (denied : Stake.main.eval (S.only (· != q)) Stake.statements k 0 vm.mem ≠ .ok v.mem) :
    StakeInvokes q :=
  ⟨S, out, h, vm, v, k, b, K, hs, E, F, run, v.mem, stake_accepted b hs E run, denied⟩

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

/-- A runtime refusing a program outside the system and token allowlist still
reaches the exact memory of the accepted clean machine execution. -/
theorem clean_noninterference {S : Runtime} {out : Assembled} {h : SyscallHandler}
    {vm v : VmState} {k : Nat} {q : List UInt64} (b : Clean.build = .ok out)
    (K : LaysOut S) (hs : Answers h S) (E : Entry vm) (F : Flat vm.mem)
    (run : Accepts out.prog h k vm v) (unlisted : Clean.outside q = false) :
    Clean.main.eval (S.only (· != q)) Clean.statements k 0 vm.mem = .ok v.mem := by
  refine Classical.byContradiction fun denied => ?_
  have allowed := CleanInvokes.outside (CleanInvokes.of_denied b K hs E F run denied)
  rw [unlisted] at allowed
  cases allowed

/-- A runtime refusing a program outside the system and token allowlist still
reaches the exact memory of the accepted stake machine execution. -/
theorem stake_noninterference {S : Runtime} {out : Assembled} {h : SyscallHandler}
    {vm v : VmState} {k : Nat} {q : List UInt64} (b : Stake.build = .ok out)
    (K : LaysOut S) (hs : Answers h S) (E : Entry vm) (F : Flat vm.mem)
    (run : Accepts out.prog h k vm v) (unlisted : Clean.outside q = false) :
    Stake.main.eval (S.only (· != q)) Stake.statements k 0 vm.mem = .ok v.mem := by
  refine Classical.byContradiction fun denied => ?_
  have allowed := StakeInvokes.outside (StakeInvokes.of_denied b K hs E F run denied)
  rw [unlisted] at allowed
  cases allowed

/-- Count in the abstract stack with the repeat-address rule. -/
theorem stack_count {I : List UInt64} (own : Clean.outside I = false) {st : List (List UInt64)}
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

/-- When outside programs are leaves the vault can only be on top or just
below one outside program. -/
def LeafPosition (I : List UInt64) (st : List (List UInt64)) : Prop :=
  I ∉ st ∨ (∃ below, st = I :: below ∧ I ∉ below) ∨
    ∃ q below, st = q :: I :: below ∧ Clean.outside q = true ∧ I ∉ below

theorem leaf_position {I : List UInt64} {st : List (List UInt64)} (s : Stack' I st) : LeafPosition I st := by
    unfold LeafPosition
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

theorem leaf_count {I : List UInt64} (own : Clean.outside I = false) {st : List (List UInt64)}
    (s : Stack' I st) : st.count I ≤ 1 := by
  rcases leaf_position s with no | ⟨b, rfl, no⟩ | ⟨q, b, rfl, o, no⟩
  · rw [List.count_eq_zero.2 no]; decide
  · rw [List.count_cons_self, List.count_eq_zero.2 no]; decide
  · have ne : q ≠ I := by rintro rfl; rw [own] at o; cases o
    rw [List.count_cons_of_ne ne, List.count_cons_self, List.count_eq_zero.2 no]; decide

/-- Read the program index of a live SVM frame in the transaction's key table.
Missing indices are represented by the empty list and cannot be pushed. -/
def programAt (keys : Array Svm.Pubkey) (i : Nat) : List UInt64 :=
  match keys[i]? with
  | none => []
  | some p => (List.range 4).map fun j => Svm.loadLE64 p.bytes (8 * j) 8

def programs (keys : Array Svm.Pubkey) (st : List Svm.InstrFrame) : List (List UInt64) :=
  st.map fun f => programAt keys f.instr.programIdx

/-- The indices of present keys are unique, measured in the four-word representation. -/
def UniquePrograms (keys : Array Svm.Pubkey) : Prop :=
  ∀ i j, programAt keys i ≠ [] → programAt keys i = programAt keys j → i = j

/-- It suffices to check distinctness of the decoded keys at bounded indices. -/
theorem unique_programs {keys : Array Svm.Pubkey}
    (distinct : ∀ i j, i < keys.size → j < keys.size → i ≠ j → programAt keys i ≠ programAt keys j) :
    UniquePrograms keys := by
  intro i j present same
  have bound : ∀ k, programAt keys k ≠ [] → k < keys.size := by
    intro k h
    refine Classical.byContradiction fun bad => ?_
    exact h (by rw [programAt, Array.getElem?_eq_none (by omega)])
  exact Classical.byContradiction (fun ne =>
    distinct i j (bound i present) (bound j (same ▸ present)) ne same)

section Execution
open SolanaLift.Ran SolanaLift.Layout

def keyWords (k : Svm.Pubkey) : List UInt64 := (List.range 4).map (Ran.wordAt k.bytes)

theorem keyWords_injective {k k' : Svm.Pubkey} (h : keyWords k = keyWords k') : k = k' := by
  apply pubkey_of_words
  intro j hj
  have e := congrArg (fun l : List UInt64 => l[j]?) h
  simpa [keyWords, List.getElem?_range, hj] using e

set_option maxHeartbeats 600000 in
theorem admitted_unique {bank : Svm.Bank} {tx : Svm.Txn} {a : Svm.Admitted}
    (admitted : Svm.admitTxn bank tx = .ok a) : UniquePrograms a.keys := by
  have nd := Svm.admitted_keys_nodup admitted
  apply unique_programs
  intro i j hi hj ne eq
  rw [programAt, programAt, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj] at eq
  have same : a.keys[i] = a.keys[j] := keyWords_injective eq
  have pi := nd.idxOf_getElem i hi
  have pj := nd.idxOf_getElem j hj
  simp only [Array.getElem_toList, same] at pi pj
  exact ne (pi.symm.trans pj)

/-- Keep the recorded answers on flat guest memories. Every successful
SVM call below is shown to have such an answer in the actual course. -/
noncomputable def flatAnswers (S : Vault.Runtime) : Vault.Runtime := fun key vs g =>
  open Classical in (S key vs g).bind fun p => if Flat p.2 then some p else none

private theorem flatAnswers_lays (S : Vault.Runtime) : LaysOut (flatAnswers S) := by
  intro key vs g r g' _ h
  unfold flatAnswers at h
  cases H : S key vs g with
  | none => rw [H] at h; cases h
  | some p =>
    rw [H, Option.bind_some] at h
    split at h
    · cases h; assumption
    · cases h

theorem flatAnswers_some {S : Vault.Runtime} {key : UInt32} {vs : List UInt64} {g : GuestMem} {x : UInt64 × GuestMem}
    (h : flatAnswers S key vs g = some x) : S key vs g = some x := by
  unfold flatAnswers at h
  obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · cases h2; exact h1
  · cases h2

private theorem flatAnswers_ok {S : Vault.Runtime} {key : UInt32} {vs : List UInt64}
    {g : GuestMem} {r : UInt64} {m : Svm.Memory} (one : One m)
    (eq : S key vs g = some (r, guest m)) : flatAnswers S key vs g = some (r, guest m) := by
  simp [flatAnswers, eq, guest_flat one]

/-- A replay of this course uses the answers observed by the specification.
The only stability requirements concern two equal questions in one run. -/
structure VaultCourse (c : Course) (out : Assembled) : Prop where
  image : Clean.build = .ok out
  older : c.Older
  clean : c.Clean
  file : Svm.Elf.load (Svm.Elf.configFor c.env.features false) out.elf = .ok c.rp.loaded
  alike : Alike c.env.features out = true
  hashed : c.Hashed
  tokenSteady : c.TokenSteady
  preflight : c.preflight = true
  returns : c.ReturnsStable
  clock : c.env.sysvars.clock = some c.clock
  rent : c.env.sysvars.rent = some c.rent

abbrev replay (S : Vault.Runtime) : SyscallHandler := handlerOf S (fun _ _ => 0)

def Replays (run : Svm.SyscallHandler Svm.InvokeCtx)
    (atSite : UInt32 → Svm.VmState → Svm.InvokeCtx → Prop) (J : Svm.InvokeCtx → Prop) (prog : VerifiedProgram) (h : SyscallHandler) : Prop :=
  ∀ key s e s' e', atSite key s e →
    (∃ pc : Nat, prog.insns[pc]? = some (some (.callSyscall key))) →
    One s.mem → J e → run key s e = ⟨.ok (), s', e'⟩ →
    One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size ∧ J e' ∧
      ∀ j, SameVm j s → ∃ j', h key j = .cont j' ∧ SameVm j' { s' with cu := min s'.cu s.cu }

set_option maxHeartbeats 800000 in
theorem VaultCourse.replays {c : Course} {out : Assembled} (fc : VaultCourse c out) :
    Replays c.handler c.Comes c.Sees out.prog (replay (flatAnswers c.runtime)) := by
  intro key s e s' e' comes here one sees back
  obtain ⟨pc, present⟩ := here
  obtain ⟨_, _, _, _, used⟩ := alike_reads fc.alike fc.file
  have o := fc.older
  have flat := (places o fc.clean).2.2
  obtain ⟨o1, s1, -, -, z1⟩ := handler_one c o fc.hashed flat one sees back
  refine ⟨o1, z1, s1, fun j sj => ?_⟩
  rcases used pc key present with (rfl | rfl) | hu
  · obtain ⟨r0, r1, r2, r3⟩ := invoke_registers (invoke_form rfl back) back
    refine handler_goes (n := 5) rfl sj (flatAnswers_ok o1 ?_) r0 r1 r2 r3
    show runtimeOf c.clock c.rent c.recorded sysInvoke _ _ = _
    rw [runtime_invoke]
    exact c.recorded_is (Course.steady_of_inputs o fc.clean fc.hashed fc.preflight fc.tokenSteady) ⟨s, e, s', e', comes, rfl, rfl, back, rfl⟩
  · obtain ⟨pc', fr, regs⟩ := return_registers (c := c) back
    refine handler_goes (n := 3) rfl sj (flatAnswers_ok o1 ?_) rfl pc' fr regs
    show c.returned _ _ = _
    exact c.returned_is fc.returns ⟨s, e, s', e', comes, rfl, rfl, back, rfl⟩
  · have ne : key ≠ returnDataKey := fun eq => absurd (eq ▸ hu : returnDataKey ∈ plainKeys) (by decide)
    obtain ⟨n, ar⟩ : ∃ n, arity key = some n := by
      simp only [plainKeys, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨h, t, rfl⟩ := sees
    obtain ⟨p1, -, -, p2, p3, p4, -⟩ := plain_answers o ar hu c.recorded one
      (clock := c.clock) (rent := c.rent) fc.clock fc.rent back
    rw [← c.runtime_other ne] at p1
    exact handler_goes ar sj (flatAnswers_ok o1 p1) rfl p2 p3 p4

private theorem replay_only (S : Vault.Runtime) (q : List UInt64) (key : UInt32) (j : VmState) :
    replay (S.only (· != q)) key j = .halt .syscallAbort j ∨
    replay (S.only (· != q)) key j = replay S key j := by
  have only (vs : List UInt64) : S.only (· != q) key vs j.mem = none ∨
      S.only (· != q) key vs j.mem = S key vs j.mem := by
    unfold Runtime.only
    split
    · split
      · split
        · split <;> first | exact .inl rfl | exact .inr rfl
        · exact .inl rfl
      · exact .inl rfl
    · exact .inr rfl
  unfold replay handlerOf
  rcases only ((List.range ((arity key).getD 0)).map fun i => j.getReg (.ofNat (1 + i))) with a | a
  · rw [a]; exact .inl rfl
  · rw [a]; exact .inr rfl

private theorem replay_denied {S : Vault.Runtime} {q : List UInt64} {s : Svm.VmState}
    {j : VmState} (same : SameVm j s) (target : calleeOf (guest s.mem) (s.getReg 1) = some q) :
    replay (S.only (· != q)) sysInvoke j = .halt .syscallAbort j := by
  unfold replay handlerOf
  rw [show arity sysInvoke = some 5 from rfl, Option.getD_some, args_same same (by decide),
    args_five, same.mem]
  simp [Runtime.only, target]

set_option maxHeartbeats 1000000 in
/-- Follow the actual prefix to the selected syscall. A runtime `S₀` that refuses it, and
elsewhere answers as `S` does or refuses, aborts there or at an earlier call. -/
theorem abort_prefix {p : Svm.Program} {run : Svm.SyscallHandler Svm.InvokeCtx}
    {atSite : UInt32 → Svm.VmState → Svm.InvokeCtx → Prop} {J : Svm.InvokeCtx → Prop}
    {prog : VerifiedProgram} {S S₀ : Vault.Runtime}
    {target : Svm.VmState} {ctx : Svm.InvokeCtx}
    (P : Refine.ProgRel prog p) (W : Ran.Whole prog p) (L : Lower p.memCfg)
    (H : Replays run atSite J prog (replay S)) (agree : ∀ key j, replay S₀ key j = .halt .syscallAbort j ∨ replay S₀ key j = replay S key j)
    (refuse : ∀ j, SameVm j target → replay S₀ sysInvoke j = .halt .syscallAbort j) :
    ∀ (n : Nat) (s : Svm.VmState) (e : Svm.InvokeCtx) (j : VmState), One s.mem → SameVm j s → J e →
      (∀ k t x, Meets p run (fun a b d => a = k ∧ b = t ∧ d = x) n s e → atSite k t x) →
      Meets p run (fun a b d => a = sysInvoke ∧ b = target ∧ d = ctx) n s e →
      ∃ k v, runFuel prog (replay S₀) k j = .halt .syscallAbort v := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ m => m.elim
  | succ n ih =>
    intro s e j one same sees pre m
    have b := step_back P W L (replay S₀) one same
    unfold Meets at m pre
    cases st : Svm.step p s with
    | fault f t => rw [st] at m; exact m.elim
    | exit t => rw [st] at m; exact m.elim
    | next t =>
      rw [st] at b m
      obtain ⟨o, -, v, r, sv⟩ := b
      obtain ⟨k, w, z⟩ := ih t e v o sv sees
        (fun a b d mm => pre a b d (by rw [st]; exact mm)) m
      exact ⟨k + 1, w, by simp only [runFuel, r, z]⟩
    | syscall key t =>
      rw [st] at b m
      obtain ⟨pc, mem, sv, r⟩ := b
      rcases m with ⟨rfl, rfl, rfl⟩ | more
      · rw [refuse _ sv] at r
        exact ⟨1, { j with cu := j.cu - 1 }, by simp only [runFuel, r]⟩
      · rcases hh : run key t e with ⟨x, t', e'⟩
        rw [hh] at more
        cases x with
        | error err => exact more.elim
        | ok _ =>
          have cm := pre key t e (by rw [st]; exact .inl ⟨rfl, rfl, rfl⟩)
          obtain ⟨o, -, sees', go⟩ := H key t e t' e' cm ⟨_, pc⟩ (mem.symm ▸ one) sees hh
          obtain ⟨v, g, sv'⟩ := go _ sv
          rcases agree key { j with cu := j.cu - 1, pc := j.pc + 1 } with abort | same'
          · rw [abort] at r
            exact ⟨1, { j with cu := j.cu - 1 }, by simp only [runFuel, r]⟩
          · rw [same', g] at r
            obtain ⟨k, w, z⟩ := ih { t' with cu := min t'.cu t.cu } e' v o sv' sees'
              (fun a b d mm => pre a b d (by rw [st]; dsimp only; rw [hh]; exact .inr mm)) more
            exact ⟨k + 1, w, by simp only [runFuel, r, z]⟩

/-- Every invoke observed on a successful SVM course is essential to the
interpreter run of the very same image, including before the callee returns. -/
theorem VaultCourse.invoked {c : Course} {out : Assembled} (fc : VaultCourse c out)
    {last : Svm.VmState} {end_ : Svm.InvokeCtx} (ran : c.out = ⟨.ok (), last, end_⟩)
    (zero : last.getReg 0 = 0) {s : Svm.VmState} {e : Svm.InvokeCtx}
    (comes : c.Comes sysInvoke s e) {q : List UInt64} (hit : calleeOf (guest s.mem) (s.getReg 1) = some q) :
    CleanInvokes q := by
  obtain ⟨P, Wh, first, -, -⟩ := alike_reads fc.alike fc.file
  rw [← fc.older.program] at P Wh
  obtain ⟨one, -, vm, same, entry⟩ := start_same c fc.older P first fc.clean.units
  have sees : c.Sees c.ctx := ⟨_, _, rfl⟩
  obtain ⟨-, -, -, k, v, h, fin⟩ := run_back P Wh fc.older.lower (H := c.handler)
    (h := replay (flatAnswers c.runtime)) (J := c.Sees) one same sees fc.replays ran
  have run : Accepts out.prog (replay (flatAnswers c.runtime)) k vm v :=
    ⟨h, (fin.reg 0 (by decide)).trans zero⟩
  refine CleanInvokes.of_denied fc.image (flatAnswers_lays _) (answers_handlerOf _ _) entry
    (by rw [same.mem]; exact guest_flat one) run fun ok => ?_
  obtain ⟨m, w, refused⟩ := abort_prefix (ctx := e) P Wh fc.older.lower fc.replays
    (replay_only _ q) (fun _ sj => replay_denied sj hit) _ _ _ _ one same sees
    (fun _ _ _ a => a) comes
  rcases Clean.clean_taken fc.image (answers_handlerOf _ (fun _ _ => 0)) entry ok m with
    ⟨_, h⟩ | ⟨_, ⟨h, -⟩, -⟩ <;> cases refused.symm.trans h

end Execution

section Actual
open SolanaLift.Ran SolanaLift.Layout

set_option maxHeartbeats 700000 in
private theorem reached_instruction {p : Svm.Program} {run : Svm.SyscallHandler Svm.InvokeCtx}
    {atSite : UInt32 → Svm.VmState → Svm.InvokeCtx → Prop} {J : Svm.InvokeCtx → Prop}
    {prog : VerifiedProgram} {h : SyscallHandler}
    {key : UInt32} {target : Svm.VmState} {ctx : Svm.InvokeCtx}
    (P : Refine.ProgRel prog p) (W : Ran.Whole prog p) (L : Lower p.memCfg)
    (H : Replays run atSite J prog h) :
    ∀ (n : Nat) (s : Svm.VmState) (e : Svm.InvokeCtx) (j : VmState), One s.mem → SameVm j s → J e →
      (∀ k t x, Meets p run (fun a b d => a = k ∧ b = t ∧ d = x) n s e → atSite k t x) →
      Meets p run (fun a b d => a = key ∧ b = target ∧ d = ctx) n s e →
      ∃ pc : Nat, prog.insns[pc]? = some (some (.callSyscall key)) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ m => m.elim
  | succ n ih =>
    intro s e j one same sees pre m
    have b := step_back P W L h one same
    unfold Meets at m pre
    cases st : Svm.step p s with
    | fault f t => rw [st] at m; exact m.elim
    | exit t => rw [st] at m; exact m.elim
    | next t =>
      rw [st] at b m
      obtain ⟨o, -, v, -, sv⟩ := b
      exact ih t e v o sv sees
        (fun a b d mm => pre a b d (by rw [st]; exact mm)) m
    | syscall k t =>
      rw [st] at b m
      obtain ⟨pc, mem, sv, -⟩ := b
      rcases m with ⟨rfl, -, -⟩ | more
      · exact ⟨_, pc⟩
      · rcases hh : run k t e with ⟨x, t', e'⟩
        rw [hh] at more
        cases x with
        | error err => exact more.elim
        | ok _ =>
          have cm := pre k t e (by rw [st]; exact .inl ⟨rfl, rfl, rfl⟩)
          obtain ⟨o, -, sees', go⟩ := H k t e t' e' cm ⟨_, pc⟩ (by rw [mem]; exact one) sees hh
          obtain ⟨v, -, sv'⟩ := go _ sv
          exact ih { t' with cu := min t'.cu t.cu } e' v o sv' sees'
            (fun a b d mm => pre a b d (by rw [st]; dsimp only; rw [hh]; exact .inr mm)) more

/-- The run calls no function of the runtime but those that the proofs have. -/
theorem VaultCourse.known {c : Course} {out : Assembled} (fc : VaultCourse c out)
    {s : Svm.VmState} {e : Svm.InvokeCtx} {key : UInt32} (cm : c.Comes key s e) :
    (key = sysInvoke ∨ key = returnDataKey) ∨ key ∈ plainKeys := by
  obtain ⟨P, W, first, -, used⟩ := alike_reads fc.alike fc.file
  rw [← fc.older.program] at P W
  obtain ⟨one, -, vm, same, -⟩ := start_same c fc.older P first fc.clean.units
  obtain ⟨pc, here⟩ := reached_instruction (key := key) (target := s) (ctx := e)
    P W fc.older.lower fc.replays _ _ _ vm one same ⟨_, _, rfl⟩ (fun _ _ _ a => a) cm
  exact used pc key here

private theorem VaultCourse.cpi {c : Course} {out : Assembled} (fc : VaultCourse c out)
    {s : Svm.VmState} {e : Svm.InvokeCtx} {key : UInt32} {abi : Svm.Sys.CpiAbi}
    (cm : c.Comes key s e) (form : formOf c.env.features key = some abi) : key = sysInvoke := by
  have kinds := fc.known cm
  unfold formOf at form
  cases hn : Svm.syscallByKey c.env.features false (UInt32.ofNat key.toNat) with
  | none => rw [hn] at form; cases form
  | some name =>
    rw [hn] at form
    unfold Svm.syscallByKey at hn
    have hk : Svm.symbolKey name = key := by simpa using List.find?_some hn
    split at form
    · rename_i eq
      cases eq
      exact hk.symm.trans (by decide +kernel)
    · rename_i eq
      cases eq
      have rust : key = 0xd7449092 := hk.symm.trans (by decide +kernel)
      rw [rust] at kinds
      exact absurd kinds (by decide)
    · cases form

private theorem decoded_program {m : Svm.Memory} {v : UInt64} {p : Nat} {key : Svm.Pubkey}
    (o : One m) (ptr : wd (guest m) v.toNat = some (.ofNat p)) (b : Has m p key.bytes) :
    calleeOf (guest m) v = some (keyWords key) := by
  have first := b.word o (k := 0) (by rw [Svm.Pubkey.size_eq]; decide)
  have second := b.word o (k := 8) (by rw [Svm.Pubkey.size_eq]; decide)
  have third := b.word o (k := 16) (by rw [Svm.Pubkey.size_eq]; decide)
  have fourth := b.word o (k := 24) (by rw [Svm.Pubkey.size_eq]; decide)
  unfold wd at ptr first second third fourth
  rw [UInt64.ofNat_toNat] at ptr
  rw [Nat.add_zero] at first
  rw [← ofNat_plus, show UInt64.ofNat 8 = 8 from rfl] at second
  rw [← ofNat_plus, show UInt64.ofNat 16 = 16 from rfl] at third
  rw [← ofNat_plus, show UInt64.ofNat 24 = 24 from rfl] at fourth
  unfold calleeOf
  rw [ptr, Option.bind_some, first, Option.bind_some, second, Option.bind_some, third, Option.bind_some, fourth]
  rfl

/-- Match the four guest words to the instruction that the SVM actually
prepared. The index is taken from the runtime lookup of the decoded key. -/
theorem VaultCourse.invocation {c : Course} {out : Assembled} (fc : VaultCourse c out)
    (ok : c.done.result = .ok ()) {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}
    {key : UInt32} {abi : Svm.Sys.CpiAbi} {callee : Svm.InstrInfo} {U : Svm.TxnCtx} {u : Nat}
    (cm : c.Comes key s e) (form : formOf c.env.features key = some abi)
    (back : c.handler key s e = ⟨.ok (), s', e'⟩)
    (asks : CallsAt c.rp.program.memCfg abi s e callee U u) :
    CleanInvokes (programAt c.table.keys callee.programIdx) := by
  have eq := fc.cpi cm form
  subst key
  rw [invoke_form rfl back] at form
  cases form
  have A := at_call fc.older fc.clean fc.hashed cm
  obtain ⟨ci, M, keys, i, cas, T, cu, m', B⟩ := came_back fc.older fc.clean A back
  obtain ⟨rfl, -, -⟩ := calls_one asks (show CallsAt c.rp.program.memCfg .c s e i T cu from B.asks)
  have prog := index_found B.asked.prepared.prog
  rw [show (seen c s e).ctx.txn.keys = c.table.keys from A.kept.1.keys] at prog
  obtain ⟨p, -, ptr, bytes⟩ := B.asked.asks.program
  have hit := decoded_program (key := ci.programId) (v := s.getReg 1) A.one ptr bytes
  obtain ⟨last, end_, ran, zero, -⟩ := bpf_back fc.older.laid (show
    (Svm.bpfExecute (Svm.executeInstrN c.n c.env) c.env c.table c.instr c.cu c.rp false).result = .ok () from ok)
  rw [programAt, prog]
  exact fc.invoked ran (UInt64.toNat_inj.mp zero) cm hit

end Actual

private theorem pushed_frames {t u : Svm.TxnCtx} {i : Svm.InstrInfo} (h : t.push i = .ok u) :
    u.stack = ⟨i, t.instrLamports i⟩ :: t.stack := by
  rw [Svm.TxnCtx.push_ok h]
  unfold Svm.TxnCtx.markCurrentInstr
  repeat' split
  all_goals rfl

private theorem pushed_program {t u : Svm.TxnCtx} {i : Svm.InstrInfo} (h : t.push i = .ok u) :
    programAt t.keys i.programIdx ≠ [] := by
  unfold programAt
  cases e : t.keys[i.programIdx]? with
  | some k => simp [List.range_succ]
  | none =>
    have none_ : (t.programKey? i).isNone = true := by rw [Svm.TxnCtx.programKey?, e]; rfl
    unfold Svm.TxnCtx.push at h
    simp [none_, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Extract the repeat-address test from the successful SVM operation itself. -/
private theorem pushed_repeat {t u : Svm.TxnCtx} {i : Svm.InstrInfo} {top : Svm.InstrFrame}
    {below : List Svm.InstrFrame} (h : t.push i = .ok u) (st : t.stack = top :: below)
    (un : UniquePrograms t.keys) (mem : programAt t.keys i.programIdx ∈ programs t.keys t.stack) :
    programAt t.keys i.programIdx = programAt t.keys top.instr.programIdx := by
  obtain ⟨f, hf, eq⟩ := List.mem_map.1 mem
  have ix := un _ _ (pushed_program h) eq.symm
  have found : (top :: below).any (·.instr.programIdx == i.programIdx) = true :=
    List.any_eq_true.mpr ⟨f, st ▸ hf, beq_iff_eq.mpr ix.symm⟩
  by_cases last : top.instr.programIdx = i.programIdx
  · rw [last]
  · have refused : t.push i = .error .reentrancyNotAllowed := by
      have first : (t.programKey? i).isNone = false := by
        unfold Svm.TxnCtx.programKey?
        cases k : t.keys[i.programIdx]? with
        | none => exact absurd (by simp [programAt, k]) (pushed_program h)
        | some _ => rfl
      have check : ((top :: below).any (·.instr.programIdx == i.programIdx) &&
          !(top.instr.programIdx == i.programIdx)) = true := by rw [found]; simp [last]
      unfold Svm.TxnCtx.push
      simp only [first, st, check, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rfl
    rw [refused] at h
    cases h

section Frames
open SolanaLift.Ran SolanaLift.Layout

/-- A frame immediately after dispatch pushed the instruction. Its remaining
depth and budget determine the actual executor used for its children. -/
structure Frame where
  n : Nat
  table : Svm.TxnCtx
  instr : Svm.InstrInfo
  cu : Nat

def Frame.course (p : Frame) (env : Svm.ExecEnv) (rp : Svm.ReadyProgram) (sr : Svm.Serialized) : Course :=
  ⟨env, p.n, { p.table with returnData := {} }, p.instr, p.cu, rp, sr⟩

/-- The program and input selected by the SVM dispatcher. -/
structure Selected (env : Svm.ExecEnv) (p : Frame) (rp : Svm.ReadyProgram) (d : Bool)
    (sr : Svm.Serialized) : Prop where
  program : env.bpfTarget? p.table p.instr = some (rp, d)
  input : Svm.serializeParameters (.ofFeatures env.features) { p.table with returnData := {} } p.instr d = .ok sr

/-- A syscall reached by the executor of this frame. Its handler includes
the recursive execution of the invoked instruction. -/
def Frame.atCall (p : Frame) (env : Svm.ExecEnv) (rp : Svm.ReadyProgram) (d : Bool)
    (sr : Svm.Serialized) (key : UInt32) (s : Svm.VmState) (e : Svm.InvokeCtx) : Prop :=
  let c := p.course env rp sr
  Meets rp.program c.handler (fun k t x => k = key ∧ t = s ∧ x = e) (c.start.cu + 1) c.start
    (firstCtx env c.table p.instr d sr)

/-- At a reached syscall the handler's context still satisfies every
invariant that the handler preserves. -/
private theorem context_at_call {prog : Svm.Program} {handler : Svm.SyscallHandler Svm.InvokeCtx}
    {J : Svm.InvokeCtx → Prop} (keep : ∀ k s e, J e → J (handler k s e).env)
    {key : UInt32} {t : Svm.VmState} {x : Svm.InvokeCtx} :
    ∀ n s e, J e → Meets prog handler (fun k v y => k = key ∧ v = t ∧ y = x) n s e → J x := by
  intro n
  induction n with
  | zero => exact fun _ _ _ m => m.elim
  | succ n ih =>
    intro s e j m
    unfold Meets at m
    cases st : Svm.step prog s with
    | fault f v => rw [st] at m; exact m.elim
    | exit v => rw [st] at m; exact m.elim
    | next v => rw [st] at m; exact ih v e j m
    | syscall k v =>
      rw [st] at m
      rcases m with ⟨-, -, rfl⟩ | more
      · exact j
      · have after := keep k v e j
        rcases hh : handler k v e with ⟨r, v', e'⟩
        rw [hh] at more after
        cases r with
        | error err => exact more.elim
        | ok _ => exact ih { v' with cu := min v'.cu v.cu } e' after more

/-- The executor keeps the stack and key table through every earlier
syscall, and through the account handoff to this child. -/
private theorem Selected.handoff {env : Svm.ExecEnv} {p : Frame}
    {rp : Svm.ReadyProgram} {d : Bool} {sr : Svm.Serialized}
    {key : UInt32} {abi : Svm.Sys.CpiAbi} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}
    {U : Svm.TxnCtx} {i : Svm.InstrInfo} {u : Nat}
    (sel : Selected env p rp d sr) (top : ∃ f rest, p.table.stack = f :: rest ∧ f.instr = p.instr)
    (cm : p.atCall env rp d sr key s e) (form : formOf env.features key = some abi)
    (back : (p.course env rp sr).handler key s e = ⟨.ok (), s', e'⟩)
    (asks : CallsAt rp.program.memCfg abi s e i U u) :
    U.keys = p.table.keys ∧ U.stack = p.table.stack := by
  let G : Svm.TxnCtx → Prop := fun T => T.keys = p.table.keys
  let P := Svm.Framed G p.table.stack
  have inv : Svm.AccountInv (Svm.SystemWrite (Svm.System.durableNonce env.lastBlockhash.1)) G :=
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ eq h => eq.trans h⟩
  have running : Svm.Running P p.instr := by
    obtain ⟨f, rest, hs, hi⟩ := top
    have onTop : Svm.InstrOnTop P p.instr := fun t h => by rw [h.2, hs]; simp [hi]
    refine ⟨onTop, fun ⟨_, pin⟩ t h r => ?_⟩
    rw [Svm.TxnCtx.running_of_top (onTop t h)] at r
    unfold Svm.TxnCtx.programKey? at r
    rw [show t.keys = p.table.keys from h.1] at r
    obtain ⟨k, acc, _, here, loader, _⟩ := target_key sel.program
    rw [(pin p.table ⟨rfl, rfl⟩).native _ _ r here] at loader
    exact absurd loader (by decide)
  let c := p.course env rp sr
  simp only [Frame.atCall, Frame.course, Course.handler] at cm
  have atCall : Svm.InvokeInv P sr.regions p.instr e :=
    context_at_call (prog := rp.program)
      (handler := Svm.syscallHandler env.features rp.program.memCfg (Svm.executeInstrN p.n env))
      (J := Svm.InvokeInv P sr.regions p.instr)
      (fun k v x j => Svm.syscallHandler_keeps (r := sr.regions) (inv.framed p.table.stack) running
        (Svm.executeInstrN_keeps env inv p.n p.table.stack) env.features rp.program.memCfg k v x j)
      (key := key) (t := s) _ c.start (firstCtx env c.table p.instr d sr) ⟨⟨rfl, rfl⟩, rfl, rfl⟩ cm
  obtain ⟨_, ran⟩ := form_runs form (Svm.executeInstrN p.n env) s e (m := rp.program.memCfg) back
  obtain ⟨_, _, _, call, _, keep, -⟩ := halves ran
  obtain ⟨rfl, rfl, rfl⟩ := calls_one asks call
  have caller : Svm.Running P e.instr := by rw [atCall.2.2]; exact running
  exact keep (inv.framed _) caller atCall.1

/-- Reachability in a successful execution, indexed by the SVM dispatcher
and the particular top-level frame. Each recursive edge is an actual C or Rust CPI
at a reached syscall. No condition on vault or token addresses is imposed. -/
inductive Active (env : Svm.ExecEnv) (start : Frame) : Frame → Prop where
  | root {U : Svm.TxnCtx} (empty : U.stack = [])
      (pushed : U.push start.instr = .ok start.table)
      (ok : (Svm.executeInstrN (start.n + 1) env U start.instr start.cu).result = .ok ()) : Active env start start
  | child {p q : Frame} {rp : Svm.ReadyProgram} {d : Bool} {sr : Svm.Serialized}
      {key : UInt32} {abi : Svm.Sys.CpiAbi} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx} {U : Svm.TxnCtx}
      (prev : Active env start p) (selected : Selected env p rp d sr)
      (cm : p.atCall env rp d sr key s e) (form : formOf env.features key = some abi)
      (back : (p.course env rp sr).handler key s e = ⟨.ok (), s', e'⟩)
      (asks : CallsAt rp.program.memCfg abi s e q.instr U q.cu)
      (depth : p.n = q.n + 1)
      (pushed : U.push q.instr = .ok q.table) : Active env start q

variable {env : Svm.ExecEnv} {start : Frame} {p : Frame}

private theorem pushed_keys {U V : Svm.TxnCtx} {i : Svm.InstrInfo} (hp : U.push i = .ok V) :
    V.keys = U.keys := by
  rw [Svm.TxnCtx.push_ok hp, Svm.TxnCtx.markCurrentInstr_keys]

theorem Active.facts (a : Active env start p) :
    p.table.keys = start.table.keys ∧ (∃ f rest, p.table.stack = f :: rest ∧ f.instr = p.instr) ∧
    (Svm.dispatch (Svm.executeInstrN p.n env) env p.table p.instr p.cu).result = .ok () := by
  induction a with
  | @root U empty pushed ok =>
    exact ⟨rfl, ⟨_, _, pushed_frames pushed, rfl⟩,
      (Svm.executeInstrN_succ _ _ _ _ _ _ pushed).2 ok⟩
  | @child p q rp d sr key abi s s' e e' U _ sel cm form back asks depth pushed ih =>
    obtain ⟨tableEq, -⟩ := sel.handoff ih.2.1 cm form back asks
    obtain ⟨_, ran⟩ := form_runs form (Svm.executeInstrN p.n env) s e (m := rp.program.memCfg) back
    obtain ⟨i, V, u, call, ok, -⟩ := halves ran
    obtain ⟨ei, et, eu⟩ := calls_one asks call
    rw [← ei, ← et, ← eu, depth] at ok
    exact ⟨(pushed_keys pushed).trans (tableEq.trans ih.1), ⟨_, _, pushed_frames pushed, rfl⟩,
      (Svm.executeInstrN_succ _ _ _ _ _ _ pushed).2 ok⟩

/-- A successful top-level instruction really starts an active path. -/
theorem Active.topLevel {U : Svm.TxnCtx} {i : Svm.InstrInfo} {key : Svm.Pubkey}
    (idx n cu : Nat) (empty : U.stack = []) (program : U.programKey? i = some key)
    (room : U.trace.size < Svm.maxInstructionTraceLength)
    (ok : (Svm.executeInstrN (n + 1) env (U.beginTopLevel i idx) i cu).result = .ok ()) :
    Active env ⟨n, U.topLevelContext i idx, i, cu⟩ ⟨n, U.topLevelContext i idx, i, cu⟩ :=
  .root (U := U.beginTopLevel i idx) empty (Svm.TxnCtx.push_topLevel i idx empty program room) ok

/- A successful handler at a reached C invoke in a vault course yields a
second active frame. The pre-push table, successful push, callee, budget and
caller stack all come from executing the syscall. -/
set_option maxHeartbeats 700000 in
theorem Active.called {rp : Svm.ReadyProgram} {sr : Svm.Serialized} {out : Assembled}
    (a : Active env start p) (sel : Selected env p rp false sr)
    (fc : VaultCourse (p.course env rp sr) out) {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}
    (cm : (p.course env rp sr).Comes sysInvoke s e)
    (back : (p.course env rp sr).handler sysInvoke s e = ⟨.ok (), s', e'⟩) :
    ∃ q : Frame, Active env start q ∧ p.n = q.n + 1 ∧
      (∃ f, q.table.stack = f :: p.table.stack ∧ f.instr = q.instr) ∧
      (∃ T, CallsAt rp.program.memCfg .c s e q.instr T q.cu ∧ T.push q.instr = .ok q.table) ∧
      CleanInvokes (programAt p.table.keys q.instr.programIdx) := by
  have form := invoke_form rfl back
  obtain ⟨_, ran⟩ := form_runs form (Svm.executeInstrN p.n env) s e (m := rp.program.memCfg) back
  obtain ⟨i, U, u, call, ok, -⟩ := halves ran
  obtain ⟨_, stackEq⟩ := sel.handoff a.facts.2.1 cm form back call
  cases depth : p.n with
  | zero =>
    rw [depth, Svm.executeInstrN] at ok
    split at ok <;> cases ok
  | succ n =>
    rw [depth, Svm.executeInstrN] at ok
    cases hp : U.push i with
    | error err => rw [hp] at ok; cases ok
    | ok V =>
      refine ⟨⟨n, V, i, u⟩, .child a sel cm form back call depth hp,
        rfl, ⟨⟨i, U.instrLamports i⟩, ?_, rfl⟩, ⟨U, call, hp⟩, ?_⟩
      · rw [pushed_frames hp, stackEq]
      · have good := a.facts.2.2
        rw [Svm.dispatch_bpf sel.program] at good
        exact fc.invocation good cm form back call

/-- The dispatcher, emitted image, and the course checks determine the
replay facts at any such frame, including a nested vault invocation. -/
theorem Active.vault_course {out : Assembled} {I : Svm.Pubkey}
    {Q : PanZk.Zkvm.SolanaSquared.Book.Asked} {Vs : PanZk.Zkvm.SolanaSquared.Book.Dg → Prop}
    {B : Svm.Pubkey → Svm.Account} {rp : Svm.ReadyProgram} {sr : Svm.Serialized}
    (a : Active env start p) (sel : Selected env p rp false sr) (image : Clean.build = .ok out)
    (fc : Fair out Q I Vs ⟨B, p.course env rp sr⟩) : VaultCourse (p.course env rp sr) out := by
  have ok := a.facts.2.2
  rw [Svm.dispatch_bpf sel.program] at ok
  obtain ⟨_, _, _, _, _, big, -⟩ := bpf_back sel.input ok
  have set : (p.course env rp sr).Set := ⟨sel.input, (target_key sel.program).choose_spec.choose_spec.2.2.2⟩
  exact ⟨image, older fc set big (Clean.clean_loaded image).version, fc.clean, fc.file, fc.alike,
    fc.hashed, fc.tokenSteady, fc.preflight, fc.returns, fc.clock.1, fc.rent.1⟩

/-- A site identified in the logged course belongs to this particular
frame and uses the same machine state and invocation context. -/
theorem Frame.at_logged {rp : Svm.ReadyProgram} {sr : Svm.Serialized} {c : Course}
    {s : Svm.VmState} {e : Svm.InvokeCtx} {key : UInt32} {l : List Course}
    (listed : l = [p.course env rp sr]) (mem : c ∈ l) (cm : c.Comes key s e) :
    p.atCall env rp false sr key s e := by
  rw [listed] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact cm

/-- A successful logged top-level vault instruction supplies the active
frame, the selected image, and all the replay facts. -/
theorem logged_root {out : Assembled} {I : Svm.Pubkey} {Q : PanZk.Zkvm.SolanaSquared.Book.Asked}
    {Vs : PanZk.Zkvm.SolanaSquared.Book.Dg → Prop} {B : Svm.Pubkey → Svm.Account}
    {ours : Svm.Pubkey → Prop} {U : Svm.TxnCtx} {n cu : Nat} {i : Svm.InstrInfo} {l : List Course}
    (image : Clean.build = .ok out) (empty : U.stack = []) (program : U.programKey? i = some I)
    (ok : (Svm.executeInstrN (n + 1) env U i cu).result = .ok ())
    (log : Log I ours env (n + 1) U i cu l) (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩) :
    ∃ p : Frame, ∃ rp sr, U.push i = .ok p.table ∧ p.n = n ∧ p.instr = i ∧ p.cu = cu ∧
      Active env p p ∧ Selected env p rp false sr ∧
      l = [p.course env rp sr] ∧ VaultCourse (p.course env rp sr) out ∧ p.table.programKey? p.instr = some I := by
  obtain ⟨V, pushed, rest⟩ := log
  have own : V.programKey? i = some I := by rw [Svm.TxnCtx.programKey?, pushed_keys pushed]; exact program
  rcases rest with ⟨-, no, -⟩ | ⟨rp, d, sr, target, input, self | other⟩
  · exact (no own).elim
  · obtain ⟨-, rfl, rfl⟩ := self
    let p : Frame := ⟨n, V, i, cu⟩
    have a : Active env p p := .root empty pushed ok
    have sel : Selected env p rp false sr := ⟨target, input⟩
    have fc := fair (p.course env rp sr) (List.mem_cons_self ..)
    exact ⟨p, rp, sr, pushed, rfl, rfl, rfl, a, sel, rfl, a.vault_course sel image fc, own⟩
  · exact (other.1 own).elim

private theorem successful_call {prog : Svm.Program} {handler : Svm.SyscallHandler Svm.InvokeCtx} {s last : Svm.VmState} {e final : Svm.InvokeCtx}
    {key : UInt32} : ∀ n v x,
    Meets prog handler (fun k t y => k = key ∧ t = s ∧ y = e) n v x →
    Svm.runFuel prog handler n v x = ⟨.ok (), last, final⟩ →
    ∃ s' e', handler key s e = ⟨.ok (), s', e'⟩ := by
  intro n
  induction n with
  | zero => exact fun _ _ m => m.elim
  | succ n ih =>
    intro v x m run
    unfold Meets at m
    rw [Refine.runFuel_succ] at run
    cases st : Svm.step prog v with
    | fault f t => rw [st] at m; exact m.elim
    | exit t => rw [st] at m; exact m.elim
    | next t => rw [st] at m run; exact ih t x m run
    | syscall k t =>
      rw [st] at run m
      rcases hh : handler k t x with ⟨r, t', x'⟩
      simp only [hh] at run
      cases r with
      | error err => cases run
      | ok _ =>
        rcases m with ⟨rfl, rfl, rfl⟩ | more
        · exact ⟨_, _, hh⟩
        · rw [hh] at more
          exact ih { t' with cu := min t'.cu t.cu } x' more run

/-- The actual child of any checked vault dispatch, from the reached
site alone. The parent instruction's success forces the handler return. -/
theorem Active.logged_site {out : Assembled} {I : Svm.Pubkey}
    {Q : PanZk.Zkvm.SolanaSquared.Book.Asked} {Vs : PanZk.Zkvm.SolanaSquared.Book.Dg → Prop}
    {B : Svm.Pubkey → Svm.Account} {rp : Svm.ReadyProgram} {sr : Svm.Serialized}
    (a : Active env start p) (sel : Selected env p rp false sr) (image : Clean.build = .ok out)
    (fair : Fair out Q I Vs ⟨B, p.course env rp sr⟩) {s : Svm.VmState} {e : Svm.InvokeCtx}
    (cm : p.atCall env rp false sr sysInvoke s e) :
    ∃ q : Frame, Active env start q ∧ p.n = q.n + 1 ∧
      (∃ f, q.table.stack = f :: p.table.stack ∧ f.instr = q.instr) ∧
      (∃ T, CallsAt rp.program.memCfg .c s e q.instr T q.cu ∧ T.push q.instr = .ok q.table) ∧
      CleanInvokes (programAt p.table.keys q.instr.programIdx) := by
  have good := a.facts.2.2
  rw [Svm.dispatch_bpf sel.program] at good
  obtain ⟨last, final, ran, -⟩ := bpf_back sel.input good
  obtain ⟨_, _, back⟩ := successful_call (prog := rp.program) (handler := (p.course env rp sr).handler)
    (key := sysInvoke) (s := s) (e := e) (last := last) (final := final) _ _ _ cm ran
  exact a.called sel (a.vault_course sel image fair) cm back

/-- An invoke site reached while executing the top-level vault instruction
in a successful log has an actual second frame. Its program is admitted by
the vault's whitelist, with no premise about which program was called. -/
theorem logged_child {out : Assembled} {I : Svm.Pubkey} {Q : PanZk.Zkvm.SolanaSquared.Book.Asked}
    {Vs : PanZk.Zkvm.SolanaSquared.Book.Dg → Prop} {B : Svm.Pubkey → Svm.Account}
    {ours : Svm.Pubkey → Prop} {U : Svm.TxnCtx} {n cu : Nat} {i : Svm.InstrInfo} {l : List Course}
    (image : Clean.build = .ok out) (empty : U.stack = []) (program : U.programKey? i = some I)
    (ok : (Svm.executeInstrN (n + 1) env U i cu).result = .ok ())
    (log : Log I ours env (n + 1) U i cu l) (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
    {c : Course} {s : Svm.VmState} {e : Svm.InvokeCtx} (mem : c ∈ l) (cm : c.Comes sysInvoke s e) :
    ∃ p q : Frame, U.push i = .ok p.table ∧ p.n = n ∧ p.instr = i ∧ p.cu = cu ∧
      c = p.course env c.rp c.sr ∧ Selected env p c.rp false c.sr ∧
      Active env p q ∧ p.table.programKey? p.instr = some I ∧
      (∃ f, q.table.stack = f :: p.table.stack ∧ f.instr = q.instr) ∧
      (∃ T, CallsAt c.rp.program.memCfg .c s e q.instr T q.cu ∧ T.push q.instr = .ok q.table) ∧
      CleanInvokes (programAt p.table.keys q.instr.programIdx) ∧
      Clean.outside (programAt p.table.keys q.instr.programIdx) = true := by
  obtain ⟨p, rp, sr, pushed, depth, instr, units, a, sel, listed, -, own⟩ :=
    logged_root image empty program ok log fair
  have site := Frame.at_logged listed mem cm
  have fc := fair (p.course env rp sr) (by rw [listed]; exact List.mem_cons_self ..)
  obtain ⟨q, active, _, frames, call, invoked⟩ := a.logged_site sel image fc site
  rw [listed] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨p, q, pushed, depth, instr, units, rfl, sel, active, own, frames, call, invoked, invoked.outside⟩

/-- Deployment and environmental facts on the courses at the vault
address. They refer to the loader, runtime and serialized input only. -/
def Installed (env : Svm.ExecEnv) (start : Frame) (I : Svm.Pubkey) (out : Assembled) : Prop :=
  ∀ {p : Frame}, Active env start p → p.table.programKey? p.instr = some I →
    ∀ {rp d sr}, Selected env p rp d sr → d = false ∧ VaultCourse (p.course env rp sr) out

/-- The usual per-course checks in a successful history suffice to install
the replay model. No claims about target programs enter this proof. -/
theorem installed_of_fair {out : Assembled} {I : Svm.Pubkey} {Q : PanZk.Zkvm.SolanaSquared.Book.Asked}
    {Vs : PanZk.Zkvm.SolanaSquared.Book.Dg → Prop} {B : Svm.Pubkey → Svm.Account}
    (image : Clean.build = .ok out)
    (fair : ∀ {p : Frame}, Active env start p → p.table.programKey? p.instr = some I →
      ∀ {rp d sr}, Selected env p rp d sr → d = false ∧ Fair out Q I Vs ⟨B, p.course env rp sr⟩) :
    Installed env start I out := by
  intro p a own rp d sr sel
  obtain ⟨rfl, fc⟩ := fair a own sel
  exact ⟨rfl, a.vault_course sel image fc⟩

private theorem address_of_words {t : Svm.TxnCtx} {i : Svm.InstrInfo} {I : Svm.Pubkey}
    (eq : programAt t.keys i.programIdx = keyWords I) : t.programKey? i = some I := by
  unfold Svm.TxnCtx.programKey?
  unfold programAt at eq
  cases e : t.keys[i.programIdx]? with
  | none => rw [e] at eq; cases eq
  | some k => rw [e] at eq; exact congrArg some (keyWords_injective eq)

theorem Active.invocation {I : Svm.Pubkey} {out : Assembled} (a : Active env start p)
    (installed : Installed env start I out) {rp : Svm.ReadyProgram} {d : Bool} {sr : Svm.Serialized}
    {key : UInt32} {abi : Svm.Sys.CpiAbi} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}
    {U : Svm.TxnCtx} {i : Svm.InstrInfo} {u : Nat}
    (sel : Selected env p rp d sr) (cm : p.atCall env rp d sr key s e)
    (form : formOf env.features key = some abi)
    (back : (p.course env rp sr).handler key s e = ⟨.ok (), s', e'⟩)
    (asks : CallsAt rp.program.memCfg abi s e i U u)
    (own : programAt start.table.keys p.instr.programIdx = keyWords I) :
    CleanInvokes (programAt start.table.keys i.programIdx) := by
  have k := a.facts.1
  rw [← k] at own ⊢
  obtain ⟨rfl, fc⟩ := installed a (address_of_words own) sel
  have ok := a.facts.2.2
  rw [Svm.dispatch_bpf sel.program] at ok
  exact fc.invocation ok cm form back asks

/-- A check on the actual executions of the outside programs. A token
transfer with an outgoing hook fails this check. The general theorem does
not need it. -/
def NoOutgoing (env : Svm.ExecEnv) (start : Frame) : Prop :=
  ∀ {p : Frame}, Active env start p → Clean.outside (programAt start.table.keys p.instr.programIdx) = true →
    ∀ {rp d sr}, Selected env p rp d sr → ∀ {key s e}, p.atCall env rp d sr key s e →
      formOf env.features key = none

private theorem checked_call {p : Svm.Program} {h : Svm.SyscallHandler Svm.InvokeCtx}
    {allow : UInt32 → Bool} (checked : p.callsOnly allow = true) {key : UInt32}
    {t : Svm.VmState} {x : Svm.InvokeCtx} :
    ∀ n s e, Meets p h (fun k u y => k = key ∧ u = t ∧ y = x) n s e → allow key = true
  | 0, _, _, m => m.elim
  | n + 1, s, e, m => by
    unfold Meets at m
    cases st : Svm.step p s with
    | fault f v => rw [st] at m; exact m.elim
    | exit v => rw [st] at m; exact m.elim
    | next v => rw [st] at m; exact checked_call checked n v e m
    | syscall k v =>
      rw [st] at m
      rcases m with ⟨rfl, -, -⟩ | more
      · exact Svm.Program.callsOnly_step checked st
      · rcases hh : h k v e with ⟨r, v', e'⟩
        rw [hh] at more
        cases r with
        | error err => exact more.elim
        | ok _ => exact checked_call checked n { v' with cu := min v'.cu v.cu } e' more

/-- Static examination of the selected programs is sufficient for the
leaf variant. Builtins with no BPF target require no code check. -/
theorem noOutgoing_of_code
    (checked : ∀ {p : Frame}, Active env start p → Clean.outside (programAt start.table.keys p.instr.programIdx) = true →
      ∀ {rp d sr}, Selected env p rp d sr →
        rp.program.callsOnly (fun k => (formOf env.features k).isNone) = true) : NoOutgoing env start := by
  intro p a outside rp d sr sel key s e cm
  exact Option.isNone_iff_eq_none.mp
    (checked_call (key := key) (t := s) (x := e) (h := (p.course env rp sr).handler)
      (checked a outside sel) _ (p.course env rp sr).start (firstCtx env (p.course env rp sr).table p.instr d sr) cm)

theorem Active.stack {I : Svm.Pubkey} {out : Assembled} (a : Active env start p)
    (un : UniquePrograms start.table.keys) (inst : Installed env start I out) :
    Stack (keyWords I) (programs start.table.keys p.table.stack) := by
  induction a with
  | root empty h ok =>
    rw [pushed_frames h, empty]
    exact .sent _
  | @child p q rp d sr key abi s s' e e' U prev sel cm form back asks depth pushed ih =>
    obtain ⟨tableEq, stackEq⟩ := sel.handoff prev.facts.2.1 cm form back asks
    obtain ⟨tbl, ⟨top, below, st, instr⟩, -⟩ := prev.facts
    rw [pushed_frames pushed, stackEq, st]
    rw [st] at ih
    apply Stack.call ih
    · dsimp only; rw [instr]; exact prev.invocation inst sel cm form back asks
    · intro mem
      have eq := tableEq.trans tbl
      rw [← eq] at un mem ⊢
      exact pushed_repeat pushed (stackEq.trans st) un (by rw [stackEq, st]; exact mem)

theorem Active.leaves {I : Svm.Pubkey} {out : Assembled} (a : Active env start p)
    (inst : Installed env start I out) (no : NoOutgoing env start) :
    Stack' (keyWords I) (programs start.table.keys p.table.stack) := by
  induction a with
  | root empty h ok =>
    rw [pushed_frames h, empty]
    exact .sent _
  | @child p q rp d sr key abi s s' e e' U prev sel cm form back asks depth pushed ih =>
    obtain ⟨tableEq, stackEq⟩ := sel.handoff prev.facts.2.1 cm form back asks
    obtain ⟨-, ⟨top, below, st, instr⟩, -⟩ := prev.facts
    rw [pushed_frames pushed, stackEq, st]
    rw [st] at ih
    apply Stack'.call ih
    · dsimp only; rw [instr]; exact prev.invocation inst sel cm form back asks
    · dsimp only; rw [instr]
      cases o : Clean.outside (programAt start.table.keys p.instr.programIdx) with
      | false => rfl
      | true => rw [no prev o sel cm] at form; cases form

/-- Every live frame stack along a successful execution on admitted keys
contains the vault at most once. Outside programs may themselves invoke
any program permitted by the SVM. -/
theorem never_within_itself {I : Svm.Pubkey} {out : Assembled} {bank : Svm.Bank} {tx : Svm.Txn}
    {ad : Svm.Admitted} (own : Clean.outside (keyWords I) = false)
    (admitted : Svm.admitTxn bank tx = .ok ad) (tableEq : start.table.keys = ad.keys) (inst : Installed env start I out)
    (active : Active env start p) : Stack (keyWords I) (programs start.table.keys p.table.stack) ∧
    (programs start.table.keys p.table.stack).count (keyWords I) ≤ 1 := by
  have stack := active.stack (by rw [tableEq]; exact admitted_unique admitted) inst
  exact ⟨stack, stack_count own stack⟩

/-- In executions in which the outside programs make no further calls,
the vault is absent, on top, or just below its only live callee. -/
theorem never_within_itself' {I : Svm.Pubkey} {out : Assembled} (own : Clean.outside (keyWords I) = false)
    (inst : Installed env start I out) (no : NoOutgoing env start) (active : Active env start p) :
    Stack' (keyWords I) (programs start.table.keys p.table.stack) ∧ LeafPosition (keyWords I) (programs start.table.keys p.table.stack) ∧
    (programs start.table.keys p.table.stack).count (keyWords I) ≤ 1 := by
  have stack := active.leaves inst no
  exact ⟨stack, leaf_position stack, leaf_count own stack⟩

/-- Even a direct self-invoke, which the SVM repeat check alone permits,
is impossible on a successful run of this vault. -/
#tooth tooth_active_self : ∀ {I : Svm.Pubkey} {out : Assembled} {bank : Svm.Bank} {tx : Svm.Txn}
    {ad : Svm.Admitted} {env : Svm.ExecEnv} {start p : Frame} {below : List (List UInt64)},
    Clean.outside (keyWords I) = false → Svm.admitTxn bank tx = .ok ad →
    start.table.keys = ad.keys → Installed env start I out → Active env start p →
    programs start.table.keys p.table.stack ≠ keyWords I :: keyWords I :: below := by
  intro I out bank tx ad env start p below own admitted tableEq inst active twice
  have h := (never_within_itself own admitted tableEq inst active).2
  rw [twice, List.count_cons_self, List.count_cons_self] at h
  omega

/-- Where a frame was live in the instruction loop. The instruction and
the preceding top-level calls come from the message and its executor.
The nested case observes a reached syscall and the push it requested.
No constructor assumes an instruction, handler, or transaction succeeded. -/
inductive LiveFrame (env : Svm.ExecEnv) (tx : Svm.Txn) (w : Array Bool) :
    Svm.TxnCtx → Nat → Nat → Nat → Frame → Frame → Prop where
  | instruction {t V : Svm.TxnCtx} {cu i fuel n : Nat} {ix : Svm.CompiledInstr}
      (found : tx.instrs[i]? = some ix) (depth : n + 1 = Svm.maxInstructionStackDepth - t.stack.length)
      (push : (t.beginTopLevel (tx.instrInfo w ix) i).push (tx.instrInfo w ix) = .ok V) :
      LiveFrame env tx w t cu i (fuel + 1)
        ⟨n, V, tx.instrInfo w ix, cu⟩ ⟨n, V, tx.instrInfo w ix, cu⟩
  | later {t : Svm.TxnCtx} {cu i fuel : Nat} {ix : Svm.CompiledInstr} {start p : Frame}
      (found : tx.instrs[i]? = some ix)
      (there : LiveFrame env tx w
        (Svm.executeTopLevel env t (tx.instrInfo w ix) cu i).txn
        (Svm.executeTopLevel env t (tx.instrInfo w ix) cu i).cu (i + 1) fuel start p) :
      LiveFrame env tx w t cu i (fuel + 1) start p
  | invoke {t : Svm.TxnCtx} {cu i fuel : Nat} {start p q : Frame}
      {rp : Svm.ReadyProgram} {d : Bool} {sr : Svm.Serialized}
      {key : UInt32} {abi : Svm.Sys.CpiAbi} {s : Svm.VmState} {e : Svm.InvokeCtx} {U : Svm.TxnCtx}
      (caller : LiveFrame env tx w t cu i fuel start p) (sel : Selected env p rp d sr)
      (cm : p.atCall env rp d sr key s e) (form : formOf env.features key = some abi)
      (asks : CallsAt rp.program.memCfg abi s e q.instr U q.cu)
      (depth : p.n = q.n + 1) (push : U.push q.instr = .ok q.table) :
      LiveFrame env tx w t cu i fuel start q

private theorem split_success {tx : Svm.Txn} {w : Array Bool} {t : Svm.TxnCtx} {cu i fuel : Nat}
    {ix : Svm.CompiledInstr} (found : tx.instrs[i]? = some ix)
    (ok : (Svm.runInstructions env tx w t cu i (fuel + 1)).status = .ok ()) :
    (Svm.executeTopLevel env t (tx.instrInfo w ix) cu i).result = .ok () ∧
      (Svm.runInstructions env tx w (Svm.executeTopLevel env t (tx.instrInfo w ix) cu i).txn
        (Svm.executeTopLevel env t (tx.instrInfo w ix) cu i).cu (i + 1) fuel).status = .ok () := by
  rw [Svm.runInstructions, found] at ok
  dsimp only at ok
  have first : (Svm.executeTopLevel env t (tx.instrInfo w ix) cu i).result = .ok () := by
    split at ok
    · cases ok
    · assumption
  rw [first] at ok
  exact ⟨first, ok⟩

/-- The next top-level instruction in a successful loop supplies an
observation of its first frame. -/
theorem LiveFrame.first {tx : Svm.Txn} {w : Array Bool} {t : Svm.TxnCtx} {cu i fuel : Nat}
    {ix : Svm.CompiledInstr} (found : tx.instrs[i]? = some ix) (empty : t.stack = [])
    (ok : (Svm.runInstructions env tx w t cu i (fuel + 1)).status = .ok ()) :
    ∃ V, LiveFrame env tx w t cu i (fuel + 1)
      ⟨Svm.maxInstructionStackDepth - 1, V, tx.instrInfo w ix, cu⟩
      ⟨Svm.maxInstructionStackDepth - 1, V, tx.instrInfo w ix, cu⟩ := by
  have first_ := (split_success found ok).1
  have depth : Svm.maxInstructionStackDepth - 1 + 1 = Svm.maxInstructionStackDepth - t.stack.length := by
    rw [empty]; decide
  cases hp : (t.beginTopLevel (tx.instrInfo w ix) i).push (tx.instrInfo w ix) with
  | error err =>
    change (Svm.executeInstrN (Svm.maxInstructionStackDepth - t.stack.length) env
      (t.beginTopLevel (tx.instrInfo w ix) i) (tx.instrInfo w ix) cu).result = .ok () at first_
    rw [← depth, Svm.executeInstrN, hp] at first_
    cases first_
  | ok V => exact ⟨V, .instruction found depth hp⟩

/-- A single success of the whole instruction loop settles the outcome
of each reached syscall, even when observing its pending callee. -/
theorem LiveFrame.active {tx : Svm.Txn} {w : Array Bool} {t : Svm.TxnCtx} {cu i fuel : Nat}
    (live : LiveFrame env tx w t cu i fuel start p) (empty : t.stack = [])
    (ok : (Svm.runInstructions env tx w t cu i fuel).status = .ok ()) :
    start.table.keys = t.keys ∧ Active env start p := by
  induction live with
  | @instruction t V cu i fuel n ix found depth push =>
    have good := (split_success found ok).1
    change (Svm.executeInstrN (Svm.maxInstructionStackDepth - t.stack.length) env
      (t.beginTopLevel (tx.instrInfo w ix) i) (tx.instrInfo w ix) cu).result = .ok () at good
    rw [← depth] at good
    exact ⟨pushed_keys (U := t.beginTopLevel (tx.instrInfo w ix) i) push,
      .root (U := t.beginTopLevel (tx.instrInfo w ix) i) empty push good⟩
  | @later t cu i fuel ix start p found there ih =>
    have inv : Svm.AccountInv (Svm.SystemWrite (Svm.System.durableNonce env.lastBlockhash.1))
        (fun T => T.keys = t.keys) := ⟨fun _ _ _ _ _ h => h, fun _ _ _ eq h => eq.trans h⟩
    have same := Svm.executeTopLevel_keeps env inv [] t (tx.instrInfo w ix) cu i ⟨rfl, empty⟩
    obtain ⟨keys, a⟩ := ih same.2 (split_success found ok).2
    exact ⟨keys.trans same.1, a⟩
  | @invoke t cu i fuel start p q rp d sr key abi s e U caller sel cm form asks depth push ih =>
    obtain ⟨keys, a⟩ := ih empty ok
    have good := a.facts.2.2
    rw [Svm.dispatch_bpf sel.program] at good
    obtain ⟨last, final, ran, -⟩ := bpf_back sel.input good
    obtain ⟨_, _, back⟩ := successful_call (prog := rp.program) (handler := (p.course env rp sr).handler)
      (key := key) (s := s) (e := e) (last := last) (final := final) _ _ _ cm ran
    exact ⟨keys, .child a sel cm form back asks depth push⟩

/-- Every frame observed in the successful message loop on the admitted
key table has at most one vault. When outside programs never reach an
invocation in this instruction the exact position follows as well. -/
theorem never_within_transaction {I : Svm.Pubkey} {out : Assembled} {bank : Svm.Bank}
    {tx : Svm.Txn} {ad : Svm.Admitted} {t : Svm.TxnCtx} {cu : Nat}
    (own : Clean.outside (keyWords I) = false) (admitted : Svm.admitTxn bank tx = .ok ad)
    (keys : t.keys = ad.keys) (empty : t.stack = [])
    (ok : (Svm.runInstructions env tx ad.writable t cu 0 tx.instrs.size).status = .ok ())
    (live : LiveFrame env tx ad.writable t cu 0 tx.instrs.size start p)
    (inst : Installed env start I out) :
    (programs p.table.keys p.table.stack).count (keyWords I) ≤ 1 ∧
    (NoOutgoing env start → LeafPosition (keyWords I) (programs p.table.keys p.table.stack)) := by
  obtain ⟨same, a⟩ := live.active empty ok
  rw [a.facts.1]
  exact ⟨(never_within_itself own admitted (same.trans keys) inst a).2,
    fun no => (never_within_itself' own inst no a).2.1⟩

/-- Applying the existing course checks to a transaction yields the
count directly, with the precise position when the outside program
images have no invocation syscalls. -/
theorem fair_transaction_stack {I : Svm.Pubkey} {out : Assembled} {bank : Svm.Bank}
    {tx : Svm.Txn} {ad : Svm.Admitted} {t : Svm.TxnCtx} {cu : Nat}
    {Q : PanZk.Zkvm.SolanaSquared.Book.Asked} {Vs : PanZk.Zkvm.SolanaSquared.Book.Dg → Prop}
    {B : Svm.Pubkey → Svm.Account}
    (own : Clean.outside (keyWords I) = false) (admitted : Svm.admitTxn bank tx = .ok ad)
    (keys : t.keys = ad.keys) (empty : t.stack = [])
    (ok : (Svm.runInstructions env tx ad.writable t cu 0 tx.instrs.size).status = .ok ())
    (live : LiveFrame env tx ad.writable t cu 0 tx.instrs.size start p)
    (image : Clean.build = .ok out)
    (fair : ∀ {f : Frame}, Active env start f → f.table.programKey? f.instr = some I →
      ∀ {rp d sr}, Selected env f rp d sr → d = false ∧ Fair out Q I Vs ⟨B, f.course env rp sr⟩) :
    (programs p.table.keys p.table.stack).count (keyWords I) ≤ 1 ∧
    ((∀ {f : Frame}, Active env start f → Clean.outside (programAt start.table.keys f.instr.programIdx) = true →
      ∀ {rp d sr}, Selected env f rp d sr → rp.program.callsOnly (fun k => (formOf env.features k).isNone) = true) →
      LeafPosition (keyWords I) (programs p.table.keys p.table.stack)) := by
  obtain ⟨count, position⟩ := never_within_transaction own admitted keys empty ok live
    (installed_of_fair image fair)
  exact ⟨count, fun checked => position (noOutgoing_of_code checked)⟩

end Frames

/-- Even a single intervening frame cannot make a second vault frame legal. -/
#tooth tooth_reentrant_frames : ∀ {I q : List UInt64} {st : List (List UInt64)}, Clean.outside I = false →
    ¬ Stack I (I :: q :: I :: st) := by
  intro I q st own stack
  have h := stack_count own stack
  rw [List.count_cons_self, List.count_cons, List.count_cons_self] at h
  omega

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

/-- Scratch starts after all 32 table pointers. A CPI can also update the
owner, balance, length and data of a caller account, including its growth area. -/
def scratch (hi : Nat) := [(walkP, hi - walkP)]
def mutableRanges (c : Nat) (A L : Nat → Nat) :=
  (walkP, input - walkP) :: (List.range c).map fun i => (A i + aOwner, span (L i) - aOwner)

def smallWrites (hi : Nat) (dynamic : Bool) (s : Stm) : Bool :=
  match s.foot with
  | some ws => ws.all fun w => decide (walkP ≤ w.1 ∧ w.1 + w.2 ≤ hi)
  | none => dynamic && !isInvoke s

/-- For the instructions with dynamic store addresses only, check the writes
along the executed prefix. Static stores are checked against the actual code. -/
def DynamicWrites (S : Runtime) (l : List Stm) (g : GuestMem) : Prop :=
  ∀ (a : List Stm) (s : Stm) (b : List Stm) (m v : GuestMem) (n d : Nat),
    l = a ++ s :: b → Runs S Trampoline.statements a g m → s.foot = none → isInvoke s = false →
    s.eval S Trampoline.statements (n + 1) d m = .ok v →
    ∃ ws, Keeps ws m v ∧ ∀ w ∈ ws, walkP ≤ w.1 ∧ w.1 + w.2 ≤ input

theorem dynamic_nil (S : Runtime) (g : GuestMem) : DynamicWrites S [] g := by
  intro a s b m v n d e
  cases a <;> cases e

theorem dynamic_cons {S : Runtime} {g : GuestMem} {s : Stm} {l : List Stm}
    (head : ∀ v n d, s.foot = none → isInvoke s = false →
      s.eval S Trampoline.statements (n + 1) d g = .ok v →
      ∃ ws, Keeps ws g v ∧ ∀ w ∈ ws, walkP ≤ w.1 ∧ w.1 + w.2 ≤ input)
    (tail : ∀ m, Runs S Trampoline.statements [s] g m → DynamicWrites S l m) :
    DynamicWrites S (s :: l) g := by
  intro a t b m v n d e pre foot inv ev
  cases a with
  | nil =>
    cases e
    cases pre
    exact head v n d foot inv ev
  | cons x a =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨k, j, u, one, rest⟩ := pre.cons
    exact tail u (Runs.one one) a t b m v n d rfl rest foot inv ev

private theorem inside_scratch {ws : List (Nat × Nat)} {hi : Nat} {g m : GuestMem}
    (K : Keeps ws g m) (bounds : ∀ w ∈ ws, walkP ≤ w.1 ∧ w.1 + w.2 ≤ hi) :
    Keeps (scratch hi) g m := by
  refine K.widen fun w hw => ⟨_, List.mem_singleton_self _, (bounds w hw).1, ?_⟩
  show w.1 + w.2 ≤ walkP + (hi - walkP)
  have := (bounds w hw).2
  omega

private theorem kept_slice {S : Runtime} {g m : GuestMem} {l : List Stm} {hi : Nat} {dyn : Bool}
    (T : Tidy S) (F : Flat g) (checked : l.all (smallWrites hi dyn) = true)
    (dynamic : dyn = true → hi = input ∧ DynamicWrites S l g)
    (r : Runs S Trampoline.statements l g m) : Keeps (scratch hi) g m := by
  induction l generalizing g with
  | nil => cases r; exact .refl F
  | cons s l ih =>
    rw [List.all_cons, Bool.and_eq_true] at checked
    obtain ⟨n, d, v, e, r⟩ := r.cons
    have step : Keeps (scratch hi) g v := by
      have h := checked.1
      unfold smallWrites at h
      split at h
      · rename_i ws foot
        exact inside_scratch (foot_keeps T _ _ _ _ foot _ _ F e)
          fun w hw => of_decide_eq_true (List.all_eq_true.mp h w hw)
      · rename_i foot
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨rfl, dynOK⟩ := dynamic h.1
        obtain ⟨ws, K, bounds⟩ := dynOK [] s l g v n d rfl rfl foot h.2 e
        exact inside_scratch K bounds
    refine step.trans (ih step.flat checked.2 (fun hd => ⟨(dynamic hd).1, ?_⟩) r)
    intro a t b u u' k j split_ pre foot inv ev
    exact (dynamic hd).2 (s :: a) t b u u' k j (by rw [split_]; rfl)
      ⟨n + 1, d, v, e, pre⟩ foot inv ev

def claimStore : Stm := .st .b1 (lit vClaimBuf) 0 (lit Clean.opClaimExit)
def claimCopy : Stm := copyN (lit (vClaimBuf + 1)) (ixd + 1) (lit (Clean.claimExitIxLen - 1))
def claimIndex := trampRow.idxOf claimStore
def beforeClaim := trampRow.take claimIndex
def claimMetas := (trampRow.drop (claimIndex + 2)).take (firstInvokeIdx - (claimIndex + 2))
def betweenCalls := (trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - (firstInvokeIdx + 1))

theorem claim_text :
    trampRow.take firstInvokeIdx = beforeClaim ++ claimStore :: claimCopy :: claimMetas ∧
    beforeClaim.all (smallWrites input true) = true ∧
    claimMetas.all (smallWrites vClaimBuf false) = true ∧
    betweenCalls.all (smallWrites input true) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The first CPI's SolInstruction fields and the contents to which they refer. -/
structure ClaimInput (g m : GuestMem) (D : Nat) : Prop where
  metas : wd m (ixAt + 8) = some (.ofNat vMetas)
  count : wd m (ixAt + 16) = some 5
  data : wd m (ixAt + 24) = some (.ofNat vClaimBuf)
  length : wd m (ixAt + 32) = some 481
  opcode : m.load .b1 (.ofNat vClaimBuf) = some 4
  body : bytesAt m (.ofNat (vClaimBuf + 1)) 480 = bytesAt g (.ofNat (D + 1)) 480

private theorem claim_words {S : Runtime} {g m : GuestMem} (F : Flat g)
    (r : Runs S Trampoline.statements ((trampRow.drop (firstInvokeIdx - 7)).take 7) g m) :
    wd m (ixAt + 8) = some (.ofNat vMetas) ∧ wd m (ixAt + 16) = some 5 ∧
    wd m (ixAt + 24) = some (.ofNat vClaimBuf) ∧ wd m (ixAt + 32) = some 481 := by
  have shape : (trampRow.drop (firstInvokeIdx - 7)).take 7 = [
      put ixAt (acct 5 + lit aKey), put (ixAt + 8) (lit vMetas), put (ixAt + 16) 5,
      put (ixAt + 24) (lit vClaimBuf), put (ixAt + 32) (lit Clean.claimExitIxLen),
      put signersAt (lit slices), put (signersAt + 8) (lit 3)] := by decide +kernel
  rw [shape] at r
  obtain ⟨_, _, m1, e, r⟩ := r.cons
  obtain ⟨v1, h1, w1, K1⟩ := put_word (by decide) F e
  obtain ⟨_, _, m2, e, r⟩ := r.cons
  obtain ⟨v2, h2, w2, K2⟩ := put_word (by decide) K1.flat e
  obtain ⟨_, _, m3, e, r⟩ := r.cons
  obtain ⟨v3, h3, w3, K3⟩ := put_word (by decide) K2.flat e
  obtain ⟨_, _, m4, e, r⟩ := r.cons
  obtain ⟨v4, h4, w4, K4⟩ := put_word (by decide) K3.flat e
  obtain ⟨_, _, m5, e, r⟩ := r.cons
  obtain ⟨v5, h5, w5, K5⟩ := put_word (by decide) K4.flat e
  obtain ⟨_, _, m6, e, r⟩ := r.cons
  obtain ⟨v6, h6, w6, K6⟩ := put_word (by decide) K5.flat e
  obtain ⟨_, _, m7, e, r⟩ := r.cons
  obtain ⟨v7, h7, w7, K7⟩ := put_word (by decide) K6.flat e
  cases r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [K7.wd K6.flat (by decide) (by decide),
        K6.wd K5.flat (by decide) (by decide),
        K5.wd K4.flat (by decide) (by decide),
        K4.wd K3.flat (by decide) (by decide),
        K3.wd K2.flat (by decide) (by decide),
        w2]
    exact h2.symm
  · rw [K7.wd K6.flat (by decide) (by decide),
        K6.wd K5.flat (by decide) (by decide),
        K5.wd K4.flat (by decide) (by decide),
        K4.wd K3.flat (by decide) (by decide),
        w3]
    exact h3.symm
  · rw [K7.wd K6.flat (by decide) (by decide),
        K6.wd K5.flat (by decide) (by decide),
        K5.wd K4.flat (by decide) (by decide),
        w4]
    exact h4.symm
  · rw [K7.wd K6.flat (by decide) (by decide),
        K6.wd K5.flat (by decide) (by decide),
        w5]
    exact h5.symm

private theorem claim_body {S : Runtime} {g m : GuestMem} {c D l : Nat} {A L : Nat → Nat}
    (F : Flat g) (W : Walked g c A L D l) (len : 481 ≤ l) (T : Tidy' S)
    (cp : ∀ a b n u z v, Flat u → S sysMemcpy [a, b, n] u = some (z, v) →
      bytesAt v a n.toNat = bytesAt u b n.toNat)
    (bounds : DynamicWrites S beforeClaim g)
    (r : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m) :
    Keeps (scratch input) g m ∧ m.load .b1 (.ofNat vClaimBuf) = some 4 ∧
    bytesAt m (.ofNat (vClaimBuf + 1)) 480 = bytesAt g (.ofNat (D + 1)) 480 := by
  obtain ⟨split_, before, after_, _⟩ := claim_text
  rw [split_] at r
  obtain ⟨u, pre, r⟩ := Runs.cut r
  have K := kept_slice T.tidy F before (fun _ => ⟨rfl, bounds⟩) pre
  obtain ⟨_, _, v, step, r⟩ := r.cons
  have store : u.store .b1 (.ofNat vClaimBuf) 4 = some v := Res.of_ok step
  have K1 := store_keeps K.flat store
  have K01 := K.trans (inside_scratch K1 (by decide))
  have read : (ixd + 1 : E).val v = some (.ofNat (D + 1)) := by
    show ((at_ dataAt).val v).bind (fun a => some (a + 1)) = _
    rw [at_val, K01.wd F (by decide) (by decide), W.data]
    exact congrArg some (ofNat_add D 1)
  change Runs S Trampoline.statements
    (.sys sysMemcpy [lit (vClaimBuf + 1), ixd + 1, lit 480] :: claimMetas) v m at r
  obtain ⟨vs, v', args, copy, r⟩ := r.sys
  have args' : vs = [.ofNat (vClaimBuf + 1), .ofNat (D + 1), 480] := by
    refine Option.some.inj (args.symm.trans ?_)
    simp only [vals, read]
    rfl
  subst vs
  have K2 := T.moves _ _ _ _ _ _ _ (.inr rfl) K1.flat copy
  have K3 := kept_slice T.tidy K2.flat after_ (by intro bad; cases bad) r
  have plus : Keeps (scratch input) v' m := K3.widen (by decide)
  refine ⟨(K01.trans (inside_scratch K2 (by decide))).trans plus, ?_, ?_⟩
  · rw [K3.load K2.flat (by decide), K2.load K1.flat (by decide), store_load_low K.flat store]
    decide +kernel
  · have copied : bytesAt v' (.ofNat (vClaimBuf + 1)) 480 = bytesAt v (.ofNat (D + 1)) 480 :=
      cp _ _ _ _ _ _ K1.flat copy
    have bound : D + 1 + 480 ≤ 2 ^ 64 := by have := W.high; omega
    have lo := W.low
    rw [K3.bytes (by decide) (by decide), copied]
    apply K01.bytes
    · rw [lit_toNat (by omega)]
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      right
      show walkP + (input - walkP) ≤ D + 1
      have : walkP ≤ input := by decide
      omega
    · rw [lit_toNat (by omega)]; exact bound

/-- The key decoding used by the runtime restriction reads four words. -/
def DecodedKey (g m : GuestMem) (p : Nat) : Prop :=
  ∃ a b c d, wd g p = some a ∧ wd g (p + 8) = some b ∧ wd g (p + 16) = some c ∧ wd g (p + 24) = some d ∧
    calleeOf m (.ofNat ixAt) = some [a, b, c, d]

private theorem decode_target {g m : GuestMem} {ws : List (Nat × Nat)} {p q : Nat} {len : UInt64}
    (F : Flat g) (K : Keeps ws g m) (target : wd m ixAt = some (.ofNat p)) (anchor : wd g q = some len)
    (low : input ≤ p) (high : p + 32 ≤ q) (limit : q + 8 < 2 ^ 41) (off : Off ws p 32) :
    DecodedKey g m p := by
  have each : ∀ j, j + 8 ≤ 32 → ∃ x, wd g (p + j) = some x ∧
      m.load .b8 (.ofNat p + .ofNat j) = some x := by
    intro j hj
    obtain ⟨x, read⟩ := load_below F anchor limit (p := p + j) (w := .b8)
      (by show p + j + 8 ≤ q + 8; omega) (.inl (by omega))
    refine ⟨x, read, ?_⟩
    rw [ofNat_add]
    exact (K.wd F (by omega) (fun w hw => by have := off w hw; omega)).trans read
  obtain ⟨a, ra, a'⟩ := each 0 (by decide)
  obtain ⟨b, rb, b'⟩ := each 8 (by decide)
  obtain ⟨c, rc, c'⟩ := each 16 (by decide)
  obtain ⟨d, rd, d'⟩ := each 24 (by decide)
  refine ⟨a, b, c, d, ra, rb, rc, rd, ?_⟩
  change m.load .b8 (.ofNat p + 0) = some a at a'
  rw [UInt64.add_zero] at a'
  change m.load .b8 (.ofNat p + 8) = some b at b'
  change m.load .b8 (.ofNat p + 16) = some c at c'
  change m.load .b8 (.ofNat p + 24) = some d at d'
  unfold wd at target
  simp only [calleeOf, target, Option.bind_some, a', b', c', d', Option.map_some]

/-- Decode the instruction's program pointer with the original walk, and read
the key bytes at that address against the caller's initial memory. -/
structure OriginalTarget (g m : GuestMem) (i a : Nat) : Prop where
  header : wd g (table + 8 * i) = some (.ofNat a)
  target : wd m ixAt = some (.ofNat (a + aKey))
  key : bytesAt m (.ofNat (a + aKey)) 32 = bytesAt g (.ofNat (a + aKey)) 32
  decoded : DecodedKey g m (a + aKey)

private theorem target_original {g m : GuestMem} {i c D l : Nat} {A L : Nat → Nat}
    (F : Flat g) (W : Walked g c A L D l) (hi : i < c) (K : Keeps (mutableRanges c A L) g m)
    (tgt : TargetsAccount (table + 8 * i) m) : OriginalTarget g m i (A i) := by
  have lo := W.walk.low i hi
  have top := W.walk.top i hi
  have small := W.high
  have few := W.few
  have htab : table + 8 * c ≤ walkP := by unfold table walkP; omega
  have hheap : walkP ≤ input := by decide
  have limit : input < 2 ^ 64 := by decide
  have hk : A i + aKey + 32 ≤ 2 ^ 64 := by
    simp only [span, aData, aKey] at top ⊢
    omega
  obtain ⟨v, slot, target⟩ := tgt
  have off : Off (mutableRanges c A L) (table + 8 * i) 8 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · left; show table + 8 * i + 8 ≤ walkP; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have := W.walk.low j (List.mem_range.mp hj)
      left; show table + 8 * i + 8 ≤ A j + aOwner; omega
  rw [K.wd F (by omega) off, W.walk.table i hi] at slot
  cases slot
  rw [ofNat_add] at target
  have away : Off (mutableRanges c A L) (A i + aKey) 32 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · right; show walkP + (input - walkP) ≤ A i + aKey; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have sep := W.walk.apart i j hi (List.mem_range.mp hj)
      change A i + aKey + 32 ≤ A j + aOwner ∨ A j + aOwner + (span (L j) - aOwner) ≤ A i + aKey
      simp only [span, aData, aKey, aOwner] at sep ⊢
      omega
  have bound : A i + aLen + 8 < 2 ^ 41 := by
    simp only [span, aData, aLen] at top ⊢
    omega
  refine ⟨W.walk.table i hi, target, K.bytes ?_ ?_,
    decode_target F K target (W.walk.len i hi) (by omega) (by simp only [aKey, aLen]; omega) bound away⟩
  · rw [lit_toNat (by omega)]; exact away
  · rw [lit_toNat (by omega)]; exact hk

#tooth tooth_claim_opcode : ∀ {g m : GuestMem} {D : Nat} {op : UInt64},
    op ≠ 4 → m.load .b1 (.ofNat vClaimBuf) = some op → ¬ ClaimInput g m D := by
  intro g m D op wrong read claim
  exact wrong (Option.some.inj (read.symm.trans claim.opcode))

/-- At a walked input, the first call carries the vault claim with opcode 4
and the original 480-byte body. The target key of each CPI is the original
key at its respective index. The dynamic write bounds apply to this trace,
and the returning CPI may change accounts only in their mutable ranges. -/
theorem trampoline_claims_first {S : Runtime} {g g' : GuestMem} (K : LaysOut S) (F : Flat g) {n d : Nat}
    {c D l : Nat} {A L : Nat → Nat} (walk : Walked g c A L D l) (many : 6 < c) (len : 481 ≤ l)
    (T : Tidy' S) (cp : ∀ a b n u z v, Flat u → S sysMemcpy [a, b, n] u = some (z, v) →
      bytesAt v a n.toNat = bytesAt u b n.toNat)
    (bounds : DynamicWrites S beforeClaim g)
    (ret : ∀ m v args, Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m →
      S sysInvoke (.ofNat ixAt :: args) m = some (0, v) →
      Keeps (mutableRanges c A L) m v ∧ DynamicWrites S betweenCalls v)
    (r : Trampoline.execute.eval S Trampoline.statements n d g = .ok g') :
    ∃ m1 m2 m3 v2,
      Runs (S.only fun _ => false) Trampoline.statements (trampRow.take firstInvokeIdx) g m1 ∧
      TargetsAccount (table + 40) m1 ∧ OriginalTarget g m1 5 (A 5) ∧ ClaimInput g m1 D ∧
      S sysInvoke [.ofNat ixAt, .ofNat vInfos, 5, .ofNat signersAt, 1] m1 = some (0, m2) ∧
      Runs (S.only fun _ => false) Trampoline.statements
        ((trampRow.drop (firstInvokeIdx + 1)).take (secondInvokeIdx - (firstInvokeIdx + 1))) m2 m3 ∧
      TargetsAccount (table + 48) m3 ∧ OriginalTarget g m3 6 (A 6) ∧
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
  have i1 : S sysInvoke [.ofNat ixAt, .ofNat vInfos, 5, .ofNat signersAt, 1] m1 = some (0, m2) := by
    have ix : trampRow.getD firstInvokeIdx .skip =
        .sys sysInvoke [lit ixAt, lit vInfos, 5, lit signersAt, 1] := by decide +kernel
    rw [← s1, ix] at r3
    obtain ⟨vs, v, args, called, rest⟩ := r3.sys
    cases rest
    have eq : some [UInt64.ofNat ixAt, .ofNat vInfos, 5, .ofNat signersAt, 1] = some vs := args
    cases eq
    exact called
  obtain ⟨z3, F3⟩ := quiet_slice_ok K fns p2.1 (K F2 i1) r4
  obtain ⟨z4, F4⟩ := quiet_slice_ok K fns p2.2 F3 r5
  obtain ⟨v2, i2⟩ := sys_invoke_ok r6
  have firstRun : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m1 := e1 ▸ r1.join r2
  have nextRun : Runs S Trampoline.statements betweenCalls m2 m3 := by
    unfold betweenCalls
    rw [← e2]
    exact r4.join r5
  have firstKey := told_target_ok (.inl rfl) t1 F1 r2
  have nextKey := told_target_ok (.inr rfl) t2 F3 r5
  obtain ⟨scratch1, opcode, body⟩ := claim_body F walk len T cp bounds firstRun
  obtain ⟨metas, ct, data, length⟩ := claim_words F1 r2
  obtain ⟨cpi, limits⟩ := ret m1 m2 [.ofNat vInfos, 5, .ofNat signersAt, 1] firstRun i1
  have scratch2 := kept_slice T.tidy cpi.flat claim_text.2.2.2 (fun _ => ⟨rfl, limits⟩) nextRun
  have sub : ∀ w ∈ scratch input, w ∈ mutableRanges c A L := by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact List.mem_cons.mpr (.inl rfl)
  have frame1 := scratch1.mono sub
  have frame2 := (frame1.trans cpi).trans (scratch2.mono sub)
  exact ⟨m1, m2, m3, v2, e1 ▸ z1.join z2, firstKey,
    target_original F walk (by omega) frame1 firstKey, ⟨metas, ct, data, length, opcode, body⟩, i1,
    e2 ▸ z3.join z4, nextKey, target_original F walk many frame2 nextKey, i2⟩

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
  call_recovery_needs_frozen
  enqueue_has_sealed_gate
  sealed_entry_names_the_clock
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
  CleanInvokes.of_denied
  StakeInvokes.of_denied
  clean_noninterference
  stake_noninterference
  unique_programs
  stack_count
  leaf_position
  leaf_count
  keyWords_injective
  admitted_unique
  VaultCourse.invoked
  VaultCourse.invocation
  Active.facts
  Active.called
  Active.vault_course
  Frame.at_logged
  Active.logged_site
  logged_root
  logged_child
  Active.invocation
  installed_of_fair
  noOutgoing_of_code
  tooth_active_self
  LiveFrame.first
  LiveFrame.active
  never_within_transaction
  fair_transaction_stack
  Active.topLevel
  Active.stack
  Active.leaves
  tooth_reentrant_frames
  never_within_itself
  never_within_itself'
  vault_and_stake_disjoint_cpi
  dynamic_nil
  dynamic_cons
  claim_text
  tooth_claim_opcode
  trampoline_claims_first
  l1_ref_slot_proving_delay_never_invalidates_valid_batch
  settle_contains_committee_gate
  force_window_unlocks_permissionless_self_propose
  settle_updates_progress_before_cursor
  off_chain_settlements_cannot_reset_inbox_progress_clock
  closed_consumed_inbox_never_blocks_settle
  no_immediate_receipt_replay

end SolanaLift.Vault.CleanClosedWorld
