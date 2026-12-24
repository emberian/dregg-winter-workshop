-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Proof.Exec.Executor
import SolanaLift.Ran.Others

/-!
# What the runtime's own programs do to a program's accounts

The System program, the vote program, the verifier of ElGamal proofs, the loaders and the checks of signatures are the runtime's. None of them invokes anything but the System program, which the loader does. So the rules of `Others` hold for
an instruction of any of them (`builtin_others`).
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Layout

set_option autoImplicit false

/-- The table `t` comes from `T` while neither `I` runs nor anything else is on top of the stack. -/
structure Stays (I : Pubkey) (T t : TxnCtx) : Prop where
  others : Others I T t
  stack : t.stack = T.stack

theorem Stays.running {I : Pubkey} {T t : TxnCtx} (h : Stays I T t) : t.running = T.running := running_frame h.others.keys h.stack

theorem Stays.refl (I : Pubkey) (T : TxnCtx) : Stays I T T := ⟨.refl I T, rfl⟩
theorem Stays.trans {I : Pubkey} {T t u : TxnCtx} (h : Stays I T t) (k : Stays I t u) : Stays I T u := ⟨h.others.trans k.others, k.stack.trans h.stack⟩

theorem stays_inv (W : StoreRule) {I : Pubkey} {T : TxnCtx} (no : T.running ≠ some I) : CtxInv W (Stays I T) where
  store t idx a h _ k := ⟨k.others.trans (others_store (by rw [k.running]; exact no) h), k.stack⟩
  frame t t' ha hk hs k := ⟨k.others.frame ha hk, hs.trans k.stack⟩

theorem stays_top {I : Pubkey} {T : TxnCtx} {instr : InstrInfo} (h : T.stack.head?.map (·.instr) = some instr) : InstrOnTop (Stays I T) instr := fun t k => by rw [k.stack]; exact h

/-- An instruction that is one of the runtime's own programs'. -/
def Builtin (V : TxnCtx) (instr : InstrInfo) : Prop :=
  ∃ key prog, V.programKey? instr = some key ∧ V.accounts[instr.programIdx]? = some prog ∧ (precompiles.contains key = true ∨ prog.owner = Pubkey.nativeLoader)

/-- An invoker that goes on for the System program alone. -/
def onlySystem (invoke : Invoker) : Invoker := fun t instr cu => if t.programKey? instr = some Pubkey.systemProgram then invoke t instr cu else ⟨t, cu, .fail .unsupportedProgramId⟩

theorem prepared_program {t : TxnCtx} {caller callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray} (h : prepareInstruction t caller ci signers = .ok callee) : t.programKey? callee = some ci.programId := by
  unfold prepareInstruction at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · rename_i i hi
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          obtain ⟨b, e, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
          show t.keys[i]? = _
          rw [Array.getElem?_eq_getElem b, of_decide_eq_true e]
    · cases h

/-- The loader invokes the System program, and nothing else. -/
theorem loader_system (instr : InstrInfo) (env : LoaderV3.Env) (data : ByteArray) (metas : Array CpiMeta) (signers : Array ByteArray) :
    LoaderV3.invokeSystem instr { env with invoke := onlySystem env.invoke } data metas signers = LoaderV3.invokeSystem instr env data metas signers := by
  unfold LoaderV3.invokeSystem
  refine congrArg _ (funext fun s => ?_)
  dsimp only
  cases h : prepareInstruction s.txn instr { programId := Pubkey.systemProgram, metas, data } signers with
  | error e => rfl
  | ok callee =>
    have p := prepared_program h
    have e : onlySystem env.invoke { s.txn with trace := s.txn.trace.push { instr := callee, stackHeight := s.txn.stackHeight + 1 } } callee s.cu =
        env.invoke { s.txn with trace := s.txn.trace.push { instr := callee, stackHeight := s.txn.stackHeight + 1 } } callee s.cu := if_pos p
    dsimp only
    rw [e]

section
variable (env : LoaderV3.Env) (v : Invoker)
theorem rent_same : LoaderV3.rentOf { env with invoke := v } = LoaderV3.rentOf env := rfl
theorem slot_same : LoaderV3.clockSlot { env with invoke := v } = LoaderV3.clockSlot env := rfl
theorem elf_same (elf : ByteArray) (b : Bool) : LoaderV3.deployProgram { env with invoke := v } elf b = LoaderV3.deployProgram env elf b := rfl
theorem exec_same (instr : InstrInfo) (i : Nat) : LoaderV3.setExecutable instr { env with invoke := v } i = LoaderV3.setExecutable instr env i := rfl
end

theorem deploy_same (instr : InstrInfo) (env : LoaderV3.Env) (loader : Pubkey) (n : Nat) :
    LoaderV3.deployWithMaxDataLen instr { env with invoke := onlySystem env.invoke } loader n = LoaderV3.deployWithMaxDataLen instr env loader n := by
  unfold LoaderV3.deployWithMaxDataLen
  simp only [loader_system, rent_same, slot_same, elf_same, exec_same]

theorem extend_same (instr : InstrInfo) (env : LoaderV3.Env) (loader : Pubkey) (n : Nat) :
    LoaderV3.extendProgram instr { env with invoke := onlySystem env.invoke } loader n = LoaderV3.extendProgram instr env loader n := by
  unfold LoaderV3.extendProgram
  simp only [loader_system, rent_same, slot_same, elf_same]

theorem loader_same (instr : InstrInfo) (env : LoaderV3.Env) : LoaderV3.process instr { env with invoke := onlySystem env.invoke } = LoaderV3.process instr env := by
  unfold LoaderV3.process
  simp only [deploy_same, extend_same]
  rfl

/-! ## The stack -/

theorem mark_size (t : TxnCtx) (n : Nat) : (t.markCurrentInstr n).accounts.size = t.accounts.size := by
  unfold TxnCtx.markCurrentInstr
  repeat' split
  all_goals simp [TxnCtx.setAccount]

theorem mark_keys (t : TxnCtx) (n : Nat) : (t.markCurrentInstr n).keys = t.keys := by
  have := congrArg TxnCtx.keys (TxnCtx.markCurrentInstr_context t n); exact this
theorem mark_stack (t : TxnCtx) (n : Nat) : (t.markCurrentInstr n).stack = t.stack := by
  have := congrArg TxnCtx.stack (TxnCtx.markCurrentInstr_context t n); exact this

theorem others_mark (I : Pubkey) (t : TxnCtx) (n : Nat) : Others I t (t.markCurrentInstr n) :=
  ⟨mark_keys t n, mark_size t n, fun i a a' h h' ne => by rw [TxnCtx.markCurrentInstr_other t n i ne, h] at h'; cases h'; exact .refl I a⟩

theorem quiet_mark {Ours : Pubkey → Prop} (apart : ¬ Ours Pubkey.sysvarInstructions) (t : TxnCtx) (n : Nat) : Quiet Ours t (t.markCurrentInstr n) := fun i k a a' hk ho h h' e => by
  rw [TxnCtx.markCurrentInstr_other t n i (by rw [hk]; intro c; cases c; exact apart ho), h] at h'; cases h'; exact e

/-- An instruction that is pushed changes no account but that of the instructions. -/
theorem push_others {I : Pubkey} {U V : TxnCtx} {instr : InstrInfo} (h : U.push instr = .ok V) : Others I U V ∧ (∃ f : InstrFrame, f.instr = instr ∧ V.stack = f :: U.stack) ∧ (∀ {Ours : Pubkey → Prop}, ¬ Ours Pubkey.sysvarInstructions → Quiet Ours U V) := by
  have e : V = (pushed U instr).markCurrentInstr U.currentIdx := TxnCtx.push_ok h
  subst e
  exact ⟨(Others.of_eq (T := U) (t := pushed U instr) rfl rfl).trans (others_mark I _ _), ⟨⟨instr, U.instrLamports instr⟩, rfl, mark_stack _ _⟩, fun ap => quiet_mark ap (pushed U instr) _⟩

/-- And one that is popped none. -/
theorem pop_same (t : TxnCtx) : t.pop.1 = { t with stack := t.stack.tail } := by
  obtain ⟨_, _, _, _, st, _, _, _⟩ := t
  cases st <;> rfl

/-! ## The programs -/

/-- The System program's own instruction asks nobody. -/
theorem system_free {t : TxnCtx} {instr : InstrInfo} {prog : Account} (hk : t.programKey? instr = some Pubkey.systemProgram) (hp : t.accounts[instr.programIdx]? = some prog) (nat : prog.owner = Pubkey.nativeLoader)
    (v v' : Invoker) (env : ExecEnv) (cu : Nat) : dispatch v env t instr cu = dispatch v' env t instr cu := by
  have pc : precompiles.contains Pubkey.systemProgram = false := by decide
  have ld : bpfLoaders.contains Pubkey.systemProgram = false := bpfLoaders_not_system
  simp only [dispatch, hk, hp, nat, pc, ld, Bool.false_eq_true, ite_true, ite_false]

/-- What a builtin does it does with an invoker for the System program alone. -/
theorem builtin_same {V : TxnCtx} {instr : InstrInfo} (h : Builtin V instr) (v : Invoker) (env : ExecEnv) (cu : Nat) : dispatch v env V instr cu = dispatch (onlySystem v) env V instr cu := by
  obtain ⟨key, prog, hk, hp, h⟩ := h
  have hk' : ({ V with returnData := ({} : ReturnData) } : TxnCtx).programKey? instr = some key := hk
  cases pc : precompiles.contains key with
  | true => simp only [dispatch, hk, hp, pc, ite_true]
  | false =>
    have nat := h.resolve_left (by rw [pc]; exact Bool.false_ne_true)
    have e : bpfLoaderExecute v env { V with returnData := {} } instr cu = bpfLoaderExecute (onlySystem v) env { V with returnData := {} } instr cu := by
      have s := loader_same instr { features := env.features, slot := env.slot, sysvars := env.sysvars, invoke := v }
      dsimp only at s
      unfold bpfLoaderExecute
      simp only [Id.run, hk', hp, nat, ite_true, s]
    simp only [dispatch, hk, hp, pc, nat, Bool.false_eq_true, ite_true, ite_false, e]

/-- `Stays`, with the table's System program the runtime's own. -/
theorem firm_inv (nx : ByteArray) {I : Pubkey} {T : TxnCtx} {K : Array Pubkey} (hnat : Pubkey.nativeLoader ∉ K) (no : T.running ≠ some I) : CtxInv (SystemWrite nx) fun t => Stays I T t ∧ PinnedSystem K t where
  store t idx a h s k := ⟨(stays_inv (SystemWrite nx) no).store t idx a h (fun _ => s ⟨K, fun _ x => x.2⟩) k.1, (PinnedSystem.inv (W := SystemWrite nx) hnat).store t idx a h (fun _ => s ⟨K, fun _ x => x.2⟩) k.2⟩
  frame t t' ha hk hs k := ⟨(stays_inv (SystemWrite nx) no).frame t t' ha hk hs k.1, (PinnedSystem.inv (W := SystemWrite nx) hnat).frame t t' ha hk k.2⟩

/-- **An instruction of one of the runtime's own programs** leaves the accounts of `I` as `Others` says. -/
theorem builtin_others {I : Pubkey} {K : Array Pubkey} (hnat : Pubkey.nativeLoader ∉ K) (own : I ≠ Pubkey.systemProgram) {V : TxnCtx} {instr : InstrInfo} (pin : PinnedSystem K V) (top : V.stack.head?.map (·.instr) = some instr)
    (no : V.programKey? instr ≠ some I) (h : Builtin V instr) (n : Nat) (env : ExecEnv) (cu : Nat) : Stays I V (dispatch (executeInstrN n env) env V instr cu).txn := by
  rw [builtin_same h]
  have run : V.running ≠ some I := by rw [TxnCtx.running_of_top top]; exact no
  refine (dispatch_keeps (firm_inv _ hnat run) (invoke := onlySystem (executeInstrN n env)) ?_ env rfl V instr (fun t k => stays_top top t k.1) cu ⟨.refl I V, pin⟩).1
  intro t callee u ⟨st, pt⟩
  unfold onlySystem
  split
  · rename_i hs
    cases n with
    | zero => unfold executeInstrN; split <;> exact ⟨st, pt⟩
    | succ n =>
      unfold executeInstrN
      split
      · exact ⟨st, pt⟩
      · rename_i t1 hpush
        obtain ⟨o1, ⟨f, fe, s1⟩, -⟩ := push_others (I := I) hpush
        have pt1 : PinnedSystem K t1 := by
          have G := PinnedSystem.inv (W := SystemWrite ByteArray.empty) hnat
          have e : t1 = (pushed t callee).markCurrentInstr t.currentIdx := TxnCtx.push_ok hpush
          rw [e]
          exact (TxnCtx.markCurrentInstr_keep (G.framed (pushed t callee).stack) (t := pushed t callee) _ ⟨G.frame t _ rfl rfl pt, rfl⟩).1
        have hs1 : t1.programKey? callee = some Pubkey.systemProgram := by unfold TxnCtx.programKey? at hs ⊢; rw [o1.keys]; exact hs
        have top1 : t1.stack.head?.map (·.instr) = some callee := by rw [s1]; exact congrArg some fe
        have there : ∃ prog, t1.accounts[callee.programIdx]? = some prog ∨ t1.accounts[callee.programIdx]? = none := by
          cases t1.accounts[callee.programIdx]? with
          | none => exact ⟨default, .inr rfl⟩
          | some p => exact ⟨p, .inl rfl⟩
        have k2 : Stays I t1 (dispatch (executeInstrN n env) env t1 callee u).txn ∧ PinnedSystem K (dispatch (executeInstrN n env) env t1 callee u).txn := by
          obtain ⟨prog, hp | hp⟩ := there
          · rw [system_free hs1 hp (pt1.native _ _ hs1 hp) _ (fun t _ c => ⟨t, c, .fail .callDepth⟩)]
            exact dispatch_keeps (firm_inv _ hnat (by rw [TxnCtx.running_of_top top1, hs1]; intro c; cases c; exact own rfl)) (fun _ _ _ k => k) env rfl t1 callee (fun t k => stays_top top1 t k.1) u ⟨.refl I t1, pt1⟩
          · have : dispatch (executeInstrN n env) env t1 callee u = { txn := t1, cu := u, result := .fail .unsupportedProgramId } := by unfold dispatch; rw [hs1, hp]
            rw [this]; exact ⟨.refl I t1, pt1⟩
        have done : Stays I V (dispatch (executeInstrN n env) env t1 callee u).txn.pop.1 ∧ PinnedSystem K (dispatch (executeInstrN n env) env t1 callee u).txn.pop.1 := by
          rw [pop_same]
          refine ⟨⟨((st.others.trans o1).trans k2.1.others).frame rfl rfl, ?_⟩, ⟨k2.2.keys, k2.2.native⟩⟩
          show List.tail _ = _
          rw [k2.1.stack, s1]; exact st.stack
        simp only []
        split <;> exact done
  · exact ⟨st, pt⟩

#assert_std_axioms builtin_others
end SolanaLift.Ran
