-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Builtin
import SolanaLift.Ran.Defs
import SolanaLift.Ran.Halves
import Svm.Proof.SyscallTrace

/-!
# The runs of one program in a transaction

`Log` says which runs of the program `I` there were while the specification's executor carried out an instruction, with everything that it invoked, in order: it follows the executor. An instruction of `I` is one run, with all that it
invokes; an instruction of another program has the runs that are in what it invokes; one of the runtime's own programs has none.

`told`: between two of those runs, before the first and after the last the accounts change only as `Others` and `Quiet` say (`Story`).
-/

namespace SolanaLift.Ran
open Svm hiding exec
open SolanaLift.Layout
open SolanaLift.Cpi (exec)

set_option autoImplicit false

/-! ## A syscall -/

/-- The form of the arguments, if the call is an invocation. -/
def formOf (f : FeatureSet) (key : U32) : Option Sys.CpiAbi :=
  match syscallByKey f false (UInt32.ofNat key.toNat) with
  | some "sol_invoke_signed_c" => some .c
  | some "sol_invoke_signed_rust" => some .rust
  | _ => none

/-- The call `key` at `s` invokes `callee`. -/
def CallsAt (m : MemCfg) (abi : Sys.CpiAbi) (s : VmState) (e : InvokeCtx) (callee : InstrInfo) (U : TxnCtx) (u : Nat) : Prop :=
  Calls abi (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat { vm := s, ctx := e, memCfg := m } callee U u

/-- **The runs of `I` in a run of another program**, from the state `s` on: `A` says which there are in an instruction that is invoked. -/
inductive LogRun {α : Type} (A : TxnCtx → InstrInfo → Nat → List α → Prop) (p : Program) (h : SyscallHandler InvokeCtx) (f : FeatureSet) : VmState → InvokeCtx → List α → Prop
  | exit {s s' : VmState} {e : InvokeCtx} (st : step p s = .exit s') : LogRun A p h f s e []
  | next {s s' : VmState} {e : InvokeCtx} {l : List α} (st : step p s = .next s') (rest : LogRun A p h f s' e l) : LogRun A p h f s e l
  | plain {s s' s'' : VmState} {e e' : InvokeCtx} {key : U32} {l : List α} (st : step p s = .syscall key s') (no : formOf f key = none) (back : h key s' e = ⟨.ok (), s'', e'⟩)
      (rest : LogRun A p h f { s'' with cu := min s''.cu s'.cu } e' l) : LogRun A p h f s e l
  | call {s s' s'' : VmState} {e e' : InvokeCtx} {key : U32} {abi : Sys.CpiAbi} {callee : InstrInfo} {U : TxnCtx} {u : Nat} {l₁ l₂ : List α} (st : step p s = .syscall key s') (form : formOf f key = some abi)
      (asks : CallsAt p.memCfg abi s' e callee U u) (below : A U callee u l₁) (back : h key s' e = ⟨.ok (), s'', e'⟩) (rest : LogRun A p h f { s'' with cu := min s''.cu s'.cu } e' l₂) : LogRun A p h f s e (l₁ ++ l₂)

/-- What the syscalls see at first, for either serialization. -/
def firstCtx (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (d : Bool) (sr : Serialized) : InvokeCtx :=
  { features := env.features, txn := t, instr, isDeprecated := d, sysvars := env.sysvars, epochStakes := env.epochStakes, accMetas := sr.metas, regions := sr.regions }

/-- What the run leaves: `Svm.bpfExecute`. -/
def Course.done (c : Course) : InstrOutcome := bpfExecute (executeInstrN c.n c.env) c.env c.table c.instr c.cu c.rp false

/-- The course is of an instruction as it was laid out, and of a program as it was loaded. -/
structure Course.Set (c : Course) : Prop where
  laid : serializeParameters (.ofFeatures c.env.features) c.table c.instr false = .ok c.sr
  program : c.rp.program = c.rp.loaded.toProgram c.env.features

/-- **The runs of the program `I`** while `Svm.executeInstrN n env U instr cu` goes on, first to last. An instruction of one of the runtime's own programs makes none, and it leaves each account at one of the addresses `Ours` that was the
System program's the System program's: who gives such an account an owner has signed for the address, or found a seed whose hash is that address. -/
def Log (I : Pubkey) (Ours : Pubkey → Prop) (env : ExecEnv) : Nat → TxnCtx → InstrInfo → Nat → List Course → Prop
  | 0, _, _, _, _ => False
  | n + 1, U, instr, cu, l => ∃ V, U.push instr = .ok V ∧
      ((Builtin V instr ∧ V.programKey? instr ≠ some I ∧ Quiet Ours V (dispatch (executeInstrN n env) env V instr cu).txn ∧ l = []) ∨
        ∃ rp d sr, env.bpfTarget? V instr = some (rp, d) ∧ serializeParameters (.ofFeatures env.features) { V with returnData := {} } instr d = .ok sr ∧
          ((V.programKey? instr = some I ∧ d = false ∧ l = [⟨env, n, { V with returnData := {} }, instr, cu, rp, sr⟩]) ∨
            (V.programKey? instr ≠ some I ∧
              LogRun (Log I Ours env n) rp.program (syscallHandler env.features rp.program.memCfg (executeInstrN n env)) env.features (startVm env { V with returnData := {} } instr (cu - heapCost env.heapSize) rp sr)
                (firstCtx env { V with returnData := {} } instr d sr) l)))

/-! ## What is between them -/

/-- **From the table `T` to the last one**, by runs of `I` with what `Others` and `Quiet` allow between them. -/
inductive Story (I : Pubkey) (Ours : Pubkey → Prop) (T : TxnCtx) : List Course → TxnCtx → Prop
  | still : Story I Ours T [] T
  | others {l : List Course} {t t' : TxnCtx} (h : Story I Ours T l t) (o : Others I t t') (q : Quiet Ours t t') : Story I Ours T l t'
  | ran {l : List Course} {t : TxnCtx} (h : Story I Ours T l t) (c : Course) (ha : c.table.accounts = t.accounts) (hk : c.table.keys = t.keys) (own : c.table.programKey? c.instr = some I) (set : c.Set) (ok : c.done.result = .ok ()) :
      Story I Ours T (l ++ [c]) c.done.txn

theorem Story.trans {I : Pubkey} {Ours : Pubkey → Prop} {T t u : TxnCtx} {l l' : List Course} (h : Story I Ours T l t) (k : Story I Ours t l' u) : Story I Ours T (l ++ l') u := by
  induction k with
  | still => rw [List.append_nil]; exact h
  | others _ o q ih => exact .others ih o q
  | ran _ c ha hk own set ok ih => rw [← List.append_assoc]; exact .ran ih c ha hk own set ok

/-! ## The executor -/

section
variable {I : Pubkey} {Ours : Pubkey → Prop} {K : Array Pubkey} {env : ExecEnv}

/-- A call that is no invocation does not ask the executor. -/
theorem plain_free {f : FeatureSet} {m : MemCfg} {key : U32} (no : formOf f key = none) (v v' : Invoker) : syscallHandler f m v key = syscallHandler f m v' key := by
  funext s e
  unfold syscallHandler
  unfold formOf at no
  cases hn : syscallByKey f false (UInt32.ofNat key.toNat) with
  | none => rfl
  | some n =>
    rw [hn] at no
    dsimp only
    have : Sys.byName? v n = Sys.byName? v' n := by
      have n1 : n ≠ "sol_invoke_signed_c" := fun c => by subst c; cases no
      have n2 : n ≠ "sol_invoke_signed_rust" := fun c => by subst c; cases no
      have n1' : ("sol_invoke_signed_c" == n) = false := by simp [Ne.symm n1]
      have n2' : ("sol_invoke_signed_rust" == n) = false := by simp [Ne.symm n2]
      simp only [Sys.byName?, Sys.table, List.find?_cons, n1', n2', List.find?_nil]
    rw [this]

/-- One that is runs `invokeSigned`. -/
theorem form_runs {f : FeatureSet} {m : MemCfg} {key : U32} {abi : Sys.CpiAbi} (h : formOf f key = some abi) (v : Invoker) (s : VmState) (e : InvokeCtx) {s' : VmState} {e' : InvokeCtx} (ok : syscallHandler f m v key s e = ⟨.ok (), s', e'⟩) :
    ∃ c, exec (Sys.invokeSigned abi v (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg := m } = (.ok (), { vm := s', ctx := e', memCfg := c }) := by
  unfold syscallHandler at ok
  unfold formOf at h
  have go : ∀ sc : Syscall, (let (res, st) := Sys.invoke sc { vm := s, ctx := e, memCfg := m }; (⟨res.mapError fun q : Halt SyscallErr => q.map .syscallError, st.vm, st.ctx⟩ : Outcome InvokeCtx)) = ⟨.ok (), s', e'⟩ →
      ∃ c, exec (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg := m } = (.ok (), { vm := s', ctx := e', memCfg := c }) := fun sc h => by
    change (let (res, st) := exec (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg := m }; (⟨res.mapError fun q : Halt SyscallErr => q.map .syscallError, st.vm, st.ctx⟩ : Outcome InvokeCtx)) = _ at h
    rcases hx : exec (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg := m } with ⟨r, ⟨x, y, z⟩⟩
    rw [hx] at h
    cases r with
    | error q => cases h
    | ok u => cases h; exact ⟨z, rfl⟩
  cases hn : syscallByKey f false (UInt32.ofNat key.toNat) with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn] at h ok
    dsimp only at h ok
    split at h
    · cases h; rename_i e1; cases e1; exact go _ ok
    · cases h; rename_i e1; cases e1; exact go _ ok
    · cases h

theorem running_same {t u : TxnCtx} (hk : u.keys = t.keys) (hs : u.stack = t.stack) : u.running = t.running := running_frame hk hs

/-- What a program that is neither `I` nor the System program keeps, with the table's System program the runtime's own. -/
def Holds_ (I : Pubkey) (Ours : Pubkey → Prop) (K : Array Pubkey) (T t : TxnCtx) : Prop := Stays I T t ∧ Quiet Ours T t ∧ PinnedSystem K t

theorem holds_inv (nx : ByteArray) (hnat : Pubkey.nativeLoader ∉ K) (apart : ¬ Ours Pubkey.sysvarInstructions) {T : TxnCtx} (no : T.running ≠ some I) (ns : T.running ≠ some Pubkey.systemProgram) : CtxInv (SystemWrite nx) (Holds_ I Ours K T) where
  store t idx a h s k := ⟨(stays_inv (SystemWrite nx) no).store t idx a h (fun _ => s ⟨K, fun _ x => x.2.2⟩) k.1, k.2.1.trans k.1.others.keys k.1.others.size (quiet_store apart (by rw [k.1.running]; exact ns) h),
    (PinnedSystem.inv (W := SystemWrite nx) hnat).store t idx a h (fun _ => s ⟨K, fun _ x => x.2.2⟩) k.2.2⟩
  frame t t' ha hk hs k := ⟨(stays_inv (SystemWrite nx) no).frame t t' ha hk hs k.1, k.2.1.frame ha, (PinnedSystem.inv (W := SystemWrite nx) hnat).frame t t' ha hk k.2.2⟩

theorem holds_running {T : TxnCtx} {instr : InstrInfo} (top : T.stack.head?.map (·.instr) = some instr) (ns : T.running ≠ some Pubkey.systemProgram) : Running (Holds_ I Ours K T) instr :=
  ⟨fun t k => stays_top (I := I) top t k.1, fun _ t k => by rw [k.1.running]; exact ns⟩

/-- **A run of another program.** `ih` is what is so of the instructions that it invokes. -/
theorem run_told (hnat : Pubkey.nativeLoader ∉ K) (apart : ¬ Ours Pubkey.sysvarInstructions) {n : Nat}
    (ih : ∀ U instr cu l, PinnedSystem K U → Log I Ours env n U instr cu l → (executeInstrN n env U instr cu).result = .ok () → Story I Ours U l (executeInstrN n env U instr cu).txn) {p : Program} {S : List InstrFrame} {instr : InstrInfo}
    (hS : S.head?.map (·.instr) = some instr) {k : Pubkey} (hk : K[instr.programIdx]? = some k) (nI : k ≠ I) (nS : k ≠ Pubkey.systemProgram) {s : VmState} {e : InvokeCtx} {l : List Course}
    (h : LogRun (Log I Ours env n) p (syscallHandler env.features p.memCfg (executeInstrN n env)) env.features s e l) : ∀ {s' : VmState} {e' : InvokeCtx}, PinnedSystem K e.txn → e.txn.stack = S → e.instr = instr →
      run p (syscallHandler env.features p.memCfg (executeInstrN n env)) s e = ⟨.ok (), s', e'⟩ → Story I Ours e.txn l e'.txn ∧ PinnedSystem K e'.txn ∧ e'.txn.stack = S := by
  have runs_ : ∀ {t : TxnCtx}, PinnedSystem K t → t.stack = S → t.running = some k := fun {t} pt st => by
    rw [TxnCtx.running_of_top (instr := instr) (by rw [st]; exact hS)]
    unfold TxnCtx.programKey?; rw [pt.keys]; exact hk
  -- What the program does to the table by itself.
  have inv : ∀ {t : TxnCtx} {nx : ByteArray}, PinnedSystem K t → t.stack = S → CtxInv (SystemWrite nx) (Holds_ I Ours K t) ∧ Running (Holds_ I Ours K t) instr := fun pt st => by
    have r := runs_ pt st
    have a : _ ≠ some Pubkey.systemProgram := fun c => nS (Option.some.inj (r.symm.trans c))
    exact ⟨holds_inv _ hnat apart (fun c => nI (Option.some.inj (r.symm.trans c))) a, holds_running (by rw [st]; exact hS) a⟩
  induction h with
  | exit st =>
    intro s' e' pt hs hi r
    rw [run_exit st] at r; cases r
    exact ⟨.still, pt, hs⟩
  | next st _ ih' =>
    intro s' e' pt hs hi r
    rw [run_next st] at r
    exact ih' pt hs hi r
  | @plain s s₁ s₂ e e₁ key l st no back _ ih' =>
    intro s' e' pt hs hi r
    rw [run_syscall st, back] at r
    dsimp only at r
    obtain ⟨iv, rn⟩ := inv (nx := ByteArray.empty) pt hs
    have keep := syscallHandler_keeps (r := e.regions) iv (hi ▸ rn) (invoke := fun t _ c => ⟨t, c, .fail .callDepth⟩) (fun _ _ _ k => k) env.features p.memCfg key s₁ e ⟨⟨.refl I _, .refl _ _, pt⟩, rfl, rfl⟩
    rw [plain_free no _ (executeInstrN n env), back] at keep
    obtain ⟨⟨k1, k2, k3⟩, -, k5⟩ := keep
    obtain ⟨a, b, c⟩ := ih' k3 (k1.stack.trans hs) (k5.trans hi) r
    exact ⟨(Story.others .still k1.others k2).trans a, b, c⟩
  | @call s s₁ s₂ e e₁ key abi callee U u l₁ l₂ st form asks below back _ ih' =>
    intro s' e' pt hs hi r
    rw [run_syscall st, back] at r
    dsimp only at r
    obtain ⟨c, x⟩ := form_runs form _ _ _ back
    obtain ⟨callee', U', u', asks', ok, first, last, ins, -⟩ := halves x
    -- The call asks for one thing.
    obtain ⟨rfl, rfl, rfl⟩ : callee' = callee ∧ U' = U ∧ u' = u := calls_one asks' asks
    obtain ⟨iv, rn⟩ := inv (nx := ByteArray.empty) pt hs
    obtain ⟨f1, f2, f3⟩ := first iv (hi ▸ rn) ⟨.refl I _, .refl _ _, pt⟩
    have told := ih U' callee' u' l₁ f3 below ok
    -- The instruction that was invoked leaves the stack and the keys.
    have G := (PinnedSystem.inv (W := SystemWrite (System.durableNonce env.lastBlockhash.1)) hnat)
    obtain ⟨g1, g2⟩ := executeInstrN_keeps env G n U'.stack U' callee' u' ⟨f3, rfl⟩
    have hs' := g2.trans (f1.stack.trans hs)
    obtain ⟨iv', rn'⟩ := inv (nx := ByteArray.empty) g1 hs'
    obtain ⟨m1, m2, m3⟩ := last iv' (hi ▸ rn') ⟨.refl I _, .refl _ _, g1⟩
    obtain ⟨a, b, c⟩ := ih' m3 (m1.stack.trans hs') (ins.trans hi) r
    exact ⟨((Story.others .still f1.others f2).trans told).trans ((Story.others .still m1.others m2).trans a), b, c⟩
end
end SolanaLift.Ran
