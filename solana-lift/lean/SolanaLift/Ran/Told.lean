-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Log

/-!
# A transaction as a story of one program's runs

`instruction_told`: what `Svm.executeInstrN` leaves of the table, when it goes through, is a `Story` with the runs that `Log` names. `told_all`: and so are all instructions of a transaction (`Svm.runInstructions`).
-/

namespace SolanaLift.Ran
open Svm hiding exec
open SolanaLift.Layout

set_option autoImplicit false

/-- A program that comes back with success: how its machine ended, and that the table is what the end of the machine and the bytes it left make of it. -/
theorem bpf_back {v : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {rp : ReadyProgram} {d : Bool} {sr : Serialized} (hs : serializeParameters (.ofFeatures env.features) t instr d = .ok sr)
    (ok : (bpfExecute v env t instr cu rp d).result = .ok ()) :
    ∃ s' e', run rp.program (syscallHandler env.features rp.program.memCfg v) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (firstCtx env t instr d sr) = ⟨.ok (), s', e'⟩ ∧ (s'.getReg 0).toNat = 0 ∧
      heapCost env.heapSize ≤ cu ∧ env.heapSize ≤ heapMax ∧
      deserializeParameters (.ofFeatures env.features) (pullAccounts sr.regions instr e'.txn s'.mem) instr d sr.preLens (sr.bufferAfter s'.mem.input) = (.ok (), (bpfExecute v env t instr cu rp d).txn) ∧ (bpfExecute v env t instr cu rp d).cu = s'.cu := by
  unfold bpfExecute at ok ⊢
  simp only [Id.run, hs, bind, pure] at ok ⊢
  by_cases h1 : heapCost env.heapSize > cu
  · simp only [h1, ite_true] at ok; cases ok
  by_cases h2 : env.heapSize > heapMax
  · simp only [h1, h2, ite_true, ite_false] at ok; cases ok
  simp only [h1, h2, ite_false] at ok ⊢
  rcases hr : run rp.program (syscallHandler env.features rp.program.memCfg v) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (firstCtx env t instr d sr) with ⟨st, s', e'⟩
  have hr' := hr
  unfold startVm firstCtx at hr'
  rw [hr'] at ok ⊢
  cases st with
  | error q =>
    exfalso
    cases q with
    | gap g => cases ok
    | failed f =>
      dsimp only at ok
      repeat' split at ok
      all_goals cases ok
  | ok u =>
    dsimp only at ok ⊢
    refine ⟨s', e', rfl, ?_⟩
    unfold bpfReturn at ok ⊢
    simp only [Id.run, pure] at ok ⊢
    by_cases z : (s'.getReg 0).toNat = 0
    · simp only [z, ne_eq, not_true, ite_false] at ok ⊢
      refine ⟨trivial, by omega, by omega, ?_, trivial⟩
      rcases hd : deserializeParameters (.ofFeatures env.features) (pullAccounts sr.regions instr e'.txn s'.mem) instr d sr.preLens (sr.bufferAfter s'.mem.input) with ⟨r, t'⟩
      rw [hd] at ok
      cases r with
      | error q => cases ok
      | ok u => rfl
    · simp only [ne_eq, z, not_false_eq_true, ite_true] at ok; cases ok

/-- The same accounts in another state of the transaction. -/
theorem Story.same {I : Pubkey} {Ours : Pubkey → Prop} {T t : TxnCtx} (ha : t.accounts = T.accounts) (hk : t.keys = T.keys) : Story I Ours T [] t := .others .still (.of_eq ha hk) ((Quiet.refl _ _).frame ha)

section
variable {I : Pubkey} {Ours : Pubkey → Prop} {K : Array Pubkey} {env : ExecEnv}

theorem target_key {V : TxnCtx} {instr : InstrInfo} {rp : ReadyProgram} {d : Bool} (h : env.bpfTarget? V instr = some (rp, d)) :
    ∃ key prog, V.programKey? instr = some key ∧ V.accounts[instr.programIdx]? = some prog ∧ bpfLoaders.contains prog.owner = true ∧ rp.program = rp.loaded.toProgram env.features := by
  unfold ExecEnv.bpfTarget? at h
  split at h
  · rename_i key prog hk hp
    split at h
    · rename_i ld
      obtain ⟨image, -, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨r, h3, h4⟩ := Option.map_eq_some_iff.1 h2
      cases h4
      unfold readyProgram at h3
      obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h3
      exact ⟨key, prog, hk, hp, ld, rfl⟩
    · cases h
  · cases h

/-- **What an instruction that goes through leaves of the table** is a story with its runs. -/
theorem instruction_told (hnat : Pubkey.nativeLoader ∉ K) (own : I ≠ Pubkey.systemProgram) (apart : ¬ Ours Pubkey.sysvarInstructions) :
    ∀ n U instr cu l, PinnedSystem K U → Log I Ours env n U instr cu l → (executeInstrN n env U instr cu).result = .ok () → Story I Ours U l (executeInstrN n env U instr cu).txn
  | 0, _, _, _, _, _, h, _ => h.elim
  | n + 1, U, instr, cu, l, pin, ⟨V, hp, h⟩, ok => by
    obtain ⟨e1, e2⟩ := executeInstrN_succ n env U V instr cu hp
    replace ok := e2 ok
    obtain ⟨o1, ⟨f, fe, s1⟩, q1⟩ := push_others (I := I) hp
    have G := PinnedSystem.inv (W := SystemWrite ByteArray.empty) hnat
    have pinV : PinnedSystem K V := by
      have e : V = (pushed U instr).markCurrentInstr U.currentIdx := TxnCtx.push_ok hp
      rw [e]
      exact (TxnCtx.markCurrentInstr_keep (G.framed (pushed U instr).stack) (t := pushed U instr) _ ⟨G.frame U _ rfl rfl pin, rfl⟩).1
    have top : V.stack.head?.map (·.instr) = some instr := by rw [s1]; exact congrArg some fe
    have first : Story I Ours U [] V := .others .still o1 (q1 apart)
    -- It is enough to have it before the instruction is popped.
    suffices k : Story I Ours V l (dispatch (executeInstrN n env) env V instr cu).txn by
      rw [e1, pop_same]
      exact .others (first.trans k) (.of_eq rfl rfl) ((Quiet.refl _ _).frame rfl)
    rcases h with ⟨b, no, q, rfl⟩ | ⟨rp, d, sr, ht, hs, h⟩
    · exact .others .still (builtin_others hnat own pinV top no b n env cu).others q
    · rw [dispatch_bpf ht] at ok ⊢
      rcases h with ⟨me, rfl, rfl⟩ | ⟨no, run_⟩
      · exact .ran (l := []) (.others .still (.of_eq rfl rfl) ((Quiet.refl _ _).frame rfl)) ⟨env, n, { V with returnData := {} }, instr, cu, rp, sr⟩ rfl rfl me ⟨hs, (target_key ht).choose_spec.choose_spec.2.2.2⟩ ok
      · obtain ⟨s', e', r, -, -, -, back, -⟩ := bpf_back hs ok
        obtain ⟨key, prog, hk, hpr, ld, -⟩ := target_key ht
        have nS : key ≠ Pubkey.systemProgram := fun c => by
          subst c
          rw [pinV.native _ _ hk hpr] at ld
          exact absurd ld (by decide)
        have nI : key ≠ I := fun c => no (c ▸ hk)
        have hK : K[instr.programIdx]? = some key := by rw [← pinV.keys]; exact hk
        have pin0 : PinnedSystem K ({ V with returnData := {} } : TxnCtx) := ⟨pinV.keys, pinV.native⟩
        obtain ⟨a, b, c⟩ := run_told hnat apart (instruction_told hnat own apart n) (S := V.stack) (instr := instr) top hK nI nS run_ pin0 rfl rfl r
        -- The end of the program is written back by its own rules.
        have rn : e'.txn.running = some key := by
          rw [TxnCtx.running_of_top (instr := instr) (by rw [c]; exact top)]
          unfold TxnCtx.programKey?; rw [b.keys]; exact hK
        have ns : e'.txn.running ≠ some Pubkey.systemProgram := fun x => nS (Option.some.inj (rn.symm.trans x))
        have iv := holds_inv (I := I) (Ours := Ours) ByteArray.empty hnat apart (T := e'.txn) (fun x => nI (Option.some.inj (rn.symm.trans x))) ns
        have rg : Running (Holds_ I Ours K e'.txn) instr := holds_running (by rw [c]; exact top) ns
        have z := deserializeParameters_keep iv (.ofFeatures env.features) instr rg d sr.preLens (sr.bufferAfter s'.mem.input) (pullAccounts_keep iv sr.regions instr s'.mem rg ⟨.refl I _, .refl _ _, b⟩)
        rw [back] at z
        have all := ((Story.same (T := V) (t := { V with returnData := {} }) rfl rfl).trans a).trans (.others .still z.1.others z.2.1)
        rwa [List.append_nil] at all

/-- The runs of `I` in the instructions of a transaction, from number `i` on. -/
def LogAll (I : Pubkey) (Ours : Pubkey → Prop) (env : ExecEnv) (tx : Txn) (writable : Array Bool) : TxnCtx → Nat → (i fuel : Nat) → List Course → Prop
  | _, _, _, 0, l => l = []
  | t, cu, i, fuel + 1, l => match tx.instrs[i]? with
    | none => l = []
    | some ix => ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Log I Ours env (maxInstructionStackDepth - t.stack.length) (t.beginTopLevel (tx.instrInfo writable ix) i) (tx.instrInfo writable ix) cu l₁ ∧
        LogAll I Ours env tx writable (executeTopLevel env t (tx.instrInfo writable ix) cu i).txn (executeTopLevel env t (tx.instrInfo writable ix) cu i).cu (i + 1) fuel l₂

/-- **All instructions of a transaction that goes through.** -/
theorem told_all (hnat : Pubkey.nativeLoader ∉ K) (own : I ≠ Pubkey.systemProgram) (apart : ¬ Ours Pubkey.sysvarInstructions) (tx : Txn) (writable : Array Bool) :
    ∀ (fuel i : Nat) (t : TxnCtx) (cu : Nat) (l : List Course), PinnedSystem K t → LogAll I Ours env tx writable t cu i fuel l → (runInstructions env tx writable t cu i fuel).status = .ok () →
      Story I Ours t l (runInstructions env tx writable t cu i fuel).txn ∧ PinnedSystem K (runInstructions env tx writable t cu i fuel).txn
  | 0, i, t, cu, l, pin, h, _ => by cases h; exact ⟨.still, pin⟩
  | fuel + 1, i, t, cu, l, pin, h, ok => by
    unfold LogAll at h
    unfold runInstructions at ok ⊢
    cases hx : tx.instrs[i]? with
    | none => rw [hx] at h; cases h; exact ⟨.still, pin⟩
    | some ix =>
      rw [hx] at h ok
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := h
      dsimp only at ok ⊢
      have ok1 : (executeTopLevel env t (tx.instrInfo writable ix) cu i).result = .ok () := by
        split at ok
        · cases ok
        · assumption
      rw [ok1] at ok ⊢
      dsimp only at ok ⊢
      have G := PinnedSystem.inv (W := SystemWrite (System.durableNonce env.lastBlockhash.1)) hnat
      have pin1 := (executeTopLevel_keeps env G t.stack t (tx.instrInfo writable ix) cu i ⟨pin, rfl⟩).1
      have a := instruction_told hnat own apart _ (t.beginTopLevel (tx.instrInfo writable ix) i) (tx.instrInfo writable ix) cu l₁ ⟨pin.keys, pin.native⟩ h1 ok1
      obtain ⟨b, c⟩ := told_all hnat own apart tx writable fuel (i + 1) _ _ l₂ pin1 h2 ok
      exact ⟨((Story.same (T := t) (t := t.beginTopLevel (tx.instrInfo writable ix) i) rfl rfl).trans a).trans b, c⟩
end

#assert_std_axioms instruction_told told_all
end SolanaLift.Ran
