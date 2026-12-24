-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Builtins
import Svm.Proof.Invocation
import Svm.Proof.Exec.Executor
import Svm.Spec.Txn.Execute

/-!
# An instruction that goes through today goes through in the older layout

`executes`: about the whole executor, `Svm.executeInstrN`: the push on the instruction stack, the choice of the program and its file, its run with everything that it invokes, and the pop. `instruction_today_is_the_older_one`: when an instruction of a
transaction goes through today, it does with the accounts in one copied buffer, with the same units left, and leaves the same transaction.

What is left out is said by `Skips`, of the instruction and of each that is invoked below it:

* it is one of the loader's own, of the vote program or of the ZK ElGamal program (`Elsewhere`);
* its program has a v0 file, or one of the deprecated loader, or its file is in an account that is no loader's (`OldFile`);
* its run comes to a call that is left out (`LeftOut`).
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine

set_option autoImplicit false

/-! ## The program's file is loaded the same -/

section
variable {f f' : FeatureSet}

theorem verifyFrom_older (p : Program) (i : Nat) : verifyFrom (older p) i = verifyFrom p i := by
  rw [verifyFrom, verifyFrom]
  by_cases h : i < p.text.size
  · have h' : i < (older p).text.size := h
    rw [dif_pos h, dif_pos h']
    have e : verifyInstr (older p) i (older p).text[i] = verifyInstr p i p.text[i] := rfl
    rw [e]
    cases verifyInstr p i p.text[i] with
    | error x => rfl
    | ok n => exact verifyFrom_older p (i + 1 + n)
  · have h' : ¬ i < (older p).text.size := h
    rw [dif_neg h, dif_neg h']
termination_by p.text.size - i

theorem verify_older (p : Program) : verify (older p) = verify p := by
  unfold verify; rw [verifyFrom_older]; rfl

theorem loaded_same (F : Layouts f f') (a : Account) : loadProgram f a = loadProgram f' a := by
  have c : Elf.configFor f false = Elf.configFor f' false := by
    unfold Elf.configFor Elf.versionRange
    rw [F.registered, F.rest .disable_sbpf_v0_execution (by decide) (by decide), F.rest .reenable_sbpf_v0_execution (by decide) (by decide)]
  have v : ∀ l : Elf.Loaded, l.valid f false = l.valid f' false := fun l => by
    unfold Elf.Loaded.valid
    rw [F.program l, verify_older]
  unfold loadProgram
  simp only [c, v]

end

/-! ## Left out -/

/-- The program of the instruction and the account that it is in. -/
def Runs (U : TxnCtx) (instr : InstrInfo) (key : Pubkey) (prog : Account) : Prop := U.programKey? instr = some key ∧ U.accounts[instr.programIdx]? = some prog

/-- A builtin of which nothing is said. -/
def Elsewhere (U : TxnCtx) (instr : InstrInfo) : Prop :=
  ∃ key prog, Runs U instr key prog ∧ prog.owner = Pubkey.nativeLoader ∧ (key = Pubkey.bpfLoaderUpgradeable ∨ key = Pubkey.voteProgram ∨ key = Pubkey.zkElGamalProofProgram)

/-- A program that a loader owns, whose key is one of the runtime's, or that is of the deprecated loader, or whose file is of v0 or in an account that is no loader's. -/
def OldFile (env : ExecEnv) (U : TxnCtx) (instr : InstrInfo) : Prop :=
  ∃ key prog, Runs U instr key prog ∧ bpfLoaders.contains prog.owner = true ∧ (Keeper key ∨ prog.owner = Pubkey.bpfLoaderDeprecated ∨ (∃ rp d, env.bpfTarget? U instr = some (rp, d) ∧ rp.loaded.version.stackFrameGaps = true) ∨
    ∃ pd i x, LoaderState.decode prog.data = some (.program pd) ∧ U.keys.findIdx? (· = pd) = some i ∧ U.accounts[i]? = some x ∧ ¬ Keeper x.owner)

/-- **The instruction is left out**, or one that is invoked below it. `n` is how many more may be on the stack. -/
def Skips (env : ExecEnv) : Nat → TxnCtx → InstrInfo → Nat → Prop
  | 0, _, _, _ => False
  | n + 1, U, instr, cu => ∃ V, U.push instr = .ok V ∧ (Elsewhere V instr ∨ OldFile env V instr ∨
      ∃ rp d, env.bpfTarget? V instr = some (rp, d) ∧ Reaches (LeftOut (Skips env n) env.features rp.program.memCfg) (executeInstrN n env) env { V with returnData := {} } instr cu rp)

/-! ## The stack -/

section
variable {L : Nat → Prop} {T T' : TxnCtx} {instr : InstrInfo}

theorem Tables.lamports (h : Tables L T T') (i : InstrInfo) : T.instrLamports i = T'.instrLamports i := by
  refine (TxnCtx.instrLamports_congr (t := T) (t' := T') (fun k => ?_) i).symm
  cases hx' : T'.accounts[k]? with
  | none => rw [Array.getElem?_eq_none (by rw [h.size]; exact Array.getElem?_eq_none_iff.1 hx')]
  | some x' =>
    obtain ⟨x, hx⟩ := h.get hx'
    rw [hx]; simp only [Option.map_some, Option.getD_some, (h.acct _ _ _ hx hx').1]

/-- The instruction that is pushed. -/
def pushed (T : TxnCtx) (instr : InstrInfo) : TxnCtx := { T with stack := { instr, startLamports := T.instrLamports instr } :: T.stack }

/-- The account of the instructions says which one is running already. -/
theorem mark_same (h : ∀ (k : Nat) (x : Account), T.keys.findIdx? (· = Pubkey.sysvarInstructions) = some k → T.accounts[k]? = some x → 2 ≤ x.data.size → storeLE x.data (x.data.size - 2) (T.currentIdx % 65536) 2 = x.data) : T.markCurrentInstr T.currentIdx = T := by
  unfold TxnCtx.markCurrentInstr
  cases hk : T.keys.findIdx? (· = Pubkey.sysvarInstructions) with
  | none => rfl
  | some k =>
    dsimp only
    cases hx : T.accounts[k]? with
    | none => rfl
    | some x =>
      dsimp only
      split
      · rfl
      · rename_i c
        rw [h k x hk hx (by omega)]
        have : T.accounts.set! k x = T.accounts := by
          apply Array.ext_getElem?; intro i
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          split
          · rename_i c'; subst c'; rw [ite_eq_left (Array.getElem?_eq_some_iff.1 hx).1, hx]
          · rfl
        show { T with accounts := T.accounts.set! k x } = T
        rw [this]

theorem Sane.pushed (h : Sane T) (instr : InstrInfo) : Sane (pushed T instr) := h.same rfl rfl rfl

/-- When a push goes through. -/
structure Pushes (T : TxnCtx) (instr : InstrInfo) : Prop where
  key : (T.programKey? instr).isNone = false
  top : ∀ (top : InstrFrame) (rest : List InstrFrame), T.stack = top :: rest → (T.stack.any (·.instr.programIdx == instr.programIdx) && !(top.instr.programIdx == instr.programIdx)) = false ∧ T.instrLamports top.instr = top.startLamports
  trace : ¬ T.trace.size > maxInstructionTraceLength
  depth : ¬ T.stack.length ≥ maxInstructionStackDepth

theorem ok_pushes {V : TxnCtx} (e : T.push instr = .ok V) : Pushes T instr := by
  unfold TxnCtx.push at e
  simp only [bind, Except.bind, pure, Except.pure] at e
  cases hk : (T.programKey? instr).isNone with
  | true => simp [hk, throw, throwThe, MonadExceptOf.throw] at e
  | false =>
  simp only [hk, Bool.false_eq_true, ite_false] at e
  cases hs : T.stack with
  | nil =>
    simp only [hs] at e
    refine ⟨hk, fun _ _ c => (by rw [hs] at c; cases c), fun c => ?_, fun c => ?_⟩
    · simp [c, throw, throwThe, MonadExceptOf.throw] at e
    · rw [hs] at c; exact absurd c (by decide)
  | cons top rest =>
    simp only [hs] at e
    cases h1 : ((top :: rest).any (·.instr.programIdx == instr.programIdx) && !(top.instr.programIdx == instr.programIdx)) with
    | true => rw [h1] at e; simp [throw, throwThe, MonadExceptOf.throw] at e
    | false =>
    simp only [h1, Bool.false_eq_true, ite_false] at e
    by_cases h2 : T.instrLamports top.instr = top.startLamports
    · simp only [h2, ne_eq, not_true, ite_false] at e
      refine ⟨hk, fun t r c => ?_, fun c => ?_, fun c => ?_⟩
      · rw [hs] at c ⊢; cases c; exact ⟨h1, h2⟩
      · simp [c, throw, throwThe, MonadExceptOf.throw] at e
      · rw [hs] at c
        by_cases c3 : T.trace.size > maxInstructionTraceLength
        · simp [c3, throw, throwThe, MonadExceptOf.throw] at e
        · simp only [c3, c, ite_true, ite_false, throw, throwThe, MonadExceptOf.throw] at e; cases e
    · simp [h2, throw, throwThe, MonadExceptOf.throw] at e

theorem pushes_ok (h : Pushes T instr) : T.push instr = .ok ((pushed T instr).markCurrentInstr T.currentIdx) := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  unfold TxnCtx.push pushed
  simp only [bind, Except.bind, pure, Except.pure, g1, g3, g4, Bool.false_eq_true, ite_false]
  cases hs : T.stack with
  | nil => rfl
  | cons top rest =>
    obtain ⟨a, b⟩ := g2 top rest hs
    rw [hs] at a
    simp only [a, b, Bool.false_eq_true, ite_false, ne_eq, not_true]

/-- **A push that goes through today** does in the older layout, and does the same. -/
theorem push_same_ (h : Tables L T T') (s : Sane T') (theirs : ∀ (k : Nat) (x : Account), L k → T'.accounts[k]? = some x → ¬ Keeper x.owner) {V : TxnCtx} (e : T'.push instr = .ok V) : V = pushed T' instr ∧ T.push instr = .ok (pushed T instr) := by
  have m' : (pushed T' instr).markCurrentInstr T'.currentIdx = pushed T' instr := mark_same (T := pushed T' instr) fun k x hk hx => (s.told k x hk hx).2
  have m : (pushed T instr).markCurrentInstr T.currentIdx = pushed T instr := mark_same (T := pushed T instr) fun k x hk hx => by
    have hk : T.keys.findIdx? (· = Pubkey.sysvarInstructions) = some k := hk
    have hx : T.accounts[k]? = some x := hx
    have hx' := Array.getElem?_eq_getElem (xs := T'.accounts) (i := k) (by rw [← h.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
    rw [h.keys] at hk
    have st := s.told k _ hk hx'
    rw [h.same_acct fun l => theirs k _ l hx' st.1, hx'] at hx
    rw [← Option.some.inj hx]
    show 2 ≤ _ → storeLE _ _ (T.currentIdx % 65536) 2 = _
    rw [h.current]; exact st.2
  refine ⟨(TxnCtx.push_ok e).trans m', ?_⟩
  refine (pushes_ok ?_).trans (congrArg _ m)
  obtain ⟨g1, g2, g3, g4⟩ := ok_pushes e
  refine ⟨by rw [h.program]; exact g1, fun top rest c => ?_, by rw [h.trace]; exact g3, by rw [h.stack]; exact g4⟩
  rw [h.stack] at c ⊢
  rw [h.lamports]; exact g2 top rest c

end

/-! ## The program that is chosen -/

section
variable {f' : FeatureSet} {env : ExecEnv} {L : Nat → Prop} {T T' : TxnCtx} {instr : InstrInfo}

/-- **The same file is chosen and loaded.** -/
theorem target_same (F : Layouts env.features f') (tb : Tables L T T') (theirs : ∀ (k : Nat) (x : Account), L k → T'.accounts[k]? = some x → ¬ Keeper x.owner) {key : Pubkey} {prog : Account} (hk : T'.programKey? instr = some key)
    (hp : T'.accounts[instr.programIdx]? = some prog) (kp : Keeper prog.owner) (here : ∀ pd i x, LoaderState.decode prog.data = some (.program pd) → T'.keys.findIdx? (· = pd) = some i → T'.accounts[i]? = some x → Keeper x.owner)
    {rp : ReadyProgram} {d : Bool} (h : ({ env with features := f' } : ExecEnv).bpfTarget? T' instr = some (rp, d)) : ∃ l : Elf.Loaded, rp = ⟨l, l.toProgram f'⟩ ∧ env.bpfTarget? T instr = some (⟨l, l.toProgram env.features⟩, d) := by
  have hpT : T.accounts[instr.programIdx]? = some prog := (tb.same_acct fun l => theirs _ _ l hp kp).trans hp
  have ex : ∀ pd, LoaderState.decode prog.data = some (.program pd) → env.executableAccount T pd = ({ env with features := f' } : ExecEnv).executableAccount T' pd := fun pd dc => by
    unfold ExecEnv.executableAccount
    have : (T.keys.findIdx? (· = pd)).bind (T.accounts[·]?) = (T'.keys.findIdx? (· = pd)).bind (T'.accounts[·]?) := by
      rw [tb.keys]
      cases hi : T'.keys.findIdx? (· = pd) with
      | none => rfl
      | some i =>
        simp only [Option.bind_some]
        cases hx : T'.accounts[i]? with
        | none => exact Array.getElem?_eq_none (by rw [tb.size]; exact Array.getElem?_eq_none_iff.1 hx)
        | some x => exact (tb.same_acct fun l => theirs _ _ l hx (here pd i x dc hi hx)).trans hx
    exact congrArg (fun o : Option Account => o.filter (fun a => decide (a.lamports ≠ 0)) <|> ((env.executables.find? (·.1 = pd)).map (·.2)).filter fun a => decide (a.lamports ≠ 0)) this
  have im : env.bpfImage? T prog = ({ env with features := f' } : ExecEnv).bpfImage? T' prog := by
    unfold ExecEnv.bpfImage?
    by_cases c : prog.owner ≠ Pubkey.bpfLoaderUpgradeable
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c]
      cases hd : LoaderState.decode prog.data with
      | none => rfl
      | some st =>
        cases st with
        | program pd => dsimp only; rw [ex pd hd]
        | _ => rfl
  unfold ExecEnv.bpfTarget? at h ⊢
  rw [hk, hp] at h
  rw [tb.program, hk, hpT]
  dsimp only at h ⊢
  cases e1 : precompiles.contains key <;> cases e2 : bpfLoaders.contains prog.owner <;> simp only [e1, e2] at h ⊢ <;> first | (cases h; done) | skip
  · rw [im]
    obtain ⟨image, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    unfold readyProgram at h3
    obtain ⟨l, h5, h6⟩ := Option.map_eq_some_iff.1 h3
    cases h4
    refine ⟨l, h6.symm, ?_⟩
    rw [h1]
    simp only [Option.bind_some]
    unfold readyProgram
    rw [loaded_same F, h5]; rfl

/-- What no program has changed. -/
theorem unchanged (tb : Tables L T T') (cap : T'.resizeDelta ≤ maxAccountDataAllocsPerTxn) (sane : Sane T') {o o' : InstrOutcome} (r r' : ReturnData) (same : r = r') (h : o.txn = { T with returnData := r }) (h' : o'.txn = { T' with returnData := r' }) (ok : o.result = .ok ()) (cu : o.cu = o'.cu) :
    Followed instr L T T' o o' := by
  subst same
  refine ⟨ok, cu, by rw [h, h']; exact tb.returned r, by rw [h']; exact ⟨rfl, rfl, rfl⟩, by rw [h, h'], by rw [h']; exact cap, fun k _ x y hx hy => ?_, fun k _ => by rw [h], by rw [h']; exact sane.same rfl rfl rfl⟩
  rw [h'] at hy
  have hy : T'.accounts[k]? = some y := hy
  rw [hx] at hy; cases hy; exact ⟨rfl, rfl, rfl⟩

/-- What a builtin has. -/
theorem Bond.followed {lag : Nat} {U U' : TxnCtx} (b : Bond lag instr L T T' U U') (behind : T.resizeDelta + lag = T'.resizeDelta) (sane : Sane T') (own : ∀ p, T'.programKey? instr = some p → ¬ Keeper p) {o o' : InstrOutcome} (h : o.txn = U) (h' : o'.txn = U') (ok : o.result = .ok ())
    (cu : o.cu = o'.cu) : Followed instr L T T' o o' := by
  subst h; subst h'
  refine ⟨ok, cu, b.tables, b.kin, by have := b.slack; omega, b.cap, fun k c x y hx hy => (b.tame k x y hx hy).rests own fun w => ?_, b.rest, sane.tame b.kin own b.tame⟩
  obtain ⟨z, hz, ex⟩ := c w
  rw [hx] at hz; cases hz; exact sane.flagged k _ hx ex

theorem precompile_same (tb : Tables L T T') (key : Pubkey) (data : ByteArray) : Precompile.execute key T data = Precompile.execute key T' data := by
  have h : ∀ a b c d, Precompile.instrData T a b c d = Precompile.instrData T' a b c d := fun _ _ _ _ => by unfold Precompile.instrData; rw [tb.datas]
  unfold Precompile.execute Precompile.ed25519 Precompile.secp256k1 Precompile.secp256r1 Precompile.verifyAll
  simp only [h]

theorem loader_keeper {o : Pubkey} (h : bpfLoaders.contains o = true) : Keeper o := by
  unfold bpfLoaders at h
  unfold Keeper
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h <;> simp [h]

theorem system_own : ¬ Keeper Pubkey.systemProgram := by unfold Keeper; decide

/-- **The program of an instruction that goes through today goes through in the older layout.** -/
theorem dispatch_follows {Out : TxnCtx → InstrInfo → Nat → Prop} {invoke invoke' : Invoker} (fo : Follows Out invoke invoke') (F : Layouts env.features f') {cu : Nat} (tb : Tables L T T') (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j))
    (theirs : ∀ (k : Nat) (x : Account), L k → T'.accounts[k]? = some x → ¬ Keeper x.owner) (behind : T.resizeDelta ≤ T'.resizeDelta) (cap : T'.resizeDelta ≤ maxAccountDataAllocsPerTxn) (sane : Sane T') (named : Named T' instr)
    (went : (dispatch invoke' { env with features := f' } T' instr cu).result = .ok ()) :
    Elsewhere T' instr ∨ OldFile { env with features := f' } T' instr ∨
      (∃ rp d, ({ env with features := f' } : ExecEnv).bpfTarget? T' instr = some (rp, d) ∧ Reaches (LeftOut Out f' rp.program.memCfg) invoke' { env with features := f' } { T' with returnData := {} } instr cu rp) ∨
      Followed instr L T T' (dispatch invoke env T instr cu) (dispatch invoke' { env with features := f' } T' instr cu) := by
  cases hk : T'.programKey? instr with
  | none => simp [dispatch, hk] at went
  | some key =>
  cases hp : T'.accounts[instr.programIdx]? with
  | none => simp [dispatch, hk, hp] at went
  | some prog =>
  have hkT : T.programKey? instr = some key := tb.program.trans hk
  obtain ⟨prog₀, hp₀⟩ := tb.get hp
  have po : prog₀.owner = prog.owner := (tb.acct _ _ _ hp₀ hp).2.1
  cases pc : precompiles.contains key with
  | true =>
    refine .inr (.inr (.inr ?_))
    simp only [dispatch, hk, hp, pc, ite_true] at went ⊢
    simp only [hkT, hp₀, pc, ite_true]
    exact unchanged tb cap sane T.returnData T'.returnData tb.returnData rfl rfl (by show Completion.ofExcept _ = _; rw [precompile_same tb]; exact went) rfl
  | false =>
  by_cases nat : prog.owner = Pubkey.nativeLoader
  · -- A builtin.
    by_cases el : Elsewhere T' instr
    · exact .inl el
    have ne : ¬ (key = Pubkey.bpfLoaderUpgradeable ∨ key = Pubkey.voteProgram ∨ key = Pubkey.zkElGamalProofProgram) := fun h => el ⟨key, prog, ⟨hk, hp⟩, nat, h⟩
    simp only [not_or] at ne
    obtain ⟨n1, n2, n3⟩ := ne
    refine .inr (.inr (.inr ?_))
    have nat₀ := po.trans nat
    simp only [dispatch, hk, hp, pc, nat, Bool.false_eq_true, ite_true, ite_false] at went ⊢
    simp only [hkT, hp₀, pc, nat₀, Bool.false_eq_true, ite_true, ite_false]
    by_cases ld : bpfLoaders.contains key = true
    · exfalso
      rw [ite_eq_left ld] at went
      unfold bpfLoaderExecute at went
      have hk' : ({ T' with returnData := ({} : ReturnData) } : TxnCtx).programKey? instr = some key := hk
      simp only [Id.run, hk', hp, nat, n1, ite_true, ite_false, pure] at went
      split at went <;> cases went
    rw [ite_eq_right ld] at went ⊢
    rw [ite_eq_right ld]
    by_cases cb : key = Pubkey.computeBudgetProgram
    · rw [ite_eq_left cb] at went ⊢
      rw [ite_eq_left cb]
      cases hc : consumeCu cu computeBudgetUnits with
      | error c => rw [hc] at went; cases went
      | ok c => exact unchanged tb cap sane {} {} rfl rfl rfl rfl rfl
    rw [ite_eq_right cb] at went ⊢
    rw [ite_eq_right cb]
    by_cases sy : key = Pubkey.systemProgram
    · rw [ite_eq_left sy] at went ⊢
      rw [ite_eq_left sy]
      cases hc : consumeCu cu System.computeUnits with
      | error c => rw [hc] at went; cases went
      | ok c =>
        rw [hc] at went
        dsimp only at went ⊢
        rw [F.rest .create_account_allow_prefund (by decide) (by decide)]
        obtain ⟨lag, hlag⟩ : ∃ lag : Nat, T.resizeDelta + lag = T'.resizeDelta := ⟨(T'.resizeDelta - T.resizeDelta).toNat, by omega⟩
        have b0 : Bond lag instr L T T' { T with returnData := {} } { T' with returnData := {} } :=
          ⟨tb.returned {}, hlag, cap, ⟨rfl, rfl, rfl⟩, fun k x y hx hy => by have hy : T'.accounts[k]? = some y := hy; rw [hx] at hy; cases hy; exact .refl _ _ _, fun _ _ => rfl⟩
        generalize ({ sysvars := env.sysvars, lastBlockhash := env.lastBlockhash, allowPrefund := f'.active .create_account_allow_prefund } : System.Env) = senv at went ⊢
        rcases hr : (System.execute senv instr.data).run.run ({ T' with returnData := {} }, instr) with ⟨res, s'⟩
        rw [hr] at went
        have went : Completion.ofExcept res = .ok () := went
        obtain rfl := Completion.ofExcept_ok.1 went
        obtain ⟨U, U', rfl, h1, b1⟩ := Twin.execute away senv instr.data T T' _ _ _ _ b0 hr
        rw [h1]
        exact b1.followed hlag sane (fun p hp' => by rw [hk] at hp'; cases hp'; rw [sy]; exact system_own) rfl rfl rfl rfl
    rw [ite_eq_right sy, ite_eq_right n2, ite_eq_right n3] at went
    cases went
  by_cases ld : bpfLoaders.contains prog.owner = true
  · -- A program that a loader owns.
    by_cases old : OldFile { env with features := f' } T' instr
    · exact .inr (.inl old)
    have nk : ¬ Keeper key := fun h => old ⟨key, prog, ⟨hk, hp⟩, ld, .inl h⟩
    have nd : prog.owner ≠ Pubkey.bpfLoaderDeprecated := fun h => old ⟨key, prog, ⟨hk, hp⟩, ld, .inr (.inl h)⟩
    cases ht : ({ env with features := f' } : ExecEnv).bpfTarget? T' instr with
    | none =>
      exfalso
      unfold ExecEnv.bpfTarget? at ht
      simp only [hk, hp, pc, ld] at ht
      simp only [dispatch, hk, hp, pc, nat, ld, Bool.false_eq_true, Bool.true_or, ite_true, ite_false] at went
      unfold bpfLoaderExecute at went
      have hk' : ({ T' with returnData := ({} : ReturnData) } : TxnCtx).programKey? instr = some key := hk
      simp only [Id.run, hk', hp, nat, ite_false, pure] at went
      cases hi : ({ env with features := f' } : ExecEnv).bpfImage? T' prog with
      | none =>
        rw [show ({ env with features := f' } : ExecEnv).bpfImage? { T' with returnData := {} } prog = none from hi] at went; cases went
      | some image =>
        rw [show ({ env with features := f' } : ExecEnv).bpfImage? { T' with returnData := {} } prog = some image from hi] at went
        rw [hi] at ht
        simp only [Option.bind_some, Option.map_eq_none_iff] at ht
        simp only [executeImage] at went
        rw [ht] at went; cases went
    | some q =>
      obtain ⟨rp, d⟩ := q
      obtain ⟨l, rfl, ht₀⟩ := target_same F tb theirs hk hp (loader_keeper ld) (fun pd i x h1 h2 h3 => Classical.byContradiction fun h => old ⟨key, prog, ⟨hk, hp⟩, ld, .inr (.inr (.inr ⟨pd, i, x, h1, h2, h3, h⟩))⟩) ht
      have v : l.version.stackFrameGaps = false := by
        cases hv : l.version.stackFrameGaps with
        | false => rfl
        | true => exact (old ⟨key, prog, ⟨hk, hp⟩, ld, .inr (.inr (.inl ⟨_, d, ht, hv⟩))⟩).elim
      obtain rfl : d = false := by
        have ht2 := ht
        unfold ExecEnv.bpfTarget? at ht2
        simp only [hk, hp, pc, ld] at ht2
        obtain ⟨image, -, h2⟩ := Option.bind_eq_some_iff.1 ht2
        obtain ⟨r, -, h4⟩ := Option.map_eq_some_iff.1 h2
        have := (Prod.mk.inj h4).2
        rw [← this]; exact decide_eq_false nd
      rw [dispatch_bpf ht] at went ⊢
      rw [dispatch_bpf ht₀]
      have own : ∀ p, ({ T' with returnData := ({} : ReturnData) } : TxnCtx).programKey? instr = some p → ¬ Keeper p := fun p h => by
        have h : T'.programKey? instr = some p := h
        rw [hk] at h; cases h; exact nk
      rcases program_follows fo F v (tb.returned {}) away theirs behind cap (sane.same rfl rfl rfl) ⟨named.few, named.there, named.data⟩ own went with h | h
      · exact .inr (.inr (.inl ⟨_, _, rfl, h⟩))
      · exact .inr (.inr (.inr ⟨h.result, h.cu, h.tables, ⟨h.kin.keys, h.kin.current, h.kin.size⟩, h.slack, h.cap, h.still, h.rest, h.sane⟩))
  · exfalso
    simp only [dispatch, hk, hp, pc, nat, ld, Bool.false_eq_true, Bool.false_or, ite_false] at went
    split at went
    · cases went
    · rename_i k h
      split at h
      · cases h
        rename_i v4
        have v4 := of_decide_eq_true v4
        rw [v4] at went
        rw [ite_eq_right (show ¬ bpfLoaders.contains Pubkey.loaderV4 = true by decide), ite_eq_right (show ¬ Pubkey.loaderV4 = Pubkey.computeBudgetProgram by decide), ite_eq_right (show ¬ Pubkey.loaderV4 = Pubkey.systemProgram by decide),
          ite_eq_right (show ¬ Pubkey.loaderV4 = Pubkey.voteProgram by decide), ite_eq_right (show ¬ Pubkey.loaderV4 = Pubkey.zkElGamalProofProgram by decide)] at went
        cases went
      · cases h

end

/-! ## The executor -/

/-- An instruction that both executors pushed: `V` and `V'` are the tables then. -/
theorem after_push {Out : TxnCtx → InstrInfo → Nat → Prop} {f' : FeatureSet} {env : ExecEnv} (F : Layouts env.features f') {n : Nat} (fo : Follows Out (executeInstrN n env) (executeInstrN n { env with features := f' })) {L : Nat → Prop} {instr : InstrInfo} {cu : Nat}
    {U U' V V' : TxnCtx} (hp₀ : U.push instr = .ok V) (hp : U'.push instr = .ok V') (tb : Tables L V V') (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j)) (theirs : ∀ (k : Nat) (x : Account), L k → V'.accounts[k]? = some x → ¬ Keeper x.owner)
    (behind : V.resizeDelta ≤ V'.resizeDelta) (cap : V'.resizeDelta ≤ maxAccountDataAllocsPerTxn) (sane : Sane V') (named : Named V' instr) (went : (executeInstrN (n + 1) { env with features := f' } U' instr cu).result = .ok ()) :
    (Elsewhere V' instr ∨ OldFile { env with features := f' } V' instr ∨
      ∃ rp d, ({ env with features := f' } : ExecEnv).bpfTarget? V' instr = some (rp, d) ∧ Reaches (LeftOut Out f' rp.program.memCfg) (executeInstrN n { env with features := f' }) { env with features := f' } { V' with returnData := {} } instr cu rp) ∨
    Followed instr L V V' (executeInstrN (n + 1) env U instr cu) (executeInstrN (n + 1) { env with features := f' } U' instr cu) := by
  unfold executeInstrN at went ⊢
  rw [hp] at went
  rw [hp₀, hp]
  dsimp only at went ⊢
  -- The pop.
  have popped : ∀ T : TxnCtx, T.pop.1 = { T with stack := T.stack.tail } := fun T => by
    obtain ⟨_, _, _, _, st, _, _, _⟩ := T
    cases st <;> rfl
  have ran : (dispatch (executeInstrN n { env with features := f' }) { env with features := f' } V' instr cu).result = .ok () := by
    split at went
    · cases went
    · exact went
  have bal : ((dispatch (executeInstrN n { env with features := f' }) { env with features := f' } V' instr cu).txn.pop).2 = .ok () := by
    rcases hb : ((dispatch (executeInstrN n { env with features := f' }) { env with features := f' } V' instr cu).txn.pop).2 with e | u
    · rw [ran, hb] at went; cases went
    · rfl
  rcases dispatch_follows fo F tb away theirs behind cap sane named ran with h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · refine .inr ?_
    rw [ran, bal]
    generalize dispatch (executeInstrN n { env with features := f' }) { env with features := f' } V' instr cu = o' at *
    generalize dispatch (executeInstrN n env) env V instr cu = o at *
    have bal₀ : o.txn.pop.2 = .ok () := by
      unfold TxnCtx.pop at bal ⊢
      rw [h.tables.stack]
      cases hs : o'.txn.stack with
      | nil => rw [hs] at bal; cases bal
      | cons top rest => rw [hs] at bal; dsimp only at bal ⊢; rw [h.tables.lamports]; exact bal
    rw [h.result, bal₀]
    dsimp only
    rw [popped, popped]
    exact ⟨rfl, h.cu, ⟨h.tables.keys, h.tables.returnData, by show o.txn.stack.tail = o'.txn.stack.tail; rw [h.tables.stack], h.tables.trace, h.tables.current, h.tables.datas, h.tables.size, h.tables.acct⟩, ⟨h.kin.keys, h.kin.current, h.kin.size⟩, h.slack, h.cap, h.still, h.rest,
      h.sane.same rfl rfl rfl⟩

/-- **What goes through today goes through in the older layout, at every depth of the stack.** -/
theorem executes {f' : FeatureSet} {env : ExecEnv} (F : Layouts env.features f') : ∀ n, Follows (Skips { env with features := f' } n) (executeInstrN n env) (executeInstrN n { env with features := f' })
  | 0 => fun L instr cu U U' tb away theirs behind cap sane named went => by
    unfold executeInstrN at went
    split at went <;> cases went
  | n + 1 => fun L instr cu U U' tb away theirs behind cap sane named went => by
    cases hp : U'.push instr with
    | error e => unfold executeInstrN at went; rw [hp] at went; cases went
    | ok V =>
    obtain ⟨rfl, hp₀⟩ := push_same_ tb sane theirs hp
    have tbp : Tables L (pushed U instr) (pushed U' instr) := ⟨tb.keys, tb.returnData, by simp only [pushed, tb.stack, tb.lamports], tb.trace, tb.current, tb.datas, tb.size, tb.acct⟩
    rcases after_push F (executes F n) hp₀ hp tbp away theirs behind cap (sane.pushed instr) ⟨named.few, named.there, named.data⟩ went with h | h
    · exact .inl ⟨_, hp, h⟩
    · exact .inr ⟨h.result, h.cu, h.tables, ⟨h.kin.keys, h.kin.current, h.kin.size⟩, h.slack, h.cap, h.still, h.rest, h.sane⟩

/-! ## An instruction of a transaction -/

/-- **What is so of the accounts of a transaction**, before each of its instructions: none is longer than an account may be; an executable one is a loader's; and the runtime's account of the instructions is the runtime's. -/
structure Fair (T : TxnCtx) : Prop where
  sizes : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.data.size ≤ maxPermittedDataLength
  flagged : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.executable = true → Keeper x.owner
  told : ∀ (k : Nat) (x : Account), T.keys.findIdx? (· = Pubkey.sysvarInstructions) = some k → T.accounts[k]? = some x → Keeper x.owner
  grown : T.resizeDelta ≤ maxAccountDataAllocsPerTxn

theorem store_twice (d : ByteArray) (o v : Nat) (h : o + 2 ≤ d.size) : storeLE (storeLE d o v 2) o v 2 = storeLE d o v 2 := by
  have w := wrote_store d o 2 v h
  have w2 := wrote_store (storeLE d o v 2) o 2 v (by rw [w.size]; exact h)
  apply Cpi.ba_ext w2.size
  intro i hi
  rw [w2.size] at hi
  rw [w2.get i hi]
  split
  · rw [w.get i (by rw [← w.size]; exact hi), ite_eq_left ‹_›]
  · rfl

/-- The runtime notes which instruction begins, and then it is as `Sane` says. -/
theorem Fair.marked {T : TxnCtx} (h : Fair T) (n : Nat) (hn : T.currentIdx = n) : Sane (T.markCurrentInstr n) := by
  subst hn
  unfold TxnCtx.markCurrentInstr
  cases hk : T.keys.findIdx? (· = Pubkey.sysvarInstructions) with
  | none => exact ⟨h.sizes, h.flagged, fun k x e => by rw [hk] at e; cases e⟩
  | some i =>
    dsimp only
    cases hx : T.accounts[i]? with
    | none => exact ⟨h.sizes, h.flagged, fun k x e e' => by rw [hk] at e; cases e; rw [hx] at e'; cases e'⟩
    | some a =>
      dsimp only
      split
      · rename_i c
        exact ⟨h.sizes, h.flagged, fun k x e e' => ⟨h.told k x e e', fun l => by rw [hk] at e; cases e; rw [hx] at e'; cases e'; omega⟩⟩
      · rename_i c
        have sz : (storeLE a.data (a.data.size - 2) (T.currentIdx % 65536) 2).size = a.data.size := (wrote_store a.data _ 2 _ (by omega)).size
        refine ⟨fun k x e => ?_, fun k x e ex => ?_, fun k x e e' => ?_⟩
        · rw [set_get hx] at e
          split at e
          · cases e; show ByteArray.size _ ≤ _; rw [sz]; exact h.sizes i a hx
          · exact h.sizes k x e
        · rw [set_get hx] at e
          split at e
          · cases e; exact h.flagged i a hx ex
          · exact h.flagged k x e ex
        · have e : T.keys.findIdx? (· = Pubkey.sysvarInstructions) = some k := e
          rw [hk] at e; cases e
          rw [set_get hx, ite_eq_left rfl] at e'
          cases e'
          refine ⟨h.told i a hk hx, fun _ => ?_⟩
          show storeLE (storeLE a.data _ _ 2) ((storeLE a.data _ _ 2).size - 2) _ 2 = _
          rw [sz]; exact store_twice _ _ _ (by omega)

theorem Sane.fair {T : TxnCtx} (h : Sane T) (g : T.resizeDelta ≤ maxAccountDataAllocsPerTxn) : Fair T := ⟨h.sizes, h.flagged, fun k x a b => (h.told k x a b).1, g⟩

/-- **An instruction that goes through today is the same instruction in the older layout.** `executeTopLevel` runs instruction number `index` of a transaction with everything that it invokes. When it goes through with the accounts handed over as regions of their
own, it does with the accounts in one copied buffer, with the same units left, and leaves the same transaction: every account, what was returned, the trace. Afterwards the accounts are fair again. -/
theorem instruction_today_is_the_older_one {f' : FeatureSet} {env : ExecEnv} (F : Layouts env.features f') {t : TxnCtx} {instr : InstrInfo} {cu index : Nat} (fair : Fair t) (named : Named t instr) (empty : t.stack = [])
    (went : (executeTopLevel { env with features := f' } t instr cu index).result = .ok ()) :
    Skips { env with features := f' } maxInstructionStackDepth (t.beginTopLevel instr index) instr cu ∨
      (executeTopLevel env t instr cu index = executeTopLevel { env with features := f' } t instr cu index ∧ Fair (executeTopLevel { env with features := f' } t instr cu index).txn ∧
        (executeTopLevel { env with features := f' } t instr cu index).txn.keys = t.keys ∧ (executeTopLevel { env with features := f' } t instr cu index).txn.accounts.size = t.accounts.size) := by
  obtain ⟨n, hn⟩ : ∃ n, maxInstructionStackDepth = n + 1 := ⟨_, rfl⟩
  have depth : maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length = n + 1 := by
    rw [show (t.beginTopLevel instr index).stack = [] from empty]; exact hn
  unfold executeTopLevel executeInstr at went ⊢
  rw [depth] at went ⊢
  rw [hn]
  cases hp : (t.beginTopLevel instr index).push instr with
  | error e => unfold executeInstrN at went; rw [hp] at went; cases went
  | ok V =>
  have hV := TxnCtx.push_ok hp
  have marked := (show Fair { t.beginTopLevel instr index with stack := { instr, startLamports := (t.beginTopLevel instr index).instrLamports instr } :: (t.beginTopLevel instr index).stack } from ⟨fair.sizes, fair.flagged, fair.told, fair.grown⟩).marked index rfl
  have saneV : Sane V := by rw [hV]; exact marked
  have ctx := TxnCtx.markCurrentInstr_context { t.beginTopLevel instr index with stack := { instr, startLamports := (t.beginTopLevel instr index).instrLamports instr } :: (t.beginTopLevel instr index).stack } (t.beginTopLevel instr index).currentIdx
  rw [← hV] at ctx
  have keysV : V.keys = t.keys := by rw [ctx]; rfl
  have growV : V.resizeDelta = t.resizeDelta := by rw [ctx]; rfl
  have sizeV : V.accounts.size = t.accounts.size := by
    rw [hV]; unfold TxnCtx.markCurrentInstr
    repeat' split
    all_goals simp [TxnCtx.setAccount, TxnCtx.beginTopLevel]
  have namedV : Named V instr := ⟨named.few, fun j hj fj => by
    obtain ⟨a, b⟩ := named.there j hj fj
    refine ⟨?_, by rw [keysV]; exact b⟩
    rw [Array.getElem?_eq_getElem (by rw [sizeV]; exact (Array.getElem?_eq_some_iff.1 (Option.eq_some_of_isSome a)).1)]; rfl, named.data⟩
  rcases after_push F (executes F n) (L := fun _ => False) hp hp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k a a' h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩ (fun _ _ => id) (fun _ _ h => h.elim) (Int.le_refl _) (by rw [growV]; exact fair.grown) saneV namedV went with h | h
  · exact .inl ⟨V, hp, h⟩
  · refine .inr ⟨?_, h.sane.fair h.cap, h.kin.keys.trans keysV, h.kin.size.trans sizeV⟩
    have ext : ∀ o o' : InstrOutcome, o.txn = o'.txn → o.cu = o'.cu → o.result = o'.result → o = o' := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ e1 e2 e3
      cases e1; cases e2; cases e3; rfl
    exact ext _ _ (tables_eq h.tables (by have := h.slack; omega)) h.cu (h.result.trans went.symm)

/-- An instruction leaves the stack as it was. -/
theorem stack_kept (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu index : Nat) : (executeTopLevel env t instr cu index).txn.stack = t.stack :=
  (executeTopLevel_keeps env (G := fun _ => True) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩ t.stack t instr cu index ⟨trivial, rfl⟩).2

/-- One of the transaction's instructions, from number `i` on, is left out, or one that is invoked below it. -/
def SkipsAny (env : ExecEnv) (tx : Txn) (writable : Array Bool) (t : TxnCtx) (cu : Nat) : (i fuel : Nat) → Prop
  | _, 0 => False
  | i, fuel + 1 => match tx.instrs[i]? with
    | none => False
    | some ix => Skips env maxInstructionStackDepth (t.beginTopLevel (tx.instrInfo writable ix) i) (tx.instrInfo writable ix) cu ∨
      SkipsAny env tx writable (executeTopLevel env t (tx.instrInfo writable ix) cu i).txn (executeTopLevel env t (tx.instrInfo writable ix) cu i).cu (i + 1) fuel

/-- **All instructions of a transaction**, one after another: when they go through today, they do with the accounts in one copied buffer, with the same units left, and leave the same transaction. -/
theorem instructions_today_are_the_older_ones {f' : FeatureSet} {env : ExecEnv} (F : Layouts env.features f') (tx : Txn) (writable : Array Bool) : ∀ (fuel i : Nat) (t : TxnCtx) (cu : Nat), Fair t → t.stack = [] → (∀ ix ∈ tx.instrs, Named t (tx.instrInfo writable ix)) →
    (runInstructions { env with features := f' } tx writable t cu i fuel).status = .ok () → SkipsAny { env with features := f' } tx writable t cu i fuel ∨
      (runInstructions env tx writable t cu i fuel = runInstructions { env with features := f' } tx writable t cu i fuel ∧ Fair (runInstructions { env with features := f' } tx writable t cu i fuel).txn)
  | 0, i, t, cu, fair, _, _, _ => .inr ⟨rfl, fair⟩
  | fuel + 1, i, t, cu, fair, empty, named, went => by
    unfold runInstructions at went ⊢
    unfold SkipsAny
    cases hx : tx.instrs[i]? with
    | none => exact .inr ⟨rfl, fair⟩
    | some ix =>
      rw [hx] at went
      dsimp only at went ⊢
      have ok : (executeTopLevel { env with features := f' } t (tx.instrInfo writable ix) cu i).result = .ok () := by
        split at went
        · cases went
        · assumption
      rw [ok] at went ⊢
      dsimp only at went ⊢
      have nm := named ix (Array.mem_of_getElem? hx)
      rcases instruction_today_is_the_older_one F fair nm empty ok with h | ⟨h, fair', ks, sz⟩
      · exact .inl (.inl h)
      rw [h, ok]
      dsimp only
      rcases instructions_today_are_the_older_ones F tx writable fuel (i + 1) _ _ fair' ((stack_kept _ _ _ _ _).trans empty) (fun ix m => by
        obtain ⟨a, b, c⟩ := named ix m
        refine ⟨a, fun j hj fj => ?_, c⟩
        obtain ⟨b1, b2⟩ := b j hj fj
        refine ⟨?_, by rw [ks]; exact b2⟩
        rw [Array.getElem?_eq_getElem (by rw [sz]; exact (Array.getElem?_eq_some_iff.1 (Option.eq_some_of_isSome b1)).1)]; rfl) went with g | g
      · exact .inl (.inr g)
      · exact .inr g

#assert_std_axioms executes instruction_today_is_the_older_one instructions_today_are_the_older_ones
end SolanaLift.Layout
