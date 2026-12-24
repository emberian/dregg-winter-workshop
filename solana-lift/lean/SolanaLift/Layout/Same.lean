-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Back
import SolanaLift.Layout.Run

/-!
# One run in Solana's present account layout is the same run in the older one

`same_outcome_across_layouts`: an instruction runs a program under two feature sets that differ in `virtual_address_space_adjustments` and `account_data_direct_mapping` alone, off in the one and on in the other. Then the results are
the same, the units left are the same, and when it succeeds the whole transaction is, with every account, what was returned and how much the accounts grew; or, under today's layout,

* the run stops at an address that is in no region (`Leaves`): past the end of an account's data where nothing may grow, between two accounts, or in the data of an account that the program may not change;
* the transaction's accounts have grown as much as they may (`maxAccountsDataAllocationsExceeded`);
* the run comes to one of the calls that are left out (`Meets`): those that invoke another program, and those of curves and big numbers, whose results' sizes are not proved here.

So a success today is a success in the older layout, without more being asked (`success_is_the_older_success`).

The program has no gaps between the frames of its stack, as sBPF v1 and later have it: v0's frames move with `virtual_address_space_adjustments`, and a program sees where they are.
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false

/-- `f` and `f'` differ in the layout alone: `f` has the accounts in one copied buffer, `f'` hands them over as regions of their own. -/
structure Layouts (f f' : FeatureSet) : Prop where
  older : f.active .virtual_address_space_adjustments = false
  regions : f'.active .virtual_address_space_adjustments = true
  direct : f'.active .account_data_direct_mapping = true
  rest : ∀ x, x ≠ .virtual_address_space_adjustments → x ≠ .account_data_direct_mapping → f.active x = f'.active x

section
variable {f f' : FeatureSet}

theorem Layouts.registered (F : Layouts f f') (d : Bool) : registeredSyscalls f d = registeredSyscalls f' d := by
  unfold registeredSyscalls
  rw [F.rest .enable_sha512_syscall (by decide) (by decide), F.rest .get_sysvar_syscall_enabled (by decide) (by decide), F.rest .enable_get_epoch_stake_syscall (by decide) (by decide), F.rest .enable_big_mod_exp_syscall (by decide) (by decide)]

theorem Layouts.program (F : Layouts f f') (l : Elf.Loaded) : l.toProgram f = SolanaLift.Layout.older (l.toProgram f') := by
  unfold Elf.Loaded.toProgram SolanaLift.Layout.older
  simp only [F.registered, F.older]

/-! ## The syscalls -/

/-- Those that are the same in both layouts (`Keys`). -/
def alikeNames : List String :=
  ["abort", "sol_panic_", "sol_alloc_free_", "sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey", "sol_log_data", "sol_memcpy_", "sol_memmove_", "sol_memcmp_", "sol_memset_", "sol_sha256", "sol_keccak256", "sol_sha512",
    "sol_create_program_address", "sol_try_find_program_address", "sol_get_clock_sysvar", "sol_get_epoch_schedule_sysvar", "sol_get_rent_sysvar", "sol_get_last_restart_slot", "sol_get_sysvar", "sol_get_epoch_stake", "sol_get_stack_height",
    "sol_get_return_data", "sol_set_return_data"]

/-- The call is one of them. -/
def alike (f : FeatureSet) (key : U32) : Bool := match syscallByKey f false (UInt32.ofNat key.toNat) with | some n => alikeNames.contains n | none => true

theorem alike_table {n : String} (h : n ∈ alikeNames) : ∃ sc, (∀ invoke, Sys.byName? invoke n = some sc) ∧ Alike sc := by
  simp only [alikeNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, fun _ => rfl, Alike.abort⟩
  · exact ⟨_, fun _ => rfl, Alike.panic⟩
  · exact ⟨_, fun _ => rfl, Alike.allocFree⟩
  · exact ⟨_, fun _ => rfl, Alike.log⟩
  · exact ⟨_, fun _ => rfl, Alike.log64⟩
  · exact ⟨_, fun _ => rfl, Alike.logComputeUnits⟩
  · exact ⟨_, fun _ => rfl, Alike.logPubkey⟩
  · exact ⟨_, fun _ => rfl, Alike.logData⟩
  · exact ⟨_, fun _ => rfl, Alike.memcpy⟩
  · exact ⟨_, fun _ => rfl, Alike.memmove⟩
  · exact ⟨_, fun _ => rfl, Alike.memcmp⟩
  · exact ⟨_, fun _ => rfl, Alike.memset⟩
  · exact ⟨_, fun _ => rfl, Alike.sha256⟩
  · exact ⟨_, fun _ => rfl, Alike.keccak256⟩
  · exact ⟨_, fun _ => rfl, Alike.sha512⟩
  · exact ⟨_, fun _ => rfl, Alike.createProgramAddress⟩
  · exact ⟨_, fun _ => rfl, Alike.tryFindProgramAddress⟩
  · exact ⟨_, fun _ => rfl, Alike.getClock⟩
  · exact ⟨_, fun _ => rfl, Alike.getEpochSchedule⟩
  · exact ⟨_, fun _ => rfl, Alike.getRent⟩
  · exact ⟨_, fun _ => rfl, Alike.getLastRestartSlot⟩
  · exact ⟨_, fun _ => rfl, Alike.getSysvar⟩
  · exact ⟨_, fun _ => rfl, Alike.getEpochStake⟩
  · exact ⟨_, fun _ => rfl, Alike.getStackHeight⟩
  · exact ⟨_, fun _ => rfl, Alike.getReturnData⟩
  · exact ⟨_, fun _ => rfl, Alike.setReturnData⟩

/-! ## What goes with the two machines -/

/-- The two contexts and the accounts beside the machines `s` and `t`. -/
structure Beside (lag : Nat) (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (P : Plan) (amb : Nat → Prop) (c c' : InvokeCtx) (s t : VmState) : Prop where
  ctx : CtxSame c c'
  ix : c'.instr = instr
  regs : c'.regions = regions
  worlds : Worlds lag T₀ instr regions amb c.txn c'.txn s.mem t.mem
  cut : Cut P s.mem t.mem

theorem Worlds.step {lag : Nat} {T₀ T T' : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {amb : Nat → Prop} {a b a' b' : Memory} (K : Known T₀ instr regions metas) {c : Chained regions} {ne : 0 < regions.size}
    (W : Worlds lag T₀ instr regions amb T T' a b) (g : Grown b b') (d : a'.resizeDelta = a.resizeDelta) (C : Cut (planOf regions c ne) a' b') : Worlds lag T₀ instr regions amb T T' a' b' := by
  refine ⟨W.tables, d.trans W.delta, W.count.trans g.tally.symm, ?_, fun k x r' hx hr' no => ?_, fun k x r' hx hr' no => ?_, fun j m h x hj f p => ?_⟩
  · have := g.cap (by have := W.cap; unfold maxAccountDataAllocsPerTxn at this; unfold maxAccountDataGrowthPerTxn accSzMax; omega)
    unfold maxAccountDataGrowthPerTxn accSzMax at this; unfold maxAccountDataAllocsPerTxn; omega
  · have hk : k < b.input.size := by rw [← g.count]; exact (Array.getElem?_eq_some_iff.1 hr').1
    obtain ⟨r2, e, -, le, -⟩ := g.parts k _ (Array.getElem?_eq_getElem hk)
    rw [hr'] at e; cases e
    rw [W.plain k x _ hx (Array.getElem?_eq_getElem hk) no] at le
    have := (C.parts k r' hr').fits
    simp only [planOf, hx, Option.map_some, Option.getD_some] at this
    rcases K.table.of_ k x hx with y | ⟨j, m, h, hj, f, e, p, -⟩
    · rw [y.2.2.2.2] at this; omega
    · rw [p.dataOf.2.1] at no; cases no
  · have hk : k < b.input.size := by rw [← g.count]; exact (Array.getElem?_eq_some_iff.1 hr').1
    obtain ⟨r2, e, w, -, -⟩ := g.parts k _ (Array.getElem?_eq_getElem hk)
    rw [hr'] at e; cases e
    exact w.trans (W.headers k x _ hx (Array.getElem?_eq_getElem hk) no)
  · obtain ⟨r, x', hr, hx, w, nw, s⟩ := W.region j m h x hj f p
    obtain ⟨r2, e, w2, le, same⟩ := g.parts _ _ hr
    exact ⟨r2, x', e, hx, w2.trans w, fun no => (same (w2.symm.trans no)).trans (nw (w2.symm.trans no)), Nat.le_trans s le⟩

theorem Tables.returned {L : Nat → Prop} {T T' : TxnCtx} (h : Tables L T T') (r : ReturnData) : Tables L { T with returnData := r } { T' with returnData := r } :=
  ⟨h.keys, rfl, h.stack, h.trace, h.current, h.datas, h.size, h.acct⟩

theorem Worlds.returned {lag : Nat} {T₀ T T' : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {amb : Nat → Prop} {a b : Memory} (W : Worlds lag T₀ instr regions amb T T' a b) (r : ReturnData) :
    Worlds lag T₀ instr regions amb { T with returnData := r } { T' with returnData := r } a b := ⟨W.tables.returned r, W.delta, W.count, W.cap, W.plain, W.headers, W.region⟩

theorem Same.imp {σ τ : Type} {P : Plan} {I J : σ → τ → VmState → VmState → Prop} {x : Outcome σ} {y : Outcome τ} (h : Same P I x y) (w : ∀ e e' s t, I e e' s t → J e e' s t) : Same P J x y := by
  rcases y with ⟨r, t, e'⟩
  cases r with
  | ok u => obtain ⟨s, e, h1, h2, h3⟩ := h; exact ⟨s, e, h1, h2, w _ _ _ _ h3⟩
  | error x => exact h

/-- **A call that invokes nothing** is the same in both. -/
theorem call_same {lag : Nat} {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {c : Chained regions} {ne : 0 < regions.size} {amb : Nat → Prop} (K : Known T₀ instr regions metas) (F : Layouts f f') {m m' : MemCfg}
    (lo : m.lowerRodata = m'.lowerRodata) (ga : m.stackGaps = m'.stackGaps) (ol : m.vasAdjust = false) {invoke invoke' : Invoker} {k : U32} (al : alike f' k = true) {s t : VmState} {e e' : InvokeCtx} (v : VmSame (planOf regions c ne) s t)
    (B : Beside lag T₀ instr regions (planOf regions c ne) amb e e' s t) : Same (planOf regions c ne) (fun x x' u v => Beside lag T₀ instr regions (planOf regions c ne) amb x x' u v ∧ Still e x ∧ Still e' x' ∧ Grown t.mem v.mem) (syscallHandler f m invoke k s e) (syscallHandler f' m' invoke' k t e') := by
  unfold syscallHandler
  unfold alike at al
  rw [show syscallByKey f false (UInt32.ofNat k.toNat) = syscallByKey f' false (UInt32.ofNat k.toNat) by unfold syscallByKey; rw [F.registered]]
  cases hn : syscallByKey f' false (UInt32.ofNat k.toNat) with
  | none => exact Or.inr ⟨s, e, rfl, v⟩
  | some n =>
    rw [hn] at al
    obtain ⟨sc, hb, A⟩ := alike_table (List.contains_iff_mem.1 al)
    dsimp only
    rw [hb invoke, hb invoke']
    dsimp only
    have rg : ∀ i, s.getReg i = t.getReg i := fun i => by unfold Machine.getReg; rw [v.reg]
    have r : Rel (planOf regions c ne) ({ vm := s, ctx := e, memCfg := m } : SysState) ({ vm := t, ctx := e', memCfg := m' } : SysState) := ⟨v.reg, v.pc, v.frames, v.cu, v.mem, lo, ga, ol, B.ctx⟩
    have h := A (planOf regions c ne) (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat _ _ r
    have e1 : Sys.invoke sc ({ vm := s, ctx := e, memCfg := m } : SysState) = Cpi.exec (sc (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat) ({ vm := s, ctx := e, memCfg := m } : SysState) := by
      unfold Sys.invoke; simp only [rg]
    have e2 : Sys.invoke sc ({ vm := t, ctx := e', memCfg := m' } : SysState) = Cpi.exec (sc (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat) ({ vm := t, ctx := e', memCfg := m' } : SysState) := rfl
    rw [e1, e2]
    rcases hy : Cpi.exec (sc (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat) ({ vm := t, ctx := e', memCfg := m' } : SysState) with ⟨x, t'⟩
    rw [hy] at h
    cases x with
    | error x =>
      rcases h with h | ⟨s', h, r'⟩
      · refine Or.inl ?_
        cases x with
        | gap g => exact h.elim
        | failed y => cases y <;> first | exact trivial | exact h.elim
      · rw [h]; exact Or.inr ⟨_, _, rfl, ⟨r'.reg, r'.pc, r'.frames, r'.cu, r'.mem⟩⟩
    | ok u =>
      obtain ⟨u', s', h, r', st, -⟩ := h
      rw [h]
      refine ⟨_, _, rfl, ⟨r'.reg, r'.pc, r'.frames, r'.cu, r'.mem⟩, ⟨r'.ctx, ?_, ?_, ?_, r'.mem⟩, st.sctx, st.tctx, st.grown⟩
      · obtain ⟨_, _, h⟩ := st.tctx; rw [h]; exact B.ix
      · obtain ⟨_, _, h⟩ := st.tctx; rw [h]; exact B.regs
      · have W := B.worlds.step K st.grown st.delta r'.mem
        have rd := r'.ctx.returnData
        obtain ⟨_, x1, h1⟩ := st.sctx; obtain ⟨_, x2, h2⟩ := st.tctx
        rw [h1, h2] at rd ⊢
        obtain rfl : x1 = x2 := rd
        exact W.returned x1

-- To see whether `Same` takes another argument is to look a call up in the table, by its hash.
attribute [local irreducible] syscallHandler

/-- Of a program's calls each is the same in both, or one of those that are left out. -/
theorem calls_same {lag : Nat} {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} (K : Known T₀ instr regions metas) (F : Layouts f f') {l : Elf.Loaded} {c : Chained regions} {ne : 0 < regions.size} {invoke invoke' : Invoker}
    (v : l.version.stackFrameGaps = false) (k : U32) (s t : VmState) (e e' : InvokeCtx) (sm : VmSame (planOf regions c ne) s t) (B : Beside lag T₀ instr regions (planOf regions c ne) (fun _ => False) e e' s t) :
    alike f' k = false ∨ Same (planOf regions c ne) (Beside lag T₀ instr regions (planOf regions c ne) fun _ => False) (syscallHandler f (l.toProgram f).memCfg invoke k s e) (syscallHandler f' (l.toProgram f').memCfg invoke' k t e') := by
  have pr := F.program l
  have v' : (l.toProgram f').version.stackFrameGaps = false := v
  cases al : alike f' k with
  | false => exact .inl rfl
  | true =>
    refine .inr ((call_same K F ?_ ?_ ?_ al sm B).imp fun _ _ _ _ h => h.1)
    · rw [pr]; rfl
    · rw [pr]; simp only [older, Program.memCfg, Program.stackGaps, v', Bool.false_and]
    · rw [pr]; rfl

/-! ## The instruction -/

/-- The machine that the runtime starts for the program, with `cu` units. -/
def startVm (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (rp : ReadyProgram) (sr : Serialized) : VmState :=
  rp.program.initState cu { rodata := rp.loaded.image.extract 0 rp.loaded.rodataSz, stack := Bytes.zeros stackMax, heap := Bytes.zeros env.heapSize, input := sr.inputRegions t instr, resizeDelta := t.resizeDelta }
    (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0))

/-- What the syscalls see at first. -/
def startCtx (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (sr : Serialized) : InvokeCtx :=
  { features := env.features, txn := t, instr, isDeprecated := false, sysvars := env.sysvars, epochStakes := env.epochStakes, accMetas := sr.metas, regions := sr.regions }

/-- The run stops at an address that is in no region. -/
def Leaves (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (rp : ReadyProgram) : Prop :=
  ∃ sr h v c, serializeParameters (.ofFeatures env.features) t instr false = .ok sr ∧
    run rp.program (syscallHandler env.features rp.program.memCfg invoke) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr) = ⟨.error h, v, c⟩ ∧ StopStrays h

/-- The run comes to a call of which `E` holds. -/
def Reaches (E : U32 → VmState → InvokeCtx → Prop) (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (rp : ReadyProgram) : Prop :=
  ∃ sr, serializeParameters (.ofFeatures env.features) t instr false = .ok sr ∧
    Meets rp.program (syscallHandler env.features rp.program.memCfg invoke) E (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr)

/-- The instruction can be laid out: it has a program, no more accounts than there may be, and all of them are there. -/
structure Ready (t : TxnCtx) (instr : InstrInfo) : Prop where
  count : instr.accounts.size ≤ maxInstrAccounts
  program : ∃ pk, t.programKey? instr = some pk
  there : Resolves t instr
  few : ∀ j, j < instr.accounts.size → idxOf instr j < 256
  /-- What the transaction's accounts grew by before is within the limit. -/
  grown : t.resizeDelta ≤ maxAccountDataAllocsPerTxn

/-- The outcomes of an instruction, but for what a failed one leaves in its accounts, which nobody sees: the transaction is undone. -/
def SameOutcome (o o' : InstrOutcome) : Prop := o.result = o'.result ∧ o.cu = o'.cu ∧ (o'.result = .ok () → o.txn = o'.txn)

theorem tables_eq {T T' : TxnCtx} (h : Tables (fun _ => False) T T') (d : T.resizeDelta = T'.resizeDelta) : T = T' := by
  have a : T.accounts = T'.accounts := by
    apply Array.ext h.size
    intro i h1 h2
    obtain ⟨g1, g2, g3, g4⟩ := h.acct i _ _ (Array.getElem?_eq_getElem h1) (Array.getElem?_eq_getElem h2)
    replace g4 := g4 id
    generalize T.accounts[i] = x at *; generalize T'.accounts[i] = y at *
    cases x; cases y; simp only at g1 g2 g3 g4; subst g1; subst g2; subst g3; subst g4; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h
  cases T; cases T'
  simp only at h1 h2 h3 h4 h5 h6 a d
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst a; subst d; rfl

/-- What the runtime has when it took over what the program left: `T` is the older table before that, `T'` today's when the runtime looked, and `U` and `U'` the tables afterwards. -/
structure Taken (lag : Nat) (instr : InstrInfo) (amb : Nat → Prop) (T T' U U' : TxnCtx) : Prop where
  tables : Tables amb U U'
  slack : U.resizeDelta + lag = U'.resizeDelta
  cap : U'.resizeDelta ≤ maxAccountDataAllocsPerTxn
  kin : Kin T' U'
  tame : ∀ (k : Nat) (x y : Account), T'.accounts[k]? = some x → U'.accounts[k]? = some y → Tame (T'.programKey? instr) (Writes instr k) x y
  /-- The older runtime changes no account that the instruction does not name. -/
  rest : ∀ k, (∀ j, j < instr.accounts.size → Fresh instr j → idxOf instr j ≠ k) → U.accounts[k]? = T.accounts[k]?

/-- **What the program left is taken over the same**, when it returned zero. -/
theorem back_same {lag : Nat} {amb : Nat → Prop} {t T T' : TxnCtx} {instr : InstrInfo} {metas : Array AccMeta} {sr sr' : Serialized} {c : Chained sr'.regions} {ne : 0 < sr'.regions.size} (K : Known t instr sr'.regions metas) (F : Layouts f f') (res : Resolves t instr)
    {S : Shape} {L : ByteArray} (M : MappedOk t instr L S sr') (hr : sr.regions = #[wholeRegion sr.buffer.size]) (hs : sr.buffer.size = L.size)
    (hp : ∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j) (hp' : ∀ j, j < instr.accounts.size → sr'.preLens.getD j 0 = legacyPreLen t instr j) {a b : Memory} (C : Cut (planOf sr'.regions c ne) a b)
    (en : (planOf sr'.regions c ne).end_ = L.size) (W : Worlds lag t instr sr'.regions amb T T' a b) (away : ∀ j, j < instr.accounts.size → ¬ amb (idxOf instr j)) :
    let o := deserializeParameters (.ofFeatures f) (pullAccounts sr.regions instr T a) instr false sr.preLens (sr.bufferAfter a.input)
    let o' := deserializeParameters (.ofFeatures f') (pullAccounts sr'.regions instr T' b) instr false sr'.preLens (sr'.bufferAfter b.input)
    o'.1 = .error .maxAccountsDataAllocationsExceeded ∨ (o.1 = o'.1 ∧ (o'.1 = .ok () → Taken lag instr amb T (pullAccounts sr'.regions instr T' b) o.2 o'.2)) := by
  intro o o'
  have n : sr'.regions.size = b.input.size := C.count.symm
  have pulled := W.pulled K n
  have P := W.pull K n away
  have pa : pullAccounts sr.regions instr T a = T := by
    unfold pullAccounts
    rw [hr, C.one, ← Array.foldl_toList, show (#[wholeRegion sr.buffer.size].zip #[(planOf sr'.regions c ne).whole (a.bytes (.input 0))]).toList = [(wholeRegion sr.buffer.size, (planOf sr'.regions c ne).whole (a.bytes (.input 0)))] by simp]
    show { T with resizeDelta := a.resizeDelta } = T
    rw [W.delta]
  have ba : sr.bufferAfter a.input = a.bytes (.input 0) := by rw [C.one]; exact after_whole hr (by rw [C.long, en, hs]) _ rfl
  obtain ⟨cs, cg⟩ := after_get K rfl (fun k d hk e => by obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hk; exact (M.regs k hi).inbuf e) n W.plain
  -- What is known of each account's two regions.
  have here : ∀ j, j < instr.accounts.size → Fresh instr j → ∃ m h d r rh, Placed t instr sr'.regions j m h d ∧ b.input[m + 1]? = some r ∧ b.input[m]? = some rh ∧ rh.data.size = h.regionSz ∧
      (pullAccounts sr'.regions instr T' b).accounts[idxOf instr j]? = some (acctOf (pullAccounts sr'.regions instr T' b) instr j) ∧ (acctOf (pullAccounts sr'.regions instr T' b) instr j).data = r.data := fun j hj fj => by
    obtain ⟨m, h, d, p, -⟩ := K.table.placed j hj fj
    obtain ⟨r, a', x1, x2, -⟩ := W.region j m h d hj fj p
    have y := pulled.done j m h d r a' hj fj p x1 x2
    rw [ite_eq_left (Array.getElem?_eq_some_iff.1 p.data).1] at y
    have hm : m < b.input.size := by have := (Array.getElem?_eq_some_iff.1 x1).1; omega
    refine ⟨m, h, d, r, _, p, x1, Array.getElem?_eq_getElem hm, W.plain m h _ p.head (Array.getElem?_eq_getElem hm) p.headBuf.2.1, ?_, ?_⟩
    · rw [get_acct y]; exact y
    · rw [get_acct y]
  have pat : ∀ {k : Nat} {d : RegionDesc}, sr'.regions[k]? = some d → (planOf sr'.regions c ne).at_ k = d.vaddrOffset ∧ (planOf sr'.regions c ne).room k = d.addressSpaceReserved := fun h => by simp only [planOf, h, Option.map_some, Option.getD_some, and_self]
  have E : Ended t instr (fun j => (acctOf (pullAccounts sr'.regions instr T' b) instr j).data) (a.bytes (.input 0)) (sr'.bufferAfter b.input) := by
    refine ⟨fun j hj fj o ho => ?_, fun j hj fj => ?_, fun j hj fj => ?_, fun j hj fj q hq => ?_⟩
    · obtain ⟨m, h, d, r, rh, p, x1, x2, x3, -⟩ := here j hj fj
      have q := p.headAt
      have := cg m h rh p.head x2 p.headBuf.1 (compact instr j + o - h.bufOff) (by omega)
      rw [show h.bufOff + (compact instr j + o - h.bufOff) = compact instr j + o by omega] at this
      rw [this, ← (C.parts m rh x2).same _ (by omega), (pat p.head).1]
      congr 1; omega
    · obtain ⟨m, h, d, r, rh, p, x1, x2, x3, -⟩ := here j hj fj
      have q := p.headAt
      have := (M.regs m (Array.getElem?_eq_some_iff.1 p.head).1).inbuf (by have := p.headBuf.1; obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.1 p.head; rw [e]; exact this)
      obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.1 p.head
      rw [e] at this
      rw [cs]; omega
    · obtain ⟨m, h, d, r, rh, p, x1, x2, x3, -⟩ := here j hj fj
      have := (planOf sr'.regions c ne).le_end (i := m + 1) (Array.getElem?_eq_some_iff.1 p.data).1
      rw [(pat p.data).1, (pat p.data).2, p.dataAt.1, p.dataAt.2.2] at this
      rw [C.long]; omega
    · obtain ⟨m, h, d, r, rh, p, x1, x2, x3, x4, x5⟩ := here j hj fj
      have le := (planOf sr'.regions c ne).le_end (i := m + 1) (Array.getElem?_eq_some_iff.1 p.data).1
      have pt := C.parts (m + 1) r x1
      rw [(pat p.data).1, (pat p.data).2, p.dataAt.1, p.dataAt.2.2] at le
      have s1 := pt.same; have s2 := pt.zero
      rw [(pat p.data).1, p.dataAt.1] at s1 s2
      rw [(pat p.data).2, p.dataAt.2.2] at s2
      rw [x5]
      have lg := C.long
      apply Cpi.ba_ext
      · rw [sized_size, ByteArray.size_extract]; omega
      · intro k hk
        rw [ByteArray.size_extract] at hk
        rw [Cpi.get_extract _ _ _ _ (by omega)]
        unfold sized
        by_cases c : k < r.data.size
        · rw [Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract, Path.zeros_size]; omega), ite_eq_left (by simp only [ByteArray.size_extract]; omega), Cpi.get_extract _ _ _ _ (by omega), Nat.zero_add]
          exact s1 k c
        · rw [Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract, Path.zeros_size]; omega), ite_eq_right (by simp only [ByteArray.size_extract]; omega), Cpi.get_zeros]
          exact s2 k (by omega) (by omega)
  have G : Reading lag instr sr'.regions T (pullAccounts sr'.regions instr T' b) (Loose amb instr T') (fun j => (acctOf (pullAccounts sr'.regions instr T' b) instr j).data) 0 #[] T (pullAccounts sr'.regions instr T' b) := by
    refine ⟨?_, fun k => ⟨fun h => by simp at h, fun ⟨j, h, _⟩ => absurd h (Nat.not_lt_zero j)⟩, fun j _ hj fj => ?_, fun _ _ => ⟨rfl, rfl⟩, .refl _, fun k x y hx hy => by rw [hx] at hy; cases hy; exact .refl _ _ _⟩
    · have : (fun k => Loose amb instr T' k ∧ ¬ k ∈ (#[] : Array Nat)) = Loose amb instr T' := by funext k; simp
      rw [this]; exact P
    · obtain ⟨m, h, d, r, rh, p, x1, x2, x3, x4, x5⟩ := here j hj fj
      exact ⟨_, x4, rfl⟩
  have key := read_all K (cfg := .ofFeatures f) (cfg' := .ofFeatures f') F.older F.regions F.direct res E hp hp' G
  have oe : o = (Deserialize.abiV1 (.ofFeatures f) instr sr.preLens (a.bytes (.input 0))).run T := by
    show deserializeParameters _ _ _ _ _ _ = _
    rw [pa, ba]; rfl
  have oe' : o' = (Deserialize.abiV1 (.ofFeatures f') instr sr'.preLens (sr'.bufferAfter b.input)).run (pullAccounts sr'.regions instr T' b) := rfl
  unfold Two at key
  rw [← oe'] at key
  rcases ho : o' with ⟨x, U'⟩
  rw [ho] at key
  cases x with
  | error e =>
    rcases key with rfl | ⟨U, h⟩
    · exact .inl rfl
    · rw [oe, h]; exact .inr ⟨rfl, fun h => by cases h⟩
  | ok u =>
    obtain ⟨u', U, h, seen, R⟩ := key
    rw [oe, h]
    refine .inr ⟨rfl, fun _ => ?_⟩
    have Q := R.pair
    have all_ : ∀ j, j < instr.accounts.size → Fresh instr j → ¬ (Loose amb instr T' (idxOf instr j) ∧ ¬ idxOf instr j ∈ seen) := fun j hj fj h => h.2 ((R.seen _).2 ⟨j, hj, fj, rfl⟩)
    refine ⟨Q.same.weaken fun k x x' _ _ l => .inl ?_, ?_, Q.cap, R.kin, R.tame, fun k no => (R.rest k fun m => ?_).2⟩
    · rcases l.1 with h | ⟨j, hj, fj, rfl, -⟩
      · exact h
      · exact (all_ j hj fj l).elim
    · have := Q.count
      have sm : tableSum instr sr'.regions U = tableSum instr sr'.regions U' := by
        unfold tableSum; congr 1; refine List.map_congr_left fun d hd => ?_
        cases hc : d.account with
        | none => rfl
        | some j =>
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
          rw [Array.getElem?_toList] at hk
          rcases K.table.of_ k d hk with y | ⟨j', m, h', hj, fj, -, p, -⟩
          · rw [y.2.1] at hc; cases hc
          · obtain rfl : j' = j := by have := p.dataOf.2.1; rw [hc] at this; exact (Option.some.inj this).symm
            obtain ⟨x', hx'⟩ := Q.there j' hj fj
            obtain ⟨x, hx⟩ := Q.same.get hx'
            dsimp only
            rw [get_acct hx, get_acct hx', (Q.same.acct _ _ _ hx hx').2.2.2 (all_ j' hj fj)]
      show U.resizeDelta + (lag : Int) = U'.resizeDelta
      omega
    · obtain ⟨j, hj, fj, e⟩ := (R.seen k).1 m
      exact no j hj fj e

/-- What the older loader's loop has when it comes to place `i`. -/
structure Notes (t : TxnCtx) (instr : InstrInfo) (i : Nat) (st : Serialize.St × Array AccMeta × Array Nat) : Prop where
  none_ : st.1.regions = #[]
  start : st.1.regionStart = 0
  buf : st.1.buf = legacyPre t instr i
  size : st.2.1.size = instr.accounts.size
  notes : ∀ j, j < i → Fresh instr j → st.2.1.getD j default = noted t instr j none
  again : ∀ j e, j < i → Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default) = some e → st.2.1.getD j default = st.2.1.getD e default

theorem older_notes {t : TxnCtx} {instr : InstrInfo} {cfg : SerializeCfg} (hc : cfg.vasAdjust = false) (pk : Pubkey) (count : instr.accounts.size ≤ maxInstrAccounts) (prog : t.programKey? instr = some pk) (res : Resolves t instr) :
    ∃ sr, serializeParameters cfg t instr false = .ok sr ∧ sr.metas.size = instr.accounts.size ∧ (∀ j, j < instr.accounts.size → Fresh instr j → sr.metas.getD j default = noted t instr j none) ∧
      ∀ j e, j < instr.accounts.size → Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default) = some e → sr.metas.getD j default = sr.metas.getD e default := by
  simp only [serializeParameters, Serialize.run, prog, Nat.not_lt.2 count, ite_false]
  unfold Serialize.writeParameters
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, hc, Serialize.writeAccount, ite_true]
  refine forIn_range_bind (Notes t instr) _ _ _ _ _ ?_ ?_ ?_
  · rintro i ⟨s, metas, pre⟩ hi ⟨n0, st, bf, sz, nt, ag⟩
    dsimp only at n0 st bf sz nt ag
    have hms : i < metas.size := by omega
    cases hdu : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
    | some first =>
      obtain ⟨hfi, -, hff⟩ := duplicateOf_first instr.accounts i first hdu
      refine ⟨_, rfl, n0, st, ?_, by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact sz, fun j hj f => ?_, fun j e hj hd => ?_⟩
      · show s.buf ++ _ = _
        rw [bf, legacyPre_succ]; simp only [legacyRecord, hdu]
      · have ne : i ≠ j := fun e => by subst e; cases hdu.symm.trans f
        dsimp only
        rw [getD_set' _ _ _ _ _ hms, ite_eq_right ne]; exact nt j (by omega) f
      · dsimp only
        rw [getD_set' _ _ _ _ _ hms, getD_set' _ _ _ _ _ hms]
        by_cases c : i = j
        · subst c
          rw [hdu] at hd; cases hd
          rw [ite_eq_left rfl, ite_eq_right (by omega)]
        · have := (duplicateOf_first instr.accounts j e hd).1
          rw [ite_eq_right c, ite_eq_right (by omega)]; exact ag j e (by omega) hd
    | none =>
      obtain ⟨ha, hk⟩ := res i hi hdu
      obtain ⟨acc, ha⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
      simp only [ha, hk]
      have va : s.vaddr = inputRegionStart.toNat + near t instr i := by
        unfold Serialize.St.vaddr Serialize.St.regionsEnd near; rw [n0, st, bf]; simp
      have ea : acctOf t instr i = acc := by simp only [acctOf, idxOf, ha, Option.getD_some]
      refine ⟨_, rfl, n0, st, ?_, by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact sz, fun j hj f => ?_, fun j e hj hd => ?_⟩
      · show s.buf ++ _ ++ _ ++ _ ++ _ = _
        rw [bf, legacyPre_succ]; simp only [legacyRecord, hdu, ha, hk, Option.getD_some, ByteArray.append_assoc]
      · dsimp only
        rw [getD_set' _ _ _ _ _ hms]
        by_cases c : i = j
        · subst c
          rw [ite_eq_left rfl]
          unfold noted; rw [va, ea]
        · rw [ite_eq_right c]; exact nt j (by omega) f
      · have ne : i ≠ j := fun c => by subst c; cases hd.symm.trans hdu
        have := (duplicateOf_first instr.accounts j e hd).1
        dsimp only
        rw [getD_set' _ _ _ _ _ hms, getD_set' _ _ _ _ _ hms, ite_eq_right ne, ite_eq_right (by omega)]
        exact ag j e (by omega) hd
  · refine ⟨rfl, rfl, ?_, by simp, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
    show ByteArray.empty ++ _ = _
    simp only [legacyPre, legacyRecords, ByteArray.append_empty, ByteArray.empty_append]
  · rintro ⟨s, metas, pre⟩ ⟨n0, st, bf, sz, nt, ag⟩
    by_cases hp : cfg.directAccountPointers = true
    · simp only [hp, ite_true]
      exact forIn_range_bind (fun _ _ => True) _ _ _ _ _ (fun _ _ _ _ => ⟨_, rfl, trivial⟩) trivial fun _ _ => ⟨_, rfl, sz, nt, ag⟩
    · simp only [hp]
      exact ⟨_, rfl, sz, nt, ag⟩

/-- **The older serialization**: one region, which has the whole buffer, and the accounts noted as today but for their regions. -/
theorem noted_same {t : TxnCtx} {instr : InstrInfo} (F : Layouts f f') {pk : Pubkey} (count : instr.accounts.size ≤ maxInstrAccounts) (prog : t.programKey? instr = some pk) (res : Resolves t instr) {regions : Array RegionDesc} {metas : Array AccMeta}
    (T : Table t instr instr.accounts.size regions metas) : ∃ sr, serializeParameters (.ofFeatures f) t instr false = .ok sr ∧ sr.inputRegions t instr = #[wholeInput sr.buffer] ∧ sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.buffer = legacyBuf (.ofFeatures f') t instr pk ∧ sr.instrDataAddr = inputRegionStart.toNat + (8 + (legacyRecords t instr instr.accounts.size).size + 8) ∧ (∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j) ∧
      sr.metas = metas.map fun m => { m with regionIdx := none } := by
  obtain ⟨sr, ok, inp, regs, buf, addr, -, pre⟩ := serialize_legacy (.ofFeatures f) F.older t instr pk count prog res
  obtain ⟨sr₂, ok₂, sz, nt, ag⟩ := older_notes (cfg := .ofFeatures f) F.older pk count prog res
  obtain rfl : sr₂ = sr := by rw [ok] at ok₂; exact (Except.ok.inj ok₂).symm
  refine ⟨sr₂, ok, inp, regs, ?_, addr, pre, ?_⟩
  · rw [buf]; unfold legacyBuf
    rw [show (SerializeCfg.ofFeatures f).directAccountPointers = (SerializeCfg.ofFeatures f').directAccountPointers from F.rest _ (by decide) (by decide)]
  · have fresh : ∀ j, j < instr.accounts.size → Fresh instr j → sr₂.metas.getD j default = { metas.getD j default with regionIdx := none } := fun j hj f => by
      obtain ⟨m, _, _, -, q⟩ := T.placed j hj f
      rw [nt j hj f, q]; rfl
    apply Array.ext (by rw [Array.size_map, sz, T.size])
    intro j h1 h2
    have hj : j < instr.accounts.size := by omega
    have hj' : j < metas.size := by rw [T.size]; exact hj
    have e : sr₂.metas.getD j default = { metas.getD j default with regionIdx := none } := by
      cases hd : Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default) with
      | none => exact fresh j hj hd
      | some e =>
        obtain ⟨_, h2, h3⟩ := duplicateOf_first instr.accounts j e hd
        rw [ag j e hj hd, T.again j e hj hd]; exact fresh e h2 h3
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem hj'] using e

/-- What the runtime makes of a run that ended. -/
def concluded (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (sr : Serialized) (out : Outcome InvokeCtx) : InstrOutcome :=
  match out.status with
  | .ok () => bpfReturn (.ofFeatures env.features) sr out.env.txn instr false out.vm
  | .error (.gap g) => { txn := t, cu := out.vm.cu, result := .gap g }
  | .error (.failed flt) =>
    let t := pullAccounts sr.regions instr out.env.txn out.vm.mem
    let isSyscallErr := match flt with | .syscallError _ => true | _ => false
    let cu := if env.features.active .deplete_cu_meter_on_vm_failure && !isSyscallErr then 0 else out.vm.cu
    let av : Option (Nat × Nat × Bool) := match flt with
      | .accessViolation v n st => some (v.toNat, n, st)
      | .syscallError (.accessViolation v n st) => some (v, n, st)
      | _ => none
    match (if (SerializeCfg.ofFeatures env.features).vasAdjust then av.bind fun (v, n, st) => remapAccessViolation sr t instr false v n st else none) with
    | some e => { txn := t, cu, result := .fail e }
    | none => match flt with
      | .syscallError (.instr e) => { txn := t, cu, result := .fail e }
      | _ => { txn := t, cu, result := .fail .programFailedToComplete }

theorem execute_eq (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (rp : ReadyProgram) {sr : Serialized} (ok : serializeParameters (.ofFeatures env.features) t instr false = .ok sr) :
    bpfExecute invoke env t instr cu rp false = if heapCost env.heapSize > cu then { txn := t, cu := 0, result := .fail .programEnvironmentSetupFailure } else if env.heapSize > heapMax then
      { txn := t, cu := cu - heapCost env.heapSize, result := .fail .programEnvironmentSetupFailure } else
      concluded env t instr sr (run rp.program (syscallHandler env.features rp.program.memCfg invoke) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr)) := by
  unfold bpfExecute
  simp only [ok, Id.run, pure_bind]
  split
  · rfl
  · split
    · rfl
    · change _ = concluded env t instr sr (run rp.program (syscallHandler env.features rp.program.memCfg invoke) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr))
      unfold concluded startVm startCtx
      generalize run rp.program _ _ _ = out
      rcases out with ⟨st, vm, c⟩
      cases st with
      | ok u => rfl
      | error h =>
        cases h with
        | gap g => rfl
        | failed x =>
          dsimp only
          generalize (SerializeCfg.ofFeatures env.features).vasAdjust = b
          generalize pullAccounts sr.regions instr c.txn vm.mem = U
          cases b with
          | false => cases x <;> first | rfl | (rename_i y; cases y <;> rfl)
          | true =>
            cases x with
            | accessViolation v n st =>
              dsimp only [↓reduceIte, Option.bind_some]
              generalize remapAccessViolation sr U instr false v.toNat n st = o
              cases o <;> rfl
            | syscallError y =>
              cases y with
              | accessViolation v n st =>
                dsimp only [↓reduceIte, Option.bind_some]
                generalize remapAccessViolation sr U instr false v n st = o
                cases o <;> rfl
              | _ => rfl
            | _ => rfl

theorem failed_same {env env' : ExecEnv} (dep : env.features.active .deplete_cu_meter_on_vm_failure = env'.features.active .deplete_cu_meter_on_vm_failure) {t : TxnCtx} {instr : InstrInfo} {sr sr' : Serialized} {x : Fault} {vm vm' : VmState}
    {c c' : InvokeCtx} (cu : vm.cu = vm'.cu) (no : ¬ FaultStrays x) : SameOutcome (concluded env t instr sr ⟨.error (.failed x), vm, c⟩) (concluded env' t instr sr' ⟨.error (.failed x), vm', c'⟩) := by
  have none_ : ∀ (b : Bool) (g : Nat × Nat × Bool → Option InstrError), (if b then (none : Option (Nat × Nat × Bool)).bind g else none) = none := fun b _ => by cases b <;> rfl
  unfold concluded
  cases x with
  | accessViolation => exact (no trivial).elim
  | syscallError y =>
    cases y with
    | accessViolation => exact (no trivial).elim
    | _ => simp only [none_, dep, cu]; exact ⟨rfl, rfl, fun h => by cases h⟩
  | _ => simp only [none_, dep, cu]; exact ⟨rfl, rfl, fun h => by cases h⟩

/-- **When a program begins**, its regions have what the accounts have. The older table `T` may be that of a program that another invoked: it has older data for the accounts in `L`, which are not this program's, and counts less growth. -/
theorem start_worlds {lag : Nat} {L : Nat → Prop} {T T' : TxnCtx} {instr : InstrInfo} {sr : Serialized} {B : ByteArray} {S : Shape} (Tb : Table T' instr instr.accounts.size sr.regions sr.metas) (M : MappedOk T' instr B S sr) (res : Resolves T' instr)
    (tb : Tables L T T') (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j)) (behind : T.resizeDelta + lag = T'.resizeDelta)
    (grew : T'.resizeDelta ≤ maxAccountDataAllocsPerTxn) {a b : Memory} (ha : a.resizeDelta = T.resizeDelta) (hb : b.input = sr.inputRegions T' instr) (hd : b.resizeDelta = T'.resizeDelta) : Worlds lag T' instr sr.regions L T T' a b := by
  have there : ∀ j m h d, j < instr.accounts.size → Fresh instr j → Placed T' instr sr.regions j m h d → ∃ (r : InputRegion) (x x' : Account), b.input[m + 1]? = some r ∧ T.accounts[idxOf instr j]? = some x ∧ T'.accounts[idxOf instr j]? = some x' ∧
      r.writable = (T'.canDataBeChanged instr j).isOk ∧ r.data = x'.data ∧ x.data = x'.data := fun j m h d hj f p => by
    obtain ⟨hk, e⟩ := Array.getElem?_eq_some_iff.1 p.data
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 (res j hj f).1
    have hx' : T'.accounts[idxOf instr j]? = some x' := hx'
    obtain ⟨x, hx⟩ := tb.get hx'
    have ia : T'.instrAccount? instr j = some x' := instrAccount_of hj hx'
    refine ⟨_, x, x', by rw [hb]; simp only [Serialized.inputRegions, Array.getElem?_map, p.data, Option.map_some]; rfl, hx, hx', p.dataOf.2.2, ?_, (tb.acct _ _ _ hx hx').2.2.2 (away j hj)⟩
    simp only [p.dataOf.1, p.dataOf.2.1, Option.bind_some, ia, ite_true]
  refine ⟨tb.weaken fun _ _ _ _ _ l => .inl (.inl l), ha, ?_, by rw [hd]; exact grew, fun k d r h1 h2 no => ?_, fun k d r h1 h2 no => ?_, fun j m h d hj f p => ?_⟩
  · have : tableSum instr sr.regions T = total b := by
      unfold tableSum total
      congr 1
      rw [hb]
      apply List.ext_getElem? fun k => ?_
      simp only [List.getElem?_map, Array.getElem?_toList]
      cases hd : sr.regions[k]? with
      | none =>
        rw [Array.getElem?_eq_none (xs := sr.inputRegions T' instr) (by have := Array.getElem?_eq_none_iff.1 hd; simpa [Serialized.inputRegions] using this)]; rfl
      | some d =>
        have hk := (Array.getElem?_eq_some_iff.1 hd).1
        rcases Tb.of_ k d hd with x | ⟨j, m, h, hj, f, e, p, -⟩
        · have hk' : k < (sr.inputRegions T' instr).size := by simpa [Serialized.inputRegions] using hk
          rw [Array.getElem?_eq_getElem hk']
          simp only [Option.map_some, x.2.1, Option.some.injEq]
          rw [(inputRegions_get sr T' instr k hk').2.1, (M.regs k hk).size]
          obtain ⟨_, e⟩ := Array.getElem?_eq_some_iff.1 hd; rw [e]
        · obtain ⟨r, a, a', g1, g2, g2', -, g3, g4⟩ := there j m h d hj f p
          rw [hb] at g1
          rw [e, g1]
          simp only [Option.map_some, p.dataOf.2.1, Option.some.injEq]
          show (acctOf T instr j).data.size = _
          rw [get_acct g2, g3, g4]
    rw [this, hd]; omega
  · have hk := (Array.getElem?_eq_some_iff.1 h1).1
    rw [hb] at h2
    obtain ⟨hk', e⟩ := Array.getElem?_eq_some_iff.1 h2
    rw [← e, (inputRegions_get sr T' instr k hk').2.1, (M.regs k hk).size]
    obtain ⟨_, e⟩ := Array.getElem?_eq_some_iff.1 h1; rw [e]
  · rw [hb] at h2
    obtain ⟨hk', e⟩ := Array.getElem?_eq_some_iff.1 h2
    obtain ⟨_, e'⟩ := Array.getElem?_eq_some_iff.1 h1
    rw [← e, (inputRegions_get sr T' instr k hk').2.2.2, e']
    rcases Tb.of_ k d h1 with x | ⟨_, _, _, _, _, _, p, -⟩
    · exact x.2.2.1
    · rw [p.dataOf.2.1] at no; cases no
  · obtain ⟨r, x, x', g1, g2, g2', g3, g4, g5⟩ := there j m h d hj f p
    refine ⟨r, x', g1, g2', g3, fun _ => g4, ?_⟩
    rw [get_acct g2, g4, g5]; exact Nat.le_refl _

/-- **One run in Solana's present account layout is the same run in the older one**, or it leaves its accounts, or the transaction's accounts grew as much as they may, or it makes one of the calls that are left out. -/
theorem same_outcome_across_layouts {invoke invoke' : Invoker} {env : ExecEnv} (F : Layouts env.features f') {t : TxnCtx} {instr : InstrInfo} (R : Ready t instr) (cu : Nat) {l : Elf.Loaded} (v : l.version.stackFrameGaps = false) :
    let now : ExecEnv := { env with features := f' }
    let rp : ReadyProgram := ⟨l, l.toProgram f'⟩
    Leaves invoke' now t instr cu rp ∨ (bpfExecute invoke' now t instr cu rp false).result = .fail .maxAccountsDataAllocationsExceeded ∨ Reaches (fun k _ _ => alike f' k = false) invoke' now t instr cu rp ∨
      SameOutcome (bpfExecute invoke env t instr cu ⟨l, l.toProgram env.features⟩ false) (bpfExecute invoke' now t instr cu rp false) := by
  intro now rp
  obtain ⟨count, ⟨pk, prog⟩, res, few, grew⟩ := R
  obtain ⟨sr', ok', M, addr', -, pre'⟩ := serialize_mapped (.ofFeatures f') F.regions F.direct t instr pk count prog res
  obtain ⟨sr₂, ok₂, T, -⟩ := serialize_places (.ofFeatures f') F.regions F.direct pk count prog res
  obtain rfl : sr₂ = sr' := by rw [ok'] at ok₂; exact (Except.ok.inj ok₂).symm
  obtain ⟨sr, ok, inp, regs, buf, addr, pre, mets⟩ := noted_same F count prog res T
  have K : Known t instr sr₂.regions sr₂.metas := ⟨T, few⟩
  have r2 : env.features.active .provide_instruction_data_offset_in_vm_r2 = f'.active .provide_instruction_data_offset_in_vm_r2 := F.rest _ (by decide) (by decide)
  have dep : env.features.active .deplete_cu_meter_on_vm_failure = f'.active .deplete_cu_meter_on_vm_failure := F.rest _ (by decide) (by decide)
  have pr := F.program l
  have S : (Shape.of (SerializeCfg.ofFeatures f') t instr).size = (legacyBuf (.ofFeatures f') t instr pk).size := (legacyBuf_size _ t instr pk).symm
  -- The machines that they start.
  have start : ∀ c, VmSame (planOf sr₂.regions M.chained M.nonempty) (startVm env t instr c ⟨l, l.toProgram env.features⟩ sr) (startVm now t instr c rp sr₂) := fun c => by
    refine ⟨?_, rfl, rfl, rfl, cut_start res S M T rfl rfl rfl (by show sr.inputRegions t instr = _; rw [inp, buf]) rfl⟩
    unfold startVm Program.initState
    simp only [r2, addr, addr']
    rfl
  rw [execute_eq invoke env t instr cu _ ok, execute_eq invoke' now t instr cu rp ok']
  show _ ∨ (if heapCost env.heapSize > cu then _ else if env.heapSize > heapMax then _ else _ : InstrOutcome).result = _ ∨ _ ∨ SameOutcome _ (if heapCost env.heapSize > cu then _ else if env.heapSize > heapMax then _ else _)
  by_cases h1 : heapCost env.heapSize > cu
  · simp only [h1, ite_true]; exact .inr (.inr (.inr ⟨rfl, rfl, fun h => by cases h⟩))
  by_cases h2 : env.heapSize > heapMax
  · simp only [h1, h2, ite_true, ite_false]; exact .inr (.inr (.inr ⟨rfl, rfl, fun h => by cases h⟩))
  simp only [h1, h2, ite_false]
  have s0 := start (cu - heapCost env.heapSize)
  have H := calls_same (lag := 0) K F (l := l) (c := M.chained) (ne := M.nonempty) (invoke := invoke) (invoke' := invoke') v
  have key := run_same (P := planOf sr₂.regions M.chained M.nonempty) (q := l.toProgram f') v (I := Beside 0 t instr sr₂.regions (planOf sr₂.regions M.chained M.nonempty) fun _ => False)
    (hs := syscallHandler env.features (l.toProgram env.features).memCfg invoke) (ht := syscallHandler f' (l.toProgram f').memCfg invoke') (allow := fun _ => true) (E := fun k _ _ => alike f' k = false)
    (by unfold Program.callsOnly; simp only [Bool.or_true]; refine Array.all_eq_true.2 fun _ _ => ?_; split <;> rfl)
    (fun B v st => ⟨B.ctx, B.ix, B.regs, B.worlds.step K st.grown st.delta v.mem, v.mem⟩) (fun _ B => ⟨B.ctx, B.ix, B.regs, B.worlds, B.cut⟩)
    (fun k s t' e e' _ sm B => H k s t' e e' sm B)
    (cu - heapCost env.heapSize + 1) _ _ (startCtx env t instr sr) (startCtx now t instr sr₂) s0 ?_
  · rcases key with key | key
    · exact .inr (.inr (.inl ⟨sr₂, ok', key⟩))
    rw [← pr] at key
    change Same _ _ (run (l.toProgram env.features) _ (startVm env t instr (cu - heapCost env.heapSize) ⟨l, l.toProgram env.features⟩ sr) _) (run (l.toProgram f') _ (startVm now t instr (cu - heapCost env.heapSize) rp sr₂) _) at key
    rcases hy : run (l.toProgram f') (syscallHandler f' (l.toProgram f').memCfg invoke') (startVm now t instr (cu - heapCost env.heapSize) rp sr₂) (startCtx now t instr sr₂) with ⟨st, vm', c'⟩
    rw [hy] at key
    cases st with
    | error h =>
      by_cases no : StopStrays h
      · exact .inl ⟨sr₂, h, vm', c', ok', hy, no⟩
      rcases key with key | ⟨vm, c, e, sm⟩
      · exact (no key).elim
      · rw [e]
        refine .inr (.inr (.inr ?_))
        have cu := sm.cu
        cases h with
        | gap g => exact ⟨rfl, cu, fun h => by cases h⟩
        | failed x => exact failed_same (env' := now) dep cu no
    | ok u =>
      obtain ⟨vm, c, e, sm, B⟩ := key
      rw [e]
      have rg : vm.getReg 0 = vm'.getReg 0 := by unfold Machine.getReg; rw [sm.reg]
      unfold concluded bpfReturn
      simp only [Id.run, rg]
      by_cases st : (vm'.getReg 0).toNat ≠ 0
      · rw [ite_eq_left st, ite_eq_left st]; exact .inr (.inr (.inr ⟨rfl, sm.cu, fun h => by cases h⟩))
      · rw [ite_eq_right st, ite_eq_right st]
        have en : (planOf sr₂.regions M.chained M.nonempty).end_ = (legacyBuf (.ofFeatures f') t instr pk).size := by
          have := s0.mem.long
          rw [← this]
          simp [Memory.bytes, startVm, Program.initState, inp, wholeInput, buf]
        have k := back_same (c := M.chained) (ne := M.nonempty) K F res M regs (by rw [buf]) pre pre' sm.mem en B.worlds fun _ _ => id
        dsimp only at k
        rcases k with k | ⟨k1, k2⟩
        · refine .inr (.inl ?_)
          rw [show (SerializeCfg.ofFeatures now.features) = .ofFeatures f' from rfl, k]; rfl
        · refine .inr (.inr (.inr ⟨by rw [show (SerializeCfg.ofFeatures now.features) = .ofFeatures f' from rfl, k1]; rfl, sm.cu, fun h => by
            have T := k2 (Completion.ofExcept_ok.1 h)
            exact tables_eq T.tables (by have := T.slack; rw [Int.natCast_zero, Int.add_zero] at this; exact this)⟩))
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, F.rest, mets, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, s0.mem⟩
    exact start_worlds T M res ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k a a' h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩ (fun _ _ => id) (by rw [Int.natCast_zero, Int.add_zero]) grew rfl rfl rfl

/-- **A success today is the same success in the older layout.** -/
theorem success_is_the_older_success {invoke invoke' : Invoker} {env : ExecEnv} (F : Layouts env.features f') {t : TxnCtx} {instr : InstrInfo} (R : Ready t instr) (cu : Nat) {l : Elf.Loaded} (v : l.version.stackFrameGaps = false)
    (ok : (bpfExecute invoke' { env with features := f' } t instr cu ⟨l, l.toProgram f'⟩ false).result = .ok ()) :
    Reaches (fun k _ _ => alike f' k = false) invoke' { env with features := f' } t instr cu ⟨l, l.toProgram f'⟩ ∨
      bpfExecute invoke env t instr cu ⟨l, l.toProgram env.features⟩ false = bpfExecute invoke' { env with features := f' } t instr cu ⟨l, l.toProgram f'⟩ false := by
  rcases same_outcome_across_layouts (invoke := invoke) (invoke' := invoke') F R cu v with h | h | h | ⟨h1, h2, h3⟩
  · obtain ⟨sr, x, vm, c, e, hr, hs⟩ := h
    rw [execute_eq _ _ _ _ _ _ e] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rw [hr] at ok
        cases x with
        | gap g => cases ok
        | failed x =>
          unfold concluded at ok
          dsimp only at ok
          split at ok
          · cases ok
          · split at ok <;> cases ok
  · rw [ok] at h; cases h
  · exact .inl h
  · refine .inr ?_
    replace h3 := h3 ok
    generalize bpfExecute invoke env t instr cu ⟨l, l.toProgram env.features⟩ false = o at *
    generalize bpfExecute invoke' { env with features := f' } t instr cu ⟨l, l.toProgram f'⟩ false = o' at *
    cases o; cases o'; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

end
#assert_std_axioms same_outcome_across_layouts success_is_the_older_success
end SolanaLift.Layout
