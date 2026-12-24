-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Invoked

/-!
# A program that goes through today goes through in the older layout

`program_follows`: a run of a program with its invocations, from its accounts to its accounts, whoever invoked it. When it succeeds today it does in the older layout, with the same units left, and leaves the same accounts, unless the run comes to a
call that is left out (`LeftOut`): one that computes on curves, pairings or big numbers, or asks for an epoch's rewards or an instruction that ran before, an invocation in Rust's form of the arguments, one of an instruction that is itself left out, or one by a program that leaves bytes behind.
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

/-! ## The accounts are laid out the same -/

theorem forIn_same {α β ε : Type} (xs : List α) (f g : α → β → Except ε (ForInStep β)) (h : ∀ x ∈ xs, ∀ b, f x b = g x b) (b : β) : forIn xs b f = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, h x (List.mem_cons_self ..)]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | done b => rfl
    | yield b => exact ih (fun x m => h x (List.mem_cons_of_mem _ m)) b

/-- Two tables that have the same keys, and the same of the accounts that the instruction names. -/
theorem serialize_same (cfg : SerializeCfg) {T T' : TxnCtx} {instr : InstrInfo} (k : T.keys = T'.keys) (h : ∀ j, j < instr.accounts.size → T.accounts[idxOf instr j]? = T'.accounts[idxOf instr j]?) :
    serializeParameters cfg T instr false = serializeParameters cfg T' instr false := by
  have pk : T.programKey? instr = T'.programKey? instr := by simp only [TxnCtx.programKey?, k]
  have ch : ∀ j, j < instr.accounts.size → T.canDataBeChanged instr j = T'.canDataBeChanged instr j := fun j hj => by
    have e : T.instrAccount? instr j = T'.instrAccount? instr j := by
      have := h j hj
      simp only [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at this
      simp only [TxnCtx.instrAccount?, Array.getElem?_eq_getElem hj, Option.bind_some, this]
    simp only [TxnCtx.canDataBeChanged, e, pk]
  unfold serializeParameters Serialize.run
  rw [pk]
  cases T'.programKey? instr with
  | none => rfl
  | some p =>
    dsimp only
    by_cases c : instr.accounts.size > maxInstrAccounts
    · rw [ite_eq_left c, ite_eq_left c]
      show (Except.error InstrError.maxAccountsExceeded : Except InstrError Serialized) = Except.error InstrError.maxAccountsExceeded
      rfl
    rw [ite_eq_right c, ite_eq_right c]
    unfold Serialize.writeParameters
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine congr (congrArg _ (forIn_same _ _ _ (fun i m b => ?_) _)) rfl
    have hi : i < instr.accounts.size := by have := List.mem_range'_1.1 m; simp [Std.Legacy.Range.size] at this; exact this
    have e := h i hi
    simp only [idxOf] at e
    rw [e, k, ch i hi]

/-- A program that began was laid out. -/
theorem began {cfg : SerializeCfg} {T : TxnCtx} {instr : InstrInfo} {sr : Serialized} (h : serializeParameters cfg T instr false = .ok sr) : instr.accounts.size ≤ maxInstrAccounts ∧ ∃ pk, T.programKey? instr = some pk := by
  unfold serializeParameters Serialize.run at h
  by_cases c : instr.accounts.size > maxInstrAccounts
  · rw [ite_eq_left c] at h; cases h
  · refine ⟨by omega, ?_⟩
    cases hp : T.programKey? instr with
    | none => rw [ite_eq_right c, hp] at h; cases h
    | some p => exact ⟨p, rfl⟩

/-! ## Runs -/

/-- When `y` goes through, `x` does, with `I` of the two worlds afterwards. -/
def Onward {σ τ : Type} (P : Plan) (I : σ → τ → VmState → VmState → Prop) (x : Outcome σ) (y : Outcome τ) : Prop :=
  match y with
  | ⟨.ok (), t, e'⟩ => ∃ s e, x = ⟨.ok (), s, e⟩ ∧ VmSame P s t ∧ I e e' s t
  | _ => True

theorem Same.onward {σ τ : Type} {P : Plan} {I : σ → τ → VmState → VmState → Prop} {x : Outcome σ} {y : Outcome τ} (h : Same P I x y) : Onward P I x y := by
  rcases y with ⟨r, t, e'⟩
  cases r with
  | ok u => exact h
  | error x => exact trivial

/-- **A run over the regions that goes through is the run over the buffer**, or it comes to a call that is left out. -/
theorem run_onward {P : Plan} {q : Program} {σ τ : Type} (g : q.version.stackFrameGaps = false) {I : σ → τ → VmState → VmState → Prop} {hs : SyscallHandler σ} {ht : SyscallHandler τ} {E : U32 → VmState → τ → Prop}
    (keep : ∀ {e e' s t s' t'}, I e e' s t → VmSame P s' t' → VmStep s t s' t' → I e e' s' t')
    (meter : ∀ {e e' s t} (n : Nat), I e e' s t → I e e' { s with cu := n } { t with cu := n })
    (H : ∀ k s t e e', VmSame P s t → I e e' s t → E k t e' ∨ Onward P I (hs k s e) (ht k t e')) :
    ∀ (n : Nat) (s t : VmState) (e : σ) (e' : τ), VmSame P s t → I e e' s t → Meets q ht E n t e' ∨ Onward P I (runFuel (older q) hs n s e) (runFuel q ht n t e')
  | 0, s, t, e, e', h, i => .inr trivial
  | n + 1, s, t, e, e', h, i => by
    have k := step_same g h
    unfold runFuel Meets
    cases hy : step q t with
    | next t' =>
      rw [hy] at k
      obtain ⟨s', e1, v, st⟩ := k
      rw [e1]
      exact run_onward (I := I) (E := E) g keep meter H n s' t' e e' v (keep i v st)
    | exit t' =>
      rw [hy] at k
      obtain ⟨s', e1, v, st⟩ := k
      rw [e1]
      exact .inr ⟨s', e, rfl, v, keep i v st⟩
    | fault f t' => exact .inr trivial
    | syscall key t' =>
      rw [hy] at k
      obtain ⟨s', e1, v, st⟩ := k
      rw [e1]
      dsimp only
      rcases H key s' t' e e' v (keep i v st) with j | j
      · exact .inl (.inl j)
      · rcases hh : ht key t' e' with ⟨r, t'', e''⟩
        rw [hh] at j
        cases r with
        | error x => exact .inr trivial
        | ok u =>
          obtain ⟨s'', e2, e3, v', i'⟩ := j
          rw [e3]
          dsimp only
          rw [v'.cu, v.cu]
          exact (run_onward (I := I) (E := E) (hs := hs) (ht := ht) g keep meter H n { s'' with cu := min t''.cu t'.cu } { t'' with cu := min t''.cu t'.cu } e2 e'' ⟨v'.reg, v'.pc, v'.frames, rfl, v'.mem⟩ (meter _ i')).imp .inr id

/-! ## The calls of a program -/

/-- A call of which nothing is said here. `Out` holds of the instructions that are left out. -/
def LeftOut (Out : TxnCtx → InstrInfo → Nat → Prop) (f : FeatureSet) (m : MemCfg) (k : U32) (t : VmState) (e : InvokeCtx) : Prop :=
  alike f k = false ∧ (syscallByKey f false (UInt32.ofNat k.toNat) = some "sol_invoke_signed_c" →
    Litters (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat { vm := t, ctx := e, memCfg := m } ∨
    ∃ callee U u, Invokes (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat { vm := t, ctx := e, memCfg := m } callee U u ∧ Out U callee u)

/-- What is so while the program runs: `T` and `T₀` are the older table and today's when it began. -/
structure Going (lag : Nat) (T T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (metas : Array AccMeta) (P : Plan) (amb : Nat → Prop) (f f' : FeatureSet) (c c' : InvokeCtx) (s t : VmState) : Prop where
  beside : Beside lag T₀ instr regions P amb c c' s t
  caller : Caller T₀ instr regions metas f f' c c'
  dep : c'.isDeprecated = false
  sane : Sane c'.txn
  room : Roomy regions t.mem
  kin : Kin T₀ c'.txn
  still : ∀ k, (Writes instr k → ∃ x, T₀.accounts[k]? = some x ∧ x.executable = true) → Rests T₀ c'.txn k
  rest : ∀ k, (∀ j, j < instr.accounts.size → idxOf instr j ≠ k) → c.txn.accounts[k]? = T.accounts[k]?

theorem Rests.trans {T U V : TxnCtx} {k : Nat} (h : Rests T U k) (s : U.accounts.size = T.accounts.size) (g : Rests U V k) : Rests T V k := fun x z hx hz => by
  have hu := Array.getElem?_eq_getElem (xs := U.accounts) (i := k) (by rw [s]; exact (Array.getElem?_eq_some_iff.1 hx).1)
  obtain ⟨a1, a2, a3⟩ := h _ _ hx hu
  obtain ⟨b1, b2, b3⟩ := g _ _ hu hz
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

/-- An executable account is one still. -/
theorem Rests.class {T U : TxnCtx} {k : Nat} {w : Prop} (h : Rests T U k) (s : U.accounts.size = T.accounts.size) (c : w → ∃ x, T.accounts[k]? = some x ∧ x.executable = true) : w → ∃ x, U.accounts[k]? = some x ∧ x.executable = true := fun hw => by
  obtain ⟨x, hx, ex⟩ := c hw
  have hu := Array.getElem?_eq_getElem (xs := U.accounts) (i := k) (by rw [s]; exact (Array.getElem?_eq_some_iff.1 hx).1)
  exact ⟨_, hu, (h _ _ hx hu).2.2.trans ex⟩

section
variable {lag : Nat} {T T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {ch : Chained regions} {ne : 0 < regions.size} {amb : Nat → Prop} {f f' : FeatureSet}

theorem Going.step {P : Plan} (hP : P = planOf regions ch ne) {c c' : InvokeCtx} {s t s' t' : VmState} (G : Going lag T T₀ instr regions metas P amb f f' c c' s t) (v : VmSame P s' t') (st : VmStep s t s' t') : Going lag T T₀ instr regions metas P amb f f' c c' s' t' := by
  subst hP
  exact ⟨⟨G.beside.ctx, G.beside.ix, G.beside.regs, G.beside.worlds.step G.caller.known st.grown st.delta v.mem, v.mem⟩, G.caller, G.dep, G.sane, G.room.step st.grown, G.kin, G.still, G.rest⟩

-- To see whether `Onward` takes another argument is to look a call up in the table, by its hash.
attribute [local irreducible] syscallHandler syscallByKey

/-- **Each call of the program goes through in the older layout when it does today**, or is left out. -/
theorem call_onward {Out : TxnCtx → InstrInfo → Nat → Prop} {invoke invoke' : Invoker} (fo : Follows Out invoke invoke') (small : (planOf regions ch ne).end_ ≤ 2 ^ 32) (res : Resolves T₀ instr) (away : ∀ j, j < instr.accounts.size → ¬ amb (idxOf instr j)) (theirs : ∀ (k : Nat) (x : Account), amb k → T₀.accounts[k]? = some x → ¬ Keeper x.owner)
    (own : ∀ p, T₀.programKey? instr = some p → ¬ Keeper p) {m m' : MemCfg} (lo : m.lowerRodata = m'.lowerRodata) (ga : m.stackGaps = false) (ga' : m'.stackGaps = false) (ol : m.vasAdjust = false) (k : U32) (s t : VmState) (e e' : InvokeCtx)
    (v : VmSame (planOf regions ch ne) s t) (G : Going lag T T₀ instr regions metas (planOf regions ch ne) amb f f' e e' s t) :
    LeftOut Out f' m' k t e' ∨ Onward (planOf regions ch ne) (Going lag T T₀ instr regions metas (planOf regions ch ne) amb f f') (syscallHandler f m invoke k s e) (syscallHandler f' m' invoke' k t e') := by
  have F := G.caller.layouts
  cases al : alike f' k with
  | true =>
    refine .inr (((call_same (c := ch) (ne := ne) G.caller.known F lo (ga.trans ga'.symm) ol al v G.beside).imp fun x x' u w h => ?_).onward)
    obtain ⟨B, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, gr⟩ := h
    exact ⟨B, ⟨G.caller.known, F, G.caller.ix, G.caller.regs, G.caller.older, G.caller.notes, G.caller.feats, G.caller.count⟩, G.dep, G.sane.same rfl rfl rfl, G.room.step gr, ⟨G.kin.keys, G.kin.current, G.kin.size⟩, G.still, G.rest⟩
  | false =>
    by_cases hn : syscallByKey f' false (UInt32.ofNat k.toNat) = some "sol_invoke_signed_c"
    · by_cases lit : LeftOut Out f' m' k t e'
      · exact .inl lit
      refine .inr ?_
      have nl : ¬ (Litters (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat { vm := t, ctx := e', memCfg := m' } ∨
          ∃ callee U u, Invokes (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat { vm := t, ctx := e', memCfg := m' } callee U u ∧ Out U callee u) := fun h => lit ⟨al, fun _ => h⟩
      unfold syscallHandler
      rw [show syscallByKey f false (UInt32.ofNat k.toNat) = syscallByKey f' false (UInt32.ofNat k.toNat) by unfold syscallByKey; rw [F.registered], hn]
      dsimp only
      rw [show Sys.byName? invoke "sol_invoke_signed_c" = some (Sys.invokeSigned .c invoke) from rfl, show Sys.byName? invoke' "sol_invoke_signed_c" = some (Sys.invokeSigned .c invoke') from rfl]
      dsimp only
      have rg : ∀ i, s.getReg i = t.getReg i := fun i => by unfold Machine.getReg; rw [v.reg]
      have r : Rel (planOf regions ch ne) ({ vm := s, ctx := e, memCfg := m } : SysState) ({ vm := t, ctx := e', memCfg := m' } : SysState) := ⟨v.reg, v.pc, v.frames, v.cu, v.mem, lo, ga.trans ga'.symm, ol, G.beside.ctx⟩
      have e1 : Sys.invoke (Sys.invokeSigned .c invoke) ({ vm := s, ctx := e, memCfg := m } : SysState) = Cpi.exec (Sys.invokeSigned .c invoke (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat) ({ vm := s, ctx := e, memCfg := m } : SysState) := by
        unfold Sys.invoke; simp only [rg]
      have e2 : Sys.invoke (Sys.invokeSigned .c invoke') ({ vm := t, ctx := e', memCfg := m' } : SysState) = Cpi.exec (Sys.invokeSigned .c invoke' (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat) ({ vm := t, ctx := e', memCfg := m' } : SysState) := rfl
      rw [e1, e2]
      rcases hy : Cpi.exec (Sys.invokeSigned .c invoke' (t.getReg 1).toNat (t.getReg 2).toNat (t.getReg 3).toNat (t.getReg 4).toNat (t.getReg 5).toNat) ({ vm := t, ctx := e', memCfg := m' } : SysState) with ⟨x, t'⟩
      cases x with
      | error x => exact trivial
      | ok u =>
        have res' : Resolves e'.txn instr := fun j hj fj => by
          obtain ⟨h1, h2⟩ := res j hj fj
          refine ⟨?_, by rw [G.kin.keys]; exact h2⟩
          rw [Array.getElem?_eq_getElem (by rw [G.kin.size]; exact (Array.getElem?_eq_some_iff.1 (Option.eq_some_of_isSome h1)).1)]; rfl
        have theirs' : ∀ (k : Nat) (x : Account), amb k → e'.txn.accounts[k]? = some x → ¬ Keeper x.owner := fun k x l hx => by
          have h0 := Array.getElem?_eq_getElem (xs := T₀.accounts) (i := k) (by rw [← G.kin.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
          rw [(G.still k (fun ⟨j, hj, _, e⟩ => (away j hj (by rw [e]; exact l)).elim) _ _ h0 hx).2.1]
          exact theirs k _ l h0
        have key := invoked (ch := ch) (ne := ne) fo G.caller r small G.dep ga' res' G.beside.worlds away theirs' G.sane G.room (by rw [G.kin.program instr]; exact own) hy
        obtain ⟨s', h1, A⟩ := (key.resolve_left fun h => nl (.inl h)).resolve_left fun h => nl (.inr h)
        rw [h1]
        obtain ⟨⟨c1, V, a, hs⟩, ⟨c2, V', b, ht⟩, cu, W, C, kin, sane, room, still, rest⟩ := A
        subst hs; subst ht
        change c1 = c2 at cu; subst cu
        change Worlds lag T₀ instr regions amb V V' a b at W
        change Kin e'.txn V' at kin
        have W' := W.tables
        have cs := G.beside.ctx
        have st0 : ∀ k, (Writes instr k → ∃ x, T₀.accounts[k]? = some x ∧ x.executable = true) → Rests T₀ V' k := fun k c => (G.still k c).trans G.kin.size (still k ((G.still k c).class G.kin.size c))
        refine ⟨_, _, rfl, ⟨?_, v.pc, v.frames, rfl, C⟩, ⟨⟨cs.instr, cs.deprecated, cs.heapSz, cs.sysvars, cs.stakes, cs.features, cs.metas, W'.keys, W'.returnData, W'.stack, W'.trace⟩, G.beside.ix, G.beside.regs, W, C⟩,
          ⟨G.caller.known, F, G.caller.ix, G.caller.regs, G.caller.older, G.caller.notes, G.caller.feats, G.caller.count⟩, G.dep, sane, room, G.kin.trans kin, st0, fun k no => (rest k no).trans (G.rest k no)⟩
        show s.reg.set 0 _ = t.reg.set 0 _
        rw [v.reg]
    · exact .inl ⟨al, fun h => absurd h hn⟩

end

/-! ## The whole program -/

/-- The input of a program is less than 4 GB long. -/
theorem short_input {T : TxnCtx} {instr : InstrInfo} (cfg : SerializeCfg) (pk : Pubkey) (count : instr.accounts.size ≤ maxInstrAccounts) (res : Resolves T instr) (sizes : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.data.size ≤ maxPermittedDataLength)
    (data : instr.data.size ≤ 10240) : (legacyBuf cfg T instr pk).size ≤ 2 ^ 32 := by
  have acct : ∀ j, j < instr.accounts.size → Fresh instr j → (acctOf T instr j).data.size ≤ 10485760 := fun j hj fj => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (res j hj fj).1
    have hx : T.accounts[idxOf instr j]? = some x := hx
    rw [get_acct hx]; exact sizes _ x hx
  have up : ∀ n, Bytes.alignUp n 8 - n ≤ 8 := fun n => by unfold Bytes.alignUp; omega
  have pre : ∀ i, i ≤ instr.accounts.size → near T instr i ≤ 8 + i * 10496120 := by
    intro i
    induction i with
    | zero => intro _; unfold near; rw [legacyPre_size]; exact Nat.le_refl _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      cases hd : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
      | some f => rw [near_again hd]; omega
      | none =>
        rw [near_next hi hd res]
        have := acct i hi hd
        have := up (acctOf T instr i).data.size
        omega
  have p := pre _ (Nat.le_refl _)
  unfold near at p
  rw [legacyPre_size] at p
  have tail : (legacyTail cfg.directAccountPointers T instr).size ≤ 8 + 8 * instr.accounts.size := by
    unfold legacyTail
    dsimp only
    split
    · rw [ByteArray.size_append, legacyPtrs_size, Path.zeros_size]
      have := up (inputRegionStart.toNat + (8 + (legacyRecords T instr instr.accounts.size).size + 8 + instr.data.size + 32))
      show Bytes.alignUp _ 8 - _ + _ ≤ _
      omega
    · simp
  have ps : pk.bytes.size = 32 := pk.size_eq
  unfold maxInstrAccounts at count
  unfold legacyBuf
  simp only [ByteArray.size_append, u64le_size, ps]
  omega

/-- **A program that goes through today goes through in the older layout, and leaves the same.** The instruction may be one that another program invoked: then `L` is of the accounts whose data the older table has not brought up to date, none of which is given to
this program. The program has none of the runtime's own keys. -/
theorem program_follows {Out : TxnCtx → InstrInfo → Nat → Prop} {invoke invoke' : Invoker} (fo : Follows Out invoke invoke') {f' : FeatureSet} {env : ExecEnv} (F : Layouts env.features f') {l : Elf.Loaded} (v : l.version.stackFrameGaps = false)
    {L : Nat → Prop} {instr : InstrInfo} {cu : Nat} {U U' : TxnCtx} (tb : Tables L U U') (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j)) (theirs : ∀ (k : Nat) (x : Account), L k → U'.accounts[k]? = some x → ¬ Keeper x.owner) (behind : U.resizeDelta ≤ U'.resizeDelta) (cap : U'.resizeDelta ≤ maxAccountDataAllocsPerTxn) (sane : Sane U') (named : Named U' instr)
    (own : ∀ p, U'.programKey? instr = some p → ¬ Keeper p) (went : (bpfExecute invoke' { env with features := f' } U' instr cu ⟨l, l.toProgram f'⟩ false).result = .ok ()) :
    Reaches (LeftOut Out f' (l.toProgram f').memCfg) invoke' { env with features := f' } U' instr cu ⟨l, l.toProgram f'⟩ ∨
      Followed instr L U U' (bpfExecute invoke env U instr cu ⟨l, l.toProgram env.features⟩ false) (bpfExecute invoke' { env with features := f' } U' instr cu ⟨l, l.toProgram f'⟩ false) := by
  have res := named.there
  cases hs : serializeParameters (.ofFeatures f') U' instr false with
  | error e =>
    unfold bpfExecute at went
    simp only [hs, Id.run] at went
    cases went
  | ok sr₀ =>
  obtain ⟨count, pk, prog⟩ := began hs
  obtain ⟨sr', ok', M, addr', -, pre'⟩ := serialize_mapped (.ofFeatures f') F.regions F.direct U' instr pk count prog res
  obtain ⟨sr₂, ok₂, Tb, -⟩ := serialize_places (.ofFeatures f') F.regions F.direct pk count prog res
  obtain rfl : sr₂ = sr' := by rw [ok'] at ok₂; exact (Except.ok.inj ok₂).symm
  obtain ⟨sr, okO, inp, regs, buf, addr, pre, mets⟩ := noted_same F count prog res Tb
  have K : Known U' instr sr₂.regions sr₂.metas := ⟨Tb, named.few⟩
  -- The older table has the same of what the program is given.
  have same : ∀ j, j < instr.accounts.size → U.accounts[idxOf instr j]? = U'.accounts[idxOf instr j]? := fun j hj => by
    cases hx' : U'.accounts[idxOf instr j]? with
    | none => exact Array.getElem?_eq_none (by rw [tb.size]; exact Array.getElem?_eq_none_iff.1 hx')
    | some x' =>
      obtain ⟨x, hx⟩ := tb.get hx'
      obtain ⟨g1, g2, g3, g4⟩ := tb.acct _ _ _ hx hx'
      have g5 := g4 (away j hj)
      clear g4
      rw [hx]; cases x; cases x'; simp only at g1 g2 g3 g5; subst g1; subst g2; subst g3; subst g5; rfl
  have okU : serializeParameters (.ofFeatures env.features) U instr false = .ok sr := (serialize_same _ tb.keys same).trans okO
  have inpU : sr.inputRegions U instr = #[wholeInput sr.buffer] := by rw [← inp]; simp [Serialized.inputRegions, regs, wholeRegion]
  have r2 : env.features.active .provide_instruction_data_offset_in_vm_r2 = f'.active .provide_instruction_data_offset_in_vm_r2 := F.rest _ (by decide) (by decide)
  have pr := F.program l
  have S : (Shape.of (SerializeCfg.ofFeatures f') U' instr).size = (legacyBuf (.ofFeatures f') U' instr pk).size := (legacyBuf_size _ U' instr pk).symm
  have start : ∀ c, VmSame (planOf sr₂.regions M.chained M.nonempty) (startVm env U instr c ⟨l, l.toProgram env.features⟩ sr) (startVm { env with features := f' } U' instr c ⟨l, l.toProgram f'⟩ sr₂) := fun c => by
    refine ⟨?_, rfl, rfl, rfl, cut_start res S M Tb rfl rfl rfl (by show sr.inputRegions U instr = _; rw [inpU, buf]) rfl⟩
    unfold startVm Program.initState
    simp only [r2, addr, addr']
    rfl
  have s0 := start (cu - heapCost env.heapSize)
  have en : (planOf sr₂.regions M.chained M.nonempty).end_ = (legacyBuf (.ofFeatures f') U' instr pk).size := by
    rw [← s0.mem.long]
    simp [Memory.bytes, startVm, Program.initState, inpU, wholeInput, buf]
  rw [execute_eq invoke' { env with features := f' } U' instr cu _ ok'] at went ⊢
  rw [execute_eq invoke env U instr cu _ okU]
  change (if heapCost env.heapSize > cu then _ else if env.heapSize > heapMax then _ else _ : InstrOutcome).result = _ at went
  show _ ∨ Followed instr L U U' _ (if heapCost env.heapSize > cu then _ else if env.heapSize > heapMax then _ else _)
  by_cases h1 : heapCost env.heapSize > cu
  · rw [ite_eq_left h1] at went; cases went
  by_cases h2 : env.heapSize > heapMax
  · rw [ite_eq_right h1, ite_eq_left h2] at went; cases went
  rw [ite_eq_right h1, ite_eq_right h2] at went ⊢
  rw [ite_eq_right h1, ite_eq_right h2]
  obtain ⟨lag, hlag⟩ : ∃ lag : Nat, U.resizeDelta + lag = U'.resizeDelta := ⟨(U'.resizeDelta - U.resizeDelta).toNat, by omega⟩
  have W0 := start_worlds (sr := sr₂) Tb M res tb away hlag cap (a := (startVm env U instr (cu - heapCost env.heapSize) ⟨l, l.toProgram env.features⟩ sr).mem) (b := (startVm { env with features := f' } U' instr (cu - heapCost env.heapSize) ⟨l, l.toProgram f'⟩ sr₂).mem) rfl rfl rfl
  have gapless : (l.toProgram f').memCfg.stackGaps = false := by
    have v' : (l.toProgram f').version.stackFrameGaps = false := v
    simp only [Program.memCfg, Program.stackGaps, v', Bool.false_and]
  have gapless₀ : (l.toProgram env.features).memCfg.stackGaps = false := by
    have v' : (l.toProgram f').version.stackFrameGaps = false := v
    rw [pr]; simp only [older, Program.memCfg, Program.stackGaps, v', Bool.false_and]
  have key := run_onward (P := planOf sr₂.regions M.chained M.nonempty) (q := l.toProgram f') v (I := Going lag U U' instr sr₂.regions sr₂.metas (planOf sr₂.regions M.chained M.nonempty) L env.features f')
    (hs := syscallHandler env.features (l.toProgram env.features).memCfg invoke) (ht := syscallHandler f' (l.toProgram f').memCfg invoke') (E := LeftOut Out f' (l.toProgram f').memCfg)
    (fun G v st => G.step rfl v st) (fun _ G => ⟨⟨G.beside.ctx, G.beside.ix, G.beside.regs, G.beside.worlds, G.beside.cut⟩, G.caller, G.dep, G.sane, G.room, G.kin, G.still, G.rest⟩)
    (fun k s t e e' v G => call_onward (ch := M.chained) (ne := M.nonempty) fo (by rw [en]; exact short_input _ pk count res sane.sizes named.data) res away theirs own (by rw [pr]; rfl) gapless₀ gapless (by rw [pr]; rfl) k s t e e' v G)
    (cu - heapCost env.heapSize + 1) _ _ (startCtx env U instr sr) (startCtx { env with features := f' } U' instr sr₂) s0 ?_
  · rcases key with key | key
    · exact .inl ⟨sr₂, ok', key⟩
    refine .inr ?_
    rw [← pr] at key
    change Onward _ _ (run (l.toProgram env.features) _ (startVm env U instr (cu - heapCost env.heapSize) ⟨l, l.toProgram env.features⟩ sr) _) (run (l.toProgram f') _ (startVm { env with features := f' } U' instr (cu - heapCost env.heapSize) ⟨l, l.toProgram f'⟩ sr₂) _) at key
    change (concluded _ _ _ _ (run (l.toProgram f') (syscallHandler f' (l.toProgram f').memCfg invoke') _ _)).result = _ at went
    change Followed instr L U U' _ (concluded _ _ _ _ (run (l.toProgram f') (syscallHandler f' (l.toProgram f').memCfg invoke') _ _))
    rcases hy : run (l.toProgram f') (syscallHandler f' (l.toProgram f').memCfg invoke') (startVm { env with features := f' } U' instr (cu - heapCost env.heapSize) ⟨l, l.toProgram f'⟩ sr₂) (startCtx { env with features := f' } U' instr sr₂) with ⟨st, vm', c'⟩
    rw [hy] at key went
    cases st with
    | error h =>
      exfalso
      cases h with
      | gap g => cases went
      | failed x =>
        unfold concluded at went
        dsimp only at went
        split at went
        · cases went
        · split at went <;> cases went
    | ok u =>
      obtain ⟨vm, c, e, sm, G⟩ := key
      rw [e]
      have rg : vm.getReg 0 = vm'.getReg 0 := by unfold Machine.getReg; rw [sm.reg]
      unfold concluded bpfReturn at went ⊢
      simp only [Id.run, rg] at went ⊢
      by_cases st : (vm'.getReg 0).toNat ≠ 0
      · rw [ite_eq_left st] at went; cases went
      rw [ite_eq_right st] at went
      rw [ite_eq_right st, ite_eq_right st]
      have k := back_same (c := M.chained) (ne := M.nonempty) K F res M regs (by rw [buf]) pre pre' sm.mem en G.beside.worlds away
      dsimp only at k
      have ok1 : (deserializeParameters (.ofFeatures f') (pullAccounts sr₂.regions instr c'.txn vm'.mem) instr false sr₂.preLens (sr₂.bufferAfter vm'.mem.input)).1 = .ok () := Completion.ofExcept_ok.1 went
      rcases k with k | ⟨k1, k2⟩
      · rw [ok1] at k; cases k
      have Q := k2 ok1
      have n : sr₂.regions.size = vm'.mem.input.size := sm.mem.count.symm
      obtain ⟨-, kin1, tame1⟩ := G.beside.worlds.looked K n
      have tame1 := tame1 G.room
      have own1 : ∀ p, c'.txn.programKey? instr = some p → ¬ Keeper p := by rw [G.kin.program instr]; exact own
      have own2 : ∀ p, (pullAccounts sr₂.regions instr c'.txn vm'.mem).programKey? instr = some p → ¬ Keeper p := by rw [kin1.program instr]; exact own1
      have sane1 := G.sane.tame kin1 own1 tame1
      refine ⟨by show Completion.ofExcept _ = _; rw [k1]; exact Completion.ofExcept_ok.2 ok1, sm.cu, Q.tables, (G.kin.trans kin1).trans Q.kin, ?_, Q.cap, fun k cls => ?_, fun k no => ?_, sane1.tame Q.kin own2 Q.tame⟩
      · have := Q.slack
        dsimp only [pure]
        change _ = _ at this
        omega
      · have R1 := G.still k cls
        have cls1 := R1.class G.kin.size cls
        have R2 : Rests c'.txn (pullAccounts sr₂.regions instr c'.txn vm'.mem) k := fun x y hx hy => (tame1 k x y hx hy).rests own1 fun w => by
          obtain ⟨z, hz, ex⟩ := cls1 w; rw [hx] at hz; cases hz; exact G.sane.flagged k _ hx ex
        have cls2 := R2.class kin1.size cls1
        have R3 : Rests (pullAccounts sr₂.regions instr c'.txn vm'.mem) (deserializeParameters (.ofFeatures f') (pullAccounts sr₂.regions instr c'.txn vm'.mem) instr false sr₂.preLens (sr₂.bufferAfter vm'.mem.input)).2 k := fun x y hx hy =>
          (Q.tame k x y hx hy).rests own2 fun w => by
            obtain ⟨z, hz, ex⟩ := cls2 w; rw [hx] at hz; cases hz; exact sane1.flagged k _ hx ex
        exact (R1.trans G.kin.size R2).trans (kin1.size.trans G.kin.size) R3
      · exact (Q.rest k fun j hj _ => no j hj).trans (G.rest k no)
  · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, F.rest, mets, tb.keys, tb.returnData, tb.stack, tb.trace⟩, rfl, rfl, W0, s0.mem⟩, ⟨K, F, rfl, rfl, ⟨_, regs⟩, rfl, ⟨rfl, rfl⟩, count⟩, rfl, sane, fun k d r j hd hr ha => by
      have hk := (Array.getElem?_eq_some_iff.1 hd).1
      rcases Tb.of_ k d hd with y | ⟨j', m, h, hj, fj, e, p, -⟩
      · rw [y.2.1] at ha; cases ha
      · obtain ⟨r', x', g1, g2, -, g4, -⟩ := W0.region j' m h d hj fj p
        have hr : (sr₂.inputRegions U' instr)[k]? = some r := hr
        have g1 : (sr₂.inputRegions U' instr)[m + 1]? = some r' := g1
        rw [← e, hr] at g1; cases g1
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (named.there j' hj fj).1
        have hx : U'.accounts[idxOf instr j']? = some x := hx
        have ia : U'.instrAccount? instr j' = some x := instrAccount_of hj hx
        simp only [Serialized.inputRegions, Array.getElem?_map, hd, Option.map_some, Option.some.injEq] at hr
        rw [← hr]
        simp only [p.dataOf.1, p.dataOf.2.1, Option.bind_some, ia, ite_true]
        exact sane.sizes _ x hx, .refl _, fun k _ x y hx hy => by have hy : U'.accounts[k]? = some y := hy; rw [hx] at hy; cases hy; exact ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

#assert_std_axioms program_follows
end SolanaLift.Layout
