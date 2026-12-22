-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Bridge

/-!
# The join of an invocation's call record with the callee

`join abi o r t` decides, from the call record `r` alone, whether the invocation it describes is one
the runtime makes, and what it does to the transaction. `t` is the caller at the call with its memory
blank: the layout, the account table and the units are the caller's, the bytes are only those the
record's reads fill in. `o` answers for the callee. `join` runs the runtime's own `invokeSignedCore`
(`Tracked.invokeSignedCore`) on the slices the record read, and compares what that charges, writes and
returns with the record.

`join_sound`: when the word machine performs the record, `Svm.Sys.invokeSigned` on the related
runtime state succeeds, with the executor `o` answers for, and leaves the related state and the context
`join` computed. Every rule of the syscall is the runtime's own text: the two argument layouts, signer
derivation, privileges, the pointers of `AccountInfo`, the accounts' synchronization both ways and the
charges.
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm Svm.Sys
open SolanaLift.SbpfZkExec (StRel CfgOk)

set_option autoImplicit false

/-! ## The runtime's writes of a record's chunks -/

/-- The record's writes, in the footprint. -/
def putIn (K : Footprint) (c : MemCfg) : Memory → List Chunk → Option Memory
  | m, [] => some m
  | m, k :: ks =>
    if k.2.length = 0 then putIn K c m ks
    else match m.translate c (addrOf k) k.2.length true with
      | some l =>
        if K.sees m l k.2.length = true ∧ l.off + k.2.length ≤ (m.bytes l.region).size then
          putIn K c (put m l (bytesOf k)) ks
        else none
      | none => none

/-- The same writes on two memories that agree on the footprint; the second is what the word machine's
writes come to. -/
theorem chunks_write {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {c : MemCfg} {tcfg : Sbpf.AgaveConfig}
    (hb : Between cfg tcfg c) {K : Footprint} (hK : K.grow = false) {t₀ s₀ : Memory} : ∀ (ks : List Chunk)
    {mem mem' : SbpfWordSem.Bytes} {j : Sbpf.GuestMem} {t t' s : Memory}, SbpfZkExec.MemRel cfg mem ro j →
    Refine.MemRel c j s → Agree K t₀ s₀ t s → SbpfWordSem.writeAll cfg mem ks = some mem' →
    putIn K c t ks = some t' →
    ∃ s' j', SbpfZkExec.MemRel cfg mem' ro j' ∧ Refine.MemRel c j' s' ∧ Agree K t₀ s₀ t' s'
  | [], _, _, j, _, _, s, hw, hs, ha, h, h' => by
    cases h; cases h'; exact ⟨s, j, hw, hs, ha⟩
  | k :: ks, mem, mem', j, t, t', s, hw, hs, ha, h, h' => by
    simp only [SbpfWordSem.writeAll, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    simp only [putIn] at h'
    split at h'
    · cases SbpfZkExec.writeSlice_nil ‹_› h1
      exact chunks_write hb hK ks hw hs ha h2 h'
    obtain ⟨l, j1, h3, h4, h5, h6⟩ := chunk_write hb hw hs (by omega) h1
    rw [ha.shape.translate, h3] at h'
    dsimp only at h'
    split at h'
    · rename_i ok
      refine chunks_write hb hK ks h5 h6 ?_ h2 h'
      have := bytesOf_size k
      exact ha.write l (bytesOf k) (by rw [this]; exact ok.1) (by omega) fun _ => by omega
    · cases h'

/-! ## The slices a record read -/

/-- Where the record's reads are, when `m` holds them there. -/
def readSlices (c : MemCfg) (m : Memory) : List Chunk → Option (List Slice)
  | [] => some []
  | k :: ks =>
    if k.2.length = 0 then readSlices c m ks
    else match m.translate c (addrOf k) k.2.length false with
      | some l =>
        if (m.bytes l.region).extract l.off (l.off + k.2.length) = bytesOf k then
          (readSlices c m ks).map (⟨l.region, l.off, k.2.length⟩ :: ·)
        else none
      | none => none

/-- On the slices a held record read, the blank memory is right. -/
theorem reads_agree {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {c : MemCfg} {tcfg : Sbpf.AgaveConfig}
    (hb : Between cfg tcfg c) {mem : SbpfWordSem.Bytes} {j : Sbpf.GuestMem} {t s : Memory}
    (hw : SbpfZkExec.MemRel cfg mem ro j) (hs : Refine.MemRel c j s) (sh : Shape t s) :
    ∀ (ks : List Chunk) {sl : List Slice}, (∀ k ∈ ks, SbpfWordSem.holds cfg mem ro k = true) →
      readSlices c t ks = some sl → ∀ x ∈ sl, ∀ i, x.off ≤ i → i < x.off + x.len →
        (t.bytes x.region).get! i = (s.bytes x.region).get! i
  | [], _, _, h, x, hx, _, _, _ => by cases h; cases hx
  | k :: ks, sl, hk, h, x, hx, i, h1, h2 => by
    simp only [readSlices] at h
    split at h
    · exact reads_agree hb hw hs sh ks (fun a ha => hk a (List.mem_cons_of_mem _ ha)) h x hx i h1 h2
    obtain ⟨l, h3, h4, h5⟩ := chunk_read hb hw hs (by omega) (hk k (List.mem_cons_self ..))
    rw [sh.translate, h3] at h
    dsimp only at h
    split at h
    · rename_i e
      obtain ⟨sl', h6, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hx with rfl | hx
      · dsimp only at h1 h2 ⊢
        have := congrArg (fun b : ByteArray => b.get! (i - l.off)) (e.trans h5.symm)
        rw [get_extract _ _ _ _ (by rw [sh.size]; omega), get_extract _ _ _ _ (by omega),
          show l.off + (i - l.off) = i by omega] at this
        exact this
      · exact reads_agree hb hw hs sh ks (fun a ha => hk a (List.mem_cons_of_mem _ ha)) h6 x hx i h1 h2
    · cases h

theorem Agree.start {K : Footprint} {t s : Memory} (sh : Shape t s)
    (h : ∀ x ∈ K.slices, ∀ i, x.off ≤ i → i < x.off + x.len →
      (t.bytes x.region).get! i = (s.bytes x.region).get! i) : Agree K t s t s := by
  refine ⟨sh, fun r => ⟨sh.size r, fun i hi => ?_⟩, fun _ => ⟨.refl s, fun _ _ _ _ => rfl⟩⟩
  by_cases hh : K.Has r i
  · obtain ⟨x, hx, rfl, h1, h2⟩ := hh
    exact .inl (h x hx i h1 h2)
  · exact .inr ⟨hh, hi, rfl, rfl⟩

/-! ## The join -/

/-- No region of the input maps an account: the input is one copied buffer. -/
def flatRegions (rs : Array RegionDesc) : Bool := rs.all fun d => d.account.isNone

def sameOn (K : Footprint) (a b : Memory) : Bool :=
  K.slices.all fun x => decide ((a.bytes x.region).extract x.off (x.off + x.len) =
    (b.bytes x.region).extract x.off (x.off + x.len))

/-- What `join` asks of the run it made. -/
def accepts (K : Footprint) (r : SbpfWordSem.CallRecord) (t t' : SysState) : Bool :=
  flatRegions t'.ctx.regions && decide (t'.vm.getReg 0 = 0) && decide (r.r0 = 0#64) &&
    decide (t'.vm.cu + r.units.toNat = t.vm.cu) &&
    match putIn K t.memCfg t.vm.mem r.writes with
    | some m => sameOn K m t'.vm.mem
    | none => false

/-- The caller's context after the invocation the record describes, when it is one the runtime makes. -/
def join (abi : CpiAbi) (o : Invoker) (r : SbpfWordSem.CallRecord) (t : SysState) : Option InvokeCtx :=
  match r.args, readSlices t.memCfg t.vm.mem r.reads with
  | [a, b, c, d, e], some sl =>
    let K : Footprint := { slices := sl }
    if t.vm.getReg 0 = 1 ∧ flatRegions t.ctx.regions = true ∧
        t.ctx.txn.resizeDelta = t.vm.mem.resizeDelta then
      match exec (Tracked.invokeSignedCore K abi o a.toNat b.toNat c.toNat d.toNat e.toNat) t with
      | (.ok _, t') => if accepts K r t t' = true then some t'.ctx else none
      | _ => none
    else none
  | _, _ => none

/-! ## The runtime's synchronization, on a flat input -/

theorem pull_flat {rs : Array RegionDesc} (h : flatRegions rs = true) (i : InstrInfo) (t : TxnCtx) (m : Memory) :
    pullAccounts rs i t m = { t with resizeDelta := m.resizeDelta } := by
  unfold pullAccounts
  refine Array.foldl_induction (as := rs.zip m.input)
    (motive := fun _ (x : TxnCtx) => x = { t with resizeDelta := m.resizeDelta }) rfl ?_
  intro k x hx
  have hk : k < rs.size := by have := k.isLt; simp at this; omega
  have : (rs[k.val]'hk).account = none := by
    have := (Array.all_eq_true.mp h) k hk
    simpa using this
  simp [this, hx]

theorem push_flat {rs : Array RegionDesc} (h : flatRegions rs = true) (i : InstrInfo) (t : TxnCtx) (m : Memory) :
    pushAccounts rs i t m = { m with resizeDelta := t.resizeDelta } := by
  unfold pushAccounts
  congr 1
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_mapIdx]
  cases m.input[k]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    cases hr : rs[k]? with
    | none => rfl
    | some d =>
      obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hr
      have : rs[k].account = none := by
        have := (Array.all_eq_true.mp h) k hk
        simpa using this
      simp [this]

/-- The state with another memory. -/
def withMemory (s : SysState) (m : Memory) : SysState :=
  { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem m } }

/-- The state the syscall leaves on a flat input, after `invokeSignedCore` left `s`. -/
def pushed (s : SysState) : SysState :=
  withMemory s { s.vm.mem with resizeDelta := s.ctx.txn.resizeDelta }

theorem invokeSigned_run (abi : CpiAbi) (invoke : Invoker) (a b c d e : Nat) (s : SysState) :
    exec (Sys.invokeSigned abi invoke a b c d e) s =
      (let s₁ : SysState := { s with ctx := { s.ctx with
          txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } }
       let push (x : SysState) := withMemory x (pushAccounts x.ctx.regions x.ctx.instr x.ctx.txn x.vm.mem)
       match exec (Sys.invokeSignedCore abi invoke a b c d e) s₁ with
       | (.ok _, x) => (.ok (), push x)
       | (.error (.gap g), x) => (.error (.gap g), x)
       | (.error (.failed er), x) => (.error (.failed er), push x)) := by
  unfold Sys.invokeSigned
  generalize Sys.invokeSignedCore abi invoke a b c d e = core
  dsimp only
  generalize hs : ({ s with ctx := { s.ctx with
      txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } } : SysState) = s₁
  rw [Sim.run_bind]
  have first : ∀ f : SysState → SysState, exec (modify f : SysM Unit) s = (.ok (), f s) := fun _ => rfl
  rw [first]
  simp only [Bool.false_eq_true, ite_false, ite_true, hs]
  rw [Sim.run_bind]
  simp only [exec, ExceptT.run_tryCatch, StateT.run_bind]
  rcases core.run.run s₁ with ⟨r, x⟩
  rcases r with ⟨_ | _⟩ | _ <;> rfl

theorem invokeSigned_flat {abi : CpiAbi} {invoke : Invoker} {a b c d e : Nat} {s s' : SysState}
    (h : flatRegions s.ctx.regions = true) (h' : flatRegions s'.ctx.regions = true)
    (hr : s.ctx.txn.resizeDelta = s.vm.mem.resizeDelta)
    (run : exec (Sys.invokeSignedCore abi invoke a b c d e) s = (.ok (), s')) :
    exec (Sys.invokeSigned abi invoke a b c d e) s = (.ok (), pushed s') := by
  have e1 : ({ s with ctx := { s.ctx with
      txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } } : SysState) = s := by
    rw [pull_flat h, ← hr]
  rw [invokeSigned_run]
  simp only [e1, run, push_flat h']
  rfl

/-! ## Soundness -/

/-- Memories that agree, the second changed by nothing off the footprint, and equal on it: equal. -/
theorem Agree.eq_of_same {K : Footprint} (g : K.grow = false) {t₀ s₀ a b x y : Memory}
    (h : Agree K t₀ s₀ a x) (h' : Agree K t₀ s₀ b y) (sm : sameOn K a b = true) :
    x = y := by
  have sh : Shape x y := (h.still g).1.trans (h'.still g).1.symm
  have bytes : ∀ r, x.bytes r = y.bytes r := by
    intro r
    refine ba_ext (sh.size r) fun i hi => ?_
    have hi' : i < (y.bytes r).size := by rw [← sh.size r]; exact hi
    by_cases hk : K.Has r i
    · have e1 := ((h.near r).byte i hi).resolve_right fun n => n.1 hk
      have e2 := ((h'.near r).byte i hi').resolve_right fun n => n.1 hk
      obtain ⟨z, hz, rfl, h1, h2⟩ := hk
      have e := of_decide_eq_true (List.all_eq_true.mp sm z hz)
      have sa := (h.near z.region).size
      have sb := (h'.near z.region).size
      have := congrArg (fun q : ByteArray => q.get! (i - z.off)) e
      rw [get_extract _ _ _ _ (by omega), get_extract _ _ _ _ (by omega),
        show z.off + (i - z.off) = i by omega] at this
      rw [← e1, this, e2]
    · rw [(h.still g).2 r i hi hk, (h'.still g).2 r i hi' hk]
  have hin : x.input = y.input := by
    apply Array.ext_getElem?
    intro i
    have e1 := sh.at_ i
    have e2 := bytes (.input i)
    simp only [Memory.bytes] at e2
    cases hx : x.input[i]? with
    | none => cases hy : y.input[i]? with
      | none => rfl
      | some _ => simp [hx, hy] at e1
    | some u => cases hy : y.input[i]? with
      | none => simp [hx, hy] at e1
      | some v =>
        obtain ⟨uv, ud, ur, uw, uh⟩ := u
        obtain ⟨vv, vd, vr, vw, vh⟩ := v
        simp_all [meta_]
  have e1 := bytes .rodata; have e2 := bytes .stack; have e3 := bytes .heap; have e4 := sh.resize
  cases x; cases y
  simp only [Memory.bytes] at e1 e2 e3 hin e4
  subst e1 e2 e3 hin e4
  rfl

theorem StRel.at_reg {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {s : SbpfWordSem.St} {p : Svm.Program}
    {j : Sbpf.VmState} {S : Svm.VmState} (h : StRel cfg ro s j) (h' : Refine.StateRel p j S) (i : Nat)
    (hi : i < 11) : (S.getReg ⟨i, by omega⟩).toNat = (s.regs i).toNat := by
  rw [h'.arg i hi, ← h.regs i hi]; rfl

/-- What the caller's machine and the runtime's have in common at a syscall. `t` is the caller with its
memory blank, `S` the runtime's machine and `env` its context. -/
structure AtCall (c : MemCfg) (t : SysState) (S : Svm.VmState) (env : InvokeCtx) : Prop where
  ctx : t.ctx = env
  memCfg : t.memCfg = c
  cu : t.vm.cu = S.cu
  shape : Shape t.vm.mem S.mem

/-- **The join is the runtime's invocation.** The word machine performs the record `r` at `s`; `join`
accepts `r` for the caller `t`, whose layout, units and context are the runtime's; and `o` answers as the
executor `invoke` wherever it says a callee succeeded. Then `Svm.Sys.invokeSigned` succeeds on the
runtime's state, its context becomes the one `join` computed, and its machine is related to the word
machine's after the record. -/
theorem join_sound {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {tcfg : Sbpf.AgaveConfig} {p : Svm.Program}
    (hb : Between cfg tcfg p.memCfg) {s s' : SbpfWordSem.St} {j : Sbpf.VmState} {S : Svm.VmState}
    (h1 : StRel cfg ro s j) (h2 : Refine.StateRel p j S) {t : SysState} {env env' : InvokeCtx}
    (hc : AtCall p.memCfg t S env) {abi : CpiAbi} {o invoke : Invoker} (ho : Sim.Answers o invoke)
    {r : SbpfWordSem.CallRecord} (hj : join abi o r t = some env')
    (hr : SbpfWordSem.recordSys cfg ro r s = some s') :
    ∃ (S' : Svm.VmState) (j' : Sbpf.VmState),
      exec (Sys.invokeSigned abi invoke (S.getReg 1).toNat (S.getReg 2).toNat (S.getReg 3).toNat
        (S.getReg 4).toNat (S.getReg 5).toNat) { vm := S, ctx := env, memCfg := p.memCfg } =
        (.ok (), { vm := S', ctx := env', memCfg := p.memCfg }) ∧
      StRel cfg ro s' j' ∧ Refine.StateRel p j' S' ∧ S'.cu ≤ S.cu ∧
      Shape { S.mem with resizeDelta := env'.txn.resizeDelta } S'.mem ∧ flatRegions env'.regions = true ∧
      env'.txn.resizeDelta = S'.mem.resizeDelta := by
  obtain ⟨rfl, hcfg, hcu, hsh⟩ := hc
  unfold join at hj
  split at hj
  case h_2 => cases hj
  rename_i a b c d e sl hargs hsl
  dsimp only at hj
  split at hj
  case isFalse => cases hj
  rename_i pre
  obtain ⟨r0, fl, rz⟩ := pre
  split at hj
  case h_2 => cases hj
  rename_i u t' hrun
  split at hj
  case isFalse => cases hj
  rename_i acc
  cases hj
  -- The word machine's side.
  unfold SbpfWordSem.recordSys at hr
  split at hr
  case isFalse => cases hr
  rename_i held
  obtain ⟨ha, -, hall⟩ := held
  obtain ⟨s1, hcons, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨mem', hwr, hret⟩ := Option.bind_eq_some_iff.mp hr
  rw [hargs] at ha
  simp only [SbpfWordSem.argsOf, List.cons.injEq, and_true] at ha
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  -- The runtime's core on the whole memory.
  let K : Footprint := { slices := sl }
  let s₀ : SysState := { vm := S, ctx := t.ctx, memCfg := p.memCfg }
  rw [hcfg] at hsl
  have ag : Agree K t.vm.mem S.mem t.vm.mem S.mem := Agree.start hsh
    (reads_agree hb h1.mem h2.mem hsh r.reads (fun k hk => List.all_eq_true.mp hall k hk) hsl)
  have rel : Rel K t s₀ t s₀ := ⟨rfl, hcfg, rfl, hcu, rfl, rfl, .inl ⟨rfl, rfl⟩, ag⟩
  obtain ⟨S1, hS1, rel1⟩ := Sim.invokeSignedCore ho abi a.toNat b.toNat c.toNat d.toNat e.toNat
    t s₀ rel u t' hrun
  -- What `join` compared.
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at acc
  obtain ⟨⟨⟨⟨fl', z0⟩, z1⟩, hun⟩, hput⟩ := acc
  split at hput
  case h_2 => cases hput
  rename_i m hm
  rw [hcfg] at hm
  obtain ⟨M, j1, hw1, hw2, ag2⟩ := chunks_write hb rfl r.writes (by
    have : s1.mem = s.mem := by rw [(SbpfZkExec.consume_eq_some hcons).2]
    rw [this]; exact h1.mem) h2.mem ag hwr hm
  have hM : M = S1.vm.mem := ag2.eq_of_same rfl rel1.mem hput
  subst hM
  -- The states after it.
  have reg0 : S1.vm.reg = S.reg.set 0 0 := by
    rcases rel1.reg with ⟨e1, -⟩ | ⟨x, e1, e2⟩
    · have : t'.vm.getReg 0 = t.vm.getReg 0 := by
        show t'.vm.reg[0] = t.vm.reg[0]
        rw [e1]
      rw [z0, r0] at this; cases this
    · have : t'.vm.getReg 0 = x := by
        show t'.vm.reg[0] = x
        rw [e1]; simp
      rw [z0] at this
      rw [e2, ← this]
  obtain ⟨st1, hst, hrel1, -, -⟩ := h1.consume hb.ok (cost := UInt64.ofBitVec r.units) rfl hcons
  obtain ⟨e1, -, e3⟩ := Decompile.Contract.consume_some hst
  have hunits : r.units.toNat ≤ S.cu := by omega
  have hM2 : Refine.MemRel p.memCfg j1 { S1.vm.mem with resizeDelta := t'.ctx.txn.resizeDelta } := { hw2 with }
  have final := Refine.rel_result h2 (c1 := st1.cu) (c := r.units.toNat) e3 hunits hM2
  have eS : (pushed S1).vm = ⟨(S.toMachine.setReg 0 (UInt64.ofNat 0)).setMem
      { S1.vm.mem with resizeDelta := t'.ctx.txn.resizeDelta }, S.cu - r.units.toNat⟩ := by
    have e2 : S1.vm.cu = S.cu - r.units.toNat := by have := rel1.cu; omega
    have e4 := rel1.pc
    have e5 := rel1.frames
    rw [rel1.ctx]
    show (⟨⟨S1.vm.reg, S1.vm.pc, S1.vm.frames, _⟩, S1.vm.cu⟩ : Svm.VmState) = ⟨⟨S.reg.set 0 _, S.pc, S.frames, _⟩, _⟩
    rw [reg0, e2, e4, e5]; rfl
  have flat := invokeSigned_flat (s := s₀) fl (by rw [← rel1.ctx]; exact fl') (by
    show t.ctx.txn.resizeDelta = S.mem.resizeDelta
    rw [rz, hsh.resize]) hS1
  refine ⟨(pushed S1).vm, ({ j with cu := st1.cu, mem := j1 } : Sbpf.VmState).setReg 0 0, ?_, ?_, ?_, ?_, ?_, fl', ?_⟩
  · have b1 : (S.getReg 1).toNat = a.toNat := a1 ▸ StRel.at_reg h1 h2 1 (by decide)
    have b2 : (S.getReg 2).toNat = b.toNat := a2 ▸ StRel.at_reg h1 h2 2 (by decide)
    have b3 : (S.getReg 3).toNat = c.toNat := a3 ▸ StRel.at_reg h1 h2 3 (by decide)
    have b4 : (S.getReg 4).toNat = d.toNat := a4 ▸ StRel.at_reg h1 h2 4 (by decide)
    have b5 : (S.getReg 5).toNat = e.toNat := a5 ▸ StRel.at_reg h1 h2 5 (by decide)
    rw [b1, b2, b3, b4, b5]
    refine flat.trans ?_
    have : (pushed S1).ctx = t'.ctx := rel1.ctx.symm
    have m : (pushed S1).memCfg = p.memCfg := rel1.memCfg₀
    rw [← this, ← m]
  · have := (hrel1.withMem hw1).ret0 (v := 0) (w := r.r0) (by rw [z1]; rfl) hret
    rw [e1] at this
    exact this
  · rw [eS]; exact final
  · rw [eS]; exact Nat.sub_le _ _
  · have sh := (rel1.mem.still rfl).1.symm
    have e : t'.ctx.txn.resizeDelta = S1.ctx.txn.resizeDelta := by rw [rel1.ctx]
    exact { sh with resize := e }
  · show _ = S1.ctx.txn.resizeDelta
    rw [rel1.ctx]

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.join_sound
