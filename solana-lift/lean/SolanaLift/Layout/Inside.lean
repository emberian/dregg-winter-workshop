-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Transaction
import Dsig.Tooth

/-!
# A program that goes through touched nothing outside what it was given

In Solana's present layout an account's data is a region of memory of its own, as long as the data (`Svm.Serialized.inputRegions`), and an address outside every region ends the run. So of an instruction that succeeded, each byte that one of the
program's own instructions read or wrote was in a region. With the SVM executor on the supported mapped layout (`MappedCall`), `LiveTrace` identifies each direct region with the account data read by `pullAccounts`, including after calls and
after any growth needed by a store. The bound on the region itself (`accepted_inside`) holds
of whatever program, and so of every handler of the vault, those that are written as machine code among them. What the runtime's functions read for a program goes by the same `Memory.translate`, and is not said here.

In the older layout, on whose runs the vault's theorems are (`SolanaLift.Vault.ProgramWorld`), it is not so of whatever program (`the_layouts_differ`): there a handler has to ask how long an account is. A handler that did not would still
do no more than those theorems say, for they are about every run that goes through there, and what goes through today goes through there too (`instructions_today_are_the_older_ones`).
-/

namespace SolanaLift.Layout
open Svm

set_option autoImplicit false

/-- `n` bytes from `l` on are in its region. -/
def Holds_ (m : Memory) (l : Loc) (n : Nat) : Prop := l.off + n ≤ (m.bytes l.region).size

theorem translate_holds {c : MemCfg} {m : Memory} {va : U64} {n : Nat} {w : Bool} {l : Loc} (n0 : 0 < n) (h : m.translate c va n w = some l) : Holds_ m l n := by
  have flat_ : ∀ {rid : RegionId} {size off : Nat}, size ≤ (m.bytes rid).size → (if n ≤ size - min off size then some (⟨rid, off⟩ : Loc) else none) = some l → Holds_ m l n := by
    intro rid size off sz e
    split at e
    · cases e; unfold Holds_; dsimp only; omega
    · cases e
  have ro : ∀ {off : Nat}, (if n ≤ (if w = true then 0 else m.rodata.size) - min off (if w = true then 0 else m.rodata.size) then some (⟨.rodata, off⟩ : Loc) else none) = some l → Holds_ m l n :=
    fun e => flat_ (by split <;> simp [Memory.bytes]) e
  have un : ∀ {off : Nat}, (if n ≤ 0 - min off 0 then some (⟨.unmapped, off⟩ : Loc) else none) = some l → Holds_ m l n := fun e => flat_ (Nat.zero_le _) e
  unfold Memory.translate at h
  dsimp only at h
  split at h
  · split at h
    · exact ro h
    · exact un h
  · split at h
    · exact un h
    · exact ro h
  · split at h
    · split at h
      · cases h
      · exact flat_ (by simp [Memory.bytes]) h
    · exact flat_ (by simp [Memory.bytes]) h
  · exact flat_ (by simp [Memory.bytes]) h
  · split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          unfold Holds_
          rw [bytes_input hr]; dsimp only; omega
  · exact un h

/-- The instruction that comes next in this state, if it is a load or a store, is one of bytes of a region. A store may make its account longer first, by what the runtime allows. -/
def Inside (p : Program) (t : VmState) : Prop := ∀ w i, p.text[t.pc]? = some w → decode p.version (RawInstr.ofWord w) = some i →
  match i with
  | .load sz _ src off => ∃ l, t.mem.translate p.memCfg (t.getReg src + sx16 off) sz.bytes false = some l ∧ Holds_ t.mem l sz.bytes
  | .store sz d off _ => ∃ l, (t.mem.growForWrite p.memCfg (t.getReg d + sx16 off) sz.bytes).translate p.memCfg (t.getReg d + sx16 off) sz.bytes true = some l ∧
      Holds_ (t.mem.growForWrite p.memCfg (t.getReg d + sx16 off) sz.bytes) l sz.bytes
  | _ => True

/-- `I` holds of each state that the run comes to. -/
def Along {τ : Type} (p : Program) (h : SyscallHandler τ) (I : VmState → Prop) : Nat → VmState → τ → Prop
  | 0, _, _ => True
  | n + 1, t, e => I t ∧ match step p t with
    | .next t' => Along p h I n t' e
    | .syscall k t' => match h k t' e with
      | ⟨.ok (), t'', e'⟩ => Along p h I n { t'' with cu := min t''.cu t'.cu } e'
      | _ => True
    | _ => True

theorem sz_pos (s : MemSz) : 0 < s.bytes := by cases s <;> decide

/-- A step that does not fault was one of bytes of a region. -/
theorem step_inside {p : Program} {t : VmState} (go : ∀ f s, step p t ≠ .fault f s) : Inside p t := by
  intro w i hw hi
  have e : ∃ cu, step p t = (exec p t.toMachine i).withCu t.toMachine cu := by
    unfold step at go ⊢
    cases hc : t.cu with
    | zero => rw [hc] at go; exact absurd rfl (go _ _)
    | succ cu => exact ⟨cu, by simp only [hw, hi]⟩
  obtain ⟨cu, e⟩ := e
  rw [e] at go
  cases i with
  | load sz d src off =>
    simp only [exec] at go
    cases h : t.mem.translate p.memCfg (t.getReg src + sx16 off) sz.bytes false with
    | none => rw [show t.toMachine.mem.translate p.memCfg (t.toMachine.getReg src + sx16 off) sz.bytes false = none from h] at go; exact absurd rfl (go _ _)
    | some l => exact ⟨l, h, translate_holds (sz_pos sz) h⟩
  | store sz d off src =>
    simp only [exec] at go
    cases h : (t.mem.growForWrite p.memCfg (t.getReg d + sx16 off) sz.bytes).translate p.memCfg (t.getReg d + sx16 off) sz.bytes true with
    | none =>
      rw [show (t.toMachine.mem.growForWrite p.memCfg (t.toMachine.getReg d + sx16 off) sz.bytes).translate p.memCfg (t.toMachine.getReg d + sx16 off) sz.bytes true = none from h] at go
      exact absurd rfl (go _ _)
    | some l => exact ⟨l, h, translate_holds (sz_pos sz) h⟩
  | _ => trivial

theorem run_inside {τ : Type} {p : Program} {h : SyscallHandler τ} : ∀ {n : Nat} {t : VmState} {e : τ}, (runFuel p h n t e).status = .ok () → Along p h (Inside p) n t e
  | 0, _, _, _ => trivial
  | n + 1, t, e, ok => by
    unfold runFuel at ok
    unfold Along
    cases hs : step p t with
    | next t' => rw [hs] at ok; exact ⟨step_inside (fun f s x => by rw [hs] at x; cases x), run_inside ok⟩
    | exit t' => exact ⟨step_inside (fun f s x => by rw [hs] at x; cases x), trivial⟩
    | fault f t' => rw [hs] at ok; cases ok
    | syscall k t' =>
      refine ⟨step_inside (fun f s x => by rw [hs] at x; cases x), ?_⟩
      rw [hs] at ok
      dsimp only at ok ⊢
      rcases hh : h k t' e with ⟨r, t'', e'⟩
      rw [hh] at ok
      cases r with
      | error x => trivial
      | ok u => exact run_inside ok

open SolanaLift.Refine SolanaLift.Path

/-- The account table that the runtime would read at this point, including
changes made by the program and any growth of its data regions. -/
structure LiveRegions (regions : Array RegionDesc) (instr : InstrInfo) (e : InvokeCtx) (m : Memory) : Prop where
  descriptors : e.regions = regions
  instruction : e.instr = instr
  direct : ∀ k d, regions[k]? = some d → d.direct = true →
    ∃ j a, d.account = some j ∧
      (pullAccounts regions instr e.txn m).instrAccount? instr j = some a ∧
      m.bytes (.input k) = a.data

theorem LiveRegions.bounds {regions : Array RegionDesc} {instr : InstrInfo} {e : InvokeCtx} {m : Memory}
    (live : LiveRegions regions instr e m) {k : Nat} {d : RegionDesc}
    (hd : regions[k]? = some d) (mapped : d.direct = true) {off n : Nat}
    (inside : Holds_ m ⟨.input k, off⟩ n) :
    ∃ j a, d.account = some j ∧ (pullAccounts regions instr e.txn m).instrAccount? instr j = some a ∧
      off + n ≤ a.data.size := by
  obtain ⟨j, a, hj, ha, data⟩ := live.direct k d hd mapped
  exact ⟨j, a, hj, ha, by rw [← data]; exact inside⟩

#tooth tooth_live_past_end : ∀ {regions : Array RegionDesc} {instr : InstrInfo} {e : InvokeCtx} {m : Memory}
    {k : Nat} {d : RegionDesc} {j : Nat} {a : Account},
    LiveRegions regions instr e m → regions[k]? = some d → d.direct = true → d.account = some j →
    (pullAccounts regions instr e.txn m).instrAccount? instr j = some a →
    ¬ Holds_ m ⟨.input k, a.data.size⟩ 1 := by
  intro regions instr e m k d j a live hd mapped hj ha bad
  obtain ⟨j', a', hj', ha', bound⟩ := live.bounds hd mapped bad
  rw [hj] at hj'
  cases hj'
  rw [ha] at ha'
  cases ha'
  omega

/-- Every decoded access to a direct account is bounded by its data length.
A store is checked against the account after the runtime's permitted growth. -/
structure LiveAccesses (p : Program) (regions : Array RegionDesc) (instr : InstrInfo)
    (t : VmState) (e : InvokeCtx) : Prop where
  load : ∀ w sz dst src off k pos d, p.text[t.pc]? = some w →
    decode p.version (RawInstr.ofWord w) = some (.load sz dst src off) →
    t.mem.translate p.memCfg (t.getReg src + sx16 off) sz.bytes false = some ⟨.input k, pos⟩ →
    regions[k]? = some d → d.direct = true →
    ∃ j a, d.account = some j ∧ (pullAccounts regions instr e.txn t.mem).instrAccount? instr j = some a ∧
      pos + sz.bytes ≤ a.data.size
  store : ∀ w sz dst off src k pos d, p.text[t.pc]? = some w →
    decode p.version (RawInstr.ofWord w) = some (.store sz dst off src) →
    let va := t.getReg dst + sx16 off
    let grown := t.mem.growForWrite p.memCfg va sz.bytes
    grown.translate p.memCfg va sz.bytes true = some ⟨.input k, pos⟩ →
    regions[k]? = some d → d.direct = true →
    ∃ j a, d.account = some j ∧ (pullAccounts regions instr e.txn grown).instrAccount? instr j = some a ∧
      pos + sz.bytes ≤ a.data.size

theorem Inside.live {p : Program} {regions : Array RegionDesc} {instr : InstrInfo}
    {t : VmState} {e : InvokeCtx} (inside : Inside p t) (before : LiveRegions regions instr e t.mem)
    (grow : ∀ va len, LiveRegions regions instr e (t.mem.growForWrite p.memCfg va len)) :
    LiveAccesses p regions instr t e := by
  constructor
  · intro w sz dst src off k pos d hw hi translated hd direct
    obtain ⟨l, eq, bound⟩ := inside w _ hw hi
    rw [translated] at eq
    cases eq
    exact before.bounds hd direct bound
  · intro w sz dst off src k pos d hw hi va grown translated hd direct
    obtain ⟨l, eq, bound⟩ := inside w _ hw hi
    change (t.mem.growForWrite p.memCfg (t.getReg dst + sx16 off) sz.bytes).translate
      p.memCfg (t.getReg dst + sx16 off) sz.bytes true = some ⟨.input k, pos⟩ at translated
    rw [translated] at eq
    cases eq
    exact (grow va sz.bytes).bounds hd direct bound

/-- The instruction and regions stay paired with the current invocation context
through ordinary steps, returning calls and the final exit. Both the memory
used for a load and the grown memory used for a store have a live account view. -/
def LiveTrace (p : Program) (h : SyscallHandler InvokeCtx) (regions : Array RegionDesc)
    (instr : InstrInfo) : Nat → VmState → InvokeCtx → Prop
  | 0, _, _ => False
  | n + 1, t, e =>
    Inside p t ∧ LiveAccesses p regions instr t e ∧ LiveRegions regions instr e t.mem ∧
    (∀ va len, LiveRegions regions instr e (t.mem.growForWrite p.memCfg va len)) ∧
    match step p t with
    | .next u => LiveTrace p h regions instr n u e
    | .syscall k u => LiveRegions regions instr e u.mem ∧
      ∃ v e', h k u e = ⟨.ok (), v, e'⟩ ∧ LiveTrace p h regions instr n { v with cu := min v.cu u.cu } e'
    | .exit u => LiveRegions regions instr e u.mem
    | .fault .. => False

private theorem live_of_worlds {T : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc}
    {metas : Array AccMeta} {e : InvokeCtx} {U : TxnCtx} {a b : Memory}
    (K : Known T instr regions metas) (regs : e.regions = regions) (ix : e.instr = instr)
    (W : Worlds 0 T instr regions (fun _ => False) U e.txn a b) (size : regions.size = b.input.size) :
    LiveRegions regions instr e b := by
  refine ⟨regs, ix, fun k d hd direct => ?_⟩
  rcases K.table.of_ k d hd with plain | ⟨j, m, head, hj, fresh, rfl, placed, -⟩
  · rw [plain.1] at direct; cases direct
  obtain ⟨r, x, hr, hx, -⟩ := W.region j m head d hj fresh placed
  have now := (W.pulled K size).done j m head d r x hj fresh placed hr hx
  rw [ite_eq_left (Array.getElem?_eq_some_iff.1 hd).1] at now
  exact ⟨j, _, placed.dataOf.2.1, instrAccount_of hj now, bytes_input hr⟩

private theorem trace_regions {P : Plan} {q : Program} (gap : q.version.stackFrameGaps = false)
    {I : InvokeCtx → InvokeCtx → VmState → VmState → Prop} {hs ht : SyscallHandler InvokeCtx}
    {E : U32 → VmState → InvokeCtx → Prop} {regions : Array RegionDesc} {instr : InstrInfo}
    (keep : ∀ {e e' s t s' t'}, I e e' s t → VmSame P s' t' → VmStep s t s' t' → I e e' s' t')
    (meter : ∀ {e e' s t} (n : Nat), I e e' s t → I e e' { s with cu := n } { t with cu := n })
    (H : ∀ k s t e e', VmSame P s t → I e e' s t → E k t e' ∨ Onward P I (hs k s e) (ht k t e'))
    (live : ∀ {e e' s t}, I e e' s t → LiveRegions regions instr e' t.mem ∧
      ∀ va len, LiveRegions regions instr e' (t.mem.growForWrite q.memCfg va len)) :
    ∀ (n : Nat) (s t : VmState) (e e' : InvokeCtx), VmSame P s t → I e e' s t →
      ¬ Meets q ht E n t e' → (runFuel q ht n t e').status = .ok () →
      LiveTrace q ht regions instr n t e'
  | 0, _, _, _, _, _, _, _, ok => by cases ok
  | n + 1, s, t, e, e', sm, inv, clear_, ok => by
    have st := step_same gap sm
    have inside : Inside q t := step_inside fun f u fault => by
      unfold runFuel at ok
      rw [fault] at ok
      cases ok
    unfold LiveTrace
    refine ⟨inside, inside.live (live inv).1 (live inv).2, (live inv).1, (live inv).2, ?_⟩
    unfold Meets at clear_
    unfold runFuel at ok
    cases hy : step q t with
    | next t' =>
      rw [hy] at st clear_ ok
      obtain ⟨s', -, v, step_⟩ := st
      exact trace_regions (I := I) (E := E) (hs := hs) (ht := ht) (regions := regions) (instr := instr) gap keep meter H live n s' t' e e' v (keep inv v step_) clear_ ok
    | exit t' =>
      rw [hy] at st
      obtain ⟨s', -, v, step_⟩ := st
      exact (live (keep inv v step_)).1
    | fault f t' => rw [hy] at ok; cases ok
    | syscall k t' =>
      rw [hy] at st clear_ ok
      obtain ⟨s', -, v, step_⟩ := st
      have inv' := keep inv v step_
      refine ⟨(live inv').1, ?_⟩
      have onward := (H k s' t' e e' v inv').resolve_left fun h => clear_ (.inl h)
      dsimp only at clear_ ok
      rcases hh : ht k t' e' with ⟨r, u, f⟩
      rw [hh] at clear_ ok onward
      cases r with
      | error _ => cases ok
      | ok z =>
        obtain ⟨s'', e'', -, same, next_⟩ := onward
        refine ⟨u, f, by first | rfl | exact hh, trace_regions (I := I) (E := E) (hs := hs) (ht := ht) (regions := regions) (instr := instr) gap keep meter H live n
          { s'' with cu := min u.cu t'.cu } { u with cu := min u.cu t'.cu } e'' f
          { same with cu := rfl } (meter _ next_) (fun m => clear_ (.inr m)) ok⟩

/-- Conditions under which the supported SVM executor keeps its account
correspondence. These are the loader and call restrictions of `program_follows`. -/
structure MappedCall (invoke : Invoker) (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo)
    (cu : Nat) (rp : ReadyProgram) (depth : Nat) : Prop where
  runtime : invoke = executeInstrN depth env
  loaded : rp.program = rp.loaded.toProgram env.features
  regions : env.features.active .virtual_address_space_adjustments = true
  direct : env.features.active .account_data_direct_mapping = true
  gapless : rp.loaded.version.stackFrameGaps = false
  cap : t.resizeDelta ≤ maxAccountDataAllocsPerTxn
  sane : Sane t
  named : Named t instr
  ordinary : ∀ p, t.programKey? instr = some p → ¬ Keeper p
  supported : ¬ Reaches (LeftOut (Skips env depth) env.features rp.program.memCfg) invoke env t instr cu rp

private theorem mapped_trace {invoke : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo}
    {cu depth : Nat} {rp : ReadyProgram} {sr : Serialized}
    (call : MappedCall invoke env t instr cu rp depth)
    (ok : serializeParameters (.ofFeatures env.features) t instr false = .ok sr)
    (ran : (runFuel rp.program (syscallHandler env.features rp.program.memCfg invoke)
      (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr)
      (startCtx env t instr sr)).status = .ok ()) :
    LiveTrace rp.program (syscallHandler env.features rp.program.memCfg invoke) sr.regions instr
      (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr)
      (startCtx env t instr sr) := by
  obtain ⟨l, p⟩ := rp
  obtain ⟨rfl, loaded, vas, direct, v, cap, sane, named, own, supported⟩ := call
  change p = l.toProgram env.features at loaded
  subst p
  let old : ExecEnv := { env with features := { env.features with active := fun x =>
    if x = .virtual_address_space_adjustments ∨ x = .account_data_direct_mapping then false else env.features.active x } }
  have F : Layouts old.features env.features := ⟨rfl, vas, direct, fun x h h' => by simp [old, h, h']⟩
  have res := named.there
  obtain ⟨count, pk, prog⟩ := began ok
  obtain ⟨sr', hs, M, addr', -⟩ := serialize_mapped (.ofFeatures env.features) F.regions F.direct t instr pk count prog res
  rw [ok] at hs
  cases hs
  obtain ⟨sr', hs, Tb, -⟩ := serialize_places (.ofFeatures env.features) F.regions F.direct pk count prog res
  rw [ok] at hs
  cases hs
  obtain ⟨flat, -, inp, regs, buf, addr, -, mets⟩ := noted_same F count prog res Tb
  have K : Known t instr sr.regions sr.metas := ⟨Tb, named.few⟩
  have r2 := F.rest .provide_instruction_data_offset_in_vm_r2 (by decide) (by decide)
  have S : (Shape.of (.ofFeatures env.features) t instr).size = (legacyBuf (.ofFeatures env.features) t instr pk).size :=
    (legacyBuf_size _ t instr pk).symm
  let P := planOf sr.regions M.chained M.nonempty
  let s := startVm old t instr (cu - heapCost env.heapSize) ⟨l, l.toProgram old.features⟩ flat
  let u := startVm env t instr (cu - heapCost env.heapSize) ⟨l, l.toProgram env.features⟩ sr
  have start : VmSame P s u := by
    refine ⟨?_, rfl, rfl, rfl, cut_start res S M Tb rfl rfl rfl (by show flat.inputRegions t instr = _; rw [inp, buf]) rfl⟩
    simp only [s, u, startVm, Program.initState, r2, addr, addr']
    rfl
  have small : P.end_ ≤ 2^32 := by
    rw [← start.mem.long]
    have len : (s.mem.bytes (.input 0)).size = (legacyBuf (.ofFeatures env.features) t instr pk).size := by
      simp [s, Memory.bytes, startVm, Program.initState, inp, wholeInput, buf]
    rw [len]
    exact short_input _ pk count res sane.sizes named.data
  have tb : Tables (fun _ => False) t t :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  have W := start_worlds (lag := 0) (sr := sr) Tb M res tb (fun _ _ => id)
    (by rw [Int.natCast_zero, Int.add_zero]) cap (a := s.mem) (b := u.mem) rfl rfl rfl
  have room : Roomy sr.regions u.mem := by
    intro k d r j hd hr ha
    rcases Tb.of_ k d hd with plain | ⟨j', m, h, hj, fj, e, placed, -⟩
    · rw [plain.2.1] at ha; cases ha
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (named.there j' hj fj).1
      have hx : t.accounts[idxOf instr j']? = some x := hx
      have ia : t.instrAccount? instr j' = some x := instrAccount_of hj hx
      change (sr.inputRegions t instr)[k]? = some r at hr
      simp only [Serialized.inputRegions, Array.getElem?_map, hd, Option.map_some, Option.some.injEq] at hr
      rw [← hr]
      simp only [placed.dataOf.1, placed.dataOf.2.1, Option.bind_some, ia, ite_true]
      exact sane.sizes _ x hx
  have pr := F.program l
  have ga : (l.toProgram env.features).memCfg.stackGaps = false := by
    have v' : (l.toProgram env.features).version.stackFrameGaps = false := v
    simp only [Program.memCfg, Program.stackGaps, v', Bool.false_and]
  have ga₀ : (l.toProgram old.features).memCfg.stackGaps = false := by
    have v' : (l.toProgram env.features).version.stackFrameGaps = false := v
    rw [pr]
    simp only [older, Program.memCfg, Program.stackGaps, v', Bool.false_and]
  have fo : Follows (Skips env depth) (executeInstrN depth old) (executeInstrN depth env) :=
    executes (env := old) F depth
  refine trace_regions (P := P) (q := l.toProgram env.features) v
    (I := Going 0 t t instr sr.regions sr.metas P (fun _ => False) old.features env.features)
    (hs := syscallHandler old.features (l.toProgram old.features).memCfg (executeInstrN depth old))
    (E := LeftOut (Skips env depth) env.features (l.toProgram env.features).memCfg)
    (fun G v st => G.step rfl v st)
    (fun _ G => ⟨⟨G.beside.ctx, G.beside.ix, G.beside.regs, G.beside.worlds, G.beside.cut⟩,
      G.caller, G.dep, G.sane, G.room, G.kin, G.still, G.rest⟩)
    (fun k s t e e' sm G => call_onward (ch := M.chained) (ne := M.nonempty) fo small res
      (fun _ _ => id) (fun _ _ nope => False.elim nope) own (by rw [pr]; rfl)
      ga₀ ga (by rw [pr]; rfl) k s t e e' sm G)
    ?_ _ s u (startCtx old t instr flat) _ start ?_ (fun hit => supported ⟨sr, ok, hit⟩) ran
  · intro e e' s' t' G
    have B := G.beside
    refine ⟨live_of_worlds K B.regs B.ix B.worlds B.cut.count.symm, fun va len => ?_⟩
    have cut := B.cut.grow (l.toProgram env.features).memCfg va len
    exact live_of_worlds K B.regs B.ix (B.worlds.step K (grown_grow _ _ _ _) rfl cut) cut.count.symm
  · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, F.rest, mets, rfl, rfl, rfl, rfl⟩, rfl, rfl, W, start.mem⟩,
      ⟨K, F, rfl, rfl, ⟨_, regs⟩, rfl, ⟨rfl, rfl⟩, count⟩, rfl, sane, room, .refl _,
      fun k _ x y hx hy => by change t.accounts[k]? = some y at hy; rw [hx] at hy; cases hy; exact ⟨rfl, rfl, rfl⟩,
      fun _ _ => rfl⟩

/-- Every successful instruction stays inside its regions. The region data at
entry come from the instruction's accounts. In supported mapped runs, the
same correspondence holds at every access against the live account table. -/
theorem accepted_inside {invoke : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {rp : ReadyProgram} (went : (bpfExecute invoke env t instr cu rp false).result = .ok ()) :
    ∃ sr, serializeParameters (.ofFeatures env.features) t instr false = .ok sr ∧
      Along rp.program (syscallHandler env.features rp.program.memCfg invoke) (Inside rp.program) (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr) ∧
      (∀ (k : Nat) (d : RegionDesc), sr.regions[k]? = some d → d.direct = true → ∀ j a,
        d.account = some j → t.instrAccount? instr j = some a →
        (startVm env t instr (cu - heapCost env.heapSize) rp sr).mem.bytes (.input k) = a.data) ∧
      ∀ depth, MappedCall invoke env t instr cu rp depth →
        LiveTrace rp.program (syscallHandler env.features rp.program.memCfg invoke) sr.regions instr
          (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr)
          (startCtx env t instr sr) := by
  unfold bpfExecute at went
  cases hs : serializeParameters (.ofFeatures env.features) t instr false with
  | error e => simp only [hs, Id.run] at went; cases went
  | ok sr =>
    have ran : (runFuel rp.program (syscallHandler env.features rp.program.memCfg invoke)
        (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr)
        (startCtx env t instr sr)).status = .ok () := by
      simp only [hs, Id.run, pure_bind] at went
      by_cases h1 : heapCost env.heapSize > cu
      · simp only [h1, ↓reduceIte] at went; cases went
      by_cases h2 : env.heapSize > heapMax
      · simp only [h1, h2, ↓reduceIte] at went; cases went
      simp only [h1, h2, ↓reduceIte] at went
      cases ho : (runFuel rp.program (syscallHandler env.features rp.program.memCfg invoke) (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr)).status with
      | ok u => rfl
      | error x =>
        exfalso
        have run_ : (run rp.program (syscallHandler env.features rp.program.memCfg invoke) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr)).status = .error x := ho
        unfold startVm startCtx at run_
        rw [run_] at went
        cases x with
        | gap g => cases went
        | failed f =>
          dsimp only at went
          repeat' split at went
          all_goals cases went
    refine ⟨sr, rfl, run_inside ran, fun k d hd direct j a ha hj => ?_, fun _ call => mapped_trace call hs ran⟩
    · have : (sr.inputRegions t instr)[k]? = some { vaddrOffset := d.vaddrOffset, data := a.data, addressSpaceReserved := d.addressSpaceReserved, writable := d.writable, hostBase := 0 } := by
        unfold Serialized.inputRegions
        rw [Array.getElem?_map, hd]
        simp [direct, ha, hj]
      exact bytes_input (m := (startVm env t instr (cu - heapCost env.heapSize) rp sr).mem) (i := k) this

#assert_std_axioms translate_holds run_inside LiveRegions.bounds Inside.live tooth_live_past_end accepted_inside
end SolanaLift.Layout
