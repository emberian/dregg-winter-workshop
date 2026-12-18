import SolanaLift.Refine.RunSyscalls
import Svm.Proof.Lib.SysvarCache

/-!
# trjitt's sysvar getters are the runtime's

trjitt's built-in handler serves `sol_get_clock_sysvar`, `sol_get_rent_sysvar` and
`sol_get_sysvar` from the slot's sysvar table its syscall configuration carries
(`SyscallCfg.sysvars`); the runtime's handler serves them from the invocation context's sysvar
cache (`Svm.InvokeCtx.sysvars`). This file proves, key by key, that whenever trjitt's handler
continues the runtime's completes from a related state, charges the same units, writes the same
bytes at the same place and sets the same register 0, on every context the table describes
(`SysvarCtx`).

* `SysvarCtx c env`: the table serves what the cache serves for every id (`Svm.SysvarCache.byId`),
  the cache holds each sysvar's encoding (`Svm.SysvarCache.Coherent`, which
  `Svm.SlotBank.sysvars_coherent` proves of every slot's cache), the program is not the
  deprecated loader's, and `paramAddrRestrict` is the feature `syscall_parameter_address_restrictions`.
* `svOnFrame`: a typed getter stops unless its destination lies on the stack or the heap, the
  placement the symbolic executor's rule makes (`Sym.sysTyped`), where trjitt and the runtime
  compute the same host address (`hostOffset_frame`); `sysOk_svOnFrame` keeps the executor's
  assumption.
* `clock_keyRel`, `rent_keyRel`, `getSysvar_keyRel`: `KeyRelOn (SysvarCtx c)` for each key.
* `run_keyRelOn`: a trjitt run whose keys each meet `KeyRelOn` under a context invariant is a
  completed `Svm.run`.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-! ## The context the table describes -/

/-- What trjitt's sysvar getters under the syscall configuration `c` need of the runtime's
    invocation context `env`. Who discharges it: the execution environment of a transaction
    (`table` from the table being built from the bank's cache, `tableOf`; `coherent` from
    `Svm.SlotBank.sysvars_coherent`; `live` and `restrict` from the invocation). -/
structure SysvarCtx (c : SyscallCfg) (env : Svm.InvokeCtx) : Prop where
  table : ∀ id, c.sysvars.find id = env.sysvars.byId id
  coherent : env.sysvars.Coherent
  live : env.isDeprecated = false
  restrict : env.features.active .syscall_parameter_address_restrictions = c.paramAddrRestrict

theorem clockId_eq : SYSVAR_CLOCK_ID = Svm.Pubkey.sysvarClock.bytes := rfl
theorem rentId_eq : SYSVAR_RENT_ID = Svm.Pubkey.sysvarRent.bytes := rfl

/-- The table's clock is the encoding of the cache's. -/
theorem SysvarCtx.clock {c : SyscallCfg} {env : Svm.InvokeCtx} (h : SysvarCtx c env) {d : ByteArray}
    (hf : c.sysvars.find SYSVAR_CLOCK_ID = some d) :
    ∃ x, env.sysvars.clock = some x ∧ x.encode = d := by
  rw [h.table, Svm.SysvarCache.byId_eq h.coherent, if_pos clockId_eq] at hf
  cases hc : env.sysvars.clock with
  | none => rw [hc] at hf; cases hf
  | some x => rw [hc] at hf; exact ⟨x, rfl, Option.some.inj hf⟩

/-- The table's rent is the encoding of the cache's. -/
theorem SysvarCtx.rent {c : SyscallCfg} {env : Svm.InvokeCtx} (h : SysvarCtx c env) {d : ByteArray}
    (hf : c.sysvars.find SYSVAR_RENT_ID = some d) :
    ∃ x, env.sysvars.rent = some x ∧ x.encode = d := by
  rw [h.table, Svm.SysvarCache.byId_eq h.coherent, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rentId_eq] at hf
  cases hc : env.sysvars.rent with
  | none => rw [hc] at hf; cases hf
  | some x => rw [hc] at hf; exact ⟨x, rfl, Option.some.inj hf⟩

/-! ## The keys name the getters -/

theorem key_clock (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_GET_CLOCK_SYSVAR = some "sol_get_clock_sysvar" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_rent (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_GET_RENT_SYSVAR = some "sol_get_rent_sysvar" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- `sol_get_sysvar` is registered when its feature is active. -/
theorem key_getSysvar (f : Svm.FeatureSet) (hf : f.active .get_sysvar_syscall_enabled = true) :
    Svm.syscallByKey f false SYS_SOL_GET_SYSVAR = some "sol_get_sysvar" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  rw [hf]
  cases f.active .enable_sha512_syscall <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-! ## Destinations on the stack or the heap -/

/-- Whether the slice `[a, a + len)` trjitt writes lies on the stack or the heap. -/
def onFrame (cfg : AgaveConfig) (t : VmState) (a len : UInt64) : Bool :=
  match locateWrite cfg t.mem a len with
  | some (.stack, _) | some (.heap, _) => true
  | _ => false

theorem onFrame_spec {cfg : AgaveConfig} {t : VmState} {a len : UInt64} (h : onFrame cfg t a len = true) :
    ∃ d off, locateWrite cfg t.mem a len = some (d, off) ∧ (d = .stack ∨ d = .heap) := by
  unfold onFrame at h
  split at h
  · exact ⟨_, _, by assumption, Or.inl rfl⟩
  · exact ⟨_, _, by assumption, Or.inr rfl⟩
  · cases h

/-- The size of a typed getter's struct: 40 bytes of clock, 24 of rent. -/
def typedLen (key : UInt32) : UInt64 := if key = SYS_SOL_GET_CLOCK_SYSVAR then 40 else 24

/-- `sys`, except that a typed sysvar getter stops the program unless its destination lies on
    the stack or the heap: the only placement the symbolic executor's rule makes (`Sym.sysTyped`). -/
def svOnFrame (cfg : AgaveConfig) (sys : SyscallHandler) : SyscallHandler := fun key t =>
  if key = SYS_SOL_GET_CLOCK_SYSVAR ∨ key = SYS_SOL_GET_RENT_SYSVAR then
    if onFrame cfg t (t.getReg 1) (typedLen key) then sys key t else .halt .syscallAbort t
  else sys key t

theorem svOnFrame_ne {cfg : AgaveConfig} {sys : SyscallHandler} {key : UInt32}
    (h1 : key ≠ SYS_SOL_GET_CLOCK_SYSVAR) (h2 : key ≠ SYS_SOL_GET_RENT_SYSVAR) (t : VmState) :
    svOnFrame cfg sys key t = sys key t := by
  unfold svOnFrame
  rw [if_neg (fun h => h.elim h1 h2)]

theorem typedLen_of {key : UInt32} {id : ByteArray} {size n : Nat} {cost : UInt64}
    (h : Decompile.Sym.TypedSysvar key id size n cost) : typedLen key = n.toUInt64 := by
  rcases h with ⟨rfl, -, -, rfl, -⟩ | ⟨rfl, -, -, rfl, -⟩ <;> rfl

/-- `svOnFrame` keeps the executor's assumption: its rule for the typed getters writes on the
    stack or the heap. -/
theorem sysOk_svOnFrame {ks : List UInt32} {cfg : AgaveConfig} {sv : SysvarTable}
    {height : Nat} {cr : Trjitt.SvmSyscalls.Crypto}
    {sys : SyscallHandler} (h : Decompile.Sym.SysOkOn ks cfg sv height cr sys) :
    Decompile.Sym.SysOkOn ks cfg sv height cr (svOnFrame cfg sys) := by
  refine ⟨fun hm t hc' hcost hpre => ?_, fun hm t hc' hcost hpre => ?_,
    fun hm t hc' hcost hpre => ?_, fun hm t hc' hcost hz h1 h2 h4 => ?_,
    fun hm t hc' hcost hpre => ?_,
    fun key id size n cost hty hm t hc' hcost hout hloc b hf hsz => ?_,
    fun hm t hc' hcost hout hdst buf o hres hov b hf => ?_, fun hm t hc' hcost => ?_,
    fun hm t hc' hcost hd seeds pid hr hsz => ?_,
    fun hm t hc' hd seeds pid hr k hh hf hsz hcost ho hb hap => ?_⟩
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.memcpy hm t hc' hcost hpre
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.memmove hm t hc' hcost hpre
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.memset hm t hc' hcost hpre
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.memcmp hm t hc' hcost hz h1 h2 h4
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.log hm t hc' hcost hpre
  · obtain ⟨d, off, hl, hw, hd, hal8⟩ := hloc
    have hslot : onFrame cfg t (t.getReg 1) (typedLen key) = true := by
      rw [typedLen_of hty]; unfold onFrame; rw [hl]; rcases hd with rfl | rfl <;> rfl
    have hkey : key = SYS_SOL_GET_CLOCK_SYSVAR ∨ key = SYS_SOL_GET_RENT_SYSVAR := by
      rcases hty with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    unfold svOnFrame
    rw [if_pos hkey, if_pos hslot]
    exact h.typed key id size n cost hty hm t hc' hcost hout ⟨d, off, hl, hw, hd, hal8⟩ b hf hsz
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.getSysvar hm t hc' hcost hout hdst buf o hres hov b hf
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.stackHeight hm t hc' hcost
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.create hm t hc' hcost hd seeds pid hr hsz
  · rw [svOnFrame_ne (by decide) (by decide)]; exact h.find hm t hc' hd seeds pid hr k hh hf hsz hcost ho hb hap

/-! ## Runs under a context invariant -/

/-- A key that meets `KeyRel` meets `KeyRelOn` for any `P`. -/
theorem KeyRel.on {p : Svm.Program} {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32}
    {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx} (hk : KeyRel p E key sysJ h)
    (P : VmState → Svm.InvokeCtx → Prop) : KeyRelOn P p E key sysJ h :=
  fun j s env hs _ => hk j s env hs trivial

theorem keyRelOn_restrict {P : VmState → Svm.InvokeCtx → Prop} {p : Svm.Program}
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {keys : List UInt32} {sysJ : SyscallHandler}
    {h : Svm.SyscallHandler Svm.InvokeCtx} (hk : ∀ key ∈ keys, KeyRelOn P p E key sysJ h) (key : UInt32) :
    KeyRelOn P p E key (restrict keys sysJ) h := by
  intro j s env hs hP
  unfold restrict
  by_cases hkey : key ∈ keys
  · rw [ite_eq_left hkey]; exact hk key hkey j s env hs hP
  · rw [ite_eq_right hkey]; trivial

theorem keyRelOn_cmpOnFrame {P : VmState → Svm.InvokeCtx → Prop} {p : Svm.Program}
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32} {cfg : AgaveConfig} {sys : SyscallHandler}
    {h : Svm.SyscallHandler Svm.InvokeCtx} (hk : key ≠ SYS_SOL_MEMCMP) (hr : KeyRelOn P p E key sys h) :
    KeyRelOn P p E key (cmpOnFrame cfg sys) h := by
  intro j s env hs hP
  rw [cmpOnFrame_ne hk]
  exact hr j s env hs hP

theorem keyRelOn_svOnFrame {P : VmState → Svm.InvokeCtx → Prop} {p : Svm.Program}
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32} {cfg : AgaveConfig} {sys : SyscallHandler}
    {h : Svm.SyscallHandler Svm.InvokeCtx} (h1 : key ≠ SYS_SOL_GET_CLOCK_SYSVAR)
    (h2 : key ≠ SYS_SOL_GET_RENT_SYSVAR) (hr : KeyRelOn P p E key sys h) :
    KeyRelOn P p E key (svOnFrame cfg sys) h := by
  intro j s env hs hP
  rw [svOnFrame_ne h1 h2]
  exact hr j s env hs hP

/-- **`HandlerRel` from `KeyRelOn`**, the keys related on every context of `I`, which their moves
    `E` keep. -/
theorem handlerRel_of_keyRelOn {p : Svm.Program} {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop}
    {I : Svm.InvokeCtx → Prop} {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx}
    (hk : ∀ key, KeyRelOn (fun _ c => I c) p E key sysJ h) (hE : ∀ a b, I a → E a b → I b) :
    HandlerRel p I sysJ h := by
  intro key j s env hs hI
  have := hk key j s env hs hI
  revert this
  cases sysJ key j with
  | cont j' =>
    rintro ⟨s', env', hx, hE', hrel, hres⟩
    exact ⟨s', env', hx, hE _ _ hI hE', hrel, hres⟩
  | halt c t => cases c <;> exact id

/-- **A run of trjitt's machine is a run of `Svm`'s interpreter under `h`** when every key meets
    `KeyRelOn` on the contexts of `I`, whose moves `E` keep `I`. Who discharges the hypotheses:
    as in `run_keyRel`; `hI` the invocation's context. -/
theorem run_keyRelOn {prog : VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {I : Svm.InvokeCtx → Prop}
    {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx}
    (hk : ∀ key, KeyRelOn (fun _ c => I c) p E key sysJ h) (hE : ∀ a b, I a → E a b → I b)
    {fuel : Nat} {j out : VmState} {s : Svm.VmState} {c : Svm.InvokeCtx} (hs : StateRel p j s)
    (hI : I c) (hr : runFuel prog sysJ fuel j = .halt .ok out) :
    ∃ s' c', Svm.run p h s c = .exit s' c' ∧ I c' ∧ StateRel p out s' ∧
      s'.mem.resizeDelta = s.mem.resizeDelta :=
  runRefines prog p I _ _ fuel j out s c hp (handlerRel_of_keyRelOn hk hE) hs hI hr

/-! ## The runtime's sysvar destination -/

namespace Sys
open Svm Svm.Sys

/-- `sysvarOut`, when the units cover its charge, the program is not the deprecated loader's,
    the destination passes the parameter-address rule and `translateMut` returns `l?`. -/
theorem Ret.sysvarOut {out align sz cost : Nat} {isSlice : Bool} {st : SysState} {l? : Option Loc}
    (hc : cost ≤ st.vm.cu) (hdep : st.ctx.isDeprecated = false)
    (hres : ¬(st.ctx.features.active .syscall_parameter_address_restrictions = true ∧
      out ≥ inputRegionStart.toNat))
    (htm : Ret (Svm.Sys.translateMut [{ vaddr := out, align, sz, isSlice }]) (withCu st cost) [l?]
      (withCu st cost)) :
    Ret (Svm.Sys.sysvarOut out align sz cost isSlice) st l? (withCu st cost) := by
  unfold Svm.Sys.sysvarOut
  refine Ret.bind (Ret.charge hc) (Ret.bind (Ret.getCtx _) ?_)
  refine Ret.ite_neg (by simp [withCu, hdep]) (Ret.ite_neg (by simpa [withCu] using hres) ?_)
  exact Ret.bind htm (Ret.pure _ _)

/-- `translateMut` of an empty slice translates nothing. -/
theorem Ret.translateMut_empty (vaddr : Nat) (s : SysState) :
    Ret (Svm.Sys.translateMut [{ vaddr, align := 1, sz := 0, isSlice := true }]) s [none] s := by
  have e : Svm.Sys.translateMut [{ vaddr, align := 1, sz := 0, isSlice := true }] = (do
      let l ← Svm.Sys.sliceSt vaddr 1 0
      Pure.pure [l]) := by
    unfold Svm.Sys.translateMut
    simp
  rw [e]
  refine Ret.bind ?_ (Ret.pure _ _)
  unfold Svm.Sys.sliceSt
  exact Ret.ite_neg (by unfold longMax; omega) (Ret.ite_pos rfl (Ret.pure _ _))

end Sys

/-- A continuing syscall's state with register 0 set to `v`. -/
theorem rel_resultR {p : Svm.Program} {j : VmState} {s : Svm.VmState} (h : StateRel p j s)
    {c1 : Int64} {c : Nat} (hcu : c1.toInt = j.cu.toInt - c) (hc : c ≤ s.cu) {mem : GuestMem}
    {M : Svm.Memory} (hm : MemRel p.memCfg mem M) (v : UInt64) :
    StateRel p ({ j with cu := c1, mem := mem }.setReg 0 v)
      ⟨(s.toMachine.setReg 0 v).setMem M, s.cu - c⟩ := by
  have h0 := h.cu_toInt
  have hs := h.cuSmall
  have h1 : StateRel p { j with cu := c1, mem := mem } ⟨s.toMachine.setMem M, s.cu - c⟩ :=
    { h with
      cuSmall := by simp; omega
      cu := by
        apply Int64.toInt_inj.mp
        show c1.toInt = (Int64.ofInt ((s.cu - c : Nat) : Int)).toInt
        rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by simp [Int64.size]; omega)]
        omega
      mem := hm }
  exact StateRel.setReg h1 (r := 0) (r' := 0) rfl v

/-! ## One slice write, both sides -/

/-- **A slice trjitt writes is one the runtime translates and writes alike.** A nonempty write
    `B` trjitt's handler completes at `a` lands where `Svm` translates `[a, a + |B|)` for writing,
    and writing `B` there on both sides keeps the memories related. -/
theorem write_rel {cfgT : AgaveConfig} {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory}
    (hgap : cfgT.enableStackFrameGaps = cfg.stackGaps) (hfs : cfgT.stackFrameSize = 4096)
    (hm : MemRel cfg j s) {a : UInt64} {B : ByteArray} {mem' : GuestMem} (hz : B.size ≠ 0)
    (hw : writeGuestSlice cfgT j a B = some mem') :
    ∃ ld dst off, s.translate cfg a B.size true = some ld ∧ ld.region ≠ .unmapped ∧
      locateWrite cfgT j a (UInt64.ofNat B.size) = some (dst, off) ∧ ld.off = off ∧
      B.size ≤ 2 ^ 32 ∧ (dst = .stack ∨ dst = .heap → s.hostAddr ld = off) ∧
      MemRel cfg mem' (s.setBytes ld.region (B.copySlice 0 (s.bytes ld.region) ld.off B.size)) := by
  unfold writeGuestSlice at hw
  rw [if_neg (by simpa using hz)] at hw
  have hlt : B.size < UInt64.size := by
    by_cases h : B.size ≥ UInt64.size
    · rw [if_pos (by simpa using h)] at hw; cases hw
    · omega
  rw [if_neg (by simp; omega)] at hw
  have hn : (UInt64.ofNat B.size).toNat = B.size := UInt64.toNat_ofNat_of_lt' hlt
  have hz' : UInt64.ofNat B.size ≠ 0 := fun h0 => hz (by rw [← hn, h0]; rfl)
  obtain ⟨dst, off, hl, hwr, hmem⟩ := Decompile.Contract.blit_spec hz' hw
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew, hhost⟩ :=
    write_slice hgap hfs hm hz' hl hwr
  rw [hn] at htd hfit hmem
  refine ⟨ld, dst, off, htd, hud, hl, hldoff, by omega, hhost, ?_⟩
  rw [hmem]
  refine hnew _ _ (blitBytesSlice_size ..) ?_ ?_
  · rw [copy_blit (by omega), blitBytesSlice_size]
  · intro i hi
    rw [blitBytesSlice_size] at hi
    rw [copy_blit (by omega), Decompile.Contract.blit_get! _ _ _ _ _ (by omega) hfit,
      Decompile.Contract.blit_get! _ _ _ _ _ (by omega) (by omega), hldoff]
    by_cases hin : off ≤ i ∧ i < off + B.size
    · rw [ite_eq_left hin, ite_eq_left hin]
    · rw [ite_eq_right hin, ite_eq_right hin]
      exact hold i hi

/-- trjitt's sysvar destination check, read as the runtime's. -/
theorem outOk_parts {c : SyscallCfg} {out : UInt64} (h : sysvarOutOk c out = true) :
    c.checkAligned = true ∧ ¬(c.paramAddrRestrict = true ∧ 0x400000000 ≤ out) := by
  unfold sysvarOutOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  refine ⟨h.1, fun ⟨h1, h2⟩ => ?_⟩
  rcases h.2 with h3 | h3
  · rw [h1] at h3; cases h3
  · exact h3 h2

theorem restrict_svm {c : SyscallCfg} {env : Svm.InvokeCtx} (hP : SysvarCtx c env) {out : UInt64}
    (h : ¬(c.paramAddrRestrict = true ∧ 0x400000000 ≤ out)) :
    ¬(env.features.active .syscall_parameter_address_restrictions = true ∧
      out.toNat ≥ Svm.inputRegionStart.toNat) := by
  rintro ⟨h1, h2⟩
  rw [hP.restrict] at h1
  exact h ⟨h1, UInt64.le_iff_toNat_le.mpr h2⟩

/-! ## The typed getters -/

/-- **A typed sysvar getter** (`sol_get_clock_sysvar`, `sol_get_rent_sysvar`), its destination
    on the stack or the heap (`svOnFrame`): whenever trjitt's handler continues, the runtime's
    body charges the same units, translates the same aligned destination and writes the table's
    bytes there, given that its body does so once `sysvarOut` has returned (`hbody`).

    Who discharges the hypotheses: `hcr` the program certificate (`ProgRel.cfgRel`); `hn`, `ht`
    the key's name and body (`key_clock`, `rfl`); `hbody` the body (`clock_body`, `rent_body`). -/
theorem typed_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) {key : UInt32} {id : ByteArray} {size n : Nat} {cost : UInt64}
    (hty : Decompile.Sym.TypedSysvar key id size n cost) {name : String} {sc : Svm.Syscall}
    (hn : Svm.syscallByKey f false key = some name) (ht : Svm.Sys.byName? invoke name = some sc)
    (hbody : ∀ (st : Svm.SysState) (l : Svm.Loc) (d : ByteArray) (a2 a3 a4 a5 : Nat),
      SysvarCtx c st.ctx → c.sysvars.find id = some d → d.size = size →
      Sys.Ret (Svm.Sys.sysvarOut (st.vm.getReg 1).toNat 8 n cost.toNat) st (some l)
        (Sys.withCu st cost.toNat) →
      Sys.Ret (sc (st.vm.getReg 1).toNat a2 a3 a4 a5) st ()
        (Sys.withR0 (Sys.withMem (Sys.withCu st cost.toNat)
          (st.vm.mem.setBytes l.region ((d ++ zeroBytes (n - size)).copySlice 0
            (st.vm.mem.bytes l.region) l.off (d ++ zeroBytes (n - size)).size))) 0)) :
    KeyRelOn (fun _ env => SysvarCtx c env) p Eq key (svOnFrame c.vm (solanaBuiltinSyscallHandler c))
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hP
  have hkey : key = SYS_SOL_GET_CLOCK_SYSVAR ∨ key = SYS_SOL_GET_RENT_SYSVAR := by
    rcases hty with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have e : solanaBuiltinSyscallHandler c key j = typedSysvar c id size n cost j := by
    rcases hty with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rfl
  have hn0 : 0 < n ∧ n ≤ 40 ∧ size ≤ n ∧ cost.toNat ≤ 140 := by
    rcases hty with ⟨-, -, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩ <;> decide
  unfold svOnFrame
  rw [if_pos hkey, typedLen_of hty]
  by_cases hslot : onFrame c.vm j (j.getReg 1) n.toUInt64 = true
  case neg => rw [if_neg hslot]; trivial
  rw [if_pos hslot, e]
  obtain ⟨d, off, hloc, hd⟩ := onFrame_spec hslot
  unfold typedSysvar
  cases h1 : consumeCu j cost with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  by_cases hchk : (!sysvarOutOk c (j.getReg 1) || !hostAligned c s1.mem (j.getReg 1) n.toUInt64 8) = true
  · rw [if_pos hchk]; trivial
  rw [if_neg hchk]
  obtain ⟨hok, hali⟩ : sysvarOutOk c (j.getReg 1) = true ∧
      hostAligned c s1.mem (j.getReg 1) n.toUInt64 8 = true := by
    revert hchk
    cases sysvarOutOk c (j.getReg 1) <;> cases hostAligned c s1.mem (j.getReg 1) n.toUInt64 8 <;> decide
  obtain ⟨hal, hres⟩ := outOk_parts hok
  cases hf : c.sysvars.find id with
  | none => trivial
  | some dd =>
  dsimp only
  by_cases hsz : (dd.size != size) = true
  · rw [if_pos hsz]; trivial
  rw [if_neg hsz]
  have hdd : dd.size = size := by simpa using hsz
  unfold sysvarWrite
  cases hw : writeGuestSlice c.vm s1.mem (j.getReg 1) (dd ++ zeroBytes (n - size)) with
  | none => trivial
  | some mem' =>
  dsimp only
  have hbsz : (dd ++ zeroBytes (n - size)).size = n := by
    rw [ByteArray.size_append, Decompile.Sym.zeroBytes_size]; omega
  rw [hm1] at hw hali
  obtain ⟨ld, dst, off', htd, hud, hl', hldoff, -, hhost, hrel⟩ :=
    write_rel hcr.gaps hcr.frame hs.mem (by omega) hw
  rw [hbsz] at htd hl'
  have hl2 : locateWrite c.vm j.mem (j.getReg 1) n.toUInt64 = some (dst, off') := hl'
  rw [hloc] at hl2
  cases hl2
  have hnn : (n.toUInt64).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have hal8 : off % 8 = 0 := by
    simp only [hostAligned, hal, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hali
    rw [hostOffset_frame hloc hd] at hali
    rcases hali with h0 | h0
    · have := congrArg UInt64.toNat h0
      rw [hnn] at this
      simp at this; omega
    · exact h0
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have hcu := hs.cu_toInt
  have hc : cost.toNat ≤ s.cu := by omega
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  have htm : Sys.Ret (Svm.Sys.translateMut [({ vaddr := (s.getReg 1).toNat, align := 8, sz := n, isSlice := false } :
      Svm.Sys.Query)]) (Sys.withCu st0 cost.toNat) [some ld] (Sys.withCu st0 cost.toNat) :=
    Sys.Ret.translateMut_one (by unfold Svm.Sys.longMax; omega)
      (by show s.mem.translate p.memCfg _ n true = some ld; rw [UInt64.ofNat_toNat, r1]; exact htd)
      hud (fun _ => by show s.mem.hostAddr ld % 8 = 0; rw [hhost hd]; exact hal8)
  have hout : Sys.Ret (Svm.Sys.sysvarOut (s.getReg 1).toNat 8 n cost.toNat) st0 (some ld)
      (Sys.withCu st0 cost.toNat) :=
    Sys.Ret.sysvarOut hc hP.live (by rw [r1]; exact restrict_svm hP hres) htm
  refine ⟨_, _, handler_exit hn ht (hbody st0 ld dd _ _ _ _ hP hf hdd hout), rfl, ?_,
    setBytes_resize _ _ _⟩
  show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1]
  exact rel_resultR hs (by rw [e3]) hc hrel 0

/-- The runtime's `sol_get_clock_sysvar` once its destination is translated. -/
theorem clock_body {c : SyscallCfg} (st : Svm.SysState) (l : Svm.Loc) (d : ByteArray) (a2 a3 a4 a5 : Nat)
    (hP : SysvarCtx c st.ctx) (hf : c.sysvars.find SYSVAR_CLOCK_ID = some d) (_ : d.size = 40)
    (hout : Sys.Ret (Svm.Sys.sysvarOut (st.vm.getReg 1).toNat 8 40 (140 : UInt64).toNat) st (some l)
      (Sys.withCu st (140 : UInt64).toNat)) :
    Sys.Ret (Svm.Sys.getClock (st.vm.getReg 1).toNat a2 a3 a4 a5) st ()
      (Sys.withR0 (Sys.withMem (Sys.withCu st (140 : UInt64).toNat)
        (st.vm.mem.setBytes l.region ((d ++ zeroBytes (40 - 40)).copySlice 0
          (st.vm.mem.bytes l.region) l.off (d ++ zeroBytes (40 - 40)).size))) 0) := by
  obtain ⟨x, hx, he⟩ := hP.clock hf
  have hb : d ++ zeroBytes (40 - 40) = x.encode := by
    rw [he]; exact ByteArray.append_empty
  rw [hb]
  unfold Svm.Sys.getClock
  refine Sys.Ret.bind hout (Sys.Ret.bind (Sys.Ret.getCtx _) ?_)
  show Sys.Ret (match st.ctx.sysvars.clock with
    | some c => (do Svm.Sys.writeSlice (some l) c.encode; Svm.Sys.setR0 0)
    | _ => Svm.Sys.fail (.instr .unsupportedSysvar)) _ () _
  rw [hx]
  exact Sys.Ret.bind (Sys.Ret.writeBytes _ _ _) (Sys.Ret.setR0 _ _)

/-- The runtime's `sol_get_rent_sysvar` once its destination is translated. -/
theorem rent_body {c : SyscallCfg} (st : Svm.SysState) (l : Svm.Loc) (d : ByteArray) (a2 a3 a4 a5 : Nat)
    (hP : SysvarCtx c st.ctx) (hf : c.sysvars.find SYSVAR_RENT_ID = some d) (_ : d.size = 17)
    (hout : Sys.Ret (Svm.Sys.sysvarOut (st.vm.getReg 1).toNat 8 24 (124 : UInt64).toNat) st (some l)
      (Sys.withCu st (124 : UInt64).toNat)) :
    Sys.Ret (Svm.Sys.getRent (st.vm.getReg 1).toNat a2 a3 a4 a5) st ()
      (Sys.withR0 (Sys.withMem (Sys.withCu st (124 : UInt64).toNat)
        (st.vm.mem.setBytes l.region ((d ++ zeroBytes (24 - 17)).copySlice 0
          (st.vm.mem.bytes l.region) l.off (d ++ zeroBytes (24 - 17)).size))) 0) := by
  obtain ⟨x, hx, he⟩ := hP.rent hf
  rw [← he]
  unfold Svm.Sys.getRent
  refine Sys.Ret.bind hout (Sys.Ret.bind (Sys.Ret.getCtx _) ?_)
  show Sys.Ret (match st.ctx.sysvars.rent with
    | some b => (do Svm.Sys.writeSlice (some l) (b.encode ++ Svm.Bytes.zeros 7); Svm.Sys.setR0 0)
    | _ => Svm.Sys.fail (.instr .unsupportedSysvar)) _ () _
  rw [hx]
  exact Sys.Ret.bind (Sys.Ret.writeBytes _ _ _) (Sys.Ret.setR0 _ _)

/-- **`sol_get_clock_sysvar`.** Who discharges the hypotheses: `hcr` the program certificate
    (`ProgRel.cfgRel`). -/
theorem clock_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRelOn (fun _ env => SysvarCtx c env) p Eq SYS_SOL_GET_CLOCK_SYSVAR
      (svOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) :=
  typed_keyRel hcr f invoke (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) (key_clock f) rfl
    (fun st l d a2 a3 a4 a5 hP hf hd hout => clock_body st l d a2 a3 a4 a5 hP hf hd hout)

/-- **`sol_get_rent_sysvar`.** Who discharges the hypotheses: as in `clock_keyRel`. -/
theorem rent_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRelOn (fun _ env => SysvarCtx c env) p Eq SYS_SOL_GET_RENT_SYSVAR
      (svOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) :=
  typed_keyRel hcr f invoke (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (key_rent f) rfl
    (fun st l d a2 a3 a4 a5 hP hf hd hout => rent_body st l d a2 a3 a4 a5 hP hf hd hout)

/-! ## `sol_get_sysvar` -/

/-- The runtime's destination of `sol_get_sysvar`, from the state after its charge: translated
    when the length is not zero, and written alike by both sides. -/
theorem getSysvar_dst {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) {j : VmState}
    {s : Svm.VmState} (hs : StateRel p j s) (st : Svm.SysState) (hst : st.vm.mem = s.mem)
    (hcfg : st.memCfg = p.memCfg)
    (hcw : canWriteGuestSlice c.vm j.mem (j.getReg 2) (j.getReg 4) = true) :
    ∃ l? : Option Svm.Loc,
      Sys.Ret (Svm.Sys.translateMut [Svm.Sys.Query.mk (j.getReg 2).toNat 1 (j.getReg 4).toNat true])
        st [l?] st ∧
      ∀ B mem', B.size = (j.getReg 4).toNat → writeGuestSlice c.vm j.mem (j.getReg 2) B = some mem' →
        ∃ M, Sys.Ret (Svm.Sys.writeSlice l? B) st () (Sys.withMem st M) ∧ MemRel p.memCfg mem' M ∧
          M.resizeDelta = s.mem.resizeDelta := by
  by_cases hz : j.getReg 4 = 0
  · have hz' : (j.getReg 4).toNat = 0 := by simp [hz]
    rw [hz']
    refine ⟨none, Sys.Ret.translateMut_empty _ _, fun B mem' hB hw => ⟨s.mem, ?_, ?_, rfl⟩⟩
    · rw [← hst, Sys.withMem_self]; exact Sys.Ret.pure _ _
    · unfold writeGuestSlice at hw
      rw [if_pos (by simp [hB])] at hw
      cases hw
      exact hs.mem
  · have hz' : (j.getReg 4).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
    unfold canWriteGuestSlice at hcw
    rw [if_neg (by simpa using hz)] at hcw
    cases hl : locateWrite c.vm j.mem (j.getReg 2) (j.getReg 4) with
    | none => rw [hl] at hcw; cases hcw
    | some x =>
    obtain ⟨d, off⟩ := x
    rw [hl] at hcw
    obtain ⟨ld, htd, hud, -, hfit, hsz, hsmall, -⟩ := write_slice hcr.gaps hcr.frame hs.mem hz hl hcw
    refine ⟨some ld, Sys.Ret.translateMut_slice (by unfold Svm.Sys.longMax; omega) hz'
      (by rw [hst, hcfg, UInt64.ofNat_toNat]; exact htd) hud, fun B mem' hB hw => ?_⟩
    obtain ⟨ld', -, -, ht', -, -, -, -, -, hrel⟩ := write_rel hcr.gaps hcr.frame hs.mem (by omega) hw
    rw [hB, htd] at ht'
    cases ht'
    refine ⟨_, Sys.Ret.writeBytes ld B st, ?_, by rw [setBytes_resize, hst]⟩
    rw [hst]
    exact hrel

/-- **`sol_get_sysvar`**, with its feature active (`hf`): whenever trjitt's handler continues,
    the runtime's body charges the same units, translates the same destination, reads the same
    32-byte id, and for an id the cache lacks returns 2, for a range past the data returns 1, and
    otherwise writes the same bytes and returns 0.

    Who discharges the hypotheses: `hcr` the program certificate (`ProgRel.cfgRel`); `hf` the
    bank's feature set. -/
theorem getSysvar_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (hf : f.active .get_sysvar_syscall_enabled = true) (invoke : Svm.Invoker) :
    KeyRelOn (fun _ env => SysvarCtx c env) p Eq SYS_SOL_GET_SYSVAR
      (svOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hP
  rw [svOnFrame_ne (by decide) (by decide)]
  have e : solanaBuiltinSyscallHandler c SYS_SOL_GET_SYSVAR j = getSysvar c j := rfl
  rw [e]
  unfold getSysvar
  dsimp only
  cases h1 : consumeCu j (100 + memOpCuCost (j.getReg 4)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  by_cases hok : sysvarOutOk c (j.getReg 2) = true
  case neg => rw [if_pos (by simpa using hok)]; trivial
  rw [if_neg (by simp [hok])]
  by_cases hcw : canWriteGuestSlice c.vm s1.mem (j.getReg 2) (j.getReg 4) = true
  case neg => rw [if_pos (by simpa using hcw)]; trivial
  rw [if_neg (by simp [hcw])]
  cases hrd : readGuestSlice c.vm s1.mem (j.getReg 1) 32 with
  | none => trivial
  | some sid =>
  dsimp only
  by_cases hov : j.getReg 3 + j.getReg 4 < j.getReg 3
  · rw [if_pos hov]; trivial
  rw [if_neg hov]
  obtain ⟨-, hres⟩ := outOk_parts hok
  rw [hm1] at hcw hrd
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have r4 : s.getReg 4 = j.getReg 4 := hs.arg 4 (by decide)
  have hcu := hs.cu_toInt
  have h4lt := (j.getReg 4).toNat_lt
  have hcost : (100 + memOpCuCost (j.getReg 4)).toNat = 100 + max 10 ((j.getReg 4).toNat / 250) := by
    rw [UInt64.toNat_add, memOpCuCost_toNat]
    show (100 + max 10 ((j.getReg 4).toNat / 250)) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [hcost] at e3
  have hc : 100 + max 10 ((j.getReg 4).toNat / 250) ≤ s.cu := by omega
  have hsvc : Svm.Bytes.satAdd Svm.Sys.sysvarBaseCost
      (max ((s.getReg 4).toNat / Svm.Sys.cpiBytesPerUnit) Svm.Sys.memOpBaseCost) =
      100 + max 10 ((j.getReg 4).toNat / 250) := by
    rw [r4]
    unfold Svm.Bytes.satAdd Svm.Bytes.u64Max Svm.Sys.sysvarBaseCost Svm.Sys.cpiBytesPerUnit Svm.Sys.memOpBaseCost
    omega
  have hsum : (j.getReg 3).toNat + (j.getReg 4).toNat < 2 ^ 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov
    have := (j.getReg 3).toNat_lt
    omega
  have hsum' : (j.getReg 3 + j.getReg 4).toNat = (j.getReg 3).toNat + (j.getReg 4).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hsum
  -- the id
  unfold readGuestSlice at hrd
  cases hrs : resolveReadSlice c.vm j.mem (j.getReg 1) 32 with
  | none => rw [hrs] at hrd; cases hrd
  | some bo =>
  obtain ⟨buf, o⟩ := bo
  rw [hrs] at hrd
  have hrd' : buf.extract o (o + 32) = sid := by
    simpa using hrd
  have hfit : o + 32 ≤ buf.size := Decompile.Contract.resolve_fit (by decide) hrs
  obtain ⟨li, hti, hui, hlfit, -, hbytes⟩ := read_slice hcr.gaps hcr.frame hs.mem (by decide) hrs
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32] at hti hlfit hbytes
  have hsid : (s.mem.bytes li.region).extract li.off (li.off + 32) = sid := by
    rw [← hrd']
    refine ba_ext (by rw [extract_size hlfit, extract_size hfit]) (fun i hi => ?_)
    rw [extract_size hlfit] at hi
    rw [extract_get! hlfit hi, extract_get! hfit hi]
    exact hbytes i hi
  have htab := hP.table sid
  -- the runtime's steps up to the lookup
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let C := 100 + max 10 ((j.getReg 4).toNat / 250)
  obtain ⟨l?, htm, hwr⟩ := getSysvar_dst hcr hs (Sys.withCu st0 C) rfl rfl hcw
  have hout : Sys.Ret (Svm.Sys.sysvarOut (s.getReg 2).toNat 1 (s.getReg 4).toNat C true) st0 l?
      (Sys.withCu st0 C) := by
    refine Sys.Ret.sysvarOut hc hP.live (by rw [r2]; exact restrict_svm hP hres) ?_
    rw [r2, r4]; exact htm
  have hld : Sys.Ret (Svm.Sys.ld (s.getReg 1).toNat 1 32) (Sys.withCu st0 C) li (Sys.withCu st0 C) :=
    Sys.Ret.ld (by unfold Svm.Sys.longMax; omega)
      (by show s.mem.translate p.memCfg _ 32 false = some li; rw [UInt64.ofNat_toNat, r1]; exact hti)
      hui (fun _ => Nat.mod_one _)
  have hnov : ¬((s.getReg 3).toNat + (s.getReg 4).toNat > Svm.Bytes.u64Max) := by
    rw [r3, r4]; unfold Svm.Bytes.u64Max; omega
  have hpre : ∀ (stF : Svm.SysState), Sys.Ret (match env.sysvars.byId sid with
      | none => Svm.Sys.setR0 2
      | some data =>
        if (s.getReg 3).toNat + (s.getReg 4).toNat > data.size then Svm.Sys.setR0 1
        else do
          Svm.Sys.writeSlice l? (data.extract (s.getReg 3).toNat
            ((s.getReg 3).toNat + (s.getReg 4).toNat))
          Svm.Sys.setR0 0) (Sys.withCu st0 C) () stF →
      Sys.Ret (Svm.Sys.getSysvar (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
        (s.getReg 4).toNat (s.getReg 5).toNat) st0 () stF := by
    intro stF hT
    unfold Svm.Sys.getSysvar
    rw [hsvc]
    refine Sys.Ret.bind hout (Sys.Ret.bind hld (Sys.Ret.bind (Sys.Ret.readBytes _ _ _) ?_))
    show Sys.Ret (do
      if (s.getReg 3).toNat + (s.getReg 4).toNat > Svm.Bytes.u64Max then
        Svm.Sys.fail (.instr .arithmeticOverflow)
      let sv := (← Svm.Sys.getCtx).sysvars
      match sv.byId ((s.mem.bytes li.region).extract li.off (li.off + 32)) with
      | none => Svm.Sys.setR0 2
      | some data =>
        if (s.getReg 3).toNat + (s.getReg 4).toNat > data.size then Svm.Sys.setR0 1
        else do
          Svm.Sys.writeSlice l? (data.extract (s.getReg 3).toNat
            ((s.getReg 3).toNat + (s.getReg 4).toNat))
          Svm.Sys.setR0 0) _ () _
    rw [hsid]
    dsimp only
    refine Sys.Ret.ite_neg hnov ?_
    refine Sys.Ret.bind (Sys.Ret.getCtx _) ?_
    exact hT
  have hfin : ∀ (M : Svm.Memory) (mem' : GuestMem) (v : Nat) (s' : Svm.VmState), MemRel p.memCfg mem' M →
      s' = (Sys.withR0 (Sys.withMem (Sys.withCu st0 C) M) v).vm →
      StateRel p ({ s1 with mem := mem' }.setReg 0 (UInt64.ofNat v)) { s' with cu := min s'.cu s.cu } := by
    intro M mem' v s' hM hs'
    subst hs'
    show StateRel p _ ⟨_, min (s.cu - C) s.cu⟩
    rw [Nat.min_eq_left (by omega), e1]
    exact rel_resultR hs (by rw [e3]) hc hM (UInt64.ofNat v)
  unfold sysvarWrite
  cases hfd : c.sysvars.find sid with
  | none =>
    dsimp only
    rw [show writeGuestSlice c.vm s1.mem (j.getReg 2) ByteArray.empty = some s1.mem from rfl]
    dsimp only
    rw [hfd] at htab
    refine ⟨_, _, handler_exit (key_getSysvar f hf) rfl
      (hpre (Sys.withR0 (Sys.withMem (Sys.withCu st0 C) s.mem) 2) ?_), rfl,
      hfin s.mem s1.mem 2 _ (by rw [hm1]; exact hs.mem) rfl, rfl⟩
    rw [← htab]
    show Sys.Ret (Svm.Sys.setR0 2) _ () (Sys.withR0 (Sys.withMem (Sys.withCu st0 C) s.mem) 2)
    rw [show Sys.withMem (Sys.withCu st0 C) s.mem = Sys.withCu st0 C from Sys.withMem_self _]
    exact Sys.Ret.setR0 _ _
  | some dd =>
    dsimp only
    rw [hfd] at htab
    rw [hsum']
    by_cases hshort : dd.size < (j.getReg 3).toNat + (j.getReg 4).toNat
    · rw [if_pos hshort]
      rw [show writeGuestSlice c.vm s1.mem (j.getReg 2) ByteArray.empty = some s1.mem from rfl]
      dsimp only
      refine ⟨_, _, handler_exit (key_getSysvar f hf) rfl
        (hpre (Sys.withR0 (Sys.withMem (Sys.withCu st0 C) s.mem) 1) ?_), rfl,
        hfin s.mem s1.mem 1 _ (by rw [hm1]; exact hs.mem) rfl, rfl⟩
      rw [← htab]
      show Sys.Ret (if (s.getReg 3).toNat + (s.getReg 4).toNat > dd.size then Svm.Sys.setR0 1 else _)
        _ () (Sys.withR0 (Sys.withMem (Sys.withCu st0 C) s.mem) 1)
      rw [show Sys.withMem (Sys.withCu st0 C) s.mem = Sys.withCu st0 C from Sys.withMem_self _]
      exact Sys.Ret.ite_pos (by rw [r3, r4]; omega) (Sys.Ret.setR0 _ _)
    · rw [if_neg hshort]
      cases hw : writeGuestSlice c.vm s1.mem (j.getReg 2)
          (dd.extract (j.getReg 3).toNat ((j.getReg 3).toNat + (j.getReg 4).toNat)) with
      | none => trivial
      | some mem' =>
      dsimp only
      rw [hm1] at hw
      have hBsz : (dd.extract (j.getReg 3).toNat ((j.getReg 3).toNat + (j.getReg 4).toNat)).size =
          (j.getReg 4).toNat := Decompile.Sym.svExtract_size (by omega)
      obtain ⟨M, hWr, hM, hMr⟩ := hwr _ _ hBsz hw
      refine ⟨_, _, handler_exit (key_getSysvar f hf) rfl
        (hpre (Sys.withR0 (Sys.withMem (Sys.withCu st0 C) M) 0) ?_), rfl,
        hfin M mem' 0 _ hM rfl, by rw [← hMr]; rfl⟩
      rw [← htab]
      show Sys.Ret (if (s.getReg 3).toNat + (s.getReg 4).toNat > dd.size then Svm.Sys.setR0 1 else _)
        _ () _
      rw [r3, r4]
      exact Sys.Ret.ite_neg (by omega) (Sys.Ret.bind hWr (Sys.Ret.setR0 _ _))

/-! ## The handler lifted paths run under -/

/-- A key related on contexts of `P` is related on any narrower `P'`. -/
theorem KeyRelOn.mono {P P' : VmState → Svm.InvokeCtx → Prop} {p : Svm.Program}
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32} {sysJ : SyscallHandler}
    {h : Svm.SyscallHandler Svm.InvokeCtx} (hPP : ∀ j c, P' j c → P j c) (hr : KeyRelOn P p E key sysJ h) :
    KeyRelOn P' p E key sysJ h :=
  fun j s env hs hP => hr j s env hs (hPP j env hP)

/-- Two handlers that agree on `key` are related alike there. -/
theorem keyRelOn_congr {P : VmState → Svm.InvokeCtx → Prop} {p : Svm.Program}
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32} {sys1 sys2 : SyscallHandler}
    {h : Svm.SyscallHandler Svm.InvokeCtx} (he : ∀ t, sys1 key t = sys2 key t)
    (hr : KeyRelOn P p E key sys1 h) : KeyRelOn P p E key sys2 h := by
  intro j s env hs hP
  rw [← he]
  exact hr j s env hs hP

/-- The syscalls whose runtime bodies are proved to match trjitt's: the memory and log keys and
    the three sysvar getters. -/
def liftKeys : List UInt32 :=
  memLogKeys ++ [SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR]

/-- The executor's syscall rules `liftHandler` meets with a runtime body proved to match: the
    memory and log rules and the three sysvar getters. A context for paths that reach
    `Svm.bpfExecute` (`SolanaLift.Path.liftCtx`) has these keys; the executor's rules for
    `sol_get_stack_height` and `sol_create_program_address` join them with their `KeyRelOn`. -/
def liftSymKeys : List UInt32 :=
  [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG,
    SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR]

/-- trjitt's built-in handler under `c` on `liftKeys`, `sol_memcmp_`'s result and the typed
    getters' destinations on the stack or the heap. -/
def liftHandler (c : SyscallCfg) : SyscallHandler :=
  restrict liftKeys (cmpOnFrame c.vm (svOnFrame c.vm (solanaBuiltinSyscallHandler c)))

/-- The symbolic executor's assumption holds of `liftHandler` on every key it has a rule for. -/
theorem sysOk_lift (c : SyscallCfg) (hal : c.checkAligned = true) :
    Decompile.Sym.SysOkOn liftSymKeys c.vm c.sysvars c.stackHeight c.crypto (liftHandler c) :=
  sysOk_restrict (sysOk_cmpOnFrame (sysOk_svOnFrame (Decompile.Sym.sys_ok_builtin_on _ c hal))) (by
    intro k hk
    simp only [liftSymKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [liftKeys, memLogKeys])

/-- **Every key of `liftHandler` is the runtime's**, on contexts the table describes, with the
    feature `get_sysvar_syscall_enabled` active (`hf`). Who discharges the hypotheses: `hcr` the
    program certificate (`ProgRel.cfgRel`); `hal` the syscall configuration; `hf` the bank's
    feature set. -/
theorem keyRel_lift {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (f : Svm.FeatureSet) (hf : f.active .get_sysvar_syscall_enabled = true) (invoke : Svm.Invoker)
    (key : UInt32) :
    KeyRelOn (fun _ env => SysvarCtx c env) p Eq key (liftHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  refine keyRelOn_restrict (fun k hk => ?_) key
  have hsv : ∀ k, k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR → ∀ t,
      cmpOnFrame c.vm (solanaBuiltinSyscallHandler c) k t =
        cmpOnFrame c.vm (svOnFrame c.vm (solanaBuiltinSyscallHandler c)) k t := by
    intro k h1 h2 t
    unfold cmpOnFrame
    rw [svOnFrame_ne h1 h2]
  have hm : ∀ k, k ≠ SYS_SOL_GET_CLOCK_SYSVAR → k ≠ SYS_SOL_GET_RENT_SYSVAR →
      KeyRel p Eq k (cmpOnFrame c.vm (solanaBuiltinSyscallHandler c)) (Svm.syscallHandler f p.memCfg invoke) →
      KeyRelOn (fun _ env => SysvarCtx c env) p Eq k
        (cmpOnFrame c.vm (svOnFrame c.vm (solanaBuiltinSyscallHandler c)))
        (Svm.syscallHandler f p.memCfg invoke) :=
    fun k h1 h2 hr => keyRelOn_congr (hsv k h1 h2) (KeyRel.on hr _)
  simp only [liftKeys, memLogKeys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (memcpy_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (log_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (memmove_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (memset_keyRel hcr f invoke))
  · exact hm _ (by decide) (by decide) (memcmp_keyRel hcr hal f invoke)
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (log64_keyRel f invoke))
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (logComputeUnits_keyRel f invoke))
  · exact hm _ (by decide) (by decide) (keyRel_cmpOnFrame (by decide) (logPubkey_keyRel hcr f invoke))
  · exact keyRelOn_cmpOnFrame (by decide) (clock_keyRel hcr f invoke)
  · exact keyRelOn_cmpOnFrame (by decide) (rent_keyRel hcr f invoke)
  · exact keyRelOn_cmpOnFrame (by decide) (getSysvar_keyRel hcr f hf invoke)

/-! ## The slot's table, from the runtime's cache -/

/-- The ids of the sysvars the runtime's cache serves (`Svm.SysvarCache.byId`), in its order. -/
def sysvarIds : List ByteArray :=
  [Svm.Pubkey.sysvarClock.bytes, Svm.Pubkey.sysvarEpochSchedule.bytes,
    Svm.Pubkey.sysvarEpochRewards.bytes, Svm.Pubkey.sysvarRent.bytes,
    Svm.Pubkey.sysvarSlotHashes.bytes, Svm.Pubkey.sysvarStakeHistory.bytes,
    Svm.Pubkey.sysvarLastRestartSlot.bytes]

/-- The table of the sysvars the cache `sv` holds. -/
def tableOf (sv : Svm.SysvarCache) : SysvarTable :=
  sysvarIds.filterMap fun k => (sv.byId k).map (k, ·)

theorem find_filterMap (g : ByteArray → Option ByteArray) : ∀ (L : List ByteArray) (id : ByteArray),
    SysvarTable.find (L.filterMap fun k => (g k).map (k, ·)) id = if id ∈ L then g id else none
  | [], _ => rfl
  | k :: L, id => by
    rw [List.filterMap_cons]
    by_cases hk : k = id
    · subst hk
      cases hg : g k with
      | none =>
        simp only [Option.map_none]
        rw [find_filterMap g L k]
        split <;> simp [hg]
      | some d => simp [SysvarTable.find]
    · have hk' : (k == id) = false := by simpa using hk
      cases hg : g k with
      | none =>
        simp only [Option.map_none]
        rw [find_filterMap g L id]
        simp [List.mem_cons, Ne.symm hk]
      | some d =>
        simp only [Option.map_some]
        unfold SysvarTable.find
        rw [hk', find_filterMap g L id]
        simp [List.mem_cons, Ne.symm hk]

theorem byId_of_not_mem (sv : Svm.SysvarCache) {id : ByteArray} (h : id ∉ sysvarIds) : sv.byId id = none := by
  simp only [sysvarIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp [Svm.SysvarCache.byId, h1, h2, h3, h4, h5, h6, h7]

/-- The table serves what the cache serves, for every id. -/
theorem find_tableOf (sv : Svm.SysvarCache) (id : ByteArray) : (tableOf sv).find id = sv.byId id := by
  unfold tableOf
  rw [find_filterMap]
  split
  · rfl
  · rename_i h; exact (byId_of_not_mem sv h).symm

/-- The syscall configuration of a verified program in a bank with feature set `f` and sysvar
    cache `sv`. -/
def svmCfg (prog : VerifiedProgram) (f : Svm.FeatureSet) (sv : Svm.SysvarCache) : SyscallCfg :=
  { vm := prog.cfg, sysvars := tableOf sv,
    paramAddrRestrict := f.active .syscall_parameter_address_restrictions }

/-- The invocation context of a program not owned by the deprecated loader, in a bank whose cache
    is coherent, is one `svmCfg` describes. -/
theorem sysvarCtx_svm (prog : VerifiedProgram) {f : Svm.FeatureSet} {sv : Svm.SysvarCache}
    (hco : sv.Coherent) {env : Svm.InvokeCtx} (hf : env.features = f) (hs : env.sysvars = sv)
    (hd : env.isDeprecated = false) : SysvarCtx (svmCfg prog f sv) env :=
  ⟨fun id => by rw [hs]; exact find_tableOf sv id, hs ▸ hco, hd, by rw [hf]; rfl⟩

end SolanaLift.Refine
