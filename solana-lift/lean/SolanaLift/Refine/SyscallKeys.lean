import SolanaLift.Refine.Syscalls

/-!
# The memory and log syscalls, key by key

Each `*_keyRel` is `KeyRel` for one key of trjitt's
`solanaBuiltinSyscallHandler c` against the runtime's `Svm.syscallHandler`,
for every feature set and invoker and every configuration `c` that translates
slices as the runtime does for the program (`CfgRel c.vm p`, from `ProgRel`):
whenever trjitt's handler continues from a related state, the runtime's
syscall body runs to completion on the related state, charges the same
units, reads and writes the same bytes, sets `r0 = 0` and leaves the context
as it was, with or without `virtual_address_space_adjustments`: a destination slice trjitt
writes is one the runtime translates, and such a store grows no account region
(`growForWrite_of_translate`).

`sol_set_return_data` moves the context (`ReturnDataMoves`: the
transaction's return data) and needs the instruction's program id in it.

Not here yet: `sol_memcmp_` and `sol_log_data`. The runtime checks the alignment
of their result pointer (4) and descriptor array (8) on the host address
(`Svm.Sys.finishTranslate`, Agave's `translate_type_mut` with
`check_aligned`) unless the program uses the deprecated loader; trjitt's
handler now makes the same check (`hostAligned`, from `SyscallCfg.checkAligned`
and `inputHostBase`), so their relations are statements of the same kind as these.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

theorem key_memcpy (f : Svm.FeatureSet) : Svm.syscallByKey f false SYS_SOL_MEMCPY = some "sol_memcpy_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_log (f : Svm.FeatureSet) : Svm.syscallByKey f false SYS_SOL_LOG = some "sol_log_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-! ### `sol_memcpy_` -/

theorem memcpy_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      if j.getReg 3 > 0 && absDiffU64 (j.getReg 1) (j.getReg 2) < j.getReg 3 then
        .halt .syscallAbort s1
      else
        match resolveReadSlice c.vm s1.mem (j.getReg 2) (j.getReg 3) with
        | none => .halt .accessViolation s1
        | some (srcBuf, srcOff) =>
          match blitGuestSliceFrom c.vm s1.mem (j.getReg 1) srcBuf srcOff (j.getReg 3) with
          | none => .halt .accessViolation s1
          | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl

theorem absDiff_toNat (a b : UInt64) :
    (absDiffU64 a b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else b.toNat - a.toNat := by
  unfold absDiffU64
  split
  · rename_i h
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at h
    rw [ite_eq_left h, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]
  · rename_i h
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at h
    rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]

/-- The copy both models make once units are charged and `r0` is set: from
    the source slice trjitt resolves to the destination it locates, read
    before anything is written. -/
theorem copy_rel {p : Svm.Program} {cfgT : AgaveConfig} {j : VmState}
    {s : Svm.VmState} (env : Svm.InvokeCtx) (hs : StateRel p j s) (hcr : CfgRel cfgT p) {c1 : Int64} {c : Nat}
    (hcu : c1.toInt = j.cu.toInt - c) (hc : c ≤ s.cu) {buf : ByteArray} {o : Nat} {mem' : GuestMem}
    (h2 : resolveReadSlice cfgT j.mem (j.getReg 2) (j.getReg 3) = some (buf, o))
    (h3 : blitGuestSliceFrom cfgT j.mem (j.getReg 1) buf o (j.getReg 3) = some mem') :
    ∃ stF : Svm.SysState,
      Sys.Ret (Svm.Sys.memmoveCore (j.getReg 1).toNat (j.getReg 2).toNat (j.getReg 3).toNat)
        (Sys.withR0 (Sys.withCu { vm := s, ctx := env, memCfg := p.memCfg } c) 0) () stF ∧
      stF.ctx = env ∧ stF.vm.cu = s.cu - c ∧
      StateRel p ({ j with cu := c1, mem := mem' }.setReg 0 0) stF.vm ∧
      stF.vm.mem.resizeDelta = s.mem.resizeDelta := by
  let st2 := Sys.withR0 (Sys.withCu { vm := s, ctx := env, memCfg := p.memCfg } c) 0
  by_cases hz : j.getReg 3 = 0
  · have hz' : (j.getReg 3).toNat = 0 := by simp [hz]
    have hm' : mem' = j.mem := by
      unfold blitGuestSliceFrom at h3
      simp [hz] at h3
      exact h3.symm
    refine ⟨st2, by rw [hz']; exact Sys.Ret.memmoveCore_zero _ _ _, rfl, rfl, ?_, rfl⟩
    rw [hm']
    exact rel_result hs hcu hc hs.mem
  obtain ⟨rid, off, hloc, hwr, hmem⟩ := Decompile.Contract.blit_spec hz h3
  obtain ⟨ls, hts, hus, hlsfit, hbound, hlsb⟩ := read_slice hcr.gaps hcr.frame hs.mem hz h2
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew, -⟩ := write_slice hcr.gaps hcr.frame hs.mem hz hloc hwr
  have hbuf := Decompile.Contract.resolve_fit hz h2
  have hnz : (j.getReg 3).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
  have hB := extract_size hlsfit
  have hret := Sys.Ret.memmoveCore (s := st2) (dst := (j.getReg 1).toNat) (src := (j.getReg 2).toNat)
    (by unfold Svm.Sys.longMax; omega) hnz (by rw [UInt64.ofNat_toNat]; exact htd) hud
    (by rw [UInt64.ofNat_toNat]; exact hts) hus
  refine ⟨_, hret, rfl, rfl, ?_, setBytes_resize _ _ _⟩
  rw [hmem]
  have hmem2 : st2.vm.mem = s.mem := rfl
  refine rel_result hs hcu hc (hnew _ _ (blitBytesSlice_size ..) ?_ ?_)
  · simp only [Sys.moved, hmem2]
    rw [copy_blit (by omega), blitBytesSlice_size]
  · intro i hi
    rw [blitBytesSlice_size] at hi
    simp only [Sys.moved, hmem2]
    rw [copy_blit (by omega), Decompile.Contract.blit_get! _ _ _ _ _ hbuf hfit,
      Decompile.Contract.blit_get! _ _ _ _ _ (by omega) (by omega), hB, hldoff]
    by_cases hin : off ≤ i ∧ i < off + (j.getReg 3).toNat
    · rw [ite_eq_left hin, ite_eq_left hin, Nat.zero_add, extract_get! hlsfit (by omega),
        hlsb _ (by omega)]
    · rw [ite_eq_right hin, ite_eq_right hin]
      exact hold i hi

/-- **`sol_memcpy_`.** -/
theorem memcpy_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_MEMCPY (solanaBuiltinSyscallHandler c)
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [memcpy_eq]
  cases h1 : consumeCu j (memOpCuCost (j.getReg 3)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  by_cases hov : (decide (j.getReg 3 > 0) &&
      decide (absDiffU64 (j.getReg 1) (j.getReg 2) < j.getReg 3)) = true
  · simp only [hov, ↓reduceIte]
  simp only [hov, Bool.false_eq_true, ↓reduceIte]
  cases h2 : resolveReadSlice c.vm s1.mem (j.getReg 2) (j.getReg 3) with
  | none => trivial
  | some x =>
  obtain ⟨buf, o⟩ := x
  dsimp only
  cases h3 : blitGuestSliceFrom c.vm s1.mem (j.getReg 1) buf o (j.getReg 3) with
  | none => trivial
  | some mem' =>
  dsimp only
  rw [hm1] at h2 h3
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have hcu := hs.cu_toInt
  rw [memOpCuCost_toNat] at e3
  have hc : max 10 ((j.getReg 3).toNat / 250) ≤ s.cu := by omega
  obtain ⟨stF, hF, hctx, hcuF, hrel, hres⟩ := copy_rel env hs hcr (c1 := s1.cu) (by rw [e3]) hc h2 h3
  have hrun : Sys.Ret (Svm.Sys.memcpy (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := env, memCfg := p.memCfg } () stF := by
    rw [r1, r2, r3]
    unfold Svm.Sys.memcpy
    refine Sys.Ret.bind (Sys.Ret.chargeMemOp hc) (Sys.Ret.bind (Sys.Ret.setR0 _ _) ?_)
    refine Sys.Ret.ite_neg (c := Svm.Sys.overlaps (j.getReg 2).toNat (j.getReg 3).toNat
      (j.getReg 1).toNat (j.getReg 3).toNat = true) ?_ hF
    simp only [Svm.Sys.overlaps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, gt_iff_lt, UInt64.lt_iff_toNat_lt,
      absDiff_toNat] at hov
    by_cases hz : (j.getReg 3).toNat = 0
    · omega
    · have := hov (by simp; omega)
      split at this <;> omega
  refine ⟨_, _, handler_exit (key_memcpy f) rfl hrun, hctx.symm, ?_, hres⟩
  rw [show min stF.vm.cu s.cu = stF.vm.cu by omega, e1]
  exact hrel

theorem key_memmove (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_MEMMOVE = some "sol_memmove_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem memmove_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_MEMMOVE j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice c.vm s1.mem (j.getReg 2) (j.getReg 3) with
      | none => .halt .accessViolation s1
      | some (srcBuf, srcOff) =>
        match blitGuestSliceFrom c.vm s1.mem (j.getReg 1) srcBuf srcOff (j.getReg 3) with
        | none => .halt .accessViolation s1
        | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl

/-- **`sol_memmove_`.** -/
theorem memmove_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_MEMMOVE (solanaBuiltinSyscallHandler c)
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [memmove_eq]
  cases h1 : consumeCu j (memOpCuCost (j.getReg 3)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice c.vm s1.mem (j.getReg 2) (j.getReg 3) with
  | none => trivial
  | some x =>
  obtain ⟨buf, o⟩ := x
  dsimp only
  cases h3 : blitGuestSliceFrom c.vm s1.mem (j.getReg 1) buf o (j.getReg 3) with
  | none => trivial
  | some mem' =>
  dsimp only
  rw [hm1] at h2 h3
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have hcu := hs.cu_toInt
  rw [memOpCuCost_toNat] at e3
  have hc : max 10 ((j.getReg 3).toNat / 250) ≤ s.cu := by omega
  obtain ⟨stF, hF, hctx, hcuF, hrel, hres⟩ := copy_rel env hs hcr (c1 := s1.cu) (by rw [e3]) hc h2 h3
  have hrun : Sys.Ret (Svm.Sys.memmove (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := env, memCfg := p.memCfg } () stF := by
    rw [r1, r2, r3]
    unfold Svm.Sys.memmove
    exact Sys.Ret.bind (Sys.Ret.chargeMemOp hc) (Sys.Ret.bind (Sys.Ret.setR0 _ _) hF)
  refine ⟨_, _, handler_exit (key_memmove f) rfl hrun, hctx.symm, ?_, hres⟩
  rw [show min stF.vm.cu s.cu = stF.vm.cu by omega, e1]
  exact hrel

/-! ### `sol_log_` -/

theorem log_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_LOG j =
    match consumeCu j (if j.getReg 2 ≥ 100 then j.getReg 2 else 100) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice c.vm s1.mem (j.getReg 1) (j.getReg 2) with
      | none => .halt .accessViolation s1
      | some (buf, off) =>
        if !isValidUtf8Slice buf off (j.getReg 2).toNat then .halt .syscallAbort s1
        else .cont (s1.setReg 0 0) := rfl

theorem logCost_toNat (x : UInt64) : (if x ≥ 100 then x else 100).toNat = max x.toNat 100 := by
  split
  · rename_i h
    simp only [ge_iff_le, UInt64.le_iff_toNat_le] at h
    simp at h ⊢
    omega
  · rename_i h
    simp only [ge_iff_le, UInt64.le_iff_toNat_le] at h
    simp at h ⊢
    omega

/-- **`sol_log_`.** The message bytes trjitt checks are the bytes `Svm` reads,
    and trjitt's UTF-8 check implies Lean's (`Utf8.validateUTF8_of_slice`). -/
theorem log_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG (solanaBuiltinSyscallHandler c)
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [log_eq]
  cases h1 : consumeCu j (if j.getReg 2 ≥ 100 then j.getReg 2 else 100) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice c.vm s1.mem (j.getReg 1) (j.getReg 2) with
  | none => trivial
  | some x =>
  obtain ⟨buf, off⟩ := x
  dsimp only
  cases hv : isValidUtf8Slice buf off (j.getReg 2).toNat with
  | false => simp only [Bool.not_false, ↓reduceIte]
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hm1] at h2
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have hcu := hs.cu_toInt
  rw [logCost_toNat] at e3
  have hc : max (j.getReg 2).toNat 100 ≤ s.cu := by omega
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st1 := Sys.withCu st0 (max (j.getReg 2).toNat 100)
  have hstr : ∃ b, Sys.Ret (Svm.Sys.translateString (j.getReg 1).toNat (j.getReg 2).toNat) st1 b st1 := by
    by_cases hz : j.getReg 2 = 0
    · have hz' : (j.getReg 2).toNat = 0 := by simp [hz]
      rw [hz']
      exact ⟨_, Sys.Ret.translateString (Sys.Ret.sliceLd_zero _) (Sys.Ret.readSlice_none _ _)
        (Utf8.validateUTF8_of_slice (len := 0) (by simpa [hz'] using hv) rfl (fun k hk => absurd hk (by omega)))⟩
    · have hnz : (j.getReg 2).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
      obtain ⟨l, ht, hu, hfit, hbound, hbytes⟩ := read_slice hcr.gaps hcr.frame hs.mem hz h2
      have hbuf := Decompile.Contract.resolve_fit hz h2
      exact ⟨_, Sys.Ret.translateString
        (Sys.Ret.sliceLd (by unfold Svm.Sys.longMax; omega) hnz (by rw [UInt64.ofNat_toNat]; exact ht) hu
          (fun _ => Nat.mod_one _))
        (Sys.Ret.readSlice_some _ _ _)
        (Utf8.validateUTF8_of_slice hv (extract_size hfit)
          (fun k hk => by
            show ((s.mem.bytes l.region).extract l.off (l.off + (j.getReg 2).toNat)).get! k = _
            rw [extract_get! hfit hk]; exact hbytes k hk))⟩
  obtain ⟨b, hstr⟩ := hstr
  have hret : Sys.Ret (Svm.Sys.log (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) st0 () (Sys.withR0 st1 0) := by
    rw [r1, r2]
    unfold Svm.Sys.log
    exact Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.bind hstr (Sys.Ret.setR0 _ _))
  refine ⟨_, _, handler_exit (key_log f) rfl hret, rfl, ?_, rfl⟩
  show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1]
  exact rel_result hs (by rw [e3]) hc hs.mem


/-! ### `sol_log_64_`, `sol_log_compute_units_`, `sol_log_pubkey` -/

theorem key_log64 (f : Svm.FeatureSet) : Svm.syscallByKey f false SYS_SOL_LOG_64 = some "sol_log_64_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_logComputeUnits (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_LOG_COMPUTE_UNITS = some "sol_log_compute_units_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_logPubkey (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_LOG_PUBKEY = some "sol_log_pubkey" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- A syscall that charges 100 units and returns 0. -/
def Charges100 (k : UInt32) : Prop :=
  ∀ (c : SyscallCfg) (j : VmState), solanaBuiltinSyscallHandler c k j =
    match consumeCu j 100 with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 => .cont (s1.setReg 0 0)

theorem charges100_log64 : Charges100 SYS_SOL_LOG_64 := fun _ _ => rfl
theorem charges100_logComputeUnits : Charges100 SYS_SOL_LOG_COMPUTE_UNITS := fun _ _ => rfl

/-- The keys that charge 100 units and set `r0 = 0`, given that `Svm`'s body
    does the same. -/
theorem charge100_keyRel {p : Svm.Program} {c : SyscallCfg} {k : UInt32} (hk : Charges100 k) {f : Svm.FeatureSet}
    {invoke : Svm.Invoker} {name : String} {sc : Svm.Syscall}
    (hn : Svm.syscallByKey f false k = some name) (ht : Svm.Sys.byName? invoke name = some sc)
    (hsc : ∀ (a b c d e : Nat) (st : Svm.SysState), 100 ≤ st.vm.cu →
      Sys.Ret (sc a b c d e) st () (Sys.withR0 (Sys.withCu st 100) 0)) :
    KeyRel p Eq k (solanaBuiltinSyscallHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [hk c]
  cases h1 : consumeCu j 100 with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hcu := hs.cu_toInt
  have hc : 100 ≤ s.cu := by simp at e3; omega
  refine ⟨_, _, handler_exit hn ht (hsc _ _ _ _ _ { vm := s, ctx := env, memCfg := p.memCfg } hc),
    rfl, ?_, rfl⟩
  show StateRel p _ ⟨_, min (s.cu - 100) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1]
  exact rel_result hs (c := 100) (by rw [e3]; rfl) hc hs.mem

/-- **`sol_log_64_`.** -/
theorem log64_keyRel {p : Svm.Program} {c : SyscallCfg} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG_64 (solanaBuiltinSyscallHandler c) (Svm.syscallHandler f p.memCfg invoke) :=
  charge100_keyRel charges100_log64 (key_log64 f) rfl fun _ _ _ _ _ _ hc =>
    Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.setR0 _ _)

/-- **`sol_log_compute_units_`.** -/
theorem logComputeUnits_keyRel {p : Svm.Program} {c : SyscallCfg} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG_COMPUTE_UNITS (solanaBuiltinSyscallHandler c)
      (Svm.syscallHandler f p.memCfg invoke) :=
  charge100_keyRel charges100_logComputeUnits (key_logComputeUnits f) rfl fun _ _ _ _ _ _ hc =>
    Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.setR0 _ _)

theorem logPubkey_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_LOG_PUBKEY j =
    match consumeCu j 100 with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice c.vm s1.mem (j.getReg 1) 32 with
      | none => .halt .accessViolation s1
      | some _ => .cont (s1.setReg 0 0) := rfl

/-- **`sol_log_pubkey`.** -/
theorem logPubkey_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG_PUBKEY (solanaBuiltinSyscallHandler c)
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [logPubkey_eq]
  cases h1 : consumeCu j 100 with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice c.vm s1.mem (j.getReg 1) 32 with
  | none => trivial
  | some x =>
  dsimp only
  rw [hm1] at h2
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have hcu := hs.cu_toInt
  have hc : 100 ≤ s.cu := by simp at e3; omega
  obtain ⟨l, ht, hu, -, -, -⟩ := read_slice hcr.gaps hcr.frame hs.mem (by decide) h2
  have hret : Sys.Ret (Svm.Sys.logPubkey (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := env, memCfg := p.memCfg } ()
      (Sys.withR0 (Sys.withCu { vm := s, ctx := env, memCfg := p.memCfg } 100) 0) := by
    rw [r1]
    unfold Svm.Sys.logPubkey
    refine Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.bind (Sys.Ret.ld (by decide) ?_ hu
      (fun _ => Nat.mod_one _)) (Sys.Ret.setR0 _ _))
    rw [UInt64.ofNat_toNat]
    exact ht
  refine ⟨_, _, handler_exit (key_logPubkey f) rfl hret, rfl, ?_, rfl⟩
  show StateRel p _ ⟨_, min (s.cu - 100) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1]
  exact rel_result hs (c := 100) (by rw [e3]; rfl) hc hs.mem

/-! ### `sol_memset_` -/

theorem key_memset (f : Svm.FeatureSet) : Svm.syscallByKey f false SYS_SOL_MEMSET = some "sol_memset_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem memset_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_MEMSET j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match fillGuestSlice c.vm s1.mem (j.getReg 1) (j.getReg 3) (j.getReg 2).toUInt8 with
      | none => .halt .accessViolation s1
      | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl

theorem replicate_get! {n i : Nat} (v : UInt8) (hi : i < n) :
    (ByteArray.mk (Array.replicate n v)).get! i = v := by
  rw [Decompile.Contract.get!_eq]
  simp [hi]

theorem toUInt8_eq (x : UInt64) : x.toUInt8 = UInt8.ofNat (x.toNat % 256) := by
  apply UInt8.toNat_inj.mp
  simp

/-- **`sol_memset_`.** -/
theorem memset_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_MEMSET (solanaBuiltinSyscallHandler c)
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [memset_eq]
  cases h1 : consumeCu j (memOpCuCost (j.getReg 3)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h3 : fillGuestSlice c.vm s1.mem (j.getReg 1) (j.getReg 3) (j.getReg 2).toUInt8 with
  | none => trivial
  | some mem' =>
  dsimp only
  rw [hm1] at h3
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have hcu := hs.cu_toInt
  rw [memOpCuCost_toNat] at e3
  have hc : max 10 ((j.getReg 3).toNat / 250) ≤ s.cu := by omega
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st2 := Sys.withCu (Sys.withR0 st0 0) (max 10 ((j.getReg 3).toNat / 250))
  have hrun : ∀ stF : Svm.SysState,
      Sys.Ret (if (j.getReg 3).toNat = 0 then (Pure.pure () : Svm.SysM Unit) else do
        let [d] ← Svm.Sys.translateMut
            [{ vaddr := (j.getReg 1).toNat, align := 1, sz := (j.getReg 3).toNat, isSlice := true }]
          | Svm.Sys.fail .syscall
        Svm.Sys.writeSlice d (ByteArray.mk (Array.replicate (j.getReg 3).toNat
          (UInt8.ofNat ((j.getReg 2).toNat % 256))))) st2 () stF →
      Sys.Ret (Svm.Sys.memset (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
        (s.getReg 4).toNat (s.getReg 5).toNat) st0 () stF := by
    intro stF hF
    rw [r1, r2, r3]
    unfold Svm.Sys.memset
    exact Sys.Ret.bind (Sys.Ret.setR0 _ _) (Sys.Ret.bind (Sys.Ret.chargeMemOp hc) hF)
  by_cases hz : j.getReg 3 = 0
  · have hz' : (j.getReg 3).toNat = 0 := by simp [hz]
    have hm' : mem' = j.mem := by
      unfold fillGuestSlice at h3
      simp [hz] at h3
      exact h3.symm
    refine ⟨_, _, handler_exit (key_memset f) rfl (hrun st2 (Sys.Ret.ite_pos hz' (Sys.Ret.pure _ _))),
      rfl, ?_, rfl⟩
    show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
    rw [Nat.min_eq_left (by omega), e1, hm']
    exact rel_result hs (by rw [e3]) hc hs.mem
  obtain ⟨rid, off, hloc, hwr, hmem⟩ := Decompile.Contract.fill_spec hz h3
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew, -⟩ := write_slice hcr.gaps hcr.frame hs.mem hz hloc hwr
  have hnz : (j.getReg 3).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
  have hR : (ByteArray.mk (Array.replicate (j.getReg 3).toNat
      (UInt8.ofNat ((j.getReg 2).toNat % 256)))).size = (j.getReg 3).toNat := by
    show (Array.replicate _ _).size = _
    simp
  have hret : Sys.Ret (if (j.getReg 3).toNat = 0 then (Pure.pure () : Svm.SysM Unit) else do
        let [d] ← Svm.Sys.translateMut
            [{ vaddr := (j.getReg 1).toNat, align := 1, sz := (j.getReg 3).toNat, isSlice := true }]
          | Svm.Sys.fail .syscall
        Svm.Sys.writeSlice d (ByteArray.mk (Array.replicate (j.getReg 3).toNat
          (UInt8.ofNat ((j.getReg 2).toNat % 256))))) st2 ()
      (Sys.withMem st2 (s.mem.setBytes ld.region ((ByteArray.mk (Array.replicate (j.getReg 3).toNat
          (UInt8.ofNat ((j.getReg 2).toNat % 256)))).copySlice 0 (s.mem.bytes ld.region) ld.off
          (ByteArray.mk (Array.replicate (j.getReg 3).toNat
            (UInt8.ofNat ((j.getReg 2).toNat % 256)))).size))) :=
    Sys.Ret.ite_neg hnz (Sys.Ret.bind (Sys.Ret.translateMut_slice
      (by unfold Svm.Sys.longMax; omega) hnz (by rw [UInt64.ofNat_toNat]; exact htd) hud)
      (Sys.Ret.writeBytes _ _ _))
  refine ⟨_, _, handler_exit (key_memset f) rfl (hrun _ hret), rfl, ?_, setBytes_resize _ _ _⟩
  show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1, hmem]
  refine rel_result hs (by rw [e3]) hc (hnew _ _ (fillBytes_size ..) ?_ ?_)
  · rw [copy_blit (by omega), blitBytesSlice_size]
  · intro i hi
    rw [fillBytes_size] at hi
    rw [copy_blit (by omega), Decompile.Contract.fill_get!,
      Decompile.Contract.blit_get! _ _ _ _ _ (by omega) (by omega), hR, hldoff]
    by_cases hin : off ≤ i ∧ i < off + (j.getReg 3).toNat
    · rw [ite_eq_left ⟨hin, hi⟩, ite_eq_left hin, replicate_get! _ (by omega), toUInt8_eq]
    · rw [ite_eq_right (fun h => hin h.1), ite_eq_right hin]
      exact hold i hi


/-! ### `sol_set_return_data` -/

theorem key_setReturnData (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_SET_RETURN_DATA = some "sol_set_return_data" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem setReturnData_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_SET_RETURN_DATA j =
    match consumeCu j (j.getReg 2 / 250 + 100) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      if j.getReg 2 > MAX_RETURN_DATA then .halt .syscallAbort s1
      else
        match readGuestSlice c.vm s1.mem (j.getReg 1) (j.getReg 2) with
        | none => .halt .accessViolation s1
        | some payload =>
          let pid := if s1.returnProgramId.size == 32 then s1.returnProgramId else zeroPubkey32
          .cont ({ s1 with returnData := payload, returnProgramId := pid }.setReg 0 0) := rfl

/-- The context moves only in the transaction's return data. -/
def ReturnDataMoves (a b : Svm.InvokeCtx) : Prop :=
  ∃ rd, b = { a with txn := { a.txn with returnData := rd } }

theorem Sys.Ret.modifyCtx (f : Svm.InvokeCtx → Svm.InvokeCtx) (s : Svm.SysState) :
    Sys.Ret (Svm.Sys.modifyCtx f) s () { s with ctx := f s.ctx } := rfl

theorem StateRel.returnData {p : Svm.Program} {j : VmState} {s : Svm.VmState} (h : StateRel p j s)
    (a b : ByteArray) : StateRel p { j with returnData := a, returnProgramId := b } s := { h with }

/-- **`sol_set_return_data`.** The data goes to trjitt's state and to the
    runtime's transaction context, which `StateRel` does not relate; the
    runtime also needs the instruction's program id, which every context the
    runtime runs a program in has (`bpfExecute` runs only a program it found
    by that id). -/
theorem setReturnData_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRelOn (fun _ env => (env.txn.programKey? env.instr).isSome) p ReturnDataMoves
      SYS_SOL_SET_RETURN_DATA (solanaBuiltinSyscallHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hpk
  obtain ⟨pk, hpk'⟩ := Option.isSome_iff_exists.mp hpk
  rw [setReturnData_eq]
  cases h1 : consumeCu j (j.getReg 2 / 250 + 100) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  by_cases hbig : j.getReg 2 > MAX_RETURN_DATA
  · rw [ite_eq_left hbig]; trivial
  rw [ite_eq_right hbig]
  cases h2 : readGuestSlice c.vm s1.mem (j.getReg 1) (j.getReg 2) with
  | none => trivial
  | some payload =>
  dsimp only
  rw [hm1] at h2
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have hcu := hs.cu_toInt
  have hsmall : (j.getReg 2).toNat ≤ 1024 := by
    have : MAX_RETURN_DATA.toNat = 1024 := rfl
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt] at hbig
    omega
  have hcost : (j.getReg 2 / 250 + 100).toNat = 100 + (j.getReg 2).toNat / 250 := by
    rw [UInt64.toNat_add, UInt64.toNat_div]; simp; omega
  rw [hcost] at e3
  have hc : 100 + (j.getReg 2).toNat / 250 ≤ s.cu := by omega
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st1 := Sys.withCu st0 (100 + (j.getReg 2).toNat / 250)
  have hrd : ∃ l? data, Sys.Ret (Svm.Sys.sliceLd (j.getReg 1).toNat 1 (j.getReg 2).toNat) st1 l? st1 ∧
      Sys.Ret (Svm.Sys.readSlice l? (j.getReg 2).toNat) st1 data st1 := by
    by_cases hz : j.getReg 2 = 0
    · have hz' : (j.getReg 2).toNat = 0 := by simp [hz]
      rw [hz']
      exact ⟨_, _, Sys.Ret.sliceLd_zero _, Sys.Ret.readSlice_none _ _⟩
    · have hnz : (j.getReg 2).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
      obtain ⟨buf, off, hres⟩ : ∃ buf off, resolveReadSlice c.vm j.mem (j.getReg 1) (j.getReg 2) =
          some (buf, off) := by
        unfold readGuestSlice at h2
        split at h2
        · cases h2
        · exact ⟨_, _, by assumption⟩
      obtain ⟨l, ht, hu, -, -, -⟩ := read_slice hcr.gaps hcr.frame hs.mem hz hres
      exact ⟨_, _, Sys.Ret.sliceLd (by unfold Svm.Sys.longMax; omega) hnz
        (by rw [UInt64.ofNat_toNat]; exact ht) hu (fun _ => Nat.mod_one _), Sys.Ret.readSlice_some _ _ _⟩
  obtain ⟨l?, data, hl, hd⟩ := hrd
  have hret : Sys.Ret (Svm.Sys.setReturnData (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) st0 ()
      (Sys.withR0 { st1 with ctx := { env with txn := { env.txn with
        returnData := { programId := pk, data } } } } 0) := by
    rw [r1, r2]
    unfold Svm.Sys.setReturnData
    refine Sys.Ret.bind (Sys.Ret.charge (by
      show _ ≤ s.cu
      simp only [Svm.Bytes.satAdd, Svm.Bytes.u64Max, Svm.Sys.syscallBaseCost, Svm.Sys.cpiBytesPerUnit]
      omega)) ?_
    refine Sys.Ret.ite_neg (c := (j.getReg 2).toNat > Svm.Sys.returnDataMax)
      (by unfold Svm.Sys.returnDataMax; omega) ?_
    refine Sys.Ret.bind ?_ (Sys.Ret.bind hd (Sys.Ret.bind (Sys.Ret.getCtx _) ?_))
    · simp only [Svm.Bytes.satAdd, Svm.Bytes.u64Max, Svm.Sys.syscallBaseCost, Svm.Sys.cpiBytesPerUnit]
      rw [show min (100 + (j.getReg 2).toNat / 250) (2 ^ 64 - 1) = 100 + (j.getReg 2).toNat / 250 by
        omega]
      exact hl
    · show Sys.Ret (match env.txn.programKey? env.instr with
        | some programId => _
        | _ => _) _ _ _
      rw [hpk']
      exact Sys.Ret.bind (Sys.Ret.modifyCtx _ _) (Sys.Ret.setR0 _ _)
  refine ⟨_, _, handler_exit (key_setReturnData f) rfl hret, ⟨_, rfl⟩, ?_, rfl⟩
  show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1]
  exact StateRel.returnData (rel_result hs (c := 100 + (j.getReg 2).toNat / 250) (by rw [e3]) hc hs.mem)
    _ _

/-! ### `sol_memcmp_` -/

theorem key_memcmp (f : Svm.FeatureSet) : Svm.syscallByKey f false SYS_SOL_MEMCMP = some "sol_memcmp_" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- Whether `sol_memcmp_`'s result slot (register 4) lies on the stack or the heap. -/
def cmpSlot (cfg : AgaveConfig) (t : VmState) : Bool :=
  match locateWrite cfg t.mem (t.getReg 4) 4 with
  | some (.stack, _) | some (.heap, _) => true
  | _ => false

/-- `sys`, except that `sol_memcmp_` stops the program unless its result slot lies on the stack or
    the heap: the only placement the symbolic executor's rule makes (`Sym.sysCmp`), and one whose
    host address trjitt and the runtime compute alike (`hostOffset_frame`). -/
def cmpOnFrame (cfg : AgaveConfig) (sys : SyscallHandler) : SyscallHandler := fun key t =>
  if key = SYS_SOL_MEMCMP ∧ cmpSlot cfg t = false then .halt .syscallAbort t else sys key t

theorem cmpSlot_spec {cfg : AgaveConfig} {t : VmState} (h : cmpSlot cfg t = true) :
    ∃ d off, locateWrite cfg t.mem (t.getReg 4) 4 = some (d, off) ∧ (d = .stack ∨ d = .heap) := by
  unfold cmpSlot at h
  split at h
  · exact ⟨_, _, by assumption, Or.inl rfl⟩
  · exact ⟨_, _, by assumption, Or.inr rfl⟩
  · cases h

/-- The host address trjitt's configuration gives the region `d` names, up to a multiple of 16. -/
def cfgHost (c : SyscallCfg) : SliceDst → Nat
  | .input => c.inputHostBase
  | .ext k => c.extHostBase.getD k 0
  | _ => 0

/-- trjitt's host offset of a writable slot is its offset from its region's host address. -/
theorem hostOffset_dst {c : SyscallCfg} {m : GuestMem} {a len : UInt64} {d : SliceDst} {off : Nat}
    (hl : locateWrite c.vm m a len = some (d, off)) : hostOffset c m a len = cfgHost c d + off := by
  unfold hostOffset
  unfold locateWrite at hl
  cases h1 : m.stack.sliceOffset c.vm a len with
  | some o => rw [h1] at hl; cases hl; exact (Nat.zero_add _).symm
  | none =>
    rw [h1] at hl
    cases h2 : m.input.offsetOf a len with
    | some o => rw [h2] at hl; cases hl; rfl
    | none =>
      rw [h2] at hl
      cases h3 : m.heap.offsetOf a len with
      | some o => rw [h3] at hl; cases hl; exact (Nat.zero_add _).symm
      | none =>
        rw [h3] at hl
        dsimp only at hl
        split at hl
        · cases hl
        · rename_i h4
          cases hf : findExtRegionIdx m.extRegions a len with
          | none => rw [hf] at hl; cases hl
          | some p => rw [hf] at hl; cases hl; simp only [h4]; rfl

/-- trjitt's host offset of a slot on the stack or the heap is its offset there. -/
theorem hostOffset_frame {c : SyscallCfg} {m : GuestMem} {a len : UInt64} {d : SliceDst} {off : Nat}
    (hl : locateWrite c.vm m a len = some (d, off)) (hd : d = .stack ∨ d = .heap) :
    hostOffset c m a len = off := by
  rw [hostOffset_dst hl]
  rcases hd with rfl | rfl <;> exact Nat.zero_add _

/-- The runtime's input regions lie on the host where the configuration says, up to a multiple of 4. -/
structure HostAgrees (c : SyscallCfg) (s : Svm.Memory) : Prop where
  input : dstHost s .input % 4 = c.inputHostBase % 4
  ext : ∀ k, dstHost s (.ext k) % 4 = c.extHostBase.getD k 0 % 4

theorem HostAgrees.dst {c : SyscallCfg} {s : Svm.Memory} (h : HostAgrees c s) (d : SliceDst) :
    dstHost s d % 4 = cfgHost c d % 4 := by
  cases d with
  | input => exact h.input
  | ext k => exact h.ext k
  | _ => rfl

theorem memcmp_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice c.vm s1.mem (j.getReg 1) (j.getReg 3) with
      | none => .halt .accessViolation s1
      | some (b1, off1) =>
        match resolveReadSlice c.vm s1.mem (j.getReg 2) (j.getReg 3) with
        | none => .halt .accessViolation s1
        | some (b2, off2) =>
          match writeGuestSlice c.vm s1.mem (j.getReg 4)
              (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (j.getReg 3).toNat).toUInt32) with
          | none => .halt .accessViolation s1
          | some mem' =>
            if !hostAligned c s1.mem (j.getReg 4) 4 4 then .halt .syscallAbort s1
            else .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl

/-- trjitt's four result bytes are the runtime's little-endian encoding of the same word. -/
theorem le32_le (x : UInt32) : le32Bytes x = Svm.Bytes.le 4 x.toNat := by
  have hz : (Svm.Bytes.zeros 4).size = 4 := rfl
  apply ba_ext (by simp [Svm.Bytes.le, hz]; rfl)
  intro i hi
  have hi4 : i < 4 := hi
  rw [Svm.Bytes.le, storeLE_get!, if_pos ⟨Nat.zero_le _, by omega, by rw [hz]; omega⟩, Nat.sub_zero]
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
  · apply UInt8.toNat_inj.mp
    simp [le32Bytes, ByteArray.get!, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    try omega

/-- The word trjitt writes for a first difference of the bytes `a` and `b` is the runtime's
    `(a - b) mod 2^32`. -/
theorem cmp_word (a b : UInt8) :
    (Int32.ofUInt32 (a.toUInt32 - b.toUInt32)).toUInt32.toNat =
      (((a.toNat : Int) - (b.toNat : Int)) % 2 ^ 32).toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp [UInt32.toNat_sub]
  omega

/-- **The comparison both models make.** Over slices whose bytes are trjitt's source bytes, the
    word trjitt writes is the runtime's: the difference of the first differing bytes, or zero
    (also when the runtime sees the same slice twice, `P`). -/
theorem cmp_diff {B1 B2 b0 b1 : ByteArray} {o1 o2 n : Nat} {P : Prop} [Decidable P]
    (h0 : ∀ i, i < n → b0.get! i = B1.get! (o1 + i)) (h1 : ∀ i, i < n → b1.get! i = B2.get! (o2 + i))
    (hP : P → ∀ i, i < n → b0.get! i = b1.get! i) :
    le32Bytes (compareBytesDiffAt B1 o1 B2 o2 n).toUInt32 =
      Svm.Bytes.le 4 (((if P then 0 else
        match (List.range n).find? (fun i => decide (b0.get! i ≠ b1.get! i)) with
        | some i => ((b0.get! i).toNat : Int) - ((b1.get! i).toNat : Int)
        | none => 0) : Int) % 2 ^ 32).toNat := by
  rw [le32_le]
  congr 1
  unfold compareBytesDiffAt
  have hall : (∀ i, i < n → b0.get! i = b1.get! i) →
      (compareBytesDiffAt.go B1 B2 o1 o2 n) = 0 := by
    intro he
    rw [Decompile.Sym.cmp_go B1 B2 n o1 o2 n (Nat.le_refl _)
      (fun i hi => by rw [← h0 i hi, ← h1 i hi]; exact he i hi) (fun h => absurd h (Nat.lt_irrefl _))]
    simp
  by_cases hp : P
  · rw [if_pos hp, hall (hP hp)]
    rfl
  · rw [if_neg hp]
    cases hf : (List.range n).find? (fun i => decide (b0.get! i ≠ b1.get! i)) with
    | none =>
      rw [List.find?_range_eq_none] at hf
      rw [hall (fun i hi => by simpa using hf i hi)]
      rfl
    | some k =>
      rw [List.find?_range_eq_some] at hf
      obtain ⟨hk, hkr, hbefore⟩ := hf
      have hkn : k < n := List.mem_range.mp hkr
      rw [Decompile.Sym.cmp_go B1 B2 k o1 o2 n (Nat.le_of_lt hkn)
        (fun i hi => by rw [← h0 i (by omega), ← h1 i (by omega)]; simpa using hbefore i hi)
        (fun _ => by rw [← h0 k hkn, ← h1 k hkn]; simpa using hk), if_pos hkn]
      show (Int32.ofUInt32 _).toUInt32.toNat = _
      rw [cmp_word, ← h0 k hkn, ← h1 k hkn]

/-- **`sol_memcmp_`**, pointer alignment checked (`c.checkAligned`, true of `SyscallCfg.ofProgram`):
    whenever trjitt's handler continues from a state whose result slot, aligned for trjitt, is
    aligned for the runtime (`host`), the runtime's body reads the same two slices (in any input
    region), translates the same slot, writes the same four bytes there and charges the same
    units, with or without `virtual_address_space_adjustments`.

    Who discharges the hypotheses: `hcr` the program certificate (`ProgRel.cfgRel`); `hal` the
    syscall configuration; `host` the slot's placement (`memcmp_keyRel`) or the input's host
    address (`memcmp_host`). -/
theorem memcmp_at {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p)
    (hal : c.checkAligned = true) (f : Svm.FeatureSet) (invoke : Svm.Invoker) {j : VmState}
    {s : Svm.VmState} (env : Svm.InvokeCtx) (hs : StateRel p j s)
    (host : ∀ d off, locateWrite c.vm j.mem (j.getReg 4) 4 = some (d, off) →
      (cfgHost c d + off) % 4 = 0 → (dstHost s.mem d + off) % 4 = 0) :
    match solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP j with
    | .cont j' => ∃ s' env', Svm.syscallHandler f p.memCfg invoke SYS_SOL_MEMCMP s env = .exit s' env' ∧ env = env' ∧
        StateRel p j' { s' with cu := min s'.cu s.cu } ∧ s'.mem.resizeDelta = s.mem.resizeDelta
    | .halt .ok _ => False
    | .halt _ _ => True := by
  rw [memcmp_eq]
  cases h1 : consumeCu j (memOpCuCost (j.getReg 3)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice c.vm s1.mem (j.getReg 1) (j.getReg 3) with
  | none => trivial
  | some x =>
  obtain ⟨B1, o1⟩ := x
  dsimp only
  cases h3 : resolveReadSlice c.vm s1.mem (j.getReg 2) (j.getReg 3) with
  | none => trivial
  | some y =>
  obtain ⟨B2, o2⟩ := y
  dsimp only
  cases h4 : writeGuestSlice c.vm s1.mem (j.getReg 4)
      (le32Bytes (compareBytesDiffAt B1 o1 B2 o2 (j.getReg 3).toNat).toUInt32) with
  | none => trivial
  | some mem' =>
  dsimp only
  by_cases hali : (!hostAligned c s1.mem (j.getReg 4) 4 4) = true
  · rw [if_pos hali]; trivial
  rw [if_neg hali]
  rw [hm1] at h2 h3 h4 hali
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have r4 : s.getReg 4 = j.getReg 4 := hs.arg 4 (by decide)
  have hcu := hs.cu_toInt
  rw [memOpCuCost_toNat] at e3
  have hc : max 10 ((j.getReg 3).toNat / 250) ≤ s.cu := by omega
  rw [Decompile.Contract.writeGuestSlice_le32] at h4
  obtain ⟨d, off, hloc, hwr, hmem⟩ := Decompile.Contract.blit_spec (by decide) h4
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew, hhost⟩ :=
    write_slice hcr.gaps hcr.frame hs.mem (by decide) hloc hwr
  have hal4 : (dstHost s.mem d + off) % 4 = 0 := by
    refine host d off hloc ?_
    simp only [hostAligned, hal, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at hali
    rw [hostOffset_dst hloc] at hali
    exact Classical.byContradiction fun h => hali ⟨by decide, h⟩
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let stc := Sys.withCu (Sys.withR0 st0 0) (max 10 ((j.getReg 3).toNat / 250))
  have hsl : ∀ (a : UInt64) (B : ByteArray) (o : Nat),
      resolveReadSlice c.vm j.mem a (j.getReg 3) = some (B, o) →
      ∃ l? : Option Svm.Loc, ∃ b : ByteArray,
        Sys.Ret (Svm.Sys.sliceLd a.toNat 1 (j.getReg 3).toNat) stc l? stc ∧
        Sys.Ret (Svm.Sys.readSlice l? (j.getReg 3).toNat) stc b stc ∧
        (∀ i, i < (j.getReg 3).toNat → b.get! i = B.get! (o + i)) ∧
        b = (match l? with
          | some l => (s.mem.bytes l.region).extract l.off (l.off + (j.getReg 3).toNat)
          | none => ByteArray.empty) := by
    intro a B o hr
    by_cases hz : j.getReg 3 = 0
    · have hz' : (j.getReg 3).toNat = 0 := by simp [hz]
      rw [hz']
      exact ⟨none, _, Sys.Ret.sliceLd_zero _, Sys.Ret.readSlice_none _ _,
        fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩
    · have hnz : (j.getReg 3).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
      obtain ⟨l, ht, hu, hlfit, hbound, hbytes⟩ := read_slice hcr.gaps hcr.frame hs.mem hz hr
      exact ⟨some l, _, Sys.Ret.sliceLd (by unfold Svm.Sys.longMax; omega) hnz
          (by rw [UInt64.ofNat_toNat]; exact ht) hu (fun _ => Nat.mod_one _),
        Sys.Ret.readSlice_some _ _ _,
        fun i hi => by
          show ((s.mem.bytes l.region).extract l.off (l.off + (j.getReg 3).toNat)).get! i = _
          rw [extract_get! hlfit hi]; exact hbytes i hi, rfl⟩
  obtain ⟨l0, b0, hl0, hb0, hb0B, hb0e⟩ := hsl _ _ _ h2
  obtain ⟨l1, b1, hl1, hb1, hb1B, hb1e⟩ := hsl _ _ _ h3
  have hdiff := cmp_diff (P := l0 = l1) hb0B hb1B (fun he i _ => by rw [hb0e, hb1e, he])
  have htm : Sys.Ret (Svm.Sys.translateMut
      [{ vaddr := (j.getReg 4).toNat, align := 4, sz := 4, isSlice := false }]) stc [some ld] stc :=
    Sys.Ret.translateMut_one (by unfold Svm.Sys.longMax; omega) (by rw [UInt64.ofNat_toNat]; exact htd)
      hud (fun _ => by
        show s.mem.hostAddr ld % 4 = 0
        rw [hhost]; exact hal4)
  have hret : Sys.Ret (Svm.Sys.memcmp (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) st0 ()
      (Sys.withMem stc (s.mem.setBytes ld.region
        ((le32Bytes (compareBytesDiffAt B1 o1 B2 o2 (j.getReg 3).toNat).toUInt32).copySlice 0
          (s.mem.bytes ld.region) ld.off 4))) := by
    rw [r1, r2, r3, r4]
    unfold Svm.Sys.memcmp
    refine Sys.Ret.bind (Sys.Ret.setR0 _ _) (Sys.Ret.bind (Sys.Ret.chargeMemOp hc)
      (Sys.Ret.bind hl0 (Sys.Ret.bind hl1 (Sys.Ret.bind htm ?_))))
    refine Sys.Ret.bind hb0 (Sys.Ret.bind hb1 ?_)
    rw [hdiff]
    exact Sys.Ret.writeBytes _ _ _
  refine ⟨_, _, handler_exit (key_memcmp f) rfl hret, rfl, ?_, setBytes_resize _ _ _⟩
  show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1, hmem]
  have hV : (le32Bytes (compareBytesDiffAt B1 o1 B2 o2 (j.getReg 3).toNat).toUInt32).size = 4 := rfl
  have h44 : (4 : UInt64).toNat = 4 := rfl
  rw [h44] at hfit
  refine rel_result hs (by rw [e3]) hc (hnew _ _ (blitBytesSlice_size ..) ?_ ?_)
  · rw [← hV, copy_blit (by rw [hV]; omega), blitBytesSlice_size]
  · intro i hi
    rw [blitBytesSlice_size] at hi
    rw [← hV, copy_blit (by rw [hV]; omega), h44, Decompile.Contract.blit_get! _ _ _ _ _ (by rw [hV]; omega) hfit,
      Decompile.Contract.blit_get! _ _ _ _ _ (by omega) (by omega), hldoff]
    by_cases hin : off ≤ i ∧ i < off + 4
    · rw [ite_eq_left hin, ite_eq_left (by rw [hV]; exact hin)]
    · rw [ite_eq_right hin, ite_eq_right (by rw [hV]; exact hin)]
      exact hold i hi

/-- **`sol_memcmp_`**, its result slot on the stack or the heap (`cmpOnFrame`): no hypothesis on where
    the input lies. -/
theorem memcmp_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p)
    (hal : c.checkAligned = true) (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_MEMCMP (cmpOnFrame c.vm (solanaBuiltinSyscallHandler c))
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  unfold cmpOnFrame
  by_cases hslot : cmpSlot c.vm j = false
  · rw [if_pos ⟨rfl, hslot⟩]; trivial
  rw [if_neg (fun h => hslot h.2)]
  obtain ⟨d, off, hloc, hd⟩ := cmpSlot_spec (by simpa using hslot)
  refine memcmp_at hcr hal f invoke env hs fun d' off' h h0 => ?_
  rw [hloc] at h
  cases h
  rcases hd with rfl | rfl <;> exact h0

/-- **`sol_memcmp_`**, its result slot anywhere, where the input lies on the host as the configuration
    says. -/
theorem memcmp_host {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p)
    (hal : c.checkAligned = true) (f : Svm.FeatureSet) (invoke : Svm.Invoker) {j : VmState}
    {s : Svm.VmState} (env : Svm.InvokeCtx) (hs : StateRel p j s) (host : HostAgrees c s.mem) :
    match solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP j with
    | .cont j' => ∃ s' env', Svm.syscallHandler f p.memCfg invoke SYS_SOL_MEMCMP s env = .exit s' env' ∧ env = env' ∧
        StateRel p j' { s' with cu := min s'.cu s.cu } ∧ s'.mem.resizeDelta = s.mem.resizeDelta
    | .halt .ok _ => False
    | .halt _ _ => True :=
  memcmp_at hcr hal f invoke env hs fun d off _ h0 => by have := host.dst d; omega

end SolanaLift.Refine
