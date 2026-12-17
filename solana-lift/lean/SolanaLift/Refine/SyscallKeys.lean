import SolanaLift.Refine.Syscalls

/-!
# The memory and log syscalls, key by key

Each `*_keyRel` is `KeyRelOn StackLow` for one key of trjitt's
`solanaBuiltinSyscallHandler` against the runtime's `Svm.syscallHandler`,
for every feature set and invoker: whenever trjitt's handler continues from
a related state whose stack has no gaps or is one frame long, the runtime's
syscall body runs to completion on the related state, charges the same
units, reads and writes the same bytes, sets `r0 = 0` and leaves the context
as it was. `p.vasAdjust = false` is `ProgRel.vas`.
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

theorem memcpy_eq (j : VmState) : solanaBuiltinSyscallHandler SYS_SOL_MEMCPY j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      if j.getReg 3 > 0 && absDiffU64 (j.getReg 1) (j.getReg 2) < j.getReg 3 then
        .halt .syscallAbort s1
      else
        match resolveReadSlice s1.mem (j.getReg 2) (j.getReg 3) with
        | none => .halt .accessViolation s1
        | some (srcBuf, srcOff) =>
          match blitGuestSliceFrom s1.mem (j.getReg 1) srcBuf srcOff (j.getReg 3) with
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
theorem copy_rel {p : Svm.Program} (hv : p.vasAdjust = false) {j : VmState} {s : Svm.VmState}
    (env : Svm.InvokeCtx) (hs : StateRel p j s) (hg : StackLow p j) {c1 : Int64} {c : Nat}
    (hcu : c1.toInt = j.cu.toInt - c) (hc : c ≤ s.cu) {buf : ByteArray} {o : Nat} {mem' : GuestMem}
    (h2 : resolveReadSlice j.mem (j.getReg 2) (j.getReg 3) = some (buf, o))
    (h3 : blitGuestSliceFrom j.mem (j.getReg 1) buf o (j.getReg 3) = some mem') :
    ∃ stF : Svm.SysState,
      Sys.Ret (Svm.Sys.memmoveCore (j.getReg 1).toNat (j.getReg 2).toNat (j.getReg 3).toNat)
        (Sys.withR0 (Sys.withCu { vm := s, ctx := env, memCfg := p.memCfg } c) 0) () stF ∧
      stF.ctx = env ∧ stF.vm.cu = s.cu - c ∧
      StateRel p ({ j with cu := c1, mem := mem' }.setReg 0 0) stF.vm ∧
      stF.vm.mem.resizeDelta = s.mem.resizeDelta := by
  have hcfg : p.memCfg.vasAdjust = false := hv
  have hgaps : p.memCfg.stackGaps = false ∨ j.mem.stack.data.size ≤ 4096 := hg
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
  obtain ⟨ls, hts, hus, hlsfit, hbound, hlsb⟩ := read_slice hs.mem hgaps hz h2
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew⟩ := write_slice hs.mem hgaps hz hloc hwr
  have hbuf := Decompile.Contract.resolve_fit hz h2
  have hnz : (j.getReg 3).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
  have hB := extract_size hlsfit
  have hret := Sys.Ret.memmoveCore (s := st2) (dst := (j.getReg 1).toNat) (src := (j.getReg 2).toNat)
    hcfg (by unfold Svm.Sys.longMax; omega) hnz (by rw [UInt64.ofNat_toNat]; exact htd) hud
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
theorem memcpy_keyRel {p : Svm.Program} (hv : p.vasAdjust = false) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRelOn (StackLow p) p Eq SYS_SOL_MEMCPY solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hg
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
  cases h2 : resolveReadSlice s1.mem (j.getReg 2) (j.getReg 3) with
  | none => trivial
  | some x =>
  obtain ⟨buf, o⟩ := x
  dsimp only
  cases h3 : blitGuestSliceFrom s1.mem (j.getReg 1) buf o (j.getReg 3) with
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
  obtain ⟨stF, hF, hctx, hcuF, hrel, hres⟩ := copy_rel hv env hs hg (c1 := s1.cu) (by rw [e3]) hc h2 h3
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

theorem memmove_eq (j : VmState) : solanaBuiltinSyscallHandler SYS_SOL_MEMMOVE j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice s1.mem (j.getReg 2) (j.getReg 3) with
      | none => .halt .accessViolation s1
      | some (srcBuf, srcOff) =>
        match blitGuestSliceFrom s1.mem (j.getReg 1) srcBuf srcOff (j.getReg 3) with
        | none => .halt .accessViolation s1
        | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl

/-- **`sol_memmove_`.** -/
theorem memmove_keyRel {p : Svm.Program} (hv : p.vasAdjust = false) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRelOn (StackLow p) p Eq SYS_SOL_MEMMOVE solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hg
  rw [memmove_eq]
  cases h1 : consumeCu j (memOpCuCost (j.getReg 3)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice s1.mem (j.getReg 2) (j.getReg 3) with
  | none => trivial
  | some x =>
  obtain ⟨buf, o⟩ := x
  dsimp only
  cases h3 : blitGuestSliceFrom s1.mem (j.getReg 1) buf o (j.getReg 3) with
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
  obtain ⟨stF, hF, hctx, hcuF, hrel, hres⟩ := copy_rel hv env hs hg (c1 := s1.cu) (by rw [e3]) hc h2 h3
  have hrun : Sys.Ret (Svm.Sys.memmove (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := env, memCfg := p.memCfg } () stF := by
    rw [r1, r2, r3]
    unfold Svm.Sys.memmove
    exact Sys.Ret.bind (Sys.Ret.chargeMemOp hc) (Sys.Ret.bind (Sys.Ret.setR0 _ _) hF)
  refine ⟨_, _, handler_exit (key_memmove f) rfl hrun, hctx.symm, ?_, hres⟩
  rw [show min stF.vm.cu s.cu = stF.vm.cu by omega, e1]
  exact hrel

/-! ### `sol_log_` -/

theorem log_eq (j : VmState) : solanaBuiltinSyscallHandler SYS_SOL_LOG j =
    match consumeCu j (if j.getReg 2 ≥ 100 then j.getReg 2 else 100) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice s1.mem (j.getReg 1) (j.getReg 2) with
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
theorem log_keyRel {p : Svm.Program} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRelOn (StackLow p) p Eq SYS_SOL_LOG solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hg
  rw [log_eq]
  cases h1 : consumeCu j (if j.getReg 2 ≥ 100 then j.getReg 2 else 100) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice s1.mem (j.getReg 1) (j.getReg 2) with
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
  have hgaps : p.memCfg.stackGaps = false ∨ j.mem.stack.data.size ≤ 4096 := hg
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
      obtain ⟨l, ht, hu, hfit, hbound, hbytes⟩ := read_slice hs.mem hgaps hz h2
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
  ∀ j : VmState, solanaBuiltinSyscallHandler k j =
    match consumeCu j 100 with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 => .cont (s1.setReg 0 0)

theorem charges100_log64 : Charges100 SYS_SOL_LOG_64 := fun _ => rfl
theorem charges100_logComputeUnits : Charges100 SYS_SOL_LOG_COMPUTE_UNITS := fun _ => rfl

/-- The keys that charge 100 units and set `r0 = 0`, given that `Svm`'s body
    does the same. -/
theorem charge100_keyRel {p : Svm.Program} {k : UInt32} (hk : Charges100 k) {f : Svm.FeatureSet}
    {invoke : Svm.Invoker} {name : String} {sc : Svm.Syscall}
    (hn : Svm.syscallByKey f false k = some name) (ht : Svm.Sys.byName? invoke name = some sc)
    (hsc : ∀ (a b c d e : Nat) (st : Svm.SysState), 100 ≤ st.vm.cu →
      Sys.Ret (sc a b c d e) st () (Sys.withR0 (Sys.withCu st 100) 0)) :
    KeyRel p Eq k solanaBuiltinSyscallHandler (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  rw [hk]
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
theorem log64_keyRel {p : Svm.Program} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG_64 solanaBuiltinSyscallHandler (Svm.syscallHandler f p.memCfg invoke) :=
  charge100_keyRel charges100_log64 (key_log64 f) rfl fun _ _ _ _ _ _ hc =>
    Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.setR0 _ _)

/-- **`sol_log_compute_units_`.** -/
theorem logComputeUnits_keyRel {p : Svm.Program} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG_COMPUTE_UNITS solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke) :=
  charge100_keyRel charges100_logComputeUnits (key_logComputeUnits f) rfl fun _ _ _ _ _ _ hc =>
    Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.setR0 _ _)

theorem logPubkey_eq (j : VmState) : solanaBuiltinSyscallHandler SYS_SOL_LOG_PUBKEY j =
    match consumeCu j 100 with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match resolveReadSlice s1.mem (j.getReg 1) 32 with
      | none => .halt .accessViolation s1
      | some _ => .cont (s1.setReg 0 0) := rfl

/-- **`sol_log_pubkey`.** -/
theorem logPubkey_keyRel {p : Svm.Program} (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRelOn (StackLow p) p Eq SYS_SOL_LOG_PUBKEY solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hg
  rw [logPubkey_eq]
  cases h1 : consumeCu j 100 with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h2 : resolveReadSlice s1.mem (j.getReg 1) 32 with
  | none => trivial
  | some x =>
  dsimp only
  rw [hm1] at h2
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have hcu := hs.cu_toInt
  have hc : 100 ≤ s.cu := by simp at e3; omega
  obtain ⟨l, ht, hu, -, -, -⟩ := read_slice hs.mem hg (by decide) h2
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

theorem memset_eq (j : VmState) : solanaBuiltinSyscallHandler SYS_SOL_MEMSET j =
    match consumeCu j (memOpCuCost (j.getReg 3)) with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 =>
      match fillGuestSlice s1.mem (j.getReg 1) (j.getReg 3) (j.getReg 2).toUInt8 with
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
theorem memset_keyRel {p : Svm.Program} (hv : p.vasAdjust = false) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRelOn (StackLow p) p Eq SYS_SOL_MEMSET solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs hg
  rw [memset_eq]
  cases h1 : consumeCu j (memOpCuCost (j.getReg 3)) with
  | none => trivial
  | some s1 =>
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  dsimp only
  cases h3 : fillGuestSlice s1.mem (j.getReg 1) (j.getReg 3) (j.getReg 2).toUInt8 with
  | none => trivial
  | some mem' =>
  dsimp only
  rw [hm1] at h3
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have hcu := hs.cu_toInt
  have hcfg : p.memCfg.vasAdjust = false := hv
  have hgaps : p.memCfg.stackGaps = false ∨ j.mem.stack.data.size ≤ 4096 := hg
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
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew⟩ := write_slice hs.mem hgaps hz hloc hwr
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
    Sys.Ret.ite_neg hnz (Sys.Ret.bind (Sys.Ret.translateMut_slice hcfg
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

end SolanaLift.Refine
