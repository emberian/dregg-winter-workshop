import SolanaLift.Refine.Syscalls

/-!
# The memory and log syscalls, key by key

Each `*_keyRel` is `KeyRel` for one key of trjitt's
`solanaBuiltinSyscallHandler` against the runtime's `Svm.syscallHandler`,
for every feature set and invoker: whenever trjitt's handler continues, the
runtime's syscall body runs to completion on the related state, charges the
same units, reads and writes the same bytes, sets `r0 = 0` and leaves the
context as it was.

The hypotheses `p.vasAdjust = false` and `p.stackGaps = false` are those of
`SolanaLift.Refine.Syscalls`: the first is `ProgRel.vas`; the second holds
for every program loaded without stack-frame gaps (sBPF v1 and later) and is
where a gapped (v0) program still needs trjitt's slice helpers to translate
the stack as its loads do.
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

/-- **`sol_memcpy_`.** -/
theorem memcpy_keyRel {p : Svm.Program} (hv : p.vasAdjust = false) (hg : p.stackGaps = false)
    (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_MEMCPY solanaBuiltinSyscallHandler (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs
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
  have hcfg : p.memCfg.vasAdjust = false := hv
  have hgaps : p.memCfg.stackGaps = false := hg
  rw [memOpCuCost_toNat] at e3
  have hc : max 10 ((j.getReg 3).toNat / 250) ≤ s.cu := by omega
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st2 := Sys.withR0 (Sys.withCu st0 (max 10 ((j.getReg 3).toNat / 250))) 0
  have hrun : ∀ stF : Svm.SysState, Sys.Ret (Svm.Sys.memmoveCore (j.getReg 1).toNat (j.getReg 2).toNat
      (j.getReg 3).toNat) st2 () stF →
      Sys.Ret (Svm.Sys.memcpy (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
        (s.getReg 4).toNat (s.getReg 5).toNat) st0 () stF := by
    intro stF hF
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
  by_cases hz : j.getReg 3 = 0
  · -- nothing is copied
    have hz' : (j.getReg 3).toNat = 0 := by simp [hz]
    have hm' : mem' = j.mem := by
      unfold blitGuestSliceFrom at h3
      simp [hz] at h3
      exact h3.symm
    refine ⟨_, _, handler_exit (key_memcpy f) rfl (hrun st2 (by rw [hz']; exact Sys.Ret.memmoveCore_zero _ _ _)),
      rfl, ?_, rfl⟩
    show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
    rw [Nat.min_eq_left (by omega), e1, hm', hz']
    exact rel_result hs (by rw [e3, hz']) (by rw [← hz']; exact hc) hs.mem
  -- the copy
  obtain ⟨rid, off, hloc, hwr, hmem⟩ := Decompile.Contract.blit_spec hz h3
  obtain ⟨ls, hts, hus, hlsfit, hbound, hlsb⟩ := read_slice hs.mem hgaps hz h2
  obtain ⟨ld, htd, hud, hldoff, hfit, hsz, hsmall, hold, hnew⟩ := write_slice hs.mem hgaps hz hloc hwr
  have hbuf := Decompile.Contract.resolve_fit hz h2
  have hnz : (j.getReg 3).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
  have hB := extract_size hlsfit
  have hret := Sys.Ret.memmoveCore (s := st2) (dst := (j.getReg 1).toNat) (src := (j.getReg 2).toNat)
    hcfg (by unfold Svm.Sys.longMax; omega) hnz (by rw [UInt64.ofNat_toNat]; exact htd) hud
    (by rw [UInt64.ofNat_toNat]; exact hts) hus
  refine ⟨_, _, handler_exit (key_memcpy f) rfl (hrun _ hret), rfl, ?_, setBytes_resize _ _ _⟩
  show StateRel p _ ⟨_, min (s.cu - _) s.cu⟩
  rw [Nat.min_eq_left (by omega), e1, hmem]
  have hmem2 : st2.vm.mem = s.mem := rfl
  refine rel_result hs (by rw [e3]) hc (hnew _ _ (blitBytesSlice_size ..) ?_ ?_)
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
theorem log_keyRel {p : Svm.Program} (hg : p.stackGaps = false) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_LOG solanaBuiltinSyscallHandler (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs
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
  have hgaps : p.memCfg.stackGaps = false := hg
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

end SolanaLift.Refine
