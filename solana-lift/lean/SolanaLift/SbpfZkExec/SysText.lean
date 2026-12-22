-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.SysSlices
import SolanaLift.SbpfZkExec.SysTextBase

/-!
# Syscalls: text, slice descriptors, the hash, address derivations

`sol_log_`, `sol_log_pubkey`, `sol_log_data`, `sol_sha256`, `sol_create_program_address` and
`sol_try_find_program_address`: where the word machine's syscall continues, the reference handler
continues in a related state.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

section

variable {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
  {c : SvmSyscalls.SyscallCfg} {s s' : SbpfWordSem.St} {st : Sbpf.VmState}

/-- A readable slice, as a place in a buffer and the bytes there. -/
theorem resolve_bytesAt {mem : SbpfWordSem.Bytes} {m : Sbpf.GuestMem} {tcfg : Sbpf.AgaveConfig}
    (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    {va n : UInt64} {bs : SbpfWordSem.ByteList}
    (h : SbpfWordSem.readSlice cfg mem ro va.toBitVec n.toNat = some bs) :
    ∃ buf off, SvmSyscalls.resolveReadSlice tcfg m va n = some (buf, off) ∧
      off + n.toNat ≤ buf.size ∧ bytesAt buf off n.toNat = bs := by
  obtain ⟨buf, off, h1, h2, h3⟩ := resolveReadSlice_refines hok hgaps hframe hrel h
  refine ⟨buf, off, h1, h2, ?_⟩
  rw [bytesAt, byteList_extract, Nat.add_sub_cancel_left]
  exact h3

theorem logText_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysLogText cfg ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_LOG st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, -, -⟩ := h.consume hok
    (cost := if st.getReg 2 ≥ 100 then st.getReg 2 else 100) (by
      rw [← r2]
      by_cases hl : st.getReg 2 ≥ 100
      · have hl' : 100#64 ≤ (st.getReg 2).toBitVec := hl
        simp only [hl, hl', ↓reduceIte]
      · have hl' : ¬ 100#64 ≤ (st.getReg 2).toBitVec := hl
        simp only [hl, hl', ↓reduceIte]
        rfl) hc
  obtain ⟨bs, hb, hr⟩ := Option.bind_eq_some_iff.mp hs
  rw [← r1, ← r2] at hb
  obtain ⟨buf, off, eb, hsz, hbs⟩ := resolve_bytesAt hok hgaps hframe h1.mem hb
  simp only [Option.ite_none_right_eq_some] at hr
  obtain ⟨hv, hr⟩ := hr
  have hv' : SvmSyscalls.isValidUtf8Slice buf off (st.getReg 2).toNat = true := by
    rw [isValidUtf8Slice_eq _ _ _ hsz, hbs]; exact hv
  refine ⟨_, ?_, h1.ret0 (v := 0) rfl hr⟩
  simp only [ge_iff_le] at e
  syscall_simp [e, eb, hv']

theorem logKey_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysLogKey cfg ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_LOG_PUBKEY st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, -, -⟩ := h.consume hok (cost := 100) rfl hc
  obtain ⟨bs, hb, hr⟩ := Option.bind_eq_some_iff.mp hs
  rw [← r1] at hb
  obtain ⟨buf, off, eb, -, -⟩ := resolve_bytesAt (n := 32) hok hgaps hframe h1.mem hb
  refine ⟨_, ?_, h1.ret0 (v := 0) rfl hr⟩
  syscall_simp [e, eb]

/-! ## Slice descriptors -/

theorem sumLens_refines (descs : ByteArray) (dOff : Nat) :
    ∀ (k idx : Nat) (acc : UInt64) (tot : Word), dOff + (idx + k) * 16 ≤ descs.size →
      SbpfWordSem.sumLens (SbpfWordSem.sliceDescs (bytesAt descs (dOff + idx * 16) (k * 16)) k)
        acc.toBitVec = some tot →
      ∃ t, SvmSyscalls.logDataSumLengths descs dOff k idx acc = some t ∧ t.toBitVec = tot := by
  intro k
  induction k with
  | zero =>
    intro idx acc tot _ h
    cases h
    exact ⟨acc, rfl, rfl⟩
  | succ k ih =>
    intro idx acc tot hsz h
    rw [sliceDescs_succ _ _ _ _ hsz, SbpfWordSem.sumLens] at h
    simp only [Option.ite_none_right_eq_some] at h
    obtain ⟨hlt, h⟩ := h
    obtain ⟨t, h1, h2⟩ := ih (idx + 1) (acc + Sbpf.readU64LE descs (dOff + idx * 16 + 8)) tot
      (by omega) h
    refine ⟨t, ?_, h2⟩
    rw [SvmSyscalls.logDataSumLengths]
    have hn : ¬ Sbpf.readU64LE descs (dOff + idx * 16 + 8) > 0xFFFFFFFFFFFFFFFF - acc := by
      have ha := acc.toNat_lt
      have hs : (0xFFFFFFFFFFFFFFFF - acc : UInt64).toNat = 2 ^ 64 - 1 - acc.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          show acc.toNat ≤ 18446744073709551615
          omega))
      have hlt' : acc.toNat + (Sbpf.readU64LE descs (dOff + idx * 16 + 8)).toNat < 2 ^ 64 := hlt
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hs]
      omega
    simp only [hn, ↓reduceIte]
    exact h1

theorem validateSlices_refines {mem : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
    {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    (descs : ByteArray) (dOff : Nat) :
    ∀ (k idx : Nat), dOff + (idx + k) * 16 ≤ descs.size →
      (SbpfWordSem.sliceDescs (bytesAt descs (dOff + idx * 16) (k * 16)) k).all
        (fun d => d.2 == 0#64 ||
          (SbpfWordSem.readSlice cfg mem ro d.1 d.2.toNat).isSome) = true →
      SvmSyscalls.logDataValidateSlices tcfg m descs dOff k idx = true := by
  intro k
  induction k with
  | zero => intro idx _ _; rfl
  | succ k ih =>
    intro idx hsz h
    rw [sliceDescs_succ _ _ _ _ hsz, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    rw [SvmSyscalls.logDataValidateSlices]
    generalize Sbpf.readU64LE descs (dOff + idx * 16) = p at h0
    generalize Sbpf.readU64LE descs (dOff + idx * 16 + 8) = n at h0
    have hn : (decide (n > 0) && (SvmSyscalls.resolveReadSlice tcfg m p n).isNone) = false := by
      rw [Bool.or_eq_true] at h0
      rcases h0 with h0 | h0
      · have : n = 0 := UInt64.toBitVec_inj.mp (beq_iff_eq.mp h0)
        subst this
        rfl
      · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h0
        obtain ⟨buf, off, eb, -, -⟩ := resolve_bytesAt hok hgaps hframe hrel hbs
        rw [eb]
        simp
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact ih (idx + 1) (by omega) h

/-- `r2 * 16`, where `r2` is at most a small bound. -/
theorem descs_size (n : UInt64) {b : Nat} (hb : b ≤ 20000) (h : n.toNat ≤ b) :
    (n * 16).toNat = n.toNat * 16 := by
  rw [UInt64.toNat_mul]
  show n.toNat * 16 % 2 ^ 64 = _
  omega

theorem logData_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (hs : SbpfWordSem.sysLogDataF cfg sc ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_LOG_DATA st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  unfold SbpfWordSem.sysLogDataF at hs
  rw [← r1, ← r2] at hs
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e1, h1, -, -⟩ := h.consume hok (cost := 100) rfl hc
  simp only [Option.ite_none_left_eq_some, UInt64.toNat_toBitVec] at hs
  obtain ⟨hcnt, hs⟩ := hs
  have hcnt' : (st.getReg 2).toNat ≤ 10000 := Nat.le_of_not_lt hcnt
  have h16 := descs_size (st.getReg 2) (by decide) hcnt'
  rw [← h16] at hs
  obtain ⟨dbytes, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨descs, dOff, ed, hsz, hbs⟩ := resolve_bytesAt hok hgaps hframe h1.mem hd
  simp only [Option.ite_none_left_eq_some, Bool.not_eq_true', Bool.not_eq_false] at hs
  obtain ⟨hal, hs⟩ := hs
  have hal' := hostAligned_refines hok hgaps hframe h1.mem hsc (readSlice_served hd) hal
  rw [h16] at hsz hbs
  obtain ⟨tot, ht, hs⟩ := Option.bind_eq_some_iff.mp hs
  have e0 : dOff + 0 * 16 = dOff := by omega
  rw [← hbs] at ht hs
  obtain ⟨t, et, htt⟩ := sumLens_refines descs dOff (st.getReg 2).toNat 0 0 tot
    (by omega) (by rw [e0]; exact ht)
  subst htt
  simp only [Option.ite_none_right_eq_some, UInt64.toNat_toBitVec] at hs
  obtain ⟨hlt, hs⟩ := hs
  have hmul : (st.getReg 2 * 100).toNat = (st.getReg 2).toNat * 100 := by
    rw [UInt64.toNat_mul]
    show (st.getReg 2).toNat * 100 % 2 ^ 64 = _
    omega
  have ht' : ¬ t > 0xFFFFFFFFFFFFFFFF - st.getReg 2 * 100 := by
    have hsub : (0xFFFFFFFFFFFFFFFF - st.getReg 2 * 100 : UInt64).toNat =
        2 ^ 64 - 1 - (st.getReg 2 * 100).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        show (st.getReg 2 * 100).toNat ≤ 18446744073709551615
        omega))
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsub, hmul]
    omega
  obtain ⟨s2, hc2, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st2, e2, h2, -, -⟩ := h1.consume hok (cost := st.getReg 2 * 100 + t) rfl hc2
  simp only [Option.ite_none_right_eq_some] at hs
  obtain ⟨hall, hr⟩ := hs
  have hval := validateSlices_refines hok hgaps hframe h2.mem descs dOff (st.getReg 2).toNat 0
    (by omega) (by rw [e0]; exact hall)
  have hcnt'' : ¬ st.getReg 2 > SvmSyscalls.MAX_LOG_DATA_SLICES := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hcnt
  refine ⟨_, ?_, h2.ret0 (v := 0) rfl hr⟩
  syscall_simp [e1, hcnt'', ed, hal', et, ht', e2, hval]

/-! ## The hash -/

set_option quotPrecheck false in
local notation "sha256FeedSlices" =>
  private_in% Trjitt.SvmSyscalls.handleMainnetSyscall sha256FeedSlices

theorem sha256FeedSlices_succ (tcfg : Sbpf.AgaveConfig) (descs : ByteArray) (dOff k idx : Nat)
    (st : Sbpf.VmState) (sha : SvmSyscalls.Sha256State) :
    sha256FeedSlices tcfg descs dOff (k + 1) idx st sha =
      let p := Sbpf.readU64LE descs (dOff + idx * 16)
      let n := Sbpf.readU64LE descs (dOff + idx * 16 + 8)
      match SvmSyscalls.consumeCu st (if n / 2 ≥ 10 then n / 2 else 10) with
      | none => .error (.outOfCompute, { st with cu := -1 })
      | some st1 =>
        if n == 0 then sha256FeedSlices tcfg descs dOff k (idx + 1) st1 sha
        else match SvmSyscalls.resolveReadSlice tcfg st1.mem p n with
          | none => .error (.accessViolation, st1)
          | some (buf, off) => sha256FeedSlices tcfg descs dOff k (idx + 1) st1
              (SvmSyscalls.sha256UpdateSlice sha buf off n.toNat) := rfl

theorem feedSlices_refines {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg)
    (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (descs : ByteArray) (dOff : Nat) :
    ∀ (k idx : Nat) (s s2 : SbpfWordSem.St) (st : Sbpf.VmState) (sha : SvmSyscalls.Sha256State)
      (done : ByteArray) (msg : SbpfWordSem.ByteList),
      dOff + (idx + k) * 16 ≤ descs.size → StRel cfg ro s st → Streamed sha done →
      SbpfWordSem.feedSlices cfg ro
        (SbpfWordSem.sliceDescs (bytesAt descs (dOff + idx * 16) (k * 16)) k) s (byteList done) =
          some (s2, msg) →
      ∃ st2 sha2 all, sha256FeedSlices tcfg descs dOff k idx st sha = .ok (st2, sha2) ∧
        StRel cfg ro s2 st2 ∧ Streamed sha2 all ∧ byteList all = msg := by
  intro k
  induction k with
  | zero =>
    intro idx s s2 st sha done msg _ h hsha hf
    cases hf
    exact ⟨st, sha, done, rfl, h, hsha, rfl⟩
  | succ k ih =>
    intro idx s s2 st sha done msg hsz h hsha hf
    rw [sliceDescs_succ _ _ _ _ hsz, SbpfWordSem.feedSlices] at hf
    rw [sha256FeedSlices_succ]
    generalize Sbpf.readU64LE descs (dOff + idx * 16) = p at hf ⊢
    generalize Sbpf.readU64LE descs (dOff + idx * 16 + 8) = n at hf ⊢
    obtain ⟨s1, hc, hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨st1, e1, h1, -, -⟩ := h.consume hok (cost := if n / 2 ≥ 10 then n / 2 else 10) (by
      by_cases hl : n / 2 ≥ 10
      · have hl' : 10#64 ≤ n.toBitVec / 2#64 := hl
        simp only [hl, hl', ↓reduceIte]
        rfl
      · have hl' : ¬ 10#64 ≤ n.toBitVec / 2#64 := hl
        simp only [hl, hl', ↓reduceIte]
        rfl) hc
    simp only [e1]
    by_cases h0 : n = 0
    · subst h0
      exact ih (idx + 1) s1 s2 st1 sha done msg (by omega) h1 hsha hf
    · have h0' : ¬ n.toBitVec = 0#64 := fun x => h0 (UInt64.toBitVec_inj.mp x)
      simp only [h0', ↓reduceIte] at hf
      obtain ⟨bs, hb, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨buf, off, eb, hfit, hbs⟩ := resolve_bytesAt hok hgaps hframe h1.mem hb
      have h0b : (n == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, eb]
      refine ih (idx + 1) s1 s2 st1 _ (done ++ buf.extract off (off + n.toNat)) msg (by omega) h1
        (hsha.update buf off n.toNat hfit) ?_
      rw [byteList_append, show byteList (buf.extract off (off + n.toNat)) = bs from hbs]
      exact hf

theorem hash_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (hs : SbpfWordSem.sysHash cfg sc ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_SHA256 st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  unfold SbpfWordSem.sysHash at hs
  rw [← r1, ← r2, ← r3] at hs
  simp only [Option.ite_none_left_eq_some, UInt64.toNat_toBitVec] at hs
  obtain ⟨hcnt, hs⟩ := hs
  have hcnt' : (st.getReg 2).toNat ≤ 20000 := Nat.le_of_not_lt hcnt
  have h16 := descs_size (st.getReg 2) (by decide) hcnt'
  rw [← h16] at hs
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e1, h1, -, -⟩ := h.consume hok (cost := 85) rfl hc
  simp only [Option.ite_none_left_eq_some, Bool.not_eq_true', Bool.not_eq_false] at hs
  obtain ⟨hw, hs⟩ := hs
  have hw' := canWriteGuestSlice_refines (n := 32) hok hgaps hframe h1.mem hw
  obtain ⟨dbytes, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨descs, dOff, ed, hsz, hbs⟩ := resolve_bytesAt hok hgaps hframe h1.mem hd
  simp only [Option.ite_none_left_eq_some, Bool.not_eq_false] at hs
  obtain ⟨hal, hs⟩ := hs
  have hal' := hostAligned_refines hok hgaps hframe h1.mem hsc (readSlice_served hd) hal
  rw [h16] at hsz hbs
  obtain ⟨⟨s2, msg⟩, hf, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st2, sha2, all, ef, h2, hsha, hall⟩ := feedSlices_refines hok hgaps hframe descs dOff
    (st.getReg 2).toNat 0 s1 s2 st1 SvmSyscalls.sha256Init ByteArray.empty msg (by omega) h1
    Streamed.init (by
      rw [show dOff + 0 * 16 = dOff by omega, hbs,
        show byteList ByteArray.empty = [] by simp [byteList]]
      exact hf)
  obtain ⟨mem', hm, hr⟩ := Option.bind_eq_some_iff.mp hs
  simp only at hm
  rw [← hall, ← hsc.sha256_builtin, ← sha256_stream hsha] at hm
  obtain ⟨m', em, hm'⟩ := writeGuestSlice_refines hok hgaps hframe h2.mem hm
  have hcnt'' : ¬ st.getReg 2 > SvmSyscalls.MAX_SHA256_SLICES := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hcnt
  refine ⟨_, ?_, (h2.withMem hm').ret0 (v := 0) rfl hr⟩
  syscall_simp [hcnt'', e1, hw', ed, hal', ef, em]

/-! ## Address derivations -/

theorem pdaMarker_eq : byteList SvmSyscalls.pdaMarker = SbpfWordSem.pdaMarker := by
  rw [byteList, byteArray_toList]
  decide +kernel

theorem pdaSeeds_refines {mem : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
    {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    (descs : ByteArray) (dOff : Nat) :
    ∀ (k idx : Nat) (acc : ByteArray) (seeds : SbpfWordSem.ByteList),
      dOff + (idx + k) * 16 ≤ descs.size →
      SbpfWordSem.pdaSeeds cfg mem ro
        (SbpfWordSem.sliceDescs (bytesAt descs (dOff + idx * 16) (k * 16)) k) (byteList acc) =
          some seeds →
      ∃ b, SvmSyscalls.pdaSeedBytes tcfg m descs dOff k idx acc = some b ∧ byteList b = seeds := by
  intro k
  induction k with
  | zero =>
    intro idx acc seeds _ h
    cases h
    exact ⟨acc, rfl, rfl⟩
  | succ k ih =>
    intro idx acc seeds hsz h
    rw [sliceDescs_succ _ _ _ _ hsz, SbpfWordSem.pdaSeeds] at h
    rw [SvmSyscalls.pdaSeedBytes]
    generalize Sbpf.readU64LE descs (dOff + idx * 16) = p at h ⊢
    generalize Sbpf.readU64LE descs (dOff + idx * 16 + 8) = n at h ⊢
    simp only [Option.ite_none_left_eq_some] at h
    obtain ⟨hn, h⟩ := h
    have hn' : ¬ n > 32 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hn
    obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, eb, hbs⟩ := readGuestSlice_refines hok hgaps hframe hrel hb
    simp only [hn', ↓reduceIte, eb]
    exact ih (idx + 1) (acc ++ b) seeds (by omega) (by rw [byteList_append, hbs]; exact h)

theorem pdaInputs_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (maxSeeds : UInt64) (hmax : maxSeeds.toNat ≤ 20000)
    {seeds pid : SbpfWordSem.ByteList}
    (hs : SbpfWordSem.pdaInputs cfg sc ro s maxSeeds.toNat = some (seeds, pid)) :
    ∃ sb pb, SvmSyscalls.pdaInputs c st maxSeeds = some (sb, pb) ∧ byteList sb = seeds ∧
      byteList pb = pid := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  unfold SbpfWordSem.pdaInputs at hs
  rw [← r1, ← r2, ← r3] at hs
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hal, hcnt, hs⟩ := hs
  have hcnt' : (st.getReg 2).toNat ≤ maxSeeds.toNat := Nat.le_of_not_lt hcnt
  have h16 := descs_size (st.getReg 2) hmax hcnt'
  obtain ⟨dbytes, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hd' : SbpfWordSem.readSlice cfg s.mem ro (st.getReg 1).toBitVec
      (st.getReg 2 * 16).toNat = some dbytes := hd
  obtain ⟨descs, dOff, ed, hsz, hbs⟩ := resolve_bytesAt hok hgaps hframe h.mem hd'
  rw [h16] at hsz hbs
  obtain ⟨sd, hsd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨pd, hpd, hs⟩ := Option.map_eq_some_iff.mp hs
  cases hs
  obtain ⟨sb, esb, hsb⟩ := pdaSeeds_refines hok hgaps hframe h.mem descs dOff
    (st.getReg 2).toNat 0 ByteArray.empty seeds (by omega) (by
      rw [show dOff + 0 * 16 = dOff by omega, hbs,
        show byteList ByteArray.empty = [] by simp [byteList]]
      exact hsd)
  obtain ⟨pb, epb, hpb⟩ := readGuestSlice_refines (n := 32) hok hgaps hframe h.mem hpd
  refine ⟨sb, pb, ?_, hsb, hpb⟩
  have hc1 : (st.getReg 2 != 0 &&
      !SvmSyscalls.hostAligned c st.mem (st.getReg 1) (st.getReg 2 * 16) 8) = false := by
    by_cases hz : st.getReg 2 = 0
    · rw [hz]; rfl
    · have hz' : (st.getReg 2).toBitVec ≠ 0#64 := fun x => hz (UInt64.toBitVec_inj.mp x)
      have hal1 : SbpfWordSem.hostAligned cfg sc (st.getReg 1).toBitVec
          (st.getReg 2 * 16).toNat 8 = true := by
        cases hb : SbpfWordSem.hostAligned cfg sc (st.getReg 1).toBitVec
          (st.getReg 2 * 16).toNat 8
        · refine absurd ⟨hz', ?_⟩ hal
          show (!SbpfWordSem.hostAligned cfg sc (st.getReg 1).toBitVec
            (st.getReg 2 * 16).toNat 8) = true
          rw [hb]; rfl
        · rfl
      rw [hostAligned_refines hok hgaps hframe h.mem hsc (readSlice_served hd') hal1]
      simp
  have hc2 : ¬ st.getReg 2 > maxSeeds := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; exact hcnt
  simp only [SvmSyscalls.pdaInputs, hc1, Bool.false_eq_true, ↓reduceIte, SvmSyscalls.pdaRead, hc2,
    ed, esb, epb, Option.map_some]

theorem byteList_singleton (b : UInt8) : byteList ⟨#[b]⟩ = [b.toBitVec] := by
  rw [byteList, byteArray_toList]
  rfl

/-- The bump searches agree candidate by candidate. -/
theorem pdaFind_refines (hsc : SysCfgRel sc c) (seeds pid : ByteArray) :
    ∀ (n i : Nat), SbpfWordSem.pdaFind sc (byteList seeds) (byteList pid) i n =
      (SvmSyscalls.pdaFind c.crypto seeds pid i n).map fun r => (r.1, byteList r.2) := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    have hm : byteList seeds ++ [BitVec.ofNat 8 (255 - i)] ++ byteList pid ++
        SbpfWordSem.pdaMarker = byteList (SvmSyscalls.pdaBumpMsg seeds pid i) := by
      rw [SvmSyscalls.pdaBumpMsg, byteList_append, byteList_append, byteList_append, pdaMarker_eq,
        byteList_singleton]
      rfl
    rw [SbpfWordSem.pdaFind, SvmSyscalls.pdaFind, hm, ← hsc.sha256_crypto]
    simp only [← hsc.onCurve]
    cases c.crypto.onCurve (c.crypto.sha256 (SvmSyscalls.pdaBumpMsg seeds pid i))
    · rfl
    · exact ih (i + 1)

/-- A result without bytes written. -/
theorem sysvarWrite_empty (st1 : Sbpf.VmState) (dst r0 : UInt64) :
    SvmSyscalls.sysvarWrite c st1 dst ByteArray.empty r0 = .cont (st1.setReg 0 r0) := rfl

theorem createPda_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (hs : SbpfWordSem.sysCreatePda cfg sc ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_CREATE_PROGRAM_ADDRESS
      st = .cont st' ∧ StRel cfg ro s' st' := by
  have r4 : (st.getReg 4).toBitVec = s.regs 4 := h.reg_bv (r := 4) (by decide)
  obtain ⟨⟨seeds, pid⟩, hi, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨sb, pb, ei, rfl, rfl⟩ := pdaInputs_refines hok hgaps hframe hsc h 16 (by decide) hi
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e1, h1, -, -⟩ := h.consume hok (cost := SvmSyscalls.pdaUnits) rfl hc
  have hm : byteList sb ++ byteList pb ++ SbpfWordSem.pdaMarker =
      byteList (sb ++ pb ++ SvmSyscalls.pdaMarker) := by
    rw [byteList_append, byteList_append, pdaMarker_eq]
  simp only [hm, ← hsc.sha256_crypto, ← hsc.onCurve] at hs
  cases hcv : c.crypto.onCurve (c.crypto.sha256 (sb ++ pb ++ SvmSyscalls.pdaMarker))
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨mem', hw, hr⟩ := Option.bind_eq_some_iff.mp hs
    rw [← r4] at hw
    obtain ⟨m', em, hm'⟩ := writeGuestSlice_refines hok hgaps hframe h1.mem hw
    refine ⟨_, ?_, (h1.withMem hm').ret0 (v := 0) rfl hr⟩
    syscall_simp [ei, e1, hcv, SvmSyscalls.sysvarWrite, em]
  · simp only [hcv, ↓reduceIte] at hs
    refine ⟨_, ?_, h1.ret0 (v := 1) rfl hs⟩
    syscall_simp [ei, e1, hcv, sysvarWrite_empty]

theorem pdaOutsApart_refines {mem : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
    {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    {out bump : UInt64}
    (h : SbpfWordSem.pdaOutsApart cfg out.toBitVec bump.toBitVec = true) :
    SvmSyscalls.pdaOutsApart tcfg m out bump = true := by
  unfold SbpfWordSem.pdaOutsApart at h
  split at h
  · next o1 o2 h1 h2 =>
    obtain ⟨d1, e1⟩ := ramOffset_refines (n := 32) hok hgaps hframe hrel (by decide) h1
    obtain ⟨d2, e2⟩ := ramOffset_refines (n := 1) hok hgaps hframe hrel (by decide) h2
    simp only [SvmSyscalls.pdaOutsApart, e1, e2]
    exact h
  · cases h

theorem findPda_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (hs : SbpfWordSem.sysFindPda cfg sc ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_TRY_FIND_PROGRAM_ADDRESS
      st = .cont st' ∧ StRel cfg ro s' st' := by
  have r4 : (st.getReg 4).toBitVec = s.regs 4 := h.reg_bv (r := 4) (by decide)
  have r5 : (st.getReg 5).toBitVec = s.regs 5 := h.reg_bv (r := 5) (by decide)
  obtain ⟨⟨seeds, pid⟩, hi, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨sb, pb, ei, rfl, rfl⟩ := pdaInputs_refines hok hgaps hframe hsc h 15 (by decide) hi
  simp only [pdaFind_refines hsc] at hs
  cases hfd : SvmSyscalls.pdaFind c.crypto sb pb 0 255 with
  | none =>
    simp only [hfd, Option.map_none] at hs
    obtain ⟨s1, hc, hr⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨st1, e1, h1, -, -⟩ := h.consume hok (cost := SvmSyscalls.pdaUnits * 256) rfl hc
    refine ⟨_, ?_, h1.ret0 (v := 1) rfl hr⟩
    syscall_simp [ei, hfd, e1, sysvarWrite_empty]
  | some r =>
    obtain ⟨k, d⟩ := r
    simp only [hfd, Option.map_some] at hs
    obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨st1, e1, h1, -, -⟩ := h.consume hok
      (cost := SvmSyscalls.pdaUnits * (k.toUInt64 + 1)) (by
        show (1500#64) * (BitVec.ofNat 64 k + 1#64) = 1500#64 * BitVec.ofNat 64 (k + 1)
        rw [BitVec.ofNat_add]) hc
    rw [← r4, ← r5] at hs
    simp only [Option.ite_none_left_eq_some, Bool.not_eq_true', Bool.not_eq_false] at hs
    obtain ⟨hap, hs⟩ := hs
    have hap' := pdaOutsApart_refines hok hgaps hframe h1.mem hap
    obtain ⟨mem1, hw1, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨m1, em1, hm1⟩ := writeGuestSlice_refines hok hgaps hframe h1.mem hw1
    obtain ⟨mem2, hw2, hr⟩ := Option.bind_eq_some_iff.mp hs
    have hbump : byteList (ByteArray.mk #[(255 - k).toUInt8]) = [BitVec.ofNat 8 (255 - k)] :=
      byteList_singleton _
    rw [← hbump] at hw2
    obtain ⟨m2, em2, hm2⟩ := writeGuestSlice_refines hok hgaps hframe hm1 hw2
    refine ⟨_, ?_, (h1.withMem hm2).ret0 (v := 0) rfl hr⟩
    syscall_simp [ei, hfd, e1, hap', em1, SvmSyscalls.sysvarWrite, em2]

end

end SolanaLift.SbpfZkExec
