-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Refine.PdaKeys
import SolanaLift.Asm.Exec
import SolanaLift.Sha256Stream
import SolanaLift.Consensus.Sha256
import Dsig.Tactics.StdAxioms

/-!
# trjitt's `sol_sha256` is the runtime's, and the handler of `SolanaLift.Asm`'s programs

`asmHandler c` is trjitt's built-in handler under `c` on the four keys a `SolanaLift.Asm.Code` may call
(`SolanaLift.Asm.sysKeys`), `sol_sha256` stopping the program unless its array of slices lies on the stack, the heap or
the read-only image (`hashOnFrame`, by `descsSlot` as for the derivations): there trjitt and the runtime compute the
array's host address alike, and so its alignment check.

* `sha256_keyRel`: `KeyRel` for `sol_sha256` against the runtime's `Svm.Sys.sha256`: the same units (85, then for each
  slice the larger of 10 and half its length), the same slices, the same digest (`Svm.Crypto.Sha256.hash` of their
  concatenation is trjitt's), written at the same place, the same `r0`.
* `keyRel_asm`, `handlerRel_asm`: every key of `asmHandler` is the runtime's.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-- `sys`, except that `sol_sha256` stops the program unless its array of slices lies on the stack, the heap or the
read-only image. -/
def hashOnFrame (cfg : AgaveConfig) (sys : SyscallHandler) : SyscallHandler := fun key t =>
  if key = SYS_SOL_SHA256 ∧ descsSlot cfg t = false then .halt .syscallAbort t else sys key t

theorem hashOnFrame_ne {cfg : AgaveConfig} {sys : SyscallHandler} {key : UInt32} (hk : key ≠ SYS_SOL_SHA256)
    (t : VmState) : hashOnFrame cfg sys key t = sys key t := by
  unfold hashOnFrame
  rw [ite_eq_right (fun h => hk h.1)]

/-- The handler of `SolanaLift.Asm`'s programs: trjitt's built-in under `c` on `SolanaLift.Asm.sysKeys`, `sol_sha256`
with its array of slices on the stack, the heap or the read-only image. -/
def asmHandler (c : SyscallCfg) : SyscallHandler :=
  restrict SolanaLift.Asm.sysKeys (hashOnFrame c.vm (solanaBuiltinSyscallHandler c))

theorem keyRel_hashOnFrame {p : Svm.Program} {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32}
    {cfg : AgaveConfig} {sys : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx}
    (hk : key ≠ SYS_SOL_SHA256) (hr : KeyRel p E key sys h) : KeyRel p E key (hashOnFrame cfg sys) h := by
  intro j s env hs hP
  rw [hashOnFrame_ne hk]
  exact hr j s env hs hP


/-! ## trjitt's loop over the slices -/

set_option quotPrecheck false
local notation "sha256FeedSlices" =>
  private_in% Trjitt.SvmSyscalls.handleMainnetSyscall sha256FeedSlices

theorem sha256FeedSlices_succ (cfg : AgaveConfig) (descs : ByteArray) (dOff k idx : Nat) (st : VmState)
    (sha : Sha256State) :
    sha256FeedSlices cfg descs dOff (k + 1) idx st sha =
      let sptr := readU64LE descs (dOff + idx * 16)
      let slen := readU64LE descs (dOff + idx * 16 + 8)
      let scost : UInt64 := if slen / 2 ≥ 10 then slen / 2 else 10
      match consumeCu st scost with
      | none => .error (ExitCode.outOfCompute, { st with cu := -1 })
      | some stNext =>
        if slen == 0 then sha256FeedSlices cfg descs dOff k (idx + 1) stNext sha
        else
          match resolveReadSlice cfg stNext.mem sptr slen with
          | none => .error (ExitCode.accessViolation, stNext)
          | some (sbuf, soff) =>
            sha256FeedSlices cfg descs dOff k (idx + 1) stNext (sha256UpdateSlice sha sbuf soff slen.toNat) := rfl

theorem sha256FeedSlices_zero (cfg : AgaveConfig) (descs : ByteArray) (dOff idx : Nat) (st : VmState)
    (sha : Sha256State) : sha256FeedSlices cfg descs dOff 0 idx st sha = .ok (st, sha) := rfl

/-- The units of a slice of `len` bytes. -/
theorem hashCost_toNat (x : UInt64) : (if x / 2 ≥ 10 then x / 2 else 10 : UInt64).toNat = max 10 (x.toNat / 2) := by
  split
  · rename_i h
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div] at h
    rw [UInt64.toNat_div]; simp at h ⊢; omega
  · rename_i h
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div] at h
    simp at h ⊢; omega

/-! ## The runtime's `sol_sha256` -/

theorem key_sha256 (f : Svm.FeatureSet) : Svm.syscallByKey f false SYS_SOL_SHA256 = some "sol_sha256" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

namespace Sys
open Svm Svm.Sys

theorem satMul_one (x : Nat) (h : x ≤ Bytes.u64Max) : satMul hashByteCost x = x := by
  unfold satMul hashByteCost; omega

theorem withCu_zero (st : SysState) : withCu st 0 = st := by
  simp [withCu]

/-- **The runtime's loop over the slices**, beside trjitt's: where trjitt's loop takes the slices into its stream with
units enough, the runtime's reads the same bytes and charges the same units. -/
theorem hashLoop {c : SyscallCfg} {p : Svm.Program} (hcr : CfgRel c.vm p) {j : GuestMem} {D : ByteArray}
    {dOff : Nat} : ∀ k idx (t t' : Sbpf.VmState) (sha sha' : Sha256State) (M : ByteArray),
    t.mem = j → sha256FeedSlices c.vm D dOff k idx t sha = .ok (t', sha') → Streamed sha M →
    ∀ (st : SysState) (acc : ByteArray), MemRel p.memCfg j st.vm.mem → st.memCfg = p.memCfg →
      t.cu.toInt = st.vm.cu →
      ∃ (B : ByteArray) (N : Nat), Streamed sha' (M ++ B) ∧ t' = { t with cu := t'.cu } ∧ t'.cu.toInt = t.cu.toInt - N ∧
        0 ≤ t'.cu.toInt ∧
        Ret (forIn ((List.range' idx k).map (descAt D dOff)) acc (fun d (r : ByteArray) => do
              let l ← Svm.Sys.sliceLd d.vaddr 1 d.len
              Svm.Sys.charge (max memOpBaseCost (satMul hashByteCost (d.len / 2)))
              let x ← Svm.Sys.readSlice l d.len
              Pure.pure (ForInStep.yield (r ++ x))))
          st (acc ++ B) (withCu st N) := by
  intro k
  induction k with
  | zero =>
    intro idx t t' sha sha' M _ hf hS st acc _ _ hcu
    rw [sha256FeedSlices_zero] at hf
    cases hf
    refine ⟨ByteArray.empty, 0, by rw [ByteArray.append_empty]; exact hS, rfl, by simp, by rw [hcu]; omega, ?_⟩
    rw [ByteArray.append_empty, withCu_zero]
    exact Ret.pure _ _
  | succ k ih =>
    intro idx t t' sha sha' M hj hf hS st acc hm hcfg hcu
    rw [sha256FeedSlices_succ] at hf
    simp only at hf
    generalize hl : Sbpf.readU64LE D (dOff + idx * 16 + 8) = len at hf
    generalize hp : Sbpf.readU64LE D (dOff + idx * 16) = ptr at hf
    have hd : descAt D dOff idx = { vaddr := ptr.toNat, len := len.toNat } := by
      simp only [descAt, hl, hp]
    cases h1 : consumeCu t (if len / 2 ≥ 10 then len / 2 else 10) with
    | none => rw [h1] at hf; cases hf
    | some t1 =>
    rw [h1] at hf
    dsimp only at hf
    obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
    rw [hashCost_toNat] at e3
    have hlen := len.toNat_lt
    have hcost : max memOpBaseCost (satMul hashByteCost (len.toNat / 2)) = max 10 (len.toNat / 2) := by
      rw [satMul_one _ (by unfold Bytes.u64Max; omega)]; rfl
    have hc : max memOpBaseCost (satMul hashByteCost (len.toNat / 2)) ≤ st.vm.cu := by rw [hcost]; omega
    have hj1 : t1.mem = j := by rw [e1]; exact hj
    have hcu1 : t1.cu.toInt = (withCu st (max 10 (len.toNat / 2))).vm.cu := by
      show t1.cu.toInt = ((st.vm.cu - max 10 (len.toNat / 2) : Nat) : Int); omega
    rw [List.range'_succ, List.map_cons, List.forIn_cons, hd]
    by_cases hz : len = 0
    · rw [ite_eq_left (by simp [hz])] at hf
      obtain ⟨B, N, hS', e1', e3', hn', hr⟩ := ih (idx + 1) t1 t' sha sha' M hj1 hf hS
        (withCu st (max 10 (len.toNat / 2))) acc hm hcfg hcu1
      refine ⟨B, max 10 (len.toNat / 2) + N, hS', by rw [e1', e1], by rw [e3', e3]; push_cast; omega, hn', ?_⟩
      have hz' : len.toNat = 0 := by simp [hz]
      rw [hz'] at hcost hc ⊢
      refine Ret.bind (Ret.bind (Ret.sliceLd_zero _) (Ret.bind (Ret.charge hc) (Ret.bind (Ret.readSlice_none _ _)
        (Ret.pure _ _)))) ?_
      rw [hcost, ← withCu_add, ByteArray.append_empty]
      rw [hz'] at hr
      exact hr
    · rw [ite_eq_right (by simpa using hz)] at hf
      cases h2 : resolveReadSlice c.vm t1.mem ptr len with
      | none => rw [h2] at hf; cases hf
      | some x =>
      obtain ⟨sbuf, soff⟩ := x
      rw [h2] at hf
      dsimp only at hf
      rw [hj1] at h2
      obtain ⟨l, ht, hu, hfit, hsm, hbytes⟩ := read_slice hcr.gaps hcr.frame hm hz h2
      have hbuf := Decompile.Contract.resolve_fit hz h2
      have hS1 := hS.update sbuf soff len.toNat hbuf
      obtain ⟨B, N, hS', e1', e3', hn', hr⟩ := ih (idx + 1) t1 t' _ sha' _ hj1 hf hS1
        (withCu st (max 10 (len.toNat / 2))) (acc ++ sbuf.extract soff (soff + len.toNat)) hm hcfg hcu1
      refine ⟨sbuf.extract soff (soff + len.toNat) ++ B, max 10 (len.toNat / 2) + N,
        by rw [← ByteArray.append_assoc]; exact hS', by rw [e1', e1], by rw [e3', e3]; push_cast; omega, hn', ?_⟩
      have hext : ((withCu st (max memOpBaseCost (satMul hashByteCost (len.toNat / 2)))).vm.mem.bytes l.region).extract
          l.off (l.off + len.toNat) = sbuf.extract soff (soff + len.toNat) :=
        show (st.vm.mem.bytes l.region).extract l.off (l.off + len.toNat) = _ from
        ba_ext (by rw [extract_size hfit, extract_size hbuf]) (fun i hi => by
          rw [extract_size hfit] at hi
          rw [extract_get! hfit hi, extract_get! hbuf hi, hbytes i hi])
      refine Ret.bind (Ret.bind (Ret.sliceLd (by show len.toNat ≤ longMax; unfold longMax; omega)
        (by show len.toNat ≠ 0; have := toNat_pos hz; omega)
        (by rw [hcfg, UInt64.ofNat_toNat]; exact ht) hu (fun _ => Nat.mod_one _))
        (Ret.bind (Ret.charge hc) (Ret.bind (Ret.readSlice_some _ _ _) (by rw [hext]; exact Ret.pure _ _))))
        (by
          have hc2 : max memOpBaseCost (satMul hashByteCost (({ vaddr := ptr.toNat, len := len.toNat } : SliceDesc).len / 2))
              = max 10 (len.toNat / 2) := hcost
          rw [← ByteArray.append_assoc, ← withCu_add, hc2]; exact hr)

end Sys


theorem feed_error (cfg : AgaveConfig) (D : ByteArray) (dOff : Nat) : ∀ k idx (t : Sbpf.VmState) (sha : Sha256State)
    (r : ExitCode) (t' : Sbpf.VmState), sha256FeedSlices cfg D dOff k idx t sha = .error (r, t') → r ≠ .ok := by
  intro k
  induction k with
  | zero => intro idx t sha r t' h; rw [sha256FeedSlices_zero] at h; cases h
  | succ k ih =>
    intro idx t sha r t' h
    rw [sha256FeedSlices_succ] at h
    simp only at h
    split at h
    · cases h; decide
    · split at h
      · exact ih _ _ _ _ _ h
      · split at h
        · cases h; decide
        · exact ih _ _ _ _ _ h

theorem sha256_length (m : List UInt8) : (Dsig.Sha256.sha256 m).length = 32 := by
  simp [Dsig.Sha256.sha256, Dsig.Sha256.digestBytes, List.length_flatMap, Consensus.Sha256.beBytes_length]
  rfl

/-- **`sol_sha256`.** Whenever trjitt's handler continues on a hash whose array of slices lies on the stack, the heap or
the read-only image, the runtime's body charges the same units, reads the same slices, writes the same 32 bytes at
`r3` (its SHA-256, `Svm.Crypto.Sha256.hash`, of their concatenation is trjitt's) and sets the same `r0`. Who discharges
the hypotheses: `hcr` the program certificate (`ProgRel.cfgRel`); `hal` the syscall configuration. -/
theorem sha256_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_SHA256 (hashOnFrame c.vm (solanaBuiltinSyscallHandler c))
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  unfold hashOnFrame
  by_cases hslot : descsSlot c.vm j = true
  case neg => rw [ite_eq_left ⟨rfl, by simpa using hslot⟩]; trivial
  rw [ite_eq_right (fun h => by rw [hslot] at h; exact absurd h.2 (by decide))]
  simp (config := { decide := true }) only [solanaBuiltinSyscallHandler, handleMainnetSyscall,
    SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE,
    SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG_PUBKEY, SYS_SOL_LOG_DATA, SYS_SOL_GET_STACK_HEIGHT,
    SYS_SOL_SET_RETURN_DATA, SYS_SOL_GET_RETURN_DATA, SYS_SOL_SHA256, Bool.false_or, Bool.or_false, ite_false,
    ite_true, Bool.false_eq_true]
  by_cases hmax : j.getReg 2 > MAX_SHA256_SLICES
  · rw [ite_eq_left hmax]; trivial
  rw [ite_eq_right hmax]
  cases h1 : consumeCu j 85 with
  | none => trivial
  | some s1 =>
  dsimp only
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  by_cases hcw : canWriteGuestSlice c.vm s1.mem (j.getReg 3) 32 = true
  case neg => rw [ite_eq_left (by simpa using hcw)]; trivial
  rw [ite_eq_right (by simpa using hcw)]
  cases h2 : resolveReadSlice c.vm s1.mem (j.getReg 1) (j.getReg 2 * 16) with
  | none => trivial
  | some x =>
  obtain ⟨D, dOff⟩ := x
  dsimp only
  by_cases ha : hostAligned c s1.mem (j.getReg 1) (j.getReg 2 * 16) 8 = true
  case neg => rw [ite_eq_left (by simpa using ha)]; trivial
  rw [ite_eq_right (by simpa using ha)]
  cases h3 : sha256FeedSlices c.vm D dOff (j.getReg 2).toNat 0 s1 sha256Init with
  | error e =>
    obtain ⟨r, t⟩ := e
    have := feed_error c.vm D dOff _ _ _ _ _ _ h3
    dsimp only
    cases r <;> first | exact absurd rfl this | trivial
  | ok r =>
  obtain ⟨stEnd, shaEnd⟩ := r
  dsimp only
  cases h4 : writeGuestSlice c.vm stEnd.mem (j.getReg 3) (sha256Final shaEnd) with
  | none => trivial
  | some mem' =>
  dsimp only
  -- the runtime's side
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have hcu := hs.cu_toInt
  have hc85 : 85 ≤ s.cu := by simp at e3; omega
  have hcnt : j.getReg 2 ≤ 20000 := UInt64.not_lt.mp hmax
  have hcnt' : (j.getReg 2).toNat ≤ 20000 := UInt64.le_iff_toNat_le.mp hcnt
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st1 := Sys.withCu st0 85
  obtain ⟨B', N, hS, e1', e3', hn', hloop⟩ := Sys.hashLoop hcr (j := j.mem) (D := D) (dOff := dOff) (j.getReg 2).toNat 0
    s1 stEnd sha256Init shaEnd ByteArray.empty hm1 h3 Streamed.init st1 ByteArray.empty hs.mem rfl
    (by show s1.cu.toInt = ((s.cu - 85 : Nat) : Int); simp at e3; omega)
  have hst : stEnd.mem = j.mem := by rw [e1', hm1]
  rw [hst] at h4
  have hB : (sha256Final shaEnd).data.toList = Dsig.Sha256.sha256 (ByteArray.empty ++ B').data.toList := hS.final_eq
  have hH : Svm.Crypto.Sha256.hash (ByteArray.empty ++ B') = sha256Final shaEnd := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [hB]
    exact Consensus.Sha256.hash_eq _
  have hsz : (sha256Final shaEnd).size = 32 := by
    have := congrArg List.length hB
    rw [sha256_length] at this
    simpa using this
  obtain ⟨ld, dst, off', htd, hud, -, -, -, -, hrel⟩ :=
    write_rel hcr.gaps hcr.frame hs.mem (by rw [hsz]; decide) h4
  rw [hsz] at htd
  -- the descriptors
  have hres : resolveReadSlice c.vm j.mem (j.getReg 1) (j.getReg 2 * 16) = some (D, dOff) := by rw [← hm1]; exact h2
  have hal' : j.getReg 2 ≠ 0 → ∃ off, fixedHostOffset c.vm j.mem (j.getReg 1) (j.getReg 2 * 16) = some off ∧
      off % 8 = 0 := fun hz => by
    obtain ⟨off, hf⟩ := descsSlot_spec hslot hz
    refine ⟨off, hf, ?_⟩
    have ha' := ha
    rw [hm1] at ha'
    unfold hostAligned at ha'
    simp only [hal, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at ha'
    rw [hostOffset_of_fixed hf] at ha'
    rcases ha' with h0 | h0
    · exact absurd h0 (by
        intro h16
        apply hz
        have := congrArg UInt64.toNat h16
        rw [UInt64.toNat_mul] at this
        apply UInt64.toNat_inj.mp
        simp at this ⊢
        omega)
    · exact h0
  have hdescs := Sys.Ret.readSliceDescs_frame (st := st1) hcr hs.mem rfl hcnt hres hal' none (fun _ _ h => by cases h)
  have hrun : Sys.Ret (Svm.Sys.sha256 (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat
      (s.getReg 5).toNat) st0 ()
      (Sys.withR0 (Sys.withMem (Sys.withCu st1 N) (s.mem.setBytes ld.region
        ((sha256Final shaEnd).copySlice 0 (s.mem.bytes ld.region) ld.off (sha256Final shaEnd).size))) 0) := by
    rw [r1, r2, r3]
    unfold Svm.Sys.sha256 Svm.Sys.hashSyscall
    refine Sys.Ret.ite_neg (by unfold Svm.Sys.hashMaxSlices; omega) ?_
    refine Sys.Ret.bind (Sys.Ret.charge hc85) ?_
    refine Sys.Ret.bind (Sys.Ret.translateMut_slice (by unfold Svm.Sys.longMax; omega) (by decide)
      (by show s.mem.translate p.memCfg _ 32 true = some ld; rw [UInt64.ofNat_toNat]; exact htd) hud) ?_
    dsimp only
    refine Sys.Ret.bind hdescs ?_
    rw [← Array.forIn_toList, Array.toList_map, Array.toList_range, List.range_eq_range']
    refine Sys.Ret.bind hloop ?_
    rw [hH]
    exact Sys.Ret.bind (Sys.Ret.writeBytes _ _ _) (Sys.Ret.setR0 _ _)
  refine ⟨_, _, handler_exit (key_sha256 f) rfl hrun, rfl, ?_, setBytes_resize _ _ _⟩
  show StateRel p _ ⟨_, min (s.cu - 85 - N) s.cu⟩
  have hN : 85 + N ≤ s.cu := by
    have := e3'; simp at e3; omega
  rw [Nat.min_eq_left (by omega), Nat.sub_sub, e1', e1]
  exact rel_resultR hs (by rw [e3']; simp at e3; push_cast; omega) hN hrel 0

/-! ## The handler of `SolanaLift.Asm`'s programs is the runtime's -/

/-- Every key of `asmHandler` is the runtime's. Who discharges the hypotheses: `hcr` the program certificate
(`ProgRel.cfgRel`), `hal` the syscall configuration (`rfl` for `SyscallCfg.ofProgram`). -/
theorem keyRel_asm {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (f : Svm.FeatureSet) (invoke : Svm.Invoker) (key : UInt32) :
    KeyRel p Eq key (asmHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  refine keyRel_restrict (fun k hk => ?_) key
  simp only [SolanaLift.Asm.sysKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact sha256_keyRel hcr hal f invoke
  · exact keyRel_hashOnFrame (by decide) (memcpy_keyRel hcr f invoke)
  · exact keyRel_hashOnFrame (by decide) (memset_keyRel hcr f invoke)
  · exact keyRel_hashOnFrame (by decide) (logComputeUnits_keyRel f invoke)

/-- **The handlers agree** (`HandlerRel`) on the four keys, for every context, which the runtime's handler leaves as it
was. -/
theorem handlerRel_asm {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (f : Svm.FeatureSet) (invoke : Svm.Invoker) (ctx : Svm.InvokeCtx) :
    HandlerRel p (· = ctx) (asmHandler c) (Svm.syscallHandler f p.memCfg invoke) :=
  handlerRel_of_keyRel (keyRel_asm hcr hal f invoke) (fun _ _ ha hb => hb ▸ ha)

#assert_std_axioms sha256_keyRel keyRel_asm handlerRel_asm

end SolanaLift.Refine
