import SolanaLift.Refine.SysvarKeys
import SolanaLift.SvmCrypto

/-!
# trjitt's program-address derivations are the runtime's

`sol_create_program_address` and `sol_try_find_program_address` (trjitt `handlePdaSyscall`,
Svm `Sys.createProgramAddress`, `Sys.tryFindProgramAddress`), key by key, when trjitt's syscall
configuration computes the hash and the curve decision as the runtime does (`svmCrypto`).

* `Sys.Ret.readSliceDescs_frame`, `Sys.Ret.readDescBytes_of`, `Sys.Ret.seedsLoop`,
  `Sys.Ret.translatePdaInputs_of`: the runtime's `translatePdaInputs` (the descriptor array's
  codec, its loop over the descriptors, the program id) returns the seeds trjitt's `pdaRead`
  concatenates and the same program id, for descriptors on the stack, the heap or the read-only
  image at a host offset that is a multiple of 8 (`descsOnFrame`, the placements the symbolic
  executor's rule makes; `fixed_translate`: the runtime translates them at that host address).
* `sha256_size`: the runtime's SHA-256 returns 32 bytes. `translate_setBytes`: rewriting a
  region's bytes at their size translates every address as before.
* `descsOnFrame`: a derivation stops unless its seed descriptors lie on the stack, the heap or the
  read-only image, the placements the symbolic executor's rule makes; `sysOk_descsOnFrame` keeps the
  executor's assumption.
* `create_keyRel`: `KeyRel` for `sol_create_program_address`.
* For the search: `Sys.Ret.translateMut_bumpOut` (its two destinations), `Sys.Ret.findLoop_none`,
  `Sys.Ret.findLoop_some` (the runtime's loop over 255 candidates with its early return),
  `pdaFind_some`, `pdaFind_none` (trjitt's search), `derive_some` (the runtime's candidate as
  trjitt's), `write_fit`; `rel_withR0`, `rel_withR0Mem` (the final states); `find_keyRel`: `KeyRel`
  for `sol_try_find_program_address`, in both outcomes (a candidate taken, or none).
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-! ## Pieces of the runtime's side -/

/-- A seed descriptor the runtime decodes: the two little-endian words at `pos`. -/
theorem sliceDesc_readAt (raw : ByteArray) (pos : Nat) (h : pos + 16 ≤ raw.size) :
    Svm.Sys.SliceDesc.codec.readAt 16 raw pos =
      { vaddr := Svm.loadLE raw pos 8, len := Svm.loadLE raw (pos + 8) 8 } := by
  have h1 : Svm.Bincode.Rd.uint { b := raw, pos := pos } 8 =
      some (Svm.loadLE raw pos 8, { b := raw, pos := pos + 8 }) := by
    unfold Svm.Bincode.Rd.uint; rw [ite_eq_right (by simp; omega)]
  have h2 : Svm.Bincode.Rd.uint { b := raw, pos := pos + 8 } 8 =
      some (Svm.loadLE raw (pos + 8) 8, { b := raw, pos := pos + 8 + 8 }) := by
    unfold Svm.Bincode.Rd.uint; rw [ite_eq_right (by simp; omega)]
  unfold Svm.Bincode.Codec.readAt
  simp only [ite_eq_left h, Svm.Sys.SliceDesc.codec, Svm.Bincode.Codec.record, Svm.Bincode.Codec.field,
    Svm.Bincode.Codec.u64, Svm.Bincode.Codec.uint, bind, Svm.Bincode.Codec.Fields.bind, pure,
    Svm.Bincode.Codec.Fields.pure, StateT.bind, StateT.pure, h1, h2, Option.bind_some]

/-- Rewriting a region's bytes at their size translates every address as before. -/
theorem translate_setBytes (cfg : Svm.MemCfg) (m : Svm.Memory) (r : Svm.RegionId) (b : ByteArray)
    (h : b.size = (m.bytes r).size) (v : UInt64) (sz : Nat) (w : Bool) :
    (m.setBytes r b).translate cfg v sz w = m.translate cfg v sz w := by
  cases r with
  | unmapped => rfl
  | rodata => rfl
  | stack =>
    cases m
    simp only [Svm.Memory.bytes] at h
    simp only [Svm.Memory.setBytes, Svm.Memory.translate, Svm.Memory.inputIdx, h]
    rfl
  | heap =>
    cases m
    simp only [Svm.Memory.bytes] at h
    simp only [Svm.Memory.setBytes, Svm.Memory.translate, Svm.Memory.inputIdx, h]
    rfl
  | input i =>
    have hmap : ∀ {β : Type} (g : Svm.InputRegion → β),
        (∀ x : Svm.InputRegion, g { x with data := b } = g x) →
        (m.input.modify i fun x => { x with data := b }).map g = m.input.map g := by
      intro β g hg
      apply Array.ext (by simp)
      intro k h1 h2
      simp only [Array.getElem_map, Array.getElem_modify]
      split <;> simp [hg]
    have hidx : ∀ off, (m.setBytes (.input i) b).inputIdx off = m.inputIdx off := by
      intro off
      have e := hmap (fun r => decide (off < r.vaddrOffset + r.addressSpaceReserved)) (fun _ => rfl)
      have e2 := congrArg (fun xs => xs.findIdx? id) e
      simp only [Array.findIdx?_map] at e2
      simp only [Svm.Memory.setBytes, Svm.Memory.inputIdx, Array.size_modify]
      exact congrArg (fun o => Option.getD o (m.input.size - 1)) e2
    have hget : ∀ k, (m.setBytes (.input i) b).input[k]? =
        if i = k then (m.input[k]?).map (fun x => { x with data := b }) else m.input[k]? := by
      intro k
      simp only [Svm.Memory.setBytes, Array.getElem?_modify]
    unfold Svm.Memory.translate
    simp only [hidx, hget]
    generalize m.inputIdx (v &&& 4294967295).toNat = idx
    by_cases hik : i = idx
    · subst hik
      cases hx : m.input[i]? with
      | none => simp [Svm.Memory.setBytes]
      | some x =>
        simp only [Svm.Memory.bytes, hx, Option.map_some, Option.getD_some] at h
        simp [h, Svm.Memory.setBytes]
    · simp [hik, Svm.Memory.setBytes]

private theorem foldl_size8 {α : Type} (l : List α) (st : Array UInt32) (f : Array UInt32 → α → Array UInt32)
    (hf : ∀ s a, (f s a).size = 8) (h0 : st.size = 8) : (l.foldl f st).size = 8 := by
  induction l generalizing st with
  | nil => exact h0
  | cons a l ih => exact ih _ (hf _ _)

private theorem foldl_push_size {α : Type} (l : List α) (out : ByteArray) (g : α → UInt8) :
    (l.foldl (fun o a => o.push (g a)) out).size = out.size + l.length := by
  induction l generalizing out with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; simp [ByteArray.size_push]; omega

private theorem foldl_bytes_size (l : List UInt32) (out : ByteArray) (g : UInt32 → Nat → UInt8) :
    (l.foldl (fun b x => (List.range' 0 4).foldl (fun b a => b.push (g x a)) b) out).size =
      out.size + 4 * l.length := by
  induction l generalizing out with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, foldl_push_size]; simp; omega

/-- The runtime's SHA-256 returns 32 bytes. -/
theorem sha256_size (msg : ByteArray) : (Svm.Crypto.Sha256.hash msg).size = 32 := by
  unfold Svm.Crypto.Sha256.hash Svm.Crypto.Sha2.hash
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Array.forIn_pure_yield_eq_foldl, pure_bind, ← Array.foldl_toList]
  have h8 := foldl_size8 (List.range' 0 [:(Svm.Crypto.Sha2.pad (Svm.Crypto.Sha2.Word.bytes UInt32) msg).size / (16 * Svm.Crypto.Sha2.Word.bytes UInt32)].size)
    Svm.Crypto.Sha256.params.h0 (fun b a => Svm.Crypto.Sha2.compress Svm.Crypto.Sha256.params b (Svm.Crypto.Sha2.pad (Svm.Crypto.Sha2.Word.bytes UInt32) msg) (16 * Svm.Crypto.Sha2.Word.bytes UInt32 * a))
    (fun _ _ => rfl) rfl
  generalize List.foldl _ Svm.Crypto.Sha256.params.h0 _ = st at h8
  show (List.foldl _ ByteArray.empty st.toList).size = 32
  have := foldl_bytes_size st.toList ByteArray.empty (fun x a => UInt8.ofNat (Svm.Crypto.Sha2.Word.toNat x >>> (8 * (Svm.Crypto.Sha2.Word.bytes UInt32 - 1 - a))))
  rw [Array.length_toList, h8] at this
  exact this

/-- A slice whose host offset trjitt computes without the input regions' host addresses
(`fixedHostOffset`: on the stack, the heap or the read-only image) is one the runtime translates for
reading, at a host address equal to that offset. -/
theorem fixed_translate {cfgT : AgaveConfig} {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory}
    (hgap : cfgT.enableStackFrameGaps = cfg.stackGaps) (hfs : cfgT.stackFrameSize = 4096)
    (hm : MemRel cfg j s) {a len : UInt64} (hz : len ≠ 0) {off : Nat}
    (hf : fixedHostOffset cfgT j a len = some off) :
    ∃ l, s.translate cfg a len.toNat false = some l ∧ s.hostAddr l = off := by
  have hlen := toNat_pos hz
  unfold fixedHostOffset at hf
  cases h1 : j.stack.sliceOffset cfgT a len with
  | some o =>
    rw [h1] at hf; cases hf
    exact ⟨_, (translate_stack_slice hgap hfs hm false hlen h1).1, rfl⟩
  | none =>
    rw [h1] at hf
    cases h2 : j.input.offsetOf a len with
    | some _ => rw [h2] at hf; cases hf
    | none =>
      rw [h2] at hf
      cases h3 : j.heap.offsetOf a len with
      | some o =>
        rw [h3] at hf; cases hf
        obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.heap (R := 3) rfl (by decide) h3 hlen
        rw [Nat.zero_add] at hoff
        exact ⟨_, translate_heap cfg s false hreg hoff (by omega), rfl⟩
      | none =>
        rw [h3] at hf
        cases h4 : j.rodata.offsetOf a len with
        | none => rw [h4] at hf; cases hf
        | some o =>
          rw [h4] at hf
          simp only [Option.map_some, Option.some.injEq] at hf
          subst hf
          obtain ⟨k, hw⟩ := hm.rodata
          obtain ⟨hreg, hoff, hfit⟩ := window_addr hw (R := if cfg.lowerRodata then 0 else 1)
            (by cases cfg.lowerRodata <;> rfl) (by split <;> decide) h4 hlen
          exact ⟨_, translate_rodata cfg s hreg hoff hfit, hoff.symm⟩

/-- The descriptor of seed `i` trjitt reads from the array `D` at `dOff`. -/
def descAt (D : ByteArray) (dOff i : Nat) : Svm.Sys.SliceDesc :=
  { vaddr := (Sbpf.readU64LE D (dOff + i * 16)).toNat, len := (Sbpf.readU64LE D (dOff + i * 16 + 8)).toNat }

namespace Sys
open Svm Svm.Sys

/-- **A descriptor array.** At most 20,000 descriptors (within the runtime's count limit `mc`, if
any) trjitt reads from the stack, the heap or the read-only image at a host offset that is a
multiple of 8 decode, on the runtime's side, to the words trjitt reads. -/
theorem Ret.readSliceDescs_frame {c : SyscallCfg} {p : Svm.Program} (hcr : CfgRel c.vm p)
    {j : GuestMem} {st : SysState} (hm : MemRel p.memCfg j st.vm.mem) (hcfg : st.memCfg = p.memCfg)
    {v n : UInt64} (hn : n ≤ 20000) {D : ByteArray} {dOff : Nat}
    (hres : resolveReadSlice c.vm j v (n * 16) = some (D, dOff))
    (hal : n ≠ 0 → ∃ off, fixedHostOffset c.vm j v (n * 16) = some off ∧ off % 8 = 0)
    (mc : Option (Nat × SyscallErr)) (hmc : ∀ lim e, mc = some (lim, e) → n.toNat ≤ lim) :
    Ret (readSliceDescs v.toNat n.toNat mc) st
      ((Array.range n.toNat).map (descAt D dOff)) st := by
  have hn' : n.toNat ≤ 20000 := UInt64.le_iff_toNat_le.mp hn
  have h16 : (n * 16).toNat = n.toNat * 16 := by
    rw [UInt64.toNat_mul]; show n.toNat * 16 % 2 ^ 64 = _; omega
  have hsat : satMul n.toNat SliceDesc.size = n.toNat * 16 := by
    unfold satMul SliceDesc.size Bytes.u64Max; omega
  unfold readSliceDescs
  rw [hsat]
  by_cases hz : n = 0
  · subst hz
    refine Ret.bind (Ret.sliceLd_zero _) ?_
    rcases mc with _ | ⟨lim, e⟩
    refine Ret.bind (Ret.readSlice_none _ _) ?_
    rotate_left
    refine Ret.ite_neg (by show ¬ (UInt64.toNat 0 > lim); simp) (Ret.bind (Ret.readSlice_none _ _) ?_)
    all_goals
      have e0 : ∀ (f : Nat → SliceDesc), Array.map f (Array.range (UInt64.toNat 0)) = #[] := fun f => by
        rw [show UInt64.toNat 0 = 0 from rfl]; simp
      rw [e0, e0]
      exact Ret.pure (#[] : Array SliceDesc) st
  have hz' : n * 16 ≠ 0 := fun h0 => hz (by
    have := congrArg UInt64.toNat h0; rw [h16] at this
    exact UInt64.toNat_inj.mp (by simp at this ⊢; omega))
  obtain ⟨l, ht, hu, hfit, -, hbytes⟩ := read_slice hcr.gaps hcr.frame hm hz' hres
  obtain ⟨off, hf, h8⟩ := hal hz
  obtain ⟨l', ht', hh⟩ := fixed_translate hcr.gaps hcr.frame hm hz' hf
  rw [ht] at ht'
  cases ht'
  rw [h16] at ht hfit hbytes
  have hpos : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hz
    · exact h
  refine Ret.bind (Ret.sliceLd (by unfold longMax; omega) (by omega)
    (by rw [hcfg, UInt64.ofNat_toNat]; exact ht) hu (fun _ => by rw [hh]; exact h8)) ?_
  rcases mc with _ | ⟨lim, e⟩
  refine Ret.bind (Ret.readSlice_some _ _ _) ?_
  rotate_left
  refine Ret.ite_neg (by have := hmc lim e rfl; omega) (Ret.bind (Ret.readSlice_some _ _ _) ?_)
  all_goals
    show Ret (Pure.pure _) _ _ _
    have hmap : (Array.range n.toNat).map (fun i => SliceDesc.codec.readAt SliceDesc.size
        ((st.vm.mem.bytes l.region).extract l.off (l.off + n.toNat * SliceDesc.size)) (i * SliceDesc.size)) =
        (Array.range n.toNat).map (descAt D dOff) := by
      rw [show SliceDesc.size = 16 from rfl]
      apply Array.ext (by simp)
      intro i h1 h2
      simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at h1 ⊢
      have hraw : ((st.vm.mem.bytes l.region).extract l.off (l.off + n.toNat * 16)).size = n.toNat * 16 :=
        extract_size hfit
      show SliceDesc.codec.readAt 16 _ (i * 16) = _
      rw [sliceDesc_readAt _ _ (by rw [hraw]; omega)]
      simp only [descAt, Svm.Sys.SliceDesc.mk.injEq]
      constructor
      · rw [loadLE8]
        refine congrArg UInt64.toNat (read64_congr fun k hk => ?_)
        rw [extract_get! hfit (by omega), hbytes _ (by omega)]
        congr 1; omega
      · rw [loadLE8]
        refine congrArg UInt64.toNat (read64_congr fun k hk => ?_)
        rw [extract_get! hfit (by omega), hbytes _ (by omega)]
        congr 1; omega
    rw [hmap]
    exact Ret.pure _ _


/-- **A seed.** A slice trjitt reads (`readGuestSlice`) is the runtime's `readDescBytes` of the
descriptor holding its address and length. -/
theorem Ret.readDescBytes_of {c : SyscallCfg} {p : Svm.Program} (hcr : CfgRel c.vm p)
    {j : GuestMem} {st : SysState} (hm : MemRel p.memCfg j st.vm.mem) (hcfg : st.memCfg = p.memCfg)
    {a len : UInt64} {b : ByteArray} (hr : readGuestSlice c.vm j a len = some b) :
    Ret (readDescBytes { vaddr := a.toNat, len := len.toNat }) st b st := by
  unfold readDescBytes
  unfold readGuestSlice at hr
  by_cases hz : len = 0
  · subst hz
    simp only [resolveReadSlice, beq_self_eq_true, ite_true, Option.some.injEq] at hr
    subst hr
    exact Ret.bind (Ret.sliceLd_zero _) (Ret.readSlice_none _ _)
  cases hres : resolveReadSlice c.vm j a len with
  | none => rw [hres] at hr; cases hr
  | some x =>
  obtain ⟨buf, off⟩ := x
  rw [hres] at hr
  simp only [show (len == 0) = false by simpa using hz, Bool.false_eq_true, ite_false,
    Option.some.injEq] at hr
  subst hr
  obtain ⟨l, ht, hu, hfit, hsm, hbytes⟩ := read_slice hcr.gaps hcr.frame hm hz hres
  have hbuf := Decompile.Contract.resolve_fit hz hres
  refine Ret.bind (Ret.sliceLd (by show len.toNat ≤ longMax; unfold longMax; omega)
    (by show len.toNat ≠ 0; have := toNat_pos hz; omega)
    (by rw [hcfg, UInt64.ofNat_toNat]; exact ht) hu (fun _ => Nat.mod_one _)) ?_
  have e : (st.vm.mem.bytes l.region).extract l.off (l.off + len.toNat) = buf.extract off (off + len.toNat) :=
    ba_ext (by rw [extract_size hfit, extract_size hbuf]) (fun i hi => by
      rw [extract_size hfit] at hi
      rw [extract_get! hfit hi, extract_get! hbuf hi, hbytes i hi])
  have := Ret.readSlice_some l len.toNat st
  rw [e] at this
  exact this

/-- The bytes of seed `i` trjitt reads through the descriptors `D` at `dOff`. -/
def seedAt (c : SyscallCfg) (j : GuestMem) (D : ByteArray) (dOff i : Nat) : ByteArray :=
  (readGuestSlice c.vm j (Sbpf.readU64LE D (dOff + i * 16)) (Sbpf.readU64LE D (dOff + i * 16 + 8))).getD
    ByteArray.empty

/-- **The seeds loop.** Over the descriptors `idx .. idx + k` trjitt reads, a loop body that pushes
each seed's bytes (`hF`) appends trjitt's seeds to `acc`, whose concatenation continues `acc`'s
into trjitt's. -/
theorem Ret.seedsLoop {c : SyscallCfg} {j : GuestMem} {st : SysState} {D : ByteArray} {dOff : Nat}
    {F : SliceDesc → Array ByteArray → SysM (ForInStep (Array ByteArray))}
    (hF : ∀ i acc b, readGuestSlice c.vm j (Sbpf.readU64LE D (dOff + i * 16))
        (Sbpf.readU64LE D (dOff + i * 16 + 8)) = some b → Sbpf.readU64LE D (dOff + i * 16 + 8) ≤ 32 →
        Ret (F (descAt D dOff i) acc) st (.yield (acc.push b)) st) :
    ∀ k idx (acc : Array ByteArray) (accB SB : ByteArray),
      pdaSeedBytes c.vm j D dOff k idx accB = some SB → acc.foldl (· ++ ·) ByteArray.empty = accB →
      let out := acc ++ ((List.range' idx k).map (seedAt c j D dOff)).toArray
      out.foldl (· ++ ·) ByteArray.empty = SB ∧ out.size = acc.size + k ∧
        Ret (forIn ((List.range' idx k).map (descAt D dOff)) acc F) st out st := by
  intro k
  induction k with
  | zero =>
    intro idx acc accB SB h hacc
    simp only [pdaSeedBytes, Option.some.injEq] at h
    subst h
    show (acc ++ #[]).foldl _ _ = _ ∧ (acc ++ #[]).size = acc.size + 0 ∧ Ret (forIn [] acc F) st (acc ++ #[]) st
    rw [Array.append_empty]
    exact ⟨hacc, rfl, Ret.pure _ _⟩
  | succ k ih =>
    intro idx acc accB SB h hacc
    unfold pdaSeedBytes at h
    dsimp only at h
    split at h
    · cases h
    rename_i hle
    cases hb : readGuestSlice c.vm j (Sbpf.readU64LE D (dOff + idx * 16))
        (Sbpf.readU64LE D (dOff + idx * 16 + 8)) with
    | none => rw [hb] at h; cases h
    | some b =>
    rw [hb] at h
    have hsa : seedAt c j D dOff idx = b := by unfold seedAt; rw [hb]; rfl
    obtain ⟨h1, h2, h3⟩ := ih (idx + 1) (acc.push b) (accB ++ b) SB h
      (by rw [Array.foldl_push, hacc])
    have e : acc ++ ((List.range' idx (k + 1)).map (seedAt c j D dOff)).toArray =
        acc.push b ++ ((List.range' (idx + 1) k).map (seedAt c j D dOff)).toArray := by
      rw [List.range'_succ, List.map_cons, hsa]
      simp
    dsimp only
    rw [e]
    refine ⟨h1, by rw [h2, Array.size_push]; omega, ?_⟩
    rw [List.range'_succ, List.map_cons, List.forIn_cons]
    exact Ret.bind (hF idx acc b hb (UInt64.not_lt.mp hle)) h3

/-- The body of `translatePdaInputs`' loop over the seed descriptors. -/
def seedStep (d : SliceDesc) (seeds : Array ByteArray) : SysM (ForInStep (Array ByteArray)) :=
  if d.len > pdaSeedMemMax then
    (fail SyscallErr.syscall : SysM Unit) >>= fun _ =>
      readDescBytes d >>= fun b => Pure.pure (ForInStep.yield (seeds.push b))
  else readDescBytes d >>= fun b => Pure.pure (ForInStep.yield (seeds.push b))

/-- **A derivation's inputs.** When trjitt reads seeds and a program id (`pdaRead`, at most 16
descriptors, placed as `DescsOk` says), the runtime's `translatePdaInputs` returns as many
seeds, concatenating to trjitt's, and the same id. -/
theorem Ret.translatePdaInputs_of {c : SyscallCfg} {p : Svm.Program} (hcr : CfgRel c.vm p)
    {j : Sbpf.VmState} {st : SysState} (hm : MemRel p.memCfg j.mem st.vm.mem) (hcfg : st.memCfg = p.memCfg)
    {maxS : UInt64} (hmax : maxS ≤ 16) {SB PB : ByteArray} (hrd : pdaRead c.vm j maxS = some (SB, PB))
    (hal : Decompile.Sym.DescsOk c.vm j) :
    ∃ seeds : Array ByteArray, seeds.foldl (· ++ ·) ByteArray.empty = SB ∧
      seeds.size = (j.getReg 2).toNat ∧ (j.getReg 2) ≤ maxS ∧
      Ret (translatePdaInputs (j.getReg 1).toNat (j.getReg 2).toNat (j.getReg 3).toNat) st (seeds, PB) st := by
  unfold pdaRead at hrd
  split at hrd
  · cases hrd
  rename_i hle
  have hle' : j.getReg 2 ≤ maxS := UInt64.not_lt.mp hle
  cases hres : resolveReadSlice c.vm j.mem (j.getReg 1) (j.getReg 2 * 16) with
  | none => rw [hres] at hrd; cases hrd
  | some x =>
  obtain ⟨D, dOff⟩ := x
  rw [hres] at hrd
  dsimp only at hrd
  cases hsb : pdaSeedBytes c.vm j.mem D dOff (j.getReg 2).toNat 0 ByteArray.empty with
  | none => rw [hsb] at hrd; cases hrd
  | some SB' =>
  rw [hsb] at hrd
  cases hpb : readGuestSlice c.vm j.mem (j.getReg 3) 32 with
  | none => rw [hpb] at hrd; cases hrd
  | some PB' =>
  rw [hpb] at hrd
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrd
  obtain ⟨rfl, rfl⟩ := hrd
  have hF : ∀ i (acc : Array ByteArray) b, readGuestSlice c.vm j.mem (Sbpf.readU64LE D (dOff + i * 16))
      (Sbpf.readU64LE D (dOff + i * 16 + 8)) = some b → Sbpf.readU64LE D (dOff + i * 16 + 8) ≤ 32 →
      Ret (seedStep (descAt D dOff i) acc) st (.yield (acc.push b)) st := by
    intro i acc b hb h32
    have h32' : (Sbpf.readU64LE D (dOff + i * 16 + 8)).toNat ≤ 32 := UInt64.le_iff_toNat_le.mp h32
    unfold seedStep
    refine Ret.ite_neg (by unfold descAt pdaSeedMemMax; simp only; omega) ?_
    exact Ret.bind (Ret.readDescBytes_of hcr hm hcfg hb) (Ret.pure _ _)
  obtain ⟨h1, h2, h3⟩ := Ret.seedsLoop (F := seedStep) hF (j.getReg 2).toNat 0 #[] ByteArray.empty SB' hsb rfl
  refine ⟨_, h1, by rw [h2]; simp, hle', ?_⟩
  unfold translatePdaInputs
  refine Ret.bind (Ret.readSliceDescs_frame hcr hm hcfg
    (UInt64.le_trans (UInt64.le_trans hle' hmax) (by decide)) hres hal _
    (fun lim e h => by cases h; exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans hle' hmax))) ?_
  dsimp only
  rw [← Array.forIn_toList, Array.toList_map, Array.toList_range, List.range_eq_range']
  refine Ret.bind h3 ?_
  unfold readGuestSlice at hpb
  cases hr32 : resolveReadSlice c.vm j.mem (j.getReg 3) 32 with
  | none => rw [hr32] at hpb; cases hpb
  | some y =>
  obtain ⟨buf, off⟩ := y
  rw [hr32] at hpb
  simp only [show ((32 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false,
    Option.some.injEq] at hpb
  subst hpb
  obtain ⟨l, ht, hu, hfit, -, hbytes⟩ := read_slice hcr.gaps hcr.frame hm (by decide) hr32
  have hbuf := Decompile.Contract.resolve_fit (by decide) hr32
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32] at ht hfit hbytes hbuf ⊢
  refine Ret.bind (Ret.ld (by unfold longMax; omega) (by rw [hcfg, UInt64.ofNat_toNat]; exact ht) hu
    (fun _ => Nat.mod_one _)) ?_
  have e : (st.vm.mem.bytes l.region).extract l.off (l.off + 32) = buf.extract off (off + 32) :=
    ba_ext (by rw [extract_size hfit, extract_size hbuf]) (fun i hi => by
      rw [extract_size hfit] at hi
      rw [extract_get! hfit hi, extract_get! hbuf hi, hbytes i hi])
  have := Ret.readBytes l 32 st
  rw [e] at this
  exact Ret.bind this (Ret.pure _ _)

end Sys


/-! ## The derivation keys -/

theorem key_create (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_CREATE_PROGRAM_ADDRESS = some "sol_create_program_address" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_find (f : Svm.FeatureSet) :
    Svm.syscallByKey f false SYS_SOL_TRY_FIND_PROGRAM_ADDRESS = some "sol_try_find_program_address" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;>
    cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- Whether a descriptor array (`r1`, `r2` descriptors: a derivation's seeds, `sol_log_data`'s
slices) lies on the stack, the heap or the read-only image, where trjitt knows its host address
(`fixedHostOffset`). -/
def descsSlot (cfg : AgaveConfig) (t : VmState) : Bool :=
  t.getReg 2 == 0 || (fixedHostOffset cfg t.mem (t.getReg 1) (t.getReg 2 * 16)).isSome

/-- `sys`, except that a derivation or `sol_log_data` stops the program unless its descriptor array
lies on the stack, the heap or the read-only image: the placements the symbolic executor's rules
make (`Sym.descArray`), whose host address trjitt and the runtime compute alike (`fixed_translate`).
A descriptor array in an input region is the remaining placement the runtime accepts; its host
address depends on the input regions' host addresses, which `MemRel` does not relate. -/
def descsOnFrame (cfg : AgaveConfig) (sys : SyscallHandler) : SyscallHandler := fun key t =>
  if (key = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ key = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS ∨ key = SYS_SOL_LOG_DATA) ∧
      descsSlot cfg t = false then
    .halt .syscallAbort t
  else sys key t

theorem descsOnFrame_ne {cfg : AgaveConfig} {sys : SyscallHandler} {key : UInt32}
    (h1 : key ≠ SYS_SOL_CREATE_PROGRAM_ADDRESS) (h2 : key ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS)
    (h3 : key ≠ SYS_SOL_LOG_DATA) (t : VmState) :
    descsOnFrame cfg sys key t = sys key t := by
  unfold descsOnFrame
  rw [ite_eq_right (fun h => h.1.elim h1 (fun h' => h'.elim h2 h3))]

/-- A derivation whose descriptors the symbolic executor placed (`DescsOk`) passes `descsOnFrame`. -/
theorem descsOnFrame_of_descs {cfg : AgaveConfig} {sys : SyscallHandler} {key : UInt32} {t : VmState}
    (hd : Decompile.Sym.DescsOk cfg t) : descsOnFrame cfg sys key t = sys key t := by
  have hs : descsSlot cfg t = true := by
    unfold descsSlot
    by_cases hz : t.getReg 2 = 0
    · simp [hz]
    · obtain ⟨off, hf, -⟩ := hd hz
      simp [hf]
  unfold descsOnFrame
  rw [ite_eq_right (fun h => by rw [hs] at h; exact absurd h.2 (by decide))]

/-- `descsOnFrame` keeps the executor's assumption: its rules for the derivations place the seed
descriptors as `DescsOk` says. -/
theorem sysOk_descsOnFrame {ks : List UInt32} {cfg : AgaveConfig} {sv : SysvarTable}
    {height : Nat} {cr : Crypto} {sys : SyscallHandler} (h : Decompile.Sym.SysOkOn ks cfg sv height cr sys) :
    Decompile.Sym.SysOkOn ks cfg sv height cr (descsOnFrame cfg sys) := by
  refine ⟨fun hm t hc' hcost hpre => ?_, fun hm t hc' hcost hpre => ?_,
    fun hm t hc' hcost hpre => ?_, fun hm t hc' hcost hz h1 h2 h4 => ?_,
    fun hm t hc' hcost hpre => ?_,
    fun key id size n cost hty hm t hc' hcost hout hloc b hf hsz => ?_,
    fun hm t hc' hcost hout hdst buf o hres hov b hf => ?_, fun hm t hc' hcost => ?_,
    fun hm t hc' hcost hd seeds pid hr hsz => ?_,
    fun hm t hc' hd seeds pid hr k hh hf hsz hcost ho hb hap => ?_,
    fun hm t hc' hcost hrd => ?_, fun hm t hc' hmax hd D dOff hres hfits hcost hread => ?_⟩
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.memcpy hm t hc' hcost hpre
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.memmove hm t hc' hcost hpre
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.memset hm t hc' hcost hpre
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.memcmp hm t hc' hcost hz h1 h2 h4
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.log hm t hc' hcost hpre
  · rw [descsOnFrame_ne (by rcases hty with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
      (by rcases hty with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide) (by rcases hty with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)]
    exact h.typed key id size n cost hty hm t hc' hcost hout hloc b hf hsz
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.getSysvar hm t hc' hcost hout hdst buf o hres hov b hf
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.stackHeight hm t hc' hcost
  · rw [descsOnFrame_of_descs hd]; exact h.create hm t hc' hcost hd seeds pid hr hsz
  · rw [descsOnFrame_of_descs hd]; exact h.find hm t hc' hd seeds pid hr k hh hf hsz hcost ho hb hap
  · rw [descsOnFrame_ne (by decide) (by decide) (by decide)]; exact h.logPubkey hm t hc' hcost hrd
  · rw [descsOnFrame_of_descs hd]; exact h.logData hm t hc' hmax hd D dOff hres hfits hcost hread

theorem descsSlot_spec {cfg : AgaveConfig} {t : VmState} (h : descsSlot cfg t = true) (hz : t.getReg 2 ≠ 0) :
    ∃ off, fixedHostOffset cfg t.mem (t.getReg 1) (t.getReg 2 * 16) = some off := by
  unfold descsSlot at h
  simp only [Bool.or_eq_true, beq_iff_eq, hz, false_or, Option.isSome_iff_exists] at h
  exact h

/-- A descriptor array on the stack, the heap or the read-only image (`descsSlot`) that passes the
handler's alignment check is placed as `DescsOk` says. -/
theorem descsOk_of_aligned {c : SyscallCfg} (hal : c.checkAligned = true) {t : VmState}
    (hs : descsSlot c.vm t = true)
    (hchk : hostAligned c t.mem (t.getReg 1) (t.getReg 2 * 16) 8 = true) (hle : (t.getReg 2).toNat ≤ 10000) :
    Decompile.Sym.DescsOk c.vm t := by
  intro hz
  obtain ⟨off, hf⟩ := descsSlot_spec hs hz
  refine ⟨off, hf, ?_⟩
  unfold hostAligned at hchk
  simp only [hal, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hchk
  rw [hostOffset_of_fixed hf] at hchk
  rcases hchk with h0 | h0
  · exact absurd h0 (by
      intro h16
      apply hz
      have := congrArg UInt64.toNat h16
      rw [UInt64.toNat_mul] at this
      apply UInt64.toNat_inj.mp
      simp at this ⊢
      omega)
  · exact h0

/-- The descriptors of a derivation trjitt's handler accepts, where trjitt knows their host
address: a host offset that is a multiple of 8. -/
theorem descs_frame {c : SyscallCfg} (hal : c.checkAligned = true) {t : VmState} (hs : descsSlot c.vm t = true)
    {maxS : UInt64} (hmax : maxS ≤ 16) {SB PB : ByteArray} (hin : pdaInputs c t maxS = some (SB, PB)) :
    pdaRead c.vm t maxS = some (SB, PB) ∧ Decompile.Sym.DescsOk c.vm t := by
  unfold pdaInputs at hin
  split at hin
  · cases hin
  rename_i hchk
  have hle : (t.getReg 2).toNat ≤ 16 := by
    have h := hin
    unfold pdaRead at h
    split at h
    · cases h
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans (UInt64.not_lt.mp ‹_›) hmax)
  refine ⟨hin, descsOk_of_aligned hal hs ?_ (by omega)⟩
  by_cases hz : t.getReg 2 = 0
  · simp [hostAligned, hz]
  · have hz' : (t.getReg 2 != 0) = true := by simpa using hz
    simpa [hz'] using hchk


theorem pdaMarker_eq : SvmSyscalls.pdaMarker = Svm.pdaMarker := rfl

/-- The runtime's derivation, for `k ≤ 16` seeds concatenating to `SB`, without a bump. -/
theorem derive_none {seeds : Array ByteArray} {SB PB : ByteArray} (hk : seeds.size ≤ 16)
    (hSB : seeds.foldl (· ++ ·) ByteArray.empty = SB) :
    Svm.derivePda PB seeds none =
      if svmCrypto.onCurve (svmCrypto.sha256 (SB ++ PB ++ SvmSyscalls.pdaMarker)) then none
      else some (svmCrypto.sha256 (SB ++ PB ++ SvmSyscalls.pdaMarker)) := by
  unfold Svm.derivePda
  rw [ite_eq_right (by unfold Svm.pdaSeedsMax; simp; omega)]
  simp only [hSB, ByteArray.append_empty, pdaMarker_eq, svmCrypto]
  split <;> simp_all

/-- **`sol_create_program_address`.** Whenever trjitt's handler continues on a derivation whose
seed descriptors lie on the stack, the heap or the read-only image, the runtime's body charges the
same units, reads the same seeds and program id, takes the same branch on the curve decision, writes the same 32
bytes at `r4` or none, and sets the same `r0`. Who discharges the hypotheses: `hcr` the program
certificate (`ProgRel.cfgRel`); `hal` and `hcy` the syscall configuration (its alignment check on,
its hash and curve decision the runtime's). -/
theorem create_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (hcy : c.crypto = svmCrypto) (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_CREATE_PROGRAM_ADDRESS (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  unfold descsOnFrame
  by_cases hslot : descsSlot c.vm j = true
  case neg =>
    rw [ite_eq_left ⟨Or.inl rfl, by simpa using hslot⟩]; trivial
  rw [ite_eq_right (fun h => by rw [hslot] at h; exact absurd h.2 (by decide))]
  have e : solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS j =
      handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS j := rfl
  rw [e]
  unfold handlePdaSyscall
  simp only [beq_self_eq_true, ite_true]
  cases hin : pdaInputs c j 16 with
  | none => trivial
  | some x =>
  obtain ⟨SB, PB⟩ := x
  dsimp only
  cases h1 : consumeCu j pdaUnits with
  | none => trivial
  | some s1 =>
  dsimp only
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
  have hm1 : s1.mem = j.mem := by rw [e1]
  obtain ⟨hrd, hdesc⟩ := descs_frame hal hslot (UInt64.le_refl _) hin
  have hcu := hs.cu_toInt
  have hU : pdaUnits.toNat = 1500 := rfl
  rw [hU] at e3
  have hc : 1500 ≤ s.cu := by omega
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st1 := Sys.withCu st0 1500
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have r4 : s.getReg 4 = j.getReg 4 := hs.arg 4 (by decide)
  obtain ⟨seeds, hSB, hsz, hle, hti⟩ := Sys.Ret.translatePdaInputs_of (st := st1) hcr hs.mem rfl
    (UInt64.le_refl _) hrd hdesc
  have hk : seeds.size ≤ 16 := by rw [hsz]; exact UInt64.le_iff_toNat_le.mp hle
  have hder := derive_none (PB := PB) hk hSB
  rw [hcy]
  have hpre : ∀ (st' : Svm.SysState), Sys.Ret (match Svm.derivePda PB seeds none with
        | none => Svm.Sys.setR0 1
        | some addr => do
          let [a] ← Svm.Sys.translateMut [{ vaddr := (s.getReg 4).toNat, align := 1, sz := 32, isSlice := true }]
            | Svm.Sys.fail .syscall
          Svm.Sys.writeSlice a addr
          Svm.Sys.setR0 0) st1 () st' →
      Sys.Ret (Svm.Sys.createProgramAddress (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
        (s.getReg 4).toNat (s.getReg 5).toNat) st0 () st' := by
    intro st' h
    unfold Svm.Sys.createProgramAddress
    rw [r1, r2, r3]
    exact Sys.Ret.bind (Sys.Ret.charge hc) (Sys.Ret.bind hti h)
  generalize hH : svmCrypto.sha256 (SB ++ PB ++ SvmSyscalls.pdaMarker) = H at hder ⊢
  have hHs : H.size = 32 := by rw [← hH]; exact sha256_size _
  cases hon : svmCrypto.onCurve H
  case true =>
    simp only [ite_true]
    unfold sysvarWrite
    have hw0 : writeGuestSlice c.vm s1.mem (j.getReg 4) ByteArray.empty = some s1.mem := rfl
    rw [hw0]
    refine ⟨_, _, handler_exit (key_create f) rfl (hpre (Sys.withR0 st1 1) ?_), rfl, ?_, ?_⟩
    · rw [hder, hon]; exact Sys.Ret.setR0 _ _
    · show StateRel p _ ⟨_, min (s.cu - 1500) s.cu⟩
      rw [Nat.min_eq_left (by omega), e1]
      exact rel_resultR hs (by rw [e3]) hc hs.mem 1
    · rfl
  case false =>
    simp only [Bool.false_eq_true, ite_false]
    unfold sysvarWrite
    cases hw : writeGuestSlice c.vm s1.mem (j.getReg 4) H with
    | none => trivial
    | some mem' =>
    dsimp only
    rw [hm1] at hw
    obtain ⟨ld, dst, off', htd, hud, -, -, -, -, hrel⟩ :=
      write_rel hcr.gaps hcr.frame hs.mem (by rw [hHs]; decide) hw
    rw [hHs] at htd
    have htm : Sys.Ret (Svm.Sys.translateMut [{ vaddr := (s.getReg 4).toNat, align := 1, sz := 32, isSlice := true }])
        st1 [some ld] st1 :=
      Sys.Ret.translateMut_slice (by unfold Svm.Sys.longMax; omega) (by decide)
        (by show s.mem.translate p.memCfg _ 32 true = some ld; rw [UInt64.ofNat_toNat, r4]; exact htd) hud
    refine ⟨_, _, handler_exit (key_create f) rfl (hpre (Sys.withR0 (Sys.withMem st1 (st1.vm.mem.setBytes ld.region
      (H.copySlice 0 (st1.vm.mem.bytes ld.region) ld.off H.size))) 0) ?_), rfl, ?_, ?_⟩
    · rw [hder, hon]
      exact Sys.Ret.bind htm (Sys.Ret.bind (Sys.Ret.writeBytes _ _ _) (Sys.Ret.setR0 _ _))
    · show StateRel p _ ⟨_, min (s.cu - 1500) s.cu⟩
      rw [Nat.min_eq_left (by omega), e1]
      exact rel_resultR hs (by rw [e3]) hc hrel 0
    · exact setBytes_resize _ _ _


/-! ## The bump search -/

namespace Sys
open Svm Svm.Sys

/-- `translateMut` of the search's two destinations: the bump byte, then the 32-byte address, both
translating for writing and apart. -/
theorem Ret.translateMut_bumpOut {vb vo : Nat} {s : SysState} {lb lo : Loc}
    (htb : s.vm.mem.translate s.memCfg (UInt64.ofNat vb) 1 true = some lb) (hub : lb.region ≠ .unmapped)
    (hto : s.vm.mem.translate s.memCfg (UInt64.ofNat vo) 32 true = some lo) (huo : lo.region ≠ .unmapped)
    (hap : ¬(lo.region = lb.region ∧ overlaps lo.off 32 lb.off 1 = true)) :
    Ret (translateMut [{ vaddr := vb, align := 1, sz := 1, isSlice := false },
      { vaddr := vo, align := 1, sz := 32, isSlice := true }]) s [some lb, some lo] s := by
  unfold translateMut
  simp
  refine Ret.bind (Ret.touchSt htb hub) (Ret.bind (Ret.touchSt hto huo) ?_)
  refine Ret.bind (Ret.st (by unfold longMax; omega) htb hub (fun _ => Nat.mod_one _)) ?_
  refine Ret.bind (Ret.sliceSt (by unfold longMax; omega) (by decide) hto huo (fun _ => Nat.mod_one _)) ?_
  dsimp only
  refine Ret.bind (Ret.ite_neg hap (Ret.pure _ _)) ?_
  exact Ret.pure _ _

theorem withCu_add (st : SysState) (a b : Nat) : withCu (withCu st a) b = withCu st (a + b) := by
  simp only [withCu, Nat.sub_sub]

/-- **The search loop, no candidate taken.** Candidates `a .. a + n`, each a miss charging 1500
units (`hmiss`), leave the loop's state empty and charge `1500 n`. -/
theorem Ret.findLoop_none {F : Nat → Option Unit × Unit → SysM (ForInStep (Option Unit × Unit))}
    {M : Nat → Prop} (hmiss : ∀ i (st : SysState), M i → 1500 ≤ st.vm.cu →
      Ret (F i (none, ())) st (.yield (none, ())) (withCu st 1500)) :
    ∀ n a (st : SysState), (∀ i, a ≤ i → i < a + n → M i) → 1500 * n ≤ st.vm.cu →
      Ret (forIn (List.range' a n) (none, ()) F) st (none, ()) (withCu st (1500 * n)) := by
  intro n
  induction n with
  | zero => intro a st _ _; exact Ret.pure _ _
  | succ n ih =>
    intro a st hm hc
    rw [List.range'_succ, List.forIn_cons]
    refine Ret.bind (hmiss a st (hm a (Nat.le_refl _) (by omega)) (by omega)) ?_
    have := ih (a + 1) (withCu st 1500) (fun i h1 h2 => hm i (by omega) (by omega))
      (by simp only [withCu]; omega)
    rw [withCu_add, show 1500 + 1500 * n = 1500 * (n + 1) by omega] at this
    exact this

/-- **The search loop, candidate `k` taken.** Candidates `a .. k - 1` miss, charging 1500 units
each; candidate `k` is taken (`hhit`) and ends the loop. -/
theorem Ret.findLoop_some {F : Nat → Option Unit × Unit → SysM (ForInStep (Option Unit × Unit))}
    {M : Nat → Prop} (hmiss : ∀ i (st : SysState), M i → 1500 ≤ st.vm.cu →
      Ret (F i (none, ())) st (.yield (none, ())) (withCu st 1500)) {k : Nat} {st0 stH : SysState} :
    ∀ n a (st : SysState), a ≤ k → k < a + n → (∀ i, a ≤ i → i < k → M i) →
      1500 * (k - a) ≤ st.vm.cu → withCu st (1500 * (k - a)) = st0 →
      Ret (F k (none, ())) st0 (.done (some (), ())) stH →
      Ret (forIn (List.range' a n) (none, ()) F) st (some (), ()) stH := by
  intro n
  induction n with
  | zero => intro a st _ h; omega
  | succ n ih =>
    intro a st hak hkn hm hc hst hh
    rw [List.range'_succ, List.forIn_cons]
    by_cases hka : k = a
    · subst hka
      rw [Nat.sub_self, Nat.mul_zero] at hst
      have e : withCu st 0 = st := by simp [withCu]
      rw [e] at hst
      subst hst
      exact Ret.bind hh (Ret.pure _ _)
    · refine Ret.bind (hmiss a st (hm a (Nat.le_refl _) (by omega)) (by omega)) ?_
      refine ih (a + 1) (withCu st 1500) (by omega) (by omega) (fun i h1 h2 => hm i (by omega) h2)
        (by simp only [withCu]; omega) ?_ hh
      rw [withCu_add, show 1500 + 1500 * (k - (a + 1)) = 1500 * (k - a) by omega]
      exact hst

end Sys


/-- A slice write trjitt completes lands inside the buffer the runtime translates it to. -/
theorem write_fit {cfgT : AgaveConfig} {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory}
    (hgap : cfgT.enableStackFrameGaps = cfg.stackGaps) (hfs : cfgT.stackFrameSize = 4096)
    (hm : MemRel cfg j s) {a : UInt64} {B : ByteArray} {mem' : GuestMem} (hz : B.size ≠ 0)
    (hw : writeGuestSlice cfgT j a B = some mem') {ld : Svm.Loc}
    (ht : s.translate cfg a B.size true = some ld) : ld.off + B.size ≤ (s.bytes ld.region).size := by
  unfold writeGuestSlice at hw
  rw [ite_eq_right (by simpa using hz)] at hw
  have hlt : B.size < UInt64.size := by
    by_cases h : B.size ≥ UInt64.size
    · rw [ite_eq_left (by simpa using h)] at hw; cases hw
    · omega
  rw [ite_eq_right (by simp; omega)] at hw
  have hn : (UInt64.ofNat B.size).toNat = B.size := UInt64.toNat_ofNat_of_lt' hlt
  have hz' : UInt64.ofNat B.size ≠ 0 := fun h0 => hz (by rw [← hn, h0]; rfl)
  obtain ⟨dst, off, hl, hwr, -⟩ := Decompile.Contract.blit_spec hz' hw
  obtain ⟨l, htd, -, hloff, hfit, hsz, -⟩ := write_slice hgap hfs hm hz' hl hwr
  rw [hn] at htd hfit
  rw [ht] at htd
  cases htd
  omega

/-- The candidate trjitt's search takes: the first `k` candidates are curve points, candidate `k`
is not, and `h` is its digest. -/
theorem pdaFind_some {cr : Crypto} {seeds pid : ByteArray} :
    ∀ n i k h, pdaFind cr seeds pid i n = some (k, h) → i ≤ k ∧ k < i + n ∧
      (∀ m, i ≤ m → m < k → cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid m)) = true) ∧
      cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid k)) = false ∧ h = cr.sha256 (pdaBumpMsg seeds pid k)
  | 0, _, _, _, hf => by cases hf
  | n + 1, i, k, h, hf => by
    have e : pdaFind cr seeds pid i (n + 1) =
        if cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid i)) then pdaFind cr seeds pid (i + 1) n
        else some (i, cr.sha256 (pdaBumpMsg seeds pid i)) := rfl
    rw [e] at hf
    cases hon : cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid i))
    · rw [hon] at hf
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨Nat.le_refl _, by omega, fun m h1 h2 => absurd h2 (by omega), hon, rfl⟩
    · rw [hon] at hf
      simp only [ite_true] at hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := pdaFind_some n (i + 1) k h hf
      refine ⟨by omega, by omega, fun m hm1 hm2 => ?_, h4, h5⟩
      by_cases him : m = i
      · subst him; exact hon
      · exact h3 m (by omega) hm2

/-- Every candidate of a search that takes none is a curve point. -/
theorem pdaFind_none {cr : Crypto} {seeds pid : ByteArray} :
    ∀ n i, pdaFind cr seeds pid i n = none →
      ∀ m, i ≤ m → m < i + n → cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid m)) = true
  | 0, _, _, _, _, h => by omega
  | n + 1, i, hf, m, h1, h2 => by
    have e : pdaFind cr seeds pid i (n + 1) =
        if cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid i)) then pdaFind cr seeds pid (i + 1) n
        else some (i, cr.sha256 (pdaBumpMsg seeds pid i)) := rfl
    rw [e] at hf
    cases hon : cr.onCurve (cr.sha256 (pdaBumpMsg seeds pid i))
    · rw [hon] at hf; simp at hf
    · rw [hon] at hf
      simp only [ite_true] at hf
      by_cases him : m = i
      · subst him; exact hon
      · exact pdaFind_none n (i + 1) hf m (by omega) (by omega)

/-- The runtime's derivation of candidate `i` (bump `255 - i`), for at most 15 seeds
concatenating to `SB`. -/
theorem derive_some {seeds : Array ByteArray} {SB PB : ByteArray} (hk : seeds.size ≤ 15)
    (hSB : seeds.foldl (· ++ ·) ByteArray.empty = SB) (i : Nat) :
    Svm.derivePda PB seeds (some (UInt8.ofNat (255 - i))) =
      if svmCrypto.onCurve (svmCrypto.sha256 (pdaBumpMsg SB PB i)) then none
      else some (svmCrypto.sha256 (pdaBumpMsg SB PB i)) := by
  unfold Svm.derivePda
  rw [ite_eq_right (by unfold Svm.pdaSeedsMax; simp; omega)]
  simp only [hSB, pdaBumpMsg, pdaMarker_eq, svmCrypto]
  split <;> simp_all


theorem range255_size : ([:255] : Std.Legacy.Range).size = 255 := rfl
theorem range255_step : ([:255] : Std.Legacy.Range).step = 1 := rfl

/-- The runtime's state after a charge of `C` units and `r0 := x`, against trjitt's after the same
charge and register write with its memory untouched. -/
theorem rel_withR0 {p : Svm.Program} {j : VmState} {s : Svm.VmState} {env : Svm.InvokeCtx}
    (hs : StateRel p j s) {c1 : Int64} {C : Nat} (hcu : c1.toInt = j.cu.toInt - C) (hc : C ≤ s.cu)
    (x : Nat) :
    StateRel p ({ j with cu := c1 }.setReg 0 (UInt64.ofNat x))
      { toMachine := (Sys.withR0 (Sys.withCu ⟨s, env, p.memCfg⟩ C) x).vm.toMachine,
        cu := min (Sys.withR0 (Sys.withCu ⟨s, env, p.memCfg⟩ C) x).vm.cu s.cu } := by
  show StateRel p _ ⟨_, min (s.cu - C) s.cu⟩
  rw [Nat.min_eq_left (Nat.sub_le _ _)]
  exact rel_resultR hs hcu hc hs.mem (UInt64.ofNat x)

/-- The same after a charge of `a + b` units, two memory writes and `r0 := x`. -/
theorem rel_withR0Mem {p : Svm.Program} {j : VmState} {s : Svm.VmState} {env : Svm.InvokeCtx}
    (hs : StateRel p j s) {c1 : Int64} {a b : Nat} (hcu : c1.toInt = j.cu.toInt - ↑(a + b)) (hc : a + b ≤ s.cu)
    {mem : GuestMem} {M1 M2 : Svm.Memory} (hm : MemRel p.memCfg mem M2) (x : Nat) :
    StateRel p ({ j with cu := c1, mem := mem }.setReg 0 (UInt64.ofNat x))
      { toMachine := (Sys.withR0 (Sys.withMem (Sys.withMem (Sys.withCu (Sys.withCu ⟨s, env, p.memCfg⟩ a) b) M1) M2)
          x).vm.toMachine,
        cu := min (Sys.withR0 (Sys.withMem (Sys.withMem (Sys.withCu (Sys.withCu ⟨s, env, p.memCfg⟩ a) b) M1) M2)
          x).vm.cu s.cu } := by
  show StateRel p _ ⟨_, min (s.cu - a - b) s.cu⟩
  rw [Nat.min_eq_left (by omega), Nat.sub_sub]
  exact rel_resultR hs hcu hc hm (UInt64.ofNat x)

/-- **`sol_try_find_program_address`.** Whenever trjitt's handler continues on a search whose seed
descriptors lie on the stack, the heap or the read-only image, the runtime's body charges the same
units (1500 for the
call and 1500 for each candidate it passes over), reads the same seeds and program id, takes the
same candidate, writes the same 32 address bytes at `r4` and bump byte at `r5` (or nothing, with
`r0 = 1`, when no candidate gives an address), and sets the same `r0`. Who discharges the
hypotheses: as in `create_keyRel`. -/
theorem find_keyRel {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p) (hal : c.checkAligned = true)
    (hcy : c.crypto = svmCrypto) (f : Svm.FeatureSet) (invoke : Svm.Invoker) :
    KeyRel p Eq SYS_SOL_TRY_FIND_PROGRAM_ADDRESS (descsOnFrame c.vm (solanaBuiltinSyscallHandler c))
      (Svm.syscallHandler f p.memCfg invoke) := by
  intro j s env hs _
  unfold descsOnFrame
  by_cases hslot : descsSlot c.vm j = true
  case neg =>
    rw [ite_eq_left ⟨Or.inr (Or.inl rfl), by simpa using hslot⟩]; trivial
  rw [ite_eq_right (fun h => by rw [hslot] at h; exact absurd h.2 (by decide))]
  have e : solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS j =
      handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS j := rfl
  rw [e]
  unfold handlePdaSyscall
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  cases hin : pdaInputs c j 15 with
  | none => trivial
  | some x =>
  obtain ⟨SB, PB⟩ := x
  dsimp only
  obtain ⟨hrd, hdesc⟩ := descs_frame hal hslot (by decide) hin
  have hcu := hs.cu_toInt
  let st0 : Svm.SysState := { vm := s, ctx := env, memCfg := p.memCfg }
  let st1 := Sys.withCu st0 1500
  have r1 : s.getReg 1 = j.getReg 1 := hs.arg 1 (by decide)
  have r2 : s.getReg 2 = j.getReg 2 := hs.arg 2 (by decide)
  have r3 : s.getReg 3 = j.getReg 3 := hs.arg 3 (by decide)
  have r4 : s.getReg 4 = j.getReg 4 := hs.arg 4 (by decide)
  have r5 : s.getReg 5 = j.getReg 5 := hs.arg 5 (by decide)
  obtain ⟨seeds, hSB, hsz, hle, hti⟩ := Sys.Ret.translatePdaInputs_of (st := st1) hcr hs.mem rfl
    (by decide) hrd hdesc
  have hk15 : seeds.size ≤ 15 := by rw [hsz]; exact UInt64.le_iff_toNat_le.mp hle
  have hder := derive_some (PB := PB) hk15 hSB
  rw [hcy]
  have hM : ∀ i, (svmCrypto.onCurve (svmCrypto.sha256 (pdaBumpMsg SB PB i)) = true) →
      Svm.derivePda PB seeds (some (UInt8.ofNat (255 - i))) = none := by
    intro i h; rw [hder i, h]; rfl
  have hU : pdaUnits.toNat = 1500 := rfl
  cases hf : pdaFind svmCrypto SB PB 0 255 with
  | none =>
    have hon := pdaFind_none 255 0 hf
    dsimp only
    cases h1 : consumeCu j (pdaUnits * 256) with
    | none => trivial
    | some s1 =>
    dsimp only
    obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
    have hcost : (pdaUnits * 256).toNat = 1500 + 1500 * 255 := rfl
    have hc' : (pdaUnits * 256).toNat ≤ s.cu := by rw [hcost]; rw [hcost] at e3; omega
    unfold sysvarWrite
    have hw0 : writeGuestSlice c.vm s1.mem (j.getReg 4) ByteArray.empty = some s1.mem := rfl
    rw [hw0]
    refine ⟨_, _, handler_exit (key_find f) rfl (st := Sys.withR0 (Sys.withCu st0 (pdaUnits * 256).toNat) 1) ?_, rfl, ?_, ?_⟩
    · unfold Svm.Sys.tryFindProgramAddress
      rw [r1, r2, r3]
      refine Sys.Ret.bind (Sys.Ret.charge (by show 1500 ≤ s.cu; rw [hcost] at hc'; omega)) (Sys.Ret.bind hti ?_)
      dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range', range255_size, range255_step]
      refine Sys.Ret.bind (Sys.Ret.findLoop_none
        (M := fun i => Svm.derivePda PB seeds (some (UInt8.ofNat (255 - i))) = none) ?hm 255 0 st1
        (fun i _ h2 => hM i (hon i (by omega) h2)) (by show _ ≤ s.cu - 1500; rw [hcost] at hc'; omega)) ?_
      case hm =>
        intro i st hm hcs
        simp only [hm]
        exact Sys.Ret.bind (Sys.Ret.charge hcs) (Sys.Ret.pure _ _)
      have hst : Sys.withCu st1 (1500 * 255) = Sys.withCu st0 (pdaUnits * 256).toNat := by
        rw [Sys.withCu_add, hcost]
      rw [← hst]
      exact Sys.Ret.setR0 _ _
    · rw [e1]
      exact rel_withR0 hs (by rw [e3]) hc' 1
    · rfl
  | some kh =>
    obtain ⟨k, H⟩ := kh
    obtain ⟨-, hk, hmiss, hoff, hH⟩ := pdaFind_some 255 0 k H hf
    dsimp only
    have hkn : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (by show k < 2 ^ 64; omega)
    have hcost : (pdaUnits * (k.toUInt64 + 1)).toNat = 1500 + 1500 * k := by
      rw [UInt64.toNat_mul, UInt64.toNat_add, hkn]
      show 1500 * ((k + 1) % 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    cases h1 : consumeCu j (pdaUnits * (k.toUInt64 + 1)) with
    | none => trivial
    | some s1 =>
    dsimp only
    obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h1
    have hm1 : s1.mem = j.mem := by rw [e1]
    have hc' : (pdaUnits * (k.toUInt64 + 1)).toNat ≤ s.cu := by omega
    cases hap : pdaOutsApart c.vm s1.mem (j.getReg 4) (j.getReg 5)
    · trivial
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hw : writeGuestSlice c.vm s1.mem (j.getReg 4) H with
    | none => trivial
    | some m1 =>
    dsimp only
    unfold sysvarWrite
    cases hw2 : writeGuestSlice c.vm m1 (j.getReg 5) (ByteArray.mk #[(255 - k).toUInt8]) with
    | none => trivial
    | some m2 =>
    dsimp only
    rw [hm1] at hw hap
    have hHs : H.size = 32 := by rw [hH]; exact sha256_size _
    obtain ⟨lo, dO, oO, htO, huO, hlO, hoO, -, -, hrel1⟩ :=
      write_rel hcr.gaps hcr.frame hs.mem (by rw [hHs]; decide) hw
    have hfitO := write_fit hcr.gaps hcr.frame hs.mem (by rw [hHs]; decide) hw htO
    have hM1t : ∀ v sz w, (s.mem.setBytes lo.region (H.copySlice 0 (s.mem.bytes lo.region) lo.off H.size)).translate
        p.memCfg v sz w = s.mem.translate p.memCfg v sz w :=
      translate_setBytes _ _ _ _ (by rw [copy_blit hfitO, blitBytesSlice_size])
    obtain ⟨lb, dB, oB, htB, huB, hlB, hoB, -, -, hrel2⟩ :=
      write_rel hcr.gaps hcr.frame hrel1 (by show 1 ≠ 0; decide) hw2
    rw [hM1t] at htB
    have hrw1 := (Decompile.Sym.write_rewrites hw).1
    have hw1 : Decompile.Contract.Within (Decompile.Contract.writes c.vm j (j.getReg 4) H.size.toUInt64) j
        { s1 with mem := m1 } := by
      exact Decompile.Contract.within_mem h1 hrw1
    have hlB' : locateWrite c.vm j.mem (j.getReg 5) 1 = some (dB, oB) := by
      rw [← Decompile.Sym.within_locate hw1]; exact hlB
    have hlO' : locateWrite c.vm j.mem (j.getReg 4) 32 = some (dO, oO) := by
      rw [hHs] at hlO; exact hlO
    have happ : ¬(lo.region = lb.region ∧ Svm.Sys.overlaps lo.off 32 lb.off 1 = true) := by
      rintro ⟨-, ho⟩
      unfold pdaOutsApart at hap
      rw [hlO', hlB'] at hap
      unfold Svm.Sys.overlaps at ho
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hap ho
      omega
    generalize hM1 : s.mem.setBytes lo.region (H.copySlice 0 (s.mem.bytes lo.region) lo.off H.size) = M1
      at hrel2 hM1t
    generalize hM2 : M1.setBytes lb.region ((ByteArray.mk #[(255 - k).toUInt8]).copySlice 0 (M1.bytes lb.region)
      lb.off (ByteArray.mk #[(255 - k).toUInt8]).size) = M2 at hrel2
    refine ⟨_, _, handler_exit (key_find f) rfl
      (st := Sys.withR0 (Sys.withMem (Sys.withMem (Sys.withCu st1 (1500 * k)) M1) M2) 0) ?_, rfl, ?_, ?_⟩
    · unfold Svm.Sys.tryFindProgramAddress
      rw [r1, r2, r3]
      refine Sys.Ret.bind (Sys.Ret.charge (by show 1500 ≤ s.cu; omega)) (Sys.Ret.bind hti ?_)
      dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range', range255_size, range255_step]
      refine Sys.Ret.bind (s₁ := Sys.withR0 (Sys.withMem (Sys.withMem (Sys.withCu st1 (1500 * k)) M1) M2) 0)
        (Sys.Ret.findLoop_some (stH := Sys.withR0 (Sys.withMem (Sys.withMem (Sys.withCu st1 (1500 * k)) M1) M2) 0)
        (M := fun i => Svm.derivePda PB seeds (some (UInt8.ofNat (255 - i))) = none) ?hm (k := k)
        (st0 := Sys.withCu st1 (1500 * k)) 255 0 st1 (Nat.zero_le _) (by omega)
        (fun i _ h2 => hM i (hmiss i (by omega) h2)) (by show 1500 * (k - 0) ≤ s.cu - 1500; omega)
        (by rw [Nat.sub_zero]) ?hit) ?_
      case hm =>
        intro i st hm hcs
        simp only [hm]
        exact Sys.Ret.bind (Sys.Ret.charge hcs) (Sys.Ret.pure _ _)
      case hit =>
        rw [hder k, hoff, ← hH]
        simp only [Bool.false_eq_true, ite_false]
        rw [hHs] at htO
        refine Sys.Ret.bind (Sys.Ret.translateMut_bumpOut ?_ huB ?_ huO happ) ?_
        · show s.mem.translate p.memCfg (UInt64.ofNat (s.getReg 5).toNat) 1 true = some lb
          rw [UInt64.ofNat_toNat, r5]; exact htB
        · show s.mem.translate p.memCfg (UInt64.ofNat (s.getReg 4).toNat) 32 true = some lo
          rw [UInt64.ofNat_toNat, r4]; exact htO
        have w1 : Sys.Ret (Svm.Sys.writeSlice (some lo) H) (Sys.withCu st1 (1500 * k)) ()
            (Sys.withMem (Sys.withCu st1 (1500 * k)) M1) := by
          rw [← hM1]; exact Sys.Ret.writeBytes _ _ _
        have w2 : Sys.Ret (Svm.Sys.writeBytes lb (ByteArray.mk #[UInt8.ofNat (255 - k)]))
            (Sys.withMem (Sys.withCu st1 (1500 * k)) M1) ()
            (Sys.withMem (Sys.withMem (Sys.withCu st1 (1500 * k)) M1) M2) := by
          rw [← hM2]; exact Sys.Ret.writeBytes _ _ _
        exact Sys.Ret.bind w1 (Sys.Ret.bind w2 (Sys.Ret.bind (Sys.Ret.setR0 _ _) (Sys.Ret.pure _ _)))
      exact Sys.Ret.pure _ _
    · rw [e1]
      exact rel_withR0Mem hs (c1 := s1.cu) (a := 1500) (b := 1500 * k) (by rw [e3, hcost]) (by omega) hrel2 0
    · show M2.resizeDelta = s.mem.resizeDelta
      rw [← hM2, setBytes_resize, ← hM1, setBytes_resize]

end SolanaLift.Refine
