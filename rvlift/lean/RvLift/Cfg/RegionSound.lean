-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.GateSound
import RvLift.Cfg.Wire
import RvLift.Isa.DecodeLemmas
import RvLift.Isa.StepLemmas

/-!
# Refinement of compiled RV64IMC superblocks

The text sweep preserves instruction membership. A compiled linear sequence
or branch diamond satisfying its slab rows and indexed memory ports takes the
same steps as the ISA. The proof propagates ROM preservation backwards from
the flush and the register and memory values forwards from the input.
-/

namespace RvLift.Cfg

open RvLift RvLift.Isa Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## 1. External Port Predicates for `text`, `ins`, and `outs` -/

/-- Unindexed `PointerLink` obligation for `Net.text` against `book.text`. -/
def TextPortsOk (book : CfgBook) (v : Nat → Word) (lines : List (List Wire)) : Prop :=
  ∀ p ∈ lines, match p with
    | [enW, tagW, pcW, opW, rdW, rs1W, rs2W, immW, lenW] =>
      v enW = 1#64 → ∃ t ∈ book.text,
        v tagW = 1#64 ∧
        #[v pcW, v opW, v rdW, v rs1W, v rs2W, v immW, v lenW] = t.words
    | _ => False

/-- Indexed `PointerLink` obligation for `Net.ins` against private `input`. -/
def InPortsOk (input : List UInt8) (v : Nat → Word) (lines : List (List Wire)) : Prop :=
  ∀ p ∈ lines, match p with
    | [enW, posW, byteW] =>
      v enW = 1#64 → ∃ b : UInt8,
        input[(v posW).toNat]? = some b ∧ v byteW = b.toBitVec.setWidth 64
    | _ => False

/-- Indexed `PointerLink` obligation for `Net.outs` against public `output`. -/
def OutPortsOk (output : List UInt8) (v : Nat → Word) (lines : List (List Wire)) : Prop :=
  ∀ p ∈ lines, match p with
    | [enW, posW, outW] =>
      v enW = 1#64 → ∃ b : UInt8,
        output[(v posW).toNat]? = some b ∧ v outW = b.toBitVec.setWidth 64
    | _ => False

theorem textPortsOk_disabled (book : CfgBook) :
    TextPortsOk book (fun _ => 0#64) [[0, 1, 2, 3, 4, 5, 6, 7, 8]] := by
  intro p hp; rcases List.mem_singleton.1 hp with rfl; intro h; exact absurd h (by decide)

theorem inPortsOk_disabled (b : UInt8) :
    InPortsOk [b] (fun _ => 0#64) [[0, 1, 2]] := by
  intro p hp; rcases List.mem_singleton.1 hp with rfl; intro h; exact absurd h (by decide)

theorem outPortsOk_disabled (b : UInt8) :
    OutPortsOk [b] (fun _ => 0#64) [[0, 1, 2]] := by
  intro p hp; rcases List.mem_singleton.1 hp with rfl; intro h; exact absurd h (by decide)

/-! ## 2. Alignment, `decode16` / `decodeWord` Properties & `textOf` Fetch Soundness -/

theorem aligned2_iff_even (a : Word) : aligned2 a = true ↔ a.toNat % 2 = 0 := by
  unfold aligned2
  rw [beq_iff_eq]
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.pow_one] at h'
    exact h'
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.pow_one]
    exact h

theorem aligned2_add {a b : Word} (ha : aligned2 a = true) (hb : aligned2 b = true) :
    aligned2 (a + b) = true := by
  rw [aligned2_iff_even] at ha hb ⊢
  rw [BitVec.toNat_add]
  have hdvd : 2 ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

theorem aligned2_mask_not1 (a : Word) : aligned2 (a &&& ~~~1) = true := by
  unfold aligned2
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp

theorem aligned2_sext {k : Nat} (hk1 : 1 ≤ k) (imm : BitVec k)
    (h : imm.extractLsb' 0 1 = 0) : aligned2 (imm.signExtend 64) = true := by
  unfold aligned2
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  have h0 := congrArg (fun u => u.getLsbD 0) h
  simp only [BitVec.getLsbD_extractLsb', decide_true, Nat.add_zero, Bool.true_and,
    BitVec.getLsbD_zero, BitVec.getLsbD_signExtend, show (0 : Nat) < 64 by decide,
    show (0 : Nat) < k by omega, ↓reduceIte] at h0 ⊢
  exact h0

private theorem sext_append_zero_low {m k : Nat} (hk1 : 1 ≤ k) (x : BitVec m) :
    ((x ++ (0 : BitVec 1)).signExtend k).extractLsb' 0 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, show (0 : Nat) < k by omega]
  simp [BitVec.getElem_signExtend, BitVec.getElem_append]

private theorem quad0_props {h : BitVec 16} {ins : Instr} (hd : C.quad0 h = some ins) :
    ins.Encodable ∧ ins ≠ .ecall := by
  unfold C.quad0 at hd
  split at hd
  · split at hd <;> cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd

private theorem alu16_props {h : BitVec 16} {ins : Instr} (hd : C.alu h = some ins) :
    ins.Encodable ∧ ins ≠ .ecall := by
  unfold C.alu at hd
  split at hd
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · repeat' split at hd
    all_goals cases hd
    all_goals exact ⟨trivial, by simp⟩

private theorem quad1_props {h : BitVec 16} {ins : Instr} (hd : C.quad1 h = some ins) :
    ins.Encodable ∧ ins ≠ .ecall := by
  unfold C.quad1 at hd
  split at hd
  · cases hd; exact ⟨trivial, by simp⟩
  · split at hd <;> cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · repeat' split at hd
    all_goals cases hd
    all_goals exact ⟨trivial, by simp⟩
  · exact alu16_props hd
  · cases hd; exact ⟨sext_append_zero_low (by decide) _, by simp⟩
  · cases hd; exact ⟨sext_append_zero_low (by decide) _, by simp⟩
  · cases hd; exact ⟨sext_append_zero_low (by decide) _, by simp⟩

private theorem quad2_props {h : BitVec 16} {ins : Instr} (hd : C.quad2 h = some ins) :
    ins.Encodable ∧ ins ≠ .ecall := by
  unfold C.quad2 at hd
  split at hd
  · cases hd; exact ⟨trivial, by simp⟩
  · split at hd <;> cases hd; exact ⟨trivial, by simp⟩
  · split at hd <;> cases hd; exact ⟨trivial, by simp⟩
  · repeat' split at hd
    all_goals cases hd
    all_goals exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd; exact ⟨trivial, by simp⟩
  · cases hd

theorem decode16_props {h : BitVec 16} {ins : Instr} (hd : decode16 h = some ins) :
    ins.Encodable ∧ ins ≠ .ecall := by
  unfold decode16 at hd
  split at hd
  · exact quad0_props hd
  · exact quad1_props hd
  · exact quad2_props hd
  · cases hd

theorem decodeWord_props {w : BitVec 32} {ins : Instr} {len : Word}
    (hd : decodeWord w = some (ins, len)) :
    ins.Encodable ∧ (len = 2#64 ∨ len = 4#64) ∧ (ins = .ecall → len = 4#64) := by
  unfold decodeWord at hd
  split at hd
  · obtain ⟨i, hdec, heq⟩ := Option.map_eq_some_iff.1 hd
    injection heq with hi hl; subst hi hl
    exact ⟨decode_encodable hdec, Or.inr rfl, fun _ => rfl⟩
  · obtain ⟨i, hdec16, heq⟩ := Option.map_eq_some_iff.1 hd
    injection heq with hi hl; subst hi hl
    obtain ⟨henc, hne⟩ := decode16_props hdec16
    exact ⟨henc, Or.inl rfl, fun he => absurd he hne⟩

theorem textOf_mem_props {e : Elf} {r : TextRow}
    (he : e.imageOk = true) (hr : r ∈ textOf e) :
    aligned2 r.pc = true ∧
    aligned2 r.fall = true ∧
    r.ins.Encodable ∧
    (r.len = 2#64 ∨ r.len = 4#64) ∧
    (r.ins = .ecall → r.len = 4#64) ∧
    (∀ op rs1 rs2 imm, r.ins = .branch op rs1 rs2 imm → aligned2 r.target = true) ∧
    (∀ rd imm, r.ins = .jal rd imm → aligned2 r.target = true) := by
  unfold textOf at hr
  obtain ⟨seg, hseg_mem, hm⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).mem_iff.1 hr)
  unfold segmentText at hm
  split at hm
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hm
    unfold parcelRow at hj
    dsimp only at hj
    split at hj
    · cases hj
    · rename_i ins len hd
      split at hj
      · rename_i hfit
        cases hj
        obtain ⟨henc, hlen, hecall⟩ := decodeWord_props hd
        have hlen_pos : 2 ≤ len.toNat := by rcases hlen with rfl | rfl <;> decide
        simp only [Elf.imageOk, Bool.and_eq_true, List.all_eq_true] at he
        have hfits := he.1 seg hseg_mem
        simp only [Segment.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
        have hpos_lt : seg.vaddr.toNat + seg.vaddr.toNat % 2 + 2 * j < 2 ^ 64 := by omega
        have hal_pc : aligned2 (BitVec.ofNat 64 (seg.vaddr.toNat + seg.vaddr.toNat % 2 + 2 * j)) = true := by
          rw [aligned2_iff_even, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos_lt]; omega
        have hal_len : aligned2 len = true := by rcases hlen with rfl | rfl <;> decide
        have hal_fall : aligned2 (TextRow.mk (BitVec.ofNat 64 (seg.vaddr.toNat + seg.vaddr.toNat % 2 + 2 * j)) ins len).fall = true :=
          aligned2_add hal_pc hal_len
        refine ⟨hal_pc, hal_fall, henc, hlen, hecall, ?_, ?_⟩
        · intro op rs1 rs2 imm hins
          subst hins
          exact aligned2_add hal_pc (aligned2_sext (by decide) imm henc)
        · intro rd imm hins
          subst hins
          exact aligned2_add hal_pc (aligned2_sext (by decide) imm henc)
      · cases hj
  · cases hm

/-- Fetch soundness at any state `s` whose memory agrees with `e.imageByte` on non-writable ROM/text
bytes (covering both canonical `portMem` and dirty superblock `symStoreMem` buffers). -/
theorem fetchedLen_of_textOf {e : Elf} {r : TextRow} {s : State}
    (he : e.imageOk = true) (hr : r ∈ textOf e)
    (hrun : s.status = .running) (hpc : s.pc = r.pc)
    (hrom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x) :
    FetchedLen s r.ins r.len := by
  have hprops := textOf_mem_props he hr
  unfold textOf at hr
  obtain ⟨seg, hseg_mem, hm⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).mem_iff.1 hr)
  unfold segmentText at hm
  split at hm
  · rename_i hexec
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hm
    unfold parcelRow at hj
    dsimp only at hj
    split at hj
    · cases hj
    · rename_i ins len hd
      split at hj
      · rename_i hfit
        cases hj
        simp only [Elf.imageOk, Bool.and_eq_true, List.all_eq_true] at he
        have hfits := he.1 seg hseg_mem
        simp only [Segment.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
        simp only [executable, Bool.and_eq_true] at hexec
        have hlen_bounds : 2 ≤ len.toNat ∧ len.toNat ≤ 4 := by
          have hl := (decodeWord_props hd).2.1
          rcases hl with rfl | rfl <;> decide
        let pc0 := BitVec.ofNat 64 (seg.vaddr.toNat + seg.vaddr.toNat % 2 + 2 * j)
        have hpc0_nat : pc0.toNat = seg.vaddr.toNat + seg.vaddr.toNat % 2 + 2 * j := by
          simp only [pc0, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have stable : ∀ k < len.toNat,
            s.mem (pc0 + BitVec.ofNat 64 k) = e.imageByte (pc0 + BitVec.ofNat 64 k) := by
          intro k hk
          let x := pc0 + BitVec.ofNat 64 k
          have hx_nat : x.toNat = pc0.toNat + k := by
            simp only [x, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hin_seg : seg.vaddr.toNat ≤ x.toNat ∧ x.toNat < seg.vaddr.toNat + seg.memsz.toNat := by
            omega
          have hhit : (seg.byteAt x).isSome = true := by simp [Segment.byteAt, hin_seg]
          have hisRom : (e.romByte x).isSome = true := by
            have anyRo : e.segments.any (fun t => t.flags &&& Elf.PF_W == 0 && (t.byteAt x).isSome) = true :=
              List.any_eq_true.2 ⟨seg, hseg_mem, by simp [hexec.2, hhit]⟩
            simp [Elf.romByte, anyRo]
          exact hrom x hisRom
        refine ⟨hrun, hpc ▸ hprops.1, ?_⟩
        rw [decodeAt_eq]
        change decodeWord (e.codeWord pc0) = some (ins, len) at hd
        have hl_def : len = (if isWide ((e.codeWord pc0).setWidth 16) then 4#64 else 2#64) := by
          unfold decodeWord at hd
          split at hd <;> rename_i hw
          · obtain ⟨_, _, hq⟩ := Option.map_eq_some_iff.1 hd; injection hq with _ hl; simp [hw, hl.symm]
          · obtain ⟨_, _, hq⟩ := Option.map_eq_some_iff.1 hd; injection hq with _ hl; simp [hw, hl.symm]
        by_cases hwide : isWide ((e.codeWord pc0).setWidth 16) = true
        · have h4 : len.toNat = 4 := by rw [hl_def, if_pos hwide]; rfl
          have hfetch : fetch s = e.codeWord pc0 := by
            unfold fetch Elf.codeWord
            rw [hpc]
            exact Arx.read32_congr (fun k hk => stable k (by omega))
          rw [hfetch, hd]
        · have hwideF : isWide ((e.codeWord pc0).setWidth 16) = false :=
            Bool.eq_false_iff.2 hwide
          have h0 : s.mem pc0 = e.imageByte pc0 := by simpa using stable 0 (by omega)
          have h1 : s.mem (pc0 + 1#64) = e.imageByte (pc0 + 1#64) := stable 1 (by omega)
          have hparcel : (fetch s).setWidth 16 = (e.codeWord pc0).setWidth 16 := by
            rw [← parcel_eq]
            unfold parcel
            rw [hpc]
            exact (Arx.read16_congr h0 h1).trans (parcel_eq {s with pc := pc0, mem := e.imageByte})
          rw [← hd]
          simp [decodeWord, hparcel, hwideF]
      · cases hj
  · cases hm

theorem rom_eq_of_portRun {e : Elf} {memOps : List Arx.PW} (c : Nat)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps) :
    ∀ x : Word, (e.romByte x).isSome = true →
      Arx.portMem e.imageByte (memOps.take c) x = e.imageByte x := by
  intro x hx
  exact Arx.portMem_far (fun _ hk => Arx.portKey_far hk hx) (portRun_take c hrun)

theorem rom_eq_of_symStoreMem {e : Elf} {M : Mem} {v : Nat → Word} {log : Gate.Buffer}
    (hM : ∀ x : Word, (e.romByte x).isSome = true → M x = e.imageByte x)
    (hlog : ∀ q ∈ log, ∀ j < q.width.bytes,
      (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false) :
    ∀ x : Word, (e.romByte x).isSome = true →
      symStoreMem M v v log x = e.imageByte x := by
  intro x hx
  rw [symStoreMem_eq_storeMem, Arx.storeMem_far]
  · exact hM x hx
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    cases hcov : (q.toRec v).covers x with
    | false => rfl
    | true =>
      have hj : (x - q.addr.eval v).toNat < q.width.bytes := of_decide_eq_true hcov
      obtain ⟨d, _, hdEq, hdSub⟩ := RvLift.Isa.Mem.exists_offset (q.addr.eval v) x
      have hxEq : x = q.addr.eval v + BitVec.ofNat 64 (x - q.addr.eval v).toNat := by
        rw [hdSub]; exact hdEq
      have hfalse := hlog q hq (x - q.addr.eval v).toNat hj
      rw [← hxEq, hx] at hfalse
      cases hfalse

/-! ## 3. Structural Specification of `sweep`, `armEnd`, `diamond?`, and `blocksOf` -/

private theorem forIn_id_inv {α σ : Type} (P : List α → σ → Prop) (Q : σ → Prop)
    (step : α → σ → Id (ForInStep σ))
    (hEnd : ∀ s, P [] s → Q s)
    (hStep : ∀ x xs s, P (x :: xs) s → match step x s with
      | .done s' => Q s'
      | .yield s' => P xs s') :
    ∀ (xs : List α) (s : σ), P xs s → Q (forIn (m := Id) xs s step)
  | [], s, hp => hEnd s hp
  | x :: xs, s, hp => by
    simp only [List.forIn_cons]
    have hs := hStep x xs s hp
    cases h : step x s with
    | done s' => rw [h] at hs; exact hs
    | yield s' => rw [h] at hs; exact forIn_id_inv P Q step hEnd hStep xs s' hs

theorem sweep_subset {text : List TextRow} : ∀ r ∈ sweep text, r ∈ text := by
  unfold sweep
  dsimp only [Id.run]
  refine forIn_id_inv
    (fun rem (st : Nat × Array TextRow) =>
      (∀ r ∈ st.2.toList, r ∈ text) ∧ (∀ r ∈ rem, r ∈ text))
    (fun (st : Nat × Array TextRow) => ∀ r ∈ st.2.toList, r ∈ text)
    _ (fun _ h => h.1) (fun x xs st ⟨hacc, hrem⟩ => ?_) text (0, #[])
    ⟨(by simp), fun _ h => h⟩
  by_cases h : x.pc.toNat < st.1 <;> simp only [h, ↓reduceIte]
  · exact ⟨hacc, fun r hr => hrem r (List.mem_cons_of_mem _ hr)⟩
  · refine ⟨fun r hr => ?_, fun r hr => hrem r (List.mem_cons_of_mem _ hr)⟩
    rw [Array.toList_push] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hacc r hr
    · rcases List.mem_singleton.1 hr with rfl
      exact hrem _ List.mem_cons_self

/-- Sequential straight-line chain of `linear = true` rows from `pc` to `endPc` inside `textOf e`. -/
def ArmChain (e : Elf) : Word → List TextRow → Word → Prop
  | pc, [], endPc => pc = endPc
  | pc, r :: rs, endPc => r ∈ textOf e ∧ r.pc = pc ∧ r.linear = true ∧ ArmChain e r.fall rs endPc

theorem armChain_nil (e : Elf) (pc : Word) : ArmChain e pc [] pc := rfl

theorem armChain_snoc {e : Elf} {pc : Word} {rs : List TextRow} {r : TextRow}
    (hchain : ArmChain e pc rs r.pc) (hmem : r ∈ textOf e) (hlin : r.linear = true) :
    ArmChain e pc (rs ++ [r]) r.fall := by
  induction rs generalizing pc with
  | nil =>
    subst hchain
    exact ⟨hmem, rfl, hlin, rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, hpc, hxlin, htail⟩ := hchain
    exact ⟨hx, hpc, hxlin, ih htail⟩

theorem armChain_nonempty_split {e : Elf} {pc endPc : Word} {rows : List TextRow}
    (hne : rows ≠ []) (h : ArmChain e pc rows endPc) :
    ∃ pre last, rows = pre ++ [last] ∧ ArmChain e pc pre last.pc ∧
      last ∈ textOf e ∧ last.linear = true ∧ last.fall = endPc := by
  induction rows generalizing pc with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
    obtain ⟨hr, hpc, hlin, htail⟩ := h
    cases rs with
    | nil =>
      exact ⟨[], r, rfl, hpc.symm, hr, hlin, htail⟩
    | cons r2 rs2 =>
      obtain ⟨pre, last, heq, hpre, hlast, hllin, hfall⟩ := ih (List.cons_ne_nil _ _) htail
      exact ⟨r :: pre, last, by rw [heq]; rfl, ⟨hr, hpc, hlin, hpre⟩, hlast, hllin, hfall⟩

private theorem armEnd_loop_spec {e : Elf} :
    ∀ (arm : List TextRow) (cur endPc : Word),
      (∀ r ∈ arm, r ∈ textOf e) →
      forIn (m := Option) arm cur (fun r next => do
        guard (r.pc == next && r.linear)
        return ForInStep.yield r.fall) = some endPc →
      ArmChain e cur arm endPc
  | [], cur, endPc, _, h => by
    simp only [List.forIn_nil, pure, Option.some.injEq] at h
    exact h
  | r :: rs, cur, endPc, hmem, h => by
    simp only [List.forIn_cons] at h
    by_cases hok : (r.pc == cur && r.linear) = true
    · simp only [guard, hok, ↓reduceIte, pure, Option.bind_some] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨hmem r List.mem_cons_self, hok.1, hok.2,
        armEnd_loop_spec rs r.fall endPc (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) h⟩
    · simp [guard, hok] at h; cases h

theorem armEnd_spec {e : Elf} {pc endPc : Word} {arm : List TextRow}
    (hmem : ∀ r ∈ arm, r ∈ textOf e) (h : armEnd pc arm = some endPc) :
    ArmChain e pc arm endPc := by
  unfold armEnd at h
  dsimp only at h
  rw [bind_pure] at h
  exact armEnd_loop_spec arm pc endPc hmem h

/-- Well-formedness of a fused `Diamond` following branch row `rBr`. -/
def DiamondWF (e : Elf) (rBr : TextRow) (d : Diamond) : Prop :=
  (∃ bop rs1 rs2 imm, rBr.ins = .branch bop rs1 rs2 imm) ∧
  ((∃ pre last jimm,
      d.left = pre ++ [last] ∧
      last ∈ textOf e ∧
      last.ins = .jal 0 jimm ∧
      d.joinPc = last.target ∧
      ArmChain e rBr.fall pre last.pc ∧
      ArmChain e rBr.target d.right d.joinPc) ∨
   (d.right = [] ∧ d.joinPc = rBr.target ∧ ArmChain e rBr.fall d.left d.joinPc))

theorem diamondWF_trivial (e : Elf) (bop : BOp) (rs1 rs2 : Reg) (imm : BitVec 13) (pc len : Word) :
    let rBr : TextRow := ⟨pc, .branch bop rs1 rs2 imm, len⟩
    DiamondWF e rBr ⟨[], [], rBr.target⟩ ↔ rBr.fall = rBr.target := by
  intro rBr
  constructor
  · rintro ⟨_, (⟨pre, last, _, hleft, _⟩ | ⟨_, _, hch⟩)⟩
    · exfalso; have := congrArg List.length hleft; simp at this
    · exact hch
  · intro heq
    exact ⟨⟨bop, rs1, rs2, imm, rfl⟩, Or.inr ⟨rfl, rfl, heq⟩⟩

theorem diamond?_spec {e : Elf} {r : TextRow} {tail : List TextRow} {d : Diamond}
    (hmem : ∀ t ∈ tail, t ∈ textOf e) (hd : diamond? r tail = some d) :
    DiamondWF e r d := by
  unfold diamond? at hd
  cases hins : r.ins with
  | branch bop rs1 rs2 imm =>
    rw [hins] at hd
    dsimp only at hd
    by_cases hlt : r.fall < r.target
    · simp only [guard, hlt, ↓reduceIte, pure, Option.bind_some] at hd
      let left := tail.takeWhile (·.pc < r.target)
      have hleft_mem : ∀ t ∈ left, t ∈ textOf e :=
        fun t ht => hmem t ((List.takeWhile_prefix ..).subset ht)
      cases hlast : left.getLast? with
      | none =>
        change (Option.bind left.getLast? _) = some d at hd
        rw [hlast] at hd; cases hd
      | some last =>
        change (Option.bind left.getLast? _) = some d at hd
        rw [hlast] at hd
        dsimp only [Option.bind] at hd
        have hne : left ≠ [] := fun h0 => by simp [h0] at hlast
        have hlast_eq : left.getLast hne = last := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        have hleft_split : left = left.dropLast ++ [last] := by
          rw [← hlast_eq]; exact (List.dropLast_concat_getLast hne).symm
        have hlast_mem : last ∈ textOf e := hleft_mem last (by rw [hleft_split]; simp)
        have hpre_mem : ∀ t ∈ left.dropLast, t ∈ textOf e :=
          fun t ht => hleft_mem t (List.dropLast_subset left ht)
        by_cases hfall : (last.fall == r.target) = true
        · simp only [guard, hfall, ↓reduceIte, pure, Option.bind_some] at hd
          -- check whether `last.ins` is `.jal 0 jimm`
          by_cases hjal0 : ∃ jimm, last.ins = .jal 0 jimm
          · obtain ⟨jimm, hjins⟩ := hjal0
            rw [hjins] at hd

            by_cases hgt : last.target > r.target
            · simp only [guard, hgt, ↓reduceIte, pure, Option.bind_some] at hd
              cases harmL : armEnd r.fall left.dropLast with
              | none => rw [harmL] at hd; cases hd
              | some endL =>
                rw [harmL] at hd
                by_cases hendL : (endL == last.pc) = true
                · simp only [bind, Option.bind, pure, guard, hendL, ↓reduceIte, pure, Option.bind_some] at hd
                  let right := (tail.drop left.length).takeWhile (·.pc < last.target)
                  have hright_mem : ∀ t ∈ right, t ∈ textOf e :=
                    fun t ht => hmem t (List.mem_of_mem_drop ((List.takeWhile_prefix ..).subset ht))
                  cases harmR : armEnd r.target right with
                  | none => rw [harmR] at hd; cases hd
                  | some endR =>
                    rw [harmR] at hd
                    by_cases hendR : (endR == last.target) = true
                    · simp only [bind, Option.bind, pure, guard, hendR, ↓reduceIte, pure, Option.bind_some, Option.some.injEq] at hd
                      subst hd
                      have heL : endL = last.pc := beq_iff_eq.1 hendL
                      have heR : endR = last.target := beq_iff_eq.1 hendR
                      exact ⟨⟨bop, rs1, rs2, imm, hins⟩,
                        Or.inl ⟨left.dropLast, last, jimm, hleft_split, hlast_mem, hjins, rfl,
                          heL ▸ armEnd_spec hpre_mem harmL, by have ht := armEnd_spec hright_mem harmR; rw [heR] at ht; exact ht⟩⟩
                    · simp only [bind, Option.bind, pure, guard, ↓reduceIte, hendR] at hd <;> cases hd
                · simp only [bind, Option.bind, pure, guard, ↓reduceIte, hendL] at hd <;> cases hd
            · simp [guard, hgt] at hd <;> contradiction
          · have hd' : (do guard ((← armEnd r.fall left) == r.target)
                           return (⟨left, [], r.target⟩ : Diamond)) = some d := by
              split at hd
              · rename_i jimm hj
                exact absurd ⟨jimm,hj⟩ hjal0
              · exact hd
            cases harmL : armEnd r.fall left with
            | none => rw [harmL] at hd'; cases hd'
            | some endL =>
              rw [harmL] at hd'
              by_cases hendL : (endL == r.target) = true
              · simp only [bind, Option.bind, pure, guard, hendL, ↓reduceIte, pure, Option.bind_some, Option.some.injEq] at hd'
                subst hd'
                have heL : endL = r.target := beq_iff_eq.1 hendL
                exact ⟨⟨bop, rs1, rs2, imm, hins⟩,
                  Or.inr ⟨rfl, rfl, heL ▸ armEnd_spec hleft_mem harmL⟩⟩
              · simp only [bind, Option.bind, pure, guard, ↓reduceIte, hendL] at hd' <;> cases hd'
        · simp [guard, hfall] at hd <;> contradiction
    · simp [guard, hlt] at hd <;> contradiction
  | _ => rw [hins] at hd; cases hd

/-- Well-formedness of every `Superblock` emitted by `blocksOf entry (textOf e)`. -/
def SuperblockWF (e : Elf) (b : Superblock) : Prop :=
  ∃ pre last,
    b.body = pre ++ [last] ∧
    ArmChain e b.leader pre last.pc ∧
    last ∈ textOf e ∧
    last.slow = false ∧
    (∀ d, b.fork = some d → DiamondWF e last d)

theorem TextRow.not_slow_of_linear {r : TextRow} (h : r.linear = true) : r.slow = false := by
  unfold TextRow.linear at h
  split at h <;> simp_all

theorem blocksOf_mem_spec (e : Elf) (entry : Word) :
    ∀ b ∈ (blocksOf entry (textOf e)).toList, SuperblockWF e b := by
  unfold blocksOf
  dsimp only [Id.run]
  generalize hcut_def : (forIn (m := Id) (sweep (textOf e)) ({entry} : Std.HashSet Word) _) = cutSet
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_inv
    (fun _ (st : Array Superblock × List TextRow) =>
      (∀ b ∈ st.1.toList, SuperblockWF e b) ∧
      (∀ r ∈ st.2, r ∈ textOf e))
    (fun (st : Array Superblock × List TextRow) => ∀ b ∈ st.1.toList, SuperblockWF e b)
    _ (fun _ h => h.1) (fun _ _ ⟨resArr, curRest⟩ ⟨hres, hrest⟩ => ?_)
    _ (#[], sweep (textOf e))
    ⟨(by simp), fun r hr => sweep_subset r hr⟩
  dsimp only
  cases curRest with
  | nil => exact hres
  | cons h tail =>
    dsimp only
    by_cases hslow : h.slow = true
    · simp only [hslow, ↓reduceIte]
      exact ⟨hres, fun r hr => hrest r (List.mem_cons_of_mem _ hr)⟩
    · have hslowF : h.slow = false := Bool.eq_false_iff.2 hslow
      simp only [hslowF, Bool.false_eq_true, ↓reduceIte]
      -- Inner loop over `(h :: tail).take 16`
      -- State tuple of inner loop in `Superblock.lean`.
      -- Mutated variables in declaration order are `rest`, `body`, `fork`, `pc`
      refine (forIn_id_inv (α := TextRow) (σ := List TextRow × Array TextRow × Option Diamond × Word)
        (fun rem st =>
          let curR := st.1
          let body := st.2.1
          let fork := st.2.2.1
          let pc   := st.2.2.2
          rem <+: curR ∧
          (∀ r ∈ curR, r ∈ textOf e) ∧
          fork = none ∧
          ArmChain e h.pc body.toList pc ∧
          (body.isEmpty = true → rem = h :: (tail.take 15)))
        (fun st =>
          let curR := st.1
          let body := st.2.1
          let fork := st.2.2.1
          (∀ r ∈ curR, r ∈ textOf e) ∧
          SuperblockWF e ⟨h.pc, body.toList, fork⟩)
        _
        (fun st ⟨_, hcurR, hfk, hch, hemp⟩ => by
          refine ⟨hcurR, ?_⟩
          have hne : st.2.1.toList ≠ [] := by
            intro h0
            have hisEmp : st.2.1.isEmpty = true := by
              cases harr : st.2.1 with | mk l => rw [harr] at h0; subst h0; rfl
            have := hemp hisEmp
            cases this
          obtain ⟨pre, last, hsplit, hpre, hlast, hllin, _⟩ := armChain_nonempty_split hne hch
          exact ⟨pre, last, hsplit, hpre, hlast, TextRow.not_slow_of_linear hllin,
            fun d hd => by rw [hfk] at hd; cases hd⟩)
        (fun r xs st ⟨hpref, hcurR, hfk, hch, hemp⟩ => by
          dsimp only
          obtain ⟨restTail, hcur_eq⟩ := hpref
          have hr_mem : r ∈ textOf e := hcurR r (by rw [← hcur_eq]; exact List.mem_cons_self)
          have hdrop_mem : ∀ t ∈ st.1.drop 1, t ∈ textOf e :=
            fun t ht => hcurR t (List.mem_of_mem_drop ht)
          by_cases hbrk : (r.slow || r.pc != st.2.2.2 || (!st.2.1.isEmpty && cutSet.contains r.pc)) = true
          · simp only [hbrk, ↓reduceIte]
            have hne : st.2.1.toList ≠ [] := by
              intro h0
              have hisEmp : st.2.1.isEmpty = true := by
                cases harr : st.2.1 with | mk l => rw [harr] at h0; subst h0; rfl
              have hrem := hemp hisEmp
              injection hrem with hr_eq _
              subst r
              have hpc_eq : h.pc = st.2.2.2 := by rw [h0] at hch; exact hch
              simp [hslowF, hpc_eq, hisEmp] at hbrk
            obtain ⟨pre, last, hsplit, hpre, hlast, hllin, _⟩ := armChain_nonempty_split hne hch
            exact ⟨hcurR, pre, last, hsplit, hpre, hlast, TextRow.not_slow_of_linear hllin,
              fun d hd => by rw [hfk] at hd; cases hd⟩
          · simp only [hbrk, Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Bool.not_eq_true] at hbrk
            obtain ⟨⟨hr_nslow, hr_pc_nn⟩, _⟩ := hbrk
            have hr_pc : r.pc = st.2.2.2 := Classical.not_not.1 hr_pc_nn
            by_cases hlinF : (!r.linear) = true
            · simp only [hlinF, ↓reduceIte]
              have hpush : (st.2.1.push r).toList = st.2.1.toList ++ [r] := Array.toList_push ..
              cases hdiam : diamond? r ((st.1.drop 1).take 12) with
              | none =>
                simp only [hdiam]
                exact ⟨hdrop_mem, st.2.1.toList, r, hpush, hr_pc ▸ hch, hr_mem, hr_nslow,
                  fun d hd => by cases hd⟩
              | some f =>
                simp only [hdiam]
                have htake_mem : ∀ t ∈ (st.1.drop 1).take 12, t ∈ textOf e :=
                  fun t ht => hdrop_mem t (List.mem_of_mem_take ht)
                have hdwf := diamond?_spec htake_mem hdiam
                exact ⟨fun t ht => hdrop_mem t (List.mem_of_mem_drop ht),
                  st.2.1.toList, r, hpush, hr_pc ▸ hch, hr_mem, hr_nslow,
                  fun d hd => Option.some.inj hd ▸ hdwf⟩
            · simp only [hlinF, Bool.false_eq_true, ↓reduceIte]
              have hlinT : r.linear = true := by cases h : r.linear <;> simp_all
              have hpref' : xs <+: st.1.drop 1 := by
                rw [← hcur_eq]; exact ⟨restTail, rfl⟩
              have hpush : (st.2.1.push r).toList = st.2.1.toList ++ [r] := Array.toList_push ..
              have hnot_emp : (st.2.1.push r).isEmpty = false := by
                simp [Array.isEmpty]
              refine ⟨hpref', hdrop_mem, hfk, ?_, fun hE => by rw [hnot_emp] at hE; cases hE⟩
              rw [hpush]
              exact armChain_snoc (hr_pc ▸ hch) hr_mem hlinT)
        ((h :: tail).take 16) (h :: tail, #[], none, h.pc)
        ⟨List.take_prefix 16 (h :: tail), hrest, rfl, rfl, fun _ => rfl⟩) |> fun ⟨hcur_out, hwf⟩ =>
      ⟨fun b hb => by
        rw [Array.toList_push] at hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hres b hb
        · rcases List.mem_singleton.1 hb with rfl; exact hwf,
       hcur_out⟩

/-! ## 4. Unified Single-Instruction RV64IMC Step Characterization -/

/-- Value written to `rd` (when `rd ≠ 0`) by any non-`store`, non-`branch`, non-`fence`,
non-`ecall`, non-`ebreak` instruction `ins` of length `len` at state `s`. -/
def instrResult (s : State) (len : Word) (ins : Instr) : Word :=
  let f := unpack ins
  let vx := s.reg f.rs1
  let vy := s.reg f.rs2

  match ins with
  | .rtype op _ _ _ => op.eval vx vy
  | .itype op _ _ imm => op.eval vx imm
  | .shiftiop op _ _ sh => op.eval vx sh
  | .rtypew op _ _ _ => op.eval vx vy
  | .shiftiwop op _ _ sh => op.evalW vx sh
  | .addiw _ _ imm => addiwEval vx imm
  | .utype .lui _ imm => uimm imm
  | .utype .auipc _ imm => s.pc + uimm imm
  | .jal _ _ => s.pc + len
  | .jalr _ _ _ => s.pc + len
  | .load op _ _ _ => op.load s.mem (vx + f.imm)
  | .mul op _ _ _ => op.eval vx vy
  | .mulw op _ _ _ => op.eval vx vy
  | _ => 0#64

/-- Next `pc` after executing any non-`ecall`, non-`ebreak` instruction `ins` of length `len`. -/
def instrNextPc (s : State) (len : Word) (ins : Instr) : Word :=
  let f := unpack ins
  match ins with
  | .jal _ _ => s.pc + f.imm
  | .jalr _ _ _ => (s.reg f.rs1 + f.imm) &&& ~~~1
  | .branch op _ _ _ => if op.cond (s.reg f.rs1) (s.reg f.rs2) then s.pc + f.imm else s.pc + len
  | _ => s.pc + len

theorem step_non_system {s : State} {ins : Instr} {len : Word}
    (hf : FetchedLen s ins len)
    (hal_pc : aligned2 s.pc = true)
    (henc : ins.Encodable)
    (hnsys : ins ≠ .ecall ∧ ins ≠ .ebreak) :
    let f := unpack ins
    (step s).status = .running ∧
    (step s).input = s.input ∧
    (step s).output = s.output ∧
    (step s).pc = instrNextPc s len ins ∧
    (∀ r : Reg, (step s).reg r =
      if r = f.rd ∧ r ≠ 0 then instrResult s len ins else s.reg r) ∧
    ((step s).mem = match (generalizing := false) ins with
      | .store w _ _ _ => w.store s.mem (s.reg f.rs1 + f.imm) (s.reg f.rs2)
      | _ => s.mem) := by
  rw [step_of_fetchedLen hf]
  have hs_run : s.status = .running := hf.1
  cases ins with
  | rtype op rd rs1 rs2 =>
    have he := effect_setReg_nextPc s rd (op.eval (s.reg rs1) (s.reg rs2)) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | itype op rd rs1 imm =>
    have he := effect_setReg_nextPc s rd (op.eval (s.reg rs1) imm) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | shiftiop op rd rs1 sh =>
    have he := effect_setReg_nextPc s rd (op.eval (s.reg rs1) sh) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | rtypew op rd rs1 rs2 =>
    have he := effect_setReg_nextPc s rd (op.eval (s.reg rs1) (s.reg rs2)) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | shiftiwop op rd rs1 sh =>
    have he := effect_setReg_nextPc s rd (op.evalW (s.reg rs1) sh) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | addiw rd rs1 imm =>
    have he := effect_setReg_nextPc s rd (addiwEval (s.reg rs1) imm) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | utype op rd imm =>
    cases op with
    | lui =>
      have he := effect_setReg_nextPc s rd (uimm imm) len
      exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
    | auipc =>
      have he := effect_setReg_nextPc s rd (s.pc + uimm imm) len
      exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | jal rd imm =>
    have hal_t : aligned2 (s.pc + imm.signExtend 64) = true :=
      aligned2_add hal_pc (aligned2_sext (by decide) imm henc)
    simp only [execLen, semAt, Sem.run, Sem.jumpTo, Term.eval, Term.eval_pcPlus, hal_t, ↓reduceIte, Sem.apply]
    have he := effect_setReg s rd (s.pc + len) (s.pc + imm.signExtend 64)
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | jalr rd rs1 imm =>
    have hal_t : aligned2 ((s.reg rs1 + imm.signExtend 64) &&& ~~~1) = true :=
      aligned2_mask_not1 _
    simp only [execLen, semAt, Sem.run, Sem.jumpTo, Term.eval, Term.eval_pcPlus, Term.eval_addr,
      Op2.eval, ROp.eval, hal_t, ↓reduceIte, Sem.apply]
    have he := effect_setReg s rd (s.pc + len) ((s.reg rs1 + imm.signExtend 64) &&& ~~~1)
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | branch op rs1 rs2 imm =>
    have hal_t : aligned2 (s.pc + imm.signExtend 64) = true :=
      aligned2_add hal_pc (aligned2_sext (by decide) imm henc)
    simp only [execLen, semAt, Sem.run, Sem.jumpTo, Term.eval, Term.eval_pcPlus, hal_t, ↓reduceIte, Sem.apply, unpack]
    cases hcond : op.cond (s.reg rs1) (s.reg rs2) <;>
      exact ⟨hs_run, rfl, rfl, by simp [instrNextPc, unpack, hcond, State.nextPc, State.setPc],
        fun r => by simp [State.nextPc, State.setPc, State.reg], rfl⟩
  | load op rd rs1 imm =>
    have he := effect_setReg_nextPc s rd (op.load s.mem (s.reg rs1 + imm.signExtend 64)) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | store w rs1 rs2 imm =>
    simp only [execLen, semAt, Sem.run, Sem.apply, Term.eval, Term.eval_addr, State.nextPc, unpack]
    exact ⟨hs_run, trivial, trivial, rfl, fun r => by simp [State.reg], trivial⟩
  | mul op rd rs1 rs2 =>
    have he := effect_setReg_nextPc s rd (op.eval (s.reg rs1) (s.reg rs2)) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | mulw op rd rs1 rs2 =>
    have he := effect_setReg_nextPc s rd (op.eval (s.reg rs1) (s.reg rs2)) len
    exact ⟨he.2.2.2.2.2.trans hs_run, he.2.2.2.1, he.2.2.2.2.1, he.1, he.2.1, he.2.2.1⟩
  | fence =>
    simp only [execLen, semAt, Sem.run, Sem.apply, State.nextPc, unpack]
    exact ⟨hs_run, trivial, trivial, rfl, fun r => by simp [State.reg], trivial⟩
  | ecall => exact absurd rfl hnsys.1
  | ebreak => exact absurd rfl hnsys.2

/-- Match between `Gate.alu f.op vx voperand` (with `voperand = vy + f.imm`, `vy = 0` when `f.rs2 = 0`)
and `instrResult s len ins` for all ALU / M-multiply instructions! -/
theorem alu_matches_instrResult (s : State) (len : Word) (ins : Instr)
    (v : Nat → Word) (x y operand resW : Wire) (g : Net)
    (hres : resW = ((Gate.alu (unpack ins).op x operand).run g).1)
    (hsat : ((Gate.alu (unpack ins).op x operand).run g).2.circuit.Sat [] v)
    (henv : WireEnv v)
    (hx : v x = s.reg (unpack ins).rs1)
    (hy : v y = s.reg (unpack ins).rs2)
    (hop : v operand = v y + (unpack ins).imm) :
    match (generalizing := false) ins with
    | .rtype _ _ _ _ | .itype _ _ _ _ | .shiftiop _ _ _ _
    | .rtypew _ _ _ _ | .shiftiwop _ _ _ _ | .addiw _ _ _ =>
      v resW = instrResult s len ins
    | .mul (.mul) _ _ _ | .mul (.mulh) _ _ _ | .mul (.mulhsu) _ _ _ | .mul (.mulhu) _ _ _ =>
      v resW = instrResult s len ins
    | .mulw (.mulw) _ _ _ =>
      v resW = instrResult s len ins
    | _ => True := by
  have halu := (alu_spec (unpack ins).op x operand g).2 v hsat henv
  rw [← hres] at halu
  have hz0 : s.reg 0 = 0#64 := rfl
  cases ins with
  | rtype op rd rs1 rs2 =>
    have h1 := halu.1 op rfl
    simp [instrResult, unpack, hx, hy, hop] at h1 ⊢
    exact h1
  | rtypew op rd rs1 rs2 =>
    have h1 := halu.2.1 op rfl
    simp [instrResult, unpack, hx, hy, hop] at h1 ⊢
    exact h1
  | itype op rd rs1 imm =>
    have hvop : v operand = imm.signExtend 64 := by
      simp [unpack, hy, hz0] at hop; exact hop
    cases op <;> (
      have h1 := halu.1 _ rfl
      dsimp only; rw [h1, hx, hvop]
      rfl)
  | shiftiop op rd rs1 sh =>
    have hvop : v operand = sh.setWidth 64 := by
      simp [unpack, hy, hz0] at hop; exact hop
    have hex : (sh.setWidth 64).extractLsb' 0 6 = sh := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]; omega
    cases op <;> (
      have h1 := halu.1 _ rfl
      dsimp only; rw [h1, hx, hvop]
      simp [ROp.eval, SOp.eval, unpack, hex, instrResult])
  | shiftiwop op rd rs1 sh =>
    have hvop : v operand = sh.setWidth 64 := by
      simp [unpack, hy, hz0] at hop; exact hop
    have hex : (sh.setWidth 64).extractLsb' 0 5 = sh := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]; omega
    cases op <;> (
      have h1 := halu.2.1 _ rfl
      dsimp only; rw [h1, hx, hvop]
      simp [RWOp.eval, SOp.evalW, unpack, hex, instrResult])
  | addiw rd rs1 imm =>
    have hvop : v operand = imm.signExtend 64 := by
      simp [unpack, hy, hz0] at hop; exact hop
    have h1 := halu.2.1 .addw rfl
    dsimp only; rw [h1, hx, hvop]
    simp [RWOp.eval, addiwEval, instrResult, unpack, Arx.lo32_sext]
  | mul mo rd rs1 rs2 =>
    have hvop : v operand = s.reg rs2 := by simp [unpack, hy] at hop; exact hop
    cases mo with
    | mul    => dsimp only; rw [halu.2.2.1 rfl, hx, hvop]; rfl
    | mulh   => dsimp only; rw [halu.2.2.2.1 rfl, hx, hvop]; rfl
    | mulhsu => dsimp only; rw [halu.2.2.2.2.1 rfl, hx, hvop]; rfl
    | mulhu  => dsimp only; rw [halu.2.2.2.2.2.1 rfl, hx, hvop]; rfl
    | _ => trivial
  | mulw mwo rd rs1 rs2 =>
    have hvop : v operand = s.reg rs2 := by simp [unpack, hy] at hop; exact hop
    cases mwo with
    | mulw => dsimp only; rw [halu.2.2.2.2.2.2 rfl, hx, hvop]; rfl
    | _ => trivial
  | _ => trivial

/-! ## 5. `Superblock.compile` (`localStep`, `stretch`, `block`) Circuit-to-ISA Soundness -/

/-- Well-formedness of a superblock builder state `loc : Gate.Local` under wire valuation `v`. -/
structure LocalWF (v : Nat → Word) (loc : Gate.Local) : Prop where
  xs_size    : loc.xs.size = 32
  bases_size : loc.bases.size = 32
  x0_eq      : v loc.xs[0]! = 0#64
  bases_eq   : ∀ k < 32, (loc.bases[k]!).eval v = v loc.xs[k]!

theorem localWF_init {v : Nat → Word} (henv : WireEnv v) : LocalWF v {} := by
  have hs : Gate.regs.size = 32 := by simp [Gate.regs]
  refine ⟨hs, Array.size_map.trans hs, ?_, ?_⟩
  · change v Gate.regs[0]! = _
    rw [getElem!_pos _ _ (by omega)]
    simpa [Gate.regs, Gate.reg] using henv.zero_eq
  · intro k hk
    change ((Gate.regs.map (fun w => if w == Gate.zero then SymAddr.const 0 else .based w 0))[k]!).eval v = v Gate.regs[k]!
    rw [getElem!_pos _ _ (by simp [hs,hk]), Array.getElem_map, getElem!_pos _ _ (by omega)]
    split
    · rename_i h; rw [beq_iff_eq.mp h,henv.zero_eq]; rfl
    · simp [SymAddr.eval]

private theorem localUpdate_wf {v : Nat → Word} {loc : Gate.Local}
    (hwf : LocalWF v loc) (pc taken : Wire) (log : Gate.Buffer)
    (rd : Reg) (resW : Wire) (baseOpt : Option SymAddr)
    (hbase : ∀ b, baseOpt = some b → b.eval v = v resW) :
    let t0 : Gate.Local := {loc with pc, taken, log}
    let t1 : Gate.Local := if rd != 0 then
      {t0 with
        xs := t0.xs.set! rd.val resW
        bases := t0.bases.set! rd.val (baseOpt.getD (.based resW 0))}
    else t0
    LocalWF v t1 ∧
    (∀ r : Reg, v t1.xs[r.val]! = if r = rd ∧ r ≠ 0 then v resW else v loc.xs[r.val]!) := by
  intro t0 t1
  by_cases hrd : rd != 0
  · have hrd_ne : rd ≠ 0 := bne_iff_ne.1 hrd
    have hrd_val_ne : rd.val ≠ 0 := fun h => hrd_ne (Fin.ext h)
    have hrd_lt : rd.val < 32 := rd.isLt
    simp only [t1, hrd, ↓reduceIte]
    have hxs_sz : (t0.xs.set! rd.val resW).size = 32 := by simp [t0, Array.size_set!, hwf.xs_size]
    have hbs_sz : (t0.bases.set! rd.val (baseOpt.getD (.based resW 0))).size = 32 := by
      simp [t0, Array.size_set!, hwf.bases_size]
    have hget_xs : ∀ k < 32, (t0.xs.set! rd.val resW)[k]! = if k = rd.val then resW else loc.xs[k]! := by
      intro k hk
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ k (by simp [t0, hwf.xs_size, hk]),
          Array.getElem_setIfInBounds]
      split
      · rename_i heq; simp [heq]
      · rename_i hne; rw [if_neg (Ne.symm hne)]; exact (getElem!_pos loc.xs k (by rw [hwf.xs_size]; exact hk)).symm
    have hget_bs : ∀ k < 32, (t0.bases.set! rd.val (baseOpt.getD (.based resW 0)))[k]! =
        if k = rd.val then baseOpt.getD (.based resW 0) else loc.bases[k]! := by
      intro k hk
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ k (by simp [t0, hwf.bases_size, hk]),
          Array.getElem_setIfInBounds]
      split
      · rename_i heq; simp [heq]
      · rename_i hne; rw [if_neg (Ne.symm hne)]; exact (getElem!_pos loc.bases k (by rw [hwf.bases_size]; exact hk)).symm
    refine ⟨⟨hxs_sz, hbs_sz, ?_, ?_⟩, ?_⟩
    · rw [hget_xs 0 (by decide), if_neg hrd_val_ne.symm, hwf.x0_eq]
    · intro k hk
      rw [hget_bs k hk, hget_xs k hk]
      by_cases hk_rd : k = rd.val
      · rw [if_pos hk_rd, if_pos hk_rd]
        cases baseOpt with
        | none => simp [SymAddr.eval]
        | some b => exact hbase b rfl
      · rw [if_neg hk_rd, if_neg hk_rd]
        exact hwf.bases_eq k hk
    · intro r
      rw [hget_xs r.val r.isLt]
      by_cases hr : r = rd
      · subst hr; simp [hrd_ne]
      · have hval_ne : r.val ≠ rd.val := fun h => hr (Fin.ext h)
        simp [hr, hval_ne]
  · have hrd0 : rd = 0 := by cases h : rd != 0 <;> simp_all
    subst hrd0
    simp only [t1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨hwf.xs_size, hwf.bases_size, hwf.x0_eq, hwf.bases_eq⟩, fun r => by simp [t0]⟩

private theorem run_cond_local (P : Prop) [Decidable P] (a b : Gate.Local) (g : Net) :
    ((if P then pure a else pure b : Build Gate.Local).run g) = ((if P then a else b), g) := by
  split <;> rfl
private theorem local_ite_pc (P : Prop) [Decidable P] (a b : Gate.Local) :
    (if P then a else b).pc = (if P then a.pc else b.pc) := by split <;> rfl

private theorem local_ite_log (P : Prop) [Decidable P] (a b : Gate.Local) :
    (if P then a else b).log = (if P then a.log else b.log) := by split <;> rfl

private theorem local_ite_taken (P : Prop) [Decidable P] (a b : Gate.Local) :
    (if P then a else b).taken = (if P then a.taken else b.taken) := by split <;> rfl

set_option maxHeartbeats 1300000 in
/-- Pure circuit + memory specification of `Gate.localStep` (independent of ISA fetch, so ROM
disjointness propagates backwards from `flush` before forward ISA replay). -/
theorem localStep_circuit_spec (active : Wire) (loc : Gate.Local) (r : TextRow) (g : Net) :
    let p := (Gate.localStep active loc r).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word) (actB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = bit actB →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v p.2.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      c' ≤ memOps.length ∧
      (actB = false → c' = c ∧ M' = M) ∧
      (actB = true → LocalWF v loc → r.slow = false →
        LocalWF v p.1 ∧
        ((∀ q ∈ p.1.log, ∀ j < q.width.bytes, (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false) →
         (∀ q ∈ loc.log, ∀ j < q.width.bytes, (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false)) ∧
        (∀ s : State,
          s.pc = r.pc →
          (∀ reg : Reg, s.reg reg = v loc.xs[reg.val]!) →
          s.mem = symStoreMem M v v loc.log →
          v p.1.pc = instrNextPc s r.len r.ins ∧
          (∀ reg : Reg, v p.1.xs[reg.val]! =
            if reg = (unpack r.ins).rd ∧ reg ≠ 0 then instrResult s r.len r.ins else s.reg reg) ∧
          symStoreMem M' v v p.1.log = (match r.ins with
            | .store w _ _ _ => w.store s.mem (s.reg (unpack r.ins).rs1 + (unpack r.ins).imm) (s.reg (unpack r.ins).rs2)
            | _ => s.mem) ∧
          (∀ bop rs1 rs2 imm, r.ins = .branch bop rs1 rs2 imm →
            v p.1.taken = bit (bop.cond (s.reg rs1) (s.reg rs2))))) := by
  unfold Gate.localStep
  dsimp only
  let f := unpack r.ins
  let x := loc.xs[f.rs1.val]!
  let y := loc.xs[f.rs2.val]!
  let a := loc.bases[f.rs1.val]!.addConst f.imm
  obtain ⟨hs0, hv0⟩ := lit_spec r.fall g
  rcases h0 : (Gate.lit r.fall).run g with ⟨pcFall, g0⟩
  rw [h0] at hs0 hv0
  rw [Build.run_bind, h0]; dsimp only
  cases h_op : f.op with
  | branch bop =>
    obtain ⟨hs1, hv1⟩ := branch_spec bop x y g0
    rcases h1 : (Gate.branch bop x y).run g0 with ⟨tkW, g1⟩; rw [h1] at hs1 hv1
    rw [Build.run_bind, h1]; dsimp only
    obtain ⟨hs2, hv2⟩ := lit_spec r.target g1
    rcases h2 : (Gate.lit r.target).run g1 with ⟨tgtW, g2⟩; rw [h2] at hs2 hv2
    rw [Build.run_bind, h2]; dsimp only
    obtain ⟨hs3, hv3⟩ := mux_spec tkW tgtW pcFall g2
    rcases h3 : (Gate.mux tkW tgtW pcFall).run g2 with ⟨pcW, g3⟩; rw [h3] at hs3 hv3
    rw [Build.run_bind, h3]; dsimp only
    have hPure : PureSub g g3 := hs0.trans (hs1.trans (hs2.trans hs3))
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]
    refine ⟨hPure.toNetSub, hPure.text_eq, hPure.ins_eq, hPure.outs_eq,
      fun e memOps v actB hsat henv _ _ _ _ hc_le => ?_⟩
    rw [hPure.clock_eq]
    refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ hwf _ => ?_⟩
    obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcW tkW loc.log f.rd Gate.zero none (by simp)
    have hsat2 := hs3.sat hsat; have hsat1 := hs2.sat hsat2; have hsat0 := hs1.sat hsat1
    refine ⟨hwf', id, fun s hpc hregs hmem => ?_⟩
    have hbr_ins : ∃ rs1 rs2 imm, r.ins = .branch bop rs1 rs2 imm ∧ f = ⟨.branch bop, 0, rs1, rs2, imm.signExtend 64⟩ := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype op _ _ => cases op <;> simp at h_op
      case branch o a1 b1 im => subst h_op; exact ⟨a1, b1, im, rfl, by simp [f, unpack, hins]⟩
    obtain ⟨rs1, rs2, imm, hins, hf_eq⟩ := hbr_ins
    have htk : v tkW = bit (bop.cond (s.reg rs1) (s.reg rs2)) := by
      rw [hv1 v hsat1 henv]
      have hx_eq : v x = s.reg rs1 := by
        show v loc.xs[f.rs1.val]! = _; rw [hf_eq]; exact (hregs rs1).symm
      have hy_eq : v y = s.reg rs2 := by
        show v loc.xs[f.rs2.val]! = _; rw [hf_eq]; exact (hregs rs2).symm
      rw [hx_eq, hy_eq]
    have hpc_out : v pcW = instrNextPc s r.len r.ins := by
      rw [hv3 v (bop.cond (s.reg rs1) (s.reg rs2)) hsat henv.zero_eq htk,
          hv2 v hsat2 henv, hv0 v hsat0 henv, hins]
      simp [hins, instrNextPc, TextRow.target, TextRow.fall, unpack, hpc]
    have hrd0 : f.rd = 0 := by rw [hf_eq]
    refine ⟨hpc_out, fun reg => ?_, by simp [hins, hmem, hrd0], ?_⟩
    · have hr := hregs' reg
      rw [hrd0] at hr
      simpa [hins, unpack, hregs reg] using hr
    · intro bop' rs1' rs2' imm' hins'
      rw [hins] at hins'; injection hins' with h1 h2 h3 _
      subst h1 h2 h3
      exact htk
  | jal =>
    obtain ⟨hs1, hv1⟩ := lit_spec r.target g0
    rcases h1 : (Gate.lit r.target).run g0 with ⟨pcW, g1⟩; rw [h1] at hs1 hv1
    rw [Build.run_bind, h1]; dsimp only
    have hPure : PureSub g g1 := hs0.trans hs1
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]
    refine ⟨hPure.toNetSub, hPure.text_eq, hPure.ins_eq, hPure.outs_eq,
      fun e memOps v actB hsat henv _ _ _ _ hc_le => ?_⟩
    rw [hPure.clock_eq]
    refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ hwf _ => ?_⟩
    have hfall_val : v pcFall = r.fall := hv0 v (hs1.sat hsat) henv
    obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcW Gate.zero loc.log f.rd pcFall (some (.const r.fall))
      (fun b hb => by injection hb with hb; subst hb; exact hfall_val.symm)
    have hjal_ins : ∃ rd imm, r.ins = .jal rd imm := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype op _ _ => cases op <;> simp at h_op
      case jal rd im => exact ⟨rd, im, rfl⟩
    obtain ⟨rd, imm, hins⟩ := hjal_ins
    refine ⟨hwf', id, fun s hpc hregs hmem => ?_⟩
    refine ⟨?_, ?_, ?_, fun _ _ _ _ h => by rw [hins] at h; cases h⟩
    · rw [hv1 v hsat henv, hins]; simp [hins, instrNextPc, TextRow.target, unpack, hpc]
    · intro reg; rw [hregs' reg, hfall_val, hregs reg, hins]; simp [f, hins, instrResult, TextRow.fall, hpc]
    · rw [hins, hmem]
  | lui =>
    obtain ⟨hs1, hv1⟩ := lit_spec f.imm g0
    rcases h1 : (Gate.lit f.imm).run g0 with ⟨resW, g1⟩; rw [h1] at hs1 hv1
    rw [Build.run_bind, h1]; dsimp only
    have hPure : PureSub g g1 := hs0.trans hs1
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]
    refine ⟨hPure.toNetSub, hPure.text_eq, hPure.ins_eq, hPure.outs_eq,
      fun e memOps v actB hsat henv _ _ _ _ hc_le => ?_⟩
    rw [hPure.clock_eq]
    refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ hwf _ => ?_⟩
    have hres_val : v resW = f.imm := hv1 v hsat henv
    obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcFall Gate.zero loc.log f.rd resW (some (.const f.imm))
      (fun b hb => by injection hb with hb; subst hb; exact hres_val.symm)
    have hlui_ins : ∃ rd imm, r.ins = .utype .lui rd imm := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype uo rd im => cases uo <;> simp at h_op; exact ⟨rd, im, rfl⟩
    obtain ⟨rd, imm, hins⟩ := hlui_ins
    refine ⟨hwf', id, fun s hpc hregs hmem => ?_⟩
    refine ⟨?_, ?_, ?_, fun _ _ _ _ h => by rw [hins] at h; cases h⟩
    · rw [hv0 v (hs1.sat hsat) henv, hins]; simp [instrNextPc, TextRow.fall, hpc]
    · intro reg; rw [hregs' reg, hres_val, hregs reg, hins]; simp [hins, f, instrResult, unpack]
    · rw [hins, hmem]
  | auipc =>
    obtain ⟨hs1, hv1⟩ := lit_spec r.target g0
    rcases h1 : (Gate.lit r.target).run g0 with ⟨resW, g1⟩; rw [h1] at hs1 hv1
    rw [Build.run_bind, h1]; dsimp only
    have hPure : PureSub g g1 := hs0.trans hs1
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]
    refine ⟨hPure.toNetSub, hPure.text_eq, hPure.ins_eq, hPure.outs_eq,
      fun e memOps v actB hsat henv _ _ _ _ hc_le => ?_⟩
    rw [hPure.clock_eq]
    refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ hwf _ => ?_⟩
    have hres_val : v resW = r.target := hv1 v hsat henv
    obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcFall Gate.zero loc.log f.rd resW (some (.const r.target))
      (fun b hb => by injection hb with hb; subst hb; exact hres_val.symm)
    have haui_ins : ∃ rd imm, r.ins = .utype .auipc rd imm := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype uo rd im => cases uo <;> simp at h_op; exact ⟨rd, im, rfl⟩
    obtain ⟨rd, imm, hins⟩ := haui_ins
    refine ⟨hwf', id, fun s hpc hregs hmem => ?_⟩
    refine ⟨?_, ?_, ?_, fun _ _ _ _ h => by rw [hins] at h; cases h⟩
    · rw [hv0 v (hs1.sat hsat) henv, hins]; simp [instrNextPc, TextRow.fall, hpc]
    · intro reg; rw [hregs' reg, hres_val, hregs reg, hins]; simp [hins, f, instrResult, TextRow.target, unpack, hpc]
    · rw [hins, hmem]
  | load lop =>
    obtain ⟨hs1, htx1, hin1, hou1, hrel⟩ := reload_spec loc.log lop a active g0
    rcases h1 : (Gate.reload loc.log lop a active).run g0 with ⟨⟨valW, log1⟩, g1⟩
    rw [h1] at hs1 htx1 hin1 hou1 hrel
    rw [Build.run_bind, h1]; dsimp only
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]
    refine ⟨hs0.toNetSub.trans hs1,
      htx1.trans hs0.text_eq, hin1.trans hs0.ins_eq, hou1.trans hs0.outs_eq,
      fun e memOps v actB hsat henv hRom hMem hrun hact hc_le => ?_⟩
    obtain ⟨hc1_le, hdis, hon⟩ := hrel e memOps v actB hsat henv hRom hMem hrun hact
      (by rw [hs0.clock_eq]; exact hc_le)
    dsimp only at hc1_le hdis hon ⊢
    rw [hs0.clock_eq] at hdis hon
    refine ⟨hc1_le, hdis, fun hactT hwf _ => ?_⟩
    obtain ⟨hval_eq, hmem_eq, hrom_back⟩ := hon hactT
    obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcFall Gate.zero log1 f.rd valW none (by simp)
    have hld_ins : ∃ rd rs1 imm, r.ins = .load lop rd rs1 imm := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype op _ _ => cases op <;> simp at h_op
      case load o rd rs1 im => subst h_op; exact ⟨rd, rs1, im, rfl⟩
    obtain ⟨rd, rs1, imm, hins⟩ := hld_ins
    have ha_eval : a.eval v = v x + f.imm := by
      show ((loc.bases[f.rs1.val]!).addConst f.imm).eval v = v loc.xs[f.rs1.val]! + f.imm
      rw [SymAddr.eval_addConst, hwf.bases_eq f.rs1.val f.rs1.isLt]
    refine ⟨hwf', hrom_back, fun s hpc hregs hmem => ?_⟩
    refine ⟨?_, ?_, ?_, fun _ _ _ _ h => by rw [hins] at h; cases h⟩
    · rw [hv0 v (hs1.sat hsat) henv, hins]; simp [instrNextPc, TextRow.fall, hpc]
    · intro reg
      rw [hregs' reg, hval_eq, ha_eval, ← hmem, show v x = s.reg f.rs1 from (hregs f.rs1).symm, hregs reg, hins]
      simp [hins, f, instrResult, unpack] <;> rfl
    · rw [hmem_eq, ← hmem, hins]
  | store sw =>
    obtain ⟨hs1, htx1, hin1, hou1, hsp⟩ := spill_spec loc.log ⟨a, sw, y⟩ active g0
    rcases h1 : (Gate.spill loc.log ⟨a, sw, y⟩ active).run g0 with ⟨log1, g1⟩
    rw [h1] at hs1 htx1 hin1 hou1 hsp
    rw [Build.run_bind, h1]; dsimp only
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]
    refine ⟨hs0.toNetSub.trans hs1,
      htx1.trans hs0.text_eq, hin1.trans hs0.ins_eq, hou1.trans hs0.outs_eq,
      fun e memOps v actB hsat henv hRom hMem hrun hact hc_le => ?_⟩
    obtain ⟨hc1_le, hdis, hon⟩ := hsp e memOps v actB hsat henv hRom hMem hrun hact
      (by rw [hs0.clock_eq]; exact hc_le)
    dsimp only at hc1_le hdis hon ⊢
    rw [hs0.clock_eq] at hdis hon
    refine ⟨hc1_le, hdis, fun hactT hwf _ => ?_⟩
    obtain ⟨hmem_eq, hrom_back⟩ := hon hactT
    obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcFall Gate.zero log1 f.rd Gate.zero none (by simp)
    have hst_ins : ∃ rs1 rs2 imm, r.ins = .store sw rs1 rs2 imm := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype op _ _ => cases op <;> simp at h_op
      case store o rs1 rs2 im => subst h_op; exact ⟨rs1, rs2, im, rfl⟩
    obtain ⟨rs1, rs2, imm, hins⟩ := hst_ins
    have hrd0 : (unpack r.ins).rd = 0 := by simp [f, hins, unpack]
    have ha_eval : a.eval v = v x + f.imm := by
      show ((loc.bases[f.rs1.val]!).addConst f.imm).eval v = v loc.xs[f.rs1.val]! + f.imm
      rw [SymAddr.eval_addConst, hwf.bases_eq f.rs1.val f.rs1.isLt]
    simp only [f, hrd0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hwf' hregs' ⊢
    refine ⟨hwf', hrom_back, fun s hpc hregs hmem => ?_⟩
    refine ⟨?_, ?_, ?_, fun _ _ _ _ h => by rw [hins] at h; cases h⟩
    · rw [hv0 v (hs1.sat hsat) henv, hins]; simp [instrNextPc, TextRow.fall, hpc]
    · intro reg; simpa [hins, unpack, hregs reg] using hregs' reg
    · rw [hmem_eq, ha_eval, ← hmem, show v x = s.reg f.rs1 from (hregs f.rs1).symm,
          show v y = s.reg f.rs2 from (hregs f.rs2).symm, hins]
      simp [f, hins, unpack]
  | fence =>
    simp only [run_cond_local, local_ite_log, local_ite_pc, local_ite_taken, ite_self]

    refine ⟨hs0.toNetSub, hs0.text_eq, hs0.ins_eq, hs0.outs_eq,
      fun e memOps v actB hsat henv _ _ _ _ hc_le => ?_⟩
    rw [hs0.clock_eq]
    refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ hwf _ => ?_⟩
    have hfn_ins : r.ins = .fence := by
      cases hins : r.ins <;> simp [f, unpack, hins] at h_op
      case utype op _ _ => cases op <;> simp at h_op
      case fence => rfl
    have hrd0 : (unpack r.ins).rd = 0 := by simp [f, hfn_ins, unpack]
    simp only [hrd0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hwf.xs_size, hwf.bases_size, hwf.x0_eq, hwf.bases_eq⟩, id, fun s hpc hregs hmem => ?_⟩
    refine ⟨?_, ?_, by simp [hfn_ins, hmem], fun _ _ _ _ h => by rw [hfn_ins] at h; cases h⟩
    · rw [hv0 v hsat henv, hfn_ins]; simp [instrNextPc, TextRow.fall, hpc]
    · intro reg; simp [hfn_ins, unpack, (hregs reg).symm]
  | r ro | rw rwo | m mo | mw mwo | jalr | ecall | ebreak =>

    have hop_step : ∃ (opW : Wire) (g1 : Net),
        ((if f.imm == 0 then pure y else Gate.lit f.imm) : Build Wire).run g0 = (opW, g1) ∧
        PureSub g0 g1 ∧
        (∀ v : Nat → Word, g1.circuit.Sat [] v → WireEnv v → LocalWF v loc →
          v opW = (if f.imm = 0#64 then v y else f.imm)) := by
      by_cases himm0 : f.imm == 0
      · have heq0 : f.imm = 0#64 := beq_iff_eq.1 himm0
        refine ⟨y, g0, by simp only [himm0, ↓reduceIte, Build.run_pure], PureSub.refl g0, fun v _ _ _ => by simp [heq0]⟩
      · have hne0 : f.imm ≠ 0#64 := fun h => himm0 (beq_iff_eq.2 h)
        obtain ⟨hsL, hvL⟩ := lit_spec f.imm g0
        rcases hL : (Gate.lit f.imm).run g0 with ⟨wL, gL⟩; rw [hL] at hsL hvL
        refine ⟨wL, gL, by simp only [himm0, Bool.false_eq_true, ↓reduceIte, Build.run_pure, hL], hsL, fun v hsat henv _ => by simp [hne0, hvL v hsat henv]⟩
    obtain ⟨opW, g1, hop_run, hs1, hv1⟩ := hop_step
    obtain ⟨hs2, _⟩ := alu_spec f.op x opW g1
    rcases h2 : (Gate.alu f.op x opW).run g1 with ⟨resW, g2⟩
    have h2_fst : ((Gate.alu f.op x opW).run g1).1 = resW := by rw [h2]
    have h2_snd : ((Gate.alu f.op x opW).run g1).2 = g2 := by rw [h2]
    -- Show goal equals `(resOut, g2)`
    have hgoal_eq : ((do
        let operand ← if f.imm == 0 then pure y else Gate.lit f.imm
        let result ← Gate.alu f.op x operand
        let mut base : Option SymAddr := none
        if f.op == .r .add && f.rs2 == 0 then base := some a
        let mut t := {loc with pc := pcFall, taken := Gate.zero, log := loc.log}
        if f.rd != 0 then
          t := {t with
            xs := t.xs.set! f.rd.val result
            bases := t.bases.set! f.rd.val (base.getD (.based result 0))}
        return t) : Build Gate.Local).run g0 =
      (let base := if f.op == .r .add && f.rs2 == 0 then some a else none
       let t0 : Gate.Local := {loc with pc := pcFall, taken := Gate.zero, log := loc.log}
       let t1 : Gate.Local := if f.rd != 0 then
         {t0 with xs := t0.xs.set! f.rd.val resW, bases := t0.bases.set! f.rd.val (base.getD (.based resW 0))}
       else t0
       (t1, g2)) := by
      by_cases hb : (f.op == .r .add && f.rs2 == 0) = true <;>
        by_cases hr : (f.rd != 0) = true <;>
        by_cases hi : (f.imm == 0) = true <;>
        simp only [hi, Bool.false_eq_true, ↓reduceIte] at hop_run <;>
        simp only [Build.run_bind, hi, hb, hr, Bool.false_eq_true, ↓reduceIte, hop_run, h2, Build.run_pure]
    all_goals
      conv at hgoal_eq => lhs; rw [h_op]
      rw [hgoal_eq]
      simp only [local_ite_log, local_ite_pc, local_ite_taken, ite_self]
      have hPure : PureSub g g2 := hs0.trans (hs1.trans (h2_snd ▸ hs2))
      refine ⟨hPure.toNetSub, hPure.text_eq, hPure.ins_eq, hPure.outs_eq,
        fun e memOps v actB hsat henv _ _ _ _ hc_le => ?_⟩
      rw [hPure.clock_eq]
      refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ hwf hnslow => ?_⟩
      -- Note `r.slow = false` excludes `div/rem`, `jalr`, `ecall`, `ebreak`
      try (solve | simp [TextRow.slow, h_op, show unpack r.ins = f from rfl] at hnslow)
    all_goals
      have hsat1 : g1.circuit.Sat [] v := (h2_snd ▸ hs2).sat hsat
      have hsat0 : g0.circuit.Sat [] v := hs1.sat hsat1
      have hop_val : v opW = v y + f.imm := by
        rw [hv1 v hsat1 henv hwf]
        by_cases himm0 : f.imm = 0#64
        · simp [himm0]
        · have hrs2_0 : f.rs2 = 0 := by
            cases hins : r.ins <;> simp [f, unpack, hins] at himm0 h_op ⊢
          have hy0 : v y = 0#64 := by
            show v loc.xs[f.rs2.val]! = 0#64; rw [hrs2_0]; exact hwf.x0_eq
          simp [himm0, hy0]
      let baseOpt : Option SymAddr := if f.op == .r .add && f.rs2 == 0 then some a else none
      have hbase_ok : ∀ b, baseOpt = some b → b.eval v = v resW := by
        intro b hb
        by_cases hcond : (f.op == .r .add && f.rs2 == 0) = true
        · simp only [baseOpt, hcond, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have ha_ev : a.eval v = v x + f.imm := by
            show ((loc.bases[f.rs1.val]!).addConst f.imm).eval v = v loc.xs[f.rs1.val]! + f.imm
            rw [SymAddr.eval_addConst, hwf.bases_eq f.rs1.val f.rs1.isLt]
          have hadd_ev : v resW = v x + v opW := by
            have halu_r := (alu_spec f.op x opW g1).2 v (h2_snd.symm ▸ hsat) henv
            rw [h2_fst] at halu_r
            exact halu_r.1 .add hcond.1
          have hy0 : v y = 0#64 := by
            show v loc.xs[f.rs2.val]! = 0#64; rw [hcond.2]; exact hwf.x0_eq
          rw [ha_ev, hadd_ev, hop_val, hy0, BitVec.zero_add]
        · simp [baseOpt, hcond] at hb
      obtain ⟨hwf', hregs'⟩ := localUpdate_wf hwf pcFall Gate.zero loc.log f.rd resW baseOpt hbase_ok
      refine ⟨hwf', id, fun s hpc hregs hmem => ?_⟩
      have hmatch := alu_matches_instrResult s r.len r.ins v x y opW resW g1
        h2_fst.symm (by rw [h2_snd]; exact hsat)
        henv (hregs f.rs1).symm (hregs f.rs2).symm hop_val
      have hnot_br_st : (∀ bop rs1 rs2 imm, r.ins ≠ .branch bop rs1 rs2 imm) ∧
          (∀ sw rs1 rs2 imm, r.ins ≠ .store sw rs1 rs2 imm) ∧
          (∀ rd imm, r.ins ≠ .jal rd imm) ∧
          (∀ rd rs1 imm, r.ins ≠ .jalr rd rs1 imm) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro bop rs1 rs2 imm h; simp [f, unpack, h] at h_op
        · intro sw rs1 rs2 imm h; simp [f, unpack, h] at h_op
        · intro rd imm h; simp [f, unpack, h] at h_op
        · intro rd rs1 imm h; simp [f, unpack, h] at h_op
      have hres_eq : v resW = instrResult s r.len r.ins := by
        cases hins : r.ins with
        | rtype _ _ _ _ | itype _ _ _ _ | shiftiop _ _ _ _
        | rtypew _ _ _ _ | shiftiwop _ _ _ _ | addiw _ _ _ =>
          rw [hins] at hmatch; exact hmatch
        | mul mo _ _ _ =>
          cases mo <;> (try (solve | unfold TextRow.slow at hnslow; simp [hins, unpack] at hnslow))
          all_goals (rw [hins] at hmatch; exact hmatch)
        | mulw mwo _ _ _ =>
          cases mwo <;> (try (solve | unfold TextRow.slow at hnslow; simp [hins, unpack] at hnslow))
          all_goals (rw [hins] at hmatch; exact hmatch)
        | utype uo _ _ => cases uo <;> simp [f, unpack, hins] at h_op
        | jal _ _ | jalr _ _ _ | branch _ _ _ _ | load _ _ _ _ | store _ _ _ _ | fence | ecall | ebreak =>
          simp [f, unpack, hins] at h_op
      refine ⟨?_, ?_, ?_, fun bop rs1 rs2 imm h => absurd h (hnot_br_st.1 bop rs1 rs2 imm)⟩
      · rw [hv0 v hsat0 henv]
        cases hins : r.ins <;> try (solve | simp [f, unpack, hins] at h_op)
        all_goals simp [instrNextPc, TextRow.fall, hpc]
      · intro reg
        rw [hregs' reg, hres_eq, hregs reg]
      · rw [← hmem]
        cases hins : r.ins <;> try (solve | simp [f, unpack, hins] at h_op)
        all_goals rfl

/-! ### `stretch` (Loop of `localStep` + `flush`) -/

/-- Disabled `stretch` leaves the Twist clock unchanged. -/
theorem stretch_disabled_spec (active : Wire) (loc : Gate.Local) (rows : List TextRow) (g : Net) :
    let p := (Gate.stretch active loc rows).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = 0#64 →
      (v g.clock).toNat ≤ memOps.length →
      (v p.2.clock).toNat = (v g.clock).toNat := by
  have hloop : ∀ (rs : List TextRow) (cur : Gate.Local) (g0 : Net),
      let q := (forIn (m := Build) rs cur (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g0
      NetSub g0 q.2 ∧ q.2.text = g0.text ∧ q.2.ins = g0.ins ∧ q.2.outs = g0.outs ∧
      ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word),
        q.2.circuit.Sat [] v → WireEnv v →
        RomPortsOk e v q.2.rom.toList → MemPortsOk memOps v q.2.mem.toList →
        Arx.PortRun e.portKey e.imageByte memOps → v active = 0#64 →
        (v g0.clock).toNat ≤ memOps.length → (v q.2.clock).toNat = (v g0.clock).toNat := by
    intro rs
    induction rs with
    | nil =>
      intro cur g0
      exact ⟨NetSub.refl g0, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    | cons r tail ih =>
      intro cur g0
      obtain ⟨hs1, htx1, hin1, hou1, hst1⟩ := localStep_circuit_spec active cur r g0
      rcases h1 : (Gate.localStep active cur r).run g0 with ⟨cur1, g1⟩
      rw [h1] at hs1 htx1 hin1 hou1 hst1
      have hcons : (forIn (m := Build) (r :: tail) cur (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g0 =
          (forIn (m := Build) tail cur1 (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g1 := by
        simp only [List.forIn_cons, Build.run_bind, Build.run_map, h1]
      rw [hcons]
      obtain ⟨hs2, htx2, hin2, hou2, hst2⟩ := ih cur1 g1
      refine ⟨hs1.trans hs2, htx2.trans htx1, hin2.trans hin1, hou2.trans hou1,
        fun e memOps v hsat henv hRom hMem hrun hact0 hc_le => ?_⟩
      obtain ⟨hc1_le, hdis1, _⟩ := hst1 e memOps v false (hs2.sat hsat) henv
        (RomPortsOk.mono hs2.rom hRom) (MemPortsOk.mono hs2.mem hMem) hrun hact0 hc_le
      have hc1_eq : (v g1.clock).toNat = (v g0.clock).toNat := (hdis1 rfl).1
      exact (hst2 e memOps v hsat henv hRom hMem hrun hact0 hc1_le).trans hc1_eq
  unfold Gate.stretch
  dsimp only
  obtain ⟨hs1, htx1, hin1, hou1, hlp⟩ := hloop rows loc g
  have hbody_eq : (forIn (m := Build) rows loc (fun r __s => do
      let __x ← Gate.localStep active __s r
      return ForInStep.yield __x)) =
    (forIn (m := Build) rows loc (fun r t => ForInStep.yield <$> Gate.localStep active t r)) := rfl
  rw [hbody_eq]
  rcases h1 : (forIn (m := Build) rows loc (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g with ⟨locEnd, g1⟩
  rw [h1] at hs1 htx1 hin1 hou1 hlp
  rw [Build.run_bind, h1]; dsimp only
  obtain ⟨hs2, htx2, hin2, hou2, hfl⟩ := flush_spec locEnd.log active g1
  rcases h2 : (Gate.flush locEnd.log active).run g1 with ⟨_, g2⟩
  rw [h2] at hs2 htx2 hin2 hou2 hfl
  rw [Build.run_bind, h2]; simp only [Build.run_pure]
  refine ⟨hs1.trans hs2, htx2.trans htx1, hin2.trans hin1, hou2.trans hou1,
    fun e memOps v hsat henv hRom hMem hrun hact0 hc_le => ?_⟩
  have hc1_eq := hlp e memOps v (hs2.sat hsat) henv (RomPortsOk.mono hs2.rom hRom)
    (MemPortsOk.mono hs2.mem hMem) hrun hact0 hc_le
  obtain ⟨_, hdis2, _⟩ := hfl e memOps v false hsat henv hRom hMem hrun hact0 (by rw [hc1_eq]; exact hc_le)
  exact (hdis2 rfl).1.trans hc1_eq

/-- An enabled stretch propagates ROM preservation back from the flush and
simulates a sequence of ISA steps in program order. -/
private theorem stretch_loop_enabled_spec (active : Wire) :
    ∀ (rows : List TextRow) (loc : Gate.Local) (g0 : Net),
      let q := (forIn (m := Build) rows loc (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g0
      NetSub g0 q.2 ∧ q.2.text = g0.text ∧ q.2.ins = g0.ins ∧ q.2.outs = g0.outs ∧
      ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word),
        e.imageOk = true →
        q.2.circuit.Sat [] v → WireEnv v →
        RomPortsOk e v q.2.rom.toList → MemPortsOk memOps v q.2.mem.toList →
        Arx.PortRun e.portKey e.imageByte memOps →
        v active = 1#64 →
        (v g0.clock).toNat ≤ memOps.length →
        LocalWF v loc →
        (∀ r ∈ rows, r ∈ textOf e ∧ r.slow = false) →
        -- Backward ROM-disjointness across the whole loop.
        ((v q.2.clock).toNat ≤ memOps.length ∧
         LocalWF v q.1 ∧
         ((∀ d ∈ q.1.log, ∀ j < d.width.bytes, (e.romByte (d.addr.eval v + BitVec.ofNat 64 j)).isSome = false) →
          (∀ d ∈ loc.log, ∀ j < d.width.bytes, (e.romByte (d.addr.eval v + BitVec.ofNat 64 j)).isSome = false) ∧
          ∀ (s : State),
            s.status = .running →
            (∀ reg : Reg, s.reg reg = v loc.xs[reg.val]!) →
            s.mem = symStoreMem (Arx.portMem e.imageByte (memOps.take (v g0.clock).toNat)) v v loc.log →
            (∀ endPc, ArmChain e s.pc rows endPc →
              ∃ s' : State,
                (∀ k₀, runFrom rows.length k₀ s = (k₀ + rows.length, s')) ∧
                s'.status = .running ∧
                s'.pc = endPc ∧
                (rows ≠ [] → v q.1.pc = endPc) ∧
                (∀ reg : Reg, s'.reg reg = v q.1.xs[reg.val]!) ∧
                s'.mem = symStoreMem (Arx.portMem e.imageByte (memOps.take (v q.2.clock).toNat)) v v q.1.log ∧
                s'.input = s.input ∧ s'.output = s.output) ∧
            (∀ pre last, rows = pre ++ [last] → ArmChain e s.pc pre last.pc →
              ∃ s' : State,
                (∀ k₀, runFrom rows.length k₀ s = (k₀ + rows.length, s')) ∧
                s'.status = .running ∧
                s'.pc = v q.1.pc ∧
                (∀ reg : Reg, s'.reg reg = v q.1.xs[reg.val]!) ∧
                s'.mem = symStoreMem (Arx.portMem e.imageByte (memOps.take (v q.2.clock).toNat)) v v q.1.log ∧
                s'.input = s.input ∧ s'.output = s.output ∧
                (∀ bop rs1 rs2 imm, last.ins = .branch bop rs1 rs2 imm →
                  ∃ sBr : State,
                    s'.pc = (if bop.cond (sBr.reg rs1) (sBr.reg rs2) then last.target else last.fall) ∧
                    v q.1.taken = bit (bop.cond (sBr.reg rs1) (sBr.reg rs2))) ∧
                (∀ jimm, last.ins = .jal 0 jimm → s'.pc = last.target))))
  | [], loc, g0 => by
    refine ⟨NetSub.refl g0, rfl, rfl, rfl,
      fun _ _ _ _ _ _ _ _ _ _ hc_le hwf _ => ⟨hc_le, hwf, fun hrom_end => ⟨hrom_end, fun s hrun hregs hmem => ⟨?_, ?_⟩⟩⟩⟩
    · intro endPc hch
      subst hch
      exact ⟨s, fun _ => rfl, hrun, rfl, fun h => absurd rfl h, hregs, hmem, rfl, rfl⟩
    · intro pre last h; exfalso; have := congrArg List.length h; simp at this
  | r :: rs, loc, g0 => by
    obtain ⟨hs1, htx1, hin1, hou1, hst1⟩ := localStep_circuit_spec active loc r g0
    rcases h1 : (Gate.localStep active loc r).run g0 with ⟨loc1, g1⟩
    rw [h1] at hs1 htx1 hin1 hou1 hst1
    have hcons : (forIn (m := Build) (r :: rs) loc (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g0 =
        (forIn (m := Build) rs loc1 (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g1 := by
      simp only [List.forIn_cons, Build.run_bind, Build.run_map, h1]
    rw [hcons]
    obtain ⟨hs2, htx2, hin2, hou2, ih⟩ := stretch_loop_enabled_spec active rs loc1 g1
    refine ⟨hs1.trans hs2, htx2.trans htx1, hin2.trans hin1, hou2.trans hou1,
      fun e memOps v he hsat henv hRom hMem hrun hact1 hc_le hwf hrows => ?_⟩
    obtain ⟨hr_mem, hr_nslow⟩ := hrows r List.mem_cons_self
    obtain ⟨hc1_le, _, hon1⟩ := hst1 e memOps v true (hs2.sat hsat) henv
      (RomPortsOk.mono hs2.rom hRom) (MemPortsOk.mono hs2.mem hMem) hrun hact1 hc_le
    obtain ⟨hwf1, hrom_back1, hisa1⟩ := hon1 rfl hwf hr_nslow
    obtain ⟨hc2_le, hwf2, hback2⟩ := ih e memOps v he hsat henv hRom hMem hrun hact1 hc1_le hwf1
      (fun x hx => hrows x (List.mem_cons_of_mem _ hx))
    refine ⟨hc2_le, hwf2, fun hrom_end => ?_⟩
    obtain ⟨hrom_loc1, hisa2⟩ := hback2 hrom_end
    have hrom_loc0 := hrom_back1 hrom_loc1
    refine ⟨hrom_loc0, fun s hs_run hregs hmem => ?_⟩
    -- Helper executing the single step `r` from `s` when `s.pc = r.pc`.
    have step_r : s.pc = r.pc →
        (step s).status = .running ∧
        (step s).pc = v loc1.pc ∧
        (step s).pc = instrNextPc s r.len r.ins ∧
        (∀ reg : Reg, (step s).reg reg = v loc1.xs[reg.val]!) ∧
        (step s).mem = symStoreMem (Arx.portMem e.imageByte (memOps.take (v g1.clock).toNat)) v v loc1.log ∧
        (step s).input = s.input ∧ (step s).output = s.output ∧
        (∀ bop rs1 rs2 imm, r.ins = .branch bop rs1 rs2 imm →
          v loc1.taken = bit (bop.cond (s.reg rs1) (s.reg rs2))) := by
      intro hpc_r
      have hrom_s : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x := by
        rw [hmem]
        exact rom_eq_of_symStoreMem (rom_eq_of_portRun (v g0.clock).toNat hrun) hrom_loc0
      have hf_r : FetchedLen s r.ins r.len := fetchedLen_of_textOf he hr_mem hs_run hpc_r hrom_s
      have hr_props := textOf_mem_props he hr_mem
      have hnsys : r.ins ≠ .ecall ∧ r.ins ≠ .ebreak := by
        constructor <;> (intro hh; simp [TextRow.slow, hh, unpack] at hr_nslow)
      obtain ⟨hst_run, hst_in, hst_out, hst_pc, hst_regs, hst_mem⟩ :=
        step_non_system hf_r (hpc_r ▸ hr_props.1) hr_props.2.2.1 hnsys
      obtain ⟨hv_pc, hv_regs, hv_mem, hv_tk⟩ := hisa1 s hpc_r hregs hmem
      exact ⟨hst_run, hst_pc.trans hv_pc.symm, hst_pc,
        fun reg => (hst_regs reg).trans (hv_regs reg).symm,
        hst_mem.trans hv_mem.symm, hst_in, hst_out, hv_tk⟩
    refine ⟨?_, ?_⟩
    · intro endPc ⟨_, hr_pc, hr_lin, htail_ch⟩
      obtain ⟨hst_run, hst_pc_v, hst_pc_i, hst_regs, hst_mem, hst_in, hst_out, _⟩ := step_r hr_pc.symm
      have hfall_eq : (step s).pc = r.fall := by
        rw [hst_pc_i]
        cases hins : r.ins <;> try (solve | simp [TextRow.linear, hins, TextRow.slow, unpack] at hr_lin)
        all_goals simp [instrNextPc, TextRow.fall, ← hr_pc]
      obtain ⟨s', hrun_tail, hs'_run, hs'_pc, hv_end, hs'_regs, hs'_mem, hs'_in, hs'_out⟩ :=
        (hisa2 (step s) hst_run hst_regs hst_mem).1 endPc (hfall_eq ▸ htail_ch)
      refine ⟨s', fun k₀ => ?_, hs'_run, hs'_pc, fun _ => ?_, hs'_regs, hs'_mem,
        hs'_in.trans hst_in, hs'_out.trans hst_out⟩
      · simp only [List.length_cons, runFrom, hs_run]
        rw [hrun_tail (k₀ + 1)]
        exact Prod.ext (by omega) rfl
      · cases rs with
        | nil =>
          have hend : r.fall = endPc := htail_ch
          exact hst_pc_v.symm.trans (hfall_eq.trans hend)
        | cons r2 rs2 => exact hv_end (List.cons_ne_nil _ _)
    · intro pre last hsplit hpre_ch
      cases pre with
      | nil =>
        simp only [List.nil_append] at hsplit
        injection hsplit with hr_eq hrs_nil
        subst hr_eq hrs_nil
        have hpc_r : s.pc = r.pc := hpre_ch
        obtain ⟨hst_run, hst_pc_v, hst_pc_i, hst_regs, hst_mem, hst_in, hst_out, hv_tk⟩ := step_r hpc_r
        refine ⟨step s, fun k₀ => by simp [runFrom, hs_run], hst_run, hst_pc_v, hst_regs, hst_mem,
          hst_in, hst_out, fun bop rs1 rs2 imm hins => ⟨s, ?_, hv_tk bop rs1 rs2 imm hins⟩, ?_⟩
        · rw [hst_pc_i, hins]
          simp [hins, instrNextPc, TextRow.target, TextRow.fall, unpack, hpc_r]
        · intro jimm hins
          rw [hst_pc_i, hins]
          simp [hins, instrNextPc, TextRow.target, unpack, hpc_r]
      | cons p0 ps =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, rfl⟩ := hsplit
        obtain ⟨_, hr_pc, hr_lin, hps_ch⟩ := hpre_ch
        obtain ⟨hst_run, _, hst_pc_i, hst_regs, hst_mem, hst_in, hst_out, _⟩ := step_r hr_pc.symm
        have hfall_eq : (step s).pc = r.fall := by
          rw [hst_pc_i]
          cases hins : r.ins <;> try (solve | simp [TextRow.linear, hins, TextRow.slow, unpack] at hr_lin)
          all_goals simp [instrNextPc, TextRow.fall, ← hr_pc]
        obtain ⟨s', hrun_tail, hs'_run, hs'_pc, hs'_regs, hs'_mem, hs'_in, hs'_out, hbr_info, hjal_info⟩ :=
          (hisa2 (step s) hst_run hst_regs hst_mem).2 ps last rfl (hfall_eq ▸ hps_ch)
        refine ⟨s', fun k₀ => ?_, hs'_run, hs'_pc, hs'_regs, hs'_mem,
          hs'_in.trans hst_in, hs'_out.trans hst_out, hbr_info, hjal_info⟩
        simp only [List.length_cons, runFrom, hs_run]
        rw [hrun_tail (k₀ + 1)]
        exact Prod.ext (by omega) rfl

theorem stretch_enabled_spec (active : Wire) (loc : Gate.Local) (rows : List TextRow) (g : Net) :
    let p := (Gate.stretch active loc rows).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    p.1.log = [] ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word),
      e.imageOk = true →
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList → MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = 1#64 →
      (v g.clock).toNat ≤ memOps.length →
      LocalWF v loc → loc.log = [] →
      (∀ r ∈ rows, r ∈ textOf e ∧ r.slow = false) →
      (v p.2.clock).toNat ≤ memOps.length ∧
      LocalWF v p.1 ∧
      ∀ (s : State),
        s.status = .running →
        (∀ reg : Reg, s.reg reg = v loc.xs[reg.val]!) →
        s.mem = Arx.portMem e.imageByte (memOps.take (v g.clock).toNat) →
        (∀ endPc, ArmChain e s.pc rows endPc →
          ∃ s' : State,
            (∀ k₀, runFrom rows.length k₀ s = (k₀ + rows.length, s')) ∧
            s'.status = .running ∧
            s'.pc = endPc ∧
            (∀ reg : Reg, s'.reg reg = v p.1.xs[reg.val]!) ∧
            s'.mem = Arx.portMem e.imageByte (memOps.take (v p.2.clock).toNat) ∧
            s'.input = s.input ∧ s'.output = s.output) ∧
        (∀ pre last, rows = pre ++ [last] → ArmChain e s.pc pre last.pc →
          ∃ s' : State,
            (∀ k₀, runFrom rows.length k₀ s = (k₀ + rows.length, s')) ∧
            s'.status = .running ∧
            s'.pc = v p.1.pc ∧
            (∀ reg : Reg, s'.reg reg = v p.1.xs[reg.val]!) ∧
            s'.mem = Arx.portMem e.imageByte (memOps.take (v p.2.clock).toNat) ∧
            s'.input = s.input ∧ s'.output = s.output ∧
            (∀ bop rs1 rs2 imm, last.ins = .branch bop rs1 rs2 imm →
              ∃ condB : Bool,
                s'.pc = (if condB then last.target else last.fall) ∧
                v p.1.taken = bit condB) ∧
            (∀ jimm, last.ins = .jal 0 jimm → s'.pc = last.target)) := by
  unfold Gate.stretch
  dsimp only
  have hbody_eq : (forIn (m := Build) rows loc (fun r __s => do
      let __x ← Gate.localStep active __s r
      return ForInStep.yield __x)) =
    (forIn (m := Build) rows loc (fun r t => ForInStep.yield <$> Gate.localStep active t r)) := rfl
  rw [hbody_eq]
  obtain ⟨hs1, htx1, hin1, hou1, hlp⟩ := stretch_loop_enabled_spec active rows loc g
  rcases h1 : (forIn (m := Build) rows loc (fun r t => ForInStep.yield <$> Gate.localStep active t r)).run g with ⟨locEnd, g1⟩
  rw [h1] at hs1 htx1 hin1 hou1 hlp
  rw [Build.run_bind, h1]; dsimp only
  obtain ⟨hs2, htx2, hin2, hou2, hfl⟩ := flush_spec locEnd.log active g1
  rcases h2 : (Gate.flush locEnd.log active).run g1 with ⟨_, g2⟩
  rw [h2] at hs2 htx2 hin2 hou2 hfl
  rw [Build.run_bind, h2]; simp only [Build.run_pure]
  refine ⟨hs1.trans hs2, htx2.trans htx1, hin2.trans hin1, hou2.trans hou1, trivial,
    fun e memOps v he hsat henv hRom hMem hrun hact1 hc_le hwf hlog0 hrows => ?_⟩
  obtain ⟨hc1_le, hwfEnd, hback⟩ := hlp e memOps v he (hs2.sat hsat) henv
    (RomPortsOk.mono hs2.rom hRom) (MemPortsOk.mono hs2.mem hMem) hrun hact1 hc_le hwf hrows
  obtain ⟨hc2_le, _, hon2⟩ := hfl e memOps v true hsat henv hRom hMem hrun hact1 hc1_le
  obtain ⟨hm2_eq, hromEnd⟩ := hon2 rfl
  obtain ⟨_, hisa⟩ := hback hromEnd
  have hwfOut : LocalWF v {locEnd with log := []} :=
    ⟨hwfEnd.xs_size, hwfEnd.bases_size, hwfEnd.x0_eq, hwfEnd.bases_eq⟩
  refine ⟨hc2_le, hwfOut, fun s hs_run hregs hmem => ?_⟩
  have hmem0 : s.mem = symStoreMem (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) v v loc.log := by
    rw [hlog0]; exact hmem
  obtain ⟨hArm, hPreLast⟩ := hisa s hs_run hregs hmem0
  refine ⟨fun endPc hch => ?_, fun pre last hsp hch => ?_⟩
  · obtain ⟨s', hrun', hst', hpc', _, hreg', hmem', hin', hout'⟩ := hArm endPc hch
    exact ⟨s', hrun', hst', hpc', (fun reg => hreg' reg), hmem'.trans hm2_eq.symm, hin', hout'⟩
  · obtain ⟨s', hrun', hst', hpc', hreg', hmem', hin', hout', hbr', hjal'⟩ := hPreLast pre last hsp hch
    refine ⟨s', hrun', hst', hpc', (fun reg => hreg' reg), hmem'.trans hm2_eq.symm, hin', hout', ?_, hjal'⟩
    intro bop rs1 rs2 imm hins
    obtain ⟨sBr, hpc_br, htk_br⟩ := hbr' bop rs1 rs2 imm hins
    exact ⟨bop.cond (sBr.reg rs1) (sBr.reg rs2), hpc_br, htk_br⟩

private theorem armChain_rows_ok {e : Elf} :
    ∀ {pc endPc : Word} {rows : List TextRow},
      ArmChain e pc rows endPc → ∀ r ∈ rows, r ∈ textOf e ∧ r.slow = false
  | _, _, [], _, _, hr => nomatch hr
  | _, _, r0 :: rs, ⟨hr0, _, hlin0, htail⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨hr0, TextRow.not_slow_of_linear hlin0⟩
    · exact armChain_rows_ok htail r hr

private theorem muxRegs_loop_spec (takeRight : Wire) (rxs lxs : Array Wire) :
    ∀ (rs : List Nat) (xs : Array Wire) (g : Net),
      xs.size = 32 →
      let p := (forIn (m := Build) rs xs (fun i cur => do
        let m ← Gate.mux takeRight rxs[i]! lxs[i]!
        return ForInStep.yield (cur.set! i m))).run g
      PureSub g p.2 ∧ p.1.size = 32 ∧
      ∀ (v : Nat → Word) (cB : Bool),
        p.2.circuit.Sat [] v → v Gate.zero = 0#64 → v takeRight = bit cB →
        (∀ k < 32, k ∉ rs → p.1[k]! = xs[k]!) ∧
        (∀ k ∈ rs, k < 32 → v p.1[k]! = if cB then v rxs[k]! else v lxs[k]!)
  | [], xs, g, hsz =>
    ⟨PureSub.refl g, hsz, fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ h => nomatch h⟩⟩
  | i :: rs, xs, g, hsz => by
    obtain ⟨hs1, hv1⟩ := mux_spec takeRight rxs[i]! lxs[i]! g
    rcases h1 : (Gate.mux takeRight rxs[i]! lxs[i]!).run g with ⟨mw, g1⟩
    rw [h1] at hs1 hv1
    have hcons : (forIn (m := Build) (i :: rs) xs (fun i cur => do
        let m ← Gate.mux takeRight rxs[i]! lxs[i]!
        return ForInStep.yield (cur.set! i m))).run g =
      (forIn (m := Build) rs (xs.set! i mw) (fun i cur => do
        let m ← Gate.mux takeRight rxs[i]! lxs[i]!
        return ForInStep.yield (cur.set! i m))).run g1 := by
      simp only [List.forIn_cons, Build.run_bind, h1]; rfl
    rw [hcons]
    have hsz1 : (xs.set! i mw).size = 32 := by simp [Array.size_set!, hsz]
    obtain ⟨hs2, hsz2, hv2⟩ := muxRegs_loop_spec takeRight rxs lxs rs (xs.set! i mw) g1 hsz1
    refine ⟨hs1.trans hs2, hsz2, fun v cB hsat hz htk => ?_⟩
    obtain ⟨hkeep, hset⟩ := hv2 v cB hsat hz htk
    have hget_set : ∀ k < 32, (xs.set! i mw)[k]! = if k = i then mw else xs[k]! := by
      intro k hk
      by_cases hi32 : i < 32
      · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ k (by simp [hsz, hk]),
            Array.getElem_setIfInBounds]
        split
        · rename_i heq; simp [heq]
        · rename_i hne; rw [if_neg (Ne.symm hne)]; exact (getElem!_pos xs k (by rw [hsz]; exact hk)).symm
      · have hne : k ≠ i := by omega
        rw [if_neg hne, Array.set!_eq_setIfInBounds]
        have hout : ¬ (i < xs.size) := by rw [hsz]; exact hi32
        simp [Array.setIfInBounds, hout]
    refine ⟨fun k hk32 hnot => ?_, fun k hk_in hk32 => ?_⟩
    · have hnot_i : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot_rs : k ∉ rs := fun h => hnot (List.mem_cons_of_mem _ h)
      rw [hkeep k hk32 hnot_rs, hget_set k hk32, if_neg hnot_i]
    · by_cases hk_rs : k ∈ rs
      · exact hset k hk_rs hk32
      · rcases List.mem_cons.1 hk_in with rfl | h
        · rw [hkeep k hk32 hk_rs, hget_set k hk32, if_pos rfl]
          exact hv1 v cB (hs2.sat hsat) hz htk
        · exact absurd h hk_rs

theorem runFrom_add_of_running : ∀ (n₁ n₂ k₀ : Nat) (s : State),
    (runFrom n₁ k₀ s).2.status = .running →
    runFrom (n₁ + n₂) k₀ s = runFrom n₂ (runFrom n₁ k₀ s).1 (runFrom n₁ k₀ s).2
  | 0, _, _, _, _ => by simp [Nat.zero_add, runFrom]
  | n₁ + 1, n₂, k₀, s, hrun => by
    cases hs : s.status with
    | running =>
      simp only [Nat.succ_add, runFrom, hs] at hrun ⊢
      exact runFrom_add_of_running n₁ n₂ (k₀ + 1) (step s) hrun
    | halted _ => simp [runFrom, hs] at hrun
    | fault _ => simp [runFrom, hs] at hrun

private theorem initLocal_xs_reg (r : Reg) :
    ({} : Gate.Local).xs[r.val]! = Gate.reg r.val := by
  change Gate.regs[r.val]! = _
  rw [getElem!_pos _ _ (by simp [Gate.regs, r.isLt])]
  simp [Gate.regs]

/-- Every active compiled superblock in the partition advances the ISA by
at least one instruction. The resulting registers, memory and PC agree with
the output wires. No I/O is consumed and the instruction stream remains live. -/
theorem superblock_compile_sound {e : Elf} {b : Superblock} {memOps : List Arx.PW}
    {v : Nat → Word} {s : State}
    (he : e.imageOk = true)
    (hb : b ∈ (blocksOf e.entry.toBitVec (textOf e)).toList)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hsat : b.compile.circuit.Sat [] v)
    (hen : v Gate.en = 1#64)
    (hRom : RomPortsOk e v b.compile.rom.toList)
    (hMem : MemPortsOk memOps v b.compile.mem.toList)
    (hc_le : (v 34).toNat ≤ memOps.length)
    (hs_run : s.status = .running)
    (hs_pc : s.pc = v 1)
    (hs_regs : ∀ r : Reg, r ≠ 0 → s.reg r = v (Gate.reg r.val))
    (hs_mem : s.mem = Arx.portMem e.imageByte (memOps.take (v 34).toNat)) :
    v 37 = 0#64 ∧
    v 39 = 1#64 ∧ v 78 = 0#64 ∧ v 79 = 0#64 ∧ v 80 = 0#64 ∧
    (v 72).toNat = (v 33).toNat + 1 ∧
    (v 73).toNat ≤ memOps.length ∧
    (v 74).toNat = (v 35).toNat ∧
    (v 75).toNat = (v 36).toNat ∧
    v 76 = 0#64 ∧
    v 77 = v 38 ∧
    ∃ (kSteps : Nat) (s' : State),
      1 ≤ kSteps ∧
      (∀ k₀, runFrom kSteps k₀ s = (k₀ + kSteps, s')) ∧
      s'.status = .running ∧
      s'.pc = v 40 ∧
      (∀ r : Reg, r ≠ 0 → s'.reg r = v (40 + r.val)) ∧
      s'.mem = Arx.portMem e.imageByte (memOps.take (v 73).toNat) ∧
      s'.input = s.input ∧
      s'.output = s.output := by
  obtain ⟨pre, last, hbody_eq, hpre_ch, hlast_mem, hlast_nslow, hfork_wf⟩ :=
    blocksOf_mem_spec e e.entry.toBitVec b hb
  have hbody_pos : 1 ≤ b.body.length := by rw [hbody_eq, List.length_append]; simp
  unfold Superblock.compile at hsat hRom hMem
  unfold Gate.block at hsat hRom hMem
  obtain ⟨hs_st, hv_st⟩ := start_spec
  rw [Build.run_bind] at hsat hRom hMem
  rcases h0 : Gate.start.run {} with ⟨_, g0⟩; rw [h0] at hs_st hv_st hsat hRom hMem
  dsimp only at hsat hRom hMem
  obtain ⟨hs_l1, hv_l1⟩ := lit_spec b.leader g0
  rw [Build.run_bind] at hsat hRom hMem
  rcases h1 : (Gate.lit b.leader).run g0 with ⟨leadW, g1⟩; rw [h1] at hs_l1 hv_l1 hsat hRom hMem
  dsimp only at hsat hRom hMem
  obtain ⟨hs_s1, hv_s1⟩ := same_spec 1 leadW g1
  rw [Build.run_bind] at hsat hRom hMem
  rcases h2 : (Gate.same 1 leadW).run g1 with ⟨_, g2⟩; rw [h2] at hs_s1 hv_s1 hsat hRom hMem
  dsimp only at hsat hRom hMem
  obtain ⟨hs_s37, hv_s37⟩ := same_spec 37 Gate.zero g2
  rw [Build.run_bind] at hsat hRom hMem
  rcases h3 : (Gate.same 37 Gate.zero).run g2 with ⟨_, g3⟩; rw [h3] at hs_s37 hv_s37 hsat hRom hMem
  dsimp only at hsat hRom hMem
  have hPre3 : PureSub {} g3 := hs_st.trans (hs_l1.trans (hs_s1.trans hs_s37))
  obtain ⟨hs_body, _, _, _, hlog_body, hbody_fn⟩ := stretch_enabled_spec Gate.en {} b.body g3
  rw [Build.run_bind] at hsat hRom hMem
  rcases h4 : (Gate.stretch Gate.en {} b.body).run g3 with ⟨sLoc, g4⟩
  rw [h4] at hs_body hlog_body hbody_fn hsat hRom hMem
  dsimp only at hsat hRom hMem
  have hbody_rows : ∀ r ∈ b.body, r ∈ textOf e ∧ r.slow = false := by
    intro r hr; rw [hbody_eq] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact armChain_rows_ok hpre_ch r hr
    · rcases List.mem_singleton.1 hr with rfl; exact ⟨hlast_mem, hlast_nslow⟩
  cases hfk : b.fork with
  | none =>
    rw [hfk] at hsat hRom hMem
    dsimp only at hsat hRom hMem
    obtain ⟨hs_fin, hv_fin⟩ := finish_spec sLoc.pc sLoc.xs Gate.zero Gate.zero Gate.zero Gate.zero Gate.zero g4
    have hsat4 : g4.circuit.Sat [] v := hs_fin.sat hsat
    have hsat3 : g3.circuit.Sat [] v := hs_body.sat hsat4
    have hsat2 : g2.circuit.Sat [] v := hs_s37.sat hsat3
    have hsat1 : g1.circuit.Sat [] v := hs_s1.sat hsat2
    have hsat0 : g0.circuit.Sat [] v := hs_l1.sat hsat1
    have henv : WireEnv v := hv_st v hsat0 hen
    have hv1_eq : v 1 = b.leader := (hv_s1 v hsat2).trans (hv_l1 v hsat1 henv)
    have hv37_eq : v 37 = 0#64 := (hv_s37 v hsat3).trans henv.zero_eq
    have hregs_init : ∀ reg : Reg, s.reg reg = v ({} : Gate.Local).xs[reg.val]! := by
      intro reg
      by_cases hr0 : reg = 0
      · subst hr0; exact (localWF_init henv).x0_eq.symm
      · rw [initLocal_xs_reg reg]; exact hs_regs reg hr0
    have hclk3 : g3.clock = 34 := hPre3.clock_eq
    obtain ⟨hc4_le, _, hisa_body⟩ := hbody_fn e memOps v he hsat4 henv
      (hs_fin.rom_eq ▸ hRom) (hs_fin.mem_eq ▸ hMem) hrun henv.en_eq (by rw [hclk3]; exact hc_le)
      (localWF_init henv) rfl hbody_rows
    obtain ⟨s', hrun', hs'_run, hs'_pc, hs'_regs, hs'_mem, hs'_in, hs'_out, _, _⟩ :=
      (hisa_body s hs_run hregs_init (by rw [hclk3]; exact hs_mem)).2 pre last hbody_eq (hs_pc.trans hv1_eq ▸ hpre_ch)
    obtain ⟨h39, h40, hregs_fin, h72, h73, h74, h75, h76, h77, h78, h79, h80⟩ :=
      hv_fin v false false false hsat henv henv.zero_eq henv.zero_eq henv.zero_eq
    refine ⟨hv37_eq, h39, h78, h79.trans henv.zero_eq, h80, h72, by rw [h73]; exact hc4_le,
      by simpa using h74, by simpa using h75, h76.trans henv.zero_eq, h77,
      b.body.length, s', hbody_pos, hrun', hs'_run, hs'_pc.trans h40.symm, ?_, ?_, hs'_in, hs'_out⟩
    · intro r hr0
      have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
      rw [hs'_regs r, ← hregs_fin r.val hr1 r.isLt]
    · rw [h73]; exact hs'_mem
  | some d =>
    rw [hfk] at hsat hRom hMem
    dsimp only at hsat hRom hMem
    obtain ⟨hs_tk, hv_tk⟩ := band_spec Gate.en sLoc.taken g4
    rw [Build.run_bind] at hsat hRom hMem
    rcases h5 : (Gate.band Gate.en sLoc.taken).run g4 with ⟨takeRight, g5⟩
    rw [h5] at hs_tk hv_tk hsat hRom hMem; dsimp only at hsat hRom hMem
    let tkAct : Frame → Frame := fun f => {f with taken := f.atW takeRight == 1}
    have hs_act := act_sub tkAct g5
    rw [Build.run_bind] at hsat hRom hMem
    rcases h6 : (Gate.act tkAct).run g5 with ⟨_, g6⟩
    rw [h6] at hs_act hsat hRom hMem; dsimp only at hsat hRom hMem
    obtain ⟨hs_inv, hv_inv⟩ := inv_spec takeRight g6
    rw [Build.run_bind] at hsat hRom hMem
    rcases h7 : (Gate.inv takeRight).run g6 with ⟨invTake, g7⟩
    rw [h7] at hs_inv hv_inv hsat hRom hMem; dsimp only at hsat hRom hMem
    have hL_en := stretch_enabled_spec invTake sLoc d.left g7
    have hL_dis := stretch_disabled_spec invTake sLoc d.left g7
    rw [Build.run_bind] at hsat hRom hMem
    rcases h8 : (Gate.stretch invTake sLoc d.left).run g7 with ⟨lLoc, g8⟩
    rw [h8] at hL_en hL_dis hsat hRom hMem; dsimp only at hsat hRom hMem
    have hR_en := stretch_enabled_spec takeRight sLoc d.right g8
    have hR_dis := stretch_disabled_spec takeRight sLoc d.right g8
    rw [Build.run_bind] at hsat hRom hMem
    rcases h9 : (Gate.stretch takeRight sLoc d.right).run g8 with ⟨rLoc, g9⟩
    rw [h9] at hR_en hR_dis hsat hRom hMem; dsimp only at hsat hRom hMem
    have hr31 : ([1:32] : Std.Legacy.Range).size = 31 := rfl
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hr31, Build.run_bind] at hsat hRom hMem
    obtain ⟨hs_mux, _, hv_mux⟩ := muxRegs_loop_spec takeRight rLoc.xs lLoc.xs (List.range' 1 31) Gate.regs g9 (by simp [Gate.regs])
    rcases h10 : (forIn (m := Build) (List.range' 1 31) Gate.regs (fun i cur => do
      let m ← Gate.mux takeRight rLoc.xs[i]! lLoc.xs[i]!
      return ForInStep.yield (cur.set! i m))).run g9 with ⟨xsOut, g10⟩
    rw [h10] at hs_mux hv_mux hsat hRom hMem; dsimp only at hsat hRom hMem
    obtain ⟨hs_jp, hv_jp⟩ := lit_spec d.joinPc g10
    rw [Build.run_bind] at hsat hRom hMem
    rcases h11 : (Gate.lit d.joinPc).run g10 with ⟨jpW, g11⟩
    rw [h11] at hs_jp hv_jp hsat hRom hMem; dsimp only at hsat hRom hMem
    obtain ⟨hs_fin, hv_fin⟩ := finish_spec jpW xsOut Gate.zero Gate.zero Gate.zero Gate.zero Gate.zero g11
    have hPost9 : PureSub g9 ((Gate.finish jpW xsOut Gate.zero Gate.zero Gate.zero Gate.zero Gate.zero).run g11).2 :=
      hs_mux.trans (hs_jp.trans hs_fin)
    have hMid47 : PureSub g4 g7 := hs_tk.trans (hs_act.trans hs_inv)
    have hsat11 : g11.circuit.Sat [] v := hs_fin.sat hsat
    have hsat10 : g10.circuit.Sat [] v := hs_jp.sat hsat11
    have hsat9  : g9.circuit.Sat [] v := hs_mux.sat hsat10
    have hsat8  : g8.circuit.Sat [] v := hR_en.1.sat hsat9
    have hsat7  : g7.circuit.Sat [] v := hL_en.1.sat hsat8
    have hsat6  : g6.circuit.Sat [] v := hs_inv.sat hsat7
    have hsat4  : g4.circuit.Sat [] v := hMid47.sat hsat7
    have hsat3  : g3.circuit.Sat [] v := hs_body.sat hsat4
    have hsat2  : g2.circuit.Sat [] v := hs_s37.sat hsat3
    have hsat1  : g1.circuit.Sat [] v := hs_s1.sat hsat2
    have hsat0  : g0.circuit.Sat [] v := hs_l1.sat hsat1
    have henv : WireEnv v := hv_st v hsat0 hen
    have hv1_eq : v 1 = b.leader := (hv_s1 v hsat2).trans (hv_l1 v hsat1 henv)
    have hv37_eq : v 37 = 0#64 := (hv_s37 v hsat3).trans henv.zero_eq
    have hregs_init : ∀ reg : Reg, s.reg reg = v ({} : Gate.Local).xs[reg.val]! := by
      intro reg
      by_cases hr0 : reg = 0
      · subst hr0; exact (localWF_init henv).x0_eq.symm
      · rw [initLocal_xs_reg reg]; exact hs_regs reg hr0
    have hRom9 : RomPortsOk e v g9.rom.toList := hPost9.rom_eq ▸ hRom
    have hMem9 : MemPortsOk memOps v g9.mem.toList := hPost9.mem_eq ▸ hMem
    have hRom8 : RomPortsOk e v g8.rom.toList := RomPortsOk.mono hR_en.1.rom hRom9
    have hMem8 : MemPortsOk memOps v g8.mem.toList := MemPortsOk.mono hR_en.1.mem hMem9
    have hRom4 : RomPortsOk e v g4.rom.toList := hMid47.rom_eq ▸ RomPortsOk.mono hL_en.1.rom hRom8
    have hMem4 : MemPortsOk memOps v g4.mem.toList := hMid47.mem_eq ▸ MemPortsOk.mono hL_en.1.mem hMem8
    have hclk3 : g3.clock = 34 := hPre3.clock_eq
    obtain ⟨hc4_le, hwf_sLoc, hisa_body⟩ := hbody_fn e memOps v he hsat4 henv
      hRom4 hMem4 hrun henv.en_eq (by rw [hclk3]; exact hc_le) (localWF_init henv) rfl hbody_rows
    obtain ⟨sMid, hrun_body, hsMid_run, hsMid_pc, hsMid_regs, hsMid_mem, hsMid_in, hsMid_out, hbr_mid, _⟩ :=
      (hisa_body s hs_run hregs_init (by rw [hclk3]; exact hs_mem)).2 pre last hbody_eq (hs_pc.trans hv1_eq ▸ hpre_ch)
    obtain ⟨⟨bop, rs1, rs2, imm, hlast_br⟩, hdiam_arms⟩ := hfork_wf d hfk
    obtain ⟨condB, hsMid_pc_br, hv_taken⟩ := hbr_mid bop rs1 rs2 imm hlast_br
    have hv_tk_eq : v takeRight = bit condB := by
      rw [hv_tk v (hs_act.sat (hs_inv.sat hsat7)), henv.en_eq, hv_taken]
      cases condB <;> rfl
    have hv_inv_eq : v invTake = bit (!condB) := by
      rw [hv_inv v hsat7 henv.en_eq, hv_tk_eq]; cases condB <;> rfl
    have hleft_rows : ∀ r ∈ d.left, r ∈ textOf e ∧ r.slow = false := by
      rcases hdiam_arms with ⟨preL, lastJ, jimm, hL_eq, hJ_mem, hJ_ins, _, hpreL_ch, _⟩ | ⟨_, _, hL_ch⟩
      · intro r hr; rw [hL_eq] at hr
        rcases List.mem_append.1 hr with hr | hr
        · exact armChain_rows_ok hpreL_ch r hr
        · rcases List.mem_singleton.1 hr with rfl
          exact ⟨hJ_mem, by unfold TextRow.slow; simp [hJ_ins, unpack]⟩
      · exact armChain_rows_ok hL_ch
    have hright_rows : ∀ r ∈ d.right, r ∈ textOf e ∧ r.slow = false := by
      rcases hdiam_arms with ⟨_, _, _, _, _, _, _, _, hR_ch⟩ | ⟨hR_nil, _, _⟩
      · exact armChain_rows_ok hR_ch
      · intro r hr; rw [hR_nil] at hr; cases hr
    obtain ⟨h39, h40, hregs_fin, h72, h73, h74, h75, h76, h77, h78, h79, h80⟩ :=
      hv_fin v false false false hsat henv henv.zero_eq henv.zero_eq henv.zero_eq
    have h40_jp : v 40 = d.joinPc := h40.trans (hv_jp v hsat11 henv)
    have h73_clk9 : v 73 = v g9.clock := h73.trans (congrArg v (hs_jp.clock_eq.trans hs_mux.clock_eq))
    obtain ⟨_, hmux_in⟩ := hv_mux v condB hsat10 henv.zero_eq hv_tk_eq
    cases condB with
    | false =>
      have hc7_le : (v g7.clock).toNat ≤ memOps.length := by rw [hMid47.clock_eq]; exact hc4_le
      obtain ⟨hc8_le, _, hisa_L⟩ := hL_en.2.2.2.2.2 e memOps v he hsat8 henv hRom8 hMem8 hrun
        hv_inv_eq hc7_le hwf_sLoc hlog_body hleft_rows
      have hc9_eq : (v g9.clock).toNat = (v g8.clock).toNat :=
        hR_dis.2.2.2.2 e memOps v hsat9 henv hRom9 hMem9 hrun hv_tk_eq hc8_le
      have hsMid_mem7 : sMid.mem = Arx.portMem e.imageByte (memOps.take (v g7.clock).toNat) := by
        rw [hMid47.clock_eq]; exact hsMid_mem
      have hL_res : ∃ sEnd : State,
          (∀ k₀, runFrom d.left.length k₀ sMid = (k₀ + d.left.length, sEnd)) ∧
          sEnd.status = .running ∧
          sEnd.pc = d.joinPc ∧
          (∀ reg : Reg, sEnd.reg reg = v lLoc.xs[reg.val]!) ∧
          sEnd.mem = Arx.portMem e.imageByte (memOps.take (v g8.clock).toNat) ∧
          sEnd.input = sMid.input ∧ sEnd.output = sMid.output := by
        rcases hdiam_arms with ⟨preL, lastJ, jimm, hL_eq, _, hJ_ins, hjoin_eq, hpreL_ch, _⟩ | ⟨_, hjoin_eq, hL_ch⟩
        · obtain ⟨sEnd, hrunL, hstL, _, hregsL, hmemL, hinL, houtL, _, hjalL⟩ :=
            (hisa_L sMid hsMid_run hsMid_regs hsMid_mem7).2 preL lastJ hL_eq (hsMid_pc_br ▸ hpreL_ch)
          exact ⟨sEnd, hrunL, hstL, (hjalL jimm hJ_ins).trans hjoin_eq.symm, hregsL, hmemL, hinL, houtL⟩
        · obtain ⟨sEnd, hrunL, hstL, hpcL, hregsL, hmemL, hinL, houtL⟩ :=
            (hisa_L sMid hsMid_run hsMid_regs hsMid_mem7).1 d.joinPc (hsMid_pc_br ▸ hL_ch)
          exact ⟨sEnd, hrunL, hstL, hpcL, hregsL, hmemL, hinL, houtL⟩
      obtain ⟨sEnd, hrunL, hstL, hpcL, hregsL, hmemL, hinL, houtL⟩ := hL_res
      refine ⟨hv37_eq, h39, h78, h79.trans henv.zero_eq, h80, h72,
        by rw [h73_clk9, hc9_eq]; exact hc8_le,
        by simpa using h74, by simpa using h75, h76.trans henv.zero_eq, h77,
        b.body.length + d.left.length, sEnd, by omega,
        fun k₀ => by
          rw [runFrom_add_of_running b.body.length d.left.length k₀ s (by rw [hrun_body k₀]; exact hsMid_run),
              hrun_body k₀, hrunL (k₀ + b.body.length), Nat.add_assoc],
        hstL, hpcL.trans h40_jp.symm, ?_, ?_, hinL.trans hsMid_in, houtL.trans hsMid_out⟩
      · intro r hr0
        have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
        have hmem_r : r.val ∈ List.range' 1 31 := List.mem_range'.2 ⟨r.val - 1, by omega, by omega⟩
        rw [hregsL r, hregs_fin r.val hr1 r.isLt, hmux_in r.val hmem_r r.isLt]
        rfl
      · rw [h73_clk9, hc9_eq]; exact hmemL
    | true =>
      have hc7_le : (v g7.clock).toNat ≤ memOps.length := by rw [hMid47.clock_eq]; exact hc4_le
      have hc8_eq : (v g8.clock).toNat = (v g7.clock).toNat :=
        hL_dis.2.2.2.2 e memOps v hsat8 henv hRom8 hMem8 hrun hv_inv_eq hc7_le
      have hc8_le : (v g8.clock).toNat ≤ memOps.length := by rw [hc8_eq]; exact hc7_le
      obtain ⟨hc9_le, _, hisa_R⟩ := hR_en.2.2.2.2.2 e memOps v he hsat9 henv hRom9 hMem9 hrun
        hv_tk_eq hc8_le hwf_sLoc hlog_body hright_rows
      have hR_ch : ArmChain e last.target d.right d.joinPc := by
        rcases hdiam_arms with ⟨_, _, _, _, _, _, _, _, hch⟩ | ⟨hR_nil, hjoin_eq, _⟩
        · exact hch
        · rw [hR_nil, hjoin_eq]; rfl
      have hsMid_mem8 : sMid.mem = Arx.portMem e.imageByte (memOps.take (v g8.clock).toNat) := by
        rw [hc8_eq, hMid47.clock_eq]; exact hsMid_mem
      obtain ⟨sEnd, hrunR, hstR, hpcR, hregsR, hmemR, hinR, houtR⟩ :=
        (hisa_R sMid hsMid_run hsMid_regs hsMid_mem8).1 d.joinPc (hsMid_pc_br ▸ hR_ch)
      refine ⟨hv37_eq, h39, h78, h79.trans henv.zero_eq, h80, h72,
        by rw [h73_clk9]; exact hc9_le,
        by simpa using h74, by simpa using h75, h76.trans henv.zero_eq, h77,
        b.body.length + d.right.length, sEnd, by omega,
        fun k₀ => by
          rw [runFrom_add_of_running b.body.length d.right.length k₀ s (by rw [hrun_body k₀]; exact hsMid_run),
              hrun_body k₀, hrunR (k₀ + b.body.length), Nat.add_assoc],
        hstR, hpcR.trans h40_jp.symm, ?_, ?_, hinR.trans hsMid_in, houtR.trans hsMid_out⟩
      · intro r hr0
        have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
        have hmem_r : r.val ∈ List.range' 1 31 := List.mem_range'.2 ⟨r.val - 1, by omega, by omega⟩
        rw [hregsR r, hregs_fin r.val hr1 r.isLt, hmux_in r.val hmem_r r.isLt]
        rfl
      · rw [h73_clk9]; exact hmemR

#assert_std_axioms
  textPortsOk_disabled
  inPortsOk_disabled
  outPortsOk_disabled
  aligned2_iff_even
  aligned2_add
  aligned2_mask_not1
  decode16_props
  decodeWord_props
  textOf_mem_props
  fetchedLen_of_textOf
  sweep_subset
  armChain_nil
  armEnd_spec
  diamondWF_trivial
  diamond?_spec
  blocksOf_mem_spec
  step_non_system
  alu_matches_instrResult
  localWF_init
  localStep_circuit_spec
  stretch_disabled_spec
  stretch_enabled_spec
  superblock_compile_sound

end RvLift.Cfg
