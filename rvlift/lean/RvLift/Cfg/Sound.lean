-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Wire
import RvLift.Arx.PlanSound
import RvLift.Isa.StepLemmas

/-!
A semantic certificate is a list of region visits, checked by accepts.
The prover runs this check before writing the witness. Both halves of the
refinement below concern this executable checker. The separate Rust proof
receiver sees the registered SLBC constraints and link arguments, not the
visit list. Deriving semantic acceptance from those arguments would also
require a refinement of the bit-level circuit compiler.
-/
namespace RvLift.Cfg
open RvLift.Isa RvLift.Run

/-- The row check in runBook discharges the SLBC equations of the very
net encoded in the key. It does not include the external link arguments. -/
theorem Net.valid_sat {g : Net} {ws : Array Word} (h : g.valid ws = true) :
    g.circuit.Sat [] (fun i => ws[i]!) := by
  simp only [Net.valid, Bool.and_eq_true, Array.all_eq_true, beq_iff_eq] at h
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro k hk; cases hk
  · intro r hr
    have hm : r ∈ g.rows.toList := by
      simpa [Net.circuit, Dsig.Compiler.SlabCircuit.SlabCircuit.allAndRows] using hr
    unfold Dsig.Compiler.SlabCircuit.SlabAndRow.Sat
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
    simp only [Array.getElem_toList]
    rw [h.1.2 k (by simpa using hk), BitVec.xor_self]
  · intro r hr
    change r ∈ g.muls.toList at hr
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hr
    simp only [Array.getElem_toList]
    exact h.2 k (by simpa using hk)
  · simp [Net.circuit, Dsig.Compiler.SlabCircuit.SlabCircuit.allShoutReads]

theorem checksFetch_iff (r : TextRow) (s : IState) :
    checksFetch r s = true ↔ r.pc = s.abs.pc ∧ FetchedLen s.abs r.ins r.len := by
  simp only [checksFetch, Bool.and_eq_true, beq_iff_eq, FetchedLen, alignedU_eq,
    IState.abs_pc, IState.abs_status, decodeAt_eq, toBitVec_fetchI]
  constructor
  · rintro ⟨⟨⟨h,a⟩,p⟩,d⟩
    exact ⟨p,h,a,d⟩
  · rintro ⟨p,h,a,d⟩
    exact ⟨⟨⟨h,a⟩,p⟩,d⟩

theorem replay_sound {rows : List TextRow} {s t : IState}
    (h : replay rows s = some t) (k : Nat) :
    runFrom rows.length k s.abs = (k + rows.length, t.abs) := by
  induction rows generalizing s k with
  | nil =>
    simp only [replay, Option.some.injEq] at h
    subst t; rfl
  | cons r rs ih =>
    rw [replay] at h
    split at h
    · rename_i hf
      have hd := ((checksFetch_iff _ _).mp hf).2
      have next := ih h (k+1)
      rw [abs_execI] at next
      simp only [List.length_cons, runFrom, hd.1, step_of_fetchedLen hd]
      rw [show k + (rs.length + 1) = k + 1 + rs.length by omega]
      exact next
    · contradiction

def Halts (e : Elf) (input output : List UInt8) : Prop :=
  ∃ n t, run n (e.initState (input.map UInt8.toBitVec)) = (n,t) ∧
    t.status = .halted 0 ∧ t.output = output.map UInt8.toBitVec

/-- The *actual* fetched bytes and pc must agree with every selected row,
including after an indirect jump, at a compressed return, and at a join. -/
theorem cfgBook_halts_sound {book : CfgBook} {input output : List UInt8} {vs : List Visit}
    (h : accepts book input output vs = true) : Halts book.elf input output := by
  unfold accepts at h
  split at h
  · contradiction
  · rename_i rows he
    split at h
    · contradiction
    · rename_i t hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨rows.length,t.abs,?_,h.1,?_⟩
      · simpa only [run, Elf.abs_initI, Nat.zero_add] using replay_sound hr 0
      · exact congrArg (List.map UInt8.toBitVec) h.2

/-- Completeness domain: fetch remains in the registered executable text
with the original decoding. No restriction on the path, register values,
alignment of data, or the number of times a row is fetched. -/
def Covered (book : CfgBook) : Nat → State → Prop
  | 0, _ => True
  | n+1, s => s.status = .running →
    (∃ r, book.fetch[s.pc]? = some r ∧ r.pc = s.pc ∧
      aligned2 s.pc = true ∧ decodeAt s = some (r.ins,r.len)) ∧
    Covered book n (step s)

/-- A legal image parcel. This mentions only the ELF, the ISA and the
current pc. It makes no assumption about the table built by the lifter. -/
def ImageFetch (e : Elf) (s : State) : Prop :=
  aligned2 s.pc = true ∧
  ∃ seg ∈ e.segments, executable seg = true ∧
    seg.vaddr.toNat ≤ s.pc.toNat ∧ s.pc.toNat < seg.vaddr.toNat + seg.memsz.toNat ∧
    ∃ ins len, decodeWord (e.codeWord s.pc) = some (ins,len) ∧
      s.pc.toNat + len.toNat ≤ seg.vaddr.toNat + seg.memsz.toNat ∧
      decodeAt s = some (ins,len)

/-- Derive the dynamic part of ImageFetch from the very same port contract
as the data instructions. For a two-byte instruction at the end of a
segment, the next two bytes need not be immutable, mapped or even present. -/
theorem imageFetch_of_portValid {e : Elf} {s : State} {ops : List Arx.PW}
    {seg : Segment} {i : Instr} {len : Word}
    (he : e.imageOk = true) (hs : seg ∈ e.segments) (hx : executable seg = true)
    (ha : aligned2 s.pc = true) (hlo : seg.vaddr.toNat ≤ s.pc.toNat)
    (hd : decodeWord (e.codeWord s.pc) = some (i,len))
    (hfit : s.pc.toNat + len.toNat ≤ seg.vaddr.toNat + seg.memsz.toNat)
    (hm : s.mem = Arx.portMem e.imageByte ops) (hv : Arx.PortValid e ops) :
    ImageFetch e s := by
  have hl : len = (if isWide ((e.codeWord s.pc).setWidth 16) then 4 else 2) := by
    unfold decodeWord at hd
    split at hd <;> rename_i hw
    · cases hh : decode (e.codeWord s.pc) <;> simp [hh] at hd
      simp [hw, ← hd.2]
    · cases hh : decode16 ((e.codeWord s.pc).setWidth 16) <;> simp [hh] at hd
      simp [hw, ← hd.2]
  have hlen : 2 ≤ len.toNat ∧ len.toNat ≤ 4 := by
    rw [hl]; split <;> decide
  refine ⟨ha,seg,hs,hx,hlo,by omega,i,len,hd,hfit,?_⟩
  simp only [Elf.imageOk, Bool.and_eq_true, List.all_eq_true] at he
  have hseg := he.1 seg hs
  simp only [Segment.fits, Bool.and_eq_true, decide_eq_true_eq] at hseg
  simp only [executable, Bool.and_eq_true] at hx
  have stable : ∀ j < len.toNat, s.mem (s.pc + BitVec.ofNat 64 j) =
      e.imageByte (s.pc + BitVec.ofNat 64 j) := by
    intro j hj
    let x := s.pc + BitVec.ofNat 64 j
    have hpos : x.toNat = s.pc.toNat + j := by
      simp only [x, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have inside : seg.vaddr.toNat ≤ x.toNat ∧ x.toNat < seg.vaddr.toNat + seg.memsz.toNat := by
      omega
    have hit : (seg.byteAt x).isSome = true := by simp [Segment.byteAt, inside]
    have rom : (e.romByte x).isSome = true := by
      have anyRo : e.segments.any (fun t => t.flags &&& Elf.PF_W == 0 && (t.byteAt x).isSome) = true :=
        List.any_eq_true.mpr ⟨seg, hs, by simp only [hx.2, hit, Bool.and_self]⟩
      simp only [Elf.romByte, anyRo, ite_true, Option.isSome_some]
    rw [hm]
    exact Arx.portMem_far (fun _ hk => Arx.portKey_far hk rom) (Arx.portRun_of_valid hv)
  rw [decodeAt_eq]
  by_cases wide : isWide ((e.codeWord s.pc).setWidth 16)
  · have h4 : len.toNat = 4 := by rw [hl, ite_eq_left wide]; rfl
    have hword : fetch s = e.codeWord s.pc :=
      Arx.read32_congr (fun j hj => stable j (by omega))
    rw [hword, hd]
  · have h0 : s.mem s.pc = e.imageByte s.pc := by simpa using stable 0 (by omega)
    have h1 : s.mem (s.pc+1) = e.imageByte (s.pc+1) := stable 1 (by omega)
    have hparcel : (fetch s).setWidth 16 = (e.codeWord s.pc).setWidth 16 := by
      rw [← parcel_eq]
      exact (Arx.read16_congr h0 h1).trans (parcel_eq {s with mem := e.imageByte})
    rw [← hd]
    simp [decodeWord, hparcel, wide]

def TextRun (e : Elf) : Nat → State → Prop
  | 0, _ => True
  | n+1, s => s.status = .running → ImageFetch e s ∧ TextRun e n (step s)

theorem textOf_decoded {e : Elf} {r : TextRow} (h : r ∈ textOf e) :
    decodeWord (e.codeWord r.pc) = some (r.ins,r.len) := by
  unfold textOf at h
  obtain ⟨seg,_,hm⟩ := List.mem_flatMap.mp ((List.mergeSort_perm _ _).mem_iff.mp h)
  unfold segmentText at hm
  split at hm
  · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hm
    unfold parcelRow at hj
    dsimp only at hj
    split at hj
    · contradiction
    · rename_i i l hd
      split at hj
      · cases hj; exact hd
      · contradiction
  · contradiction

private theorem lookup_row (e : Elf) (r : TextRow)
    (hd : decodeWord (e.codeWord r.pc) = some (r.ins,r.len)) :
    ∀ (rs : List TextRow) (m : Std.HashMap Word TextRow),
      (∀ t ∈ rs, t ∈ textOf e) → (r ∈ rs ∨ m[r.pc]? = some r) →
      (rs.foldl (fun a t => a.insert t.pc t) m)[r.pc]? = some r
  | [], m, _, h => by simpa using h
  | t :: ts, m, sub, h => by
    apply lookup_row e r hd ts _ (fun a ha => sub a (List.mem_cons_of_mem _ ha))
    by_cases hp : t.pc = r.pc
    · have ht := textOf_decoded (sub t (List.mem_cons_self ..))
      rw [hp, hd] at ht
      have he : t = r := by
        cases r; cases t; simp_all only [Option.some.injEq, Prod.mk.injEq]
      subst t
      right; simp
    · rcases h with h | h
      · exact .inl ((List.mem_cons.mp h).resolve_left fun he => hp (congrArg TextRow.pc he.symm))
      · right; simp [Std.HashMap.getElem?_insert, hp, h]

/-- Every legal halfword entry is recoverable from the actual hash index.
In particular the linear sweep need not have visited this pc. -/
theorem fetch_complete {e : Elf} {s : State} (h : ImageFetch e s) :
    ∃ r, (partitionElf e).fetch[s.pc]? = some r ∧ r.pc = s.pc ∧
      aligned2 s.pc = true ∧ decodeAt s = some (r.ins,r.len) := by
  obtain ⟨ha,seg,hs,hx,hlo,hhi,i,l,hd,hfit,hm⟩ := h
  let r : TextRow := ⟨s.pc,i,l⟩
  refine ⟨r,?_,rfl,ha,hm⟩
  change (textIndex (textOf e))[r.pc]? = some r
  apply lookup_row e r hd _ _ (fun _ h => h)
  left
  unfold textOf
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  refine List.mem_flatMap.mpr ⟨seg,hs,?_⟩
  rw [segmentText, ite_eq_left hx]
  have heven : s.pc.toNat % 2 = 0 := by
    have he := congrArg BitVec.toNat (beq_iff_eq.mp ha)
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.ofNat_eq_ofNat,
      BitVec.toNat_ofNat, Nat.reducePow] at he
    omega
  let j := (s.pc.toNat - seg.vaddr.toNat) / 2
  have hp : seg.vaddr.toNat + seg.vaddr.toNat % 2 + 2*j = s.pc.toNat := by
    unfold j; omega
  refine List.mem_filterMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  simp [parcelRow, hp, hd, hfit, r]

theorem TextRun.covered {e : Elf} {s : State} {n : Nat} (h : TextRun e n s) :
    Covered (partitionElf e) n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    intro hs
    exact ⟨fetch_complete (h hs).1, ih (h hs).2⟩

/-- A universal fallback visit always suffices. In particular it can enter
anywhere in the middle of an optimized block, even mid-diamond. -/
theorem expand_complete (book : CfgBook) (n : Nat) (s : IState)
    (h : Covered book n s.abs) :
    ∃ vs rows t, expand book vs = some rows ∧ replay rows s = some t ∧
      t.abs = (run n s.abs).2 ∧ rows.length = (run n s.abs).1 := by
  suffices ∀ k, ∃ vs rows t, expand book vs = some rows ∧ replay rows s = some t ∧
      t.abs = (runFrom n k s.abs).2 ∧ k + rows.length = (runFrom n k s.abs).1 by
    simpa only [run, Nat.zero_add] using this 0
  intro k
  induction n generalizing s k with
  | zero => exact ⟨[],[],s,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    cases hs : s.abs.status with
    | halted c => exact ⟨[],[],s,rfl,rfl,by simp [runFrom, hs],by simp [runFrom, hs]⟩
    | fault f => exact ⟨[],[],s,rfl,rfl,by simp [runFrom, hs],by simp [runFrom, hs]⟩
    | running =>
      obtain ⟨⟨r,hm,hpc,ha,hd⟩,tail⟩ := h hs
      have hf : FetchedLen s.abs r.ins r.len := ⟨hs,ha,hd⟩
      have ok := (checksFetch_iff r s).mpr ⟨hpc,hf⟩
      let u := execI ⟨r.len⟩ r.ins s
      have he : u.abs = step s.abs := (abs_execI _ _ _).trans (step_of_fetchedLen hf).symm
      obtain ⟨vs,rs,t,hex,hr,ht,hn⟩ := ih u (he.symm ▸ tail) (k+1)
      refine ⟨.one s.abs.pc :: vs, r :: rs,t,?_,?_,?_,?_⟩
      · simp [expand_cons, Visit.rows, hm, hex]
      · simpa only [replay, ok, ite_true] using hr
      · simpa only [runFrom, hs, he] using ht
      · simp only [runFrom, hs, List.length_cons]
        rw [he] at hn
        omega

theorem complete_of_covered {book : CfgBook} {input output : List UInt8} {n : Nat} {t : State}
    (hc : Covered book n (book.elf.initState (input.map UInt8.toBitVec)))
    (hr : (run n (book.elf.initState (input.map UInt8.toBitVec))).2 = t)
    (hh : t.status = .halted 0) (ho : t.output = output.map UInt8.toBitVec) :
    ∃ vs, accepts book input output vs = true := by
  obtain ⟨vs,rows,u,he,hu,ht,-⟩ := expand_complete book n (book.elf.initI input)
    (by rwa [Elf.abs_initI])
  rw [Elf.abs_initI, hr] at ht
  rw [← ht] at hh ho
  have out : u.output.toList = output := by
    change u.output.toList.map UInt8.toBitVec = _ at ho
    have h := congrArg (List.map UInt8.ofBitVec) ho
    simpa [List.map_map, Function.comp_def] using h
  change u.status = .halted 0 at hh
  exact ⟨vs, by simp [accepts, he, hu, hh, out]⟩

/-- Every successful ISA execution within the immutable executable image
has an accepted schedule in the static book, regardless of its path. -/
theorem cfgBook_complete {e : Elf} {input output : List UInt8} {n : Nat} {t : State}
    (hc : TextRun e n (e.initState (input.map UInt8.toBitVec)))
    (hr : (run n (e.initState (input.map UInt8.toBitVec))).2 = t)
    (hh : t.status = .halted 0) (ho : t.output = output.map UInt8.toBitVec) :
    ∃ vs, accepts (partitionElf e) input output vs = true :=
  complete_of_covered hc.covered hr hh ho

/-- The theorem used at export, including all checks made by runBook.
The bytes claimed as public output come from the executed lane actions. -/
theorem proveInput_halts {r : Registration} {input wit out : ByteArray}
    (h : proveInput r input = .ok (wit,out)) :
    Halts r.book.elf input.data.toList out.data.toList := by
  cases hr : runBook r.book input with
  | error err => simp [proveInput, hr, bind, Except.bind] at h
  | ok t =>
    cases ha : accepts r.book input.data.toList t.output.data.toList t.visits with
    | false => simp [proveInput, hr, certify, ha, bind, Except.bind] at h
    | true =>
      have he : Except.ok (α := ByteArray × ByteArray) (ε := String)
          (witnessBytes r input t, t.output) = .ok (wit,out) := by
        simp only [proveInput, hr, certify, ha, bind, Except.bind, ite_true] at h
        exact h
      have hout := (Prod.mk.inj (Except.ok.inj he)).2
      rw [← hout]
      exact cfgBook_halts_sound ha

/-- A key and witness obtained by the two commands on a single file. -/
def Issued (file input : ByteArray) (r : Registration) (wit out : ByteArray) : Prop :=
  register file = .ok r ∧ proveInput r input = .ok (wit,out)

/-- A finite run stays in the executable image if each running state has a
decodable parcel in an executable segment and memory gives the same instruction.
The check uses the ELF and ISA alone, independently of the book's index. -/
def checksText (e : Elf) : Nat → State → Bool
  | 0, _ => true
  | n+1, s =>
    if s.status = .running then
      match decodeWord (e.codeWord s.pc) with
      | none => false
      | some (i, len) =>
        aligned2 s.pc &&
        e.segments.any (fun seg =>
          executable seg && decide (seg.vaddr.toNat ≤ s.pc.toNat) &&
          decide (s.pc.toNat < seg.vaddr.toNat + seg.memsz.toNat) &&
          decide (s.pc.toNat + len.toNat ≤ seg.vaddr.toNat + seg.memsz.toNat)) &&
        decide (decodeAt s = some (i, len)) && checksText e n (step s)
    else true

theorem textRun_of_checksText {e : Elf} {n : Nat} {s : State}
    (h : checksText e n s = true) : TextRun e n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    intro hs
    rw [checksText, if_pos hs] at h
    cases hd : decodeWord (e.codeWord s.pc) with
    | none => simp [hd] at h
    | some p =>
      obtain ⟨i, len⟩ := p
      simp only [hd, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha, seg, hm, ⟨⟨hx, hlo⟩, hhi⟩, hfit⟩, hdec⟩, ht⟩ := h
      exact ⟨⟨ha, seg, hm, hx, hlo, hhi, i, len, hd, hfit, hdec⟩, ih ht⟩

theorem covered_of_checksText {e : Elf} {n : Nat} {s : State}
    (h : checksText e n s = true) : Covered (partitionElf e) n s :=
  (textRun_of_checksText h).covered

/-- Registration, the trace builder and the schedule check suffice to issue
the exact witness and output bytes written by the two commands. -/
theorem issued_of_register_runBook {file input : ByteArray} {r : Registration} {t : Trace}
    (hreg : register file = .ok r)
    (hrun : runBook r.book input = .ok t)
    (hacc : accepts r.book input.data.toList t.output.data.toList t.visits = true) :
    Issued file input r (witnessBytes r input t) t.output := by
  refine ⟨hreg, ?_⟩
  simp only [proveInput, hrun, bind, Except.bind, certify, if_pos hacc]
  rfl

/-- Equality includes all circuit rows, indices and bytes, even for
unrelated inputs, different schedules, lane counts, and public outputs. -/
theorem cfgKey_path_independent {file a b wa wb oa ob : ByteArray} {ra rb : Registration}
    (ha : Issued file a ra wa oa) (hb : Issued file b rb wb ob) :
    ra.book = rb.book ∧ ra.key = rb.key ∧ ra.mosvk = rb.mosvk ∧ ra.vk = rb.vk ∧
    Halts ra.book.elf a.data.toList oa.data.toList ∧ Halts ra.book.elf b.data.toList ob.data.toList := by
  have he := Except.ok.inj (ha.1.symm.trans hb.1)
  subst rb
  exact ⟨rfl,rfl,rfl,rfl,proveInput_halts ha.2,proveInput_halts hb.2⟩

private def sample : State :=
  ⟨0x1000, fun r => if r = 1 then 0x1234 else 0, fun _ => 0, [], [], .running⟩

/-- Clearing the low bit before adding the displacement gives an odd target. -/
#tooth jalr_mask_order :
    (execLen 2 (.jalr 1 1 1) sample).pc ≠ (sample.reg 1 &&& ~~~1) + 1 := by decide

/-- Replacing C.JALR by JALR without preserving its length breaks the link. -/
#tooth compressed_link :
    (execLen 2 (.jalr 1 1 0) sample).reg 1 ≠ (execLen 4 (.jalr 1 1 0) sample).reg 1 := by decide

/-- Advancing a read by a2 instead of the available input loses the return count. -/
#tooth short_read_count :
    let s := {sample with input := [0xab], x := fun r =>
      if r = 17 then ABI.callRead else if r = 12 then 7 else 0}
    (ecallExec s).reg 10 ≠ s.reg 12 := by decide

#assert_std_axioms imageFetch_of_portValid fetch_complete textOf_decoded Net.valid_sat replay_sound expand_complete cfgBook_halts_sound cfgBook_complete
  proveInput_halts cfgKey_path_independent jalr_mask_order compressed_link short_read_count

/-! A single executable segment containing two compressed instructions, a
taken branch over EBREAK, ADDI a7, x0, 93 and ECALL. -/
private def exitCodeBytes : ByteArray :=
  ⟨#[0x9d,0x42,0xe5,0x12, 0x63,0x84,2,0, 0x73,0,0x10,0,
     0x93,8,0xd0,5, 0x73,0,0,0]⟩

private def exitImage : Elf := ⟨true, 0x1000, [⟨0x1000, exitCodeBytes, 20, 5⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem exitImage_covered :
    Covered (partitionElf exitImage) 5 (exitImage.initState [7#8]) :=
  covered_of_checksText (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem exitImage_accepted : ∃ vs, accepts (partitionElf exitImage) [7] [] vs = true :=
  complete_of_covered (input := [7]) exitImage_covered rfl (by decide +kernel) (by decide +kernel)

private def exitFile : ByteArray :=
  ⟨#[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,
     2,0,243,0,1,0,0,0,0,16,0,0,0,0,0,0,
     64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     1,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
     1,0,0,0,5,0,0,0,120,0,0,0,0,0,0,0,
     0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,
     20,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,
     4,0,0,0,0,0,0,0]⟩ ++ exitCodeBytes

-- Exercise both producers on the file accepted by the actual loader.
private def exitExample : Bool := Id.run do
  let .ok r := register exitFile | return false
  let input : ByteArray := ⟨#[7]⟩
  let .ok t := runBook r.book input | return false
  unless checksText r.book.elf 5 (r.book.elf.initState [7#8]) &&
    t.steps ≥ 2 && t.output.isEmpty && accepts r.book [7] [] t.visits do return false
  let .ok (wit, out) := proveInput r input | return false
  return wit == witnessBytes r input t && out == t.output

#guard exitExample

#assert_std_axioms textRun_of_checksText covered_of_checksText issued_of_register_runBook
  exitImage_covered exitImage_accepted

end RvLift.Cfg
