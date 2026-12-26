-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.CircuitSound
import RvLift.Cfg.Schedule
import RvLift.Arx.PlanSound
import RvLift.Isa.StepLemmas

/-!
# RV64IMC schedule and circuit soundness

The prover checks its visit list with `accepts` before writing the witness.
`cfgBook_halts_sound` proves that this schedule runs to exit zero with the
specified output. The coverage theorems construct a schedule from a run
whose fetched instructions belong to the executable image. `cfgBook_complete`
uses fast regions wherever a matching optimized block exists and transfers
the schedule check to the actual `runBook` trace under `LaneBudget`.
`cfgKey_path_independent` parses the 32 key bytes out of both witnesses.

`cfgCircuit_halts_sound` derives the same conclusion independently of the
visit list. Its premises are the enabled SLBC frames of a partitioned image,
their state links, table lookups and shared memory history. The simulation
in `RvLift.Cfg.CircuitSound` covers superblocks and the universal region.
`cfgProofValid_of_checksCfgFrames` connects the executable checks to these
obligations given a valid memory history.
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

/-- ISA trace, indexed by the registered fetch table. No visits, branch
advice or lane assignments are needed to compute this list. -/
def instructionPath (book : CfgBook) : Nat → State → List TextRow
  | 0, _ => []
  | n+1, s =>
    if s.status = .running then
      match book.fetch[s.pc]? with
      | none => []
      | some r => r :: instructionPath book n (step s)
    else []

/-- A universal fallback visit always suffices. In particular it can enter
anywhere in the middle of an optimized block, even mid-diamond. -/
theorem expand_complete (book : CfgBook) (n : Nat) (s : IState)
    (h : Covered book n s.abs) :
    ∃ vs rows t, expand book vs = some rows ∧ replay rows s = some t ∧
      t.abs = (run n s.abs).2 ∧ rows.length = (run n s.abs).1 ∧ Indexed book rows ∧
      rows = instructionPath book n s.abs := by
  suffices ∀ k, ∃ vs rows t, expand book vs = some rows ∧ replay rows s = some t ∧
      t.abs = (runFrom n k s.abs).2 ∧ k + rows.length = (runFrom n k s.abs).1 ∧ Indexed book rows ∧
      rows = instructionPath book n s.abs by
    simpa only [run, Nat.zero_add] using this 0
  intro k
  induction n generalizing s k with
  | zero => exact ⟨[],[],s,rfl,rfl,rfl,rfl,by simp [Indexed],rfl⟩
  | succ n ih =>
    cases hs : s.abs.status with
    | halted c => exact ⟨[],[],s,rfl,rfl,by simp [runFrom, hs],by simp [runFrom, hs],
      by simp [Indexed], by simp [instructionPath, hs]⟩
    | fault f => exact ⟨[],[],s,rfl,rfl,by simp [runFrom, hs],by simp [runFrom, hs],
      by simp [Indexed], by simp [instructionPath, hs]⟩
    | running =>
      obtain ⟨⟨r,hm,hpc,ha,hd⟩,tail⟩ := h hs
      have hf : FetchedLen s.abs r.ins r.len := ⟨hs,ha,hd⟩
      have ok := (checksFetch_iff r s).mpr ⟨hpc,hf⟩
      let u := execI ⟨r.len⟩ r.ins s
      have he : u.abs = step s.abs := (abs_execI _ _ _).trans (step_of_fetchedLen hf).symm
      obtain ⟨vs,rs,t,hex,hr,ht,hn,hidx,hpath⟩ := ih u (he.symm ▸ tail) (k+1)
      refine ⟨.one s.abs.pc :: vs, r :: rs,t,?_,?_,?_,?_,?_,?_⟩
      · simp [expand_cons, Visit.rows, hm, hex]
      · simpa only [replay, ok, ite_true] using hr
      · simpa only [runFrom, hs, he] using ht
      · simp only [runFrom, hs, List.length_cons]
        rw [he] at hn
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rwa [hpc]
        · exact hidx _ hx
      · rw [instructionPath, ite_eq_left hs, hm, hpath, he]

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

private theorem arm_indexed {e : Elf} {start stop : Word} {rs : List TextRow}
    (h : ArmChain e start rs stop) : ∀ r ∈ rs, r ∈ textOf e := by
  induction rs generalizing start with
  | nil => simp
  | cons x xs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact ih h.2.2.2 r hr

/-- Every row of either arm occurs in the actual fetch index. -/
theorem partition_blocks_indexed (e : Elf) : BlocksIndexed (partitionElf e) := by
  intro i b hg taken
  have hm : b ∈ (blocksOf e.entry.toBitVec (textOf e)).toList := by
    change b ∈ (partitionElf e).blocks.toList
    rw [Array.mem_toList_iff]
    exact Array.mem_of_getElem? hg
  obtain ⟨pre, last, body, chain, finalRow, _, forks⟩ := blocksOf_mem_spec e _ b hm
  have arm : ∀ r ∈ b.path taken, r ∈ textOf e := by
    have head : ∀ r ∈ b.body, r ∈ textOf e := by
      intro r hr
      rw [body] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact arm_indexed chain r hr
      · obtain rfl := List.mem_singleton.mp hr
        exact finalRow
    cases hf : b.fork with
    | none => simpa only [Superblock.path, hf] using head
    | some d =>
      intro r hr
      simp only [Superblock.path, hf, List.mem_append] at hr
      rcases hr with hr | hr
      · exact head r hr
      rcases (forks d hf).2 with ⟨p, j, _, left, hj, _, _, hl, hright⟩ | ⟨empty, _, hl⟩
      · split at hr
        · exact arm_indexed hright r hr
        · rw [left] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact arm_indexed hl r hr
          · obtain rfl := List.mem_singleton.mp hr
            exact hj
      · split at hr
        · rw [empty] at hr
          cases hr
        · exact arm_indexed hl r hr
  refine ⟨?_, fun r hr => ?_⟩
  · unfold Superblock.path
    split <;> simp [body]
  · change (textIndex (textOf e))[r.pc]? = some r
    exact lookup_row e r (textOf_decoded (arm r hr)) _ _ (fun _ h => h) (.inl (arm r hr))

/-- Every covered ISA run has a schedule using a superblock at every matching
hot entry. This same guarantee holds for the visits actually emitted by
`runBook` whenever the lane budget and per-frame checks hold on the fetched
address path. The two schedules may choose different arms of identical shape. -/
theorem cfgBook_complete {e : Elf} {input : ByteArray} {output : List UInt8} {n : Nat} {t : State}
    (hc : TextRun e n (e.initState (input.data.toList.map UInt8.toBitVec)))
    (hr : (run n (e.initState (input.data.toList.map UInt8.toBitVec))).2 = t)
    (hh : t.status = .halted 0) (ho : t.output = output.map UInt8.toBitVec) :
    let book := partitionElf e
    let rows := instructionPath book n (e.initState (input.data.toList.map UInt8.toBitVec))
    ∃ vs, Indexed book rows ∧ rows.length = (run n (e.initState (input.data.toList.map UInt8.toBitVec))).1 ∧
      Scheduled book rows vs ∧ accepts book input.data.toList output vs = true ∧
      ∀ fuel, LaneBudget book output fuel (firstFrame book input) rows →
        ∃ trace, runBook book input fuel = .ok trace ∧ trace.output.data.toList = output ∧
          Scheduled book rows trace.visits ∧ accepts book input.data.toList output trace.visits = true := by
  intro book path
  obtain ⟨_, rows, u, _, hu, ht, hn, indexed, hpath⟩ := expand_complete book n (e.initI input.data.toList)
    (by rw [Elf.abs_initI]; exact hc.covered)
  rw [Elf.abs_initI, hr] at ht
  rw [← ht] at hh ho
  have out : u.output.toList = output := by
    change u.output.toList.map UInt8.toBitVec = _ at ho
    have h := congrArg (List.map UInt8.ofBitVec) ho
    simpa [List.map_map, Function.comp_def] using h
  change u.status = .halted 0 at hh
  have ok : ∀ vs, Scheduled book rows vs → accepts book input.data.toList output vs = true := by
    intro vs hs
    have replayed : replay rows (book.elf.initI input.data.toList) = some u := hu
    simp [accepts, hs.expand_eq, replayed, hh, out]
  obtain ⟨vs, hs⟩ := schedule_exists book rows indexed
  rw [Elf.abs_initI] at hn
  rw [Elf.abs_initI] at hpath
  change rows = path at hpath
  rw [← hpath]
  refine ⟨vs, indexed, hn, hs, ok _ hs, fun fuel budget => ?_⟩
  obtain ⟨trace, hrun, hout, hv⟩ := budget.runBook_scheduled (partition_blocks_indexed e) indexed
  exact ⟨trace, hrun, hout, hv, ok _ hv⟩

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

/-- With the command's lane limit, the scheduler produces the exact
witness written to disk. No premise mentions an accepted visit list. -/
theorem issued_of_textRun {e : Elf} {file input : ByteArray} {output : List UInt8}
    {r : Registration} {n : Nat} {t : State} (hreg : register file = .ok r)
    (hbook : r.book = partitionElf e)
    (hc : TextRun e n (e.initState (input.data.toList.map UInt8.toBitVec)))
    (hr : (run n (e.initState (input.data.toList.map UInt8.toBitVec))).2 = t)
    (hh : t.status = .halted 0) (ho : t.output = output.map UInt8.toBitVec)
    (hb : LaneBudget r.book output (2^24) (firstFrame r.book input)
      (instructionPath r.book n (e.initState (input.data.toList.map UInt8.toBitVec)))) :
    ∃ tr, runBook r.book input = .ok tr ∧ tr.output.data.toList = output ∧
      Issued file input r (witnessBytes r input tr) tr.output := by
  rw [hbook] at hb
  obtain ⟨_, _, _, _, _, generate⟩ := cfgBook_complete hc hr hh ho
  obtain ⟨tr, hrun, hout, _, ha⟩ := generate _ hb
  rw [← hbook] at hrun ha
  rw [← hout] at ha
  exact ⟨tr, hrun, hout, issued_of_register_runBook hreg hrun ha⟩

/-- Structural registration is a function of the ELF. -/
theorem register_deterministic {file : ByteArray} {ra rb : Registration}
    (ha : register file = .ok ra) (hb : register file = .ok rb) : ra = rb :=
  Except.ok.inj (ha.symm.trans hb)

/-- Read the key back from the witness that actually passed certification. -/
theorem Issued.readKey {file input wit out : ByteArray} {r : Registration}
    (h : Issued file input r wit out) :
    witnessKey? wit = some r.vk.data.toList := by
  obtain ⟨hreg, hp⟩ := h
  cases hr : runBook r.book input with
  | error err => simp [proveInput, hr, bind, Except.bind] at hp
  | ok t =>
    cases ha : accepts r.book input.data.toList t.output.data.toList t.visits with
    | false => simp [proveInput, hr, certify, ha, bind, Except.bind] at hp
    | true =>
      have he : Except.ok (α := ByteArray × ByteArray) (ε := String)
          (witnessBytes r input t, t.output) = .ok (wit,out) := by
        simp only [proveInput, hr, certify, ha, bind, Except.bind, ite_true] at hp
        exact hp
      rw [← (Prod.mk.inj (Except.ok.inj he)).1]
      exact witnessKey?_run hreg hr

/-- A changed verification key in the second witness prevents issuance,
even with a different input, output or schedule. -/
#tooth changed_witness_key_refused :
    ∀ {file a b wa wb oa ob : ByteArray} {ra rb : Registration},
      Issued file a ra wa oa → witnessKey? wa ≠ witnessKey? wb → ¬ Issued file b rb wb ob := by
  intro file a b wa wb oa ob ra rb ha ne hb
  have he := register_deterministic ha.1 hb.1
  subst rb
  exact ne (ha.readKey.trans hb.readKey.symm)

/-- The keys independently parsed from two issued witness headers are
both present and equal to the registered 32 bytes, across all input paths.
Registration equality and both executions' halting are retained. -/
theorem cfgKey_path_independent {file a b wa wb oa ob : ByteArray} {ra rb : Registration}
    (ha : Issued file a ra wa oa) (hb : Issued file b rb wb ob) :
    ra.book = rb.book ∧ ra.key = rb.key ∧ ra.mosvk = rb.mosvk ∧ ra.vk = rb.vk ∧
    ra.vk.size = 32 ∧ witnessKey? wa = some ra.vk.data.toList ∧
    witnessKey? wb = some ra.vk.data.toList ∧ witnessKey? wa = witnessKey? wb ∧
    Halts ra.book.elf a.data.toList oa.data.toList ∧ Halts ra.book.elf b.data.toList ob.data.toList := by
  have he := register_deterministic ha.1 hb.1
  subst rb
  exact ⟨rfl, rfl, rfl, rfl, register_vk_size ha.1, ha.readKey, hb.readKey,
    ha.readKey.trans hb.readKey.symm, proveInput_halts ha.2, proveInput_halts hb.2⟩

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
  partition_blocks_indexed issued_of_textRun register_deterministic Issued.readKey changed_witness_key_refused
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
  unless checkLaneBudget r.book [] t.steps (firstFrame r.book input)
      (instructionPath r.book 5 (r.book.elf.initState [7#8])) do return false
  let .fast _ _ :: _ := t.visits | return false
  return wit == witnessBytes r input t && out == t.output &&
    witnessKey? wit == some r.vk.data.toList

#guard exitExample

#assert_std_axioms textRun_of_checksText covered_of_checksText issued_of_register_runBook
  exitImage_covered exitImage_accepted

/-! ## Executable checks on an ordered trace

Each enabled frame contributes one SLBC row assignment and up to five
groups of table reads. The memory argument separately establishes
`Arx.PortValid` on the list indexed by the memory ports. -/

private def checkTextPort (book : CfgBook) (v : Nat → Word) : List Wire → Bool
  | [en, tag, pc, op, rd, rs1, rs2, imm, len] =>
    v en == 0 || book.text.any fun t =>
      v tag == 1 && #[v pc, v op, v rd, v rs1, v rs2, v imm, v len] == t.words
  | _ => false

private def checkRomPort (e : Elf) (v : Nat → Word) : List Wire → Bool
  | [en, tag, addr, rd] =>
    v en == 0 || (elfRomTable e).any fun r =>
      v tag == 1 && (v addr == r.base && v rd == r.word)
  | _ => false

private def checkMemPort (ops : List Arx.PW) (v : Nat → Word) : List Wire → Bool
  | [en, clk, addr, rd, wr] =>
    v en == 0 || decide (ops[(v clk).toNat]? = some ⟨v addr, v rd, v wr⟩)
  | _ => false

private def checkBytePort (bytes : List UInt8) (v : Nat → Word) : List Wire → Bool
  | [en, pos, val] =>
    v en == 0 || bytes[(v pos).toNat]?.map (fun b => b.toBitVec.setWidth 64) == some (v val)
  | _ => false

private theorem bytePorts_of_check {bytes : List UInt8} {v : Nat → Word}
    {lines : List (List Wire)} (h : ∀ p ∈ lines, checkBytePort bytes v p = true) :
    InPortsOk bytes v lines := by
  intro q hq
  specialize h q hq
  unfold checkBytePort at h
  split at h <;> simp only [Bool.or_eq_true, beq_iff_eq, Option.map_eq_some_iff,
    Bool.false_eq_true] at h
  intro he
  obtain ⟨b, hb, hvb⟩ := h.resolve_left fun h0 => absurd (he.symm.trans h0) (by decide)
  exact ⟨b, hb, hvb.symm⟩

private def checkLane (book : CfgBook) (input output : List UInt8)
    (ops : List Arx.PW) (p : Nat × Array Word) : Bool :=
  if hi : p.1 < book.nets.size then
    let g := book.nets[p.1]'hi
    let v := fun i => p.2[i]!
    decide (81 ≤ p.2.size) && g.valid p.2 && v 0 == 1 &&
      g.text.toList.all (checkTextPort book v) &&
      g.rom.toList.all (checkRomPort book.elf v) &&
      g.mem.toList.all (checkMemPort ops v) &&
      g.ins.toList.all (checkBytePort input v) &&
      g.outs.toList.all (checkBytePort output v) &&
      (g.mem.toList ++ g.outs.toList).all (fun
        | en :: _ => v en == 0#64 || v en == 1#64
        | [] => false)
  else false

/-- Check the region assignment, lookup values and state links in order.
The final step index counts enabled frames, including partial syscalls. -/
def checksCfgFrames (book : CfgBook) (input output : List UInt8)
    (ops : List Arx.PW) (frames : List (Nat × Array Word))
    (padding : List UInt8 := []) : Bool :=
  if h : frames ≠ [] then
    let root := initial book.elf input.length
    let last := (frames.getLast h).2
    frames.all (checkLane book (input ++ padding) output ops) &&
    decide (input.length < 2^64) &&
    (List.range 39).all (fun j => (frames.head h).2[j]! == root[j]!) &&
    (frames.zip frames.tail).all (fun (x,y) =>
      x.2[39]! == 1#64 && (List.range 39).all (fun j => y.2[j]! == x.2[39+j]!)) &&
    last[80]! == 1 && last[75]!.toNat == output.length && last[79]! == 0 &&
    last[33]!.toNat == frames.length - 1
  else false

/-- Row evaluation and finite link checks produce the declarative obligations
once the shared memory history is valid for the registered image. -/
theorem cfgProofValid_of_checksCfgFrames {book : CfgBook} {input output : List UInt8}
    {frames : List (Nat × Array Word)} {ops : List Arx.PW} {padding : List UInt8}
    (hm : Arx.PortValid book.elf ops) (hc : checksCfgFrames book input output ops frames padding = true) :
    CfgProofValid book input output frames := by
  unfold checksCfgFrames at hc
  split at hc
  · rename_i h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hlanes, hfit⟩, hroot⟩, hlinks⟩, hhalt⟩, hout⟩, hexit⟩, hlast⟩ := hc
    refine ⟨h, ops, padding, hm, hfit, hroot, ?_, hhalt, hout, hexit, hlast, ?_⟩
    · intro k hk
      have hi : k < (frames.zip frames.tail).length := by simp; omega
      have hl := hlinks _ (List.getElem_mem hi)
      simpa only [List.getElem_zip, List.getElem_tail] using hl
    · intro p hp
      have hl := hlanes p hp
      unfold checkLane at hl
      split at hl
      · rename_i hi
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hl
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hv⟩, hen⟩, ht⟩, hr⟩, hmem⟩, hi'⟩, ho⟩, _⟩ := hl
        have hsize := hv
        simp only [Net.valid, Bool.and_eq_true, beq_iff_eq] at hsize
        refine ⟨hi, hsize.1.1, hen, Net.valid_sat hv, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          specialize ht q hq
          unfold checkTextPort at ht
          split at ht <;> simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
            Bool.and_eq_true, Bool.false_eq_true] at ht
          · exact fun he => ht.resolve_left fun h0 => absurd (he.symm.trans h0) (by decide)
        · intro q hq
          specialize hr q hq
          unfold checkRomPort at hr
          split at hr <;> simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
            Bool.and_eq_true, Bool.false_eq_true] at hr
          · exact fun he => hr.resolve_left fun h0 => absurd (he.symm.trans h0) (by decide)
        · intro q hq
          specialize hmem q hq
          unfold checkMemPort at hmem
          split at hmem <;> simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hmem
          · exact fun he => hmem.resolve_left fun h0 => absurd (he.symm.trans h0) (by decide)
        · exact bytePorts_of_check hi'
        · exact bytePorts_of_check ho
      · contradiction
  · contradiction

/-- An enabled trace satisfying the algebraic rows, port histories and
state links of the partition runs to a zero exit with the stated output. -/
theorem cfgCircuit_halts_sound {e : Elf} {book : CfgBook} {input output : List UInt8}
    {frames : List (Nat × Array Word)}
    (hOk : book = partitionElf e ∧ e.imageOk = true)
    (hSat : CfgProofValid book input output frames) :
    Halts book.elf input output := by
  obtain ⟨n, t, hrun, hh, hout⟩ := runFrom_of_cfgProofValid hOk hSat
  exact ⟨n, t, by simpa only [run, Nat.zero_add] using hrun 0, hh, hout⟩

/-- A changed x10 value across any first link contradicts the register
constraint, independently of the remaining rows and the ELF. -/
#tooth cfgProof_wrong_reg_rejected :
    ∀ (book : CfgBook) (input output : List UInt8)
      (x y : Nat × Array Word) (rest : List (Nat × Array Word)),
      y.2[11]! ≠ x.2[50]! → ¬ CfgProofValid book input output (x :: y :: rest) := by
  rintro book input output x y rest hbad ⟨_, _, _, _, _, _, links, _⟩
  exact hbad ((links 0 (by simp)).2 11 (by decide))

#assert_std_axioms
  cfgProofValid_of_checksCfgFrames
  cfgCircuit_halts_sound
  cfgProof_wrong_reg_rejected
end RvLift.Cfg
