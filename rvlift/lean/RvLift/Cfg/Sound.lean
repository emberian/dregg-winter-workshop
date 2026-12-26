-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Wire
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

theorem cfgBook_complete {book : CfgBook} {input output : List UInt8} {n : Nat} {t : State}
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

#assert_std_axioms Net.valid_sat replay_sound expand_complete cfgBook_halts_sound cfgBook_complete
  proveInput_halts cfgKey_path_independent jalr_mask_order compressed_link short_read_count

end RvLift.Cfg
