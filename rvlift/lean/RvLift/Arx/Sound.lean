import RvLift.Arx.Ops
import Dsig.Tactics.StdAxioms

/-!
# A lifted region runs as its program says

`lift_sound`: for every configuration, region and entry state, if `lift` produces a program and
the entry state holds the region's code, keeps its stack slots away from that code, and gives
the program its inputs, and every condition register of the program's run is `1`, then running
the machine for the region's length leaves it running at the region's exit pc with every
register, the stack slots and the rest of memory as the lifter's final state says, read off the
program's registers. `lift_out` restates it for the words an `ArxCo` instance commits.

Sums the lifter keeps lazily (`Sym.off`) are written into registers where an operation reads them
(`force_ok`: the machine values do not change); a branch on a lazy sum being nonzero is a pending
condition (`lazy_ok`, `PendHolds`), and `finish_ok` shows that the condition registers the
region's end adds (`B.chk`, one per run of excluded values) imply every pending condition.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx

/-! ## Instructions that write a register and fall through -/

/-- What an instruction of `St.alu`'s classes writes on the machine, and the value. -/
def aluEval (s : State) : Instr → Option (Reg × Word)
  | .rtype op rd rs1 rs2 => some (rd, op.eval (s.reg rs1) (s.reg rs2))
  | .itype op rd rs1 imm => some (rd, op.eval (s.reg rs1) imm)
  | .shiftiop op rd rs1 sh => some (rd, op.eval (s.reg rs1) sh)
  | .rtypew op rd rs1 rs2 => some (rd, op.eval (s.reg rs1) (s.reg rs2))
  | .shiftiwop op rd rs1 sh => some (rd, op.evalW (s.reg rs1) sh)
  | .addiw rd rs1 imm => some (rd, addiwEval (s.reg rs1) imm)
  | .utype .lui rd imm => some (rd, uimm imm)
  | .utype .auipc rd imm => some (rd, s.pc + uimm imm)
  | _ => none

theorem step_alu {s : State} {i : Instr} {rd : Reg} {v : Word} (h : Fetched s i)
    (he : aluEval s i = some (rd, v)) : Effect s (step s) rd v (s.pc + 4) := by
  cases i
  case rtype => simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact step_rtype h
  case itype => simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact step_itype h
  case shiftiop => simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact step_shiftiop h
  case rtypew => simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact step_rtypew h
  case shiftiwop => simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact step_shiftiwop h
  case addiw => simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact step_addiw h
  case utype op _ _ =>
    cases op <;> simp only [aluEval, Option.some.injEq, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
    · exact step_lui h
    · exact step_auipc h
  all_goals simp [aluEval] at he

theorem lo32_sub (a b : Word) : lo32 (a - b) = lo32 a - lo32 b := by
  simp only [lo32]; bv_omega

theorem lo32_sext (i : BitVec 12) : lo32 (i.signExtend 64) = i.signExtend 32 := by
  ext k hk
  simp [lo32, BitVec.getElem_signExtend, show k < 64 by omega]

theorem addw_eq (a b : Word) : sext32 (lo32 a + lo32 b) = ((a + b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← BitVec.setWidth_add _ _ (by decide), ← sext_lo]

theorem subw_eq (a b : Word) : sext32 (lo32 a - lo32 b) = ((a - b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← lo32_sub, ← sext_lo]

/-- The lifter's registers read the machine's. -/
def RegsAgree (s0 : State) (inp : List Word) (σ : St) (s : State) : Prop :=
  ∀ r, s.reg r = (σ.rd r).val s0 (σ.b.vals inp)

/-- Every register symbol of the lifter is `Ok`. -/
def RegsOk (inp : List Word) (σ : St) : Prop := ∀ r, (σ.rd r).Ok (σ.b.vals inp)

section alu
variable {s0 : State} {inp : List Word} {σ : St} {s : State}

theorem alu_res {i : Instr} {rd : Reg} {b' : B} {y : Sym}
    (hl : inp.length = σ.b.nin) (hok : RegsOk inp σ) (hreg : RegsAgree s0 inp σ s) (hpc : s.pc = σ.pc)
    (h : σ.alu i = some (rd, b', y)) :
    ∃ v, aluEval s i = some (rd, v) ∧ Res (s0 := s0) inp σ.b (b', y) v := by
  cases i
  case rtype op rd' rs1 rs2 =>
    cases op <;> simp only [St.alu, Option.map_eq_some_iff, reduceCtorEq, false_and, exists_false] at h
    all_goals obtain ⟨p, hp, he⟩ := h; cases he; refine ⟨_, rfl, ?_⟩
    · have := add_res (s0 := s0) hl hp (hok rs1) (hok rs2); rw [← hreg, ← hreg] at this; exact this
    · have := sub_res (s0 := s0) hl hp (hok rs1) (hok rs2); rw [← hreg, ← hreg] at this; exact this
    · have := ltu_res (s0 := s0) hl hp (hok rs1) (hok rs2); rw [← hreg, ← hreg] at this; exact this
    · have := xor_res (s0 := s0) hl hp (hok rs1) (hok rs2); rw [← hreg, ← hreg] at this; exact this
    · have := or_res (s0 := s0) hl hp (hok rs1) (hok rs2); rw [← hreg, ← hreg] at this; exact this
    · have := and_res (s0 := s0) hl hp (hok rs1) (hok rs2); rw [← hreg, ← hreg] at this; exact this
  case itype op rd' rs1 imm =>
    cases op <;> simp only [St.alu, Option.map_eq_some_iff, reduceCtorEq, false_and, exists_false] at h
    all_goals obtain ⟨p, hp, he⟩ := h; cases he; refine ⟨_, rfl, ?_⟩
    · have := add_res (s0 := s0) hl hp (hok rs1) trivial; rw [← hreg] at this; exact this
    · have := ltu_res (s0 := s0) hl hp (hok rs1) trivial; rw [← hreg] at this; exact this
    · have := xor_res (s0 := s0) hl hp (hok rs1) trivial; rw [← hreg] at this; exact this
    · have := or_res (s0 := s0) hl hp (hok rs1) trivial; rw [← hreg] at this; exact this
    · have := and_res (s0 := s0) hl hp (hok rs1) trivial; rw [← hreg] at this; exact this
  case shiftiop op rd' rs1 sh =>
    cases op <;> simp only [St.alu, Option.map_eq_some_iff] at h
    all_goals obtain ⟨p, hp, he⟩ := h; cases he; refine ⟨_, rfl, ?_⟩
    · have := shl_res (s0 := s0) hl hp (hok rs1); rw [← hreg] at this; exact this
    · have := shr_res (s0 := s0) hl hp (hok rs1); rw [← hreg] at this; exact this
    · have := sar_res (s0 := s0) hl hp (hok rs1); rw [← hreg] at this; exact this
  case rtypew op rd' rs1 rs2 =>
    cases op <;> simp only [St.alu, Option.map_eq_some_iff, reduceCtorEq, false_and, exists_false] at h
    all_goals obtain ⟨p, hp, he⟩ := h; cases he; refine ⟨_, rfl, ?_⟩
    all_goals obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
    · have r1 := add_res (s0 := s0) hl h1 (hok rs1) (hok rs2)
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
      rw [r1.2.2, ← hreg, ← hreg, ← addw_eq] at r2
      exact Res.seq r1 r2
    · have r1 := sub_res (s0 := s0) hl h1 (hok rs1) (hok rs2)
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
      rw [r1.2.2, ← hreg, ← hreg, ← subw_eq] at r2
      exact Res.seq r1 r2
  case shiftiwop op rd' rs1 sh =>
    have hk : sh.toNat < 32 := sh.isLt
    cases op <;> simp only [St.alu, Option.map_eq_some_iff] at h
    all_goals obtain ⟨p, hp, he⟩ := h; cases he; refine ⟨_, rfl, ?_⟩
    · have := shlSar_res (s0 := s0) hl hp (hok rs1)
      rw [← hreg, Nat.add_zero, ← slliw_eq _ _ hk] at this; exact this
    · split at hp
      · rename_i h0
        have := shlSar_res (s0 := s0) hl hp (hok rs1)
        rw [← hreg, Nat.add_zero, ← sext_lo] at this
        simp only [SOp.evalW, BitVec.ushiftRight_eq', h0, BitVec.ushiftRight_zero]; exact this
      · rename_i h0
        have := shlShr_res (s0 := s0) hl hp (hok rs1)
        rw [← hreg, ← srliw_eq _ _ (by omega) hk] at this; exact this
    · have := shlSar_res (s0 := s0) hl hp (hok rs1)
      rw [← hreg, Nat.add_zero, ← sraiw_eq _ _ hk] at this; exact this
  case addiw rd' rs1 imm =>
    simp only [St.alu, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, he⟩ := h; cases he; refine ⟨_, rfl, ?_⟩
    obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
    have r1 := add_res (s0 := s0) hl h1 (hok rs1) trivial
    have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, ← hreg, Nat.add_zero, ← sext_lo] at r2
    simp only [Sym.val] at r2
    rw [show lo32 (s.reg rs1 + imm.signExtend 64) = lo32 (s.reg rs1) + imm.signExtend 32 by
      rw [← lo32_sext]; exact BitVec.setWidth_add _ _ (by decide)] at r2
    exact Res.seq r1 r2
  case utype op rd' imm =>
    cases op <;> simp only [St.alu, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
      refine ⟨_, rfl, Res.self trivial ?_⟩
    · rfl
    · simp only [Sym.val, hpc]
  all_goals simp [St.alu] at h

end alu

/-! ## The invariants -/

/-- An input word at entry: a register, or the eight bytes at the stack pointer plus `o`. -/
def srcVal (s0 : State) : Src → Word
  | .reg r => s0.reg r
  | .slot o => s0.mem.read64 (s0.reg 2 + o)

/-- The lifter's own invariant: every symbol names a register of the program so far. -/
structure OkInv (cfg : Cfg) (inp : List Word) (σ : St) : Prop where
  nin : inp.length = σ.b.nin
  regs : RegsOk inp σ
  log : ∀ e ∈ σ.log, e.2.Ok (σ.b.vals inp)
  slots : SlotsIn cfg.slots σ.log
  conds : ∀ q ∈ σ.conds.toList, q < (σ.b.vals inp).length
  pend : ∀ e ∈ σ.pend, (Sym.reg e.1 e.2.1).Ok (σ.b.vals inp)

/-- `σ'` continues `σ`: its ops, condition registers, pcs and pending conditions extend `σ`'s. -/
def St.Le (σ σ' : St) : Prop :=
  σ.b.Ext σ'.b ∧ (∃ t, σ'.conds.toList = σ.conds.toList ++ t) ∧ (∃ t, σ'.pcs.toList = σ.pcs.toList ++ t) ∧
    (∃ t, σ'.pend = σ.pend ++ t)

theorem St.Le.refl (σ : St) : σ.Le σ := ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem St.Le.trans {a b c : St} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := by
  obtain ⟨e1, ⟨t1, c1⟩, ⟨u1, p1⟩, ⟨w1, q1⟩⟩ := h1
  obtain ⟨e2, ⟨t2, c2⟩, ⟨u2, p2⟩, ⟨w2, q2⟩⟩ := h2
  exact ⟨e1.trans e2, ⟨t1 ++ t2, by rw [c2, c1, List.append_assoc]⟩, ⟨u1 ++ u2, by rw [p2, p1, List.append_assoc]⟩,
    ⟨w1 ++ w2, by rw [q2, q1, List.append_assoc]⟩⟩

/-- The machine state agrees with the lifter's state at the program registers `σ.b.vals inp`. -/
structure Agrees (s0 : State) (inp : List Word) (σ : St) (s : State) : Prop where
  running : s.status = .running
  pc : s.pc = σ.pc
  regs : RegsAgree s0 inp σ s
  mem : s.mem = frameMem s0.mem (s0.reg 2) (Sym.val s0 (σ.b.vals inp)) σ.log
  input : s.input = s0.input
  output : s.output = s0.output

theorem St.set_rd (σ : St) (rd : Reg) (y : Sym) (r : Reg) :
    (σ.set rd y).rd r = if r = rd ∧ r ≠ 0 then y else σ.rd r := by
  unfold St.set St.rd
  by_cases h0 : rd = 0
  · subst h0; by_cases hr : r = 0 <;> simp [hr]
  · by_cases hr : r = rd
    · subst hr; simp [h0]
    · simp [h0, hr]

theorem Sym.ok_append_ok {vs : List Word} (t : List Word) {y : Sym} (h : y.Ok vs) : y.Ok (vs ++ t) := by
  cases y with
  | reg r nz =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rw [getD_append_lt h1]; exact h2⟩
  | off r nz c w =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rw [getD_append_lt h1]; exact h2⟩
  | _ => trivial

section fields
variable (σ : St) (rd : Reg) (b : B) (y : Sym) (pc' : Word)
@[simp] theorem wrTo_b : (σ.wrTo rd b y pc').b = b := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_log : (σ.wrTo rd b y pc').log = σ.log := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_conds : (σ.wrTo rd b y pc').conds = σ.conds := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pcs : (σ.wrTo rd b y pc').pcs = σ.pcs := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pend : (σ.wrTo rd b y pc').pend = σ.pend := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pc : (σ.wrTo rd b y pc').pc = pc' := rfl
theorem wrTo_rd (r : Reg) : (σ.wrTo rd b y pc').rd r = if r = rd ∧ r ≠ 0 then y else σ.rd r := by
  have := St.set_rd { σ with b := b } rd y r
  simp only [St.wrTo, St.rd] at this ⊢
  exact this
end fields

section inv
variable {cfg : Cfg} {s0 : State} {inp : List Word}

theorem OkInv.ext {σ : St} {b' : B} (h : OkInv cfg inp σ) (he : σ.b.Ext b') : OkInv cfg inp { σ with b := b' } := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨by rw [he.1]; exact h.nin, fun r => ?_, fun e hm => ?_, h.slots, fun q hq => ?_, fun e hm => ?_⟩
  · have := Sym.ok_append_ok t (h.regs r); rw [← ht] at this; exact this
  · have := Sym.ok_append_ok t (h.log e hm); rw [← ht] at this; exact this
  · have := h.conds q hq; show q < (b'.vals inp).length; rw [ht, List.length_append]; omega
  · have := Sym.ok_append_ok t (h.pend e hm); rw [← ht] at this; exact this

theorem Agrees.ext {σ : St} {s : State} {b' : B} (ha : Agrees s0 inp σ s) (h : OkInv cfg inp σ)
    (he : σ.b.Ext b') : Agrees s0 inp { σ with b := b' } s := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨ha.running, ha.pc, fun r => ?_, ?_, ha.input, ha.output⟩
  · rw [ha.regs r]; show _ = (σ.rd r).val s0 (b'.vals inp); rw [ht, (Sym.ok_append t (h.regs r)).2]
  · rw [ha.mem]; show _ = frameMem s0.mem (s0.reg 2) (Sym.val s0 (b'.vals inp)) σ.log
    rw [ht]; exact frameMem_congr _ _ _ _ _ (fun e he => (Sym.ok_append t (h.log e he)).2.symm)

theorem wrTo_ok {σ : St} {rd : Reg} {b' : B} {y : Sym} {v pc' : Word} (h : OkInv cfg inp σ)
    (hr : Res (s0 := s0) inp σ.b (b', y) v) : OkInv cfg inp (σ.wrTo rd b' y pc') ∧ σ.Le (σ.wrTo rd b' y pc') := by
  have h1 := h.ext hr.1
  refine ⟨⟨by rw [wrTo_b]; exact h1.nin, fun r => ?_, by rw [wrTo_log, wrTo_b]; exact h1.log,
    by rw [wrTo_log]; exact h1.slots, by rw [wrTo_conds, wrTo_b]; exact h1.conds,
    by rw [wrTo_pend, wrTo_b]; exact h1.pend⟩,
    by rw [St.Le, wrTo_b, wrTo_conds, wrTo_pcs, wrTo_pend]; exact ⟨hr.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩⟩
  · show ((σ.wrTo rd b' y pc').rd r).Ok ((σ.wrTo rd b' y pc').b.vals inp)
    rw [wrTo_rd, wrTo_b]
    split
    · exact hr.2.1
    · exact h1.regs r

theorem wrTo_agrees {σ : St} {s s' : State} {rd : Reg} {b' : B} {y : Sym} {v pc' : Word} (ha : Agrees s0 inp σ s)
    (h : OkInv cfg inp σ) (hr : Res (s0 := s0) inp σ.b (b', y) v) (he : Effect s s' rd v pc') :
    Agrees s0 inp (σ.wrTo rd b' y pc') s' := by
  have a1 := ha.ext h hr.1
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := he
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, ?_, by rw [hin]; exact ha.input, by rw [hout]; exact ha.output⟩
  · rw [hreg r]
    show _ = ((σ.wrTo rd b' y pc').rd r).val s0 ((σ.wrTo rd b' y pc').b.vals inp)
    rw [wrTo_rd, wrTo_b]
    split
    · exact hr.2.2.symm
    · exact a1.regs r
  · rw [hmem, wrTo_log, wrTo_b]; exact a1.mem

theorem if_r0 {α : Type} {r : Reg} {a c : α} : (if r = 0 ∧ r ≠ 0 then a else c) = c := by simp

theorem agrees_move {σ : St} {s s' : State} {b' : B} {pc' : Word} {cs : Array Nat} (ha : Agrees s0 inp σ s)
    (h : OkInv cfg inp σ) (he : σ.b.Ext b') (hef : Effect s s' 0 0 pc') :
    Agrees s0 inp { σ with b := b', pc := pc', conds := cs } s' := by
  have a1 := ha.ext h he
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := hef
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, by rw [hmem]; exact a1.mem,
    by rw [hin]; exact ha.input, by rw [hout]; exact ha.output⟩
  rw [hreg r, if_r0]
  exact a1.regs r

theorem bit_eq_one {c : Bool} (h : bit c = 1) : c = true := by cases c <;> simp_all [bit]

theorem dirCond_res {b : B} {op : BOp} {x y : Sym} {d : Bool} {p : B × Sym} (hl : inp.length = b.nin)
    (h : b.dirCond op x y d = some p) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (bit (if d then op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))
      else !op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp)))) := by
  unfold B.dirCond at h
  obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have r1 := cond_res (s0 := s0) hl h1 hx hy
  cases d
  · have r2 := not1_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, bit_xor_one] at r2
    exact Res.seq r1 r2
  · simp only [ite_true, Option.some.injEq] at h2 ⊢; subst h2; exact r1

theorem updLog_mem {log : List (Word × Sym)} {o : Word} {y : Sym} {e : Word × Sym} (h : e ∈ updLog log o y) :
    e ∈ log ∨ e = (o, y) := by
  unfold updLog at h
  split at h
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
    split
    · exact Or.inr rfl
    · exact Or.inl he'
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)

theorem branchTo_ok {σ σ' : St} {p : B × Sym} {pc' : Word} {v : Word} (h : OkInv cfg inp σ)
    (r : Res (s0 := s0) inp σ.b p v) (hb : σ.branchTo p pc' = some σ') :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧ σ' = { σ with b := p.1, pc := pc', conds := σ'.conds } ∧
      ((∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) → v = 1) := by
  have hok := h.ext r.1
  unfold St.branchTo at hb
  split at hb
  · rename_i c hc2
    split at hb
    · rename_i hc1
      simp only [Option.some.injEq] at hb; subst hb
      refine ⟨⟨hok.nin, hok.regs, hok.log, hok.slots, hok.conds, hok.pend⟩, ⟨r.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩, rfl, rfl,
        fun _ => ?_⟩
      rw [← r.2.2, hc2, hc1]; rfl
    · simp at hb
  · rename_i q nz hc2
    simp only [Option.some.injEq] at hb; subst hb
    have hq := r.2.1; rw [hc2] at hq
    refine ⟨⟨hok.nin, hok.regs, hok.log, hok.slots, fun x hx => ?_, hok.pend⟩,
      ⟨r.1, ⟨[q], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩, rfl, rfl,
      fun hc => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hok.conds x hx
      · exact hq.1
    · rw [← r.2.2, hc2]; exact hc q (by simp)
  · simp at hb

theorem liftCore_ok (hS : ∀ a ∈ cfg.slots, ∀ c ∈ cfg.slots, a = c ∨ Apart a c)
    (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftCore cfg σ i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s i → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        Agrees s0 inp σ' (step s) := by
  unfold liftCore at hl
  split at hl
  · -- jal
    rename_i rd imm
    split at hl
    · rename_i ht
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hr : Res (s0 := s0) inp σ.b (σ.b, .const (σ.pc + 4)) (σ.pc + 4) := Res.self trivial rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + imm.signExtend 64) h hr
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ => ?_⟩
      have he := step_jal hf (by rw [ha.pc]; exact ht)
      rw [ha.pc] at he
      exact wrTo_agrees ha h hr he
    · simp at hl
  · -- jalr
    rename_i rd rs1 imm
    split at hl
    · rename_i c hc
      split at hl
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hr : Res (s0 := s0) inp σ.b (σ.b, .const (σ.pc + 4)) (σ.pc + 4) := Res.self trivial rfl
        obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := (c + imm.signExtend 64) &&& ~~~1) h hr
        refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ => ?_⟩
        have hx : s.reg rs1 = c := by rw [ha.regs rs1, hc]; rfl
        have he := step_jalr hf (by rw [hx]; exact ht)
        rw [ha.pc, hx] at he
        exact wrTo_agrees ha h hr he
      · simp at hl
    · simp at hl
  · -- branch
    rename_i op rs1 rs2 imm
    split at hl
    · simp at hl
    · rename_i d dirs''
      obtain ⟨σ'', hb, he⟩ := Option.map_eq_some_iff.1 hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold St.branch at hb
      split at hb
      · simp at hb
      · rename_i hal
        obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 hb
        have r := dirCond_res (s0 := s0) h.nin hp (h.regs rs1) (h.regs rs2)
        obtain ⟨k1, k2, k3, k4, k5⟩ := branchTo_ok h r hq
        refine ⟨k1, k2, k3, fun s ha hf hc => ?_⟩
        have h1 := k5 hc
        rw [← ha.regs, ← ha.regs] at h1
        have hb1 := bit_eq_one h1
        have hcd : op.cond (s.reg rs1) (s.reg rs2) = d := by
          cases d
          · simpa using hb1
          · simpa using hb1
        have hal' : d = true → aligned4 (σ.pc + imm.signExtend 64) = true := by
          intro hd; subst hd
          cases ha4 : aligned4 (σ.pc + imm.signExtend 64)
          · exact absurd (by simp [ha4]) hal
          · rfl
        have hef := step_branch hf (fun hcnd => by rw [ha.pc]; exact hal' (by rw [← hcd]; exact hcnd))
        rw [hcd, ha.pc] at hef
        rw [k4]
        exact agrees_move ha h r.1 hef
  · -- ld
    rename_i rd rs1 imm
    split at hl
    · rename_i c hc
      split at hl
      · rename_i ho
        obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 hl
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hload : y.Ok (σ.b.vals inp) ∧ ∀ s, Agrees s0 inp σ s →
            y.val s0 (σ.b.vals inp) = s.mem.read64 (s0.reg 2 + (c + imm.signExtend 64)) := by
          unfold St.load at hy
          split at hy
          · rename_i e he
            simp only [Option.some.injEq] at hy; subst hy
            have hm := List.mem_of_find?_eq_some he
            refine ⟨h.log e hm, fun s ha => ?_⟩
            rw [ha.mem, read_frameMem cfg.slots hS _ _ _ ho _ _ h.slots, he]
          · rename_i hn
            split at hy
            · rename_i hsrc
              simp only [Option.some.injEq] at hy; subst hy
              have hidx : cfg.srcs.idxOf (.slot (c + imm.signExtend 64)) < cfg.srcs.length :=
                List.idxOf_lt_length_of_mem hsrc
              have hlen : cfg.srcs.length ≤ (σ.b.vals inp).length := by
                rw [B.vals_length h.nin, ← h.nin, hinp, List.length_map]; omega
              refine ⟨⟨by omega, mask_ones _⟩, fun s ha => ?_⟩
              rw [ha.mem, read_frameMem cfg.slots hS _ _ _ ho _ _ h.slots, hn]
              simp only [Sym.val]
              obtain ⟨t, ht, _⟩ := evalOps_prefix σ.b.ops.toList inp
              rw [B.vals, ht, getD_append_lt (by rw [hinp, List.length_map]; exact hidx), hinp]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
              simp only [Option.map_some, Option.getD_some, List.getElem_idxOf, srcVal]
            · simp at hy
        have hr : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hload.1 rfl
        obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h hr
        refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ => ?_⟩
        have he := step_load hf
        have hx : s.reg rs1 = s0.reg 2 + c := by rw [ha.regs rs1, hc]; rfl
        rw [hx, ha.pc, LOp.load, BitVec.add_assoc, ← hload.2 s ha] at he
        exact wrTo_agrees ha h hr he
      · simp at hl
    · simp at hl
  · -- sd
    rename_i rs1 rs2 imm
    split at hl
    · rename_i c hc
      split at hl
      · rename_i ho
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine ⟨⟨h.nin, h.regs, fun e he => ?_, slotsIn_upd h.slots ho _, h.conds, h.pend⟩,
          ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩, rfl, fun s ha hf _ => ?_⟩
        · rcases updLog_mem he with he | rfl
          · exact h.log e he
          · exact h.regs rs2
        · obtain ⟨hmem, hef⟩ := step_store hf
          obtain ⟨hpc, hreg, -, hin, hout, hst⟩ := hef
          have hx : s.reg rs1 = s0.reg 2 + c := by rw [ha.regs rs1, hc]; rfl
          refine ⟨hst ▸ ha.running, by rw [show (step s).pc = _ from hpc, ha.pc], fun r => ?_, ?_,
            hin ▸ ha.input, hout ▸ ha.output⟩
          · have := hreg r
            rw [if_r0] at this
            rw [show (step s).reg r = _ from this]; exact ha.regs r
          · rw [hmem, hx, SWidth.store, BitVec.add_assoc, ha.mem, ha.regs rs2]
            exact write_frameMem cfg.slots hS _ _ _ ho _ _ _ h.slots
      · simp at hl
    · simp at hl
  · -- fence
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨⟨h.nin, h.regs, h.log, h.slots, h.conds, h.pend⟩, ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩, rfl,
      fun s ha hf _ => ?_⟩
    have hef := step_fence hf
    rw [ha.pc] at hef
    exact agrees_move (cs := σ.conds) ha h (B.Ext.refl _) hef
  · -- an instruction that writes a register and falls through
    obtain ⟨⟨rd, b', y⟩, ha', he⟩ := Option.map_eq_some_iff.1 hl
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    -- a machine state whose registers are the lifter's, for the parts that do not depend on one
    let s1 : State := ⟨σ.pc, fun r => (σ.rd r).val s0 (σ.b.vals inp), s0.mem, [], [], .running⟩
    have hreg1 : RegsAgree s0 inp σ s1 := by
      intro r
      show (if r = 0 then 0 else (σ.rd r).val s0 (σ.b.vals inp)) = _
      split
      · rename_i hr; subst hr; rfl
      · rfl
    obtain ⟨v1, -, r1⟩ := alu_res (s := s1) h.nin h.regs hreg1 rfl ha'
    obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h r1
    refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ => ?_⟩
    obtain ⟨v, hv, r⟩ := alu_res h.nin h.regs ha.regs ha.pc ha'
    have he := step_alu hf hv
    rw [ha.pc] at he
    exact wrTo_agrees ha h r he

/-! ## Sums written lazily, branches on them pending -/

/-- A pending condition holds on the program registers `vs`. -/
def PendHolds (vs : List Word) (e : Nat × Word × Word × Bool) : Prop :=
  offVal (vs.getD e.1 0) e.2.2.1 e.2.2.2 ≠ 0

theorem frameMem_map (m : Mem) (sp : Word) (f g : Sym → Word) (φ : Word × Sym → Word × Sym) :
    ∀ (log : List (Word × Sym)), (∀ e ∈ log, (φ e).1 = e.1 ∧ f (φ e).2 = g e.2) →
      frameMem m sp f (log.map φ) = frameMem m sp g log := by
  intro log h
  unfold frameMem
  induction log generalizing m with
  | nil => rfl
  | cons e log ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [(h e (List.mem_cons_self ..)).1, (h e (List.mem_cons_self ..)).2]
    exact ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- `σ'` is `σ` with symbols written into registers: the same machine values, more ops. -/
structure Forced (cfg : Cfg) (s0 : State) (inp : List Word) (σ σ' : St) : Prop where
  ok : OkInv cfg inp σ'
  le : σ.Le σ'
  pcs : σ'.pcs = σ.pcs
  pc : σ'.pc = σ.pc
  conds : σ'.conds = σ.conds
  pend : σ'.pend = σ.pend
  agrees : ∀ s, Agrees s0 inp σ s → Agrees s0 inp σ' s

theorem Forced.refl {σ : St} (h : OkInv cfg inp σ) : Forced cfg s0 inp σ σ :=
  ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, fun _ ha => ha⟩

theorem Forced.trans {a b c : St} (h1 : Forced cfg s0 inp a b) (h2 : Forced cfg s0 inp b c) :
    Forced cfg s0 inp a c :=
  ⟨h2.ok, h1.le.trans h2.le, h2.pcs.trans h1.pcs, h2.pc.trans h1.pc, h2.conds.trans h1.conds,
    h2.pend.trans h1.pend, fun s ha => h2.agrees s (h1.agrees s ha)⟩

theorem subst_rd {σ : St} {y y' : Sym} (hy : y.isOff = true) (r : Reg) :
    (σ.subst y y').rd r = if σ.rd r = y then y' else σ.rd r := by
  unfold St.rd St.subst
  by_cases h0 : r = 0
  · simp only [h0, ite_true]
    split
    · rename_i h; subst h; simp [Sym.isOff] at hy
    · rfl
  · simp [h0]

theorem force_ok {σ σ' : St} {y : Sym} (h : OkInv cfg inp σ) (hy : y.Ok (σ.b.vals inp))
    (hf : σ.force y = some σ') : Forced cfg s0 inp σ σ' := by
  unfold St.force at hf
  split at hf
  · rename_i hoff
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    have r := force_res (s0 := s0) h.nin hp hy
    obtain ⟨t, ht⟩ := r.1.vals (inp := inp)
    have h1 := h.ext r.1
    have hsym : ∀ z : Sym, z.Ok (σ.b.vals inp) →
        (if z = y then p.2 else z).Ok (p.1.vals inp) ∧
          (if z = y then p.2 else z).val s0 (p.1.vals inp) = z.val s0 (σ.b.vals inp) := by
      intro z hz
      split
      · rename_i hzy; subst hzy; exact ⟨r.2.1, r.2.2⟩
      · rw [ht]; exact Sym.ok_append t hz
    have hlog : ∀ e : Word × Sym, ((fun e : Word × Sym => if e.2 = y then (e.1, p.2) else e) e).1 = e.1 ∧
        ((fun e : Word × Sym => if e.2 = y then (e.1, p.2) else e) e).2 = if e.2 = y then p.2 else e.2 := by
      intro e; simp only; split <;> simp
    refine ⟨⟨h1.nin, fun r' => ?_, fun e he => ?_, ?_, h1.conds, h1.pend⟩,
      ⟨r.1, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩⟩, rfl, rfl, rfl, rfl,
      fun s ha => ?_⟩
    · show ((σ.subst y p.2).rd r').Ok (p.1.vals inp)
      rw [subst_rd hoff]; exact (hsym _ (h.regs r')).1
    · simp only [St.subst, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      rw [(hlog e0).2]; exact (hsym _ (h.log e0 he0)).1
    · show SlotsIn cfg.slots (σ.log.map _)
      refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        rw [(hlog e0).1]; exact h.slots.1 e0 he0
      · rw [List.map_map]
        have : ((·.1) ∘ fun e : Word × Sym => if e.2 = y then (e.1, p.2) else e) = (·.1) := by
          funext e; simp only [Function.comp]; split <;> rfl
        rw [this]; exact h.slots.2
    · refine ⟨ha.running, ha.pc, fun r' => ?_, ?_, ha.input, ha.output⟩
      · rw [ha.regs r']
        show _ = ((σ.subst y p.2).rd r').val s0 (p.1.vals inp)
        rw [subst_rd hoff]; exact (hsym _ (h.regs r')).2.symm
      · rw [ha.mem]
        show _ = frameMem s0.mem (s0.reg 2) (Sym.val s0 (p.1.vals inp)) (σ.log.map _)
        refine (frameMem_map _ _ _ _ _ σ.log (fun e he => ⟨(hlog e).1, ?_⟩)).symm
        rw [(hlog e).2]; exact (hsym _ (h.log e he)).2
  · simp only [Option.some.injEq] at hf; subst hf; exact Forced.refl h

theorem forceRegs_ok : ∀ (rs : List Reg) {σ σ' : St}, OkInv cfg inp σ → σ.forceRegs rs = some σ' →
    Forced cfg s0 inp σ σ'
  | [], σ, σ', h, hf => by
    simp only [St.forceRegs, Option.some.injEq] at hf; subst hf; exact Forced.refl h
  | r :: rs, σ, σ', h, hf => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
    have f1 := force_ok (s0 := s0) h (h.regs r) h1
    exact f1.trans (forceRegs_ok rs f1.ok h2)

theorem forceLog_ok : ∀ (n k : Nat) {σ σ' : St}, OkInv cfg inp σ → σ.forceLog n k = some σ' →
    Forced cfg s0 inp σ σ'
  | 0, k, σ, σ', h, hf => by
    simp only [St.forceLog, Option.some.injEq] at hf; subst hf; exact Forced.refl h
  | n + 1, k, σ, σ', h, hf => by
    simp only [St.forceLog] at hf
    split at hf
    · rename_i e he
      obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
      have f1 := force_ok (s0 := s0) h (h.log e (List.mem_of_getElem? he)) h1
      exact f1.trans (forceLog_ok n (k + 1) f1.ok h2)
    · simp only [Option.some.injEq] at hf; subst hf; exact Forced.refl h

theorem mkOff_ok {vs : List Word} {r : Nat} {m c : Word} {w : Bool} (h : (Sym.reg r m).Ok vs) :
    (mkOff r m c w).Ok vs ∧ (mkOff r m c w).val s0 vs = offVal (vs.getD r 0) c w := by
  unfold mkOff
  split
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨h, by simp [Sym.val, offVal]⟩
  · exact ⟨h, rfl⟩

theorem agrees_jump {σ : St} {s s' : State} {pc' : Word} {P : List (Nat × Word × Word × Bool)}
    (ha : Agrees s0 inp σ s) (hef : Effect s s' 0 0 pc') : Agrees s0 inp { σ with pc := pc', pend := P } s' := by
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := hef
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, by rw [hmem]; exact ha.mem,
    by rw [hin]; exact ha.input, by rw [hout]; exact ha.output⟩
  rw [hreg r, if_r0]
  exact ha.regs r

/-- An instruction the lifter reads lazily (`St.lazy`): adding a constant to a register or a lazy
sum, or a branch on a lazy sum being nonzero. -/
theorem lazy_ok {σ σ' : St} {i : Instr} {dirs dirs' : List Bool} (h : OkInv cfg inp σ)
    (hl : σ.lazy i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s i → (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) →
        Agrees s0 inp σ' (step s) := by
  unfold St.lazy at hl
  split at hl
  · -- addi
    rename_i rd rs1 imm
    have key : ∀ (y : Sym) (g : Word → Word), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 inp σ s → y.val s0 (σ.b.vals inp) = g (s.reg rs1) + imm.signExtend 64) →
        (∀ x, g x = x) →
        some (σ.wr rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 inp σ s → Fetched s (.itype .addi rd rs1 imm) →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → Agrees s0 inp σ' (step s) := by
      intro y g hy hv hg he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ => ?_⟩
      have he := step_itype hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha, hg]; exact he
    split at hl
    · rename_i r m hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := imm.signExtend 64) (w := false) hrk
      refine key _ id o1 (fun s ha => ?_) (fun _ => rfl) hl
      rw [o2, ha.regs rs1, hr]; rfl
    · rename_i r m c hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c + imm.signExtend 64) (w := false) hrk
      refine key _ id o1 (fun s ha => ?_) (fun _ => rfl) hl
      rw [o2, ha.regs rs1, hr]; simp [Sym.val, offVal, BitVec.add_assoc]
    · simp at hl
  · -- addiw
    rename_i rd rs1 imm
    have key : ∀ (y : Sym), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 inp σ s → y.val s0 (σ.b.vals inp) = addiwEval (s.reg rs1) imm) →
        some (σ.wr rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 inp σ s → Fetched s (.addiw rd rs1 imm) →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → Agrees s0 inp σ' (step s) := by
      intro y hy hv he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ => ?_⟩
      have he := step_addiw hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha]; exact he
    split at hl
    · rename_i r m hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      refine key _ (show (Sym.off r m (imm.signExtend 64) true).Ok _ from hrk) (fun s ha => ?_) hl
      rw [ha.regs rs1, hr]
      simp only [Sym.val]
      rw [show addiwEval ((σ.b.vals inp).getD r 0) imm =
        addiwEval (offVal ((σ.b.vals inp).getD r 0) 0 false) imm by simp [offVal], addiw_offVal]
      simp
    · rename_i r m c w hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      refine key _ (show (Sym.off r m (c + imm.signExtend 64) true).Ok _ from hrk) (fun s ha => ?_) hl
      rw [ha.regs rs1, hr]
      simp only [Sym.val]
      rw [addiw_offVal]
    · simp at hl
  · -- a branch on a lazy sum
    rename_i op rs1 rs2 imm
    split at hl
    · rename_i d dirs''
      split at hl
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨hne, hr2⟩, hal⟩ := hc
        split at hl
        · rename_i r m c w hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
          have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
          refine ⟨⟨h.nin, h.regs, h.log, h.slots, h.conds, fun e he => ?_⟩,
            ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[(r, m, c, w)], rfl⟩⟩, rfl, fun s ha hf hp => ?_⟩
          · rcases List.mem_append.1 he with he | he
            · exact h.pend e he
            · rw [List.mem_singleton.1 he]; exact hrk
          · have hv := hp (r, m, c, w) (by simp)
            have hx : s.reg rs1 = offVal ((σ.b.vals inp).getD r 0) c w := by rw [ha.regs rs1, hr]; rfl
            have hz : s.reg rs2 = 0 := by rw [hr2]; rfl
            have hcd : op.cond (s.reg rs1) (s.reg rs2) = d := by
              rw [hx, hz]
              unfold neZero at hne
              cases op <;> cases d <;> simp_all [BOp.cond, PendHolds]
            have hef := step_branch hf (fun hcnd => by
              rw [hcd] at hcnd; subst hcnd; rw [ha.pc]; simpa using hal)
            rw [hcd, ha.pc] at hef
            exact agrees_jump ha hef
        · simp at hl
      · simp at hl
    · simp at hl
  · simp at hl

/-- **One instruction**: lazily, or with its operands written and then as `liftCore` says. -/
theorem liftInstr_ok (hS : ∀ a ∈ cfg.slots, ∀ c ∈ cfg.slots, a = c ∨ Apart a c)
    (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftInstr cfg σ i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s i → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → Agrees s0 inp σ' (step s) := by
  unfold liftInstr at hl
  split at hl
  · rename_i p hp
    simp only [Option.some.injEq] at hl; subst hl
    obtain ⟨k1, k2, k3, k4⟩ := lazy_ok (s0 := s0) h hp
    exact ⟨k1, k2, k3, fun s ha hf _ hpd => k4 s ha hf hpd⟩
  · obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    have f := forceRegs_ok (s0 := s0) _ h h1
    obtain ⟨k1, k2, k3, k4⟩ := liftCore_ok (s0 := s0) hS hinp f.ok h2
    exact ⟨k1, f.le.trans k2, k3.trans f.pcs, fun s ha hf hc _ => k4 s (f.agrees s ha) hf hc⟩

theorem liftOne_ok (hS : ∀ a ∈ cfg.slots, ∀ c ∈ cfg.slots, a = c ∨ Apart a c)
    (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftOne cfg σ dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ.pc ∈ σ'.pcs.toList ∧
      ∀ s, Agrees s0 inp σ s → s0.mem.read32 σ.pc = cfg.code σ.pc →
        (∀ o ∈ cfg.slots, Apart (s0.reg 2 + o) σ.pc) →
        (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → Agrees s0 inp σ' (step s) := by
  unfold liftOne at hl
  split at hl
  · rename_i hal
    split at hl
    · rename_i i hdec
      have hp : OkInv cfg inp { σ with pcs := σ.pcs.push σ.pc } := ⟨h.nin, h.regs, h.log, h.slots, h.conds, h.pend⟩
      obtain ⟨k1, k2, k3, k4⟩ := liftInstr_ok (s0 := s0) hS hinp hp hl
      refine ⟨k1, St.Le.trans (b := { σ with pcs := σ.pcs.push σ.pc }) ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[σ.pc], by simp⟩, ⟨[], by simp⟩⟩ k2, by rw [k3]; simp,
        fun s ha hcode hap hc hpd => k4 s ⟨ha.running, ha.pc, ha.regs, ha.mem, ha.input, ha.output⟩ ⟨ha.running,
          by rw [ha.pc]; exact hal, ?_⟩ hc hpd⟩
      show decode (s.mem.read32 s.pc) = some i
      rw [ha.mem, ha.pc, read32_frameMem _ _ _ _ _ (fun e he => hap e.1 (h.slots.1 e he)), hcode]
      exact hdec
    · simp at hl
  · simp at hl

theorem liftN_le (hS : ∀ a ∈ cfg.slots, ∀ c ∈ cfg.slots, a = c ∨ Apart a c)
    (hinp : inp = cfg.srcs.map (srcVal s0)) :
    ∀ (n : Nat) {σ σf : St} {dirs dirs' : List Bool}, OkInv cfg inp σ → liftN cfg n σ dirs = some (σf, dirs') →
      OkInv cfg inp σf ∧ σ.Le σf
  | 0, _, _, _, _, h, hl => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨h, St.Le.refl _⟩
  | n + 1, σ, σf, dirs, dirs', h, hl => by
    obtain ⟨⟨σ', d'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨k1, k2, -, -⟩ := liftOne_ok (s0 := s0) hS hinp h h1
    obtain ⟨m1, m2⟩ := liftN_le hS hinp n k1 h2
    exact ⟨m1, k2.trans m2⟩

theorem runFrom_succ {n k : Nat} {s : State} (h : s.status = .running) :
    runFrom (n + 1) k s = runFrom n (k + 1) (step s) := by
  simp [runFrom, h]

theorem liftN_sound (hS : ∀ a ∈ cfg.slots, ∀ c ∈ cfg.slots, a = c ∨ Apart a c)
    (hinp : inp = cfg.srcs.map (srcVal s0)) :
    ∀ (n : Nat) {σ σf : St} {dirs dirs' : List Bool} (s : State) (k : Nat), OkInv cfg inp σ → Agrees s0 inp σ s →
      liftN cfg n σ dirs = some (σf, dirs') →
      (∀ p ∈ σf.pcs.toList, s0.mem.read32 p = cfg.code p ∧ ∀ o ∈ cfg.slots, Apart (s0.reg 2 + o) p) →
      (∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
      (∀ e ∈ σf.pend, PendHolds (σf.b.vals inp) e) →
      Agrees s0 inp σf (runFrom n k s).2 ∧ (runFrom n k s).1 = k + n
  | 0, _, _, _, _, s, k, _, ha, hl, _, _, _ => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨ha, rfl⟩
  | n + 1, σ, σf, dirs, dirs', s, k, h, ha, hl, hpc, hc, hpd => by
    obtain ⟨⟨σ', d'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨k1, k2, k3, k4⟩ := liftOne_ok (s0 := s0) hS hinp h h1
    obtain ⟨-, ⟨e, ⟨tc, hcs⟩, ⟨tp, hps⟩, ⟨tq, hqs⟩⟩⟩ := liftN_le (s0 := s0) hS hinp n k1 h2
    have hp := hpc σ.pc (by rw [hps]; exact List.mem_append_left _ k3)
    have hc' : ∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1 := by
      intro q hq
      obtain ⟨t, ht⟩ := e.vals (inp := inp)
      have := hc q (by rw [hcs]; exact List.mem_append_left _ hq)
      rw [ht, getD_append_lt (k1.conds q hq)] at this
      exact this
    have hpd' : ∀ e' ∈ σ'.pend, PendHolds (σ'.b.vals inp) e' := by
      intro e' he'
      obtain ⟨t, ht⟩ := e.vals (inp := inp)
      have := hpd e' (by rw [hqs]; exact List.mem_append_left _ he')
      unfold PendHolds at this ⊢
      rw [ht, getD_append_lt (k1.pend e' he').1] at this
      exact this
    have a' := k4 s ha hp.1 hp.2 hc' hpd'
    rw [runFrom_succ ha.running]
    obtain ⟨r1, r2⟩ := liftN_sound hS hinp n (step s) (k + 1) k1 a' h2 hpc hc hpd
    exact ⟨r1, by rw [r2]; omega⟩

theorem start_ok (hinp : inp = cfg.srcs.map (srcVal s0)) (pc : Word) :
    OkInv cfg inp (St.start cfg pc) ∧ ∀ s, s = s0 → s0.status = .running → s0.pc = pc →
      Agrees s0 inp (St.start cfg pc) s := by
  have hv : (St.start cfg pc).b.vals inp = inp := rfl
  have hn : inp.length = cfg.srcs.length := by rw [hinp, List.length_map]
  refine ⟨⟨hn, fun r => ?_, by simp [St.start], ⟨by simp [St.start], by simp [St.start]⟩, by simp [St.start],
    by simp [St.start]⟩, ?_⟩
  · rw [hv]
    simp only [St.rd, St.start]
    split; · trivial
    split; · trivial
    split
    · rename_i _ _ hm
      exact ⟨by rw [hn]; exact List.idxOf_lt_length_of_mem hm, mask_ones _⟩
    · trivial
  · rintro s rfl hrun hpc
    refine ⟨hrun, hpc, fun r => ?_, rfl, rfl, rfl⟩
    rw [hv]
    simp only [St.rd, St.start]
    split
    · rename_i hr; subst hr; rfl
    split
    · rename_i _ hr; subst hr; simp [Sym.val]
    split
    · rename_i _ _ hm
      have hidx := List.idxOf_lt_length_of_mem hm
      simp only [Sym.val]
      rw [hinp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
      simp only [Option.map_some, Option.getD_some, List.getElem_idxOf, srcVal]
    · rfl

/-- **The region's end.** `St.finish` adds one condition register per check and writes every lazy
sum: the machine values are the same, and if the final condition registers are `1`, so are the
earlier ones and every pending condition holds. -/
theorem finish_ok {σ σf : St} (h : OkInv cfg inp σ) (hf : σ.finish = some σf) :
    OkInv cfg inp σf ∧ σf.pcs = σ.pcs ∧ σf.pc = σ.pc ∧ σ.b.Ext σf.b ∧
      (∀ s, Agrees s0 inp σ s → Agrees s0 inp σf s) ∧
      ((∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
        (∀ q ∈ σ.conds.toList, (σ.b.vals inp).getD q 0 = 1) ∧ ∀ e ∈ σ.pend, PendHolds (σ.b.vals inp) e) := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · rename_i hck
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hck
    obtain ⟨hcov, hks⟩ := hck
    have hr : ∀ k ∈ checksOf σ.pend, k.r < (σ.b.vals inp).length := by
      intro k hk; rw [B.vals_length h.nin]; exact (hks k hk).2
    obtain ⟨c1, -, c3, c4⟩ := chks_res (checksOf σ.pend) σ.b h.nin hr
    have h1 := h.ext c1
    have ok1 : OkInv cfg inp
        { σ with b := (σ.b.chks (checksOf σ.pend)).1, conds := σ.conds ++ (σ.b.chks (checksOf σ.pend)).2.toArray } := by
      refine ⟨h1.nin, h1.regs, h1.log, h1.slots, fun q hq => ?_, h1.pend⟩
      simp only [Array.toList_append, List.mem_append, List.toList_toArray] at hq
      rcases hq with hq | hq
      · exact h1.conds q hq
      · exact c3 q hq
    obtain ⟨σ2, h2, hf2⟩ := Option.bind_eq_some_iff.1 hf
    have f2 := forceRegs_ok (s0 := s0) _ ok1 h2
    obtain ⟨σ3, h3, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    have f3 := forceLog_ok (s0 := s0) _ _ f2.ok h3
    split at hf3
    · simp only [Option.some.injEq] at hf3; subst σ3
      have f := f2.trans f3
      refine ⟨f.ok, f.pcs, f.pc, c1.trans f.le.1, fun s ha => f.agrees s ?_, fun hc => ?_⟩
      · have a1 := ha.ext h c1
        exact ⟨a1.running, a1.pc, a1.regs, a1.mem, a1.input, a1.output⟩
      · obtain ⟨t, ht⟩ := f.le.1.vals (inp := inp)
        obtain ⟨t1, ht1⟩ := c1.vals (inp := inp)
        have hc1 : ∀ q ∈ σ.conds.toList ++ (σ.b.chks (checksOf σ.pend)).2,
            ((σ.b.chks (checksOf σ.pend)).1.vals inp).getD q 0 = 1 := by
          intro q hq
          have hq' : q ∈ σf.conds.toList := by
            rw [f.conds]; simpa [Array.toList_append] using hq
          have := hc q hq'
          rcases List.mem_append.1 hq with hq | hq
          · rw [ht, getD_append_lt (h1.conds q hq)] at this; exact this
          · rw [ht, getD_append_lt (c3 q hq)] at this; exact this
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · have := hc1 q (List.mem_append_left _ hq)
          rw [ht1, getD_append_lt (h.conds q hq)] at this; exact this
        · obtain ⟨k, hk, hcv⟩ := hcov e he
          obtain ⟨q, hq, hv⟩ := c4 k hk
          have h1q := hc1 q (List.mem_append_right _ hq)
          rw [hv] at h1q
          have hult := bit_eq_one h1q
          simp only [Chk.covers, Bool.and_eq_true, beq_iff_eq] at hcv
          obtain ⟨⟨her, hew⟩, hcov2⟩ := hcv
          unfold PendHolds
          rw [her, hew]
          exact chk_sound _ k.a k.K _ k.w (hks k hk).1 hult hcov2
    · simp at hf3
  · simp at hf

end inv

/-- `St.finish` leaves no lazy sum in a register or a stack slot. -/
theorem finish_noOff {σ σf : St} (hf : σ.finish = some σf) :
    (∀ r, (σf.rd r).isOff = false) ∧ ∀ e ∈ σf.log, e.2.isOff = false := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · obtain ⟨σ2, -, hf2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨σ3, -, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    split at hf3
    · rename_i hno
      simp only [Option.some.injEq] at hf3; subst hf3
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hno
      exact ⟨fun r => hno.1 r (List.mem_finRange r), hno.2⟩
    · simp at hf3
  · simp at hf

/-- **A lifted region runs as its program says.** For every configuration `cfg`, start `pc`,
length `n`, directions and lifted region `L` (`lift cfg pc n dirs = some L`), and every machine
state `s0` running at `pc`: let `inp` be the input words `cfg.srcs` names at `s0` and `vs` the
registers of the program's run on them (`evalOps inp L.prog.ops`). If every condition register
of `L` is `1` in `vs`, `s0`'s memory holds `cfg.code` at each pc of the region, and each stack slot
the region may touch lies eight bytes away from each of those pcs, then after `n` steps the
machine has executed `n` instructions, runs at `L.fin.pc`, and its registers, memory (the entry
memory with the region's stack slots written, `frameMem`), input and output are those
`Agrees s0 inp L.fin` reads off `vs`.

Who discharges the hypotheses: `hinp`, the condition registers and the program registers' values
come from the proof of the program's relation (`Dsig.Compiler.Arx.rel_sound`, `lift_out`)
with the input words wired to the machine state's; `hcode` from the ELF loader (the text segment
in memory, `RvLift.Elf.initState`) and from the code never being written; `hapart` from the
memory layout (the stack eight bytes or more from the text), a range check on the entry stack
pointer. -/
theorem lift_sound {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp : List Word) (hinp : inp = cfg.srcs.map (srcVal s0))
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hapart : ∀ p ∈ L.fin.pcs.toList, ∀ o ∈ cfg.slots, Apart (s0.reg 2 + o) p)
    (hcond : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1) :
    (run n s0).1 = n ∧ Agrees s0 inp L.fin (run n s0).2 := by
  unfold lift at hL
  split at hL
  · rename_i hok
    split at hL
    · rename_i σ hσ
      obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      have hS := slotsOk_spec hok
      obtain ⟨o1, a1⟩ := start_ok (cfg := cfg) hinp pc
      obtain ⟨okσ, -⟩ := liftN_le (s0 := s0) hS hinp n o1 hσ
      obtain ⟨-, fpcs, -, -, fag, fc⟩ := finish_ok (s0 := s0) okσ hfin
      obtain ⟨hc1, hc2⟩ := fc hcond
      obtain ⟨r1, r2⟩ := liftN_sound hS hinp n s0 0 o1 (a1 s0 rfl hrun hpc) hσ
        (fun p hp => ⟨hcode p (by simp only at hp ⊢; rw [fpcs]; exact hp),
          hapart p (by simp only at hp ⊢; rw [fpcs]; exact hp)⟩) hc1 hc2
      exact ⟨by simpa [run] using r2, fag _ r1⟩
    · simp at hL
  · simp at hL

/-! ## In the words an `ArxCo` instance commits -/

/-- A symbol's value read off the program's output words `out`: a register symbol is the output
word that carries it. -/
def Lifted.outVal (L : Lifted) (s0 : State) (out : List Word) : Sym → Word
  | .reg i _ => out.getD (L.prog.outputs.idxOf i) 0
  | y => y.val s0 []

theorem getD_map_idxOf {outs : List Nat} {f : Nat → Word} {i : Nat} (h : i ∈ outs) :
    (outs.map f).getD (outs.idxOf i) 0 = f i := by
  have hi := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp

theorem outVal_eq {L : Lifted} {s0 : State} {inp : List Word} {y : Sym} (hn : y.isOff = false)
    (hy : ∀ i nz, y = .reg i nz → i ∈ L.prog.outputs) :
    L.outVal s0 (L.prog.eval inp) y = y.val s0 (evalOps inp L.prog.ops) := by
  cases y with
  | reg i nz =>
    simp only [Lifted.outVal, Prog.eval, Sym.val]
    exact getD_map_idxOf (hy i nz rfl)
  | off => simp [Sym.isOff] at hn
  | _ => rfl

theorem lift_prog {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) :
    L.prog = ⟨cfg.srcs.length, L.fin.b.ops.toList, outputsOf L.fin⟩ ∧
      (∀ r, (L.fin.rd r).isOff = false) ∧ ∀ e ∈ L.fin.log, e.2.isOff = false := by
  unfold lift at hL
  split at hL
  · split at hL
    · obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      exact ⟨rfl, finish_noOff hfin⟩
    · simp at hL
  · simp at hL

/-- **`lift_sound` for committed words.** If an `ArxCo` instance's input, advice and output
words `(inp, adv, out)` are in the relation of the lifted program (`Rel`, which `ArxCo` proves),
its input words are the machine's (`hinp`, the wiring), and its first `conds.size` output words
are `1` (public words the receiver pins), then the region runs as `lift_sound` says with every
register and stack slot read off the output words (`Lifted.outVal`). -/
theorem lift_out {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp adv out : List Word) (hinp : inp = cfg.srcs.map (srcVal s0))
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hapart : ∀ p ∈ L.fin.pcs.toList, ∀ o ∈ cfg.slots, Apart (s0.reg 2 + o) p)
    (hrel : Rel L.prog inp adv out) (hcond : ∀ q < L.fin.conds.size, out.getD q 0 = 1) :
    (run n s0).1 = n ∧ (run n s0).2.status = .running ∧ (run n s0).2.pc = L.fin.pc ∧
      (∀ r, (run n s0).2.reg r = L.outVal s0 out (L.fin.rd r)) ∧
      (run n s0).2.mem = frameMem s0.mem (s0.reg 2) (L.outVal s0 out) L.fin.log ∧
      (run n s0).2.input = s0.input ∧ (run n s0).2.output = s0.output := by
  have hout := rel_sound _ _ _ _ hrel
  obtain ⟨hp, hno1, hno2⟩ := lift_prog hL
  have hcond' : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have := hcond k (by simpa using hk)
    rw [hout, Prog.eval, hp] at this
    simp only [outputsOf] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by simpa using hk),
      List.getElem?_eq_getElem hk] at this
    simpa [hp] using this
  obtain ⟨r1, a⟩ := lift_sound hL s0 hrun hpc inp hinp hcode hapart hcond'
  have hmem : ∀ y : Sym, (y ∈ (List.finRange 32).map L.fin.rd ∨ y ∈ L.fin.log.map (·.2)) →
      L.outVal s0 out y = y.val s0 (evalOps inp L.prog.ops) := by
    intro y hy
    rw [hout]
    apply outVal_eq
    · rcases hy with hy | hy
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy; exact hno1 r
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact hno2 e he
    intro i nz rfl
    rw [hp]
    simp only [outputsOf, List.mem_append]
    right
    rw [List.mem_eraseDups]
    rcases hy with hy | hy
    · obtain ⟨r, -, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨r, List.mem_finRange r, by rw [hr]; simp [symOut]⟩)
    · obtain ⟨e, he, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, by rw [hr]; simp [symOut]⟩)
  refine ⟨r1, a.running, a.pc, fun r => ?_, ?_, a.input, a.output⟩
  · rw [a.regs r, hmem _ (Or.inl (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))]; rw [hp]; rfl
  · rw [a.mem]
    apply frameMem_congr
    intro e he
    rw [hmem _ (Or.inr (List.mem_map.2 ⟨e, he, rfl⟩)), hp]; rfl

#assert_std_axioms lift_sound lift_out liftN_sound liftInstr_ok liftCore_ok lazy_ok force_ok finish_ok chks_res
  chk_sound addiw_offVal alu_res read_frameMem write_frameMem
  add_res sub_res or_res and_res cond_res srliw_eq slliw_eq sraiw_eq sext_lo

end RvLift.Arx
