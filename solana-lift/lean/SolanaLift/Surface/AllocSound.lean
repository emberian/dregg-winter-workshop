-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.TidySound

/-!
# The allocation keeps the meaning

`Ins.checks` is right to accept what it accepts: `tracks_ok` follows the instructions with what each place holds, and
`T.alloc_run` puts the instructions of a term together.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

/-- The end of the stack frame. -/
abbrev frame : UInt64 := 0x200001000

/-! ## Words of the stack -/

/-- The word `i` places below the end of the frame. -/
def slotVal (m : GuestMem) (i : Nat) : UInt64 := rd m.stack.data .b8 (4096 - 8 * (i + 1))

theorem slot_addr {i : Nat} (h : i < 64) : oS (frame + off (slotOff i)) = 4096 - 8 * (i + 1) ∧ 0x200000000 ≤ (frame + off (slotOff i)).toNat := by
  have : ∀ i < 64, (frame + off (slotOff i)).toNat = 0x200001000 - 8 * (i + 1) := by decide
  rw [oS_eq, this i h]; omega

section
variable {m : GuestMem} (F : Flat m) (big : 4096 ≤ m.stack.data.size) {i : Nat} (h : i < 64)
include big h

theorem slot_in : inS m .b8 (frame + off (slotOff i)) := by
  have := slot_addr h
  simp only [inS, show len .b8 = 8 from rfl]; omega

include F

theorem slot_load : m.load .b8 (frame + off (slotOff i)) = some (slotVal m i) := by
  rw [load_S F (slot_in big h), (slot_addr h).1]; rfl

/-- A store to a word of the stack. -/
theorem slot_store (v : UInt64) : ∃ m', m.store .b8 (frame + off (slotOff i)) v = some m' ∧ Flat m' ∧ 4096 ≤ m'.stack.data.size ∧
    m'.input = m.input ∧ m'.heap = m.heap ∧ m'.rodata = m.rodata ∧ slotVal m' i = v ∧ ∀ j, j < 64 → j ≠ i → slotVal m' j = slotVal m j := by
  have e := store_S F v (slot_in big h)
  obtain ⟨F', s, _, _, _⟩ := store_shape F e
  rw [(slot_addr h).1] at e F' s
  have v1 : slotVal (upS m (writeBytesLE m.stack.data (4096 - 8 * (i + 1)) .b8 v)) i = v := by
    unfold slotVal; rw [dSS]; exact rd_same m.stack.data (4096 - 8 * (i + 1)) v (by omega)
  have v2 : ∀ j, j < 64 → j ≠ i → slotVal (upS m (writeBytesLE m.stack.data (4096 - 8 * (i + 1)) .b8 v)) j = slotVal m j := fun j hj n => by
    unfold slotVal; rw [dSS]
    exact rd_out m.stack.data (4096 - 8 * (i + 1)) (4096 - 8 * (j + 1)) .b8 .b8 v (by simp only [show len .b8 = 8 from rfl]; omega)
  have big' : 4096 ≤ (upS m (writeBytesLE m.stack.data (4096 - 8 * (i + 1)) .b8 v)).stack.data.size := by rw [s]; exact big
  exact ⟨_, e, F', big', by unfold upS; rfl, by unfold upS; rfl, by unfold upS; rfl, v1, v2⟩
end

/-! ## The memory with and without them -/

/-- Everything but the stack is the same. -/
structure Alike (m n : GuestMem) : Prop where
  input : m.input = n.input
  heap : m.heap = n.heap
  rodata : m.rodata = n.rodata

/-- `m` is the machine's memory where the program's is `n`: the same, unless variables are kept in the stack. -/
def MemRel (s : Bool) (m n : GuestMem) : Prop :=
  Flat m ∧ Flat n ∧ if s then Alike m n ∧ 4096 ≤ m.stack.data.size else m = n

/-- An address of the input. -/
theorem input_addr {o : Nat} (ho : o < 32768) {m : GuestMem} (F : Flat m) (w : MemWidth) :
    ¬ inS m w (0x400000000 + UInt64.ofNat o) ∧ ¬ inH m w (0x400000000 + UInt64.ofNat o) ∧ m.rodata.data.size < (0x400000000 + UInt64.ofNat o).toNat := by
  have := F.stackSize; have := F.heapSize; have := F.roSize; have := len_pos w
  have e : (0x400000000 + UInt64.ofNat o).toNat = 0x400000000 + o := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', show (0x400000000 : UInt64).toNat = 0x400000000 from rfl]; omega
  simp only [inS, inH, oS_eq, oH_eq, e]; omega

theorem load_input {s : Bool} {m n : GuestMem} (r : MemRel s m n) {b : UInt64} (hb : s = true → b = 0x400000000) {o : Nat} (ho : o < 32768)
    (w : MemWidth) : m.load w (b + UInt64.ofNat o) = n.load w (b + UInt64.ofNat o) := by
  obtain ⟨F, G, h⟩ := r
  cases s with
  | false => rw [show m = n from h]
  | true =>
    obtain ⟨A, _⟩ := (h : Alike m n ∧ _)
    rw [hb rfl]
    obtain ⟨a1, a2, a3⟩ := input_addr ho F w
    obtain ⟨b1, b2, b3⟩ := input_addr ho G w
    have ii : inI m w (0x400000000 + UInt64.ofNat o) = inI n w (0x400000000 + UInt64.ofNat o) := by simp only [inI, A.input]
    by_cases c : inI m w (0x400000000 + UInt64.ofNat o)
    · rw [load_I F c, load_I G (ii ▸ c), A.input]
    · rw [load_R F a1 c a2, load_R G b1 (ii ▸ c) b2, A.rodata]

theorem store_input {s : Bool} {m n : GuestMem} (r : MemRel s m n) {b : UInt64} (hb : s = true → b = 0x400000000) {o : Nat} (ho : o < 32768)
    (w : MemWidth) (v : UInt64) :
    (m.store w (b + UInt64.ofNat o) v = none ∧ n.store w (b + UInt64.ofNat o) v = none) ∨
    ∃ m' n', m.store w (b + UInt64.ofNat o) v = some m' ∧ n.store w (b + UInt64.ofNat o) v = some n' ∧ MemRel s m' n' ∧
      (s = true → m'.stack = m.stack) := by
  obtain ⟨F, G, h⟩ := r
  cases s with
  | false =>
    obtain rfl : m = n := h
    cases e : m.store w (b + UInt64.ofNat o) v with
    | none => exact .inl ⟨rfl, rfl⟩
    | some m' => exact .inr ⟨m', m', rfl, rfl, ⟨store_flat F e, store_flat F e, rfl⟩, fun x => by cases x⟩
  | true =>
    obtain ⟨A, big⟩ := (h : Alike m n ∧ _)
    rw [hb rfl]
    obtain ⟨a1, a2, a3⟩ := input_addr ho F w
    obtain ⟨b1, b2, b3⟩ := input_addr ho G w
    have ii : inI m w (0x400000000 + UInt64.ofNat o) = inI n w (0x400000000 + UInt64.ofNat o) := by simp only [inI, A.input]
    by_cases c : inI m w (0x400000000 + UInt64.ofNat o)
    · have e1 := store_I F v c
      have e2 := store_I G v (ii ▸ c)
      refine .inr ⟨_, _, e1, e2, ⟨store_flat F e1, store_flat G e2, ⟨?_, A.heap, A.rodata⟩, big⟩, fun _ => rfl⟩
      simp only [upI, A.input]
    · exact .inl ⟨store_none F v (by simp only [not_or]; exact ⟨a1, c, a2⟩), store_none G v (by simp only [not_or]; exact ⟨b1, ii ▸ c, b2⟩)⟩

theorem off_nat {o : Nat} (h : o < 32768) : off (.ofNat o) = UInt64.ofNat o := by
  have := off_toNat (.ofNat o)
  rw [Int16.toInt_ofNat_of_lt h] at this
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat']
  split at this <;> omega

/-! ## What an instruction gives -/

/-- The value of the instruction's variable, and the memory. -/
def Ins.res (S : Runtime) (e : Env) (n : GuestMem) : Ins → Option (UInt64 × GuestMem)
  | .mov _ a => some (a.val e, n)
  | .bin _ op a b => (op.eval (a.val e) (b.val e)).map fun v => (v, n)
  | .ld _ w b o => (n.load w (addr e b o)).map fun v => (v, n)
  | .st w b o a => (n.store w (addr e b o) (a.val e)).map fun n' => (0, n')
  | .sys _ f as => S f (as.map (Opd.val e)) n
  | _ => none

theorem Ins.step_res (S : Runtime) (e : Env) (n : GuestMem) (i : Ins) (h : i.plain = true ∨ ∃ x f as, i = .sys x f as) :
    i.step S e n = (i.res S e n).map fun p => ((match i.dest with | some x => e.set x p.1 | none => e), p.2) := by
  cases i <;> simp only [Ins.plain, Bool.false_eq_true, false_or, reduceCtorEq, exists_false, Bool.true_eq_false] at h <;>
    simp only [Ins.step, Ins.res, Ins.dest, Option.map_map, Function.comp_def, Option.map_some]

def Sym.holds (e : Env) (now v : UInt64) : Sym → Prop
  | .is a => v = a.val e
  | .neg a => v = 0 - a.val e
  | .new => v = now

/-- The facts are true of the registers and the stack. -/
structure Held.True (e : Env) (now : UInt64) (s : Bool) (K : Held) (R : Regs) (m : GuestMem) : Prop where
  reg : ∀ r y, (Loc.reg r, y) ∈ K → y.holds e now (R r)
  slot : ∀ n y, (Loc.slot n, y) ∈ K → s = true ∧ n < 64 ∧ y.holds e now (slotVal m n)

theorem mem_at {K : Held} {l : Loc} {y : Sym} : y ∈ K.at_ l ↔ (l, y) ∈ K := by
  simp only [Held.at_, List.mem_filterMap]
  constructor
  · rintro ⟨⟨l', y'⟩, h, e⟩
    split at e
    · rename_i c; simp only [Option.some.injEq] at e c; subst c; subst e; exact h
    · cases e
  · intro h; exact ⟨_, h, by simp⟩

theorem mem_into {K : Held} {l l' : Loc} {ss : List Sym} {y : Sym} : (l', y) ∈ K.into l ss ↔ (l' = l ∧ y ∈ ss) ∨ (l' ≠ l ∧ (l', y) ∈ K) := by
  simp only [Held.into, Held.drop, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨a, h, rfl, rfl⟩ | ⟨h, n⟩)
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨n, h⟩
  · rintro (⟨rfl, h⟩ | ⟨n, h⟩)
    · exact .inl ⟨y, h, rfl, rfl⟩
    · exact .inr ⟨h, n⟩

theorem Held.True.into_reg {e : Env} {now : UInt64} {s : Bool} {K : Held} {R : Regs} {m : GuestMem} (h : K.True e now s R m)
    (d : Reg) (v : UInt64) (ss : List Sym) (k : ∀ y ∈ ss, y.holds e now v) : (K.into (.reg d) ss).True e now s (R.set d v) m where
  reg r y hy := by
    rcases mem_into.mp hy with ⟨a, b⟩ | ⟨a, b⟩
    · cases a; rw [Regs.set_self]; exact k y b
    · rw [Regs.set_ne _ _ (by intro c; exact a (by rw [c]))]; exact h.reg r y b
  slot n y hy := by
    rcases mem_into.mp hy with ⟨a, _⟩ | ⟨_, b⟩
    · cases a
    · exact h.slot n y b

theorem Op.alu_eval {op : Op} (h : op ≠ .lo32) (im : Bool) (a b : UInt64) : evalAlu64 .v3 op.alu im a b = op.eval a b := by
  cases op <;> first | exact absurd rfl h | skip
  all_goals simp [Op.alu, Op.eval, evalAlu64, Version.swapSubImm, Version.enablePqr]

theorem Op.comm_eval {op : Op} (h : (op == .add || op == .mul || op == .and || op == .or || op == .xor) = true) (a b : UInt64) :
    op.eval a b = op.eval b a := by
  cases op <;> simp at h <;>
    simp only [Op.eval, UInt64.add_comm a, UInt64.mul_comm a, UInt64.and_comm a, UInt64.or_comm a, UInt64.xor_comm a]

/-- Where `isOp` says so, the machine's operation on what the two sides hold is the instruction's. -/
theorem isOp_ok {S : Runtime} {i : Ins} {o : AluOp} {A B : Sym} (h : i.isOp o A B = true) (im : Bool) {e : Env} {now a b : UInt64} {n : GuestMem}
    (ha : A.holds e now a) (hb : B.holds e now b) : (evalAlu64 .v3 o im a b).map (fun v => (v, n)) = i.res S e n := by
  cases i <;> simp only [Ins.isOp, Bool.false_eq_true] at h
  rename_i x op p q
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨nl, h⟩ := h
  simp only [Ins.res]
  congr 1
  rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, c⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · simp only [Sym.holds] at ha hb; rw [ha, hb]; exact Op.alu_eval nl im _ _
  · simp only [Sym.holds] at ha hb; rw [ha, hb, Op.alu_eval nl]; exact Op.comm_eval (by simp [c]) _ _
  · simp only [Sym.holds] at ha hb
    rw [ha, hb]
    simp only [evalAlu64, Op.eval, Option.some.injEq]
    rw [UInt64.zero_sub, UInt64.add_comm, ← UInt64.sub_eq_add_neg]

/-! ## Following the code of one instruction -/

/-- What is true on the way: the facts, the frame, and whether the instruction's effect has taken place. -/
structure Going (S : Runtime) (s : Bool) (i : Ins) (e : Env) (n : GuestMem) (now : UInt64) (K : Held) (did : Bool) (R : Regs) (m : GuestMem) : Prop where
  facts : K.True e now s R m
  frame : s = true → R rFp = frame
  mem : if did then ∃ n', i.res S e n = some (now, n') ∧ MemRel s m n' else MemRel s m n

theorem lo32_eval (a : UInt64) : evalAlu32 .v3 .and true a (sext32To64 (-1)) = some (a &&& 0xffffffff) := by
  simp only [evalAlu32, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [show (sext32To64 (-1)).toUInt32 = 0xffffffff from by decide]
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64, UInt32.toNat_and, UInt64.toNat_toUInt32,
    show (0xffffffff : UInt32).toNat = 2 ^ 32 - 1 from rfl, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem slotAt_eq {o : Int16} {n : Nat} (h : slotAt o = some n) : n < 64 ∧ slotOff n = o := by
  unfold slotAt at h
  simp only at h
  split at h
  · rename_i c; simp only [Option.some.injEq] at h; subst h; exact c
  · cases h

theorem track_ok {S : Runtime} {s : Bool} {i : Ins} {e : Env} {n : GuestMem} {now : UInt64} (hnow : ∀ v n', i.res S e n = some (v, n') → now = v)
    (hin : s = true → e vIn = 0x400000000) {ins : Insn} {K K' : Held} {did did' : Bool} {R : Regs} {m : GuestMem}
    (G : Going S s i e n now K did R m) (h : i.track s ins K did = some (K', did')) :
    (∃ R' m', stepR ins R m = some (R', m') ∧ Going S s i e n now K' did' R' m') ∨ (stepR ins R m = none ∧ i.res S e n = none ∧ did = false) := by
  have keep : ∀ d v, d < 10 → s = true → (R.set d v) rFp = frame := fun d v hd x => by
    rw [Regs.set_ne _ _ (by intro c; subst c; exact absurd hd (by decide))]; exact G.frame x
  have ne10 : ∀ d : Reg, d < 10 → d ≠ rFp := fun d hd c => by subst c; exact absurd hd (by decide)
  -- a register gets a value, and nothing else happens
  have moves : ∀ d v ss, d < 10 → (∀ y ∈ ss, y.holds e now v) → Going S s i e n now (K.into (.reg d) ss) did (R.set d v) m :=
    fun d v ss hd k => ⟨G.facts.into_reg d v ss k, keep d v hd, G.mem⟩
  -- the instruction's result
  have makes : ∀ d (o : Option UInt64) , d < 10 → did = false → (o.map fun v => (v, n)) = i.res S e n →
      (∃ R' m', (o.map fun v => (R.set d v, m)) = some (R', m') ∧ Going S s i e n now (K.into (.reg d) [.new]) true R' m') ∨
        ((o.map fun v => (R.set d v, m)) = none ∧ i.res S e n = none ∧ did = false) := by
    intro d o hd nd k
    cases o with
    | none => exact .inr ⟨rfl, k.symm, nd⟩
    | some v =>
      have r : i.res S e n = some (v, n) := k.symm
      have := hnow _ _ r; subst this
      have M := G.mem; rw [nd] at M
      exact .inl ⟨_, _, rfl, G.facts.into_reg d _ _ (by simp [Sym.holds]), keep d _ hd, n, r, M⟩
  unfold Ins.track at h
  split at h
  · -- a copy
    rename_i d r
    split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨_, _, rfl, moves d (R r) _ c.1 fun y hy => G.facts.reg r y (mem_at.mp hy)⟩
    · cases h
  · rename_i d c'
    split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨_, _, rfl, moves d _ _ c (by simp [Sym.holds, Opd.val])⟩
    · cases h
  · rename_i d c'
    split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨_, _, rfl, moves d _ _ c (by simp [Sym.holds, Opd.val])⟩
    · cases h
  · rename_i d c'
    split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine .inl ⟨_, _, rfl, moves d _ _ c fun y hy => ?_⟩
      simp only [List.mem_filterMap] at hy
      obtain ⟨z, hz, ez⟩ := hy
      have := G.facts.reg d z (mem_at.mp hz)
      cases z <;> simp only [Option.some.injEq, reduceCtorEq] at ez
      subst ez; simp only [Sym.holds] at this ⊢; rw [this]
    · cases h
  · -- an operation on two registers
    rename_i o d r _
    split at h
    · rename_i c
      obtain ⟨c1, c2, c3, c4⟩ := c
      simp only [List.any_eq_true] at c4
      obtain ⟨x, hx, y, hy, xy⟩ := c4
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact makes d _ c1 c3 (isOp_ok xy false (G.facts.reg d x (mem_at.mp hx)) (G.facts.reg r y (mem_at.mp hy)))
    · cases h
  · rename_i o d c' _ _
    split at h
    · rename_i c
      obtain ⟨c1, c3, c4⟩ := c
      simp only [List.any_eq_true] at c4
      obtain ⟨x, hx, xy⟩ := c4
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact makes d _ c1 c3 (isOp_ok xy true (G.facts.reg d x (mem_at.mp hx)) (by simp [Sym.holds, Opd.val]))
    · cases h
  · rename_i d c'
    split at h
    · rename_i x a b
      split at h
      · rename_i c
        obtain ⟨c1, rfl, c3, c4⟩ := c
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have ha := G.facts.reg d _ (mem_at.mp (by simpa using c4))
        refine makes d (evalAlu32 .v3 .and true (R d) (sext32To64 (-1))) c1 c3 ?_
        simp only [Sym.holds] at ha
        rw [lo32_eval, ha]; rfl
      · cases h
    · cases h
  · -- a load
    rename_i w d r o
    split at h
    · rename_i c
      obtain ⟨rfl, rfl, hs⟩ := c
      split at h
      · rename_i j hj
        split at h
        · rename_i c
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨j64, rfl⟩ := slotAt_eq hj
          have M : Flat m ∧ 4096 ≤ m.stack.data.size := by
            have M := G.mem
            subst hs
            cases did with
            | false => exact ⟨M.1, M.2.2.2⟩
            | true => obtain ⟨_, _, M⟩ := M; exact ⟨M.1, M.2.2.2⟩
          refine .inl ⟨R.set d (slotVal m j), m, ?_, moves d _ _ c fun y hy => (G.facts.slot j y (mem_at.mp hy)).2.2⟩
          simp only [stepR]; rw [G.frame hs, slot_load M.1 M.2 j64]; rfl
        · cases h
      · cases h
    · split at h
      · rename_i x w' b o'
        split at h
        · rename_i c
          obtain ⟨c1, c2, c3, rfl, rfl, c6, c7, c8⟩ := c
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hb := G.facts.reg r _ (mem_at.mp (by simpa using c8))
          simp only [Sym.holds, Opd.val] at hb
          have M := G.mem; rw [c3] at M
          refine makes d _ c1 c3 ?_
          rw [hb, off_nat c6, load_input M (fun x => by rw [c7 x]; exact hin x) c6]; rfl
        · cases h
      · cases h
  · -- a store
    rename_i w q r o
    split at h
    · rename_i c
      obtain ⟨rfl, rfl, hs⟩ := c
      split at h
      · rename_i j hj
        split at h
        · rename_i c
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨j64, rfl⟩ := slotAt_eq hj
          subst hs
          have tr : ∀ n', MemRel true m n' → ∃ m', m.store .b8 (frame + off (slotOff j)) (R r) = some m' ∧ MemRel true m' n' ∧
              slotVal m' j = R r ∧ ∀ k, k < 64 → k ≠ j → slotVal m' k = slotVal m k := by
            intro n' M
            obtain ⟨m', a1, a2, a3, a4, a5, a6, a7, a8⟩ := slot_store M.1 M.2.2.2 j64 (R r)
            have A := M.2.2.1
            exact ⟨m', a1, ⟨a2, M.2.1, ⟨a4.trans A.input, a5.trans A.heap, a6.trans A.rodata⟩, a3⟩, a7, a8⟩
          have fin : ∀ m', slotVal m' j = R r → (∀ k, k < 64 → k ≠ j → slotVal m' k = slotVal m k) →
              (K.into (.slot j) (K.at_ (.reg r))).True e now true R m' := by
            intro m' v1 v2
            refine ⟨fun r' y hy => ?_, fun k y hy => ?_⟩
            · rcases mem_into.mp hy with ⟨a, _⟩ | ⟨_, b⟩
              · cases a
              · exact G.facts.reg r' y b
            · rcases mem_into.mp hy with ⟨a, b⟩ | ⟨a, b⟩
              · cases a; rw [v1]; exact ⟨rfl, j64, G.facts.reg r y (mem_at.mp b)⟩
              · obtain ⟨t1, t2, t3⟩ := G.facts.slot k y b
                exact ⟨t1, t2, by rw [v2 k t2 (by intro z; exact a (by rw [z]))]; exact t3⟩
          have M := G.mem
          cases did with
          | false =>
            obtain ⟨m', a1, a2, a3, a4⟩ := tr n M
            exact .inl ⟨R, m', by simp only [stepR]; rw [G.frame rfl, a1]; rfl, fin m' a3 a4, G.frame, a2⟩
          | true =>
            obtain ⟨n', r1, M⟩ := M
            obtain ⟨m', a1, a2, a3, a4⟩ := tr n' M
            exact .inl ⟨R, m', by simp only [stepR]; rw [G.frame rfl, a1]; rfl, fin m' a3 a4, G.frame, n', r1, a2⟩
        · cases h
      · cases h
    · split at h
      · rename_i w' b o' a
        split at h
        · rename_i c
          obtain ⟨c1, c2, c3, rfl, rfl, c6, c7, c8, c9⟩ := c
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hb := G.facts.reg q _ (mem_at.mp (by simpa using c8))
          have ha := G.facts.reg r _ (mem_at.mp (by simpa using c9))
          simp only [Sym.holds, Opd.val] at hb
          simp only [Sym.holds] at ha
          have M := G.mem; rw [c3] at M
          rcases store_input M (b := e b) (fun x => by rw [c7 x]; exact hin x) c6 w (a.val e) with ⟨a1, a2⟩ | ⟨m', n', a1, a2, a3, a4⟩
          · refine .inr ⟨?_, ?_, c3⟩
            · simp only [stepR]; rw [hb, off_nat c6, ha, a1]; rfl
            · simp only [Ins.res, addr]; rw [a2]; rfl
          · have r1 : Ins.res S e n (.st w b o' a) = some (0, n') := by simp only [Ins.res, addr]; rw [a2]; rfl
            have := hnow _ _ r1; subst this
            refine .inl ⟨R, m', ?_, ⟨G.facts.reg, fun k y hy => ?_⟩, G.frame, n', r1, a3⟩
            · simp only [stepR]; rw [hb, off_nat c6, ha, a1]; rfl
            · obtain ⟨t1, t2, t3⟩ := G.facts.slot k y hy
              exact ⟨t1, t2, by simp only [slotVal, a4 t1] at t3 ⊢; exact t3⟩
        · cases h
      · cases h
  · rename_i w q o c'
    split at h
    · rename_i w' b o' a
      split at h
      · rename_i c
        obtain ⟨c1, c3, rfl, rfl, c6, c7, c8, rfl⟩ := c
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have hb := G.facts.reg q _ (mem_at.mp (by simpa using c8))
        simp only [Sym.holds, Opd.val] at hb
        have M := G.mem; rw [c3] at M
        rcases store_input M (b := e b) (fun x => by rw [c7 x]; exact hin x) c6 w (sext32To64 c') with ⟨a1, a2⟩ | ⟨m', n', a1, a2, a3, a4⟩
        · refine .inr ⟨?_, ?_, c3⟩
          · simp only [stepR]; rw [hb, off_nat c6, a1]; rfl
          · simp only [Ins.res, addr, Opd.val]; rw [a2]; rfl
        · have r1 : Ins.res S e n (.st w b o' (.k (sext32To64 c'))) = some (0, n') := by simp only [Ins.res, addr, Opd.val]; rw [a2]; rfl
          have := hnow _ _ r1; subst this
          refine .inl ⟨R, m', ?_, ⟨G.facts.reg, fun k y hy => ?_⟩, G.frame, n', r1, a3⟩
          · simp only [stepR]; rw [hb, off_nat c6, a1]; rfl
          · obtain ⟨t1, t2, t3⟩ := G.facts.slot k y hy
            exact ⟨t1, t2, by simp only [slotVal, a4 t1] at t3 ⊢; exact t3⟩
      · cases h
    · cases h
  · cases h

theorem tracks_ok {S : Runtime} {s : Bool} {i : Ins} {e : Env} {n : GuestMem} {now : UInt64} (hnow : ∀ v n', i.res S e n = some (v, n') → now = v)
    (hin : s = true → e vIn = 0x400000000) : ∀ (is : List Insn) {K K' : Held} {did did' : Bool} {R : Regs} {m : GuestMem},
    Going S s i e n now K did R m → i.tracks s is K did = some (K', did') →
    (∃ R' m', stepsR is R m = some (R', m') ∧ Going S s i e n now K' did' R' m') ∨ (stepsR is R m = none ∧ i.res S e n = none ∧ did = false)
  | [], K, K', did, did', R, m, G, h => by
    simp only [Ins.tracks, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨R, m, rfl, G⟩
  | ins :: is, K, K', did, did', R, m, G, h => by
    simp only [Ins.tracks, Option.bind_eq_some_iff] at h
    obtain ⟨⟨K1, did1⟩, h1, h2⟩ := h
    rcases track_ok hnow hin G h1 with ⟨R1, m1, e1, G1⟩ | ⟨e1, e2, e3⟩
    · simp only [stepsR, e1, Option.bind_some]
      rcases tracks_ok hnow hin is G1 h2 with a | ⟨a, b, c⟩
      · exact .inl a
      · -- the result was not there yet
        refine .inr ⟨a, b, ?_⟩
        cases did with
        | false => rfl
        | true => obtain ⟨n', r, _⟩ := G.mem; rw [b] at r; cases r
    · simp only [stepsR, e1, Option.bind_none]; exact .inr ⟨trivial, e2, e3⟩

end SolanaLift.Surface
