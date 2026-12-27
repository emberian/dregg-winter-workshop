-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.StepSound

/-!
# The memory of a deployed key is one tape

What a proof's memory argument gives is a sequence of memories `T 0, T 1, ..`, each a word at every address, and for each
enabled port of the circuit `(enable, time, address, before, after)`: the word at the address at that time is `before`, and the next memory
differs from it by `after` there (`PortOk`). A block's circuit numbers its own accesses with a cursor.

`recordCell_step`: the port or the three ports of one access move the cursor by its enable, and the memory at the cursor with it. The three
are the stack's, the heap's and the input's, and an enabled access has exactly one of them.

The read-only words and the ranges that a guest may touch are looked up outside of the circuit (`Outside`). `Runs` is `Does` for steps that
add ports.
-/

namespace SolanaLift.TrjittBatch.Emit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Cfg
set_option autoImplicit false

abbrev Memory := BitVec 64 → BitVec 64

def Memory.set (m : Memory) (a v : BitVec 64) : Memory := fun x => if x = a then v else m x

/-- What the memory argument says of a port. -/
def PortOk (T : Nat → Memory) (w : Wires) (p : Array Nat) : Prop :=
  w p[0]! = 1#64 → T (w p[1]!).toNat (w p[2]!) = w p[3]! ∧ T ((w p[1]!).toNat + 1) = (T (w p[1]!).toNat).set (w p[2]!) (w p[4]!)

/-- What the receiver of a proof looks up: the memories, the words of the read-only image, and the ranges that may be read or written. -/
structure Outside where
  tape : Nat → Memory
  ro : BitVec 64 → BitVec 64 → Prop
  allowed : BitVec 64 → BitVec 64 → BitVec 64 → Prop

/-- All ports of the circuit so far. -/
structure PortsOk (o : Outside) (s : Builder) (w : Wires) : Prop where
  stack : ∀ p ∈ s.stackPorts, PortOk o.tape w p
  heap : ∀ p ∈ s.heapPorts, PortOk o.tape w p
  input : ∀ p ∈ s.mapped, PortOk o.tape w p
  ro : ∀ p ∈ s.roPorts, w p[0]! = 1#64 → o.ro (w p[1]!) (w p[2]!)
  access : ∀ p ∈ s.access, w p[0]! = 1#64 → o.allowed (w p[1]!) (w p[2]!) (w p[3]!)

/-- What an access does to the memory at the cursor. -/
structure Moved (T : Nat → Memory) (s s' : Builder) (w : Wires) (en addr rd wr : Nat) : Prop where
  off : w en = 0#64 → w s'.cursor = w s.cursor
  read : w en = 1#64 → T (w s.cursor).toNat (w addr) = w rd
  on : w en = 1#64 → T (w s'.cursor).toNat = (T (w s.cursor).toNat).set (w addr) (w wr)

theorem does_band (x y : Nat) : Does (Static.band x y) fun _ r _ w => w r = w x &&& w y :=
  (does_gate _ _).mono fun _ _ _ _ _ _ p => by rw [p.1, eval_word, eval_word]

theorem does_bxor (x y : Nat) : Does (Static.bxor x y) fun _ r _ w => w r = w x ^^^ w y :=
  (does_linear _).mono fun _ _ _ _ _ _ p => by rw [p, eval_xor, eval_word, eval_word]

theorem quiet_ports {s s' : Builder} (g : Grown s s') : s'.stackPorts = s.stackPorts ∧ s'.heapPorts = s.heapPorts ∧ s'.mapped = s.mapped ∧
    s'.cursor = s.cursor ∧ s'.regs = s.regs ∧ s'.roPorts = s.roPorts ∧ s'.access = s.access := by
  have h := g.quiet
  have h1 := congrArg Builder.stackPorts h; have h2 := congrArg Builder.heapPorts h; have h3 := congrArg Builder.mapped h
  have h4 := congrArg Builder.cursor h; have h5 := congrArg Builder.regs h
  have h6 := congrArg Builder.roPorts h; have h7 := congrArg Builder.access h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The next time after an enabled access. -/
theorem next_time {w : Wires} {i c en : Nat} (h : w c = w i + w en ∧ (true = true → (w i).toNat + (w en).toNat = (w c).toNat)) :
    (w en = 0#64 → w c = w i) ∧ (w en = 1#64 → (w c).toNat = (w i).toNat + 1) :=
  ⟨fun e => by rw [h.1, e, BitVec.add_zero], fun e => by have := h.2 rfl; rw [e] at this; exact this.symm⟩

theorem recordCell_step {en addr rd wr : Nat} {frame : Bool} {s s' : Builder} (h : Static.recordCell en addr rd wr frame s = .ok ((), s')) :
    s'.regs = s.regs ∧ s.ws.size ≤ s'.ws.size ∧ (∀ i < s.ws.size, s'.ws[i]! = s.ws[i]!) ∧
    ∀ (o : Outside) (w : Wires), On w → (Holds s' w → Holds s w) ∧ (PortsOk o s' w → PortsOk o s w) ∧
      (Holds s' w → Good s w → Good s' w ∧ (PortsOk o s' w → Moved o.tape s s' w en addr rd wr)) := by
  -- The last two writes of the builder's own memory touch no row, wire or port.
  have fin : ∀ {t t' : Builder} {c : Nat}, (do
      modify fun s => {s with cursor := c}
      if (← val en) == 1 then
        let a ← val addr
        let old ← val rd
        let value ← val wr
        modify fun s => {s with cells := s.cells.insert a value, ops := s.ops.push (a,old,value)} : M Unit) t = .ok ((), t') →
      t'.cursor = c ∧ t'.regs = t.regs ∧ t'.ws = t.ws ∧ t'.rows = t.rows ∧ t'.muls = t.muls ∧ t'.constants = t.constants ∧
        t'.stackPorts = t.stackPorts ∧ t'.heapPorts = t.heapPorts ∧ t'.mapped = t.mapped ∧ t'.roPorts = t.roPorts ∧ t'.access = t.access := fun {t t' c} h => by
    obtain ⟨_, t₁, h₁, h⟩ := bind_ok h
    cases h₁
    obtain ⟨x, t₂, h₂, h⟩ := bind_ok h
    cases h₂
    split at h
    · obtain ⟨_, _, h₁, h⟩ := bind_ok h; cases h₁
      obtain ⟨_, _, h₁, h⟩ := bind_ok h; cases h₁
      obtain ⟨_, _, h₁, h⟩ := bind_ok h; cases h₁
      cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Static.recordCell at h
  obtain ⟨st, s₁, h₁, h⟩ := bind_ok h
  cases h₁
  obtain ⟨c, s₂, h₂, h⟩ := bind_ok h
  obtain ⟨g₂, k₂⟩ := does_add _ _ _ _ _ _ h₂
  cases frame
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨tag, s₃, h₃, h⟩ := bind_ok h
    obtain ⟨g₃, k₃⟩ := does_linear _ _ _ _ h₃
    obtain ⟨two, s₄, h₄, h⟩ := bind_ok h
    obtain ⟨g₄, k₄⟩ := does_lit _ _ _ _ h₄
    obtain ⟨d2, s₅, h₅, h⟩ := bind_ok h
    obtain ⟨g₅, k₅⟩ := does_bxor _ _ _ _ _ h₅
    obtain ⟨z2, s₆, h₆, h⟩ := bind_ok h
    obtain ⟨g₆, k₆⟩ := does_isZero _ _ _ _ h₆
    obtain ⟨stack, s₇, h₇, h⟩ := bind_ok h
    obtain ⟨g₇, k₇⟩ := does_band _ _ _ _ _ h₇
    obtain ⟨three, s₈, h₈, h⟩ := bind_ok h
    obtain ⟨g₈, k₈⟩ := does_lit _ _ _ _ h₈
    obtain ⟨d3, s₉, h₉, h⟩ := bind_ok h
    obtain ⟨g₉, k₉⟩ := does_bxor _ _ _ _ _ h₉
    obtain ⟨z3, s₁₀, h₁₀, h⟩ := bind_ok h
    obtain ⟨g₁₀, k₁₀⟩ := does_isZero _ _ _ _ h₁₀
    obtain ⟨heap, s₁₁, h₁₁, h⟩ := bind_ok h
    obtain ⟨g₁₁, k₁₁⟩ := does_band _ _ _ _ _ h₁₁
    obtain ⟨rest, s₁₂, h₁₂, h⟩ := bind_ok h
    obtain ⟨g₁₂, k₁₂⟩ := does_sub _ _ _ _ _ _ h₁₂
    obtain ⟨input, s₁₃, h₁₃, h⟩ := bind_ok h
    obtain ⟨g₁₃, k₁₃⟩ := does_sub _ _ _ _ _ _ h₁₃
    obtain ⟨_, s₁₄, h₁₄, h⟩ := bind_ok h
    cases h₁₄
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fin h
    have g := g₂.trans (g₃.trans (g₄.trans (g₅.trans (g₆.trans (g₇.trans (g₈.trans (g₉.trans (g₁₀.trans (g₁₁.trans (g₁₂.trans g₁₃))))))))))
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := quiet_ports g
    refine ⟨f2.trans p5, by rw [f3]; exact g.size, by rw [f3]; exact g.keep, fun o w on => ?_⟩
    have holds : Holds s' w ↔ Holds s₁₃ w := by unfold Holds; rw [f4, f5]
    refine ⟨fun q => ?_, fun q => ?_, fun q good => ?_⟩
    · exact (k₂ w on).1 ((k₃ w on).1 ((k₄ w on).1 ((k₅ w on).1 ((k₆ w on).1 ((k₇ w on).1 ((k₈ w on).1 ((k₉ w on).1 ((k₁₀ w on).1 ((k₁₁ w on).1
        ((k₁₂ w on).1 ((k₁₃ w on).1 (holds.1 q))))))))))))
    · exact ⟨fun p hp => q.stack p (by rw [f7]; exact Array.mem_push_of_mem _ (p1 ▸ hp)),
        fun p hp => q.heap p (by rw [f8]; exact Array.mem_push_of_mem _ (p2 ▸ hp)),
        fun p hp => q.input p (by rw [f9]; exact Array.mem_push_of_mem _ (p3 ▸ hp)),
        fun p hp => q.ro p (by rw [f10]; exact p6 ▸ hp), fun p hp => q.access p (by rw [f11]; exact p7 ▸ hp)⟩
    · have q₁₃ := holds.1 q
      have q₁₂ := (k₁₃ w on).1 q₁₃
      have q₁₁ := (k₁₂ w on).1 q₁₂
      have q₁₀ := (k₁₁ w on).1 q₁₁
      have q₉ := (k₁₀ w on).1 q₁₀
      have q₈ := (k₉ w on).1 q₉
      have q₇ := (k₈ w on).1 q₈
      have q₆ := (k₇ w on).1 q₇
      have q₅ := (k₆ w on).1 q₆
      have q₄ := (k₅ w on).1 q₅
      have q₃ := (k₄ w on).1 q₄
      have q₂ := (k₃ w on).1 q₃
      obtain ⟨good, a⟩ := (k₂ w on).2 q₂ good
      obtain ⟨good, e₃⟩ := (k₃ w on).2 q₃ good
      obtain ⟨good, e₄⟩ := (k₄ w on).2 q₄ good
      obtain ⟨good, e₅⟩ := (k₅ w on).2 q₅ good
      obtain ⟨good, e₆⟩ := (k₆ w on).2 q₆ good
      obtain ⟨good, e₇⟩ := (k₇ w on).2 q₇ good
      obtain ⟨good, e₈⟩ := (k₈ w on).2 q₈ good
      obtain ⟨good, e₉⟩ := (k₉ w on).2 q₉ good
      obtain ⟨good, e₁₀⟩ := (k₁₀ w on).2 q₁₀ good
      obtain ⟨good, e₁₁⟩ := (k₁₁ w on).2 q₁₁ good
      obtain ⟨good, e₁₂⟩ := (k₁₂ w on).2 q₁₂ good
      obtain ⟨good, e₁₃⟩ := (k₁₃ w on).2 q₁₃ good
      refine ⟨by unfold Good; rw [f3, f6]; exact good, fun ports => ?_⟩
      have t := next_time a
      rw [← f1] at t
      have ps := ports.stack #[stack, s.cursor, addr, rd, wr] (by rw [f7]; exact Array.mem_push_self)
      have ph := ports.heap #[heap, s.cursor, addr, rd, wr] (by rw [f8]; exact Array.mem_push_self)
      have pi := ports.input #[input, s.cursor, addr, rd, wr] (by rw [f9]; exact Array.mem_push_self)
      -- An enabled access has one of the three ports.
      have one : w en = 1#64 → w stack = 1#64 ∨ w heap = 1#64 ∨ w input = 1#64 := fun e => by
        have both : ¬ (w d2 = 0#64 ∧ w d3 = 0#64) := fun ⟨x, y⟩ => by
          rw [e₅, e₄.2.2] at x; rw [e₉, e₈.2.2] at y
          have x := (beq_xor _ _).1 x; have y := (beq_xor _ _).1 y
          exact absurd (x.symm.trans y) (by decide)
        rw [e₇, e₁₁, e₁₃.1, e₁₂.1, e₁₁, e₇, e₆, e₁₀, e]
        by_cases x : w d2 = 0#64
        · left; rw [ite_eq_left x]; decide
        · by_cases y : w d3 = 0#64
          · right; left; rw [ite_eq_left y]; decide
          · right; right; rw [ite_eq_right x, ite_eq_right y]; decide
      have done : w en = 1#64 → o.tape (w s.cursor).toNat (w addr) = w rd ∧
          o.tape ((w s.cursor).toNat + 1) = (o.tape (w s.cursor).toNat).set (w addr) (w wr) := fun e => by
        rcases one e with x | x | x
        · exact ps x
        · exact ph x
        · exact pi x
      exact ⟨t.1, fun e => (done e).1, fun e => by rw [t.2 e]; exact (done e).2⟩
  · simp only [↓reduceIte] at h
    obtain ⟨_, s₃, h₃, h⟩ := bind_ok h
    cases h₃
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fin h
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := quiet_ports g₂
    refine ⟨f2.trans p5, by rw [f3]; exact g₂.size, by rw [f3]; exact g₂.keep, fun o w on => ?_⟩
    have holds : Holds s' w ↔ Holds s₂ w := by unfold Holds; rw [f4, f5]
    refine ⟨fun q => (k₂ w on).1 (holds.1 q), fun q => ?_, fun q good => ?_⟩
    · exact ⟨fun p hp => q.stack p (by rw [f7]; exact Array.mem_push_of_mem _ (p1 ▸ hp)),
        fun p hp => q.heap p (by rw [f8]; exact p2 ▸ hp), fun p hp => q.input p (by rw [f9]; exact p3 ▸ hp),
        fun p hp => q.ro p (by rw [f10]; exact p6 ▸ hp), fun p hp => q.access p (by rw [f11]; exact p7 ▸ hp)⟩
    · obtain ⟨good₂, a⟩ := (k₂ w on).2 (holds.1 q) good
      refine ⟨by unfold Good; rw [f3, f6]; exact good₂, fun ports => ?_⟩
      have t := next_time a
      have port := ports.stack #[en, s.cursor, addr, rd, wr] (by rw [f7]; exact Array.mem_push_self)
      rw [← f1] at t
      exact ⟨t.1, fun e => (port e).1, fun e => by rw [t.2 e]; exact (port e).2⟩

/-! ## Steps that add ports -/

/-- `Does`, for a step that may add ports and move the cursor, but writes no register. -/
def Runs {α : Type} (m : M α) (P : Builder → α → Builder → Outside → Wires → Prop) : Prop :=
  ∀ (s : Builder) (a : α) (s' : Builder), m s = .ok (a, s') →
    s'.regs = s.regs ∧ ∀ (o : Outside) (w : Wires), On w → (Holds s' w → Holds s w) ∧ (PortsOk o s' w → PortsOk o s w) ∧
      (Holds s' w → PortsOk o s' w → Good s w → Good s' w ∧ P s a s' o w)

theorem Does.runs {α : Type} {m : M α} {P : Builder → α → Builder → Wires → Prop} (h : Does m P) :
    Runs m fun s a s' _ w => s'.cursor = s.cursor ∧ P s a s' w := fun s a s' e => by
  obtain ⟨g, k⟩ := h s a s' e
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := quiet_ports g
  exact ⟨p5, fun o w on => ⟨(k w on).1, fun q => ⟨p1 ▸ q.stack, p2 ▸ q.heap, p3 ▸ q.input, p6 ▸ q.ro, p7 ▸ q.access⟩,
    fun q _ good => let ⟨g', p⟩ := (k w on).2 q good; ⟨g', p4, p⟩⟩⟩

theorem Runs.bind {α β : Type} {m : M α} {f : α → M β} {P : Builder → α → Builder → Outside → Wires → Prop}
    {Q : α → Builder → β → Builder → Outside → Wires → Prop} (hm : Runs m P) (hf : ∀ a, Runs (f a) (Q a)) :
    Runs (m >>= f) fun s b s' o w => ∃ a s₁, P s a s₁ o w ∧ Q a s₁ b s' o w := fun s b s' h => by
  obtain ⟨a, s₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨r₁, k₁⟩ := hm _ _ _ h₁
  obtain ⟨r₂, k₂⟩ := hf a _ _ _ h₂
  refine ⟨r₂.trans r₁, fun o w on => ⟨fun q => (k₁ o w on).1 ((k₂ o w on).1 q), fun q => (k₁ o w on).2.1 ((k₂ o w on).2.1 q),
    fun q ports good => ?_⟩⟩
  obtain ⟨good₁, p⟩ := (k₁ o w on).2.2 ((k₂ o w on).1 q) ((k₂ o w on).2.1 ports) good
  obtain ⟨good₂, q'⟩ := (k₂ o w on).2.2 q ports good₁
  exact ⟨good₂, a, s₁, p, q'⟩

theorem Runs.mono {α : Type} {m : M α} {P Q : Builder → α → Builder → Outside → Wires → Prop} (h : Runs m P)
    (imp : ∀ s a s' o w, On w → P s a s' o w → Q s a s' o w) : Runs m Q := fun s a s' e =>
  let ⟨g, k⟩ := h s a s' e
  ⟨g, fun o w on => ⟨(k o w on).1, (k o w on).2.1, fun q ports good =>
    let ⟨g', p⟩ := (k o w on).2.2 q ports good; ⟨g', imp _ _ _ _ _ on p⟩⟩⟩

theorem runs_recordCell (en addr rd wr : Nat) (frame : Bool) :
    Runs (Static.recordCell en addr rd wr frame) fun s _ s' o w => Moved o.tape s s' w en addr rd wr := fun _ _ _ h =>
  let ⟨r, _, _, k⟩ := recordCell_step h
  ⟨r, fun o w on => ⟨(k o w on).1, (k o w on).2.1, fun q ports good => let ⟨g, p⟩ := (k o w on).2.2 q good; ⟨g, p ports⟩⟩⟩

/-- The first address of the saved registers of depth `d`, beyond the guest's stack. -/
def frameAt (d : BitVec 64) (offset : Nat) : BitVec 64 := (d <<< 6) + (0x200040000 + 8 * offset.toUInt64 : UInt64).toBitVec

/-- **A saved register**: the cell of the frame is read, and written when there is something to save. -/
theorem runs_frameCell (depth offset en : Nat) (save : Option Nat) : Runs (Static.frameCell depth offset en save) fun s r s' o w =>
    (w en = 0#64 → w s'.cursor = w s.cursor) ∧
    (w en = 1#64 → o.tape (w s.cursor).toNat (frameAt (w depth) offset) = w r ∧
      o.tape (w s'.cursor).toNat = (o.tape (w s.cursor).toNat).set (frameAt (w depth) offset) (w (save.getD r))) := by
  unfold Static.frameCell Static.readCell
  refine ((does_linear _).runs.bind fun x => (does_lit _).runs.bind fun y => (does_add x y false).runs.bind fun addr =>
    ((does_val addr).bind fun a => does_get.bind fun t => does_wire _).runs.bind fun rd =>
      (runs_recordCell en addr rd (save.getD rd) true).bind fun _ => (Does.pure rd).runs).mono ?_
  rintro s r s' o w _ ⟨x, _, ⟨c₁, hx⟩, y, _, ⟨c₂, hy⟩, addr, _, ⟨c₃, ha⟩, rd, s₂, ⟨c₄, _⟩, _, s₃, mv, c₅, rfl, _⟩
  have at_ : w addr = frameAt (w depth) offset := by
    rw [ha.1, hx, hy.2.2, eval_shift, eval_sll 6 _ (by decide)]; rfl
  have cur : s₂.cursor = s.cursor := c₄.trans (c₃.trans (c₂.trans c₁))
  rw [c₅, ← at_, ← cur]
  exact ⟨mv.off, fun e => ⟨mv.read e, mv.on e⟩⟩

#assert_std_axioms recordCell_step runs_frameCell

end SolanaLift.TrjittBatch.Emit
