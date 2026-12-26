-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StmRun

/-!
# An upper bound for the statement compiler, including aborts

`Goes` here is the resource counterpart of `Vault.Goes`. Every continuation
receives both the unused fuel and the unused units. A fault is a legitimate
end of a run only if it is not an exhaustion. The two counters are kept
separate because a syscall takes one step but can spend many units.
-/

namespace SolanaLift.Vault.Meter
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false
variable {prog : VerifiedProgram} {h : SyscallHandler} {fs : List Stm}
variable {vm : VmState} {s t : Nat} {Q R : VmState → Prop}

def Safe (prog : VerifiedProgram) (h : SyscallHandler) (k : Nat) (vm : VmState) : Prop :=
  ∀ v, runFuel prog h k vm ≠ .halt .outOfCompute v

def Goes (prog : VerifiedProgram) (h : SyscallHandler) (b : Nat) (vm : VmState) (Q : VmState → Prop) : Prop :=
  ∀ k, b ≤ k → (b : Int) ≤ vm.cu.toInt →
    Safe prog h k vm ∨ ∃ j w, k ≤ j + b ∧ vm.cu.toInt ≤ w.cu.toInt + b ∧ Q w ∧
      runFuel prog h k vm = runFuel prog h j w

abbrev Stops (prog : VerifiedProgram) (h : SyscallHandler) (b : Nat) (vm : VmState) :=
  Goes prog h b vm (fun _ => False)

theorem Goes.here (q : Q vm) : Goes prog h 0 vm Q :=
  fun k _ _ => .inr ⟨k, vm, by omega, by omega, q, rfl⟩

theorem Goes.bind (a : Goes prog h s vm Q) (b : ∀ w, Q w → Goes prog h t w R) :
    Goes prog h (s + t) vm R := fun k hk hc => by
  rcases a k (by omega) (by omega) with done | ⟨j, w, hj, hw, q, e⟩
  · exact .inl done
  rcases b w q j (by omega) (by omega) with done | ⟨i, x, hi, hx, r, e'⟩
  · exact .inl (by unfold Safe; rw [e]; exact done)
  exact .inr ⟨i, x, by omega, by omega, r, e.trans e'⟩

theorem Goes.weaken (a : Goes prog h s vm Q) (l : s ≤ t) (q : ∀ w, Q w → R w) :
    Goes prog h t vm R := fun k hk hc => by
  rcases a k (by omega) (by omega) with done | ⟨j, w, hj, hw, r, e⟩
  · exact .inl done
  exact .inr ⟨j, w, by omega, by omega, q w r, e⟩

theorem Goes.pad (a : Goes prog h s vm Q) (l : s ≤ t) : Goes prog h t vm Q :=
  a.weaken l fun _ q => q

theorem Goes.step (a : 0 < vm.cu → ∃ v, stepInsn prog h vm = .cont v ∧ v.cu = vm.cu - 1 ∧ Q v) :
    Goes prog h 1 vm Q := by
  rintro (_ | k) hk hc
  · omega
  obtain ⟨v, e, cu, q⟩ := a (by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega)
  exact .inr ⟨k, v, by omega, by rw [cu, Int64.toInt_sub_of_le _ _ (by decide) (by rw [Int64.le_iff_toInt_le]; exact hc), Int64.toInt_one]; omega, q, by simp only [runFuel, e]⟩

theorem stop (a : 0 < vm.cu → ∃ c v, stepInsn prog h vm = .halt c v ∧ c ≠ .outOfCompute) :
    Stops prog h 1 vm := by
  rintro (_ | k) hk hc
  · omega
  obtain ⟨c, v, e, ne⟩ := a (by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega)
  exact .inl fun _ => by simp [runFuel, e, ne]

theorem fetch (hn : prog.numSlots = prog.insns.size) {i : Insn} (hi : prog.insns[vm.pc]? = some (some i))
    (pos : 0 < vm.cu) : ¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i := by
  have hp := (Array.getElem?_eq_some_iff.mp hi).1
  exact ⟨Int64.not_le.mpr pos, by omega, by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hi]; rfl⟩

theorem raw_one (P : Loaded prog fs) {i : Insn} (c : i.plain = true) {vm : VmState} (sz : vm.regs.size = 11)
    (hi : prog.insns[vm.pc]? = some (some i)) :
    match rawStep i (regsOf vm, vm.mem) with
    | some (R, g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R q
    | none => Stops prog h 1 vm := by
  -- What happens to an instruction that sets a register, or ends the program.
  have sets : ∀ (r : Reg) (o : Option UInt64), r < 11 →
      (∀ v, o = some v → (¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i) →
        stepInsn prog h vm = .cont { ({ vm with cu := vm.cu - 1 } : VmState).setReg r v with pc := vm.pc + i.slots }) →
      (o = none → (¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i) → ∃ c v, stepInsn prog h vm = .halt c v ∧ c ≠ .outOfCompute) →
      match o.map fun v => ((regsOf vm).set r v, vm.mem) with
      | some (R, g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R q
      | none => Stops prog h 1 vm := by
    intro r o hr s1 s2
    cases o with
    | some v =>
      refine Goes.step (fun pos => let k := fetch P.size hi pos; ⟨_, s1 v rfl k, rfl, ⟨set_size _ sz _ _, rfl, rfl⟩, rfl, fun q _ => ?_⟩)
      exact get_set ({ vm with cu := vm.cu - 1 }) sz r q v hr
    | none =>
      refine stop fun pos => ?_
      have k := fetch P.size hi pos
      · exact s2 rfl k
  cases i with
  | alu64Imm op r im =>
    simp only [Insn.plain, decide_eq_true_eq] at c
    refine sets r _ c (fun v e k => ?_) (fun e k => ?_)
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, e]
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | alu64Reg op r s =>
    simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1 (fun v e k => ?_) (fun e k => ?_)
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = regsOf vm s from rfl, e]
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = regsOf vm s from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | lddw r v =>
    simp only [Insn.plain, decide_eq_true_eq] at c
    refine sets r (some v) c (fun v' e k => ?_) (fun e => by cases e)
    cases e
    simp only [stepInsn, k, ite_false]
  | ldx w r s o =>
    simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1 (fun v e k => ?_) (fun e k => ?_)
    · simp only [off, regsOf] at e
      simp only [stepInsn, k, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
    · simp only [off, regsOf] at e
      simp only [stepInsn, k, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | stx w r s o =>
    cases e : vm.mem.store w (vm.getReg r + off o) (vm.getReg s) with
    | some g =>
      have : rawStep (.stx w r s o) (regsOf vm, vm.mem) = some (regsOf vm, g) := by simp only [rawStep, regsOf, e, Option.map_some]
      rw [this]
      simp only [off] at e
      refine Goes.step (fun pos => let k := fetch P.size hi pos; ⟨{ vm with cu := vm.cu - 1, mem := g, pc := vm.pc + 1 }, ?_, rfl, ⟨sz, rfl, rfl⟩, rfl, fun q _ => rfl⟩)
      simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
      rfl
    | none =>
      have : rawStep (.stx w r s o) (regsOf vm, vm.mem) = none := by simp only [rawStep, regsOf, e, Option.map_none]
      rw [this]
      simp only [off] at e
      refine stop fun pos => ?_
      have k := fetch P.size hi pos
      · simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
        rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
        exact ⟨_, _, rfl, by decide⟩
  | stImm w r o im =>
    cases e : vm.mem.store w (vm.getReg r + off o) (sext32To64 im) with
    | some g =>
      have : rawStep (.stImm w r o im) (regsOf vm, vm.mem) = some (regsOf vm, g) := by simp only [rawStep, regsOf, e, Option.map_some]
      rw [this]
      simp only [off] at e
      refine Goes.step (fun pos => let k := fetch P.size hi pos; ⟨{ vm with cu := vm.cu - 1, mem := g, pc := vm.pc + 1 }, ?_, rfl, ⟨sz, rfl, rfl⟩, rfl, fun q _ => rfl⟩)
      simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
      rfl
    | none =>
      have : rawStep (.stImm w r o im) (regsOf vm, vm.mem) = none := by simp only [rawStep, regsOf, e, Option.map_none]
      rw [this]
      simp only [off] at e
      refine stop fun pos => ?_
      have k := fetch P.size hi pos
      · simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
        rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
        exact ⟨_, _, rfl, by decide⟩
  | _ => simp [Insn.plain] at c

/-- Instructions one after another, from the registers as they are. -/
theorem raw_goes (P : Loaded prog fs) : ∀ (is : List Insn), is.all Insn.plain = true → ∀ {vm : VmState}, vm.regs.size = 11 →
    At prog vm.pc (flat is) → ∀ R : Regs, (∀ q, q < 11 → vm.getReg q = R q) →
    match rawRun is (R, vm.mem) with
    | some (R', g) => Goes prog h (flat is).length vm fun w => To vm (vm.pc + (flat is).length) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R' q
    | none => Stops prog h (flat is).length vm
  | [], _, vm, sz, _, R, hR => .here ⟨⟨sz, rfl, rfl⟩, rfl, hR⟩
  | i :: is, c, vm, sz, A, R, hR => by
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    simp only [List.all_cons, Bool.and_eq_true] at c
    obtain ⟨c, c'⟩ := c
    have one := raw_one (h := h) P c sz hi
    have ll : (slots i).length = i.slots := by cases i <;> rfl
    -- The registers of the machine are `R` where it has any.
    have same : (match rawStep i (R, vm.mem) with
        | some (R', g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R' q
        | none => Stops prog h 1 vm) := by
      have set : ∀ (r : Reg) (v : UInt64) (q : Reg), q < 11 → (regsOf vm).set r v q = R.set r v q := fun r v q hq => by
        simp only [Regs.set_apply, regsOf, hR q hq]
      cases i with
      | alu64Imm op r im =>
        simp only [Insn.plain, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c] at one ⊢
        cases e : evalAlu64 .v3 op true (R r) (sext32To64 im) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | alu64Reg op r s =>
        simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1, hR s c.2] at one ⊢
        cases e : evalAlu64 .v3 op false (R r) (R s) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | lddw r v => exact Goes.weaken one (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | ldx w r s o =>
        simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR s c.2] at one ⊢
        cases e : vm.mem.load w (R s + off o) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | stx w r s o =>
        simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1, hR s c.2] at one ⊢
        cases e : vm.mem.store w (R r + off o) (R s) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (hR q hq)⟩
      | stImm w r o im =>
        simp only [Insn.plain, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c] at one ⊢
        cases e : vm.mem.store w (R r + off o) (sext32To64 im) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (hR q hq)⟩
      | _ => simp [Insn.plain] at c
    have room : 1 + (flat is).length ≤ (flat (i :: is)).length := by
      change _ ≤ (slots i ++ flat is).length
      rw [List.length_append, ll]
      have : 1 ≤ i.slots := by cases i <;> simp [Insn.slots]
      omega
    simp only [rawRun]
    cases e : rawStep i (R, vm.mem) with
    | none => rw [e] at same; exact same.pad (by omega)
    | some x =>
      obtain ⟨R1, g⟩ := x
      rw [e] at same
      simp only [Option.bind_some]
      have next : ∀ w, (To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R1 q) → _ := fun w ⟨t, m, k⟩ =>
        raw_goes P is c' t.size (by rw [t.pc, ← ll]; exact A'.right) R1 k
      cases e' : rawRun is (R1, g) with
      | none => exact (same.bind (t := (flat is).length) fun w q => by have := next w q; rw [q.2.1, e'] at this; exact this).pad room
      | some y =>
        obtain ⟨R2, g'⟩ := y
        refine (same.bind (t := (flat is).length) fun w q => ?_).pad room
        have k := next w q
        rw [q.2.1, e'] at k
        refine k.weaken (Nat.le_refl _) fun u ⟨t, m, r⟩ => ⟨?_, m, r⟩
        have := q.1.trans t
        rwa [q.1.pc, Nat.add_assoc, ← ll, ← List.length_append] at this

theorem jump_goes (P : Loaded prog fs) (c : Cond) (o : Int16) {vm : VmState} (sz : vm.regs.size = 11) (hi : prog.insns[vm.pc]? = some (some (c.jump o))) :
    Goes prog h 1 vm fun w => To vm (if c.on (regsOf vm) then jumpTargetPc vm.pc o else vm.pc + 1) w ∧ w.mem = vm.mem ∧ regsOf w = regsOf vm := by
  refine Goes.step fun pos => ?_
  have k := fetch P.size hi pos
  obtain ⟨op, d, src⟩ := c
  cases src <;>
  · simp only [Cond.jump] at k
    simp only [stepInsn, k, ite_false]
    exact ⟨_, rfl, rfl, ⟨sz, rfl, rfl⟩, rfl, rfl⟩

/-- A refusal's two instructions. -/
theorem refuse_goes (P : Loaded prog fs) (n : Nat) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (leaving (some (refusal n)))) : Goes prog h 1 vm (Refused prog vm) := by
  have A' : At prog vm.pc (flat [movi r0 (refusal n)] ++ [some .exit]) := A
  have k := raw_goes (h := h) P [movi r0 (refusal n)] rfl sz A'.left (regsOf vm) (fun _ _ => rfl)
  refine (k.weaken (Nat.le_refl _) (R := Refused prog vm) fun w ⟨t, _, q⟩ => ⟨t.size, t.frames, by rw [t.pc]; exact A'.right.head, ?_⟩)
  rw [q 0 (by decide)]
  show (regsOf vm).set r0 (sext32To64 (refusal n)) 0 ≠ 0
  rw [Regs.set_self]; exact refusal_ne n

/-- The check that comes after the runtime's or another function's answer. -/
theorem guard_goes (P : Loaded prog fs) {vm : VmState} {o : Outs} (sz : vm.regs.size = 11) (A : At prog vm.pc [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))])
    (T : o.There prog vm.pc (.guard ⟨.ne, r0, .imm 0⟩ none)) :
    (vm.getReg 0 = 0 → Goes prog h 1 vm fun w => To vm (vm.pc + 1) w ∧ w.mem = vm.mem ∧ regsOf w = regsOf vm) ∧ (vm.getReg 0 ≠ 0 → Goes prog h 1 vm (Refused prog vm)) := by
  have j := jump_goes (h := h) P _ _ sz A.head
  have c : Cond.on ⟨.ne, r0, .imm 0⟩ (regsOf vm) = (vm.getReg 0 != 0) := rfl
  obtain ⟨T1, T2⟩ := T none List.mem_cons_self
  simp only [Code.len] at T1 T2
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [c, z] at j
    exact j.weaken (Nat.le_refl _) fun _ x => x
  · rw [c, ite_eq_left (by simpa using z), jump_fwd _ _ (by omega)] at j
    refine (j.weaken (Nat.le_refl _) (R := Refused prog vm) fun w ⟨t, _, q⟩ => ⟨t.size, t.frames, by rw [t.pc]; exact T1.head, ?_⟩)
    rw [show w.getReg 0 = vm.getReg 0 from congrFun q 0]; exact z

theorem ja_goes (P : Loaded prog fs) (o : Int16) {vm : VmState} (sz : vm.regs.size = 11) (hi : prog.insns[vm.pc]? = some (some (.ja o))) :
    Goes prog h 1 vm fun w => To vm (jumpTargetPc vm.pc o) w ∧ w.mem = vm.mem ∧ regsOf w = regsOf vm := by
  refine Goes.step fun pos => ?_
  have k := fetch P.size hi pos
  simp only [stepInsn, k, ite_false]
  exact ⟨_, rfl, rfl, ⟨sz, rfl, rfl⟩, rfl, rfl⟩

/-! ### Statements -/


/-- What a function starts with is there again. -/
theorem renew_goes (P : Loaded prog fs) {C : Cache} {vm : VmState} (sz : vm.regs.size = 11) (H : C.Has vm.mem (regsOf vm)) (A : At prog vm.pc (flat C.renew)) :
    Goes prog h (flat C.renew).length vm fun w => To vm (vm.pc + (flat C.renew).length) w ∧ w.mem = vm.mem ∧ w.getReg 9 = heapStart := by
  unfold Cache.renew at A ⊢
  split at A
  · rename_i c
    rw [ite_eq_left c]
    exact .here ⟨⟨sz, rfl, rfl⟩, rfl, (Option.some.inj (H _ (List.contains_iff_mem.1 c))).symm⟩
  · rename_i c
    rw [ite_eq_right c]
    have k := raw_goes (h := h) P [const r9 heapStart] rfl sz A (regsOf vm) (fun _ _ => rfl)
    exact k.weaken (Nat.le_refl _) fun w ⟨t, m, q⟩ => ⟨t, m, (q 9 (by decide)).trans (Regs.set_self _ _ _)⟩

/-- A return to the function that called. -/
theorem exit_goes (P : Loaded prog fs) {vm w : VmState} {pc : Nat} (sz : w.regs.size = 11)
    (fr : w.frames = vm.frames.push ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, pc⟩) (hx : prog.insns[w.pc]? = some (some .exit)) :
    Goes prog h 1 w fun u => To vm pc u ∧ u.mem = w.mem ∧ u.getReg 0 = w.getReg 0 ∧ u.getReg 9 = vm.getReg 9 := by
  refine Goes.step fun pos => ?_
  have k' := fetch P.size hx pos
  have regs : ∀ (v : VmState), v.regs.size = 11 → ∀ a b c d e : UInt64, ∃ x : VmState, (((((v.setReg 6 a).setReg 7 b).setReg 8 c).setReg 9 d).setReg 10 e) = x ∧
      x.cu = v.cu ∧ x.regs.size = 11 ∧ x.mem = v.mem ∧ x.getReg 0 = v.getReg 0 ∧ x.getReg 9 = d := by
    intro v sz a b c d e
    have s1 := set_size v sz 6 a
    have s2 := set_size _ s1 7 b
    have s3 := set_size _ s2 8 c
    have s4 := set_size _ s3 9 d
    refine ⟨_, rfl, rfl, set_size _ s4 10 e, rfl, ?_, ?_⟩
    · rw [get_set _ s4 10 0 _ (by decide), ite_eq_right (by decide), get_set _ s3 9 0 _ (by decide), ite_eq_right (by decide), get_set _ s2 8 0 _ (by decide),
        ite_eq_right (by decide), get_set _ s1 7 0 _ (by decide), ite_eq_right (by decide), get_set _ sz 6 0 _ (by decide), ite_eq_right (by decide)]
    · rw [get_set _ s4 10 9 _ (by decide), ite_eq_right (by decide), get_set _ s3 9 9 _ (by decide), ite_eq_left rfl]
  obtain ⟨x, hx', cu, g1, gm, g2, g3⟩ := regs { w with cu := w.cu - 1 } sz (vm.getReg 6) (vm.getReg 7) (vm.getReg 8) (vm.getReg 9) (vm.getReg 10)
  refine ⟨{ x with frames := vm.frames, pc := pc }, ?_, cu, ⟨g1, rfl, rfl⟩, gm, g2, g3⟩
  simp only [stepInsn, k', ite_false]
  rw [ite_eq_left (by rw [fr]; simp)]
  simp only [fr, back!_push, Array.pop_push]
  rw [← fr, hx']

/-- A comparison: the machine is past both words, and the jump goes by the test. -/
theorem test_goes (P : Loaded prog fs) {t : Test} (ok : t.a.ok 1 = true ∧ t.b.ok 2 = true) {C : Cache} (L : C.Low) {vm : VmState} (sz : vm.regs.size = 11)
    (A : At prog vm.pc (flat (t.comp C).1)) (H : C.Has vm.mem (regsOf vm)) :
    match t.val vm.mem with
    | some b => Goes prog h (flat (t.comp C).1).length vm fun w => To vm (vm.pc + (flat (t.comp C).1).length) w ∧ w.mem = vm.mem ∧ (t.comp C).2.1.Has vm.mem (regsOf w) ∧ (t.comp C).2.2.on (regsOf w) = b
    | none => Stops prog h (flat (t.comp C).1).length vm := by
  obtain ⟨f1, f2, f3, f4⟩ := Test.comp_fine ok.1 ok.2 L
  have k := raw_goes (h := h) P (t.comp C).1 f1 sz A (regsOf vm) (fun _ _ => rfl)
  have e := Test.comp_leaves ok.1 ok.2 L H
  cases ev : t.val vm.mem with
  | none => rw [ev] at e; simp only at e; rw [e] at k; exact k
  | some b =>
    rw [ev] at e
    obtain ⟨R', e1, e2, e3⟩ := e
    rw [e1] at k
    refine k.weaken (Nat.le_refl _) fun w ⟨a, m, q⟩ => ⟨a, m, e2.machine f2 q, ?_⟩
    rw [← e3]
    generalize (t.comp C).2.2 = c at f3 f4 ⊢
    obtain ⟨op, d, src⟩ := c
    simp only [Cond.on]
    rw [show regsOf w d = R' d from q d (lt11 f3)]
    cases src with
    | reg r => dsimp only; rw [show regsOf w r = R' r from q r (lt11 (f4 r rfl))]
    | imm i => rfl


#assert_std_axioms raw_goes test_goes exit_goes
end SolanaLift.Vault.Meter
