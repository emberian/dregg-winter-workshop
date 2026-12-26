-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Meter

/-!
# Statement and function budgets

Pay once for the slots of the compiled body. `Extra` accounts for everything
not in those slots, using the actual branch tests and the actual memories
between statements. The size check in `Loaded` bounds every callee and every
extra trip around a loop. A guard can branch to a shared refusal tail, whose
move costs one extra step. A return is paid by the caller, including at entry.
-/

namespace SolanaLift.Vault.Meter
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false
variable {prog : VerifiedProgram} {h : SyscallHandler} {fs : List Stm}
variable {S : Runtime} {cost : UInt32 → VmState → Int64} {price : UInt32 → Nat}

/-- Bounds on the additional charge, after the one unit of the syscall instruction. -/
def Rates (price : UInt32 → Nat) (cost : UInt32 → VmState → Int64) : Prop :=
  ∀ key v, 0 ≤ (cost key v).toInt ∧ (cost key v).toInt ≤ price key

def extraWith (S : Runtime) (fs : List Stm) (price : UInt32 → Nat) (n d : Nat)
    (again : Nat → Stm → GuestMem → Nat → Prop) : Stm → GuestMem → Nat → Prop
  | .sys key _, _, b | .ask key _ _, _, b => price key ≤ b
  | .seq a z, g, b => ∃ i j, i + j ≤ b ∧ extraWith S fs price n d again a g i ∧
      ∀ m, a.eval S fs (n+1) d g = .ok m → extraWith S fs price n d again z m j
  | .unless t s, g, b => 1 ≤ b ∧
      (t.val g = some false → extraWith S fs price n d again s g (b - 1))
  | .ite t a z, g, b => (t.val g = some true → extraWith S fs price n d again a g b) ∧
      (t.val g = some false → extraWith S fs price n d again z g b)
  | .loop s t, g, b => ∃ i, i ≤ b ∧ extraWith S fs price n d again s g i ∧
      ∀ m, s.eval S fs (n+1) d g = .ok m → t.val m = some true →
        32767 + i ≤ b ∧ again d (.loop s t) m (b - (32767 + i))
  | .call f, g, b => ∃ s, fs[f]? = some s ∧ d < 63 ∧ 32770 ≤ b ∧ again (d+1) s g (b - 32770)
  | _, _, _ => True

def Extra (S : Runtime) (fs : List Stm) (price : UInt32 → Nat) : Nat → Nat → Stm → GuestMem → Nat → Prop
  | 0, _, _, _, _ => False
  | n + 1, d, s, g, b => extraWith S fs price n d (Extra S fs price n) s g b

def Does (prog : VerifiedProgram) (h : SyscallHandler) (b : Nat) (vm : VmState) (pc : Nat) (C : Cache) : Res → Prop
  | .ok g => Goes prog h b vm fun w => To vm pc w ∧ w.mem = g ∧ C.Has g (regsOf w)
  | .no => Goes prog h b vm (Refused prog vm)
  | .more => Stops prog h b vm

variable {n i j p q : Nat} {C D : Cache} {r : Res} {vm : VmState} {Q : VmState → Prop}

theorem Does.pad (a : Does prog h i vm p C r) (l : i ≤ j) : Does prog h j vm p C r := by
  cases r <;> exact Goes.pad a l

theorem aborted (a : Stops prog h i vm) (le : i ≤ j) : Does prog h j vm p C r := by
  cases r <;> exact a.weaken le fun _ x => x.elim

theorem Goes.does (a : Goes prog h i vm Q) (le : i ≤ j)
    (b : ∀ w, Q w → To vm p w ∧ Does prog h (j - i) w q C r) : Does prog h j vm q C r := by
  rw [← Nat.add_sub_of_le le]
  cases r with
  | ok g => exact a.bind fun w k => Goes.weaken (b w k).2 (Nat.le_refl _) fun u ⟨t, m⟩ => ⟨(b w k).1.trans t, m⟩
  | no => exact a.bind fun w k => Goes.weaken (b w k).2 (Nat.le_refl _) fun u ⟨sz, f, x⟩ => ⟨sz, f.trans (b w k).1.frames, x⟩
  | more => exact a.bind fun w k => (b w k).2

theorem Does.bind {f : GuestMem → Res} (a : Does prog h i vm p D r) (le : i ≤ j)
    (b : ∀ w g, r = .ok g → To vm p w → w.mem = g → D.Has g (regsOf w) → Does prog h (j - i) w q C (f g)) :
    Does prog h j vm q C (r.bind f) := by
  cases r with
  | ok g => exact Goes.does a le fun w ⟨t, m, H⟩ => ⟨t, b w g rfl t m H⟩
  | no | more => exact Goes.pad a le

theorem Does.sub (a : Does prog h i vm p D r) (le : i ≤ j) (s : ∀ g, r = .ok g → ∀ x ∈ C, x ∈ D) :
    Does prog h j vm p C r := by
  cases r with
  | ok g => exact Goes.weaken a le fun w ⟨t, m, H⟩ => ⟨t, m, H.sub (s g rfl)⟩
  | no | more => exact Goes.pad a le

/-- Instructions of which `rawRun` says what they leave. -/
theorem raw_does (P : Loaded prog fs) {is : List Insn} (c : is.all Insn.plain = true) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat is))
    {C : Cache} (L : C.Low) (r : Option GuestMem)
    (e : match r with
      | some g => ∃ R', rawRun is (regsOf vm, vm.mem) = some (R', g) ∧ C.Has g R'
      | none => rawRun is (regsOf vm, vm.mem) = none) : Does prog h (flat is).length vm (vm.pc + (flat is).length) C (.of r) := by
  have k := raw_goes (h := h) P is c sz A (regsOf vm) (fun _ _ => rfl)
  cases r with
  | none => simp only at e; rw [e] at k; exact aborted k (Nat.le_refl _)
  | some g => obtain ⟨R', e, H⟩ := e; rw [e] at k; exact k.weaken (Nat.le_refl _) fun w ⟨a, b, q⟩ => ⟨a, b, H.machine L q⟩

/-- What the run of a function comes to, from its first slot: its `exit` with zero in `r0`, or it refuses, or the rounds were not enough. -/
def Finishes (prog : VerifiedProgram) (h : SyscallHandler) (n : Nat) (vm : VmState) : Res → Prop
  | .ok g => Goes prog h n vm fun w => w.regs.size = 11 ∧ w.frames = vm.frames ∧ w.mem = g ∧ w.getReg 0 = 0 ∧ prog.insns[w.pc]? = some (some .exit)
  | .no => Goes prog h n vm (Refused prog vm)
  | .more => Stops prog h n vm

/-- A whole function: from its first slot, with the heap's start in `r9` or as the entry, to its `exit` with zero in `r0`; or it refuses. -/
theorem fn_does (P : Loaded prog fs) {f n : Nat} {b : Stm} (hf : fs[f]? = some b) {vm : VmState} (sz : vm.regs.size = 11) (pc : vm.pc = start (codes fs) f)
    (nine : f = 0 ∨ vm.getReg 9 = heapStart) {r : Res}
    (body : ∀ {w : VmState} {o : Outs}, w.regs.size = 11 → w.frames = vm.frames → w.mem = vm.mem → At prog w.pc ((b.comp .start).1.emit (start (codes fs)) o) →
      o.There prog w.pc (b.comp .start).1 → Cache.start.Has w.mem (regsOf w) → Does prog h n w (w.pc + (b.comp .start).1.len) (b.comp .start).2 r) :
    Finishes prog h (n + 3) vm r := by
  obtain ⟨A, T, -, -⟩ := P.at_ (codes_get hf)
  rw [← pc] at A T
  have A1 : At prog vm.pc (flat (if f = 0 then [const r9 heapStart] else []) ++ ((b.comp .start).1.emit (start (codes fs)) ((b.fn f).out.back 1) ++ (slots (movi r0 0) ++ [some .exit]))) := by
    simp only [Stm.fn, Code.emit, List.append_assoc] at A; exact A
  have pre : Goes prog h 2 vm fun w => To vm (vm.pc + (flat (if f = 0 then [const r9 heapStart] else [])).length) w ∧ w.mem = vm.mem ∧ w.getReg 9 = heapStart := by
    have A2 := A1.left
    revert A2
    split
    · intro A2
      have k := raw_goes (h := h) P [const r9 heapStart] rfl sz A2 (regsOf vm) (fun _ _ => rfl)
      exact k.weaken (Nat.le_refl _) fun w ⟨t, m, q⟩ => ⟨t, m, (q 9 (by decide)).trans (Regs.set_self _ _ _)⟩
    · rename_i nz
      intro _
      exact Goes.weaken (Goes.here (Q := fun y => y = vm) rfl) (by decide) fun _ e => by cases e; exact ⟨⟨sz, rfl, rfl⟩, rfl, nine.resolve_left nz⟩
  have T1 : ((b.fn f).out.back 1).There prog (vm.pc + (flat (if f = 0 then [const r9 heapStart] else [])).length) (b.comp .start).1 := There.fst (There.snd T)
  have mid : ∀ w, (To vm (vm.pc + (flat (if f = 0 then [const r9 heapStart] else [])).length) w ∧ w.mem = vm.mem ∧ w.getReg 9 = heapStart) →
      Does prog h n w (w.pc + (b.comp .start).1.len) (b.comp .start).2 r := fun w ⟨t, m, q⟩ =>
    body t.size t.frames m (by rw [t.pc]; exact A1.right.left) (by rw [t.pc]; exact T1) (heap_has q rfl)
  cases r with
  | no =>
    refine Goes.pad (s := 2 + n) (pre.bind fun w q => Goes.weaken (mid w q) (Nat.le_refl _) fun u ⟨s, fr, t⟩ => ⟨s, fr.trans q.1.frames, t⟩) (by omega)
  | more => exact Goes.pad (pre.bind (t := n) fun w q => mid w q) (by omega)
  | ok g =>
    refine Goes.pad (Goes.bind (t := n + 1) pre fun w q => Goes.bind (t := 1) (mid w q) fun u ⟨tu, mu, _⟩ => ?_) (by omega)
    have A3 := A1.right.right
    rw [Code.emit_length, ← q.1.pc, ← tu.pc] at A3
    have k := raw_goes (h := h) P [movi r0 0] rfl tu.size A3.left (regsOf u) (fun _ _ => rfl)
    exact k.weaken (Nat.le_refl _) fun x ⟨tx, mx, qx⟩ => ⟨tx.size, tx.frames.trans (tu.frames.trans q.1.frames), mx.trans mu,
      (qx 0 (by decide)).trans (Regs.set_self _ _ _), by rw [tx.pc]; exact A3.right.head⟩

/-- The arguments, and a call of the runtime: the machine is past it, with the result in its first register, and constants where they were in the registers that are the program's own. -/
theorem sys_goes {S : Runtime} (P : Loaded prog fs) (rate : Rates price cost) {name : UInt32} {args : List E} (few : arity name = some args.length) (ok : (args.zipIdx 1).all (fun (e, k) => e.ok k) = true)
    {C : Cache} (L : C.Low) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat (argsComp C 1 args).1 ++ [some (.callSyscall name)])) (H : C.Has vm.mem (regsOf vm)) :
    match (vals vm.mem args).bind fun vs => S name vs vm.mem with
    | some (r, g) => Goes prog (handlerOf S cost) ((flat (argsComp C 1 args).1).length + (1 + price name)) vm fun u => To vm (vm.pc + (flat (argsComp C 1 args).1).length + 1) u ∧ u.mem = g ∧ u.getReg 0 = r ∧ ((argsComp C 1 args).2.consts (6 ≤ ·)).Has g (regsOf u)
    | none => Stops prog (handlerOf S cost) ((flat (argsComp C 1 args).1).length + (1 + price name)) vm := by
  obtain ⟨f1, f2⟩ := args_fine args 1 C ok L
  have k := raw_goes (h := handlerOf S cost) P (argsComp C 1 args).1 f1 sz A.left (regsOf vm) (fun _ _ => rfl)
  have e1 := args_leaves vm.mem args 1 C (regsOf vm) ok L H
  cases ev : vals vm.mem args with
  | none => rw [ev] at e1; simp only at e1; rw [e1] at k; exact k.pad (by omega)
  | some vs =>
    rw [ev] at e1
    obtain ⟨R, b1, b0, b2, -⟩ := e1
    rw [b1] at k
    simp only [Option.bind_some]
    have ll := vals_length ev
    -- From where the arguments are, whatever the runtime answers.
    have step : ∀ w, (To vm (vm.pc + (flat (argsComp C 1 args).1).length) w ∧ w.mem = vm.mem ∧ ∀ q, q < 11 → w.getReg q = R q) →
        match S name vs vm.mem with
        | some (r, g) => Goes prog (handlerOf S cost) (1 + price name) w fun u => To w (w.pc + 1) u ∧ u.mem = g ∧ u.getReg 0 = r ∧ ∀ q, 6 ≤ q → q < 10 → u.getReg q = w.getReg q
        | none => Stops prog (handlerOf S cost) (1 + price name) w := fun w ⟨tw, m, q⟩ => by
      have hi : prog.insns[w.pc]? = some (some (.callSyscall name)) := by rw [tw.pc]; exact A.right.head
      let z : VmState := { w with cu := w.cu - 1, pc := w.pc + 1 }
      have arg : ((List.range ((arity name).getD 0)).map fun i => z.getReg (.ofNat (1+i))) = vs := by
        rw [few, ← ll]
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        rw [List.getElem_map, List.getElem_range]
        have := arity_few few
        exact (q (rg (1 + i)) (rg_lt11 (by omega))).trans (b2 i _ (List.getElem?_eq_getElem h2))
      cases es : S name vs vm.mem with
      | none =>
        refine Goes.pad (stop fun pos => ?_) (by omega)
        have read := fetch P.size hi pos
        have reply : handlerOf S cost name z = .halt .syscallAbort z := by
          unfold handlerOf
          rw [arg, show z.mem = vm.mem from m, es]
        simp only [stepInsn, read, ite_false]
        rw [show ({ w with cu := w.cu - 1, pc := w.pc + (Insn.callSyscall name).slots } : VmState) = z from rfl, reply]
        exact ⟨_, _, rfl, by decide⟩
      | some x =>
        obtain ⟨r, g⟩ := x
        rintro (_ | k) hk hc
        · omega
        have read := fetch P.size hi (by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega)
        have one : (1 : Int64) ≤ w.cu := by rw [Int64.le_iff_toInt_le, Int64.toInt_one]; omega
        have rem : z.cu.toInt = w.cu.toInt - 1 := by
          change (w.cu - 1).toInt = _
          rw [Int64.toInt_sub_of_le _ _ (by decide) one, Int64.toInt_one]
        obtain ⟨lo, high⟩ := rate name z
        have fit : cost name z ≤ z.cu := by rw [Int64.le_iff_toInt_le]; omega
        let u : VmState := { z.setReg 0 r with mem := g, cu := z.cu - cost name z }
        have step : stepInsn prog (handlerOf S cost) w = .cont u := by
          have reply : handlerOf S cost name z = .cont u := by
            unfold handlerOf
            rw [arg, show z.mem = vm.mem from m, es]
            exact ite_eq_right (Int64.not_lt.mpr fit)
          simp only [stepInsn, read, ite_false]
          rw [show ({ w with cu := w.cu - 1, pc := w.pc + (Insn.callSyscall name).slots } : VmState) = z from rfl, reply]
        refine .inr ⟨k, u, by omega, ?_, ⟨⟨set_size _ tw.size _ _, rfl, rfl⟩, rfl, ?_, fun r' h1 h2 => ?_⟩, by simp only [runFuel, step]⟩
        · change _ ≤ (z.cu - cost name z).toInt + _
          rw [Int64.toInt_sub_of_le _ _ (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; exact lo) fit]
          omega
        · exact (get_set z tw.size 0 0 r (by decide)).trans (ite_eq_left rfl)
        · exact (get_set z tw.size 0 r' r (by decide)).trans (ite_eq_right (fun e => by subst e; cases (by decide : ¬ (6 : Reg) ≤ 0) h1))
    cases es : S name vs vm.mem with
    | none => exact k.bind fun w q => by have := step w q; rw [es] at this; exact this
    | some x =>
      obtain ⟨r, g⟩ := x
      refine k.bind fun w q => ?_
      have := step w q
      rw [es] at this
      refine this.weaken (Nat.le_refl _) fun u ⟨t, m, e, own⟩ => ⟨?_, m, e, fun y hy => ?_⟩
      · have := q.1.trans t
        rwa [q.1.pc] at this
      · obtain ⟨m', six, v, hv⟩ := Cache.mem_consts (p := (6 ≤ ·)) hy
        have := b0 y m'
        rw [hv] at this ⊢
        exact this.trans (congrArg some ((own y.1 (of_decide_eq_true six) (f2 y m')).trans (q.2.2 y.1 (lt11 (f2 y m')))).symm)

set_option maxHeartbeats 3000000 in
/-- **Every statement does what it means**, from registers that have what the compiler's account says, in any place of the program. -/
theorem does (P : Loaded prog fs) (rate : Rates price cost) :
    ∀ (n d : Nat) (s : Stm) (C : Cache), s.ok = true → (s.comp C).1.len < 32767 → C.Low →
    ∀ {vm : VmState} {o : Outs}, vm.regs.size = 11 → vm.frames.size = d → At prog vm.pc ((s.comp C).1.emit (start (codes fs)) o) → o.There prog vm.pc (s.comp C).1 →
    C.Has vm.mem (regsOf vm) → ∀ b, Extra S fs price n d s vm.mem b →
    Does prog (handlerOf S cost) ((s.comp C).1.len + b) vm (vm.pc + (s.comp C).1.len) (s.comp C).2 (s.eval S fs n d vm.mem)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, d, s, C, ok, short, L, vm, o, sz, fr, A, T, H, budget, pay => by
    have again := does P rate n
    change extraWith S fs price n d (Extra S fs price n) s vm.mem budget at pay
    change Does prog _ _ vm _ _ (s.evalWith S fs (Stm.eval S fs n) d vm.mem)
    induction s generalizing vm C o budget with
    | skip => exact Goes.pad (Goes.here ⟨⟨sz, rfl, rfl⟩, rfl, H⟩) (Nat.zero_le _)
    | st w a k v =>
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨f1, f2⟩ := store_fine (w := w) ok.1.2 ok.1.1 ok.2 L
      exact Does.pad (raw_does P f1 sz A f2 _ (store_leaves ok.1.2 ok.1.1 ok.2 L H)) (Nat.le_add_right _ _)
    | raw is =>
      have p := closed_plain is [] ok
      refine Does.pad (raw_does P p sz A (Stm.comp_low (.raw is) C ok L) _ ?_) (Nat.le_add_right _ _)
      rw [closed_agree is [] ok (fun _ => 0) (regsOf vm) vm.mem (fun r e => by simp [known] at e)]
      cases e : rawRun is (regsOf vm, vm.mem) with
      | none => rfl
      | some x =>
        obtain ⟨R', g⟩ := x
        refine ⟨R', rfl, fun z hz => ?_⟩
        obtain ⟨m, w, v, hv⟩ := Cache.mem_consts (p := fun r => !is.any (·.writes r)) hz
        have := H z m
        rw [hv] at this ⊢
        rw [raw_keeps is (by simpa using w) e]
        exact this
    | refuse r => exact (refuse_goes P r sz A).pad (by change 1 ≤ 2 + budget; omega)
    | seq a b iha ihb =>
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.comp, Code.len] at short
      obtain ⟨i, j, ij, pa, pb⟩ := pay
      simp only [Stm.comp, Code.len]
      have ka := iha C ok.1 (by omega) L _ _ sz fr A.left (There.fst T) H i pa
      refine ka.bind (by omega) fun w g hg t m Hw => ?_
      have kb := ihb (a.comp C).2 ok.2 (by omega) (Stm.comp_low a C ok.1 L) w _ t.size (t.frames ▸ fr)
        (by rw [t.pc, ← Code.emit_length (start (codes fs))]; exact A.right) (by rw [t.pc]; exact There.snd T) (by rw [m]; exact Hw) j (by rw [m]; exact pb g hg)
      rw [m, t.pc, Nat.add_assoc] at kb
      exact kb.pad (by omega)
    | «unless» t s ih =>
      obtain ⟨pos, ps⟩ := pay
      simp only [Stm.comp, Code.len]
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.comp, Code.len] at short
      have A' : At prog vm.pc (flat (t.comp C).1 ++ (Code.orElse (t.comp C).2.2 (s.comp (t.comp C).2.1).1).emit (start (codes fs)) o) := A
      have T' := There.snd (a := .ops (t.comp C).1) T
      have k := test_goes (h := handlerOf S cost) P ok.1 L sz A'.left H
      have L1 := (Test.comp_fine ok.1.1 ok.1.2 L).2.1
      show Does prog (handlerOf S cost) _ vm (vm.pc + ((flat (t.comp C).1).length + (Code.orElse (t.comp C).2.2 (s.comp (t.comp C).2.1).1).len)) (if s.stops then (t.comp C).2.1 else (t.comp C).2.1.both (s.comp (t.comp C).2.1).2) _
      have sub1 : ∀ x ∈ (if s.stops then (t.comp C).2.1 else (t.comp C).2.1.both (s.comp (t.comp C).2.1).2), x ∈ (t.comp C).2.1 := by
        split
        · exact fun _ x => x
        · exact fun _ x => (Cache.mem_both x).1
      simp only [Stm.evalWith]
      cases e : t.val vm.mem with
      | none => rw [e] at k; exact aborted k (by omega)
      | some b =>
        rw [e] at k
        refine Goes.does k (by omega) (p := vm.pc + (flat (t.comp C).1).length) fun w ⟨tw, m, Hw, eb⟩ => ⟨tw, ?_⟩
        have A2 := A'.right
        have T2 : o.There prog (vm.pc + (flat (t.comp C).1).length) (Code.orElse (t.comp C).2.2 (s.comp (t.comp C).2.1).1) := T'
        rw [← tw.pc] at A2 T2
        rw [← Nat.add_assoc, ← tw.pc]
        rcases orElse_cases (t.comp C).2.2 s (t.comp C).2.1 with ⟨r, c, rfl, hc, eq⟩ | eq
        · -- The check of a refusal: one jump.
          rw [eq] at A2 T2 ⊢
          have j := jump_goes (h := handlerOf S cost) P c _ tw.size A2.head
          rw [Cond.not?_on hc, eb] at j
          cases b with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ite_false] at j
            exact j.weaken (by simp only [Code.len]; omega) fun u ⟨a, b, q⟩ => ⟨a, b.trans m, by rw [q]; exact Hw.sub sub1⟩
          | false =>
            obtain ⟨T3, T4⟩ := T2 _ List.mem_cons_self
            simp only [Code.len] at T3 T4
            simp only [Bool.not_false, ite_true] at j
            rw [jump_fwd _ _ (by omega)] at j
            exact Goes.pad (j.bind (t := 1) fun u ⟨a, _⟩ => (refuse_goes P r a.size (by rw [a.pc]; exact T3)).weaken (Nat.le_refl _) fun _ ⟨sz, fr, q⟩ => ⟨sz, fr.trans a.frames, q⟩) (by simp only [Code.len]; omega)
        · rw [eq] at A2 T2 ⊢ short
          simp only [Code.len] at short
          have A3 : At prog w.pc (some ((t.comp C).2.2.jump (Int16.ofNat (s.comp (t.comp C).2.1).1.len)) :: (s.comp (t.comp C).2.1).1.emit (start (codes fs)) o) := A2
          have j := jump_goes (h := handlerOf S cost) P (t.comp C).2.2 _ tw.size A3.head
          rw [eb] at j
          cases b with
          | true =>
            rw [ite_eq_left rfl, jump_fwd _ _ (by omega)] at j
            exact j.weaken (by simp only [Code.len]; omega) fun u ⟨a, b, q⟩ => ⟨by rwa [Nat.add_assoc] at a, b.trans m, by rw [q]; exact Hw.sub sub1⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at j
            refine Goes.does j (by simp only [Code.len]; omega) (p := w.pc + 1) fun u ⟨a, b, q⟩ => ⟨a, ?_⟩
            have := ih (t.comp C).2.1 ok.2 (by omega) L1 u _ a.size ((a.frames.trans tw.frames) ▸ fr) (by rw [a.pc]; exact A3.tail) (by rw [a.pc]; exact There.inner T2)
              (by rw [b, m, q]; exact Hw) (budget-1) (by rw [b,m]; exact ps e)
            rw [b, m, a.pc, Nat.add_assoc] at this
            refine Does.sub this (by simp only [Code.len]; omega) fun g hg x hx => ?_
            cases st : s.stops with
            | true =>
              cases s with
              | refuse r => cases hg
              | _ => cases st
            | false => rw [st] at hx; exact (Cache.mem_both hx).2
    | ite t a b iha ihb =>
      obtain ⟨pa, pb⟩ := pay
      simp only [Stm.comp, Code.len]
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.comp, Code.len] at short
      have ot := ok.1.1
      have k := test_goes (h := handlerOf S cost) P ot L sz (At.left (b := (Code.ite (t.comp C).2.2 (a.comp (t.comp C).2.1).1 (b.comp (t.comp C).2.1).1).emit (start (codes fs)) o) A) H
      have L1 := (Test.comp_fine ot.1 ot.2 L).2.1
      have A' : At prog (vm.pc + (flat (t.comp C).1).length) ((some ((t.comp C).2.2.jump (Int16.ofNat ((b.comp (t.comp C).2.1).1.len + 1))) ::
          (b.comp (t.comp C).2.1).1.emit (start (codes fs)) (o.back (1 + (a.comp (t.comp C).2.1).1.len))) ++
          (some (.ja (Int16.ofNat (a.comp (t.comp C).2.1).1.len)) :: (a.comp (t.comp C).2.1).1.emit (start (codes fs)) o)) := At.right (a := flat (t.comp C).1) A
      have T' : o.There prog (vm.pc + (flat (t.comp C).1).length) (.ite (t.comp C).2.2 (a.comp (t.comp C).2.1).1 (b.comp (t.comp C).2.1).1) := There.snd (a := .ops (t.comp C).1) T
      show Does prog (handlerOf S cost) _ vm (vm.pc + ((flat (t.comp C).1).length + (1 + (b.comp (t.comp C).2.1).1.len + (1 + (a.comp (t.comp C).2.1).1.len))))
        (if a.stops then (b.comp (t.comp C).2.1).2 else if b.stops then (a.comp (t.comp C).2.1).2 else (a.comp (t.comp C).2.1).2.both (b.comp (t.comp C).2.1).2) _
      have stopped : ∀ {s : Stm} {g g' : GuestMem}, s.stops = true → s.evalWith S fs (Stm.eval S fs n) d g ≠ .ok g' := fun {s g g'} st e => by
        cases s with
        | refuse r => cases e
        | _ => cases st
      simp only [Stm.evalWith]
      cases e : t.val vm.mem with
      | none => rw [e] at k; exact aborted k (by omega)
      | some v =>
        rw [e] at k
        refine Goes.does k (by omega) (p := vm.pc + (flat (t.comp C).1).length) fun w ⟨tw, m, Hw, eb⟩ => ⟨tw, ?_⟩
        rw [← tw.pc] at A' T'
        have j := jump_goes (h := handlerOf S cost) P (t.comp C).2.2 _ tw.size A'.left.head
        rw [eb] at j
        have A2 := A'.right
        simp only [List.length_cons, Code.emit_length] at A2
        have pe : vm.pc + ((flat (t.comp C).1).length + (1 + (b.comp (t.comp C).2.1).1.len + (1 + (a.comp (t.comp C).2.1).1.len))) =
          w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) + (a.comp (t.comp C).2.1).1.len := by rw [tw.pc]; omega
        rw [pe]
        cases v with
        | true =>
          rw [ite_eq_left rfl, jump_fwd _ _ (by omega)] at j
          refine Goes.does j (by omega) (p := w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1)) fun u ⟨x, y, q⟩ => ⟨x, ?_⟩
          have := iha (t.comp C).2.1 ok.1.2 (by omega) L1 u o x.size ((x.frames.trans tw.frames) ▸ fr)
            (by rw [x.pc, show w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) = w.pc + ((b.comp (t.comp C).2.1).1.len + 1) + 1 by omega]; exact A2.tail)
            (by rw [x.pc]; exact There.left T') (by rw [y, m, q]; exact Hw) budget (by rw [y,m]; exact pa e)
          rw [y, m, x.pc] at this
          refine Does.sub this (by omega) fun g hg z hz => ?_
          split at hz
          · exact absurd hg (stopped ‹_›)
          · split at hz
            · exact hz
            · exact (Cache.mem_both hz).1
        | false =>
          simp only [Bool.false_eq_true, ite_false] at j
          refine Goes.does j (by omega) (p := w.pc + 1) fun u ⟨x, y, q⟩ => ⟨x, ?_⟩
          have := ihb (t.comp C).2.1 ok.2 (by omega) L1 u _ x.size ((x.frames.trans tw.frames) ▸ fr) (by rw [x.pc]; exact A'.left.tail)
            (by rw [x.pc]; exact There.right T') (by rw [y, m, q]; exact Hw) budget (by rw [y,m]; exact pb e)
          rw [y, m, x.pc] at this
          have over : ∀ {v : VmState} {g : GuestMem} {D : Cache}, To u (w.pc + 1 + (b.comp (t.comp C).2.1).1.len) v → v.mem = g → D.Has g (regsOf v) →
              Goes prog (handlerOf S cost) 1 v fun r => To v (w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) + (a.comp (t.comp C).2.1).1.len) r ∧ r.mem = g ∧ D.Has g (regsOf r) := fun {v g D} tv mv Hv => by
            have l := ja_goes (h := handlerOf S cost) P _ tv.size (by rw [tv.pc, show w.pc + 1 + (b.comp (t.comp C).2.1).1.len = w.pc + ((b.comp (t.comp C).2.1).1.len + 1) by omega]; exact A2.head)
            rw [tv.pc, jump_fwd _ _ (by omega)] at l
            exact l.weaken (Nat.le_refl _) fun r ⟨r1, r2, r3⟩ => ⟨by rwa [show w.pc + 1 + (b.comp (t.comp C).2.1).1.len + 1 = w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) by omega] at r1,
              r2.trans mv, by rw [r3]; exact Hv⟩
          cases er : b.evalWith S fs (Stm.eval S fs n) d vm.mem with
          | no => rw [er] at this; exact Goes.pad this (by omega)
          | more => rw [er] at this; exact Goes.pad this (by omega)
          | ok g =>
            rw [er] at this
            refine Goes.pad (Goes.bind (t := 1) this fun v ⟨tv, mv, Hv⟩ => (over tv mv Hv).weaken (Nat.le_refl _) fun r ⟨r1, r2, r3⟩ => ⟨tv.trans r1, r2, r3.sub fun z hz => ?_⟩) (by omega)
            split at hz
            · exact hz
            · split at hz
              · exact absurd er (stopped ‹_›)
              · exact (Cache.mem_both hz).2
    | loop s t ih =>
      obtain ⟨i, ib, pi, next⟩ := pay
      have ok0 := ok
      obtain ⟨M, e1, e2, e3, e4⟩ := loop_round C s t
      have short0 := short
      rw [e1] at A T short ⊢
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [round, Code.len] at short ⊢
      have LM : M.Low := L.sub e3
      have A' : At prog vm.pc (((s.comp M).1.emit (start (codes fs)) ((o.back 1).back (flat (t.comp (s.comp M).2).1).length) ++ flat (t.comp (s.comp M).2).1) ++
        [some ((t.comp (s.comp M).2).2.2.jump (Int16.ofInt (-(((s.comp M).1.len + (flat (t.comp (s.comp M).2).1).length) + 1 : Nat))))]) := A
      have ks := ih M ok.2 (by omega) LM _ _ sz fr A'.left.left (There.fst (There.body T)) (H.sub e3) i pi
      refine ks.bind (by omega) fun w g hg tw m Hw => ?_
      have Ls := Stm.comp_low s M ok.2 LM
      have k := test_goes (h := handlerOf S cost) P ok.1 Ls tw.size (by rw [tw.pc, ← Code.emit_length (start (codes fs))]; exact A'.left.right) (by rw [m]; exact Hw)
      rw [m] at k
      cases e : t.val g with
      | none => rw [e] at k; exact aborted k (by omega)
      | some b =>
        rw [e] at k
        refine Goes.does k (by omega) (p := w.pc + (flat (t.comp (s.comp M).2).1).length) fun u ⟨tu, mu, Hu, eb⟩ => ⟨tu, ?_⟩
        have up : u.pc = vm.pc + ((s.comp M).1.len + (flat (t.comp (s.comp M).2).1).length) := by rw [tu.pc, tw.pc]; omega
        have hj : prog.insns[u.pc]? = some (some ((t.comp (s.comp M).2).2.2.jump (Int16.ofInt (-(((s.comp M).1.len + (flat (t.comp (s.comp M).2).1).length) + 1 : Nat))))) := by
          have := A'.right
          rw [List.length_append, Code.emit_length, ← up] at this
          exact this.head
        have j := jump_goes (h := handlerOf S cost) P _ _ tu.size hj
        rw [eb] at j
        have pe : vm.pc + (round s t M).1.len = u.pc + 1 := by simp only [round, Code.len, up]; omega
        cases b with
        | false =>
          simp only [round, Code.len] at pe
          rw [pe]
          simp only [Bool.false_eq_true, ite_false] at j
          exact j.weaken (by omega) fun x ⟨a, b, q⟩ => ⟨a, b.trans mu, by rw [q]; exact Hu⟩
        | true =>
          rw [ite_eq_left rfl, up, jump_back _ _ (by omega)] at j
          -- Another round, one step of the machine later.
          refine Goes.does j (by omega) (p := vm.pc) fun x ⟨a, b, q⟩ => ⟨a, ?_⟩
          obtain ⟨en, rest⟩ := next g hg e
          have := again d (.loop s t) M ok0 (by rw [e2, ← e1]; exact short0) LM (vm := x) (o := o) a.size ((a.frames.trans (tu.frames.trans tw.frames)) ▸ fr)
            (by rw [a.pc, e2]; exact A) (by rw [a.pc, e2]; exact T) (by rw [b, mu, q]; exact Hu.sub e4) (budget - (32767 + i)) (by rw [b,mu]; exact rest)
          rw [b, mu, a.pc, e2] at this
          exact this.pad (by simp only [round, Code.len]; omega)
    | sys name args =>
      have charge : price name ≤ budget := pay
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      have A' : At prog vm.pc ((flat (argsComp C 1 args).1 ++ [some (.callSyscall name)]) ++ [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))]) := by
        have A0 : At prog vm.pc (flat ((argsComp C 1 args).1 ++ [.callSyscall name]) ++ [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))]) := A
        rwa [flat_append] at A0
      have T' := There.snd T
      have bl : ((Stm.sys name args).comp C).1.len = (flat (argsComp C 1 args).1).length + 1 + 1 := by
        simp only [Stm.comp, Code.len, flat_append, List.length_append]; rfl
      have k := sys_goes (S := S) P rate ok.1 ok.2 L sz A'.left H
      simp only [Stm.evalWith]
      cases es : (vals vm.mem args).bind fun vs => S name vs vm.mem with
      | none =>
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => if r = 0 then some g' else none) = none by rw [← Option.bind_assoc, es]; rfl]
        exact aborted k (by omega)
      | some x =>
        obtain ⟨r, g⟩ := x
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => if r = 0 then some g' else none) = if r = 0 then some g else none by rw [← Option.bind_assoc, es]; rfl]
        have pe : vm.pc + ((Stm.sys name args).comp C).1.len = vm.pc + (flat (argsComp C 1 args).1).length + 1 + 1 := by
          simp only [Stm.comp, Code.len, flat_append, List.length_append]
          simp [flat, slots]; omega
        rw [pe]
        refine Goes.does k (by omega) (p := vm.pc + (flat (argsComp C 1 args).1).length + 1) fun u ⟨tu, mu, ru, Hu⟩ => ⟨tu, ?_⟩
        have place : vm.pc + (Code.ops ((argsComp C 1 args).1 ++ [.callSyscall name])).len = u.pc := by
          simp only [Code.len, flat_append, List.length_append, tu.pc]; simp [flat, slots]; omega
        rw [place] at T'
        obtain ⟨g1, g2⟩ := guard_goes (h := handlerOf S cost) P tu.size (by
          have := A'.right
          rw [List.length_append, ← Nat.add_assoc] at this
          rw [tu.pc]; exact this) T'
        by_cases z : r = 0
        · rw [ite_eq_left z]
          exact (g1 (ru.trans z)).weaken (by omega) fun x ⟨a, b, q'⟩ => ⟨by rw [← tu.pc]; exact a, b.trans mu, by rw [q']; exact Hu⟩
        · rw [ite_eq_right z]
          exact (g2 (by rw [ru]; exact z)).pad (by omega)
    | ask name args out =>
      have charge : price name ≤ budget := pay
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      have fl : flat ((argsComp C 1 args).1 ++ .callSyscall name :: storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out) =
          (flat (argsComp C 1 args).1 ++ [some (.callSyscall name)]) ++ flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out) := by
        rw [flat_append, List.append_assoc]; rfl
      have A' : At prog vm.pc ((flat (argsComp C 1 args).1 ++ [some (.callSyscall name)]) ++ flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)) := by
        have A0 : At prog vm.pc (flat ((argsComp C 1 args).1 ++ .callSyscall name :: storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)) := A
        rwa [fl] at A0
      have bl : ((Stm.ask name args out).comp C).1.len = (flat (argsComp C 1 args).1).length + 1 + (flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)).length := by
        simp only [Stm.comp, Code.len, fl, List.length_append]; rfl
      have Lo : ((argsComp C 1 args).2.consts (6 ≤ ·)).Low := Stm.comp_low (.ask name args out) C (by simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq]; exact ok) L
      have k := sys_goes (S := S) P rate ok.1 ok.2 L sz A'.left H
      simp only [Stm.evalWith]
      cases es : (vals vm.mem args).bind fun vs => S name vs vm.mem with
      | none =>
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => g'.store .b8 (.ofNat out) r) = none by rw [← Option.bind_assoc, es]; rfl]
        exact aborted k (by omega)
      | some x =>
        obtain ⟨r, g⟩ := x
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => g'.store .b8 (.ofNat out) r) = g.store .b8 (.ofNat out) r by rw [← Option.bind_assoc, es]; rfl]
        have pe : vm.pc + ((Stm.ask name args out).comp C).1.len = vm.pc + (flat (argsComp C 1 args).1).length + 1 + (flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)).length := by
          show vm.pc + (flat ((argsComp C 1 args).1 ++ .callSyscall name :: storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)).length = _
          rw [fl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [pe]
        refine Goes.does k (by omega) (p := vm.pc + (flat (argsComp C 1 args).1).length + 1) fun u ⟨tu, mu, ru, Hu⟩ => ⟨tu, ?_⟩
        rw [← tu.pc]
        have e := storeResult_leaves (R := regsOf u) Hu out
        rw [show regsOf u r0 = r from ru, ← mu] at e
        rw [← mu]
        refine Does.pad (raw_does P (storeResult_plain Lo out) tu.size (by
          have := A'.right
          rw [List.length_append, ← Nat.add_assoc] at this
          rw [tu.pc]; exact this) Lo _ ?_) (by omega)
        cases es' : u.mem.store .b8 (.ofNat out) r with
        | none => rw [es'] at e; exact e
        | some g' =>
          rw [es'] at e
          obtain ⟨R', e1, e2⟩ := e
          refine ⟨R', e1, fun y hy => ?_⟩
          obtain ⟨-, six, v, hv⟩ := Cache.mem_consts (p := (6 ≤ ·)) hy
          have := Hu y hy
          rw [hv] at this ⊢
          rw [e2 y.1 (of_decide_eq_true six)]; exact this
    | call f =>
      obtain ⟨b, hf, hd, enough, rest⟩ := pay
      have bl : ((Stm.call f).comp C).1.len = (flat C.renew).length + (1 + 1) := rfl
      simp only [Stm.evalWith]
      have A' : At prog vm.pc (flat C.renew ++ (some (.callImm (start (codes fs) f)) :: [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))])) := A
      have T' := There.snd (There.snd T)
      have k := renew_goes (h := handlerOf S cost) P sz H A'.left
      refine Goes.does k (by omega) (p := vm.pc + (flat C.renew).length) fun w ⟨tw, m, nine⟩ => ⟨tw, ?_⟩
      have A2 := A'.right
      rw [← tw.pc] at A2
      have hi : prog.insns[w.pc]? = some (some (.callImm (start (codes fs) f))) := A2.head
      have pe : vm.pc + ((Stm.call f).comp C).1.len = w.pc + 1 + 1 := by simp only [Stm.comp, Code.len, tw.pc]; omega
      have place : vm.pc + (Code.ops C.renew).len + (Code.call f).len = w.pc + 1 := by simp only [Code.len, tw.pc]
      rw [place] at T'
      rw [pe]
      have frw : w.frames.size = d := by rw [tw.frames]; exact fr
      rw [ite_eq_left hd, hf]
      obtain ⟨Af, -, hs, shb⟩ := P.at_ (codes_get hf)
      have okb : b.ok = true := List.all_eq_true.mp P.ok b (List.mem_of_getElem? hf)
      have shb : (b.comp .start).1.len < 32767 := by simp only [Code.size, Stm.fn, Code.len] at shb; omega
      obtain ⟨i0, l0, h0⟩ := (b.fn f).emit_head (start (codes fs)) (b.fn f).out [some .exit] ⟨_, _, rfl⟩
      have hns : prog.insns[start (codes fs) f]!.isNone = false := by
        rw [h0] at Af
        rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
      have enter : Goes prog (handlerOf S cost) 1 w fun x => x.regs.size = 11 ∧ x.pc = start (codes fs) f ∧
          x.frames = w.frames.push ⟨w.getReg 6, w.getReg 7, w.getReg 8, w.getReg 9, w.getReg 10, w.pc + 1⟩ ∧ x.mem = w.mem ∧ x.getReg 9 = heapStart := by
        refine Goes.step fun pos => ?_
        have k' := fetch P.size hi pos
        simp only [stepInsn, k', ite_false]
        rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
          ite_eq_right (by rw [P.depth]; show ¬ w.frames.size + 1 ≥ 64; omega)]
        refine ⟨_, rfl, rfl, set_size _ tw.size _ _, rfl, rfl, rfl, ?_⟩
        refine (get_set _ tw.size 10 9 _ (by decide)).trans ?_
        rw [ite_eq_right (by decide)]; exact nine
      -- The body has one round less to go, and the call itself was a step.
      have body := fun (x : VmState) (q : x.regs.size = 11 ∧ x.pc = start (codes fs) f ∧
          x.frames = w.frames.push ⟨w.getReg 6, w.getReg 7, w.getReg 8, w.getReg 9, w.getReg 10, w.pc + 1⟩ ∧ x.mem = w.mem ∧ x.getReg 9 = heapStart) =>
        fn_does (h := handlerOf S cost) (n := (b.comp .start).1.len + (budget - 32770)) (r := b.eval S fs n (d + 1) vm.mem) P hf q.1 q.2.1 (.inr q.2.2.2.2) fun {y o'} y1 y2 y3 y4 y5 y6 => by
          have := again (d + 1) b .start okb shb .start (vm := y) (o := o') y1 (by rw [y2, q.2.2.1]; simp [frw]) y4 y5 y6 (budget - 32770) (by rw [y3, q.2.2.2.1, m]; exact rest)
          rwa [y3, q.2.2.2.1, m] at this
      have after := fun (u : VmState) (tu : To w (w.pc + 1) u) => guard_goes (h := handlerOf S cost) P (vm := u) (o := o) tu.size (by rw [tu.pc]; exact A2.tail) (by rw [tu.pc]; exact T')
      show Does prog (handlerOf S cost) _ w (w.pc + 1 + 1) .start (b.eval S fs n (d + 1) vm.mem)
      cases er : b.eval S fs n (d + 1) vm.mem with
      | ok g =>
        simp only [er] at body
        refine Goes.pad (Goes.bind (t := (b.comp .start).1.len + (budget - 32770) + 3 + 2) enter fun x q => Goes.bind (t := 2) (body x q) fun y ⟨y1, y2, y3, y4, y5⟩ =>
          Goes.bind (t := 1) (exit_goes P y1 (y2.trans q.2.2.1) y5) fun u ⟨tu, mu, zu, nu⟩ => ?_) (by omega)
        exact ((after u tu).1 (zu.trans y4)).weaken (Nat.le_refl _) fun v ⟨tv, mv, qv⟩ => ⟨by rw [← tu.pc]; exact tu.trans tv, mv.trans (mu.trans y3),
          heap_has (by rw [qv]; exact nu.trans nine) rfl⟩
      | no =>
        simp only [er] at body
        refine Goes.pad (enter.bind (t := (b.comp .start).1.len + (budget - 32770) + 3 + 2) fun x q => Goes.bind (t := 2) (body x q) fun y ⟨y1, y2, y5, y4⟩ =>
          (exit_goes P y1 (y2.trans q.2.2.1) y5).bind (t := 1) fun u ⟨tu, _, zu, _⟩ =>
            ((after u tu).2 (by rw [zu]; exact y4)).weaken (Nat.le_refl _) fun v ⟨v1, v2, v3, v4⟩ => ⟨v1, v2.trans tu.frames, v3, v4⟩) (by omega)
      | more =>
        simp only [er] at body
        exact Goes.pad (enter.bind (t := (b.comp .start).1.len + (budget - 32770) + 3) fun x q => body x q) (by omega)


/-- Fuel and units at entry. Even an input that the program rejects is covered. -/
theorem entry (P : Loaded prog fs) (rate : Rates price cost) {m : Stm} (hm : fs[0]? = some m)
    (V : Entry vm) {b k : Nat} (pay : Extra S fs price n 0 m vm.mem b)
    (fuel : b + 32770 ≤ k) (cu : (b : Int) + 32770 ≤ vm.cu.toInt) :
    Safe prog (handlerOf S cost) k vm := by
  have pc : vm.pc = start (codes fs) 0 := by rw [V.pc]; simp [start]
  have ok := List.all_eq_true.mp P.ok m (List.mem_of_getElem? hm)
  have sh : (m.comp .start).1.len < 32767 := by
    have := (P.at_ (codes_get hm)).2.2.2
    simp only [Code.size, Stm.fn, Code.len] at this
    omega
  have end_ := fn_does (h := handlerOf S cost) (n := (m.comp .start).1.len + b)
      (r := m.eval S fs n 0 vm.mem) P hm V.size pc (.inl rfl) fun {y o'} y1 y2 y3 y4 y5 y6 => by
    have := does P rate n 0 m .start ok sh .start (vm := y) (o := o') y1 (by rw [y2, V.frames]; rfl)
      y4 y5 y6 b (by rw [y3]; exact pay)
    rwa [y3] at this
  have last : ∀ {Q : VmState → Prop},
      Goes prog (handlerOf S cost) ((m.comp .start).1.len + b + 3) vm Q →
      (∀ w, Q w → w.frames = vm.frames ∧ prog.insns[w.pc]? = some (some .exit)) →
      Safe prog (handlerOf S cost) k vm := by
    intro Q run ends
    rcases run k (by omega) (by omega) with done | ⟨j, w, hj, hw, q, e⟩
    · exact done
    obtain ⟨fr, ex⟩ := ends w q
    have read := fetch P.size ex (by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega)
    cases j with
    | zero => omega
    | succ j =>
      intro v
      rw [e]
      simp only [runFuel, stepInsn, read, ite_false]
      rw [ite_eq_right (by rw [fr, V.frames]; simp)]
      simp
  cases res : m.eval S fs n 0 vm.mem with
  | ok g => rw [res] at end_; exact last end_ fun _ q => ⟨q.2.1, q.2.2.2.2⟩
  | no => rw [res] at end_; exact last end_ fun _ q => ⟨q.2.1, q.2.2.1⟩
  | more => rw [res] at end_; exact last end_ fun _ q => q.elim

#assert_std_axioms sys_goes fn_does does entry
end SolanaLift.Vault.Meter
