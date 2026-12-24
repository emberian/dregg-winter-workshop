-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Step
import SolanaLift.Asm.Run

/-!
# What has to hold before a piece of code

`wp Γ c s Q` is what has to be shown of the state `s` for `c` to run and to leave the machine as `Q` says, of the units it took and of where it went (`Out`: on, or out of the function). It
is read off the code by its shape. A loop asks for an invariant and a number that falls with every round, and a call for what `Γ` promises of the function (`Contract`), whose body is then
looked at once, by itself.

`wp_runs` is that it is enough and `wp_iff` that it is no more than needed: where `Γ` is what the calls do, `wp` holds just when there is such a run. So a proof about a program can always be
made this way, with its units to the last one. `wp_halts` takes it to the machine.
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

/-- Of the units and of where the code went. -/
abbrev Post := Nat → Out → Prop

/-- What is known of the calls: `Γ f s Q` that function `f`, called in `s`, comes back with the units and in the state that `Q` allows. -/
abbrev Calling := Nat → St → (Nat → St → Prop) → Prop

def wp (Γ : Calling) : Code → St → Post → Prop
  | .ops is, s, Q => match sysOf is with
    | some k => ∃ n t, Sys k s n t ∧ Q (n + 1) (.on t)
    | none => Safe is s ∧ Q is.length (.on (run is s))
  | .seq a b, s, Q => wp Γ a s fun n o => match o with
    | .on t => wp Γ b t fun m o => Q (n + m) o
    | .ret t => Q n (.ret t)
  | .unless c b, s, Q => (c.holds s = true → Q 1 (.on s)) ∧ (c.holds s = false → wp Γ b s fun n o => Q (n + 1) o)
  | .ite c a b, s, Q => (c.holds s = true → wp Γ a s fun n o => Q (n + 1) o) ∧ (c.holds s = false → wp Γ b s fun n o => match o with
    | .on t => Q (n + 2) (.on t)
    | .ret t => Q (n + 1) (.ret t))
  -- `I v n s`: `v` falls with every round, and `n` units were spent before this one.
  | .loop b c, s, Q => ∃ (I : Nat → Nat → St → Prop) (v : Nat), I v 0 s ∧ ∀ v n s, I v n s → wp Γ b s fun m o => match o with
    | .on t => (c.holds t = false → Q (n + (m + 1)) (.on t)) ∧ (c.holds t = true → ∃ v', v' < v ∧ I v' (n + (m + 1)) t)
    | .ret t => Q (n + m) (.ret t)
  | .call f, s, Q => Γ f s fun n t => Q n (.on t)
  | .ret v, s, Q => Q (leavingUnits v) (.ret (s.leaving v))
  | .guard c v, s, Q => (c.holds s = true → Q (1 + leavingUnits v) (.ret (s.leaving v))) ∧ (c.holds s = false → Q 1 (.on s))

/-- What the calls do, at most `d` deep. -/
def callsOf (fs : List Code) (d : Nat) : Calling := fun f s Q => ∃ n t, Runs fs d (.call f) s n (.on t) ∧ Q n t

/-- What is promised is so. -/
def Calling.Sound (Γ : Calling) (fs : List Code) (d : Nat) : Prop := ∀ f s Q, Γ f s Q → callsOf fs d f s Q

/-- **It is enough.** -/
theorem wp_runs {fs : List Code} {d : Nat} {Γ : Calling} (S : Γ.Sound fs d) : ∀ (c : Code) (s : St) (Q : Post), wp Γ c s Q → ∃ n o, Runs fs d c s n o ∧ Q n o := by
  intro c
  induction c with
  | ops is =>
    intro s Q h
    simp only [wp] at h
    split at h
    · rename_i k e
      obtain ⟨n, t, y, q⟩ := h
      have := sysOf_some e
      subst this
      exact ⟨_, _, .sys y, q⟩
    · exact ⟨_, _, .ops (Ops.ofSafe h.1), h.2⟩
  | seq a b iha ihb =>
    intro s Q h
    obtain ⟨n, o, r, h⟩ := iha s _ h
    cases o with
    | on t => obtain ⟨m, o, r', q⟩ := ihb t _ h; exact ⟨_, _, .seq r r', q⟩
    | ret t => exact ⟨_, _, .seqRet r, h⟩
  | «unless» c b ih =>
    intro s Q ⟨h, k⟩
    cases e : c.holds s with
    | true => exact ⟨_, _, .skip e, h e⟩
    | false => obtain ⟨n, o, r, q⟩ := ih s _ (k e); exact ⟨_, _, .enter e r, q⟩
  | ite c a b iha ihb =>
    intro s Q ⟨h, k⟩
    cases e : c.holds s with
    | true => obtain ⟨n, o, r, q⟩ := iha s _ (h e); exact ⟨_, _, .left e r, q⟩
    | false =>
      obtain ⟨n, o, r, q⟩ := ihb s _ (k e)
      cases o with
      | on t => exact ⟨_, _, .right e r, q⟩
      | ret t => exact ⟨_, _, .rightRet e r, q⟩
  | loop b c ih =>
    intro s Q ⟨I, v, i, h⟩
    -- From any round on.
    have go : ∀ v n s, I v n s → ∃ m o, Runs fs d (.loop b c) s m o ∧ Q (n + m) o := by
      intro v
      induction v using Nat.strongRecOn with
      | ind v rec =>
        intro n s i
        obtain ⟨m, o, r, q⟩ := ih s _ (h v n s i)
        cases o with
        | ret t => exact ⟨_, _, .loopRet r, q⟩
        | on t =>
          cases e : c.holds t with
          | false => exact ⟨_, _, .done r e, q.1 e⟩
          | true =>
            obtain ⟨v', l, i'⟩ := q.2 e
            obtain ⟨m', o, r', q'⟩ := rec v' l _ t i'
            exact ⟨_, _, .again r e r', by rwa [← Nat.add_assoc]⟩
    obtain ⟨m, o, r, q⟩ := go v 0 s i
    exact ⟨m, o, r, by rwa [Nat.zero_add] at q⟩
  | call f =>
    intro s Q h
    obtain ⟨n, t, r, q⟩ := S f s _ h
    exact ⟨_, _, r, q⟩
  | ret v => intro s Q h; exact ⟨_, _, .ret, h⟩
  | guard c v =>
    intro s Q ⟨h, k⟩
    cases e : c.holds s with
    | true => exact ⟨_, _, .out e, h e⟩
    | false => exact ⟨_, _, .pass e, k e⟩

theorem Op.safe {i : Insn} {s t : St} (h : Op i s t) : Asm.safe i s ∧ step i s = t := by
  cases h with
  | aluImm op d i _ v e => exact ⟨by show (evalAlu64 _ _ _ _ _).isSome = true; rw [e]; rfl, by show s.set d ((evalAlu64 _ _ _ _ _).getD 0) = _; rw [e]; rfl⟩
  | aluReg op d r _ v e => exact ⟨by show (evalAlu64 _ _ _ _ _).isSome = true; rw [e]; rfl, by show s.set d ((evalAlu64 _ _ _ _ _).getD 0) = _; rw [e]; rfl⟩
  | const => exact ⟨trivial, rfl⟩
  | ld64 _ _ _ _ h | ld16 _ _ _ _ h | st64 _ _ _ _ h | ld8 _ _ _ _ h | ld32 _ _ _ _ h | st32 _ _ _ _ h => exact ⟨h, rfl⟩

theorem Ops.safe {is : List Insn} {s t : St} (h : Ops is s t) : Safe is s ∧ Asm.run is s = t := by
  induction h with
  | nil => exact ⟨trivial, rfl⟩
  | cons o _ ih => obtain ⟨a, e⟩ := o.safe; subst e; exact ⟨⟨a, ih.1⟩, ih.2⟩

theorem Ops.no_sys {is : List Insn} {s t : St} (h : Ops is s t) : sysOf is = none := by
  unfold sysOf
  split
  · cases h with | cons o _ => cases o
  · rfl

/-- **And no more than is needed.** -/
theorem runs_wp {fs : List Code} {d : Nat} : ∀ (c : Code) (s : St) (Q : Post) (n : Nat) (o : Out), Runs fs d c s n o → Q n o → wp (callsOf fs d) c s Q := by
  intro c
  induction c with
  | ops is =>
    intro s Q n o r q
    simp only [wp]
    cases r with
    | ops h => rw [h.no_sys]; obtain ⟨a, e⟩ := h.safe; exact ⟨a, by rw [e]; exact q⟩
    | sys h => exact ⟨_, _, h, q⟩
  | seq a b iha ihb =>
    intro s Q n o r q
    cases r with
    | seq r r' => exact iha s _ _ _ r (ihb _ _ _ _ r' q)
    | seqRet r => exact iha s _ _ _ r q
  | «unless» c b ih =>
    intro s Q n o r q
    cases r with
    | skip e => exact ⟨fun _ => q, fun e' => by rw [e] at e'; cases e'⟩
    | enter e r => exact ⟨fun e' => (by rw [e] at e'; cases e'), fun _ => ih s _ _ _ r q⟩
  | ite c a b iha ihb =>
    intro s Q n o r q
    cases r with
    | left e r => exact ⟨fun _ => iha s _ _ _ r q, fun e' => by rw [e] at e'; cases e'⟩
    | right e r => exact ⟨fun e' => (by rw [e] at e'; cases e'), fun _ => ihb s _ _ _ r q⟩
    | rightRet e r => exact ⟨fun e' => (by rw [e] at e'; cases e'), fun _ => ihb s _ _ _ r q⟩
  | loop b c ih =>
    intro s Q n o r q
    -- The units that are left fall with every round.
    refine ⟨fun v n s => ∃ o, Runs fs d (.loop b c) s v o ∧ Q (n + v) o, n, ⟨o, r, by rwa [Nat.zero_add]⟩, fun v n s ⟨o, r, q⟩ => ?_⟩
    cases r with
    | done r e => exact ih s _ _ _ r ⟨fun _ => q, fun e' => by rw [e] at e'; cases e'⟩
    | again r e r' => exact ih s _ _ _ r ⟨fun e' => (by rw [e] at e'; cases e'), fun _ => ⟨_, by omega, _, r', by rwa [Nat.add_assoc]⟩⟩
    | loopRet r => exact ih s _ _ _ r q
  | call f =>
    intro s Q n o r q
    cases r with
    | call h r => exact ⟨_, _, .call h r, q⟩
  | ret v => intro s Q n o r q; cases r; exact q
  | guard c v =>
    intro s Q n o r q
    cases r with
    | out e => exact ⟨fun _ => q, fun e' => by rw [e] at e'; cases e'⟩
    | pass e => exact ⟨fun e' => (by rw [e] at e'; cases e'), fun _ => q⟩

/-- **What `wp` says is that there is such a run**, whatever the code. -/
theorem wp_iff {fs : List Code} {d : Nat} (c : Code) (s : St) (Q : Post) : wp (callsOf fs d) c s Q ↔ ∃ n o, Runs fs d c s n o ∧ Q n o :=
  ⟨wp_runs (fun _ _ _ h => h) c s Q, fun ⟨n, o, r, q⟩ => runs_wp c s Q n o r q⟩

/-- Of code that goes on. -/
theorem wp_exec {fs : List Code} {d : Nat} {Γ : Calling} (S : Γ.Sound fs d) {c : Code} {s : St} {Q : Nat → St → Prop}
    (h : wp Γ c s fun n o => ∃ t, o = .on t ∧ Q n t) : ∃ n t, Exec fs d c s n t ∧ Q n t := by
  obtain ⟨n, o, r, t, rfl, q⟩ := wp_runs S c s _ h
  exact ⟨n, t, r, q⟩

/-- A call may be promised less than it does. -/
def Calling.Mono (Γ : Calling) : Prop := ∀ f s Q Q', (∀ n t, Q n t → Q' n t) → Γ f s Q → Γ f s Q'

theorem wp_mono {Γ : Calling} (M : Γ.Mono) : ∀ (c : Code) (s : St) (Q Q' : Post), (∀ n o, Q n o → Q' n o) → wp Γ c s Q → wp Γ c s Q' := by
  intro c
  induction c with
  | ops is =>
    intro s Q Q' k h
    simp only [wp] at h ⊢
    split at h
    · obtain ⟨n, t, y, q⟩ := h; exact ⟨n, t, y, k _ _ q⟩
    · exact ⟨h.1, k _ _ h.2⟩
  | seq a b iha ihb =>
    intro s Q Q' k h
    refine iha s _ _ (fun n o h => ?_) h
    cases o with
    | on t => exact ihb t _ _ (fun m o => k _ o) h
    | ret t => exact k _ _ h
  | «unless» c b ih => intro s Q Q' k h; exact ⟨fun e => k _ _ (h.1 e), fun e => ih s _ _ (fun n o => k _ o) (h.2 e)⟩
  | ite c a b iha ihb =>
    intro s Q Q' k h
    refine ⟨fun e => iha s _ _ (fun n o => k _ o) (h.1 e), fun e => ihb s _ _ (fun n o h => ?_) (h.2 e)⟩
    cases o <;> exact k _ _ h
  | loop b c ih =>
    intro s Q Q' k ⟨I, v, i, h⟩
    refine ⟨I, v, i, fun v n s i => ih s _ _ (fun m o h => ?_) (h v n s i)⟩
    cases o with
    | on t => exact ⟨fun e => k _ _ (h.1 e), h.2⟩
    | ret t => exact k _ _ h
  | call f => intro s Q Q' k h; exact M f s _ _ (fun n t => k n _) h
  | ret v => intro s Q Q' k h; exact k _ _ h
  | guard c v => intro s Q Q' k h; exact ⟨fun e => k _ _ (h.1 e), fun e => k _ _ (h.2 e)⟩

/-! ## Functions by themselves -/

/-- What a function promises: from a state with `pre`, which is that after the call, it comes to its end as `post` says, of the state it started in, the units and the state it ends in. It
calls at most `deep` deep. -/
structure Contract where
  deep : Nat
  pre : St → Prop
  post : St → Nat → St → Prop

/-- The calls that contracts allow at a depth. The call and the return are a unit each. -/
def byContract (K : Nat → Option Contract) (d : Nat) : Calling := fun f s Q =>
  ∃ k, K f = some k ∧ k.deep < d ∧ k.pre s.enter ∧ ∀ n t, k.post s.enter n t → Q (n + 2) (s.leave t)

theorem byContract_mono (K : Nat → Option Contract) (d : Nat) : (byContract K d).Mono := fun _ _ _ _ k ⟨c, e, l, p, q⟩ => ⟨c, e, l, p, fun n t h => k _ _ (q n t h)⟩

/-- Each function keeps its contract if the others do. -/
def AllKeep (fs : List Code) (K : Nat → Option Contract) : Prop :=
  ∀ f k, K f = some k → ∃ b, fs[f]? = some b ∧ ∀ s, k.pre s → wp (byContract K k.deep) b s fun n o => k.post s n o.st

/-- **Functions that keep their contracts may be called by them.** -/
theorem byContract_sound {fs : List Code} {K : Nat → Option Contract} (H : AllKeep fs K) : ∀ d, (byContract K d).Sound fs d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d rec =>
    intro f s Q ⟨k, e, l, p, q⟩
    obtain ⟨b, hb, h⟩ := H f k e
    obtain ⟨n, o, r, post⟩ := wp_runs (rec k.deep l) b s.enter _ (h _ p)
    cases d with
    | zero => omega
    | succ d => exact ⟨_, _, .call hb (r.mono (by omega)), q _ _ post⟩

/-! ## The machine -/

/-- **A program whose entry has it runs so**: with units enough for what is promised, the machine ends in a state that is promised, and has spent just those and the last `exit`. -/
theorem wp_halts {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler} (H : Handles sys) {d : Nat} {Γ : Calling} (S : Γ.Sound fs d) {c : Code}
    (hf : fs[0]? = some c) {s : St} {Q : Post} (h : wp Γ c s Q) {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) (hd : d < 63)
    (hc : ∀ n o, Q n o → (n + 1 : Int) ≤ vm.cu.toInt) :
    ∃ n o vm', Q n o ∧ runFuel prog sys (n + 1) vm = .halt .ok vm' ∧ VRel vm' o.st ∧ vm'.cu.toInt = vm.cu.toInt - (n + 1) := by
  obtain ⟨n, o, r, q⟩ := wp_runs S c s Q h
  obtain ⟨vm', a, b, e⟩ := r.halts P H hf R hp hfr hd (hc n o q)
  exact ⟨n, o, vm', q, a, b, e⟩

/-! ## An example with all of it: the sum of at most 32 words, by a function that refuses more -/

namespace SumWords

/-- `r1` the words and `r2` how many. The sum comes to `r4`, and `r0` is zero, or 7 where there are too many. -/
def sum : Code := .all [
  .guard ⟨.gt, r2, .imm 32⟩ (some 7), .ops [movi r4 0],
  .unless ⟨.eq, r2, .imm 0⟩ (.loop (.ops [ld64 r5 r1 0, add r4 r5, addi r1 8, addi r2 (-1)]) ⟨.ne, r2, .imm 0⟩),
  .ops [movi r0 0]]

/-- Its caller returns what it refuses with, and otherwise puts the sum in memory. -/
def main : Code := .all [.call 1, .guard ⟨.ne, r0, .imm 0⟩ none, .ops [st64 r6 0 r4]]

def program : List Code := [main, sum]

def total (b : UInt64 → UInt8) : UInt64 → Nat → UInt64
  | _, 0 => 0
  | p, n + 1 => get64 b p + total b (p + 8) n

def words (s : St) : Nat := (s.reg r2).toNat

def contracts : Nat → Option Contract
  | 1 => some {
      deep := 0
      pre := fun s => words s ≤ 32 → ∀ i, i < words s → s.mem.reads (s.reg r1 + .ofNat (8 * i)) 8
      post := fun s n t => t.mem = s.mem ∧ if words s ≤ 32 then n = 4 + 5 * words s ∧ t.reg r0 = 0 ∧ t.reg r4 = total s.mem.byte (s.reg r1) (words s) else n = 2 ∧ t.reg r0 = 7 }
  | _ => none

theorem gt32 (s : St) : Cond.holds ⟨.gt, r2, .imm 32⟩ s = !decide (words s ≤ 32) := by
  show decide (s.reg r2 > sext32To64 32) = _
  rw [show sext32To64 32 = 32 by decide, ← decide_not]
  refine decide_eq_decide.2 ?_
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, Nat.not_le]; exact Iff.rfl

theorem is0 (op : JmpCond) (h : op = .eq ∨ op = .ne) (s : St) : Cond.holds ⟨op, r2, .imm 0⟩ s = (if op = .eq then decide (words s = 0) else !decide (words s = 0)) := by
  have e : (s.reg r2 = 0) ↔ words s = 0 := by rw [← UInt64.toNat_inj]; exact Iff.rfl
  rcases h with rfl | rfl
  · show (s.reg r2 == sext32To64 0) = _
    rw [show sext32To64 0 = 0 by decide, ite_eq_left rfl]
    exact decide_eq_decide.2 e
  · show (s.reg r2 != sext32To64 0) = _
    rw [show sext32To64 0 = 0 by decide, ite_eq_right (by decide)]
    exact congrArg not (decide_eq_decide.2 e)

theorem sum_kept : AllKeep program contracts := by
  intro f k e
  match f, e with
  | 1, e =>
    cases e
    refine ⟨sum, rfl, fun s pre => ?_⟩
    dsimp only at pre ⊢
    simp only [sum, Code.all, wp, gt32]
    refine ⟨fun g => ?_, fun g => ?_⟩
    · have g : ¬ words s ≤ 32 := by simpa using g
      rw [ite_eq_right g]
      exact ⟨rfl, rfl, by show (s.set r0 (sext32To64 7)).reg r0 = 7; asm []⟩
    · have g : words s ≤ 32 := by simpa using g
      rw [ite_eq_left g]
      simp only [sysOf, movi]
      refine ⟨⟨rfl, trivial⟩, fun z => ?_, fun z => ?_⟩
      · rw [is0 _ (.inl rfl), ite_eq_left rfl, decide_eq_true_eq] at z
        have z : words s = 0 := z
        refine ⟨⟨rfl, trivial⟩, rfl, by rw [z]; rfl, rfl, ?_⟩
        rw [z]; rfl
      · rw [is0 _ (.inl rfl), ite_eq_left rfl, decide_eq_false_iff_not] at z
        have z : ¬ words s = 0 := z
        refine ⟨fun v n t => t.mem = s.mem ∧ words t = v ∧ v ≠ 0 ∧ v ≤ words s ∧ n = 5 * (words s - v) ∧ (∀ i, i < v → s.mem.reads (t.reg r1 + .ofNat (8 * i)) 8) ∧
          t.reg r4 + total s.mem.byte (t.reg r1) v = total s.mem.byte (s.reg r1) (words s), words s, ?_, ?_⟩
        · refine ⟨rfl, rfl, z, Nat.le_refl _, by omega, pre g, ?_⟩
          show sext32To64 0 + _ = _
          rw [show sext32To64 0 = 0 by decide, UInt64.zero_add]; rfl
        · intro v n t ⟨m, hv, nz, le, hn, rd, acc⟩
          obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
          have rd0 : t.mem.reads (t.reg r1) 8 := by rw [m]; simpa using rd 0 (by omega)
          simp only [sysOf]
          refine ⟨by asm []; exact rd0, ?_⟩
          -- What a round leaves, of which only this is used.
          obtain ⟨u, eu, um, u2, u1, u4⟩ : ∃ u, run [ld64 r5 r1 0, add r4 r5, addi r1 8, addi r2 (-1)] t = u ∧ u.mem = t.mem ∧ u.reg r2 = t.reg r2 + 0xffffffffffffffff ∧
              u.reg r1 = t.reg r1 + 8 ∧ u.reg r4 = t.reg r4 + get64 t.mem.byte (t.reg r1) := ⟨_, rfl, by asm [], by asm [], by asm [], by asm []⟩
          rw [eu]
          clear eu
          have less : words u = v := by
            show (u.reg r2).toNat = v
            have : (t.reg r2).toNat = v + 1 := hv
            rw [u2, UInt64.toNat_add, this]; simp only [UInt64.reduceToNat]; omega
          have rest : u.reg r4 + total s.mem.byte (u.reg r1) v = total s.mem.byte (s.reg r1) (words s) := by
            rw [← acc, total, ← m, u4, u1, UInt64.add_assoc]
          refine ⟨fun o => ?_, fun o => ?_⟩
          · rw [is0 _ (.inr rfl), ite_eq_right (by decide), less] at o
            have o : v = 0 := by simpa using o
            subst o
            refine ⟨⟨rfl, trivial⟩, um.trans m, ?_⟩
            rw [ite_eq_left g]
            refine ⟨by simp only [List.length_cons, List.length_nil]; omega, rfl, ?_⟩
            rw [← rest, total, UInt64.add_zero]; rfl
          · rw [is0 _ (.inr rfl), ite_eq_right (by decide), less] at o
            have o : ¬ v = 0 := by simpa using o
            refine ⟨v, by omega, um.trans m, less, o, by omega, by simp only [List.length_cons, List.length_nil]; omega, fun i hi => ?_, rest⟩
            have := rd (i + 1) (by omega)
            rw [u1]
            rwa [show 8 * (i + 1) = 8 + 8 * i by omega, UInt64.ofNat_add, ← UInt64.add_assoc] at this

/-- **The sum of the words is stored, in `9 + 5 n` units; and of more than 32 words the program returns 7, and stores nothing.** -/
theorem main_runs (s : St) (rd : words s ≤ 32 → ∀ i, i < words s → s.mem.reads (s.reg r1 + .ofNat (8 * i)) 8) (wr : s.mem.writes (s.reg r6) 8) :
    ∃ n o, Runs program 1 main s n o ∧
      if words s ≤ 32 then n = 8 + 5 * words s ∧ ∃ t, o = .on t ∧ t.mem.byte = put64 s.mem.byte (s.reg r6) (total s.mem.byte (s.reg r1) (words s))
      else n = 5 ∧ ∃ t, o = .ret t ∧ t.reg r0 = 7 ∧ t.mem = s.mem := by
  refine wp_runs (byContract_sound sum_kept 1) main s _ ?_
  have w : words s.enter = words s := congrArg UInt64.toNat (enter_reg s r2 (by decide))
  have p : s.enter.reg r1 = s.reg r1 := enter_reg s r1 (by decide)
  have pre : words s.enter ≤ 32 → ∀ i, i < words s.enter → s.enter.mem.reads (s.enter.reg r1 + .ofNat (8 * i)) 8 := by rw [w, p]; exact rd
  refine ⟨_, rfl, by decide, pre, fun n t post => ?_⟩
  dsimp only at post ⊢
  rw [w, p, enter_mem] at post
  obtain ⟨m, post⟩ := post
  have lo : ∀ q, ¬ (6 ≤ q ∧ q ≤ 10) → (s.leave t).reg q = t.reg q := fun q h => leave_lo s t q h
  have h0 : (s.leave t).reg r0 = t.reg r0 := lo r0 (by decide)
  have six : (s.leave t).reg r6 = s.reg r6 := leave_hi s t r6 (by decide)
  have c : Cond.holds ⟨.ne, r0, .imm 0⟩ (s.leave t) = (t.reg r0 != 0) := by
    show ((s.leave t).reg r0 != sext32To64 0) = _
    rw [h0, show sext32To64 0 = 0 by decide]
  simp only [Code.all, wp, c]
  by_cases g : words s ≤ 32
  · rw [ite_eq_left g] at post
    obtain ⟨hn, z, tot⟩ := post
    refine ⟨fun e => (by rw [z] at e; cases e), fun _ => ?_⟩
    simp only [sysOf]
    refine ⟨⟨by show (s.leave t).mem.writes ((s.leave t).reg r6 + off 0) 8; rw [six, leave_mem, m, show off 0 = 0 by decide, UInt64.add_zero]; exact wr, trivial⟩, ?_⟩
    rw [ite_eq_left g]
    refine ⟨by simp only [List.length_cons, List.length_nil]; omega, _, rfl, ?_⟩
    show put64 (s.leave t).mem.byte ((s.leave t).reg r6 + off 0) ((s.leave t).reg r4) = _
    rw [six, leave_mem, m, show off 0 = 0 by decide, UInt64.add_zero, lo r4 (by decide), tot]
  · rw [ite_eq_right g] at post
    obtain ⟨hn, z⟩ := post
    refine ⟨fun _ => ?_, fun e => (by rw [z] at e; cases e)⟩
    rw [ite_eq_right g]
    exact ⟨by simp only [leavingUnits]; omega, _, rfl, h0.trans z, m⟩

end SumWords

#assert_std_axioms wp_runs wp_iff wp_mono byContract_sound wp_halts SumWords.main_runs

end SolanaLift.Asm
