-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Compile
import SolanaLift.Surface.OptSound
import SolanaLift.Surface.ExpandSound
import SolanaLift.Surface.TreesSound
import SolanaLift.Surface.LowerSound
import SolanaLift.Surface.AllocRun
import SolanaLift.Surface.EmitSound
import Dsig.Tactics.StdAxioms

/-!
# The compiled program does what the statement means

`S.compile_sound`: for every statement, all hints and every input, trjitt's machine on the compiled slots ends as
`S.meaning` says, whatever units it has. `S.compile_only`: what the machine accepts, the statement accepts, with the
same accounts. No program is mentioned; the hints come from a search and may be anything.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

/-! ## The passes together -/

/-- The variables at the start. -/
def start : Env := fun x => if x = vIn then 0x400000000 else if x = vFp then frame else 0

theorem start_facts (m : GuestMem) : Facts.True atStart start m := by
  intro f hf
  simp only [atStart, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp only [Fact.True] <;> decide

/-- What a program does with a memory: a statement that comes to its end without accepting has refused. -/
def S.meaning (R : Runtime) (N : Nat) (s : S) (m : GuestMem) : Res := (s.eval R N start m).on fun _ _ => .fail

theorem turns_stuck {f : (Env → GuestMem → End) → Env → GuestMem → End} (h : ∀ g, (∀ e m, g e m ≠ .done .stuck) → ∀ e m, f g e m ≠ .done .stuck) :
    ∀ n e m, turns f n e m ≠ .done .stuck
  | 0, _, _ => by simp [turns]
  | n + 1, e, m => h _ (turns_stuck h n) e m

/-- No statement is stuck. -/
theorem S.not_stuck (R : Runtime) (N : Nat) : ∀ (s : S) (e : Env) (m : GuestMem), s.eval R N e m ≠ .done .stuck
  | .skip, _, _ => by simp [S.eval]
  | .set _ a, e, m => by simp only [S.eval]; split <;> simp
  | .st w b o a, e, m => by simp only [S.eval]; split <;> simp
  | .req c _, e, m => by simp only [S.eval]; split <;> simp
  | .seq a b, e, m => by
    simp only [S.eval]
    split
    · exact b.not_stuck R N _ _
    · exact a.not_stuck R N e m
  | .ite c t f, e, m => by
    simp only [S.eval]
    split
    · exact t.not_stuck R N e m
    · exact f.not_stuck R N e m
    · simp
  | .while c b, e, m => by
    simp only [S.eval]
    refine turns_stuck (fun g hg e m => ?_) N e m
    split
    · split
      · exact hg _ _
      · exact b.not_stuck R N e m
    · simp
    · simp
  | .repeat b c, e, m => by
    simp only [S.eval]
    refine turns_stuck (fun g hg e m => ?_) N e m
    split
    · split
      · exact hg _ _
      · simp
      · simp
    · exact b.not_stuck R N e m
  | .sys x f as, e, m => by simp only [S.eval]; split <;> simp
  | .accept, _, _ => by simp [S.eval]
  | .reject _, _, _ => by simp [S.eval]

theorem S.meaning_stuck (R : Runtime) (N : Nat) (s : S) (m : GuestMem) : s.meaning R N m ≠ .stuck := by
  unfold S.meaning
  have := s.not_stuck R N start m
  cases h : s.eval R N start m with
  | next e m => simp [End.on]
  | done r => rw [h] at this; intro c; exact this (by simp only [End.on] at c; rw [c])

theorem T.zeros_run (S : Runtime) (N : Nat) (z : Nat → Bool) : ∀ (t : T) (n : Nat) (D : List Den), (t.zeros z n).1.run S N D = t.run S N D
  | .ins i k, n, D => by funext e m; simp only [T.zeros, T.run, k.zeros_run S N z n D]
  | .ite c t f, n, D => by funext e m; simp only [T.zeros, T.run, t.zeros_run S N z n D, f.zeros_run S N z _ D]
  | .join b k, n, D => by simp only [T.zeros, T.run, b.zeros_run S N z n D, k.zeros_run S N z _]
  | .loop b, n, D => by simp only [T.zeros, T.run]; congr 1; funext x; exact b.zeros_run S N z n _
  | .sure c k, n, D => by funext e m; simp only [T.zeros, T.run, k.zeros_run S N z n D]
  | .jmp _, _, _ => rfl
  | .acc _, _, _ => rfl
  | .fail _, _, _ => rfl

/-- **Every pass up to the allocation**, for all hints. -/
theorem S.term_run {R : Runtime} (hS : Keeps R) (N₀ : Nat) {h : Hints} {N : Nat} {s : S} {t : T} (u : s.under N = true) (ht : s.term h N = some t) {m : GuestMem}
    (P : Flat m) : t.run R N₀ [] start m = s.meaning R N₀ m := by
  -- the statement as a term
  have none_ : ∀ (J : List (Nat × Facts)), Joined J [] [] := fun _ _ _ _ _ _ _ => rfl
  have even : ∀ n, Even n [] [] := fun _ _ _ _ _ _ _ => rfl
  have r1 : (s.lower (.fail 1) N).1.run R N₀ [] start m = s.meaning R N₀ m :=
    s.lower_run hS N₀ (.fail 1) N [] (fun _ _ => .fail) u (Nat.le_refl _) (fun _ _ _ _ _ => rfl) start start m P (Same_.refl _ _)
  have first : (s.first h.plan N).run R N₀ [] start m = s.meaning R N₀ m := by
    unfold S.first
    generalize s.lower (.fail 1) N = q at r1
    obtain ⟨t1, n⟩ := q
    simp only at r1 ⊢
    have r2 : ((t1.opt (fun _ => true) atStart).1.trees none).run R N₀ [] start m = s.meaning R N₀ m := by
      rw [T.trees_run, T.opt_run hS N₀ _ t1 atStart [] [] (none_ _) start m P (start_facts m)]; exact r1
    generalize (t1.opt (fun _ => true) atStart).1.trees none = t2 at r2
    have r3 : (if t2.under n then t2.expand h.plan n 0 else (t2, n, 0)).1.run R N₀ [] start m = s.meaning R N₀ m := by
      split
      · rename_i c
        rw [T.expand_run hS N₀ h.plan t2 n 0 [] [] c (Nat.le_refl _) (even _) start start m P (Same_.refl _ _)]; exact r2
      · exact r2
    generalize (if t2.under n then t2.expand h.plan n 0 else (t2, n, 0)) = q at r3
    obtain ⟨t3, n3, _⟩ := q
    simp only at r3 ⊢
    split
    · rename_i c
      rw [T.again_run hS N₀ t3 [] n3 [] [] c (Nat.le_refl _) (fun _ _ _ _ h => by simp at h) (even _) start start m P (Same_.refl _ _) .nil]; exact r3
    · exact r3
  unfold S.term T.second at ht
  simp only [Option.map_eq_some_iff] at ht
  obtain ⟨t6, hs, rfl⟩ := ht
  rw [T.zeros_run]
  generalize s.first h.plan N = t4 at first hs
  have r5 : ((t4.opt h.keep atStart).1.opt h.keep atStart).1.run R N₀ [] start m = s.meaning R N₀ m := by
    rw [T.opt_run hS N₀ _ _ atStart [] [] (none_ _) start m P (start_facts m), T.opt_run hS N₀ _ t4 atStart [] [] (none_ _) start m P (start_facts m)]; exact first
  have ns : ((t4.opt h.keep atStart).1.opt h.keep atStart).1.run R N₀ [] start m ≠ .stuck := by rw [r5]; exact s.meaning_stuck R N₀ m
  have r6 := T.strip_run R N₀ _ [] [] (fun _ _ _ _ => rfl) start m ns
  have r7 := T.sink_run hS N₀ _ [] [] t6 hs rfl (fun j => by simp [Pends.ok]) [] [] (fun j e m _ => by simp [after, made]) start m P
  rw [r7]
  simp only [after, made]
  rw [r6, r5]

/-! ## The machine -/

/-- The machine as the runtime starts it: the address of the input in `r1`, the end of the frame in `r10`, zero in
`r0`, nobody's frame, and a memory with the regions of sBPF v3 and a frame of stack. -/
structure Boot (vm : VmState) (m : GuestMem) : Prop where
  size : vm.regs.size = 11
  r0 : vm.getReg 0 = 0
  r1 : vm.getReg 1 = 0x400000000
  r10 : vm.getReg 10 = frame
  pc : vm.pc = 0
  frames : vm.frames = #[]
  mem : vm.mem = m
  flat : Flat m
  stack : 4096 ≤ m.stack.data.size

/-- What the machine does, for any number `k` of steps and any units it starts with, where the program means `r`.

* The program accepts with the memory `m`: the machine ends without an error, with 0 in `r0` and the accounts, the heap
  and the constants of `m`, and `m` itself when no variable is kept in the stack (`st`).
* It refuses: the machine ends with an error or something else than 0 in `r0`, and the runtime undoes what was written.
* In both cases the units or the steps may run out first; `B` of both are enough when the program calls no function of
  the runtime (`q`).
* A loop is not at its end after its rounds: the machine has not ended after `M` steps. -/
def Outcome (prog : VerifiedProgram) (h : SyscallHandler) (vm : VmState) (st : Bool) (q : Prop) (M B : Nat) : Res → Prop
  | .ok m => ∀ k, (∃ v, runFuel prog h k vm = .halt .ok v ∧ v.getReg 0 = 0 ∧ Alike v.mem m ∧ (st = false → v.mem = m)) ∨
      ((∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∧ (q → k < B ∨ vm.cu.toInt < B))
  | .fail => ∀ k, (∃ c v, runFuel prog h k vm = .halt c v ∧ c ≠ .outOfCompute ∧ (c = .ok → v.getReg 0 ≠ 0)) ∨
      ((∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∧ (q → k < B ∨ vm.cu.toInt < B))
  | .more => ∀ k, k ≤ M → ∃ v, runFuel prog h k vm = .halt .outOfCompute v
  | .stuck => False

section
variable {prog : VerifiedProgram} {h : SyscallHandler} {R : Runtime} {hints : Hints} {N : Nat} {s : S} {a : A} {l : List (Option Insn)} {vm : VmState} {m : GuestMem}

/-- **Soundness**, for every statement and all hints. -/
theorem S.compile_sound (hS : Keeps R) (hA : Answers h R) (u : s.under N = true) (ha : s.tree hints N = some a) (hl : a.text = some l) (L : Loaded prog l)
    (b : Boot vm m) (n : Nat) : Outcome prog h vm hints.stack (a.free = true) n (a.cost n []) (s.meaning R n m) := by
  simp only [S.tree, Option.map_eq_some_iff, Option.bind_eq_some_iff] at ha
  obtain ⟨a0, ⟨t, ht, hc⟩, rfl⟩ := ha
  obtain ⟨Rg, hR⟩ : ∃ Rg : Regs, Rg = fun r => vm.getReg r := ⟨_, rfl⟩
  have same : Same vm Rg m := ⟨b.size, fun r _ => by rw [hR], b.mem, b.frames⟩
  have rel : ResRel hints.stack (a0.run R n [] Rg m) (t.run R n [] start m) :=
    T.compile_run hS n hc b.flat b.stack (by rw [hR]; exact b.r1) (by rw [hR]; exact b.r0) rfl (by rw [hR]; exact b.r10) rfl rfl
  rw [S.term_run hS n u ht b.flat] at rel
  have tidy : (a0.tidy []).run R n [] Rg m = a0.run R n [] Rg m :=
    a0.tidy_run hS n [] [] [] Rg m b.flat (fun _ _ _ _ => rfl) (fun _ h => by simp at h)
  have good := A.text_good (q := (a0.tidy []).free = true) (N := n) hl L hA (fun x => x) same b.pc
  rw [tidy] at good
  cases hm : s.meaning R n m with
  | stuck => exact absurd hm (s.meaning_stuck R n m)
  | more => rw [hm] at rel; rw [show a0.run R n [] Rg m = .more from rel] at good; exact good
  | fail => rw [hm] at rel; rw [show a0.run R n [] Rg m = .fail from rel] at good; exact good
  | ok m' =>
    rw [hm] at rel
    obtain ⟨m1, e, M⟩ := rel
    rw [e] at good
    have al : Alike m1 m' ∧ (hints.stack = false → m1 = m') := by
      obtain ⟨_, _, M⟩ := M
      cases x : hints.stack with
      | false => rw [x] at M; have M : m1 = m' := M; subst M; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
      | true => rw [x] at M; exact ⟨M.1, fun y => by cases y⟩
    intro k
    rcases good k with ⟨v, e1, e2, e3⟩ | o
    · exact .inl ⟨v, e1, e3, by rw [e2]; exact al.1, fun x => by rw [e2]; exact al.2 x⟩
    · exact .inr o

/-- **What the machine accepts, the statement accepts**, with the same accounts. -/
theorem S.compile_only (hS : Keeps R) (hA : Answers h R) (u : s.under N = true) (ha : s.tree hints N = some a) (hl : a.text = some l) (L : Loaded prog l)
    (b : Boot vm m) {k : Nat} {v : VmState} (e : runFuel prog h k vm = .halt .ok v) (z : v.getReg 0 = 0) :
    ∃ m', s.meaning R k m = .ok m' ∧ Alike v.mem m' ∧ (hints.stack = false → v.mem = m') := by
  have o := S.compile_sound hS hA u ha hl L b k
  cases hm : s.meaning R k m with
  | stuck => exact absurd hm (s.meaning_stuck R k m)
  | more => rw [hm] at o; obtain ⟨w, x⟩ := o k (Nat.le_refl _); rw [e] at x; cases x
  | fail =>
    rw [hm] at o
    rcases o k with ⟨c, w, x, _, y⟩ | ⟨⟨w, x⟩, _⟩
    · rw [e] at x; cases x; exact absurd z (y rfl)
    · rw [e] at x; cases x
  | ok m' =>
    rw [hm] at o
    rcases o k with ⟨w, x, _, y⟩ | ⟨⟨w, x⟩, _⟩
    · rw [e] at x; cases x; exact ⟨m', rfl, y⟩
    · rw [e] at x; cases x
end

#assert_std_axioms S.compile_sound
#assert_std_axioms S.compile_only

end SolanaLift.Surface
