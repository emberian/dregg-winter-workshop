-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.LayoutSound

/-!
# The laid out code runs as the tree does
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (flat slots At step_at)

set_option autoImplicit false

theorem JmpCond.neg_eval {op op' : JmpCond} (h : JmpCond.neg op = some op') (a b : UInt64) : evalJcc64 op' a b = !evalJcc64 op a b := by
  cases op <;> simp only [JmpCond.neg, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [evalJcc64, bne, Bool.not_not] <;>
    first
      | rfl
      | (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ge_iff_le, gt_iff_lt,
          UInt64.not_lt, UInt64.not_le, Int64.not_lt, Int64.not_le])

section
variable {prog : VerifiedProgram} {h : SyscallHandler} {S : Runtime} {q : Prop} {N : Nat}

theorem A.emit_length (P : Places) : ∀ (a : A) (pc : Nat) (nx : Option Nat), (a.emit P pc nx).length = a.len nx
  | .ops is k, pc, nx => by simp [A.emit, A.len, k.emit_length P]
  | .jcc op r s t e, pc, nx => by
    simp only [A.emit, A.len]
    split
    · simp [e.emit_length P]; omega
    · split
      · simp [t.emit_length P]; omega
      · simp [e.emit_length P, t.emit_length P]; omega
  | .jmp j, pc, nx => by simp only [A.emit, A.len]; split <;> rfl
  | .join b k, pc, nx => by
    simp only [A.emit, A.len]
    split
    · simp [k.emit_length _, b.emit_length _]
    · exact k.emit_length _ _ _
  | .loop b, pc, nx => b.emit_length _ _ _
  | .fail _, _, _ => rfl
  | .exit, _, _ => rfl
  | .sys _ _ k, pc, nx => by simp [A.emit, A.len, k.emit_length P]; omega

/-- What is known where the code of `a` is: the labels it jumps to are places from which the machine goes on as `D`
says, and its refusals are places that refuse. -/
structure Around (prog : VerifiedProgram) (h : SyscallHandler) (q : Prop) (M : Nat) (P : Places) (D : List DenA) (C : List Nat)
    (a : A) (pc : Nat) (nx : Option Nat) : Prop where
  fits : pc + a.len nx ≤ 32767
  lab : ∀ j, a.jumps j = true → ∃ p d Mj, P.lab[j]? = some p ∧ p ≤ 32767 ∧ D[j]? = some d ∧ M ≤ Mj + 1 ∧
    (nx = some j → p = pc + a.len nx ∧ M ≤ Mj) ∧
    ∀ vm R m, Same vm R m → vm.pc = p → Good prog h q Mj (C.getD j 0) vm (d R m)
  bad : ∀ c, c ∈ a.codes → P.bad c ≤ 32767 ∧ ∀ B M vm R m, Same vm R m → vm.pc = P.bad c → Good prog h q M (B + 2) vm .fail

theorem A.shut_jumps : ∀ (a : A) (n : Nat), a.shut n = true → ∀ j, a.jumps j = true → j < n
  | .ops _ k, n, h, j, hj => k.shut_jumps n h j hj
  | .sys _ _ k, n, h, j, hj => k.shut_jumps n h j hj
  | .jcc _ _ _ t e, n, h, j, hj => by
    simp only [A.shut, Bool.and_eq_true] at h
    simp only [A.jumps, Bool.or_eq_true] at hj
    rcases hj with x | x
    · exact t.shut_jumps n h.1 j x
    · exact e.shut_jumps n h.2 j x
  | .jmp i, n, h, j, hj => by simp [A.shut] at h; simp [A.jumps] at hj; omega
  | .join b k, n, h, j, hj => by
    simp only [A.shut, Bool.and_eq_true] at h
    simp only [A.jumps, Bool.or_eq_true, Bool.and_eq_true] at hj
    rcases hj with x | x
    · exact b.shut_jumps n h.1 j x.2
    · have := k.shut_jumps (n + 1) h.2 _ x; omega
  | .loop b, n, h, j, hj => by have := b.shut_jumps (n + 1) h _ hj; omega
  | .fail _, _, _, _, hj => by simp [A.jumps] at hj
  | .exit, _, _, _, hj => by simp [A.jumps] at hj

theorem A.short_cases {a : A} (hs : a.short = true) : (∃ j, a = .jmp j) ∨ ∃ c, a = .fail c := by
  cases a <;> simp [A.short] at hs
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- Code that is a jump: where a branch goes directly, the machine goes on as the code says. -/
theorem goes_good {M : Nat} {P : Places} {D : List DenA} {C : List Nat} {a : A} (hs : a.short = true)
    (lab : ∀ j, a.jumps j = true → ∃ p d Mj, P.lab[j]? = some p ∧ p ≤ 32767 ∧ D[j]? = some d ∧ M ≤ Mj + 1 ∧
      ∀ vm R m, Same vm R m → vm.pc = p → Good prog h q Mj (C.getD j 0) vm (d R m))
    (bad : ∀ c, c ∈ a.codes → P.bad c ≤ 32767 ∧ ∀ B M vm R m, Same vm R m → vm.pc = P.bad c → Good prog h q M (B + 2) vm .fail) :
    (a.goes P).getD 0 ≤ 32767 ∧ ∃ Mj, M ≤ Mj + 1 ∧
      ∀ vm R m, Same vm R m → vm.pc = (a.goes P).getD 0 → Good prog h q Mj (a.cost N C) vm (a.run S N D R m) := by
  rcases A.short_cases hs with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨p, d, Mj, e, hp, ed, hM, g⟩ := lab j (by simp [A.jumps])
    simp only [A.goes, e, Option.getD_some]
    refine ⟨hp, Mj, hM, fun vm R m s pc => ?_⟩
    simp only [A.run, List.getD_eq_getElem?_getD, ed, Option.getD_some, A.cost]
    have := g vm R m s pc
    rw [List.getD_eq_getElem?_getD] at this
    exact this.mono (Nat.le_refl _) (by omega)
  · obtain ⟨hp, g⟩ := bad c (by simp [A.codes])
    exact ⟨hp, M, by omega, fun vm R m s pc => g 1 M vm R m s pc⟩

/-- **The code runs as its meaning says**, whatever the machine's units and steps. -/
theorem A.emit_good {l : List (Option Insn)} (L : Loaded prog l) (hA : Answers h S) : ∀ (a : A) (M : Nat) (P : Places) (D : List DenA) (C : List Nat)
    (pc : Nat) (nx : Option Nat), M ≤ N → a.ok = true → (q → a.free = true) → At prog pc (a.emit P pc nx) → Around prog h q M P D C a pc nx →
    ∀ vm R m, Same vm R m → vm.pc = pc → Good prog h q M (a.cost N C) vm (a.run S N D R m)
  | .ops is k, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    simp only [A.ok, Bool.and_eq_true] at ok
    simp only [A.cost]
    have H1 := H.left
    have H2 := H.right
    refine stepsR_good L is ok.1 s (by rw [pe]; exact H1) ?_
    simp only [A.run]
    cases e : stepsR is R m with
    | none => rfl
    | some p =>
      intro w s' pw
      refine k.emit_good L hA M P D C _ nx hN ok.2 fr H2 ⟨?_, ?_, W.bad⟩ w _ _ s' (by rw [pw, pe])
      · have := W.fits; simp only [A.len] at this; omega
      · intro j hj
        obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j hj
        exact ⟨p, d, Mj, a1, a2, a3, a4, fun x => ⟨by rw [(a5 x).1]; simp only [A.len]; omega, (a5 x).2⟩, a6⟩
  | .jcc op r x t e, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    simp only [A.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨okr, okx⟩, okt⟩, oke⟩ := ok
    have okx' : ∀ p, x = .reg p → p < 11 := by rintro p rfl; simpa using okx
    have ft : q → t.free = true := fun y => by have := fr y; simp only [A.free, Bool.and_eq_true] at this; exact this.1
    have fe : q → e.free = true := fun y => by have := fr y; simp only [A.free, Bool.and_eq_true] at this; exact this.2
    have labt : ∀ j, t.jumps j = true → A.jumps (.jcc op r x t e) j = true := fun j hj => by simp [A.jumps, hj]
    have labe : ∀ j, e.jumps j = true → A.jumps (.jcc op r x t e) j = true := fun j hj => by simp [A.jumps, hj]
    have badt : ∀ c, c ∈ t.codes → c ∈ A.codes (.jcc op r x t e) := fun c hc => by simp [A.codes, hc]
    have bade : ∀ c, c ∈ e.codes → c ∈ A.codes (.jcc op r x t e) := fun c hc => by simp [A.codes, hc]
    have wf := W.fits
    subst pe
    have mt : t.cost N C ≤ max (t.cost N C) (e.cost N C) := Nat.le_max_left _ _
    have me : e.cost N C ≤ max (t.cost N C) (e.cost N C) := Nat.le_max_right _ _
    -- an arm that is a jump
    have direct : ∀ a : A, a.short = true → (∀ j, a.jumps j = true → A.jumps (.jcc op r x t e) j = true) →
        (∀ c, c ∈ a.codes → c ∈ A.codes (.jcc op r x t e)) →
        (a.goes P).getD 0 ≤ 32767 ∧ ∀ w, Same w R m → w.pc = (a.goes P).getD 0 → Good prog h q (M - 1) (a.cost N C) w (a.run S N D R m) := by
      intro a hs j1 c1
      obtain ⟨g1, Mj, g2, g3⟩ := goes_good (S := S) (N := N) (M := M) (D := D) (C := C) (P := P) (prog := prog) (h := h) (q := q) hs
        (fun j hj => by obtain ⟨p, d, Mj, a1, a2, a3, a4, _, a6⟩ := W.lab j (j1 j hj); exact ⟨p, d, Mj, a1, a2, a3, a4, a6⟩)
        (fun c hc => W.bad c (c1 c hc))
      exact ⟨g1, fun w sw pw => (g3 w R m sw pw).mono (by omega) (Nat.le_refl _)⟩
    -- an arm whose code is at `pc'`, and ends where the whole does
    have aroundNear : ∀ (a : A) (pc' : Nat), pc' + a.len nx = vm.pc + A.len (.jcc op r x t e) nx →
        (∀ j, a.jumps j = true → A.jumps (.jcc op r x t e) j = true) → (∀ c, c ∈ a.codes → c ∈ A.codes (.jcc op r x t e)) →
        Around prog h q (M - 1) P D C a pc' nx := by
      intro a pc' el j1 c1
      refine ⟨by omega, fun j hj => ?_, fun c hc => W.bad c (c1 c hc)⟩
      obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j (j1 j hj)
      exact ⟨p, d, Mj, a1, a2, a3, by omega, fun y => ⟨by rw [(a5 y).1]; exact el.symm, by have := (a5 y).2; omega⟩, a6⟩
    have goal : ∀ {B : Nat}, B ≤ max (t.cost N C) (e.cost N C) → ∀ (op' : JmpCond) (to : Nat), to ≤ 32767 →
        prog.insns[vm.pc]? = some (some (jumpTo op' r x vm.pc to)) →
        (∀ w, Same w R m → w.pc = (if evalJcc64 op' (R r) (x.val R) then to else vm.pc + 1) →
          Good prog h q (M - 1) (max (t.cost N C) (e.cost N C)) w (if evalJcc64 op (R r) (x.val R) then t.run S N D R m else e.run S N D R m)) →
        Good prog h q M (1 + max (t.cost N C) (e.cost N C)) vm (if evalJcc64 op (R r) (x.val R) then t.run S N D R m else e.run S N D R m) :=
      fun _ op' to hto hi k => by
        have := jump_good L okr okx' s hi (by omega) (by omega) k
        exact this.mono (by omega) (by omega)
    simp only [A.cost, A.run]
    by_cases ht : t.short = true
    · have H' : At prog vm.pc (some (jumpTo op r x vm.pc ((t.goes P).getD 0)) :: e.emit P (vm.pc + 1) nx) := by
        simpa only [A.emit, ht, ite_true] using H
      have el : vm.pc + 1 + e.len nx = vm.pc + A.len (.jcc op r x t e) nx := by simp only [A.len, ht, ite_true]; omega
      obtain ⟨d1, d2⟩ := direct t ht labt badt
      refine goal (Nat.le_refl _) op _ d1 H'.head fun w sw pw => ?_
      by_cases c : evalJcc64 op (R r) (x.val R) = true
      · simp only [c, ite_true] at pw ⊢; exact (d2 w sw pw).mono (Nat.le_refl _) mt
      · simp only [c, ite_false] at pw ⊢
        exact (e.emit_good L hA (M - 1) P D C _ nx (by omega) oke fe H'.tail (aroundNear e _ el labe bade) w R m sw pw).mono (Nat.le_refl _) me
    · by_cases he : (e.short && (JmpCond.neg op).isSome) = true
      · have he' : e.short = true := by simp only [Bool.and_eq_true] at he; exact he.1
        obtain ⟨op', eo⟩ := Option.isSome_iff_exists.mp (by simp only [Bool.and_eq_true] at he; exact he.2 : (JmpCond.neg op).isSome = true)
        have H' : At prog vm.pc (some (jumpTo op' r x vm.pc ((e.goes P).getD 0)) :: t.emit P (vm.pc + 1) nx) := by
          have := H; simp only [A.emit, ht, he, ite_true] at this
          rw [eo] at this; exact this
        have el : vm.pc + 1 + t.len nx = vm.pc + A.len (.jcc op r x t e) nx := by simp only [A.len, ht, he, ite_true]; simp; omega
        obtain ⟨d1, d2⟩ := direct e he' labe bade
        refine goal (Nat.le_refl _) op' _ d1 H'.head fun w sw pw => ?_
        rw [JmpCond.neg_eval eo] at pw
        by_cases c : evalJcc64 op (R r) (x.val R) = true
        · simp only [c, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at pw ⊢
          exact (t.emit_good L hA (M - 1) P D C _ nx (by omega) okt ft H'.tail (aroundNear t _ el labt badt) w R m sw pw).mono (Nat.le_refl _) mt
        · simp only [Bool.not_eq_true] at c
          simp only [c, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at pw ⊢; exact (d2 w sw pw).mono (Nat.le_refl _) me
      · have H' : At prog vm.pc (some (jumpTo op r x vm.pc (vm.pc + 1 + e.len none)) :: (e.emit P (vm.pc + 1) none ++ t.emit P (vm.pc + 1 + e.len none) nx)) := by
          have := H; simp only [A.emit, ht, he] at this; simpa using this
        have el : vm.pc + 1 + e.len none + t.len nx = vm.pc + A.len (.jcc op r x t e) nx := by simp only [A.len, ht, he]; simp; omega
        have H2 := H'.tail.right
        rw [A.emit_length] at H2
        refine goal (Nat.le_refl _) op _ (by omega) H'.head fun w sw pw => ?_
        by_cases c : evalJcc64 op (R r) (x.val R) = true
        · simp only [c, ite_true] at pw ⊢
          exact (t.emit_good L hA (M - 1) P D C _ nx (by omega) okt ft H2 (aroundNear t _ el labt badt) w R m sw pw).mono (Nat.le_refl _) mt
        · simp only [c, ite_false] at pw ⊢
          refine (e.emit_good L hA (M - 1) P D C _ none (by omega) oke fe H'.tail.left ⟨by omega, fun j hj => ?_, fun c hc => W.bad c (bade c hc)⟩
            w R m sw pw).mono (Nat.le_refl _) me
          obtain ⟨p, d, Mj, a1, a2, a3, a4, _, a6⟩ := W.lab j (labe j hj)
          exact ⟨p, d, Mj, a1, a2, a3, by omega, fun y => (nomatch y), a6⟩
  | .jmp j, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j (by simp [A.jumps])
    have wf := W.fits
    simp only [A.cost, A.run, List.getD_eq_getElem?_getD, a3, Option.getD_some]
    simp only [List.getD_eq_getElem?_getD] at a6
    by_cases n : nx = some j
    · obtain ⟨b1, b2⟩ := a5 n
      simp only [A.len, n, ite_true, Nat.add_zero] at b1
      exact (a6 vm R m s (by rw [pe, b1])).mono b2 (by omega)
    · have H' : At prog pc [some (.ja (.ofInt ((p : Int) - (pc + 1 : Nat))))] := by
        have := H; simpa only [A.emit, n, ite_false, a1, Option.getD_some] using this
      subst pe
      have := ja_good (M := Mj) (B := C[j]?.getD 0) (r := d R m) L s H'.head (by omega) (by omega) fun w sw pw => a6 w R m sw pw
      exact this.mono a4 (by omega)
  | .join b k, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    simp only [A.ok, Bool.and_eq_true] at ok
    have fb : q → b.free = true := fun y => by have := fr y; simp only [A.free, Bool.and_eq_true] at this; exact this.1
    have fk : q → k.free = true := fun y => by have := fr y; simp only [A.free, Bool.and_eq_true] at this; exact this.2
    have wf := W.fits
    simp only [A.cost, A.run]
    by_cases u : k.jumps 0 = true
    · simp only [A.emit, u, ite_true] at H
      simp only [A.len, u, ite_true] at wf
      have H2 := H.right
      rw [A.emit_length] at H2
      refine k.emit_good L hA M _ _ _ pc (some 0) hN ok.2 fk H.left ⟨by omega, fun j hj => ?_, fun c hc => W.bad c (by simp [A.codes, hc])⟩ vm R m s pe
      cases j with
      | zero =>
        refine ⟨pc + k.len (some 0), b.run S N D, M, rfl, by omega, rfl, by omega, fun _ => ⟨rfl, Nat.le_refl _⟩, fun w R m sw pw => ?_⟩
        refine b.emit_good L hA M P D C _ nx hN ok.1 fb H2 ⟨by omega, fun j hj => ?_, fun c hc => W.bad c (by simp [A.codes, hc])⟩ w R m sw pw
        obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j (by simp [A.jumps, u, hj])
        exact ⟨p, d, Mj, a1, a2, a3, a4, fun y => ⟨by rw [(a5 y).1]; simp only [A.len, u, ite_true]; omega, (a5 y).2⟩, a6⟩
      | succ j =>
        obtain ⟨p, d, Mj, a1, a2, a3, a4, _, a6⟩ := W.lab j (by simp [A.jumps, hj])
        exact ⟨p, d, Mj, by simpa using a1, a2, by simpa using a3, a4, fun y => by simp at y, by simpa using a6⟩
    · simp only [A.emit, u] at H
      simp only [A.len, u] at wf
      refine k.emit_good L hA M { P with lab := 0 :: P.lab } _ _ pc (nx.map (· + 1)) hN ok.2 fk (by simpa using H)
        ⟨by simpa using wf, fun j hj => ?_, fun c hc => W.bad c (by simp [A.codes, hc])⟩ vm R m s pe
      cases j with
      | zero => exact absurd hj u
      | succ j =>
        obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j (by simp [A.jumps, hj])
        refine ⟨p, d, Mj, by simpa using a1, a2, by simpa using a3, a4, fun y => ?_, by simpa using a6⟩
        have y' : nx = some j := by cases nx <;> simp_all
        exact ⟨by rw [(a5 y').1]; simp [A.len, u], (a5 y').2⟩
  | .loop b, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    have all : ∀ i, i ≤ N → ∀ vm R m, Same vm R m → vm.pc = pc →
        Good prog h q (min i M) (costs (fun c => b.cost N (c :: C)) i) vm (rounds (fun x => b.run S N (x :: D)) i R m) := by
      intro i
      induction i with
      | zero => intro _ vm R m _ _ k hk; exact ⟨vm, by rw [show k = 0 by omega]; rfl⟩
      | succ i ih =>
        intro hi vm R m s pe
        refine b.emit_good L hA (min (i + 1) M) _ _ _ pc (nx.map (· + 1)) (by omega) ok fr H ⟨W.fits, fun j hj => ?_, W.bad⟩ vm R m s pe
        cases j with
        | zero =>
          have wf := W.fits
          exact ⟨pc, _, min i M, rfl, by omega, rfl, by omega, fun y => by cases nx <;> simp at y, fun w R m sw pw => ih (by omega) w R m sw pw⟩
        | succ j =>
          obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j hj
          refine ⟨p, d, Mj, by simpa using a1, a2, by simpa using a3, by omega, fun y => ?_, by simpa using a6⟩
          have y' : nx = some j := by cases nx <;> simp_all
          exact ⟨(a5 y').1, by have := (a5 y').2; omega⟩
    have := all N (Nat.le_refl _) vm R m s pe
    rwa [Nat.min_eq_right hN] at this
  | .fail c, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    obtain ⟨b1, b2⟩ := W.bad c (by simp [A.codes])
    have wf := W.fits
    subst pe
    have := ja_good (M := M) (B := 2) (r := .fail) L s H.head (by omega) (by omega) fun w sw pw => b2 0 M w R m sw pw
    exact this.mono (by omega) (Nat.le_refl _)
  | .exit, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    subst pe
    exact exit_good (B := 0) L s H.head
  | .sys f n k, M, P, D, C, pc, nx, hN, ok, fr, H, W, vm, R, m, s, pe => by
    simp only [A.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have nq : ¬ q := fun y => by have := fr y; simp [A.free] at this
    have wf := W.fits
    simp only [A.len] at wf
    subst pe
    have := sys_good (M := M - 1) (B := k.cost N C) (k := k.run S N D) L hA nq ok.1 s H.head fun w R m sw pw => by
      refine k.emit_good L hA (M - 1) P D C _ nx (by omega) ok.2 (fun y => absurd y nq) H.tail ⟨by omega, fun j hj => ?_, W.bad⟩ w R m sw pw
      obtain ⟨p, d, Mj, a1, a2, a3, a4, a5, a6⟩ := W.lab j hj
      exact ⟨p, d, Mj, a1, a2, a3, by omega, fun y => ⟨by rw [(a5 y).1]; simp only [A.len]; omega, by have := (a5 y).2; omega⟩, a6⟩
    simp only [A.cost, A.run]
    exact this.mono (by omega) (by omega)

/-- **The whole program.** From its start the machine goes on as the tree says, within its cost. -/
theorem A.text_good {a : A} {l : List (Option Insn)} (e : a.text = some l) (L : Loaded prog l) (hA : Answers h S)
    (fr : q → a.free = true) {vm : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m) (pc : vm.pc = 0) :
    Good prog h q N (a.cost N []) vm (a.run S N [] R m) := by
  simp only [A.text] at e
  split at e
  · rename_i c
    simp only [Option.some.injEq] at e
    have all : At prog 0 l := fun i _ => by rw [L.insns, List.getElem?_toArray, Nat.zero_add]
    rw [← e] at all
    have tl := all.right
    rw [A.emit_length, Nat.zero_add] at tl
    -- the refusals
    have rs : ∀ (cs : List Nat) (n : Nat), At prog n (cs.flatMap fun c => [some (Insn.alu64Imm .mov 0 (badCode c)), some .exit]) →
        ∀ c ∈ cs, At prog (n + 2 * cs.idxOf c) [some (Insn.alu64Imm .mov 0 (badCode c)), some .exit] := by
      intro cs
      induction cs with
      | nil => intro _ _ c hc; simp at hc
      | cons d cs ih =>
        intro n H c hc
        simp only [List.flatMap_cons] at H
        by_cases x : d = c
        · subst x; simpa using H.left
        · have hc' : c ∈ cs := by simpa [Ne.symm x] using hc
          have := ih (n + 2) (by simpa using H.right) c hc'
          rw [show (d :: cs).idxOf c = cs.idxOf c + 1 by simp [List.idxOf_cons, x]]
          rw [show n + 2 * (cs.idxOf c + 1) = n + 2 + 2 * cs.idxOf c by omega]; exact this
    refine a.emit_good L hA N _ [] [] 0 none (Nat.le_refl _) c.1 fr all.left ⟨by omega, fun j hj => ?_, fun d hd => ?_⟩ vm R m s pc
    · exact absurd (A.shut_jumps a 0 c.2.1 j hj) (by omega)
    · have mem : d ∈ a.codes.eraseDups := by simpa using hd
      have lt := List.idxOf_lt_length_of_mem mem
      have A2 := rs _ _ tl d mem
      refine ⟨by simp only; omega, fun B M w R' m' sw pw => ?_⟩
      have st := stepsR_good (h := h) (q := q) (M := M) (B := B + 1) (r := .fail) L [Insn.alu64Imm .mov 0 (badCode d)] rfl sw
        (by rw [pw]; exact A2.left (a := [_]) (b := [_])) (by
          simp only [stepsR, stepR, evalAlu64, Option.map_some, Option.bind_some]
          intro w' s' p'
          have x := exit_good (q := q) (M := M) (B := B) (h := h) L s' (by rw [p', pw]; exact (A2.right (a := [_]) (b := [_])).head)
          have nz : ¬ sext32To64 (badCode d) = 0 := by
            have := List.all_eq_true.mp c.2.2.1 d mem
            simpa using this
          simpa [nz] using x)
      exact st.mono (Nat.le_refl _) (by simp; omega)
  · cases e

end

end SolanaLift.Surface
