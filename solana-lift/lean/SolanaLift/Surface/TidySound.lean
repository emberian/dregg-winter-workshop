-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.LayoutSound
import SolanaLift.Surface.SinkSound

/-!
# Leaving out loads of what a register holds changes nothing
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

theorem off_toNat (o : Int16) : ((off o).toNat : Int) = if 0 ≤ o.toInt then o.toInt else 2 ^ 64 + o.toInt := by
  have h1 := o.toInt_lt; have h2 := o.le_toInt
  have : (off o).toNat = (o.toInt % 2 ^ 64).toNat := by
    show (Int64.toUInt64 (Int64.ofInt o.toInt)).toNat = _
    rw [← UInt64.toNat_toBitVec]
    show (BitVec.ofInt 64 o.toInt).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  rw [this]
  split <;> omega

theorem stepR_flat {i : Insn} {R R' : Regs} {m m' : GuestMem} (F : Flat m) (h : stepR i R m = some (R', m')) : Flat m' := by
  cases i <;> simp only [stepR, Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq, Option.some.injEq] at h
  all_goals first
    | (obtain ⟨v, e, _, rfl⟩ := h; first | exact F | exact store_flat F e)
    | (obtain ⟨_, rfl⟩ := h; exact F)

theorem stepsR_flat : ∀ (is : List Insn) {R R' : Regs} {m m' : GuestMem}, Flat m → stepsR is R m = some (R', m') → Flat m'
  | [], _, _, _, _, F, h => by simp only [stepsR, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ F
  | i :: is, R, _, m, _, F, h => by
    simp only [stepsR, Option.bind_eq_some_iff] at h
    obtain ⟨⟨R1, m1⟩, e, h⟩ := h
    exact stepsR_flat is (stepR_flat F e) h

/-- The registers hold the words of the stack that `H` says. -/
def Copies (H : List (Reg × Int16)) (R : Regs) (m : GuestMem) : Prop := ∀ p ∈ H, m.load .b8 (R rFp + off p.2) = some (R p.1)

theorem writes_step {i : Insn} {d : Reg} (h : writes i = some d) {R R' : Regs} {m m' : GuestMem} (e : stepR i R m = some (R', m')) :
    m' = m ∧ ∀ r, r ≠ d → R' r = R r := by
  cases i <;> simp only [writes, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [stepR, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq] at e
  all_goals first
    | (obtain ⟨_, _, h1, h2⟩ := e; subst h1; subst h2; exact ⟨rfl, fun r hr => Regs.set_ne _ _ hr⟩)
    | (obtain ⟨h1, h2⟩ := e; subst h1; subst h2; exact ⟨rfl, fun r hr => Regs.set_ne _ _ hr⟩)
    | cases e

theorem isLd_eq {i : Insn} {p : Reg × Int16} (h : isLd i = some p) : i = .ldx .b8 p.1 rFp p.2 ∧ p.1 ≠ rFp := by
  unfold isLd at h
  split at h
  · split at h
    · rename_i c; simp only [Option.some.injEq] at h; subst h; obtain ⟨rfl, c⟩ := c; exact ⟨rfl, c⟩
    · cases h
  · cases h

theorem isSt_eq {i : Insn} {p : Reg × Int16} (h : isSt i = some p) : i = .stx .b8 rFp p.1 p.2 := by
  unfold isSt at h
  split at h
  · split at h
    · rename_i c; simp only [Option.some.injEq] at h; subst h; subst c; rfl
    · cases h
  · cases h

theorem tidyOps_ok : ∀ (is : List Insn) (H : List (Reg × Int16)) (R : Regs) (m : GuestMem), Flat m → Copies H R m →
    stepsR (tidyOps is H).1 R m = stepsR is R m ∧
      ∀ R' m', stepsR is R m = some (R', m') → Copies (tidyOps is H).2 R' m'
  | [], H, R, m, _, C => ⟨rfl, fun R' m' h => by
      simp only [stepsR, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact C⟩
  | i :: is, H, R, m, F, C => by
    -- the instruction stays, and `H'` holds after it
    have stays : ∀ H', (∀ R1 m1, stepR i R m = some (R1, m1) → Copies H' R1 m1) →
        stepsR (i :: (tidyOps is H').1) R m = stepsR (i :: is) R m ∧
          ∀ R' m', stepsR (i :: is) R m = some (R', m') → Copies (tidyOps is H').2 R' m' := by
      intro H' k
      simp only [stepsR]
      cases e : stepR i R m with
      | none => exact ⟨rfl, fun _ _ h => by simp at h⟩
      | some p =>
        obtain ⟨R1, m1⟩ := p
        have := tidyOps_ok is H' R1 m1 (stepR_flat F e) (k _ _ e)
        simpa only [Option.bind_some] using this
    unfold tidyOps
    split
    · rename_i p hp
      obtain ⟨rfl, np⟩ := isLd_eq hp
      split
      · -- the register has the word
        rename_i c
        have hv := C p (by simpa using c)
        have e : stepR (.ldx .b8 p.1 rFp p.2) R m = some (R, m) := by
          simp only [stepR]; rw [hv]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
          funext q; simp only [Regs.set]; split
          · rename_i x; rw [x]
          · rfl
        have := tidyOps_ok is H R m F C
        simp only [stepsR, e, Option.bind_some]; exact this
      · refine stays _ fun R1 m1 e => ?_
        simp only [stepR, Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨v, ev, rfl, rfl⟩ := e
        have fp : (R.set p.1 v) rFp = R rFp := Regs.set_ne _ _ (Ne.symm np)
        intro q hq
        simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hq
        rw [fp]
        rcases hq with rfl | ⟨hq, nq⟩
        · rw [ev, Regs.set_self]
        · rw [C q hq, Regs.set_ne _ _ nq]
    · split
      · rename_i p hp
        obtain rfl := isSt_eq hp
        refine stays _ fun R1 m1 e => ?_
        simp only [stepR, Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨m2, ev, rfl, rfl⟩ := e
        intro q hq
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hq
        rcases hq with rfl | ⟨hq, sep⟩
        · exact load_stored F ev
        · rw [load_apart F ev ?_]
          · exact C q hq
          · have l := store_low F ev
            have o1 := off_toNat p.2; have o2 := off_toNat q.2
            have b1 := (p.2).toInt_lt; have b2 := (p.2).le_toInt; have b3 := (q.2).toInt_lt; have b4 := (q.2).le_toInt
            have := (R rFp).toNat_lt
            simp only [Apart, show len .b8 = 8 from rfl, UInt64.toNat_add] at *
            split at o1 <;> split at o2 <;> omega
      · split
        · rename_i d hd
          refine stays _ fun R1 m1 e => ?_
          obtain ⟨rfl, k⟩ := writes_step hd e
          split
          · intro q hq; simp at hq
          · rename_i nd
            intro q hq
            simp only [List.mem_filter, bne_iff_ne, ne_eq] at hq
            rw [k _ (Ne.symm nd), k _ hq.2]; exact C q hq.1
        · exact stays _ fun _ _ _ q hq => by simp at hq

/-- The two runs agree on the labels. -/
def Agree (D D' : List DenA) : Prop := ∀ j R m, Flat m → (D'.getD j fun _ _ => .fail) R m = (D.getD j fun _ _ => .fail) R m

theorem Agree.cons {D D' : List DenA} {d d' : DenA} (h : Agree D D') (k : ∀ R m, Flat m → d' R m = d R m) : Agree (d :: D) (d' :: D') := by
  intro j R m F
  cases j with
  | zero => simpa using k R m F
  | succ j => simpa using h j R m F

theorem A.tidy_run {S : Runtime} (hS : Keeps S) (N : Nat) : ∀ (a : A) (H : List (Reg × Int16)) (D D' : List DenA) (R : Regs) (m : GuestMem),
    Flat m → Agree D D' → Copies H R m → (a.tidy H).run S N D' R m = a.run S N D R m
  | .ops is k, H, D, D', R, m, F, G, C => by
    obtain ⟨e, c⟩ := tidyOps_ok is H R m F C
    have main : (match stepsR (tidyOps is H).1 R m with
        | some (R', m') => (k.tidy (tidyOps is H).2).run S N D' R' m'
        | none => .fail) = A.run S N (.ops is k) D R m := by
      rw [e]; simp only [A.run]
      cases x : stepsR is R m with
      | none => rfl
      | some p => exact k.tidy_run hS N _ D D' _ _ (stepsR_flat is F x) G (c _ _ x)
    simp only [A.tidy]
    split
    · rename_i z
      have z' : (tidyOps is H).1 = [] := by simpa using z
      rw [← main, z']; rfl
    · exact main
  | .jcc op r s t f, H, D, D', R, m, F, G, C => by
    simp only [A.tidy, A.run]
    rw [t.tidy_run hS N H D D' R m F G C, f.tidy_run hS N H D D' R m F G C]
  | .jmp j, H, D, D', R, m, F, G, C => G j R m F
  | .join b k, H, D, D', R, m, F, G, C => by
    simp only [A.tidy, A.run]
    exact k.tidy_run hS N H _ _ R m F (G.cons fun R m F => b.tidy_run hS N [] D D' R m F G (fun _ h => by simp at h)) C
  | .loop b, H, D, D', R, m, F, G, C => by
    simp only [A.tidy, A.run]
    have : ∀ n R m, Flat m → rounds (fun x => (b.tidy []).run S N (x :: D')) n R m = rounds (fun x => b.run S N (x :: D)) n R m := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih => intro R m F; exact b.tidy_run hS N [] _ _ R m F (G.cons ih) (fun _ h => by simp at h)
    exact this N R m F
  | .fail _, _, _, _, _, _, _, _, _ => rfl
  | .exit, _, _, _, _, _, _, _, _ => rfl
  | .sys f n k, H, D, D', R, m, F, G, C => by
    simp only [A.tidy, A.run]
    cases x : S f (argRegs R n) m with
    | none => rfl
    | some p => exact k.tidy_run hS N [] D D' _ _ (hS _ _ _ _ _ F x) G (fun _ h => by simp at h)

end SolanaLift.Surface
