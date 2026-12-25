-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.AllocSound

/-!
# The allocated term means what the term means
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

/-- The variables of `l` are where `φ` says. -/
def Placed (φ : Alloc) (s : Bool) (l : List Var) (e : Env) (R : Regs) (m : GuestMem) : Prop :=
  ∀ x ∈ l, match φ x with
    | .reg r => R r = e x
    | .slot k => s = true ∧ k < 64 ∧ slotVal m k = e x

/-- The machine is where the program is with `e` and `n`, when only `l` is read from here on. -/
structure Like (φ : Alloc) (s : Bool) (l : List Var) (e : Env) (n : GuestMem) (R : Regs) (m : GuestMem) : Prop where
  placed : Placed φ s l e R m
  frame : s = true → R rFp = frame
  zero : e vZ = 0
  input : s = true → e vIn = 0x400000000
  mem : MemRel s m n

theorem Like.less {φ : Alloc} {s : Bool} {l l' : List Var} {e : Env} {n : GuestMem} {R : Regs} {m : GuestMem} (h : Like φ s l e n R m)
    (k : ∀ x ∈ l', x ∈ l) : Like φ s l' e n R m := ⟨fun x hx => h.placed x (k x hx), h.frame, h.zero, h.input, h.mem⟩

/-- The machine's result is the program's; of a memory with variables in the stack, all but the stack. -/
def ResRel (s : Bool) : Res → Res → Prop
  | a, .ok n => ∃ m, a = .ok m ∧ MemRel s m n
  | a, .fail => a = .fail
  | a, .more => a = .more
  | _, .stuck => True

theorem mem_addVars {vs l : List Var} {x : Var} : x ∈ addVars l vs ↔ x ∈ l ∨ x ∈ vs := by
  unfold addVars
  induction vs generalizing l with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split
    · rename_i c
      rw [ih]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl (by simpa using c)
        · exact .inr h
    · rw [ih, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h

theorem held_true {φ : Alloc} {s : Bool} {l : List Var} {e : Env} {now : UInt64} {R : Regs} {m : GuestMem} (h : Placed φ s l e R m) :
    (held φ l).True e now s R m where
  reg r y hy := by
    simp only [held, List.mem_map, Prod.mk.injEq] at hy
    obtain ⟨x, hx, a, rfl⟩ := hy
    have := h x hx; rw [a] at this; exact this
  slot k y hy := by
    simp only [held, List.mem_map, Prod.mk.injEq] at hy
    obtain ⟨x, hx, a, rfl⟩ := hy
    have := h x hx; rw [a] at this; exact this

/-- What `has` checks: the variables are placed with the new value for `x`. -/
theorem has_placed {φ : Alloc} {s : Bool} {K : Held} {out : List Var} {x : Option Var} {y : Sym} {e e' : Env} {now : UInt64} {R : Regs} {m : GuestMem}
    (h : K.has φ out x y = true) (t : K.True e now s R m)
    (hx : ∀ z ∈ out, x = some z → ∀ v, y.holds e now v → v = e' z) (ho : ∀ z ∈ out, x ≠ some z → e' z = e z) : Placed φ s out e' R m := by
  intro z hz
  have := List.all_eq_true.mp h z hz
  by_cases c : x = some z
  · rw [ite_eq_left c] at this
    have k := List.contains_iff_mem.mp this
    split
    · rename_i r e1; rw [e1] at k; exact hx z hz c _ (t.reg _ _ k)
    · rename_i j e1; rw [e1] at k
      obtain ⟨a, b, d⟩ := t.slot _ _ k
      exact ⟨a, b, hx z hz c _ d⟩
  · rw [ite_eq_right c] at this
    have k := List.contains_iff_mem.mp this
    rw [ho z hz c]
    split
    · rename_i r e1; rw [e1] at k; exact t.reg _ _ k
    · rename_i j e1; rw [e1] at k; exact t.slot _ _ k

theorem A.pre_run (S : Runtime) (N : Nat) (is : List Insn) (k : A) (D : List DenA) (R : Regs) (m : GuestMem) :
    (A.pre is k).run S N D R m = match stepsR is R m with | some (R', m') => k.run S N D R' m' | none => .fail := by
  unfold A.pre
  split
  · rfl
  · rename_i js k
    simp only [A.run, stepsR_append]
    cases stepsR is R m with
    | none => rfl
    | some p => rfl
  · rfl

theorem idle_some {S : Runtime} {i : Ins} (h : i.idle = true) (e : Env) (n : GuestMem) : ∃ v, i.res S e n = some (v, n) := by
  cases i <;> simp only [Ins.idle, Bool.false_eq_true] at h
  · exact ⟨_, rfl⟩
  · rename_i x op a b
    cases op <;> first
      | exact ⟨_, rfl⟩
      | (cases b with
          | v y => simp at h
          | k c =>
            have c0 : ¬ c = 0 := by simpa using h
            exact ⟨_, by simp only [Ins.res, Op.eval, show (Opd.k c).val e = c from rfl, c0, ite_false, Option.map_some]; rfl⟩)

theorem dest_ne {o : Option Var} {e : Env} {z : Var} (v : UInt64) (h : o ≠ some z) :
    (match o with | some x => e.set x v | none => e) z = e z := by
  cases o with
  | none => rfl
  | some y => exact Env.set_ne _ _ (by intro d; exact h (by rw [d]))

/-- One instruction and the code that was checked for it. -/
theorem checks_ok {S : Runtime} {φ : Alloc} {s : Bool} {i : Ins} {ms : List Insn} {out : List Var} (h : i.checks φ s out ms = true) {e : Env}
    {n : GuestMem} {R : Regs} {m : GuestMem} (L : Like φ s (i.live out) e n R m) :
    (∃ R' m' e' n', stepsR ms R m = some (R', m') ∧ i.step S e n = some (e', n') ∧ Like φ s out e' n' R' m') ∨
      (stepsR ms R m = none ∧ i.step S e n = none) := by
  simp only [Ins.checks, Bool.and_eq_true] at h
  obtain ⟨⟨pl, hd⟩, h⟩ := h
  rw [Ins.step_res S e n i (.inl pl)]
  generalize hnow : ((i.res S e n).map (·.1)).getD 0 = now
  have hn : ∀ v n', i.res S e n = some (v, n') → now = v := fun v n' r => by rw [← hnow, r]; rfl
  split at h
  · cases h
  · rename_i K did ht
    have G0 : Going S s i e n now (held φ (i.live out)) false R m := ⟨held_true L.placed, L.frame, L.mem⟩
    rcases tracks_ok hn L.input ms G0 ht with ⟨R', m', e1, G⟩ | ⟨e1, e2, _⟩
    · refine .inl ?_
      -- the result, its memory, and that what is read later is in its place
      have fin : ∀ v n', i.res S e n = some (v, n') → MemRel s m' n' →
          Placed φ s out (match i.dest with | some x => e.set x v | none => e) R' m' →
          ∃ R1 m1 e' n1, stepsR ms R m = some (R1, m1) ∧ (i.res S e n).map (fun p => ((match i.dest with | some x => e.set x p.1 | none => e), p.2)) = some (e', n1) ∧
            Like φ s out e' n1 R1 m1 := by
        intro v n' r M P
        refine ⟨R', m', _, n', e1, by rw [r]; rfl, P, G.frame, ?_, fun x => ?_, M⟩
        · cases hx : i.dest with
          | none => exact L.zero
          | some x =>
            rw [hx] at hd
            have : 3 ≤ x := by simpa using hd
            simp only; rw [Env.set_ne _ _ (by intro c; subst c; exact absurd this (by decide))]; exact L.zero
        · cases hx : i.dest with
          | none => exact L.input x
          | some y =>
            rw [hx] at hd
            have : 3 ≤ y := by simpa using hd
            simp only; rw [Env.set_ne _ _ (by intro c; subst c; exact absurd this (by decide))]; exact L.input x
      split at h
      · -- a copy
        rename_i x a
        have r : Ins.res S e n (.mov x a) = some (a.val e, n) := rfl
        have M : MemRel s m' n := by
          have M := G.mem
          cases did with
          | false => exact M
          | true => obtain ⟨n', r', M⟩ := M; rw [r] at r'; cases r'; exact M
        refine fin _ _ r M (has_placed h G.facts (fun z _ c v hv => ?_) fun z _ c => ?_)
        · cases c; simp only [Sym.holds] at hv; simp only [Ins.dest, Env.set_self]; exact hv
        · simp only [Ins.dest]; exact Env.set_ne _ _ (by intro d; exact c (by rw [d]))
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        have M := G.mem
        cases did with
        | true =>
          obtain ⟨n', r, M⟩ := M
          refine fin _ _ r M (has_placed h2 G.facts (fun z _ c v hv => ?_) fun z _ c => ?_)
          · rw [c]; simp only [Sym.holds] at hv; simp only [Env.set_self]; exact hv
          · exact dest_ne _ c
        | false =>
          simp only [Bool.false_eq_true, false_or] at h1
          obtain ⟨v, r⟩ := idle_some (S := S) h1.1 e n
          refine fin _ _ r M (has_placed h2 G.facts (fun z hz c _ _ => ?_) fun z _ c => ?_)
          · rw [c] at h1
            have := h1.2
            simp only [Option.all_some, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
            exact absurd hz this
          · exact dest_ne _ c
    · exact .inr ⟨e1, by rw [e2]; rfl⟩

theorem argsHeld_ok {e : Env} {now : UInt64} {s : Bool} {K : Held} {R : Regs} {m : GuestMem} (t : K.True e now s R m) :
    ∀ (as : List Opd) (r : Nat), argsHeld K r as = true → (List.range as.length).map (fun i => R (.ofNat (i + r))) = as.map (Opd.val e)
  | [], _, _ => rfl
  | a :: as, r, h => by
    simp only [argsHeld, Bool.and_eq_true] at h
    have := t.reg _ _ (List.contains_iff_mem.mp h.1)
    simp only [Sym.holds] at this
    have k := argsHeld_ok t as (r + 1) h.2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, Nat.zero_add, this, ← k]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [show i.succ + r = i + (r + 1) by omega]

/-- The labels of the two terms go on alike. -/
def Labels (φ : Alloc) (s : Bool) (L : List (List Var)) (D : List Den) (DA : List DenA) : Prop :=
  ∀ j l, L[j]? = some l → ∀ e n R m, Like φ s l e n R m → ResRel s ((DA.getD j fun _ _ => .fail) R m) ((D.getD j fun _ _ => .fail) e n)

theorem Labels.cons {φ : Alloc} {s : Bool} {L : List (List Var)} {D : List Den} {DA : List DenA} {l : List Var} {d : Den} {da : DenA}
    (h : Labels φ s L D DA) (k : ∀ e n R m, Like φ s l e n R m → ResRel s (da R m) (d e n)) : Labels φ s (l :: L) (d :: D) (da :: DA) := by
  intro j l' hj e n R m hl
  cases j with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact k e n R m hl
  | succ j => exact h j l' (by simpa using hj) e n R m hl

/-- **The allocation keeps the meaning.** -/
theorem T.alloc_run {S : Runtime} (hS : Keeps S) (N : Nat) {φ : Alloc} {s : Bool} : ∀ (t : T) (L : List (List Var)) (a : A) (l : List Var),
    t.alloc φ s L = some (a, l) → ∀ D DA, Labels φ s L D DA → ∀ e n R m, Like φ s l e n R m → ResRel s (a.run S N DA R m) (t.run S N D e n)
  | .ins i k, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k', out⟩, hk, h⟩ := h
    have ih := k.alloc_run hS N L k' out hk D DA G
    split at h
    · -- a function of the runtime
      rename_i x f as
      split at h
      · rename_i c
        obtain ⟨rfl, len5, x3⟩ := c
        simp only at h
        split at h
        · rename_i K hK
          split at h
          · rename_i ha
            split at h
            · rename_i K' did' hp
              split at h
              · rename_i hh
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                generalize hnow : ((Ins.res S e n (.sys x f as)).map (·.1)).getD 0 = now
                have hn : ∀ v n', Ins.res S e n (.sys x f as) = some (v, n') → now = v := fun v n' r => by rw [← hnow, r]; rfl
                have G0 : Going S false (.sys x f as) e n now (held φ (Ins.live out (.sys x f as))) false R m := ⟨held_true W.placed, W.frame, W.mem⟩
                rw [A.pre_run]
                simp only [T.run]
                rcases tracks_ok hn W.input _ G0 hK with ⟨R1, m1, e1, G1⟩ | ⟨e1, e2, _⟩
                · rw [e1]
                  have M := G1.mem
                  obtain ⟨Fm, Fn, rfl⟩ : Flat m1 ∧ Flat n ∧ m1 = n := M
                  have args : argRegs R1 as.length = as.map (Opd.val e) := argsHeld_ok G1.facts as 1 ha
                  simp only [A.run, args, Ins.step]
                  cases r : S f (as.map (Opd.val e)) m1 with
                  | none => rfl
                  | some p =>
                    obtain ⟨v, n'⟩ := p
                    have r' : Ins.res S e m1 (.sys x f as) = some (v, n') := r
                    have := hn _ _ r'; subst this
                    have F' := hS _ _ _ _ _ Fm r
                    have G2 : Going S false (.sys x f as) e m1 now ((.reg 0, .new) :: K.filter fun p => match p.1 with | .reg r => r != 0 | _ => false)
                        true (R1.set 0 now) n' := by
                      refine ⟨⟨fun r y hy => ?_, fun k y hy => ?_⟩, fun x => (by cases x), n', r', F', F', rfl⟩
                      · simp only [List.mem_cons, Prod.mk.injEq, Loc.reg.injEq, List.mem_filter, bne_iff_ne, ne_eq] at hy
                        rcases hy with ⟨rfl, rfl⟩ | ⟨hy, nz⟩
                        · simp [Sym.holds]
                        · rw [Regs.set_ne _ _ nz]; exact G1.facts.reg r y hy
                      · simp at hy
                    simp only [Option.map_some, A.pre_run]
                    rcases tracks_ok hn W.input _ G2 hp with ⟨R3, m3, e3, G3⟩ | ⟨_, _, z⟩
                    · rw [e3]
                      have M3 : MemRel false m3 n' := by
                        have M := G3.mem
                        cases did' with
                        | true => obtain ⟨n2, r2, M⟩ := M; rw [r'] at r2; cases r2; exact M
                        | false =>
                          -- the flag stays up
                          exact absurd hp (by
                            have up : ∀ (ms : List Insn) K K', Ins.tracks (.sys x f as) false ms K true ≠ some (K', false) := by
                              intro ms
                              induction ms with
                              | nil => intro K K' h; simp [Ins.tracks] at h
                              | cons ins ms ih =>
                                intro K K' h
                                simp only [Ins.tracks, Option.bind_eq_some_iff] at h
                                obtain ⟨⟨K1, d1⟩, h1, h2⟩ := h
                                have : d1 = true := by
                                  unfold Ins.track at h1
                                  repeat' split at h1
                                  all_goals first
                                    | (simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact h1.2.symm)
                                    | cases h1
                                subst this
                                exact ih K1 K' h2
                            exact up _ _ _)
                      refine ih _ _ _ _ ⟨has_placed hh G3.facts (fun z _ c v hv => ?_) (fun z _ c => ?_), fun x => (by cases x), ?_, fun x => (by cases x), M3⟩
                      · cases c; simp only [Sym.holds] at hv; rw [Env.set_self]; exact hv
                      · exact Env.set_ne _ _ (by intro d; exact c (by rw [d]))
                      · rw [Env.set_ne _ _ (by intro c; subst c; exact absurd x3 (by decide))]; exact W.zero
                    · cases z
                · have : S f (as.map (Opd.val e)) n = none := e2
                  rw [e1]; simp only [Ins.step, this, Option.map_none]; rfl
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · -- the machine's own
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ms, _, h⟩ := h
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [A.pre_run]
        simp only [T.run]
        rcases checks_ok (S := S) hc W with ⟨R', m', e', n', e1, e2, W'⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact ih _ _ _ _ W'
        · rw [e1, e2]; rfl
      · cases h
  | .ite c t f, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t', lt⟩, ht, ⟨f', lf⟩, hf, ⟨ms, r, q⟩, _, h⟩ := h
    simp only at h
    split at h
    · rename_i K did hK
      split at h
      · rename_i hc
        obtain ⟨_, ca, cb, hh⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hn : ∀ v n', Ins.res S e n (.mov 3 (.k 0)) = some (v, n') → (0 : UInt64) = v := fun v n' r => by cases r; rfl
        have G0 : Going S s (.mov 3 (.k 0)) e n 0 (held φ (addVars (addVars lt lf) c.uses)) false R m := ⟨held_true W.placed, W.frame, W.mem⟩
        rw [A.pre_run]
        rcases tracks_ok hn W.input _ G0 hK with ⟨R1, m1, e1, G1⟩ | ⟨_, e2, _⟩
        · rw [e1]
          have M : MemRel s m1 n := by
            have M := G1.mem
            cases did with
            | false => exact M
            | true => obtain ⟨n', r', M⟩ := M; cases r'; exact M
          have ra : R1 r = c.a.val e := G1.facts.reg _ _ (List.contains_iff_mem.mp ca)
          have rb : q.val R1 = c.b.val e := by
            cases q with
            | reg q =>
              simp only [Src.held, Bool.and_eq_true] at cb
              exact G1.facts.reg _ _ (List.contains_iff_mem.mp cb.2)
            | imm i => simp only [Src.held, decide_eq_true_eq] at cb; rw [cb]; rfl
          have W1 : Like φ s (addVars lt lf) e n R1 m1 :=
            ⟨has_placed hh G1.facts (fun _ _ c => by cases c) (fun _ _ _ => rfl), G1.frame, W.zero, W.input, M⟩
          simp only [A.run, T.run, Cond.val, ra, rb]
          by_cases y : evalJcc64 c.op (c.a.val e) (c.b.val e) = true
          · simp only [y, ite_true]
            exact t.alloc_run hS N L t' lt ht D DA G _ _ _ _ (W1.less fun x hx => mem_addVars.mpr (.inl hx))
          · simp only [y]
            exact f.alloc_run hS N L f' lf hf D DA G _ _ _ _ (W1.less fun x hx => mem_addVars.mpr (.inr hx))
        · cases e2
      · cases h
    · cases h
  | .jmp j, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨l', hl, rfl, rfl⟩ := h
    exact G j l' hl e n R m W
  | .join b k, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨b', lb⟩, hb, ⟨k', lk⟩, hk, rfl, rfl⟩ := h
    exact k.alloc_run hS N _ k' lk hk _ _ (G.cons fun e n R m W => b.alloc_run hS N L b' lb hb D DA G e n R m W) e n R m W
  | .loop b, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b', lb⟩, hb, h⟩ := h
    split at h
    · rename_i sub
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have sub' : ∀ x ∈ lb, x ∈ b.live (b.live (b.live ([] :: L) :: L) :: L) := fun x hx => by simpa using List.all_eq_true.mp sub x hx
      have all : ∀ i e n R m, Like φ s (b.live (b.live (b.live ([] :: L) :: L) :: L)) e n R m →
          ResRel s (rounds (fun x => b'.run S N (x :: DA)) i R m) (rounds (fun x => b.run S N (x :: D)) i e n) := by
        intro i
        induction i with
        | zero => intro e n R m _; exact rfl
        | succ i ih => intro e n R m W; exact b.alloc_run hS N _ b' lb hb _ _ (G.cons ih) e n R m (W.less sub')
      exact all N e n R m W
    · cases h
  | .acc z, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc] at h
    split at h
    · split at h
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := W.placed vZ (by simp)
        rw [hz] at this
        have r0 : R 0 = 0 := by rw [show R 0 = e vZ from this]; exact W.zero
        simp only [A.run, r0, ite_true]; exact ⟨m, rfl, W.mem⟩
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, rfl, W.mem⟩
  | .fail c, L, a, l, h, D, DA, G, e, n, R, m, W => by
    simp only [T.alloc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact rfl
  | .sure c k, L, a, l, h, D, DA, G, e, n, R, m, W => by simp [T.alloc] at h

/-- The whole program, from where the runtime starts it. -/
theorem T.compile_run {S : Runtime} (hS : Keeps S) (N : Nat) {φ : Alloc} {s : Bool} {t : T} {a : A} (h : t.compile φ s = some a) {e : Env}
    {m : GuestMem} {R : Regs} (F : Flat m) (big : 4096 ≤ m.stack.data.size) (h1 : R 1 = e vIn) (h0 : R 0 = 0) (h0' : e vZ = 0)
    (hf : R rFp = e vFp) (hf' : e vFp = frame) (hin : e vIn = 0x400000000) :
    ResRel s (a.run S N [] R m) (t.run S N [] e m) := by
  simp only [T.compile, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a', l⟩, ha, h⟩ := h
  split at h
  · rename_i c
    simp only [Option.some.injEq] at h; subst h
    refine t.alloc_run hS N [] a' l ha [] [] (fun j l hj => by simp at hj) e m R m ⟨fun x hx => ?_, fun _ => hf.trans hf', h0', fun _ => hin, F, F, ?_⟩
    · have := List.all_eq_true.mp c x hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with (⟨rfl, p⟩ | ⟨rfl, p⟩) | ⟨rfl, p⟩
      · rw [p]; exact h1
      · rw [p]; exact h0.trans h0'.symm
      · rw [p]; exact hf
    · split
      · exact ⟨⟨rfl, rfl, rfl⟩, big⟩
      · rfl
  · cases h

end SolanaLift.Surface
