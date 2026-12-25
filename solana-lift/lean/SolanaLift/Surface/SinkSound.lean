-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Sink
import SolanaLift.Surface.MemLaws

/-!
# Stores made later are the same stores

`T.sink_run`: what the term with its stores moved does to a memory is what the term does to the memory with the pending
stores made. `T.strip_run` and `T.zeros_run`: conditions known to hold, and the mark at `acc`, are no part of the meaning.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

/-- The runtime's functions leave the memory's regions where they are. -/
def Keeps (S : Runtime) : Prop := ∀ f l m v m', Flat m → S f l m = some (v, m') → Flat m'

theorem Ins.step_flat {S : Runtime} (hS : Keeps S) {i : Ins} {e e' : Env} {m m' : GuestMem} (F : Flat m) (h : i.step S e m = some (e', m')) : Flat m' := by
  cases i <;> simp only [Ins.step, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at h
  · exact h.2 ▸ F
  · obtain ⟨_, _, _, rfl⟩ := h; exact F
  · obtain ⟨_, _, _, rfl⟩ := h; exact F
  · obtain ⟨_, k, _, rfl⟩ := h; exact store_flat F k
  · split at h
    · cases h; exact F
    · cases h
  · split at h
    · cases h; exact F
    · cases h
  · split at h
    · cases h; exact F
    · cases h
  · obtain ⟨_, _, _, rfl⟩ := h; exact F
  · obtain ⟨⟨_, _⟩, k, _, rfl⟩ := h; exact hS _ _ _ _ _ F k

/-! ## Pending stores -/

/-- The stores, one after another. -/
def made (e : Env) : Pends → GuestMem → Option GuestMem
  | [], m => some m
  | p :: P, m => (m.store .b8 (addr e p.b p.o) (p.a.val e)).bind (made e P)

theorem made_flat {e : Env} : ∀ {P : Pends} {m m' : GuestMem}, Flat m → made e P m = some m' → Flat m'
  | [], _, _, F, h => by cases h; exact F
  | p :: P, m, m', F, h => by
    simp only [made, Option.bind_eq_some_iff] at h
    obtain ⟨m1, a, b⟩ := h
    exact made_flat (store_flat F a) b

theorem apart_addr {e : Env} {m m' : GuestMem} (F : Flat m) {p : Pend} {w : MemWidth} {b : Var} {o : Nat} (h : p.apart w b o = true) {v : UInt64}
    (s : m.store .b8 (addr e p.b p.o) v = some m') : Apart .b8 w (addr e p.b p.o) (addr e b o) := by
  simp only [Pend.apart, decide_eq_true_eq] at h
  obtain ⟨rfl, h1, h2, h3⟩ := h
  exact apart_of h1 h2 h3 (store_low F s)

theorem apart_symm {w w' : MemWidth} {a a' : UInt64} (h : Apart w w' a a') : Apart w' w a' a := h.symm

/-- A store apart from pending ones can be made before or after them. -/
theorem made_comm {e : Env} {p : Pend} : ∀ {Q : Pends} {m : GuestMem}, Flat m → (∀ q ∈ Q, p.apart .b8 q.b q.o = true) →
    (made e Q m).bind (fun m => m.store .b8 (addr e p.b p.o) (p.a.val e)) = (m.store .b8 (addr e p.b p.o) (p.a.val e)).bind (made e Q)
  | [], m, _, _ => by
    rw [made, Option.bind_some]
    cases m.store .b8 (addr e p.b p.o) (p.a.val e) with
    | none => rw [Option.bind_none]
    | some x => rw [Option.bind_some, made]
  | q :: Q, m, F, h => by
    have hq := h q (by simp)
    have hQ : ∀ r ∈ Q, p.apart .b8 r.b r.o = true := fun r hr => h r (by simp [hr])
    simp only [made]
    cases x : m.store .b8 (addr e p.b p.o) (p.a.val e) with
    | none =>
      rw [Option.bind_none]
      cases y : m.store .b8 (addr e q.b q.o) (q.a.val e) with
      | none => rw [Option.bind_none, Option.bind_none]
      | some m1 =>
        rw [Option.bind_some, made_comm (store_flat F y) hQ, (store_again F y).mpr x, Option.bind_none]
    | some m2 =>
      have c := store_comm F (v := p.a.val e) (v' := q.a.val e) (apart_addr F hq x)
      rw [x, Option.bind_some] at c
      rw [Option.bind_some]
      try simp only [made]
      rw [c]
      cases y : m.store .b8 (addr e q.b q.o) (q.a.val e) with
      | none => simp only [Option.bind_none]
      | some m1 => rw [Option.bind_some, Option.bind_some, made_comm (store_flat F y) hQ]

theorem Pends.ok_filter (f : Pend → Bool) : ∀ {P : Pends}, Pends.ok P = true → Pends.ok (P.filter f) = true
  | [], _ => rfl
  | p :: P, h => by
    simp only [Pends.ok, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.filter_cons]
    split
    · simp only [Pends.ok, Bool.and_eq_true, List.all_eq_true, List.mem_filter]
      exact ⟨fun q hq => h.1 q hq.1, ok_filter f h.2⟩
    · exact ok_filter f h.2

/-- Some of the stores first, and then the others. -/
theorem made_split {e : Env} (f : Pend → Bool) : ∀ {P : Pends} {m : GuestMem}, Flat m → Pends.ok P = true →
    made e P m = (made e (P.filter f) m).bind (made e (P.filter fun p => !f p))
  | [], m, _, _ => rfl
  | p :: P, m, F, h => by
    simp only [Pends.ok, Bool.and_eq_true, List.all_eq_true] at h
    by_cases c : f p = true
    · simp only [List.filter_cons, c, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, made]
      cases x : m.store .b8 (addr e p.b p.o) (p.a.val e) with
      | none => simp only [Option.bind_none]
      | some m1 => simp only [Option.bind_some]; exact made_split f (store_flat F x) h.2
    · simp only [Bool.not_eq_true] at c
      simp only [List.filter_cons, c, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      have k : ∀ q ∈ P.filter f, p.apart .b8 q.b q.o = true := fun q hq => h.1 q (List.mem_filter.mp hq).1
      have cm := made_comm (e := e) (p := p) F k
      calc made e (p :: P) m = (m.store .b8 (addr e p.b p.o) (p.a.val e)).bind (made e P) := rfl
        _ = (m.store .b8 (addr e p.b p.o) (p.a.val e)).bind (fun m => (made e (P.filter f) m).bind (made e (P.filter fun p => !f p))) := by
          cases x : m.store .b8 (addr e p.b p.o) (p.a.val e) with
          | none => simp only [Option.bind_none]
          | some m1 => simp only [Option.bind_some]; exact made_split f (store_flat F x) h.2
        _ = ((m.store .b8 (addr e p.b p.o) (p.a.val e)).bind (made e (P.filter f))).bind (made e (P.filter fun p => !f p)) := (Option.bind_assoc _ _ _).symm
        _ = ((made e (P.filter f) m).bind fun m => m.store .b8 (addr e p.b p.o) (p.a.val e)).bind (made e (P.filter fun p => !f p)) := by rw [cm]
        _ = (made e (P.filter f) m).bind (made e (p :: P.filter fun p => !f p)) := Option.bind_assoc _ _ _

/-- A load apart from the pending stores reads what is there without them. -/
theorem made_load {e : Env} {w : MemWidth} {b : Var} {o : Nat} : ∀ {P : Pends} {m m' : GuestMem}, Flat m → (∀ p ∈ P, p.apart w b o = true) →
    made e P m = some m' → m'.load w (addr e b o) = m.load w (addr e b o)
  | [], _, _, _, _, h => by cases h; rfl
  | p :: P, m, m', F, k, h => by
    simp only [made, Option.bind_eq_some_iff] at h
    obtain ⟨m1, a, c⟩ := h
    rw [made_load (store_flat F a) (fun q hq => k q (by simp [hq])) c, load_apart F a (apart_addr F (k p (by simp)) a)]

/-- A store makes the pending ones to its place idle. -/
theorem made_over {e : Env} {b : Var} {o : Nat} {v : UInt64} : ∀ {P : Pends} {m : GuestMem}, Flat m →
    (∀ p ∈ P, (p.same b o || p.apart .b8 b o) = true) →
    (made e P m).bind (fun m => m.store .b8 (addr e b o) v) = (m.store .b8 (addr e b o) v).bind (made e (P.filter fun p => !p.same b o))
  | [], m, _, _ => by
    simp only [List.filter_nil]
    rw [made, Option.bind_some]
    cases m.store .b8 (addr e b o) v with
    | none => rw [Option.bind_none]
    | some x => rw [Option.bind_some, made]
  | p :: P, m, F, h => by
    have hp := h p (by simp)
    have hP : ∀ q ∈ P, (q.same b o || q.apart .b8 b o) = true := fun q hq => h q (by simp [hq])
    by_cases s : p.same b o = true
    · simp only [List.filter_cons, s, Bool.not_true, Bool.false_eq_true, ite_false, made]
      simp only [Pend.same, decide_eq_true_eq] at s
      obtain ⟨rfl, rfl⟩ := s
      have t := store_twice F (a := addr e p.b p.o) (v := p.a.val e) (v' := v)
      cases x : m.store .b8 (addr e p.b p.o) (p.a.val e) with
      | none => rw [x, Option.bind_none] at t; rw [← t]; simp only [Option.bind_none]
      | some m1 =>
        rw [x, Option.bind_some] at t
        rw [Option.bind_some, made_over (store_flat F x) hP, t]
    · have d : p.apart .b8 b o = true := by simpa [s] using hp
      simp only [Bool.not_eq_true] at s
      simp only [List.filter_cons, s, Bool.not_false, ite_true, made]
      cases x : m.store .b8 (addr e p.b p.o) (p.a.val e) with
      | none =>
        simp only [Option.bind_none]
        cases y : m.store .b8 (addr e b o) v with
        | none => rw [Option.bind_none]
        | some m1 => simp only [Option.bind_some, made, (store_again F y).mpr x, Option.bind_none]
      | some m1 =>
        have c := store_comm F (v := p.a.val e) (v' := v) (apart_addr F d x)
        rw [x, Option.bind_some] at c
        rw [Option.bind_some, made_over (store_flat F x) hP, c]
        cases y : m.store .b8 (addr e b o) v with
        | none => simp only [Option.bind_none]
        | some m2 => simp only [Option.bind_some, made]

theorem made_env {e : Env} {x : Var} {v : UInt64} : ∀ {P : Pends} {m : GuestMem}, (∀ p ∈ P, p.uses.contains x = false) → made (e.set x v) P m = made e P m
  | [], _, _ => rfl
  | p :: P, m, h => by
    have hp := h p (by simp)
    simp only [Pend.uses, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hp
    have a1 : addr (e.set x v) p.b p.o = addr e p.b p.o := by simp only [addr]; rw [Env.set_ne _ _ (Ne.symm hp.1)]
    have a2 : p.a.val (e.set x v) = p.a.val e := by
      cases ha : p.a with
      | v y => rw [ha] at hp; simp only [Opd.vars, List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne, ne_eq] at hp
               exact Env.set_ne _ _ (Ne.symm hp.2)
      | k c => rfl
    simp only [made, a1, a2]
    congr 1; funext m; exact made_env fun q hq => h q (by simp [hq])

/-- What the pending stores and then a term come to. -/
def after (e : Env) (P : Pends) (d : Den) (m : GuestMem) : Res := match made e P m with | some m' => d e m' | none => .fail

theorem flush_run (S : Runtime) (N : Nat) (k : T) (D : List Den) (e : Env) : ∀ (P : Pends) (m : GuestMem),
    (flush P k).run S N D e m = after e P (k.run S N D) m
  | [], m => rfl
  | p :: P, m => by
    have ih := flush_run S N k D e P
    simp only [flush, List.map_cons, T.seq, List.foldr_cons, T.run, Ins.step, after, made] at ih ⊢
    cases m.store .b8 (addr e p.b p.o) (p.a.val e) with
    | none => rfl
    | some m1 => exact ih m1

theorem after_split {e : Env} {P : Pends} {m : GuestMem} (F : Flat m) (h : Pends.ok P = true) (f : Pend → Bool) (d : Den) :
    after e P d m = after e (P.filter f) (fun e m => after e (P.filter fun p => !f p) d m) m := by
  simp only [after, made_split f F h]
  cases made e (P.filter f) m <;> rfl

theorem after_congr {e : Env} {P : Pends} {m : GuestMem} (F : Flat m) {d d' : Den} (h : ∀ m', Flat m' → d e m' = d' e m') : after e P d m = after e P d' m := by
  simp only [after]
  cases x : made e P m with
  | none => rfl
  | some m' => exact h m' (made_flat F x)

theorem not_not_filter (P : Pends) (f : Pend → Bool) : (P.filter fun p => !!f p) = P.filter f := by simp

/-- An instruction that neither reads nor writes the memory. -/
def Ins.pure : Ins → Bool
  | .ld .. | .st .. | .sys .. => false
  | _ => true

theorem Ins.pure_step {S : Runtime} {i : Ins} (h : i.pure = true) (e : Env) : ∃ x, i.dest = some x ∧ ∃ o : Option UInt64, ∀ m, i.step S e m = o.map fun v => (e.set x v, m) := by
  cases i <;> simp only [Ins.pure, Bool.false_eq_true] at h
  · exact ⟨_, rfl, some _, fun _ => rfl⟩
  · exact ⟨_, rfl, _, fun _ => rfl⟩
  · rename_i x a b
    exact ⟨x, rfl, if (a.val e).toNat + (b.val e).toNat < 2 ^ 64 then some (a.val e + b.val e) else none, fun m => by simp only [Ins.step]; split <;> rfl⟩
  · rename_i x a b
    exact ⟨x, rfl, if (b.val e).toNat ≤ (a.val e).toNat then some (a.val e - b.val e) else none, fun m => by simp only [Ins.step]; split <;> rfl⟩
  · rename_i x a b
    exact ⟨x, rfl, if (a.val e).toNat * (b.val e).toNat < 2 ^ 64 then some (a.val e * b.val e) else none, fun m => by simp only [Ins.step]; split <;> rfl⟩
  · exact ⟨_, rfl, _, fun _ => rfl⟩

/-- One instruction: the early stores, what is left of it, and the late ones. -/
theorem Ins.sink_ok {S : Runtime} (hS : Keeps S) {P : Pends} {i : Ins} (ok : Pends.ok P = true) : Pends.ok (i.sink P).2.1 = true ∧
    ∀ (D : Den) (k : Den), (∀ e m, Flat m → k e m = after e (i.sink P).2.1 D m) → ∀ e m, Flat m →
      after e (i.sink P).1 (match (i.sink P).2.2 with
        | some i => fun e m => (match i.step S e m with | some (e, m) => k e m | none => .fail)
        | none => k) m = after e P (fun e m => match i.step S e m with | some (e, m) => D e m | none => .fail) m := by
  -- all of them early
  have all : i.sink P = (P, [], some i) → Pends.ok (i.sink P).2.1 = true ∧
    ∀ (D : Den) (k : Den), (∀ e m, Flat m → k e m = after e (i.sink P).2.1 D m) → ∀ e m, Flat m →
      after e (i.sink P).1 (match (i.sink P).2.2 with
        | some i => fun e m => (match i.step S e m with | some (e, m) => k e m | none => .fail)
        | none => k) m = after e P (fun e m => match i.step S e m with | some (e, m) => D e m | none => .fail) m := by
    intro h
    rw [h]
    refine ⟨rfl, fun D k hk e m F => after_congr F fun m' F' => ?_⟩
    show (match i.step S e m' with | some (e, m) => k e m | none => .fail) = (match i.step S e m' with | some (e, m) => D e m | none => .fail)
    generalize x : i.step S e m' = o
    cases o with
    | none => rfl
    | some p => exact hk _ _ (Ins.step_flat hS F' x)
  have pure_ : i.pure = true → Pends.ok (i.sink P).2.1 = true ∧
    ∀ (D : Den) (k : Den), (∀ e m, Flat m → k e m = after e (i.sink P).2.1 D m) → ∀ e m, Flat m →
      after e (i.sink P).1 (match (i.sink P).2.2 with
        | some i => fun e m => (match i.step S e m with | some (e, m) => k e m | none => .fail)
        | none => k) m = after e P (fun e m => match i.step S e m with | some (e, m) => D e m | none => .fail) m := by
    intro hp
    obtain ⟨x, hx, _⟩ := Ins.pure_step (S := S) hp (fun _ => 0)
    have e1 : i.sink P = (P.filter fun p => p.uses.contains x, P.filter fun p => !p.uses.contains x, some i) := by
      cases i <;> simp only [Ins.pure, Bool.false_eq_true] at hp <;> simp only [Ins.dest, Option.some.injEq] at hx <;> subst hx <;> rfl
    rw [e1]
    refine ⟨Pends.ok_filter _ ok, fun D k hk e m F => ?_⟩
    rw [after_split F ok (fun p => p.uses.contains x)]
    refine after_congr F fun m' F' => ?_
    obtain ⟨y, hy, o, ho⟩ := Ins.pure_step (S := S) hp e
    rw [hx] at hy; cases hy
    simp only [ho]
    cases o with
    | none => simp only [after, ho, Option.map_none]; split <;> rfl
    | some v =>
      simp only [Option.map_some]
      rw [hk _ _ F']
      have mv : made (e.set x v) (P.filter fun p => !p.uses.contains x) m' = made e (P.filter fun p => !p.uses.contains x) m' :=
        made_env fun p hp => by simpa using (List.mem_filter.mp hp).2
      simp only [after, ho, Option.map_some]
      rw [mv]
  cases i with
  | ld x w b o =>
    refine ⟨Pends.ok_filter _ ok, fun D k hk e m F => ?_⟩
    simp only [Ins.sink]
    rw [after_split F ok (fun p => !(p.apart w b o && !p.uses.contains x)), not_not_filter]
    refine after_congr F fun m' F' => ?_
    simp only [Ins.step, after]
    cases y : made e (P.filter fun p => p.apart w b o && !p.uses.contains x) m' with
    | none =>
      cases m'.load w (addr e b o) with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        rw [hk _ _ F']
        simp only [after, Ins.sink]
        rw [made_env fun p hp => by have := (List.mem_filter.mp hp).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.2, y]
    | some m2 =>
      simp only
      rw [made_load F' (fun p hp => by have := (List.mem_filter.mp hp).2; simp only [Bool.and_eq_true] at this; exact this.1) y]
      cases m'.load w (addr e b o) with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        rw [hk _ _ F']
        simp only [after, Ins.sink]
        rw [made_env fun p hp => by have := (List.mem_filter.mp hp).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.2, y]
  | st w b o a =>
    by_cases hw : w = .b8
    · subst hw
      simp only [Ins.sink, ite_true]
      have ok2 := Pends.ok_filter (fun p => p.same b o || p.apart .b8 b o) ok
      refine ⟨?_, fun D k hk e m F => ?_⟩
      · simp only [Pends.ok, Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun q hq => ?_, Pends.ok_filter _ ok2⟩
        simp only [List.mem_filter] at hq
        obtain ⟨⟨_, h1⟩, h2⟩ := hq
        simp only [Bool.not_eq_true'] at h2
        rw [h2, Bool.false_or] at h1
        simp only [Pend.apart, decide_eq_true_eq] at h1 ⊢
        obtain ⟨c1, c2, c3, c4⟩ := h1
        exact ⟨c1.symm, by simp only [show MemWidth.b8.bytes.toNat = 8 from rfl] at c2 ⊢; omega, c4, c3⟩
      · rw [after_split F ok (fun p => !(p.same b o || p.apart .b8 b o)), not_not_filter]
        refine after_congr F fun m' F' => ?_
        rw [hk _ _ F']
        have ov := made_over (e := e) (b := b) (o := o) (v := a.val e) (P := P.filter fun p => p.same b o || p.apart .b8 b o) F'
          (fun p hp => (List.mem_filter.mp hp).2)
        simp only [after, made, Ins.step]
        rw [← ov]
        cases made e (P.filter fun p => p.same b o || p.apart .b8 b o) m' with
        | none => rfl
        | some m2 =>
          simp only [Option.bind_some]
          cases m2.store .b8 (addr e b o) (a.val e) <;> rfl
    · exact all (by simp only [Ins.sink, hw, ite_false])
  | sys x f as => exact all rfl
  | mov x a => exact pure_ rfl
  | bin x op a b => exact pure_ rfl
  | addc x a b => exact pure_ rfl
  | subc x a b => exact pure_ rfl
  | mulc x a b => exact pure_ rfl
  | md r x a b d => exact pure_ rfl

/-- **Sinking stores.** -/
theorem T.sink_run {S : Runtime} (hS : Keeps S) (N : Nat) : ∀ (t : T) (L : List Pends) (P : Pends) (t' : T), t.sink L P = some t' → Pends.ok P = true →
    (∀ j, Pends.ok (L.getD j []) = true) → ∀ D D', (∀ j e m, Flat m → (D'.getD j fun _ _ => .fail) e m = after e (L.getD j []) (D.getD j fun _ _ => .fail) m) →
    ∀ e m, Flat m → t'.run S N D' e m = after e P (t.run S N D) m
  | .ins i k, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink, Option.map_eq_some_iff] at h
    obtain ⟨k', hk, rfl⟩ := h
    obtain ⟨o2, c⟩ := Ins.sink_ok hS (i := i) ok
    have ih := k.sink_run hS N L _ k' hk o2 oL D D' G
    rw [flush_run]
    have := c (k.run S N D) (k'.run S N D') ih e m F
    rw [show T.run S N (.ins i k) D = (fun e m => match i.step S e m with | some (e, m) => k.run S N D e m | none => .fail) from rfl, ← this]
    cases (i.sink P).2.2 <;> rfl
  | .ite c t f, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t1, h1, f1, h2, rfl⟩ := h
    simp only [T.run]
    rw [t.sink_run hS N L P t1 h1 ok oL D D' G e m F, f.sink_run hS N L P f1 h2 ok oL D D' G e m F]
    simp only [after]
    cases made e P m with
    | none => simp
    | some m' => rfl
  | .jmp j, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink] at h
    split at h
    · rename_i c
      simp only [Option.some.injEq] at h; subst h
      rw [flush_run, after_split F ok (fun p => !(L.getD j []).contains p), not_not_filter, c]
      exact after_congr F fun m' F' => G j e m' F'
    · cases h
  | .join b k, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink] at h
    split at h
    · rename_i oq
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨b1, h1, k1, h2, rfl⟩ := h
      simp only [T.run]
      refine k.sink_run hS N _ P k1 h2 ok (fun j => ?_) _ _ (fun j e m F => ?_) e m F
      · cases j with
        | zero => exact oq
        | succ j => simpa using oL j
      · cases j with
        | zero => exact b.sink_run hS N L _ b1 h1 oq oL D D' G e m F
        | succ j => simpa using G j e m F
    · cases h
  | .loop b, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink, Option.map_eq_some_iff] at h
    obtain ⟨b1, h1, rfl⟩ := h
    rw [flush_run]
    refine after_congr F fun m' F' => ?_
    have all : ∀ n e m, Flat m → rounds (fun x => b1.run S N (x :: D')) n e m = rounds (fun x => b.run S N (x :: D)) n e m := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro e m F
        refine b.sink_run hS N _ [] b1 h1 rfl (fun j => ?_) _ _ (fun j e m F => ?_) e m F
        · cases j with
          | zero => rfl
          | succ j => simpa using oL j
        · cases j with
          | zero => exact ih e m F
          | succ j => simpa using G j e m F
    exact all N e m' F'
  | .acc z, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink, Option.some.injEq] at h; subst h
    rw [flush_run]; rfl
  | .fail c, L, P, t', h, ok, oL, D, D', G, e, m, F => by
    simp only [T.sink, Option.some.injEq] at h; subst h
    simp only [T.run, after]; split <;> rfl
  | .sure c k, L, P, t', h, _, _, _, _, _, _, _, _ => by simp [T.sink] at h

/-! ## Marks and known conditions -/

theorem T.strip_run (S : Runtime) (N : Nat) : ∀ (t : T) (D D' : List Den),
    (∀ j e m, (D.getD j fun _ _ => .fail) e m ≠ .stuck → (D'.getD j fun _ _ => .fail) e m = (D.getD j fun _ _ => .fail) e m) →
    ∀ e m, t.run S N D e m ≠ .stuck → t.strip.run S N D' e m = t.run S N D e m
  | .ins i k, D, D', G, e, m, h => by
    simp only [T.strip, T.run] at h ⊢
    cases x : i.step S e m with
    | none => rfl
    | some p => rw [x] at h; exact k.strip_run S N D D' G _ _ h
  | .ite c t f, D, D', G, e, m, h => by
    simp only [T.strip, T.run] at h ⊢
    split
    · rename_i y; rw [ite_eq_left y] at h; exact t.strip_run S N D D' G e m h
    · rename_i y; rw [ite_eq_right y] at h; exact f.strip_run S N D D' G e m h
  | .jmp j, D, D', G, e, m, h => G j e m h
  | .join b k, D, D', G, e, m, h => by
    refine k.strip_run S N _ _ (fun j e m h => ?_) e m h
    cases j with
    | zero => exact b.strip_run S N D D' G e m h
    | succ j => simpa using G j e m (by simpa using h)
  | .loop b, D, D', G, e, m, h => by
    have all : ∀ n e m, rounds (fun x => b.run S N (x :: D)) n e m ≠ .stuck → rounds (fun x => b.strip.run S N (x :: D')) n e m = rounds (fun x => b.run S N (x :: D)) n e m := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro e m h
        refine b.strip_run S N _ _ (fun j e m h => ?_) e m h
        cases j with
        | zero => exact ih e m h
        | succ j => simpa using G j e m (by simpa using h)
    exact all N e m h
  | .sure c k, D, D', G, e, m, h => by
    simp only [T.strip, T.run] at h ⊢
    split
    · rename_i y; rw [ite_eq_left y] at h; exact k.strip_run S N D D' G e m h
    · rename_i y; rw [ite_eq_right y] at h; exact absurd rfl h
  | .acc _, _, _, _, _, _, _ => rfl
  | .fail _, _, _, _, _, _, _ => rfl

end SolanaLift.Surface
