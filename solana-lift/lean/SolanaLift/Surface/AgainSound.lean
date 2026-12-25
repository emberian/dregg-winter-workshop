-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.FactSound

/-!
# Loading a word again gives the same word

`T.again_run`: the term with a load, or a constant, of its own for each use means what the term means, whatever its new
variables held.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

theorem ne_lt {x y : Nat} (h : x < y) : x ≠ y := Nat.ne_of_lt h

/-- The two agree on the variables below `N`. -/
def Same_ (N : Nat) (e e' : Env) : Prop := ∀ x, x < N → e' x = e x

theorem Same_.refl (N : Nat) (e : Env) : Same_ N e e := fun _ _ => rfl

theorem Same_.set {N : Nat} {e e' : Env} (h : Same_ N e e') (x : Var) (v : UInt64) : Same_ N (e.set x v) (e'.set x v) := by
  intro y hy
  simp only [Env.set]
  split
  · rfl
  · exact h y hy

theorem Same_.new {N : Nat} {e e' : Env} (h : Same_ N e e') {x : Var} (hx : N ≤ x) (v : UInt64) : Same_ N e (e'.set x v) := by
  intro y hy
  rw [Env.set_ne _ _ (ne_lt (by omega))]; exact h y hy

theorem Same_.val {N : Nat} {e e' : Env} (h : Same_ N e e') {a : Opd} (ha : a.vars.all (· < N) = true) : a.val e' = a.val e := by
  cases a with
  | k c => rfl
  | v x => exact h x (by simpa [Opd.vars] using ha)

/-- What an instruction does, but for where its value goes. -/
def Ins.act (S : Runtime) (e : Env) (m : GuestMem) : Ins → Option (UInt64 × GuestMem)
  | .mov _ a => some (a.val e, m)
  | .bin _ op a b => (op.eval (a.val e) (b.val e)).map fun v => (v, m)
  | .ld _ w b o => (m.load w (addr e b o)).map fun v => (v, m)
  | .st w b o a => (m.store w (addr e b o) (a.val e)).map fun m' => (0, m')
  | .addc _ a b => if (a.val e).toNat + (b.val e).toNat < 2 ^ 64 then some (a.val e + b.val e, m) else none
  | .subc _ a b => if (b.val e).toNat ≤ (a.val e).toNat then some (a.val e - b.val e, m) else none
  | .mulc _ a b => if (a.val e).toNat * (b.val e).toNat < 2 ^ 64 then some (a.val e * b.val e, m) else none
  | .md r _ a b d => (mulDiv r (a.val e) (b.val e) (d.val e)).map fun v => (v, m)
  | .sys _ f as => S f (as.map (Opd.val e)) m

/-- The variables with the value in its place. -/
def setOpt (e : Env) (o : Option Var) (v : UInt64) : Env := match o with | some x => e.set x v | none => e

theorem Ins.step_act (S : Runtime) (e : Env) (m : GuestMem) (i : Ins) : i.step S e m = (i.act S e m).map fun p => (setOpt e i.dest p.1, p.2) := by
  cases i <;> simp only [Ins.step, Ins.act, Ins.dest, setOpt, Option.map_map, Function.comp_def, Option.map_some] <;> first | rfl | (split <;> rfl)

theorem Same_.put {N : Nat} {e e' : Env} (h : Same_ N e e') (o : Option Var) (v : UInt64) : Same_ N (Surface.setOpt e o v) (Surface.setOpt e' o v) := by
  cases o with
  | none => exact h
  | some x => exact h.set x v

/-- What two terms, or two labels, have in common: the same result, whatever the variables from `N` on. -/
def Even (N : Nat) (D D' : List Den) : Prop :=
  ∀ j e e' m, Flat m → Same_ N e e' → (D'.getD j fun _ _ => .fail) e' m = (D.getD j fun _ _ => .fail) e m

theorem Even.cons {N : Nat} {D D' : List Den} (h : Even N D D') {d d' : Den} (k : ∀ e e' m, Flat m → Same_ N e e' → d' e' m = d e m) :
    Even N (d :: D) (d' :: D') := by
  intro j e e' m P s
  cases j with
  | zero => exact k e e' m P s
  | succ j => simpa using h j e e' m P s

/-! ## New loads and constants -/

/-- The facts are about variables below `N`. -/
def Facts.low (N : Nat) (F : Facts) : Prop := ∀ y w b o, Fact.eq y (.ld w b o) ∈ F → y < N ∧ b < N

theorem loadOf_ok {F : Facts} {x : Var} {w : MemWidth} {b : Var} {o : Nat} (h : F.loadOf x = some (w, b, o)) : Fact.eq x (.ld w b o) ∈ F := by
  unfold Facts.loadOf at h
  obtain ⟨f, hf, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact hf
  · cases h

theorem seq_cons (i : Ins) (is : List Ins) (k : T) : T.seq (i :: is) k = .ins i (T.seq is k) := rfl

theorem seq_append (is js : List Ins) (k : T) : T.seq (is ++ js) k = T.seq is (T.seq js k) := by
  simp [T.seq, List.foldr_append]

theorem reload_ok {S : Runtime} {N₀ N : Nat} {F : Facts} (low : F.low N) {e : Env} {m : GuestMem} (Tr : Facts.True F e m) : ∀ (xs : List Var) (n : Nat), N ≤ n →
    n ≤ (F.reload xs n).2.2 ∧ (∀ x < N, renOf (F.reload xs n).1 x < (F.reload xs n).2.2) ∧
      ∀ e', Same_ N e e' → ∃ e'', Same_ n e' e'' ∧ (∀ x < N, e'' (renOf (F.reload xs n).1 x) = e x) ∧
        ∀ k D, (T.seq (F.reload xs n).2.1 k).run S N₀ D e' m = k.run S N₀ D e'' m
  | [], n, hn => ⟨Nat.le_refl _, fun x hx => Nat.lt_of_lt_of_le hx hn,
      fun e' s => ⟨e', fun _ _ => rfl, fun x hx => s x hx, fun _ _ => rfl⟩⟩
  | y :: xs, n, hn => by
    obtain ⟨h1, h2, h3⟩ := reload_ok (S := S) (N₀ := N₀) low Tr xs (n + 1) (by omega)
    simp only [Facts.reload]
    cases l : F.loadOf y with
    | none =>
      simp only
      refine ⟨Nat.le_of_succ_le h1, h2, fun e' s => ?_⟩
      obtain ⟨e'', a, b, c⟩ := h3 e' s
      exact ⟨e'', fun x hx => a x (by omega), b, c⟩
    | some p =>
      obtain ⟨w, b, o⟩ := p
      have hf := loadOf_ok l
      obtain ⟨_, hb⟩ := low _ _ _ _ hf
      have hv := Tr _ hf
      simp only [Fact.True, Rhs.eval] at hv
      simp only
      refine ⟨Nat.le_of_succ_le h1, fun x hx => ?_, fun e' s => ?_⟩
      · simp only [renOf, List.lookup_cons]
        split
        · exact h1
        · exact h2 x hx
      · obtain ⟨e'', a, c, d⟩ := h3 (e'.set n (e y)) (s.new hn _)
        refine ⟨e'', fun x hx => by rw [a x (by omega), Env.set_ne _ _ (ne_lt (by omega))], fun x hx => ?_, fun k D => ?_⟩
        · simp only [renOf, List.lookup_cons]
          split
          · rename_i q; simp only [beq_iff_eq] at q; subst q
            simp only [Option.getD_some]; rw [a n (by omega), Env.set_self]
          · exact c x hx
        · rw [seq_cons]
          simp only [T.run, Ins.step, addr, s b hb]
          rw [show m.load w (e b + UInt64.ofNat o) = some (e y) from hv]
          exact d k D

theorem bigs_ok {S : Runtime} {N₀ : Nat} {m : GuestMem} : ∀ (as : List Opd) (n : Nat), n ≤ (bigs as n).2.2 ∧
    ∀ e, ∃ e', Same_ n e e' ∧ (∀ c x, (bigs as n).1.lookup c = some x → e' x = c) ∧
      ∀ k D, (T.seq (bigs as n).2.1 k).run S N₀ D e m = k.run S N₀ D e' m
  | [], n => ⟨Nat.le_refl _, fun e => ⟨e, fun _ _ => rfl, fun c x h => by simp [bigs] at h, fun _ _ => rfl⟩⟩
  | .v y :: as, n => bigs_ok as n
  | .k c :: as, n => by
    obtain ⟨h1, h2⟩ := bigs_ok (S := S) (N₀ := N₀) (m := m) as (n + 1)
    simp only [bigs]
    split
    · refine ⟨Nat.le_of_succ_le h1, fun e => ?_⟩
      obtain ⟨e', a, b, d⟩ := h2 e
      exact ⟨e', fun x hx => a x (by omega), b, d⟩
    · refine ⟨Nat.le_of_succ_le h1, fun e => ?_⟩
      obtain ⟨e', a, b, d⟩ := h2 (e.set n c)
      refine ⟨e', fun x hx => by rw [a x (by omega), Env.set_ne _ _ (ne_lt (by omega))], fun c' x h => ?_, fun k D => ?_⟩
      · simp only [List.lookup_cons] at h
        split at h
        · rename_i q; simp only [beq_iff_eq] at q; subst q
          simp only [Option.some.injEq] at h; subst h; rw [a _ (by omega), Env.set_self]
        · exact b c' x h
      · rw [seq_cons]; simp only [T.run, Ins.step]; exact d k D

theorem ren_val {f : Var → Var} {e e' : Env} {a : Opd} {N : Nat} (h : ∀ x < N, e' (f x) = e x) (ha : a.vars.all (· < N) = true) : (a.ren f).val e' = a.val e := by
  cases a with
  | k c => rfl
  | v x => exact h x (by simpa [Opd.vars] using ha)

theorem put_val {l : List (UInt64 × Var)} {e : Env} (h : ∀ c x, l.lookup c = some x → e x = c) (a : Opd) : (putOf l a).val e = a.val e := by
  cases a with
  | v x => rfl
  | k c =>
    simp only [putOf]
    split
    · rename_i x hx; exact h c x hx
    · rfl

/-- With its variables renamed, and constants from variables, an instruction does the same. -/
theorem ren_act {S : Runtime} {N : Nat} {i : Ins} (hi : i.uses.all (· < N) = true) {f : Var → Var} {l : List (UInt64 × Var)} {e e' : Env} {m : GuestMem}
    (h : ∀ x < N, e' (f x) = e x) (k : ∀ c x, l.lookup c = some x → e' x = c) :
    ((i.ren f).put (putOf l)).act S e' m = i.act S e m ∧ ((i.ren f).put (putOf l)).dest = i.dest := by
  cases i with
  | mov x a => exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, ren_val h hi], rfl⟩
  | bin x op a b =>
    simp only [Ins.ren, Ins.put]
    by_cases o : op = .lo32
    · subst o
      have hi' : a.vars.all (· < N) = true := hi
      simp only [ite_true]
      exact ⟨by simp only [Ins.act, Op.eval, ren_val h hi'], rfl⟩
    · have hi' : (a.vars ++ b.vars).all (· < N) = true := by cases op <;> first | exact hi | exact absurd rfl o
      simp only [List.all_append, Bool.and_eq_true] at hi'
      simp only [o, ite_false]
      exact ⟨by simp only [Ins.act, put_val k, ren_val h hi'.1, ren_val h hi'.2], rfl⟩
  | ld x w b o =>
    have : b < N := by simpa [Ins.uses] using hi
    exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, addr, h b this], rfl⟩
  | st w b o a =>
    simp only [Ins.uses, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, addr, h b hi.1, put_val k, ren_val h hi.2], rfl⟩
  | addc x a b =>
    simp only [Ins.uses, List.all_append, Bool.and_eq_true] at hi
    exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, ren_val h hi.1, ren_val h hi.2], rfl⟩
  | subc x a b =>
    simp only [Ins.uses, List.all_append, Bool.and_eq_true] at hi
    exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, ren_val h hi.1, ren_val h hi.2], rfl⟩
  | mulc x a b =>
    simp only [Ins.uses, List.all_append, Bool.and_eq_true] at hi
    exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, ren_val h hi.1, ren_val h hi.2], rfl⟩
  | md r x a b d =>
    simp only [Ins.uses, List.all_append, Bool.and_eq_true] at hi
    exact ⟨by simp only [Ins.ren, Ins.put, Ins.act, ren_val h hi.1.1, ren_val h hi.1.2, ren_val h hi.2], rfl⟩
  | sys x g as =>
    refine ⟨?_, rfl⟩
    simp only [Ins.ren, Ins.put, Ins.act, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp]
    refine ren_val h ?_
    simp only [Ins.uses, List.all_eq_true, List.mem_flatMap] at hi ⊢
    exact fun x hx => hi x ⟨a, ha, hx⟩

/-! ## Facts about loads along a term -/

/-- What `T.again` knows after an instruction. -/
def Facts.next (F : Facts) (i : Ins) : Facts :=
  match i with
  | .ld x w b o => if x = b then F.kill x else .eq x (.ld w b o) :: F.kill x
  | .st w b o _ => F.store w b o
  | .sys .. => []
  | i => match i.dest with | some x => F.kill x | none => F

theorem next_ok {S : Runtime} {N : Nat} {F : Facts} {i : Ins} {e : Env} {m : GuestMem} (P : Flat m) (Tr : Facts.True F e m) (low : F.low N)
    (hu : i.uses.all (· < N) = true) (hd : i.dest.all (· < N) = true) {v : UInt64} {m' : GuestMem} (h : i.act S e m = some (v, m')) :
    Facts.True (F.next i) (setOpt e i.dest v) m' ∧ (F.next i).low N := by
  have lowk : ∀ x, (F.kill x).low N := fun x y w b o hf => low y w b o (List.mem_filter.mp hf).1
  have plain : m' = m → ∀ x, i.dest = some x → Facts.True (F.kill x) (setOpt e i.dest v) m' := by
    rintro rfl x hx; rw [hx]; exact kill_ok Tr x v
  cases i with
  | ld x w b o =>
    simp only [Ins.act, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v', hv, rfl, rfl⟩ := h
    have hb : b < N := by simpa [Ins.uses] using hu
    have hx : x < N := by simpa [Ins.dest] using hd
    simp only [Facts.next, Ins.dest, setOpt]
    split
    · exact ⟨kill_ok Tr x v', lowk x⟩
    · rename_i c
      refine ⟨.cons ?_ (kill_ok Tr x v'), fun y w' b' o' hf => ?_⟩
      · simp only [Fact.True, Rhs.eval, addr, Env.set_self]; rw [Env.set_ne _ _ (Ne.symm c)]; exact hv
      · rcases List.mem_cons.mp hf with q | q
        · cases q; exact ⟨hx, hb⟩
        · exact lowk x _ _ _ _ q
  | st w b o a =>
    simp only [Ins.act, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨m1, hv, _, rfl⟩ := h
    exact ⟨store_facts Tr P hv, fun y w' b' o' hf => low y w' b' o' (List.mem_filter.mp hf).1⟩
  | sys x f as => exact ⟨.nil, fun _ _ _ _ hf => by simp [Facts.next] at hf⟩
  | mov x a => simp only [Ins.act, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨plain h.2.symm x rfl, lowk x⟩
  | bin x op a b => simp only [Ins.act, Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, _, h⟩ := h; exact ⟨plain h.symm x rfl, lowk x⟩
  | md r x a b d => simp only [Ins.act, Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, _, h⟩ := h; exact ⟨plain h.symm x rfl, lowk x⟩
  | addc x a b => simp only [Ins.act, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨plain h.2.2.symm x rfl, lowk x⟩
  | subc x a b => simp only [Ins.act, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨plain h.2.2.symm x rfl, lowk x⟩
  | mulc x a b => simp only [Ins.act, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨plain h.2.2.symm x rfl, lowk x⟩

theorem act_flat {S : Runtime} (hS : Keeps S) {i : Ins} {e : Env} {m m' : GuestMem} {v : UInt64} (P : Flat m) (h : i.act S e m = some (v, m')) : Flat m' :=
  Ins.step_flat hS P (by rw [Ins.step_act, h]; rfl)

/-- What comes back is the counter, not smaller. -/
theorem T.again_count : ∀ (t : T) (F : Facts) (n : Nat), n ≤ (t.again F n).2
  | .ins i k, F, n => by
    have a : ∀ xs n, n ≤ (F.reload xs n).2.2 := by
      intro xs
      induction xs with
      | nil => intro n; exact Nat.le_refl _
      | cons x xs ih => intro n; have := ih (n + 1); simp only [Facts.reload]; split <;> exact Nat.le_of_succ_le this
    have b : ∀ as n, n ≤ (bigs as n).2.2 := fun as n => (bigs_ok (S := fun _ _ _ => none) (N₀ := 0) (m := default) as n).1
    have h1 := a i.uses.eraseDups n
    have h2 := b i.consts (F.reload i.uses.eraseDups n).2.2
    have h3 := k.again_count (F.next i) (bigs i.consts (F.reload i.uses.eraseDups n).2.2).2.2
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  | .ite c t f, F, n => by
    have a : ∀ xs n, n ≤ (F.reload xs n).2.2 := by
      intro xs
      induction xs with
      | nil => intro n; exact Nat.le_refl _
      | cons x xs ih => intro n; have := ih (n + 1); simp only [Facts.reload]; split <;> exact Nat.le_of_succ_le this
    have b : ∀ as n, n ≤ (bigs as n).2.2 := fun as n => (bigs_ok (S := fun _ _ _ => none) (N₀ := 0) (m := default) as n).1
    exact Nat.le_trans (a c.uses.eraseDups n) (Nat.le_trans (b [c.a, c.b] _) (Nat.le_trans (t.again_count F _) (f.again_count F _)))
  | .join b k, F, n => Nat.le_trans (b.again_count [] n) (k.again_count F _)
  | .loop b, F, n => b.again_count [] n
  | .sure c k, F, n => k.again_count F n
  | .jmp _, _, _ => Nat.le_refl _
  | .acc _, _, _ => Nat.le_refl _
  | .fail _, _, _ => Nat.le_refl _

/-- **Loads and constants for each use.** -/
theorem T.again_run {S : Runtime} (hS : Keeps S) (N₀ : Nat) {N : Nat} : ∀ (t : T) (F : Facts) (n : Nat) (D D' : List Den), t.under N = true → N ≤ n → F.low N →
    Even N D D' → ∀ e e' m, Flat m → Same_ N e e' → Facts.True F e m → (t.again F n).1.run S N₀ D' e' m = t.run S N₀ D e m
  | .ins i k, F, n, D, D', u, hn, low, G, e, e', m, P, s, Tr => by
    simp only [T.under, Bool.and_eq_true] at u
    obtain ⟨⟨u1, u2⟩, u3⟩ := u
    obtain ⟨h1, h2, h3⟩ := reload_ok (S := S) (N₀ := N₀) low Tr i.uses.eraseDups n hn
    obtain ⟨g1, g2⟩ := bigs_ok (S := S) (N₀ := N₀) (m := m) i.consts (F.reload i.uses.eraseDups n).2.2
    obtain ⟨e1, a1, a2, a3⟩ := h3 e' s
    obtain ⟨e2, b1, b2, b3⟩ := g2 e1
    have ren : ∀ x < N, e2 (renOf (F.reload i.uses.eraseDups n).1 x) = e x := fun x hx => by rw [b1 _ (h2 x hx), a2 x hx]
    have s2 : Same_ N e e2 := fun x hx => by rw [b1 x (by omega), a1 x (by omega), s x hx]
    obtain ⟨c1, c2⟩ := ren_act (S := S) (m := m) u1 ren b2
    show (T.seq ((F.reload i.uses.eraseDups n).2.1 ++ (bigs i.consts (F.reload i.uses.eraseDups n).2.2).2.1)
      (.ins ((i.ren (renOf (F.reload i.uses.eraseDups n).1)).put (putOf (bigs i.consts (F.reload i.uses.eraseDups n).2.2).1))
        (k.again (F.next i) (bigs i.consts (F.reload i.uses.eraseDups n).2.2).2.2).1)).run S N₀ D' e' m = _
    rw [seq_append, a3, b3]
    simp only [T.run]
    rw [Ins.step_act, Ins.step_act, c1, c2]
    cases x : i.act S e m with
    | none => rfl
    | some p =>
      obtain ⟨v, m'⟩ := p
      obtain ⟨t1, t2⟩ := next_ok P Tr low u1 u2 x
      exact k.again_run hS N₀ _ _ D D' u3 (by omega) t2 G _ _ _ (act_flat hS P x) (s2.put _ _) t1
  | .ite c t f, F, n, D, D', u, hn, low, G, e, e', m, P, s, Tr => by
    simp only [T.under, Bool.and_eq_true] at u
    obtain ⟨⟨u1, u2⟩, u3⟩ := u
    obtain ⟨h1, h2, h3⟩ := reload_ok (S := S) (N₀ := N₀) low Tr c.uses.eraseDups n hn
    obtain ⟨g1, g2⟩ := bigs_ok (S := S) (N₀ := N₀) (m := m) [c.a, c.b] (F.reload c.uses.eraseDups n).2.2
    obtain ⟨e1, a1, a2, a3⟩ := h3 e' s
    obtain ⟨e2, b1, b2, b3⟩ := g2 e1
    have ren : ∀ x < N, e2 (renOf (F.reload c.uses.eraseDups n).1 x) = e x := fun x hx => by rw [b1 _ (h2 x hx), a2 x hx]
    have s2 : Same_ N e e2 := fun x hx => by rw [b1 x (by omega), a1 x (by omega), s x hx]
    simp only [Cond.uses, List.all_append, Bool.and_eq_true] at u1
    simp only [T.again]
    rw [seq_append, a3, b3]
    simp only [T.run, Cond.val, put_val b2, ren_val ren u1.1, ren_val ren u1.2]
    rw [t.again_run hS N₀ F _ D D' u2 (Nat.le_trans hn (Nat.le_trans h1 g1)) low G e e2 m P s2 Tr,
      f.again_run hS N₀ F _ D D' u3 (Nat.le_trans (Nat.le_trans hn (Nat.le_trans h1 g1)) (t.again_count F _)) low G e e2 m P s2 Tr]
    rfl
  | .jmp j, F, n, D, D', u, hn, low, G, e, e', m, P, s, Tr => G j e e' m P s
  | .join b k, F, n, D, D', u, hn, low, G, e, e', m, P, s, Tr => by
    simp only [T.under, Bool.and_eq_true] at u
    simp only [T.again, T.run]
    refine k.again_run hS N₀ F _ _ _ u.2 (by have := b.again_count [] n; omega) low (G.cons fun e e' m P s => ?_) e e' m P s Tr
    exact b.again_run hS N₀ [] n D D' u.1 hn (fun _ _ _ _ h => by simp at h) G e e' m P s .nil
  | .loop b, F, n, D, D', u, hn, low, G, e, e', m, P, s, Tr => by
    simp only [T.again, T.run]
    have all : ∀ i e e' m, Flat m → Same_ N e e' →
        rounds (fun x => (b.again [] n).1.run S N₀ (x :: D')) i e' m = rounds (fun x => b.run S N₀ (x :: D)) i e m := by
      intro i
      induction i with
      | zero => intros; rfl
      | succ i ih => intro e e' m P s; exact b.again_run hS N₀ [] n _ _ u hn (fun _ _ _ _ h => by simp at h) (G.cons ih) e e' m P s .nil
    exact all N₀ e e' m P s
  | .sure c k, F, n, D, D', u, hn, low, G, e, e', m, P, s, Tr => by
    simp only [T.under, Bool.and_eq_true, Cond.uses, List.all_append] at u
    simp only [T.again, T.run, Cond.val, s.val u.1.1, s.val u.1.2]
    rw [k.again_run hS N₀ F n D D' u.2 hn low G e e' m P s Tr]
    rfl
  | .acc _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .fail _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl

end SolanaLift.Surface
