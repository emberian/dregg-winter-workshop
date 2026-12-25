-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Lower
import SolanaLift.Surface.PlanSound

/-!
# The term of a statement means what the statement does

`S.lower_run`: the term goes on where the statement goes on, with the variables of the statement as it leaves them, and
ends where it ends.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

/-! ## Expressions -/

theorem E.eval_same {N : Nat} {e e' : Env} (s : Same_ N e e') (m : GuestMem) : ∀ a : E, a.under N = true → a.eval e' m = a.eval e m
  | .lit _, _ => rfl
  | .var x, h => by simp only [E.under, decide_eq_true_eq] at h; simp only [E.eval, s x h]
  | .ld w b o, h => by simp only [E.under, decide_eq_true_eq] at h; simp only [E.eval, addr, s b h]
  | .bin op a b, h => by
    simp only [E.under, Bool.and_eq_true] at h; simp only [E.eval, a.eval_same s m h.1, b.eval_same s m h.2]
  | .min a b, h => by
    simp only [E.under, Bool.and_eq_true] at h; simp only [E.eval, a.eval_same s m h.1, b.eval_same s m h.2]
  | .max a b, h => by
    simp only [E.under, Bool.and_eq_true] at h; simp only [E.eval, a.eval_same s m h.1, b.eval_same s m h.2]
  | .md r a b d, h => by
    simp only [E.under, Bool.and_eq_true] at h; simp only [E.eval, a.eval_same s m h.1.1, b.eval_same s m h.1.2, d.eval_same s m h.2]

theorem share_count {k : T} {f : T → T × Nat} {n : Nat} (h : ∀ k, n ≤ (f k).2) : n ≤ (share k f).2 := by
  unfold share; split
  · exact h k
  · exact h _

/-- An operand's code, if it needs any. -/
def E.prep (a : E) (i : Var) (t : T) (n : Nat) : T × Nat := if a.isAtom then (t, n) else a.lower i t n

theorem E.lower_count : ∀ (a : E) (x : Var) (k : T) (n : Nat), n ≤ (a.lower x k n).2
  | .lit _, _, _, _ => Nat.le_refl _
  | .var _, _, _, _ => Nat.le_refl _
  | .ld .., _, _, _ => Nat.le_refl _
  | .bin op a b, x, k, n => by
    have ha := a.lower_count; have hb := b.lower_count
    simp only [E.lower]
    split <;> split <;> first
      | (simp only; omega)
      | exact Nat.le_trans (Nat.le_trans (Nat.le_add_right n 2) (hb _ _ _)) (ha _ _ _)
      | exact Nat.le_trans (Nat.le_add_right n 2) (hb _ _ _)
      | exact Nat.le_trans (Nat.le_add_right n 2) (ha _ _ _)
  | .min a b, x, k, n => share_count fun k => by
    have ha := a.lower_count; have hb := b.lower_count
    simp only
    split <;> split <;> first
      | (simp only; omega)
      | exact Nat.le_trans (Nat.le_trans (Nat.le_add_right n 2) (hb _ _ _)) (ha _ _ _)
      | exact Nat.le_trans (Nat.le_add_right n 2) (hb _ _ _)
      | exact Nat.le_trans (Nat.le_add_right n 2) (ha _ _ _)
  | .max a b, x, k, n => share_count fun k => by
    have ha := a.lower_count; have hb := b.lower_count
    simp only
    split <;> split <;> first
      | (simp only; omega)
      | exact Nat.le_trans (Nat.le_trans (Nat.le_add_right n 2) (hb _ _ _)) (ha _ _ _)
      | exact Nat.le_trans (Nat.le_add_right n 2) (hb _ _ _)
      | exact Nat.le_trans (Nat.le_add_right n 2) (ha _ _ _)
  | .md r a b d, x, k, n => by
    have ha := a.lower_count; have hb := b.lower_count; have hd := d.lower_count
    have p : ∀ (a : E) (h : ∀ x k n, n ≤ (a.lower x k n).2) i t n, n ≤ (E.prep a i t n).2 := fun a h i t n => by
      unfold E.prep; split
      · exact Nat.le_refl _
      · exact h _ _ _
    show n ≤ (E.prep a n (E.prep b (n + 1) (E.prep d (n + 2) _ (n + 3)).1 (E.prep d (n + 2) _ (n + 3)).2).1 (E.prep b (n + 1) (E.prep d (n + 2) _ (n + 3)).1 (E.prep d (n + 2) _ (n + 3)).2).2).2
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right n 3) (p d hd _ _ _)) (p b hb _ _ _)) (p a ha _ _ _)

theorem E.prep_count (a : E) (i : Var) (t : T) (n : Nat) : n ≤ (a.prep i t n).2 := by
  unfold E.prep; split
  · exact Nat.le_refl _
  · exact a.lower_count _ _ _

section
variable {S : Runtime} {N₀ N : Nat} {m : GuestMem}

/-- `t` goes on with the value of `a` in `x`, and the other variables below `n` as they were. -/
def Reads (S : Runtime) (N₀ : Nat) (m : GuestMem) (a : E) : Prop :=
  ∀ (x : Var) (k : T) (n : Nat) (D : List Den) (e' : Env) (R : UInt64 → Res), a.under N = true → N ≤ n →
    (∀ v e1, a.eval e' m = some v → (∀ y, y < n → y ≠ x → e1 y = e' y) → e1 x = v → k.run S N₀ D e1 m = R v) →
    (a.lower x k n).1.run S N₀ D e' m = (a.eval e' m).elim .fail R

theorem atom_keep {a : E} (u : a.under N = true) {i : Var} {e e1 : Env} (h : e1 i = e i) (s : Same_ N e e1) : (a.atom i).val e1 = (a.atom i).val e := by
  cases a with
  | lit c => rfl
  | var y => simp only [E.under, decide_eq_true_eq] at u; exact s y u
  | _ => exact h

theorem prep_ok {a : E} (ra : Reads (N := N) S N₀ m a) (u : a.under N = true) {i n : Nat} (hi : i < n) (hn : N ≤ i) {t : T} {D : List Den} {e' : Env} {R : UInt64 → Res}
    (h : ∀ v e1, a.eval e' m = some v → (∀ y, y < n → y ≠ i → e1 y = e' y) → (a.atom i).val e1 = v → t.run S N₀ D e1 m = R v) :
    (a.prep i t n).1.run S N₀ D e' m = (a.eval e' m).elim .fail R := by
  unfold E.prep
  split
  · rename_i at_
    cases a <;> simp only [E.isAtom, Bool.false_eq_true] at at_
    · exact h _ e' rfl (fun _ _ _ => rfl) rfl
    · exact h _ e' rfl (fun _ _ _ => rfl) rfl
  · rename_i at_
    refine ra i t n D e' R u (Nat.le_trans hn (Nat.le_of_lt hi)) fun v e1 h1 h2 h3 => h v e1 h1 h2 ?_
    cases a <;> first | exact absurd rfl at_ | exact h3

theorem share_run {k : T} {f : T → T × Nat} {D : List Den} {e : Env} {R : Res}
    (h : ∀ k0 D0, (∀ e m, k0.run S N₀ D0 e m = k.run S N₀ D e m) → (f k0).1.run S N₀ D0 e m = R) : (share k f).1.run S N₀ D e m = R := by
  unfold share; split
  · exact h k D fun _ _ => rfl
  · exact h (.jmp 0) (k.run S N₀ D :: D) fun _ _ => rfl

theorem ins_eval (op : Bin) (x : Var) (a b : Opd) (e : Env) (m : GuestMem) :
    (op.ins x a b).step S e m = (op.eval (a.val e) (b.val e)).map fun v => (e.set x v, m) := by
  cases op <;> simp only [Bin.ins, Ins.step, Bin.eval, Op.eval, Option.map_some] <;> split <;> rfl

/-- Two operands. -/
theorem two_ok {a b : E} (ra : Reads (N := N) S N₀ m a) (rb : Reads (N := N) S N₀ m b) (ua : a.under N = true) (ub : b.under N = true) {n : Nat} (hn : N ≤ n)
    {t : T} {D : List Den} {e' : Env} {R : UInt64 → UInt64 → Res}
    (h : ∀ va vb e1, a.eval e' m = some va → b.eval e' m = some vb → (∀ y, y < n → e1 y = e' y) → (a.atom n).val e1 = va → (b.atom (n + 1)).val e1 = vb → t.run S N₀ D e1 m = R va vb) :
    (a.prep n (b.prep (n + 1) t (n + 2)).1 (b.prep (n + 1) t (n + 2)).2).1.run S N₀ D e' m =
      (a.eval e' m).elim .fail fun va => (b.eval e' m).elim .fail fun vb => R va vb := by
  have c := b.prep_count (n + 1) t (n + 2)
  refine prep_ok ra ua (by omega) hn fun va e1 h1 h2 h3 => ?_
  have s1 : Same_ N e' e1 := fun y hy => h2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy hn))
  have eb := E.eval_same s1 m b ub
  rw [← eb]
  refine prep_ok rb ub (by omega) (by omega) fun vb e2 g1 g2 g3 => ?_
  have s2 : Same_ N e1 e2 := fun y hy => g2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy (by omega)))
  refine h va vb e2 h1 (eb ▸ g1) (fun y hy => ?_) ?_ g3
  · rw [g2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy (by omega))), h2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt hy)]
  · rw [atom_keep ua (g2 n (by omega) (ne_lt (by omega))) s2]; exact h3

/-- **Expressions.** -/
theorem E.lower_run : ∀ a : E, Reads (N := N) S N₀ m a
  | .lit c => fun x k n D e' R u hn h => h c _ rfl (fun y _ hy => Env.set_ne _ _ hy) (Env.set_self _ _ _)
  | .var z => fun x k n D e' R u hn h => h _ _ rfl (fun y _ hy => Env.set_ne _ _ hy) (Env.set_self _ _ _)
  | .ld w b o => fun x k n D e' R u hn h => by
    simp only [E.lower, T.run, Ins.step, E.eval] at h ⊢
    cases c : m.load w (addr e' b o) with
    | none => rfl
    | some v => exact h v _ c (fun y _ hy => Env.set_ne _ _ hy) (Env.set_self _ _ _)
  | .bin op a b => fun x k n D e' R u hn h => by
    simp only [E.under, Bool.and_eq_true] at u
    refine Eq.trans (two_ok a.lower_run b.lower_run u.1 u.2 hn (t := .ins (op.ins x (a.atom n) (b.atom (n + 1))) k)
      (R := fun va vb => (op.eval va vb).elim .fail R) fun va vb e1 ea eb h1 h2 h3 => ?_) ?_
    · simp only [T.run]
      rw [ins_eval, h2, h3]
      cases c : op.eval va vb with
      | none => rfl
      | some v => exact h v _ (by simp only [E.eval, ea, eb, Option.bind_some, c]) (fun y hy nx => (Env.set_ne _ _ nx).trans (h1 y hy)) (Env.set_self _ _ _)
    · simp only [E.eval]
      cases a.eval e' m with
      | none => rfl
      | some va => cases b.eval e' m <;> rfl
  | .min a b => fun x k n D e' R u hn h => by
    simp only [E.under, Bool.and_eq_true] at u
    refine share_run fun k0 D0 hk => ?_
    refine Eq.trans (two_ok a.lower_run b.lower_run u.1 u.2 hn
      (t := .ite ⟨.le, a.atom n, b.atom (n + 1)⟩ (.ins (.mov x (a.atom n)) k0) (.ins (.mov x (b.atom (n + 1))) k0))
      (R := fun va vb => R (if va ≤ vb then va else vb)) fun va vb e1 ea eb h1 h2 h3 => ?_) ?_
    · have ev : (E.min a b).eval e' m = some (if va ≤ vb then va else vb) := by simp only [E.eval, ea, eb, Option.bind_some]
      by_cases c : va ≤ vb
      · rw [run_t (by rw [cv h2 h3]; simpa [evalJcc64] using c)]
        simp only [T.run, Ins.step, h2]
        rw [hk, ite_eq_left c]
        rw [ite_eq_left c] at ev
        exact h va _ ev (fun y hy nx => (Env.set_ne _ _ nx).trans (h1 y hy)) (Env.set_self _ _ _)
      · rw [run_f (by rw [cv h2 h3]; simpa [evalJcc64] using c)]
        simp only [T.run, Ins.step, h3]
        rw [hk, ite_eq_right c]
        rw [ite_eq_right c] at ev
        exact h vb _ ev (fun y hy nx => (Env.set_ne _ _ nx).trans (h1 y hy)) (Env.set_self _ _ _)
    · simp only [E.eval]
      cases a.eval e' m with
      | none => rfl
      | some va => cases b.eval e' m <;> rfl
  | .max a b => fun x k n D e' R u hn h => by
    simp only [E.under, Bool.and_eq_true] at u
    refine share_run fun k0 D0 hk => ?_
    refine Eq.trans (two_ok a.lower_run b.lower_run u.1 u.2 hn
      (t := .ite ⟨.ge, a.atom n, b.atom (n + 1)⟩ (.ins (.mov x (a.atom n)) k0) (.ins (.mov x (b.atom (n + 1))) k0))
      (R := fun va vb => R (if va ≥ vb then va else vb)) fun va vb e1 ea eb h1 h2 h3 => ?_) ?_
    · have ev : (E.max a b).eval e' m = some (if va ≥ vb then va else vb) := by simp only [E.eval, ea, eb, Option.bind_some]
      by_cases c : va ≥ vb
      · rw [run_t (by rw [cv h2 h3]; simpa [evalJcc64] using c)]
        simp only [T.run, Ins.step, h2]
        rw [hk, ite_eq_left c]
        rw [ite_eq_left c] at ev
        exact h va _ ev (fun y hy nx => (Env.set_ne _ _ nx).trans (h1 y hy)) (Env.set_self _ _ _)
      · rw [run_f (by rw [cv h2 h3]; simpa [evalJcc64] using c)]
        simp only [T.run, Ins.step, h3]
        rw [hk, ite_eq_right c]
        rw [ite_eq_right c] at ev
        exact h vb _ ev (fun y hy nx => (Env.set_ne _ _ nx).trans (h1 y hy)) (Env.set_self _ _ _)
    · simp only [E.eval]
      cases a.eval e' m with
      | none => rfl
      | some va => cases b.eval e' m <;> rfl
  | .md r a b d => fun x k n D e' R u hn h => by
    simp only [E.under, Bool.and_eq_true] at u
    obtain ⟨⟨ua, ub⟩, ud⟩ := u
    obtain ⟨t, ht⟩ : ∃ t, t = T.ins (.md r x (a.atom n) (b.atom (n + 1)) (d.atom (n + 2))) k := ⟨_, rfl⟩
    show (a.prep n (b.prep (n + 1) (d.prep (n + 2) (T.ins (.md r x (a.atom n) (b.atom (n + 1)) (d.atom (n + 2))) k) (n + 3)).1
      (d.prep (n + 2) (T.ins (.md r x (a.atom n) (b.atom (n + 1)) (d.atom (n + 2))) k) (n + 3)).2).1
      (b.prep (n + 1) (d.prep (n + 2) (T.ins (.md r x (a.atom n) (b.atom (n + 1)) (d.atom (n + 2))) k) (n + 3)).1
      (d.prep (n + 2) (T.ins (.md r x (a.atom n) (b.atom (n + 1)) (d.atom (n + 2))) k) (n + 3)).2).2).1.run S N₀ D e' m = _
    rw [← ht]
    have c1 := d.prep_count (n + 2) t (n + 3)
    have c2 := b.prep_count (n + 1) (d.prep (n + 2) t (n + 3)).1 (d.prep (n + 2) t (n + 3)).2
    refine Eq.trans (prep_ok a.lower_run ua (by omega) hn (R := fun va => (b.eval e' m).elim .fail fun vb => (d.eval e' m).elim .fail fun vd =>
      (mulDiv r va vb vd).elim .fail R) fun va e1 a1 a2 a3 => ?_) ?_
    · have s1 : Same_ N e' e1 := fun y hy => a2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy hn))
      rw [← E.eval_same s1 m b ub]
      refine prep_ok b.lower_run ub (by omega) (by omega) fun vb e2 b1 b2 b3 => ?_
      have s2 : Same_ N e1 e2 := fun y hy => b2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy (by omega)))
      rw [← E.eval_same s1 m d ud, ← E.eval_same s2 m d ud]
      refine prep_ok d.lower_run ud (by omega) (by omega) fun vd e3 d1 d2 d3 => ?_
      have s3 : Same_ N e2 e3 := fun y hy => d2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy (by omega)))
      have va3 : (a.atom n).val e3 = va := by
        rw [atom_keep ua (d2 n (by omega) (ne_lt (by omega))) s3, atom_keep ua (b2 n (by omega) (ne_lt (by omega))) s2]; exact a3
      have vb3 : (b.atom (n + 1)).val e3 = vb := by rw [atom_keep ub (d2 (n + 1) (by omega) (ne_lt (by omega))) s3]; exact b3
      rw [ht]
      simp only [T.run, Ins.step, va3, vb3, d3]
      cases c : mulDiv r va vb vd with
      | none => rfl
      | some v =>
        refine h v _ ?_ (fun y hy nx => ?_) (Env.set_self _ _ _)
        · rw [E.eval_same s2 m d ud, E.eval_same s1 m d ud] at d1
          rw [E.eval_same s1 m b ub] at b1
          simp only [E.eval, a1, b1, d1, Option.bind_some, c]
        · rw [Env.set_ne _ _ nx, d2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy (by omega))),
            b2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy (by omega))), a2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt hy)]
    · simp only [E.eval]
      cases a.eval e' m with
      | none => rfl
      | some va => cases b.eval e' m with
        | none => rfl
        | some vb => cases d.eval e' m <;> rfl
end

/-! ## Conditions -/

theorem C.eval_same {N : Nat} {e e' : Env} (s : Same_ N e e') (m : GuestMem) : ∀ c : C, c.under N = true → c.eval e' m = c.eval e m
  | .cmp op a b, h => by
    simp only [C.under, Bool.and_eq_true] at h; simp only [C.eval, E.eval_same s m a h.1, E.eval_same s m b h.2]
  | .and a b, h => by simp only [C.under, Bool.and_eq_true] at h; simp only [C.eval, a.eval_same s m h.1, b.eval_same s m h.2]
  | .or a b, h => by simp only [C.under, Bool.and_eq_true] at h; simp only [C.eval, a.eval_same s m h.1, b.eval_same s m h.2]

theorem C.lower_count : ∀ (c : C) (t f : T) (n : Nat), n ≤ (c.lower t f n).2
  | .cmp op a b, t, f, n => Nat.le_trans (Nat.le_trans (Nat.le_add_right n 2) (b.prep_count (n + 1) (.ite ⟨op, a.atom n, b.atom (n + 1)⟩ t f) (n + 2))) (a.prep_count n _ _)
  | .and a b, t, f, n => Nat.le_trans (b.lower_count t f n) (a.lower_count _ _ _)
  | .or a b, t, f, n => Nat.le_trans (b.lower_count t f n) (a.lower_count _ _ _)

theorem C.lower_run {S : Runtime} {N₀ N : Nat} {m : GuestMem} {Rt Rf : Res} : ∀ (c : C) (t f : T) (n : Nat) (D : List Den) (e' : Env), c.under N = true → N ≤ n →
    (∀ e1, (∀ y, y < n → e1 y = e' y) → t.run S N₀ D e1 m = Rt) → (∀ e1, (∀ y, y < n → e1 y = e' y) → f.run S N₀ D e1 m = Rf) →
    (c.lower t f n).1.run S N₀ D e' m = (c.eval e' m).elim .fail fun b => if b then Rt else Rf
  | .cmp op a b, t, f, n, D, e', u, hn, ht, hf => by
    simp only [C.under, Bool.and_eq_true] at u
    refine Eq.trans (two_ok a.lower_run b.lower_run u.1 u.2 hn (t := .ite ⟨op, a.atom n, b.atom (n + 1)⟩ t f)
      (R := fun va vb => if evalJcc64 op va vb then Rt else Rf) fun va vb e1 _ _ h1 h2 h3 => ?_) ?_
    · by_cases c : evalJcc64 op va vb = true
      · rw [run_t (by rw [cv h2 h3]; exact c), ite_eq_left c]; exact ht e1 h1
      · rw [run_f (by rw [cv h2 h3]; exact c), ite_eq_right c]; exact hf e1 h1
    · simp only [C.eval]
      cases a.eval e' m with
      | none => rfl
      | some va => cases b.eval e' m <;> rfl
  | .and a b, t, f, n, D, e', u, hn, ht, hf => by
    simp only [C.under, Bool.and_eq_true] at u
    have c := b.lower_count t f n
    have same : ∀ e1 : Env, (∀ y, y < (b.lower t f n).2 → e1 y = e' y) → ∀ y, y < n → e1 y = e' y := fun e1 h y hy => h y (Nat.lt_of_lt_of_le hy c)
    refine Eq.trans (a.lower_run (b.lower t f n).1 f (b.lower t f n).2 D e' u.1 (Nat.le_trans hn c) (Rt := (b.eval e' m).elim .fail fun b => if b then Rt else Rf)
      (fun (e1 : Env) h => ?_) fun e1 h => hf e1 (same e1 h)) ?_
    · have s : Same_ N e' e1 := fun y hy => same e1 h y (Nat.lt_of_lt_of_le hy hn)
      rw [← b.eval_same s m u.2]
      exact b.lower_run t f n D e1 u.2 hn (fun e2 g => ht e2 fun y hy => (g y hy).trans (same e1 h y hy)) fun e2 g => hf e2 fun y hy => (g y hy).trans (same e1 h y hy)
    · simp only [C.eval]
      cases a.eval e' m with
      | none => rfl
      | some p => cases p <;> rfl
  | .or a b, t, f, n, D, e', u, hn, ht, hf => by
    simp only [C.under, Bool.and_eq_true] at u
    have c := b.lower_count t f n
    have same : ∀ e1 : Env, (∀ y, y < (b.lower t f n).2 → e1 y = e' y) → ∀ y, y < n → e1 y = e' y := fun e1 h y hy => h y (Nat.lt_of_lt_of_le hy c)
    refine Eq.trans (a.lower_run t (b.lower t f n).1 (b.lower t f n).2 D e' u.1 (Nat.le_trans hn c) (Rf := (b.eval e' m).elim .fail fun b => if b then Rt else Rf)
      (fun e1 h => ht e1 (same e1 h)) fun (e1 : Env) h => ?_) ?_
    · have s : Same_ N e' e1 := fun y hy => same e1 h y (Nat.lt_of_lt_of_le hy hn)
      rw [← b.eval_same s m u.2]
      exact b.lower_run t f n D e1 u.2 hn (fun e2 g => ht e2 fun y hy => (g y hy).trans (same e1 h y hy)) fun e2 g => hf e2 fun y hy => (g y hy).trans (same e1 h y hy)
    · simp only [C.eval]
      cases a.eval e' m with
      | none => rfl
      | some p => cases p <;> rfl

/-! ## Arguments -/

theorem argLower_count : ∀ (as : List E) (i : Var) (k : T) (n : Nat), n ≤ (argLower as i k n).2
  | [], _, _, _ => Nat.le_refl _
  | _ :: as, i, k, n => Nat.le_trans (argLower_count as (i + 1) k n) (E.lower_count _ _ _ _)

theorem argLower_run {S : Runtime} {N₀ N : Nat} {m : GuestMem} {R : List UInt64 → Res} : ∀ (as : List E) (i : Nat) (k : T) (n : Nat) (D : List Den) (e' : Env),
    as.all (E.under N) = true → N ≤ i → i + as.length ≤ n →
    (∀ vs e1, evals e' m as = some vs → (∀ y, y < i → e1 y = e' y) → (∀ j, j < as.length → e1 (i + j) = vs.getD j 0) → vs.length = as.length → k.run S N₀ D e1 m = R vs) →
    (argLower as i k n).1.run S N₀ D e' m = (evals e' m as).elim .fail R
  | [], i, k, n, D, e', _, _, _, h => h [] e' rfl (fun _ _ => rfl) (fun j hj => by simp at hj) rfl
  | a :: as, i, k, n, D, e', u, hi, hn, h => by
    simp only [List.all_cons, Bool.and_eq_true] at u
    simp only [List.length_cons] at hn
    have c := argLower_count as (i + 1) k n
    refine Eq.trans (a.lower_run i (argLower as (i + 1) k n).1 (argLower as (i + 1) k n).2 D e'
      (fun v => (evals e' m as).elim .fail fun vs => R (v :: vs)) u.1 (by omega) fun v e1 h1 h2 h3 => ?_) ?_
    · have s : Same_ N e' e1 := fun y hy => h2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy hi))
      have ev : ∀ l : List E, l.all (E.under N) = true → evals e1 m l = evals e' m l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b l ih =>
          intro u
          simp only [List.all_cons, Bool.and_eq_true] at u
          simp only [evals, E.eval_same s m b u.1, ih u.2]
      rw [← ev as u.2]
      refine argLower_run as (i + 1) k n D e1 u.2 (by omega) (by omega) fun vs e2 g1 g2 g3 g4 => ?_
      refine h (v :: vs) e2 ?_ (fun y hy => ?_) (fun j hj => ?_) (by simp [g4])
      · rw [ev as u.2] at g1; simp only [evals, h1, g1, Option.bind_some, Option.map_some]
      · rw [g2 y (Nat.lt_of_lt_of_le hy (by omega)), h2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt hy)]
      · cases j with
        | zero => rw [Nat.add_zero, g2 i (by omega), h3]; rfl
        | succ j =>
          have := g3 j (by simp only [List.length_cons] at hj; omega)
          rw [show i + (j + 1) = i + 1 + j by omega, this]; rfl
    · simp only [evals]
      cases a.eval e' m with
      | none => rfl
      | some v => cases evals e' m as <;> rfl

theorem argVars_val {e : Env} {n : Nat} {vs : List UInt64} {k : Nat} (h : ∀ j, j < k → e (n + j) = vs.getD j 0) (l : vs.length = k) : (argVars n k).map (Opd.val e) = vs := by
  apply List.ext_getElem
  · simp [argVars, l]
  · intro j h1 h2
    simp only [argVars, List.length_map, List.length_range] at h1
    simp only [argVars, List.map_map, List.getElem_map, List.getElem_range, Function.comp, Opd.val]
    rw [h j h1]; simp [List.getD_eq_getElem?_getD, h2]

/-! ## Statements -/

/-- How a statement's end goes on. -/
def End.on (κ : Env → GuestMem → Res) : End → Res
  | .next e m => κ e m
  | .done r => r

theorem S.lower_count : ∀ (s : S) (k : T) (n : Nat), n ≤ (s.lower k n).2
  | .skip, _, _ => Nat.le_refl _
  | .set _ a, _, _ => a.lower_count _ _ _
  | .st w b o a, k, n => Nat.le_trans (Nat.le_succ n) (a.prep_count n (.ins (.st w b o (a.atom n)) k) (n + 1))
  | .req c _, k, n => by
    simp only [S.lower]; split
    · exact c.lower_count _ _ _
    · exact c.lower_count _ _ _
  | .seq a b, k, n => Nat.le_trans (b.lower_count k n) (a.lower_count _ _)
  | .ite c t f, k, n => share_count fun k => by
    have h1 := t.lower_count k n
    have h2 := f.lower_count k (t.lower k n).2
    simp only
    split
    · exact Nat.le_trans (Nat.le_trans h1 h2) (c.lower_count _ _ _)
    · exact Nat.le_trans (Nat.le_trans h1 h2) (c.lower_count _ _ _)
  | .while c b, k, n => Nat.le_trans (b.lower_count _ n) (c.lower_count _ _ _)
  | .repeat b c, k, n => Nat.le_trans (c.lower_count _ _ n) (b.lower_count _ _)
  | .sys x f as, k, n => Nat.le_trans (Nat.le_add_right n as.length) (argLower_count as n _ _)
  | .accept, _, _ => Nat.le_refl _
  | .reject _, _, _ => Nat.le_refl _

/-- **Statements.** -/
theorem S.lower_run {R : Runtime} (hS : Keeps R) (N₀ : Nat) {N : Nat} : ∀ (s : S) (k : T) (n : Nat) (D : List Den) (κ : Env → GuestMem → Res), s.under N = true → N ≤ n →
    (∀ e e' m, Flat m → Same_ N e e' → k.run R N₀ D e' m = κ e m) →
    ∀ e e' m, Flat m → Same_ N e e' → (s.lower k n).1.run R N₀ D e' m = (s.eval R N₀ e m).on κ
  | .skip, k, n, D, κ, u, hn, h, e, e', m, P, s => h e e' m P s
  | .set x a, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true, decide_eq_true_eq] at u
    have ev := E.eval_same s m a u.2
    refine Eq.trans (a.lower_run x k n D e' (fun v => κ (e.set x v) m) u.2 hn fun v e1 _ h2 h3 => h _ _ m P fun y hy => ?_) ?_
    · by_cases c : y = x
      · subst c; rw [h3, Env.set_self]
      · rw [Env.set_ne _ _ c, h2 y (Nat.lt_of_lt_of_le hy hn) c, s y hy]
    · rw [ev]; simp only [S.eval]; cases a.eval e m <;> rfl
  | .st w b o a, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true, decide_eq_true_eq] at u
    have ev := E.eval_same s m a u.2
    refine Eq.trans (prep_ok (t := .ins (.st w b o (a.atom n)) k) a.lower_run u.2 (Nat.lt_succ_self n) hn (D := D) (e' := e')
      (R := fun v => (m.store w (addr e b o) v).elim .fail fun m => κ e m) fun v e1 _ h2 h3 => ?_) ?_
    · have s1 : Same_ N e e1 := fun y hy => (h2 y (Nat.lt_of_lt_of_le hy (by omega)) (ne_lt (Nat.lt_of_lt_of_le hy hn))).trans (s y hy)
      simp only [T.run, Ins.step, addr, s1 b u.1, h3]
      cases c : m.store w (e b + UInt64.ofNat o) v with
      | none => rfl
      | some m1 => exact h _ _ _ (store_flat P c) s1
    · rw [ev]; simp only [S.eval]
      cases a.eval e m with
      | none => rfl
      | some v => simp only [Option.elim, Option.bind_some]; cases m.store w (addr e b o) v <;> rfl
  | .req c code, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    have ev := C.eval_same s m c u
    have both : ∀ (t : T) (D : List Den), (∀ e1, Same_ N e e1 → t.run R N₀ D e1 m = κ e m) → (c.lower t (.fail code) n).1.run R N₀ D e' m = (S.eval R N₀ (.req c code) e m).on κ := by
      intro t D ht
      refine Eq.trans (c.lower_run t (.fail code) n D e' u hn (fun e1 g => ht e1 fun y hy => (g y (Nat.lt_of_lt_of_le hy hn)).trans (s y hy)) fun _ _ => rfl) ?_
      rw [ev]; simp only [S.eval]
      cases c.eval e m with
      | none => rfl
      | some b => cases b <;> rfl
    simp only [S.lower]
    split
    · exact both k D fun e1 g => h e e1 m P g
    · exact both (.jmp 0) (k.run R N₀ D :: D) fun e1 g => h e e1 m P g
  | .seq a b, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true] at u
    refine Eq.trans (a.lower_run hS N₀ (b.lower k n).1 (b.lower k n).2 D (fun e m => (b.eval R N₀ e m).on κ) u.1 (Nat.le_trans hn (b.lower_count k n))
      (fun e e' m P s => b.lower_run hS N₀ k n D κ u.2 hn h e e' m P s) e e' m P s) ?_
    simp only [S.eval]
    cases a.eval R N₀ e m <;> rfl
  | .ite c t f, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true] at u
    obtain ⟨⟨u1, u2⟩, u3⟩ := u
    have ev := C.eval_same s m c u1
    refine share_run fun k0 D0 hk => ?_
    have h0 : ∀ e e' m, Flat m → Same_ N e e' → k0.run R N₀ D0 e' m = κ e m := fun e e' m P s => (hk e' m).trans (h e e' m P s)
    have it := fun e1 (g : Same_ N e e1) => t.lower_run hS N₀ k0 n D0 κ u2 hn h0 e e1 m P g
    have hn2 := Nat.le_trans hn (t.lower_count k0 n)
    have if_ := fun e1 (g : Same_ N e e1) => f.lower_run hS N₀ k0 (t.lower k0 n).2 D0 κ u3 hn2 h0 e e1 m P g
    have hn3 := Nat.le_trans hn2 (f.lower_count k0 (t.lower k0 n).2)
    have fin : (c.eval e m).elim Res.fail (fun b => if b then (t.eval R N₀ e m).on κ else (f.eval R N₀ e m).on κ) = (S.eval R N₀ (.ite c t f) e m).on κ := by
      simp only [S.eval]
      cases c.eval e m with
      | none => rfl
      | some b => cases b <;> rfl
    have ext_ : ∀ e1, (∀ y, y < (f.lower k0 (t.lower k0 n).2).2 → e1 y = e' y) → Same_ N e e1 := fun e1 g y hy => (g y (Nat.lt_of_lt_of_le hy hn3)).trans (s y hy)
    simp only
    split
    · refine Eq.trans (c.lower_run _ _ _ D0 e' u1 hn3 (fun e1 g => it e1 (ext_ e1 g)) fun e1 g => if_ e1 (ext_ e1 g)) ?_
      rw [ev]; exact fin
    · have lifted : ((t.lower k0 n).1.lift 0).run R N₀ ((f.lower k0 (t.lower k0 n).2).1.run R N₀ D0 :: D0) = (t.lower k0 n).1.run R N₀ D0 := T.lift_run R N₀ _ [] D0 _
      show (c.lower (.jmp 0) (.jmp 1) _).1.run R N₀ (((t.lower k0 n).1.lift 0).run R N₀ ((f.lower k0 (t.lower k0 n).2).1.run R N₀ D0 :: D0) ::
        (f.lower k0 (t.lower k0 n).2).1.run R N₀ D0 :: D0) e' m = _
      rw [lifted]
      refine Eq.trans (c.lower_run _ _ _ _ e' u1 hn3 (fun e1 g => it e1 (ext_ e1 g)) fun e1 g => if_ e1 (ext_ e1 g)) ?_
      rw [ev]; exact fin
  | .while c b, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true] at u
    have hn2 := Nat.le_trans hn (b.lower_count (.jmp 0) n)
    have all : ∀ i e e' m, Flat m → Same_ N e e' →
        rounds (fun x => (T.join (b.lower (.jmp 0) n).1 (c.lower (.jmp 0) (.jmp 2) (b.lower (.jmp 0) n).2).1).run R N₀ (x :: k.run R N₀ D :: D)) i e' m =
        (turns (fun again e m => match c.eval e m with
          | some true => (match b.eval R N₀ e m with | .next e m => again e m | r => r)
          | some false => .next e m
          | none => .done .fail) i e m).on κ := by
      intro i
      induction i with
      | zero => intros; rfl
      | succ i ih =>
        intro e e' m P s
        have ev := C.eval_same s m c u.1
        show (c.lower (.jmp 0) (.jmp 2) _).1.run R N₀ (_ :: _ :: k.run R N₀ D :: D) e' m = _
        have ext_ : ∀ e1, (∀ y, y < (b.lower (.jmp 0) n).2 → e1 y = e' y) → Same_ N e e1 := fun e1 g y hy => (g y (Nat.lt_of_lt_of_le hy hn2)).trans (s y hy)
        refine Eq.trans (c.lower_run (.jmp 0) (.jmp 2) _ _ e' u.1 hn2
          (fun e1 g => b.lower_run hS N₀ (.jmp 0) n
            (rounds (fun x => (T.join (b.lower (.jmp 0) n).1 (c.lower (.jmp 0) (.jmp 2) (b.lower (.jmp 0) n).2).1).run R N₀ (x :: k.run R N₀ D :: D)) i :: k.run R N₀ D :: D)
            (fun e m => (turns (fun again e m => match c.eval e m with
              | some true => (match b.eval R N₀ e m with | .next e m => again e m | r => r)
              | some false => .next e m
              | none => .done .fail) i e m).on κ) u.2 hn (fun e e' m P s => ih e e' m P s) e e1 m P (ext_ e1 g))
          (fun e1 g => h e e1 m P (ext_ e1 g))) ?_
        rw [ev]
        simp only [turns]
        cases c.eval e m with
        | none => rfl
        | some q => cases q with
          | false => rfl
          | true => simp only [Option.elim, ite_true]; cases b.eval R N₀ e m <;> rfl
    exact all N₀ e e' m P s
  | .repeat b c, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true] at u
    have hn2 := Nat.le_trans hn (c.lower_count (.jmp 0) (.jmp 1) n)
    have all : ∀ i e e' m, Flat m → Same_ N e e' →
        rounds (fun x => (b.lower (c.lower (.jmp 0) (.jmp 1) n).1 (c.lower (.jmp 0) (.jmp 1) n).2).1.run R N₀ (x :: k.run R N₀ D :: D)) i e' m =
        (turns (fun again e m => match b.eval R N₀ e m with
          | .next e m => (match c.eval e m with
            | some true => again e m
            | some false => .next e m
            | none => .done .fail)
          | r => r) i e m).on κ := by
      intro i
      induction i with
      | zero => intros; rfl
      | succ i ih =>
        intro e e' m P s
        refine Eq.trans (b.lower_run hS N₀ (c.lower (.jmp 0) (.jmp 1) n).1 _ _ (fun e m => (c.eval e m).elim .fail fun q => if q then
            (turns (fun again e m => match b.eval R N₀ e m with
              | .next e m => (match c.eval e m with
                | some true => again e m
                | some false => .next e m
                | none => .done .fail)
              | r => r) i e m).on κ else κ e m) u.2 hn2 (fun e e' m P s => ?_) e e' m P s) ?_
        · have ev := C.eval_same s m c u.1
          have ext_ : ∀ e1, (∀ y, y < n → e1 y = e' y) → Same_ N e e1 := fun e1 g y hy => (g y (Nat.lt_of_lt_of_le hy hn)).trans (s y hy)
          rw [← ev]
          exact c.lower_run (.jmp 0) (.jmp 1) n _ e' u.1 hn (fun e1 g => ih e e1 m P (ext_ e1 g)) fun e1 g => h e e1 m P (ext_ e1 g)
        · simp only [turns]
          cases b.eval R N₀ e m with
          | done r => rfl
          | next e1 m1 =>
            simp only [End.on]
            cases c.eval e1 m1 with
            | none => rfl
            | some q => cases q <;> rfl
    exact all N₀ e e' m P s
  | .sys x f as, k, n, D, κ, u, hn, h, e, e', m, P, s => by
    simp only [S.under, Bool.and_eq_true, decide_eq_true_eq] at u
    have ev : ∀ l : List E, l.all (E.under N) = true → evals e' m l = evals e m l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b l ih =>
        intro u
        simp only [List.all_cons, Bool.and_eq_true] at u
        simp only [evals, E.eval_same s m b u.1, ih u.2]
    refine Eq.trans (argLower_run as n (.ins (.sys x f (argVars n as.length)) k) (n + as.length) D e' u.2 hn (Nat.le_refl _)
      (R := fun vs => (R f vs m).elim .fail fun p => κ (e.set x p.1) p.2) fun vs e1 _ h2 h3 h4 => ?_) ?_
    · simp only [T.run, Ins.step, argVars_val h3 h4]
      cases c : R f vs m with
      | none => rfl
      | some p =>
        obtain ⟨v, m1⟩ := p
        exact h _ _ _ (hS _ _ _ _ _ P c) (Same_.set (fun y hy => (h2 y (Nat.lt_of_lt_of_le hy hn)).trans (s y hy)) x v)
    · rw [ev as u.2]; simp only [S.eval]
      cases evals e m as with
      | none => rfl
      | some vs => simp only [Option.elim, Option.bind_some]; cases R f vs m <;> rfl
  | .accept, k, n, D, κ, u, hn, h, e, e', m, P, s => rfl
  | .reject _, k, n, D, κ, u, hn, h, e, e', m, P, s => rfl

end SolanaLift.Surface
