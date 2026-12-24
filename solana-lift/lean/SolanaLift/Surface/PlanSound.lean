-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.HighSound

/-!
# Every plan gives the quotient

`Plan.code_ok` and `mulCode_ok`: whatever the plan, the code gives what `mulDiv` and the checked product say. A plan's
numbers are tested where they are used, and the code goes to `wideAny` where a test fails.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

/-! ## Labels -/

theorem getD_app {α : Type} (l r : List α) (j : Nat) (d : α) : (l ++ r).getD j d = if j < l.length then l.getD j d else r.getD (j - l.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left h]
  · rename_i h; rw [List.getElem?_append_right (by omega)]

theorem T.lift_run (S : Runtime) (N : Nat) : ∀ (t : T) (E D : List Den) (d : Den), (t.lift E.length).run S N (E ++ d :: D) = t.run S N (E ++ D)
  | .ins i k, E, D, d => by simp only [T.lift, T.run, k.lift_run S N E D d]
  | .ite c t f, E, D, d => by simp only [T.lift, T.run, t.lift_run S N E D d, f.lift_run S N E D d]
  | .jmp j, E, D, d => by
    simp only [T.lift, T.run, getD_app]
    by_cases h : j < E.length
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      rw [ite_eq_right (by omega), show j + 1 - E.length = j - E.length + 1 by omega]; rfl
  | .join b k, E, D, d => by
    simp only [T.lift, T.run, b.lift_run S N E D d]
    exact k.lift_run S N (b.run S N (E ++ D) :: E) D d
  | .loop b, E, D, d => by
    simp only [T.lift, T.run]
    congr 1; funext x; exact b.lift_run S N (x :: E) D d
  | .sure c k, E, D, d => by simp only [T.lift, T.run, k.lift_run S N E D d]
  | .acc _, _, _, _ => rfl
  | .fail _, _, _, _ => rfl

theorem T.graft_run (S : Runtime) (N : Nat) : ∀ (t k : T) (E D : List Den), (t.graft k E.length).run S N (E ++ D) = t.run S N (E ++ k.run S N (E ++ D) :: D)
  | .ins i t, k, E, D => by simp only [T.graft, T.run, t.graft_run S N k E D]
  | .ite c t f, k, E, D => by simp only [T.graft, T.run, t.graft_run S N k E D, f.graft_run S N k E D]
  | .jmp j, k, E, D => by
    simp only [T.graft, T.run, getD_app]
    by_cases h : j < E.length
    · simp only [h, ite_true, T.run, getD_app]
    · simp only [h, ite_false]
      by_cases c : j = E.length
      · subst c; simp only [ite_true, Nat.sub_self, List.getD_cons_zero]
      · simp only [c, ite_false, T.run, getD_app]
        rw [ite_eq_right (by omega), show j - E.length = j - 1 - E.length + 1 by omega]; rfl
  | .join b t, k, E, D => by
    simp only [T.graft, T.run, b.graft_run S N k E D]
    have := t.graft_run S N (k.lift 0) (b.run S N (E ++ k.run S N (E ++ D) :: D) :: E) D
    rw [show (k.lift 0).run S N ((b.run S N (E ++ k.run S N (E ++ D) :: D) :: E) ++ D) = k.run S N (E ++ D) from k.lift_run S N [] _ _] at this
    exact this
  | .loop b, k, E, D => by
    simp only [T.graft, T.run]
    congr 1; funext x
    have := b.graft_run S N (k.lift 0) (x :: E) D
    rw [show (k.lift 0).run S N ((x :: E) ++ D) = k.run S N (E ++ D) from k.lift_run S N [] _ _] at this
    exact this
  | .sure c t, k, E, D => by simp only [T.graft, T.run, t.graft_run S N k E D]
  | .acc _, _, _, _ => rfl
  | .fail _, _, _, _ => rfl

/-! ## Results -/

/-- The code gives the value, or refuses where there is none. -/
def Gives (S : Runtime) (N : Nat) (t : T) (n x : Nat) (e : Env) (m : GuestMem) : Option UInt64 → Prop
  | some v => Ends S N t n x e m v
  | none => ∀ D, t.run S N D e m = .fail

section
variable {S : Runtime} {N : Nat} {m : GuestMem} {e : Env} {n : Nat}

theorem Ends.less {t : T} {n' x : Nat} {v : UInt64} (h : Ends S N t n' x e m v) (k : n ≤ n') : Ends S N t n x e m v := by
  obtain ⟨e', a, b, c⟩ := h
  exact ⟨e', fun y h1 h2 => a y h1 (by omega), b, c⟩

theorem Gives.less {t : T} {n' x : Nat} {o : Option UInt64} (h : Gives S N t n' x e m o) (k : n ≤ n') : Gives S N t n x e m o := by
  cases o with
  | none => exact h
  | some v => exact Ends.less h k

theorem Gives.take_t {c : Cond} {t f : T} {x : Nat} {o : Option UInt64} (h : c.val e = true) (k : Gives S N t n x e m o) : Gives S N (.ite c t f) n x e m o := by
  cases o with
  | none => exact fun D => (run_t h).trans (k D)
  | some v => obtain ⟨e', a, b, d⟩ := k; exact ⟨e', a, b, fun D => (run_t h).trans (d D)⟩

theorem Gives.take_f {c : Cond} {t f : T} {x : Nat} {o : Option UInt64} (h : ¬ c.val e = true) (k : Gives S N f n x e m o) : Gives S N (.ite c t f) n x e m o := by
  cases o with
  | none => exact fun D => (run_f h).trans (k D)
  | some v => obtain ⟨e', a, b, d⟩ := k; exact ⟨e', a, b, fun D => (run_f h).trans (d D)⟩

/-- One operation first, whose variable is new. -/
theorem Gives.after {op : Op} {a b : Opd} {i x : Nat} {k : T} {v : UInt64} {o : Option UInt64} (hv : op.eval (a.val e) (b.val e) = some v) (hi : n ≤ i)
    (g : Gives S N k n x (e.set i v) m o) : Gives S N (.ins (.bin i op a b) k) n x e m o := by
  have r : ∀ D, (T.ins (.bin i op a b) k).run S N D e m = k.run S N D (e.set i v) m := fun D => by simp only [T.run, Ins.step, hv, Option.map_some]
  cases o with
  | none => exact fun D => (r D).trans (g D)
  | some w =>
    obtain ⟨e', h1, h2, h3⟩ := g
    exact ⟨e', fun y a1 a2 => by rw [h1 y a1 a2]; exact Env.set_ne _ _ (ne_lt (Nat.lt_of_lt_of_le a2 hi)), h2, fun D => (r D).trans (h3 D)⟩

theorem Out.more {a : Opd} {z n' : Nat} (h : Out e n a z) (k : n ≤ n') : Out e n' a z := by
  refine ⟨?_, h.val⟩
  have := h.low
  simp only [List.all_eq_true, decide_eq_true_eq] at this ⊢
  exact fun y hy => Nat.lt_of_lt_of_le (this y hy) k

theorem Out.set {a : Opd} {z i : Nat} (h : Out e n a z) (hi : n ≤ i) (v : UInt64) : Out (e.set i v) n a z := by
  refine ⟨h.low, ?_⟩
  rw [← h.val]
  cases a with
  | k c => rfl
  | v y =>
    have : y < n := by simpa [Opd.vars] using h.low
    exact Env.set_ne _ _ (ne_lt (Nat.lt_of_lt_of_le this hi))

theorem Out.pass {a : Opd} {z x : Nat} {e' : Env} (h : Out e n a z) (ax : a ≠ .v x) (k : ∀ y, y ≠ x → y < n → e' y = e y) : a.val e' = w z := by
  rw [← h.val]
  cases a with
  | k c => rfl
  | v y =>
    have : y < n := by simpa [Opd.vars] using h.low
    exact k y (fun c => ax (by rw [c])) this

theorem const_out (z : Nat) : Out e n (c64 z) z := ⟨rfl, rfl⟩

/-- A true inequality at the end. -/
theorem sureLe_ok {t : T} {x : Nat} {a : Opd} {z v : Nat} (ha : Out e n a z) (lz : z < 2 ^ 64) (hv : v ≤ z) (h : Ends S N t n x e m (w v)) :
    Ends S N (sureLe x a t) n x e m (w v) := by
  unfold sureLe
  split
  · exact h
  · rename_i ax
    obtain ⟨e', h1, h2, h3⟩ := h
    refine ⟨e', h1, h2, fun D => ?_⟩
    rw [show (t.graft (.sure ⟨.le, .v x, a⟩ (.jmp 0)) 0).run S N D = _ from t.graft_run S N _ [] D]
    have := h3 ((T.sure ⟨.le, .v x, a⟩ (.jmp 0)).run S N D :: D)
    simp only [List.nil_append, List.getD_cons_zero] at this ⊢
    rw [this]
    have c : Cond.val e' ⟨.le, .v x, a⟩ = true := by
      rw [cv (a := .v x) (x := w v) (y := w z) h2 (ha.pass ax h1), le_iff (by omega) lz]; exact hv
    simp only [T.run, c, ite_true]

/-- The same for a constant, where the code stands before the condition. -/
theorem sure_run {x : Nat} {e' : Env} {v z : Nat} (h : e' x = w v) (lz : z < 2 ^ 64) (hv : v ≤ z) (D : List Den) :
    (T.sure ⟨.le, .v x, c64 z⟩ (.jmp 0)).run S N D e' m = (T.jmp 0).run S N D e' m := by
  have c : Cond.val e' ⟨.le, .v x, c64 z⟩ = true := by rw [cv (a := .v x) (x := w v) (y := w z) h rfl, le_iff (by omega) lz]; exact hv
  simp only [T.run, c, ite_true]
end

theorem mulDiv_eq (r : Round) (a b d : UInt64) : mulDiv r a b d =
    if d.toNat = 0 then none else if quot r a.toNat b.toNat d.toNat < 2 ^ 64 then some (w (quot r a.toNat b.toNat d.toNat)) else none := by
  unfold mulDiv quot; cases r <;> rfl

theorem quot_comm (r : Round) (a b d : Nat) : quot r a b d = quot r b a d := by unfold quot; rw [Nat.mul_comm]

theorem mulDiv_comm (r : Round) (a b d : UInt64) : mulDiv r a b d = mulDiv r b a d := by rw [mulDiv_eq, mulDiv_eq, quot_comm]

/-- The quotient of `a` comes out. -/
theorem quot_split (r : Round) {a b d : Nat} (h0 : 0 < d) : quot r a b d = a / d * b + quot r (a % d) b d := by
  cases r with
  | down => have := Quotient.split (a := a) (b := b) (c := 0) h0; simpa [quot] using this
  | up => exact Quotient.split h0

section
variable {S : Runtime} {N : Nat} {m : GuestMem} {e : Env} {n : Nat} {a b d : Opd} {a' b' d' : Nat}

theorem wideLe_ok (ha : Out e n a a') (hb : Out e n b b') (hd : Out e n d d') (lb : b' < 2 ^ 64) (ld' : d' < 2 ^ 64) (le : a' ≤ d') (h0 : 0 < d')
    (r : Round) (x : Var) : Ends S N (wideLe n r x a b d) n x e m (w (quot r a' b' d')) := by
  have ha1 := (ha.set (Nat.le_refl n) (w (2 ^ 59))).more (Nat.le_succ n)
  have hb1 := (hb.set (Nat.le_refl n) (w (2 ^ 59))).more (Nat.le_succ n)
  have hd1 := (hd.set (Nat.le_refl n) (w (2 ^ 59))).more (Nat.le_succ n)
  have c : Cond.val (e.set n (w (2 ^ 59))) ⟨.ge, d, .v n⟩ = evalJcc64 .ge (w d') (w (2 ^ 59)) := cv hd1.val (Env.set_self _ _ _)
  have main : Ends S N (.ite ⟨.ge, d, .v n⟩ (wideHigh (n + 1) r x a b d) (wideLow (n + 38) r x a b d)) (n + 1) x (e.set n (w (2 ^ 59))) m (w (quot r a' b' d')) := by
    by_cases k : 2 ^ 59 ≤ d'
    · exact Gives.take_t (o := some _) (by rw [c, ge_iff ld' (by decide)]; exact k) (wideHigh_ok ha1 hb1 hd1 lb ld' le h0 r x)
    · exact Gives.take_f (o := some _) (by rw [c, ge_iff ld' (by decide)]; exact k)
        ((wideLow_ok (ha1.more (n' := n + 38) (by omega)) (hb1.more (n' := n + 38) (by omega)) (hd1.more (n' := n + 38) (by omega)) lb le h0 r x (by omega)).less (n := n + 1) (by omega))
  obtain ⟨e', h1, h2, h3⟩ := main
  exact ⟨e', fun y a1 a2 => by rw [h1 y a1 (by omega)]; exact Env.set_ne _ _ (ne_lt a2), h2, fun D => h3 D⟩

theorem lt64 (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt

/-- **All operands.** -/
theorem wideAny_ok (ha : a.vars.all (· < n) = true) (hb : b.vars.all (· < n) = true) (hd : d.vars.all (· < n) = true) (r : Round) (x : Var) :
    Gives S N (wideAny n r x a b d) n x e m (mulDiv r (a.val e) (b.val e) (d.val e)) := by
  have oa := Out.of (e := e) ha; have ob := Out.of (e := e) hb; have od := Out.of (e := e) hd
  have la := lt64 (a.val e); have lb := lt64 (b.val e); have ld := lt64 (d.val e)
  rw [mulDiv_eq]
  generalize (a.val e).toNat = a' at *
  generalize (b.val e).toNat = b' at *
  generalize (d.val e).toNat = d' at *
  unfold wideAny
  by_cases z : d' = 0
  · rw [ite_eq_left z]
    exact Gives.take_t (by rw [cv (y := w 0) od.val rfl, eq_iff ld (by decide)]; exact z) fun _ => rfl
  rw [ite_eq_right z]
  have h0 : 0 < d' := by omega
  refine Gives.take_f (by rw [cv (y := w 0) od.val rfl, eq_iff ld (by decide)]; exact z) ?_
  by_cases k1 : a' ≤ d'
  · have q := quot_le (r := r) (b := b') h0 k1
    rw [ite_eq_left (by omega)]
    exact Gives.take_t (by rw [cv oa.val od.val, le_iff la ld]; exact k1) (sureLe_ok ob lb q (wideLe_ok oa ob od lb ld k1 h0 r x))
  refine Gives.take_f (by rw [cv oa.val od.val, le_iff la ld]; exact k1) ?_
  by_cases k2 : b' ≤ d'
  · have q := quot_le (r := r) (b := a') h0 k2
    rw [quot_comm r a' b' d', ite_eq_left (by omega)]
    refine Gives.take_t (by rw [cv ob.val od.val, le_iff lb ld]; exact k2) (sureLe_ok oa la q ?_)
    exact (wideLe_ok (ob.more (Nat.le_add_right n 65)) (oa.more (Nat.le_add_right n 65)) (od.more (Nat.le_add_right n 65)) la ld k2 h0 r x).less (Nat.le_add_right n 65)
  refine Gives.take_f (by rw [cv ob.val od.val, le_iff lb ld]; exact k2) ?_
  -- the quotient of `a` comes out
  have sp := quot_split r (a := a') (b := b') h0
  have ml := Nat.mod_lt a' h0
  obtain ⟨q1, hq1⟩ : ∃ z, z = a' / d' := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ z, z = a' % d' := ⟨_, rfl⟩
  rw [← hq1, ← ha2] at sp; rw [← ha2] at ml
  have q0 : 0 < q1 := by rw [hq1]; exact Nat.div_pos (by omega) h0
  have ql : q1 < 2 ^ 64 := by rw [hq1]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) la
  obtain ⟨y, hy⟩ : ∃ z, z = q1 * b' % 2 ^ 64 := ⟨_, rfl⟩
  have yl : y < 2 ^ 64 := by omega
  obtain ⟨z1, hz1⟩ : ∃ z, z = y / q1 := ⟨_, rfl⟩
  simp only [T.seq, List.foldr_cons, List.foldr_nil]
  have b1 : ∀ i, n ≤ n + i := fun i => Nat.le_add_right n i
  refine Gives.after (v := w q1) (by rw [oa.val, od.val, hq1]; exact divE la ld h0) (b1 130) ?_
  have ob1 := ob.set (b1 130) (w q1); have oa1 := oa.set (b1 130) (w q1); have od1 := od.set (b1 130) (w q1)
  refine Gives.after (v := w y) (by rw [ob1.val, hy, show (Opd.v (n + 130)).val (e.set (n + 130) (w q1)) = w q1 from Env.set_self _ _ _]; exact mulM _ _) (b1 131) ?_
  have ob2 := ob1.set (b1 131) (w y); have oa2 := oa1.set (b1 131) (w y); have od2 := od1.set (b1 131) (w y)
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = (e.set (n + 130) (w q1)).set (n + 131) (w y) := ⟨_, rfl⟩
  have g130 : e2 (n + 130) = w q1 := by rw [he2, Env.set_ne _ _ (ne_lt (by omega)), Env.set_self]
  have g131 : e2 (n + 131) = w y := by rw [he2, Env.set_self]
  rw [← he2] at ob2 oa2 od2 ⊢
  refine Gives.after (v := w z1) (by rw [show (Opd.v (n + 131)).val e2 = w y from g131, show (Opd.v (n + 130)).val e2 = w q1 from g130, hz1]; exact divE yl ql q0) (b1 132) ?_
  have ob3 := ob2.set (b1 132) (w z1); have oa3 := oa2.set (b1 132) (w z1); have od3 := od2.set (b1 132) (w z1)
  have zl : z1 < 2 ^ 64 := by rw [hz1]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) yl
  have cz : Cond.val (e2.set (n + 132) (w z1)) ⟨.ne, .v (n + 132), b⟩ = evalJcc64 .ne (w z1) (w b') := cv (Env.set_self _ _ _) ob3.val
  by_cases ov : 2 ^ 64 ≤ q1 * b'
  · -- too large already
    rw [ite_eq_right (by omega)]
    refine Gives.take_t ?_ fun _ => rfl
    rw [cz, ne_iff zl lb]
    have : z1 < b' := by rw [hz1]; exact Nat.div_lt_of_lt_mul (by omega)
    omega
  · have ey : y = q1 * b' := by omega
    have ez : z1 = b' := by rw [hz1, ey]; exact Nat.mul_div_cancel_left _ q0
    refine Gives.take_f (by rw [cz, ne_iff zl lb]; omega) ?_
    refine Gives.after (v := w a2) (by rw [oa3.val, od3.val, ha2]; exact modE la ld h0) (b1 133) ?_
    have ob4 := ob3.set (b1 133) (w a2); have od4 := od3.set (b1 133) (w a2)
    obtain ⟨e4, he4⟩ : ∃ e4, e4 = (e2.set (n + 132) (w z1)).set (n + 133) (w a2) := ⟨_, rfl⟩
    have g4 : e4 (n + 133) = w a2 := by rw [he4, Env.set_self]
    have g5 : e4 (n + 131) = w y := by rw [he4, Env.set_ne _ _ (ne_lt (by omega)), Env.set_ne _ _ (ne_lt (by omega)), g131]
    rw [← he4] at ob4 od4 ⊢
    have o4 : Out e4 (n + 136) (.v (n + 133)) a2 := ⟨by simp [Opd.vars], g4⟩
    obtain ⟨e5, f1, f2, f3⟩ := wideLe_ok (S := S) (N := N) (m := m) o4 (ob4.more (b1 136)) (od4.more (b1 136)) lb ld (Nat.le_of_lt ml) h0 r (n + 134)
    have f5 : e5 (n + 131) = w y := by rw [f1 _ (ne_lt (by omega)) (by omega), g5]
    have q2 := quot_le (r := r) (b := b') h0 (Nat.le_of_lt ml)
    obtain ⟨y2, hy2⟩ : ∃ z, z = quot r a2 b' d' := ⟨_, rfl⟩
    rw [← hy2] at f2 sp q2
    obtain ⟨s, hs⟩ : ∃ z, z = (y2 + y) % 2 ^ 64 := ⟨_, rfl⟩
    have sl : s < 2 ^ 64 := by omega
    have run1 : ∀ D, (T.join (.ins (.bin (n + 135) .add (.v (n + 134)) (.v (n + 131)))
        (.ite ⟨.lt, .v (n + 135), .v (n + 131)⟩ (.fail 1) (.ins (.mov x (.v (n + 135))) (.jmp 0)))) (wideLe (n + 136) r (n + 134) (.v (n + 133)) b d)).run S N D e4 m =
        (T.ite ⟨.lt, .v (n + 135), .v (n + 131)⟩ (.fail 1) (.ins (.mov x (.v (n + 135))) (.jmp 0))).run S N D (e5.set (n + 135) (w s)) m := by
      intro D
      rw [run_join, f3]
      simp only [List.getD_cons_zero]
      have hv : Op.add.eval ((Opd.v (n + 134)).val e5) ((Opd.v (n + 131)).val e5) = some (w s) := by
        rw [show (Opd.v (n + 134)).val e5 = w y2 from f2, show (Opd.v (n + 131)).val e5 = w y from f5, hs]; exact addM _ _
      simp only [T.run, Ins.step, hv, Option.map_some]
    have c5 : Cond.val (e5.set (n + 135) (w s)) ⟨.lt, .v (n + 135), .v (n + 131)⟩ = evalJcc64 .lt (w s) (w y) :=
      cv (Env.set_self _ _ _) (by show (e5.set (n + 135) (w s)) (n + 131) = w y; rw [Env.set_ne _ _ (ne_lt (by omega)), f5])
    by_cases o2 : 2 ^ 64 ≤ y2 + y
    · rw [ite_eq_right (by omega)]
      intro D
      rw [run1, run_t (by rw [c5, lt_iff sl yl]; omega)]; rfl
    · rw [ite_eq_left (by omega)]
      refine ⟨(e5.set (n + 135) (w s)).set x (w s), fun v h1 h2 => ?_, ?_, fun D => ?_⟩
      · rw [Env.set_ne _ _ h1, Env.set_ne _ _ (ne_lt (by omega)), f1 v (ne_lt (by omega)) (by omega), he4, Env.set_ne _ _ (ne_lt (by omega)),
          Env.set_ne _ _ (ne_lt (by omega)), he2, Env.set_ne _ _ (ne_lt (by omega)), Env.set_ne _ _ (ne_lt (by omega))]
      · rw [Env.set_self]; congr 1; omega
      · rw [run1, run_f (by rw [c5, lt_iff sl yl]; omega)]
        simp only [T.run, Ins.step, Opd.val, Env.set_self]
/-- The variables and numbers of the three operands. -/
theorem operands (ha : a.vars.all (· < n) = true) (hb : b.vars.all (· < n) = true) (hd : d.vars.all (· < n) = true) :
    Out e n a (a.val e).toNat ∧ Out e n b (b.val e).toNat ∧ Out e n d (d.val e).toNat := ⟨.of ha, .of hb, .of hd⟩

theorem all_more {a : Opd} {n n' : Nat} (h : a.vars.all (· < n) = true) (k : n ≤ n') : a.vars.all (· < n') = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun y hy => Nat.lt_of_lt_of_le (h y hy) k

/-- Straight code that ends with a value in `x`, and a true bound on it. -/
theorem ends_sure {t : T} {x : Nat} {l : List Nat} {v z : Nat} (lz : z < 2 ^ 64) (hv : v ≤ z)
    (h : ∀ D, t.run S N D e m = (T.sure ⟨.le, .v x, c64 z⟩ (.jmp 0)).run S N D ((ext e n l).set x (w v)) m) : Ends S N t n x e m (w v) :=
  ends_set (l := l) fun D => (h D).trans (sure_run (Env.set_self _ _ _) lz hv D)

theorem some_quot {r : Round} {a' b' d' : Nat} (h0 : ¬ d' = 0) (h : quot r a' b' d' < 2 ^ 64) :
    (if d' = 0 then none else if quot r a' b' d' < 2 ^ 64 then some (w (quot r a' b' d')) else none) = some (w (quot r a' b' d')) := by
  rw [ite_eq_right h0, ite_eq_left h]

theorem quot_mono {r : Round} {a b A B d L : Nat} (ha : a ≤ A) (hb : b ≤ B) (hL : 0 < L) (hd : L ≤ d) : quot r a b d ≤ (A * B + (L - 1)) / L := by
  have h1 : a * b ≤ A * B := Nat.mul_le_mul ha hb
  obtain ⟨q, hq⟩ : ∃ q, q = (A * B + (L - 1)) / L := ⟨_, rfl⟩
  have h2 : A * B ≤ q * L := by
    have := Nat.lt_mul_div_succ (A * B + (L - 1)) hL
    rw [← hq, Nat.mul_succ] at this; rw [Nat.mul_comm q L]; omega
  have h3 : q * L ≤ q * d := Nat.mul_le_mul_left _ hd
  have h4 : a * b ≤ d * q := by rw [Nat.mul_comm d]; omega
  rw [← hq]
  have d0 : 0 < d := by omega
  cases r with
  | down => exact Nat.div_le_of_le_mul h4
  | up =>
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_succ]; omega

theorem and_mask {x s : Nat} (hx : x < 2 ^ 64) (hs : s < 64) : Op.and.eval (w x) (w (2 ^ s - 1)) = some (w (x % 2 ^ s)) := by
  have p : 2 ^ s - 1 < 2 ^ 64 := by have := Nat.pow_lt_pow_right (a := 2) (by decide) hs; omega
  simp only [Op.eval, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, w_nat hx, w_nat p, Nat.and_two_pow_sub_one_eq_mod, w_nat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]

/-- What is refused, or goes on, where a number is above its bound. -/
theorem above {z B : Nat} {t f : T} {x : Nat} {o : Option UInt64} {a : Opd} (oa : Out e n a z) (la : z < 2 ^ 64) (lB : B < 2 ^ 64)
    (k1 : Gives S N t n x e m o) (k2 : z ≤ B → Gives S N f n x e m o) : Gives S N (.ite ⟨.gt, a, c64 B⟩ t f) n x e m o := by
  by_cases h : B < z
  · exact Gives.take_t (by rw [cv (y := w B) oa.val rfl, gt_iff la lB]; exact h) k1
  · exact Gives.take_f (by rw [cv (y := w B) oa.val rfl, gt_iff la lB]; exact h) (k2 (Nat.le_of_not_lt h))

/-- **Every plan.** -/
theorem Plan.code_ok (hd : d.vars.all (· < n) = true) (r : Round) (x : Var) : ∀ (p : Plan) (a b : Opd), a.vars.all (· < n) = true → b.vars.all (· < n) = true →
    Gives S N (p.code n r x d a b) n x e m (mulDiv r (a.val e) (b.val e) (d.val e))
  | .copy p, a, b, ha, hb => p.code_ok hd r x a b ha hb
  | .swap p, a, b, ha, hb => by rw [mulDiv_comm]; exact p.code_ok hd r x b a hb ha
  | .wide, a, b, ha, hb => wideAny_ok ha hb hd r x
  | .fit A B, a, b, ha, hb => by
    have any := wideAny_ok (S := S) (N := N) (m := m) (e := e) ha hb hd r x
    have any' := (wideAny_ok (S := S) (N := N) (m := m) (e := e) (all_more ha (Nat.le_add_right n 16)) (all_more hb (Nat.le_add_right n 16)) (all_more hd (Nat.le_add_right n 16)) r x).less (Nat.le_add_right n 16)
    unfold Plan.code
    split
    · rename_i c
      obtain ⟨c1, c2, c3⟩ := c
      obtain ⟨oa, ob, od⟩ := operands (e := e) ha hb hd
      have la := lt64 (a.val e); have lb := lt64 (b.val e); have ld := lt64 (d.val e)
      rw [mulDiv_eq] at any' ⊢
      generalize (a.val e).toNat = a' at *
      generalize (b.val e).toNat = b' at *
      generalize (d.val e).toNat = d' at *
      by_cases z : d' = 0
      · rw [ite_eq_left z]
        exact Gives.take_t (by rw [cv (y := w 0) od.val rfl, eq_iff ld (by decide)]; exact z) fun _ => rfl
      refine Gives.take_f (by rw [cv (y := w 0) od.val rfl, eq_iff ld (by decide)]; exact z) (above oa la c1 any' fun k1 => above ob lb c2 any' fun k2 => ?_)
      have h0 : 0 < d' := by omega
      have pl : a' * b' < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul k1 k2) c3
      have dl : a' * b' / d' ≤ a' * b' := Nat.div_le_self _ _
      cases r with
      | down =>
        rw [some_quot z (by show a' * b' / d' < _; omega)]
        apply ends_set
        intro D
        conv => lhs; rw [← ext_nil e n]
        refine Eq.trans (go (i := 0) (ext_out oa) (ext_out ob) (mulE _ _) rfl) ?_
        exact goLast (ext_at (i := 0) rfl) (ext_out od) (divE pl ld h0)
      | up =>
        have cl := Quotient.ceil (P := a' * b') h0
        have q1 : quot .up a' b' d' < 2 ^ 64 := by
          show (a' * b' + (d' - 1)) / d' < _
          rw [cl]; split
          · omega
          · rename_i nz
            have : d' ≠ 1 := fun c => nz (by rw [c]; exact Nat.mod_one _)
            have := Nat.div_le_div_left (a := a' * b') (show 2 ≤ d' by omega) (by decide)
            omega
        rw [some_quot z q1]
        have ml : a' * b' % d' < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) pl
        apply ends_set (l := [a' * b', a' * b' % d', a' * b' / d'])
        intro D
        conv => lhs; rw [← ext_nil e n]
        simp only [T.seq, List.foldr_cons, List.foldr_nil]
        refine Eq.trans (go (i := 0) (ext_out oa) (ext_out ob) (mulE _ _) rfl) ?_
        refine Eq.trans (go (ext_at (i := 0) rfl) (ext_out od) (modE pl ld h0) rfl) ?_
        refine Eq.trans (go (ext_at (i := 0) rfl) (ext_out od) (divE pl ld h0) rfl) ?_
        have c0 := cv (op := .eq) (ext_at (e := e) (n := n) (l := [a' * b', a' * b' % d', a' * b' / d']) (i := 1) rfl) (k_val 0 (ext e n [a' * b', a' * b' % d', a' * b' / d']))
        by_cases t : a' * b' % d' = 0
        · refine Eq.trans (run_t (by rw [show (([] ++ [a' * b']) ++ [a' * b' % d']) ++ [a' * b' / d'] = [a' * b', a' * b' % d', a' * b' / d'] from rfl, c0, eq_iff ml (by decide)]; exact t)) ?_
          simp only [T.run, Ins.step, List.nil_append, List.cons_append]
          rw [ext_at (i := 2) rfl, show quot .up a' b' d' = a' * b' / d' from by show (a' * b' + (d' - 1)) / d' = _; rw [cl, ite_eq_left t]]
        · refine Eq.trans (run_f (by rw [show (([] ++ [a' * b']) ++ [a' * b' % d']) ++ [a' * b' / d'] = [a' * b', a' * b' % d', a' * b' / d'] from rfl, c0, eq_iff ml (by decide)]; exact t)) ?_
          refine Eq.trans (goLast (z := a' * b' / d' + 1) (ext_at (i := 2) rfl) (k_val 1 _) (addE _ _)) ?_
          rw [show quot .up a' b' d' = a' * b' / d' + 1 from by show (a' * b' + (d' - 1)) / d' = _; rw [cl, ite_eq_right t]]
          rfl
    · exact any
  | .split A B L H, a, b, ha, hb => by
    have any := wideAny_ok (S := S) (N := N) (m := m) (e := e) ha hb hd r x
    have any' := (wideAny_ok (S := S) (N := N) (m := m) (e := e) (all_more ha (Nat.le_add_right n 16)) (all_more hb (Nat.le_add_right n 16)) (all_more hd (Nat.le_add_right n 16)) r x).less (Nat.le_add_right n 16)
    unfold Plan.code
    split
    · rename_i c
      obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
      obtain ⟨oa, ob, od⟩ := operands (e := e) ha hb hd
      have la := lt64 (a.val e); have lb := lt64 (b.val e); have ld := lt64 (d.val e)
      rw [mulDiv_eq] at any' ⊢
      generalize (a.val e).toNat = a' at *
      generalize (b.val e).toNat = b' at *
      generalize (d.val e).toNat = d' at *
      by_cases k0 : d' < L
      · exact Gives.take_t (by rw [cv (y := w L) od.val rfl, lt_iff ld (by omega)]; exact k0) any'
      refine Gives.take_f (by rw [cv (y := w L) od.val rfl, lt_iff ld (by omega)]; exact k0) (above od ld c4 any' fun k3 =>
        above oa la c2 any' fun k1 => above ob lb c3 any' fun k2 => ?_)
      have h0 : 0 < d' := by omega
      have qm := quot_mono (r := r) (a := a') (b := b') (d := d') k1 k2 c0 (Nat.le_of_not_lt k0)
      have sp := quot_split r (a := a') (b := b') h0
      have ml := Nat.mod_lt a' h0
      rw [some_quot (by omega) (by omega)]
      obtain ⟨q, hq⟩ : ∃ z, z = a' / d' := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ z, z = a' % d' := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ z, z = q * b' := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ z, z = t * b' := ⟨_, rfl⟩
      have sb : s ≤ H * B := by rw [hs]; exact Nat.mul_le_mul (by omega) k2
      rw [← hq, ← ht, ← hp] at sp
      cases r with
      | down =>
        refine ends_sure (l := [q, t, p, s, s / d']) c6 qm fun D => ?_
        conv => lhs; rw [← ext_nil e n]
        simp only [T.seq, List.foldr_cons, List.foldr_nil]
        step nm hq (divE la ld h0)
        step nm ht (modE la ld h0)
        step nm hp (mulE _ _)
        step nm hs (mulE _ _)
        step divE (by omega) ld h0
        exact goLast (by opd) (by opd) (nm (by rw [sp]; show p + t * b' / d' = _; rw [hs]) (addE _ _))
      | up =>
        refine ends_sure (l := [q, t, p, s, d' - 1, s + (d' - 1), (s + (d' - 1)) / d']) c6 qm fun D => ?_
        conv => lhs; rw [← ext_nil e n]
        simp only [T.seq, List.foldr_cons, List.foldr_nil]
        step nm hq (divE la ld h0)
        step nm ht (modE la ld h0)
        step nm hp (mulE _ _)
        step nm hs (mulE _ _)
        step subE (y := 1) (by omega)
        step addE _ _
        step divE (by omega) ld h0
        exact goLast (by opd) (by opd) (nm (by rw [sp]; show p + (t * b' + (d' - 1)) / d' = _; rw [hs]) (addE _ _))
    · exact any
  | .digits s B H, a, b, ha, hb => by
    have any := wideAny_ok (S := S) (N := N) (m := m) (e := e) ha hb hd r x
    have any' := (wideAny_ok (S := S) (N := N) (m := m) (e := e) (all_more ha (Nat.le_add_right n 16)) (all_more hb (Nat.le_add_right n 16)) (all_more hd (Nat.le_add_right n 16)) r x).less (Nat.le_add_right n 16)
    unfold Plan.code
    split
    · rename_i c
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
      obtain ⟨oa, ob, od⟩ := operands (e := e) ha hb hd
      have la := lt64 (a.val e); have lb := lt64 (b.val e); have ld := lt64 (d.val e)
      rw [mulDiv_eq] at any' ⊢
      generalize (a.val e).toNat = a' at *
      generalize (b.val e).toNat = b' at *
      generalize (d.val e).toNat = d' at *
      by_cases z : d' = 0
      · rw [ite_eq_left z]
        exact Gives.take_t (by rw [cv (y := w 0) od.val rfl, eq_iff ld (by decide)]; exact z) fun _ => rfl
      refine Gives.take_f (by rw [cv (y := w 0) od.val rfl, eq_iff ld (by decide)]; exact z) ?_
      by_cases k0 : d' < a'
      · exact Gives.take_t (by rw [cv oa.val od.val, gt_iff la ld]; exact k0) any'
      refine Gives.take_f (by rw [cv oa.val od.val, gt_iff la ld]; exact k0) (above od ld (by omega) any' fun k3 => ?_)
      have h0 : 0 < d' := by omega
      have ql := quot_le (r := r) (b := b') h0 (Nat.le_of_not_lt k0)
      rw [some_quot z (by omega)]
      have P0 : 0 < 2 ^ s := Nat.two_pow_pos _
      have s64 : s < 64 := by omega
      obtain ⟨K, hK⟩ : ∃ z, z = 2 ^ s := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ z, z = b' / d' := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ z, z = b' % d' := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ z, z = q * a' := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ z, z = t / 2 ^ s := ⟨_, rfl⟩
      obtain ⟨ua, hua⟩ : ∃ z, z = u * a' := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ z, z = t % 2 ^ s := ⟨_, rfl⟩
      obtain ⟨va, hva⟩ : ∃ z, z = v * a' := ⟨_, rfl⟩
      obtain ⟨f, hf⟩ : ∃ z, z = ua / d' := ⟨_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ z, z = ua % d' := ⟨_, rfl⟩
      obtain ⟨g', hg'⟩ : ∃ z, z = g * 2 ^ s := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ z, z = g' + va := ⟨_, rfl⟩
      obtain ⟨f', hf'⟩ : ∃ z, z = f * 2 ^ s := ⟨_, rfl⟩
      have tl : t < d' := by rw [ht]; exact Nat.mod_lt _ h0
      have uH : ua ≤ H / 2 ^ s * H := by rw [hua, hu]; exact Nat.mul_le_mul (Nat.div_le_div_right (by omega)) (by omega)
      have gl : g < d' := by rw [hg]; exact Nat.mod_lt _ h0
      have e1 : g' ≤ H * 2 ^ s := by rw [hg']; exact Nat.mul_le_mul_right _ (by omega)
      have vl : v < 2 ^ s := by rw [hv]; exact Nat.mod_lt _ P0
      have e2 : va ≤ H * 2 ^ s := by rw [hva, Nat.mul_comm]; exact Nat.mul_le_mul (by omega) (by omega)
      have H1 : H ≤ H * 2 ^ s := Nat.le_mul_of_pos_right _ P0
      -- strict, for the denominator and one to be added
      have e3 : g' + 2 ^ s ≤ H * 2 ^ s := by
        rw [hg', ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have e4 : va + d' ≤ 2 ^ s * d' := by
        have h1 : va ≤ v * d' := by rw [hva]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : v * d' + d' ≤ 2 ^ s * d' := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ vl
        omega
      have e5 : 2 ^ s * d' ≤ H * 2 ^ s := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      have yl : y < 2 ^ 64 := by omega
      have yd : y + d' < 2 ^ 64 := by omega
      -- the number
      have sum : ∀ c, (a' * b' + c) / d' = p + (f' + (y + c) / d') := by
        intro c
        have a1 := Quotient.split (a := b') (b := a') (c := c) h0
        rw [← hq, ← ht, ← hp, Nat.mul_comm b' a'] at a1
        have a2 : t * a' + c = ua * 2 ^ s + (va + c) := by
          have : t * a' = ua * 2 ^ s + va := by
            conv => lhs; rw [← Nat.div_add_mod t (2 ^ s), Nat.add_mul, ← hu, ← hv, ← hva]
            rw [hua]; congr 1; ac_rfl
          omega
        have a3 := Quotient.digits (h := ua) (k := 2 ^ s) (l := va + c) h0
        rw [← hf, ← hg, ← hf', ← hg', show g' + (va + c) = y + c by omega] at a3
        rw [a1, a2, a3]
      have fin : ∀ D L v, v ≤ b' → (sureLe x b (.jmp 0)).run S N D ((ext e n L).set x (w v)) m = (T.jmp 0).run S N D ((ext e n L).set x (w v)) m := by
        intro D L v hv
        unfold sureLe
        split
        · rfl
        · rename_i bx
          show (T.sure ⟨.le, .v x, b⟩ (.jmp 0)).run S N D _ m = _
          have cc : Cond.val ((ext e n L).set x (w v)) ⟨.le, .v x, b⟩ = true := by
            rw [cv (e := (ext e n L).set x (w v)) (a := .v x) (x := w v) (y := w b') (show ((ext e n L).set x (w v)) x = w v from Env.set_self _ _ _)
              (ob.pass (e' := (ext e n L).set x (w v)) bx fun y h1 h2 => (Env.set_ne _ _ h1).trans (ext_low h2)), le_iff (by omega) lb]; exact hv
          simp only [T.run, cc, ite_true]
      cases r with
      | down =>
        apply ends_set (l := [q, t, p, u, ua, v, va, f, g, g', y, y / d', f', f' + y / d'])
        intro D
        rw [← fin D _ _ ql]
        conv => lhs; rw [← ext_nil e n]
        simp only [T.seq, List.foldr_cons, List.foldr_nil]
        step nm hq (divE lb ld h0)
        step nm ht (modE lb ld h0)
        step nm hp (mulE _ _)
        step nm hu (rshE s (by omega) s64)
        step nm hua (mulE _ _)
        step nm hv (and_mask (by omega) s64)
        step nm hva (mulE _ _)
        step nm hf (divE (by omega) ld h0)
        step nm hg (modE (by omega) ld h0)
        step nm hg' (lshE _ s s64)
        step nm hy (addE _ _)
        step divE yl ld h0
        step nm hf' (lshE _ s s64)
        step addE _ _
        exact goLast (by opd) (by opd) (nm (by have := sum 0; simpa [quot] using this) (addE _ _))
      | up =>
        apply ends_set (l := [q, t, p, u, ua, v, va, f, g, g', y, y + d', y + d' - 1, (y + d' - 1) / d', f', f' + (y + d' - 1) / d'])
        intro D
        rw [← fin D _ _ ql]
        conv => lhs; rw [← ext_nil e n]
        simp only [T.seq, List.foldr_cons, List.foldr_nil]
        step nm hq (divE lb ld h0)
        step nm ht (modE lb ld h0)
        step nm hp (mulE _ _)
        step nm hu (rshE s (by omega) s64)
        step nm hua (mulE _ _)
        step nm hv (and_mask (by omega) s64)
        step nm hva (mulE _ _)
        step nm hf (divE (by omega) ld h0)
        step nm hg (modE (by omega) ld h0)
        step nm hg' (lshE _ s s64)
        step nm hy (addE _ _)
        step addE _ _
        step subE (y := 1) (by omega)
        step divE (by omega) ld h0
        step nm hf' (lshE _ s s64)
        step addE _ _
        exact goLast (by opd) (by opd) (nm (by have := sum (d' - 1); rw [show y + d' - 1 = y + (d' - 1) by omega]; exact this) (addE _ _))
    · exact any
  | .root s A B, a, b, ha, hb => by
    have any := wideAny_ok (S := S) (N := N) (m := m) (e := e) ha hb hd r x
    have any' := (wideAny_ok (S := S) (N := N) (m := m) (e := e) (all_more ha (Nat.le_add_right n 16)) (all_more hb (Nat.le_add_right n 16)) (all_more hd (Nat.le_add_right n 16)) r x).less (Nat.le_add_right n 16)
    unfold Plan.code
    split
    · rename_i c
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
      obtain ⟨oa, ob, od⟩ := operands (e := e) ha hb hd
      have la := lt64 (a.val e); have lb := lt64 (b.val e); have ld := lt64 (d.val e)
      rw [mulDiv_eq] at any' ⊢
      generalize (a.val e).toNat = a' at *
      generalize (b.val e).toNat = b' at *
      generalize (d.val e).toNat = d' at *
      have ss : s * s < 2 ^ 64 := by have := Nat.mul_le_mul (Nat.le_of_lt_succ c1) (Nat.le_of_lt_succ c1); omega
      by_cases k0 : d' = s * s
      · refine Gives.take_f (by rw [cv (y := w (s * s)) od.val rfl, ne_iff ld ss]; simpa using k0) (above oa la c2 any' fun k1 => above ob lb c3 any' fun k2 => ?_)
        subst k0
        have h0 : 0 < s * s := Nat.mul_pos c0 c0
        have s64 : s < 2 ^ 64 := by omega
        have qm := quot_mono (r := r) (a := a') (b := b') (d := s * s) k1 k2 h0 (Nat.le_refl _)
        rw [some_quot (by omega) (by omega)]
        obtain ⟨y, hy⟩ : ∃ z, z = a' % s := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ z, z = b' % s := ⟨_, rfl⟩
        obtain ⟨p, hp⟩ : ∃ z, z = a' / s := ⟨_, rfl⟩
        obtain ⟨u, hu⟩ : ∃ z, z = b' / s := ⟨_, rfl⟩
        have yl : y < s := by rw [hy]; exact Nat.mod_lt _ c0
        have vl : v < s := by rw [hv]; exact Nat.mod_lt _ c0
        have pA : p ≤ A / s := by rw [hp]; exact Nat.div_le_div_right k1
        have uB : u ≤ B / s := by rw [hu]; exact Nat.div_le_div_right k2
        have yv : y * v ≤ (s - 1) * (s - 1) := Nat.mul_le_mul (by omega) (by omega)
        have ss1 : (s - 1) * (s - 1) + (s - 1) + s = s * s := by
          obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
        have yu : y * u ≤ s * (B / s) := Nat.mul_le_mul (by omega) uB
        have vp : v * p ≤ A / s * s := by rw [Nat.mul_comm]; exact Nat.mul_le_mul pA (by omega)
        -- the first carry is below `s`
        have cr : ∀ g, g ≤ s - 1 → (y * v + g) / s ≤ s := fun g hg => Nat.div_le_of_le_mul (by omega)
        cases r with
        | down =>
          have sq := Quotient.square (a := a') (b := b') (s := s) (c := 0) c0 (.inl rfl)
          simp only [ite_true, Nat.add_zero, ← hy, ← hv, ← hp, ← hu] at sq
          have cr0 := cr 0 (Nat.zero_le _)
          rw [Nat.add_zero] at cr0
          refine ends_sure (l := [y, v, p, u, y * v, y * v / s, y * u, y * v / s + y * u, v * p, y * v / s + y * u + v * p, (y * v / s + y * u + v * p) / s, p * u]) (by
              exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right _ _)) c5) (Nat.div_le_div_right (Nat.mul_le_mul k1 k2)) fun D => ?_
          conv => lhs; rw [← ext_nil e n]
          simp only [T.seq, List.foldr_cons, List.foldr_nil]
          step nm hy (modE la s64 c0)
          step nm hv (modE lb s64 c0)
          step nm hp (divE la s64 c0)
          step nm hu (divE lb s64 c0)
          step mulE _ _
          step divE (by omega) s64 c0
          step mulE _ _
          step addE _ _
          step mulE _ _
          step addE _ _
          step divE (by omega) s64 c0
          step mulE _ _
          exact goLast (by opd) (by opd) (nm (by exact sq) (addE _ _))
        | up =>
          have cr1 := cr (s - 1) (Nat.le_refl _)
          have sq := Quotient.square (a := a') (b := b') (s := s) (c := s * s - 1) c0 (.inr rfl)
          have sq' : (a' * b' + (s * s - 1)) / (s * s) = p * u + (((y * v + (s - 1)) / s + y * u + v * p) + (s - 1)) / s := by
            by_cases one : s = 1
            · subst one
              have y0 : y = 0 := by omega
              have v0 : v = 0 := by omega
              simp only [← hy, ← hv, ← hp, ← hu] at sq
              rw [y0, v0] at sq ⊢
              simpa using sq
            · have : ¬ s * s - 1 = 0 := by
                have : 2 * 2 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
                omega
              simp only [this, ite_false, ← hy, ← hv, ← hp, ← hu] at sq
              exact sq
          refine ends_sure (l := [y, v, p, u, y * v, y * v + (s - 1), (y * v + (s - 1)) / s, y * u, (y * v + (s - 1)) / s + y * u, v * p,
            (y * v + (s - 1)) / s + y * u + v * p, (y * v + (s - 1)) / s + y * u + v * p + (s - 1), ((y * v + (s - 1)) / s + y * u + v * p + (s - 1)) / s, p * u]) c5 qm fun D => ?_
          conv => lhs; rw [← ext_nil e n]
          simp only [T.seq, List.foldr_cons, List.foldr_nil]
          step nm hy (modE la s64 c0)
          step nm hv (modE lb s64 c0)
          step nm hp (divE la s64 c0)
          step nm hu (divE lb s64 c0)
          step mulE _ _
          step addE _ _
          step divE (by omega) s64 c0
          step mulE _ _
          step addE _ _
          step mulE _ _
          step addE _ _
          step addE _ _
          step divE (by omega) s64 c0
          step mulE _ _
          exact goLast (by opd) (by opd) (nm (by exact sq') (addE _ _))
      · exact Gives.take_t (by rw [cv (y := w (s * s)) od.val rfl, ne_iff ld ss]; exact k0) any'
    · exact any
end

end SolanaLift.Surface
