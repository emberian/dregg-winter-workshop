-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.PlanSound

/-!
# The expansion keeps the meaning, for every plan
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

section
variable {S : Runtime} {N : Nat} {m : GuestMem} {e : Env} {n : Nat} {a b : Opd}

/-- What a checked product gives. -/
def times (a b : UInt64) : Option UInt64 := if a.toNat * b.toNat < 2 ^ 64 then some (a * b) else none

theorem times_eq (a b : UInt64) : times a b = if a.toNat * b.toNat < 2 ^ 64 then some (w (a.toNat * b.toNat)) else none := by
  unfold times
  split
  · rename_i h
    exact congrArg some (UInt64.toNat_inj.mp (by rw [w_nat h, UInt64.toNat_mul, Nat.mod_eq_of_lt h]))
  · rfl

/-- **The checked product**, for every plan. -/
theorem mulCode_ok (ha : a.vars.all (· < n) = true) (hb : b.vars.all (· < n) = true) (x : Var) (p : Plan) :
    Gives S N (mulCode n x a b p) n x e m (times (a.val e) (b.val e)) := by
  have oa := Out.of (e := e) ha; have ob := Out.of (e := e) hb
  have la := lt64 (a.val e); have lb := lt64 (b.val e)
  rw [times_eq]
  generalize (a.val e).toNat = a' at *
  generalize (b.val e).toNat = b' at *
  have gen : Gives S N (mulCode.gen n x a b) n x e m (if a' * b' < 2 ^ 64 then some (w (a' * b')) else none) := by
    unfold mulCode.gen
    by_cases z : a' = 0
    · subst z
      rw [Nat.zero_mul, ite_eq_left (by decide)]
      refine Gives.take_t (by rw [cv (y := w 0) oa.val rfl, eq_iff la (by decide)]) ?_
      exact ⟨e.set x (w 0), fun y h1 _ => Env.set_ne _ _ h1, Env.set_self _ _ _, fun D => rfl⟩
    · refine Gives.take_f (by rw [cv (y := w 0) oa.val rfl, eq_iff la (by decide)]; exact z) ?_
      have a0 : 0 < a' := by omega
      obtain ⟨y, hy⟩ : ∃ z, z = a' * b' % 2 ^ 64 := ⟨_, rfl⟩
      have yl : y < 2 ^ 64 := by omega
      simp only [T.seq, List.foldr_cons, List.foldr_nil]
      refine Gives.after (v := w y) (by rw [oa.val, ob.val, hy]; exact mulM _ _) (Nat.le_refl n) ?_
      have oa1 := oa.set (Nat.le_refl n) (w y); have ob1 := ob.set (Nat.le_refl n) (w y)
      refine Gives.after (v := w (y / a')) (by rw [oa1.val, show (Opd.v n).val (e.set n (w y)) = w y from Env.set_self _ _ _]; exact divE yl la a0) (Nat.le_succ n) ?_
      have ob2 := ob1.set (Nat.le_succ n) (w (y / a'))
      have cc : Cond.val ((e.set n (w y)).set (n + 1) (w (y / a'))) ⟨.ne, .v (n + 1), b⟩ = evalJcc64 .ne (w (y / a')) (w b') :=
        cv (show ((e.set n (w y)).set (n + 1) (w (y / a'))) (n + 1) = _ from Env.set_self _ _ _) ob2.val
      have dl : y / a' < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) yl
      by_cases ov : 2 ^ 64 ≤ a' * b'
      · rw [ite_eq_right (by omega)]
        refine Gives.take_t ?_ fun _ => rfl
        rw [cc, ne_iff dl lb]
        have : y / a' < b' := Nat.div_lt_of_lt_mul (by omega)
        omega
      · have ey : y = a' * b' := by omega
        have ez : y / a' = b' := by rw [ey]; exact Nat.mul_div_cancel_left _ a0
        rw [ite_eq_left (by omega)]
        refine Gives.take_f (o := some _) (by rw [cc, ne_iff dl lb]; omega) ?_
        refine ⟨((e.set n (w y)).set (n + 1) (w (y / a'))).set x (w y), fun v h1 _ => Env.set_ne _ _ h1, by rw [Env.set_self, ey], fun D => ?_⟩
        simp only [T.run, Ins.step, Opd.val]
        rw [Env.set_ne _ _ (ne_lt (Nat.lt_succ_self n)), Env.set_self]
  unfold mulCode
  split
  · split
    · rename_i A B c
      obtain ⟨c1, c2, c3⟩ := c
      refine above oa la c1 gen fun k1 => above ob lb c2 gen fun k2 => ?_
      have pl : a' * b' < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul k1 k2) c3
      rw [ite_eq_left pl]
      refine ⟨e.set x (w (a' * b')), fun y h1 _ => Env.set_ne _ _ h1, Env.set_self _ _ _, fun D => ?_⟩
      simp only [T.run, Ins.step, oa.val, ob.val, mulE, Option.map_some]
    · exact gen
  · exact gen
end

theorem T.expand_count (plan : Nat → Plan) : ∀ (t : T) (n p : Nat), n ≤ (t.expand plan n p).2.1
  | .ins i k, n, p => by
    unfold T.expand
    split
    · exact Nat.le_trans (Nat.le_succ n) (k.expand_count plan _ _)
    · exact k.expand_count plan _ _
    · exact Nat.le_trans (Nat.le_add_right n temps) (k.expand_count plan _ _)
    · exact Nat.le_trans (Nat.le_add_right n temps) (k.expand_count plan _ _)
    · exact k.expand_count plan _ _
    · exact k.expand_count plan _ _
    · exact k.expand_count plan _ _
  | .ite c t e, n, p => Nat.le_trans (t.expand_count plan n p) (e.expand_count plan _ _)
  | .join b k, n, p => Nat.le_trans (k.expand_count plan n p) (b.expand_count plan _ _)
  | .loop b, n, p => b.expand_count plan n p
  | .sure _ k, n, p => k.expand_count plan n p
  | .jmp _, _, _ => Nat.le_refl _
  | .acc _, _, _ => Nat.le_refl _
  | .fail _, _, _ => Nat.le_refl _

theorem all_low {l : List Var} {n n' : Nat} (h : l.all (· < n) = true) (k : n ≤ n') : l.all (· < n') = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun y hy => Nat.lt_of_lt_of_le (h y hy) k

/-- Code that gives a value, where what follows it is reached by a label or stands at its ends. -/
theorem gives_then {S : Runtime} (N₀ : Nat) {N n : Nat} {code k : T} {x : Var} {e e' : Env} {m : GuestMem} {o : Option UInt64} {D : List Den} {R : UInt64 → Res}
    (g : Gives S N₀ code n x e' m o) (hn : N ≤ n) (s : Same_ N e e') (hk : ∀ v e'', Same_ N (e.set x v) e'' → k.run S N₀ D e'' m = R v) (cp : Bool) :
    (if cp then code.graft k 0 else .join k code).run S N₀ D e' m = o.elim .fail R := by
  have run : (if cp then code.graft k 0 else .join k code).run S N₀ D e' m = code.run S N₀ (k.run S N₀ D :: D) e' m := by
    cases cp with
    | true => exact congrFun (congrFun (code.graft_run S N₀ k [] D) e') m
    | false => rfl
  rw [run]
  cases o with
  | none => exact g _
  | some v =>
    obtain ⟨e'', h1, h2, h3⟩ := g
    rw [h3]
    refine hk v e'' fun y hy => ?_
    by_cases c : y = x
    · subst c; rw [h2, Env.set_self]
    · rw [Env.set_ne _ _ c, h1 y c (Nat.lt_of_lt_of_le hy hn), s y hy]

/-- **The expansion.** -/
theorem T.expand_run {S : Runtime} (hS : Keeps S) (N₀ : Nat) (plan : Nat → Plan) {N : Nat} : ∀ (t : T) (n p : Nat) (D D' : List Den), t.under N = true → N ≤ n →
    Even N D D' → ∀ e e' m, Flat m → Same_ N e e' → (t.expand plan n p).1.run S N₀ D' e' m = t.run S N₀ D e m
  | .ins i k, n, p, D, D', u, hn, G, e, e', m, P, s => by
    simp only [T.under, Bool.and_eq_true] at u
    obtain ⟨⟨u1, u2⟩, u3⟩ := u
    have ih := fun n p hn => k.expand_run hS N₀ plan n p D D' u3 hn G
    unfold T.expand
    split
    · -- a checked sum
      rename_i x a b
      simp only [Ins.uses, List.all_append, Bool.and_eq_true] at u1
      have va := s.val u1.1; have vb := s.val u1.2
      have ax : a.val (e'.set n (a.val e + b.val e)) = a.val e := by
        rw [← va]; exact ((Out.of (e := e') (all_low u1.1 hn)).set (Nat.le_refl n) _).val.trans (w_of _)
      have key : (a.val e + b.val e < a.val e) ↔ ¬ (a.val e).toNat + (b.val e).toNat < 2 ^ 64 := by
        have := (a.val e).toNat_lt; have := (b.val e).toNat_lt
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
      simp only [T.run, Ins.step, Op.eval, va, vb, Option.map_some, Cond.val, ax]
      rw [show (Opd.v n).val (e'.set n (a.val e + b.val e)) = a.val e + b.val e from Env.set_self _ _ _]
      by_cases c : (a.val e).toNat + (b.val e).toNat < 2 ^ 64
      · have : evalJcc64 .lt (a.val e + b.val e) (a.val e) = false := by simp only [evalJcc64, decide_eq_false_iff_not]; exact fun h => key.mp h c
        simp only [this, c, Bool.false_eq_true, ite_false, ite_true]
        exact ih _ _ (by omega) _ _ _ P ((s.new hn _).set x _)
      · have : evalJcc64 .lt (a.val e + b.val e) (a.val e) = true := by simp only [evalJcc64, decide_eq_true_eq]; exact key.mpr c
        simp only [this, c, ite_true, ite_false]
    · rename_i x a b
      simp only [Ins.uses, List.all_append, Bool.and_eq_true] at u1
      have va := s.val u1.1; have vb := s.val u1.2
      simp only [T.run, Ins.step, Op.eval, va, vb, Option.map_some, Cond.val]
      by_cases c : (b.val e).toNat ≤ (a.val e).toNat
      · have : evalJcc64 .lt (a.val e) (b.val e) = false := by simp only [evalJcc64, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]; omega
        simp only [this, c, Bool.false_eq_true, ite_false, ite_true]
        exact ih _ _ hn _ _ _ P (s.set x _)
      · have : evalJcc64 .lt (a.val e) (b.val e) = true := by simp only [evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]; omega
        simp only [this, c, ite_true, ite_false]
    · -- a checked product
      rename_i x a b
      simp only [Ins.uses, List.all_append, Bool.and_eq_true] at u1
      have g := mulCode_ok (S := S) (N := N₀) (m := m) (e := e') (all_low u1.1 hn) (all_low u1.2 hn) x (plan p)
      rw [s.val u1.1, s.val u1.2] at g
      have := gives_then (D := D') N₀ g hn s (fun v e'' s' => ih (n + temps) (p + 1) (Nat.le_trans hn (Nat.le_add_right n temps)) (e.set x v) e'' m P s') false
      refine Eq.trans this ?_
      simp only [T.run, Ins.step, times]
      by_cases c : (a.val e).toNat * (b.val e).toNat < 2 ^ 64
      · simp only [c, ite_true, Option.elim]
      · simp only [c, ite_false, Option.elim]
    · rename_i r x a b d
      simp only [Ins.uses, List.all_append, Bool.and_eq_true] at u1
      have g := (plan p).code_ok (S := S) (N := N₀) (m := m) (e := e') (all_low u1.2 hn) r x a b (all_low u1.1.1 hn) (all_low u1.1.2 hn)
      rw [s.val u1.1.1, s.val u1.1.2, s.val u1.2] at g
      have fin : ((mulDiv r (a.val e) (b.val e) (d.val e)).elim .fail fun v => k.run S N₀ D (e.set x v) m) = T.run S N₀ (.ins (.md r x a b d) k) D e m := by
        simp only [T.run, Ins.step]; cases mulDiv r (a.val e) (b.val e) (d.val e) <;> rfl
      rw [← fin]
      have h := fun cp => gives_then (D := D') N₀ g hn s (fun v e'' s' => ih (n + temps) (p + 1) (Nat.le_trans hn (Nat.le_add_right n temps)) (e.set x v) e'' m P s') cp
      simp only
      split
      · exact h true
      · exact h false
    · rename_i x a b
      simp only [Ins.uses, List.all_append, Bool.and_eq_true] at u1
      have va := s.val u1.1; have vb := s.val u1.2
      simp only [T.run, Ins.step, Op.eval, va, vb, Cond.val]
      by_cases c : b.val e = 0
      · have : evalJcc64 .eq (b.val e) ((c64 0).val e') = true := by simp only [evalJcc64, beq_iff_eq]; exact c
        rw [this]; simp only [c, ite_true, Option.map_none]
      · have : evalJcc64 .eq (b.val e) ((c64 0).val e') = false := by simp only [evalJcc64, beq_eq_false_iff_ne]; exact c
        simp only [this, c, Bool.false_eq_true, ite_false, Option.map_some]
        exact ih _ _ hn _ _ _ P (s.set x _)
    · rename_i x a b
      simp only [Ins.uses, List.all_append, Bool.and_eq_true] at u1
      have va := s.val u1.1; have vb := s.val u1.2
      simp only [T.run, Ins.step, Op.eval, va, vb, Cond.val]
      by_cases c : b.val e = 0
      · have : evalJcc64 .eq (b.val e) ((c64 0).val e') = true := by simp only [evalJcc64, beq_iff_eq]; exact c
        rw [this]; simp only [c, ite_true, Option.map_none]
      · have : evalJcc64 .eq (b.val e) ((c64 0).val e') = false := by simp only [evalJcc64, beq_eq_false_iff_ne]; exact c
        simp only [this, c, Bool.false_eq_true, ite_false, Option.map_some]
        exact ih _ _ hn _ _ _ P (s.set x _)
    · -- the rest stay
      simp only [T.run]
      rw [Ins.step_act, Ins.step_act]
      have same : i.act S e' m = i.act S e m := by
        have := (ren_act (S := S) (m := m) (i := i) u1 (f := id) (l := []) (e := e) (e' := e') s (fun c x h => by simp at h)).1
        rw [show (i.ren id).put (putOf []) = i from ?_] at this
        · exact this
        · have r : ∀ a : Opd, a.ren id = a := fun a => by cases a <;> rfl
          have q : ∀ a : Opd, putOf [] a = a := fun a => by cases a <;> rfl
          have l : ∀ as : List Opd, as.map (Opd.ren id) = as := fun as => (List.map_congr_left fun a _ => r a).trans (List.map_id _)
          cases i <;> simp only [Ins.ren, Ins.put, r, q, l, id, ite_self]
      rw [same]
      cases x : i.act S e m with
      | none => rfl
      | some q => exact ih _ _ hn _ _ _ (act_flat hS P x) (s.put _ _)
  | .ite c t f, n, p, D, D', u, hn, G, e, e', m, P, s => by
    simp only [T.under, Bool.and_eq_true, Cond.uses, List.all_append] at u
    simp only [T.expand, T.run, Cond.val, s.val u.1.1.1, s.val u.1.1.2]
    rw [t.expand_run hS N₀ plan n p D D' u.1.2 hn G e e' m P s,
      f.expand_run hS N₀ plan _ _ D D' u.2 (Nat.le_trans hn (t.expand_count plan n p)) G e e' m P s]
    rfl
  | .jmp j, n, p, D, D', u, hn, G, e, e', m, P, s => G j e e' m P s
  | .join b k, n, p, D, D', u, hn, G, e, e', m, P, s => by
    simp only [T.under, Bool.and_eq_true] at u
    simp only [T.expand, T.run]
    refine k.expand_run hS N₀ plan n p _ _ u.2 hn (G.cons fun e e' m P s => ?_) e e' m P s
    exact b.expand_run hS N₀ plan _ _ D D' u.1 (Nat.le_trans hn (k.expand_count plan n p)) G e e' m P s
  | .loop b, n, p, D, D', u, hn, G, e, e', m, P, s => by
    simp only [T.expand, T.run]
    have all : ∀ i e e' m, Flat m → Same_ N e e' →
        rounds (fun x => (b.expand plan n p).1.run S N₀ (x :: D')) i e' m = rounds (fun x => b.run S N₀ (x :: D)) i e m := by
      intro i
      induction i with
      | zero => intros; rfl
      | succ i ih => intro e e' m P s; exact b.expand_run hS N₀ plan n p _ _ u hn (G.cons ih) e e' m P s
    exact all N₀ e e' m P s
  | .sure c k, n, p, D, D', u, hn, G, e, e', m, P, s => by
    simp only [T.under, Bool.and_eq_true, Cond.uses, List.all_append] at u
    simp only [T.expand, T.run, Cond.val, s.val u.1.1, s.val u.1.2]
    rw [k.expand_run hS N₀ plan n p D D' u.2 hn G e e' m P s]
    rfl
  | .acc _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .fail _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl

end SolanaLift.Surface
