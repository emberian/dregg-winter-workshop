-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Expand
import SolanaLift.Surface.Quotient
import SolanaLift.Surface.AgainSound

/-!
# The code of the 128-bit quotients

`wideLow_ok` and `wideHigh_ok`: from its start the code goes to label 0 with the quotient of the integers in `x`.
Every value on the way is `UInt64.ofNat` of a natural number, so a step appends a number to a list (`ext`), and what
the numbers come to is `Quotient`.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

abbrev w (n : Nat) : UInt64 := UInt64.ofNat n

theorem w_nat {n : Nat} (h : n < 2 ^ 64) : (w n).toNat = n := by rw [UInt64.toNat_ofNat']; omega

theorem w_of (x : UInt64) : w x.toNat = x := by apply UInt64.toNat_inj.mp; rw [w_nat x.toNat_lt]

theorem w_eq {a b : Nat} (h : a % 2 ^ 64 = b % 2 ^ 64) : w a = w b := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']; exact h

/-- `e` with the numbers of the list in the variables from `n` on. -/
def ext (e : Env) (n : Nat) (l : List Nat) : Env := fun y => if y < n then e y else match l[y - n]? with | some z => w z | none => e y

theorem ext_nil (e : Env) (n : Nat) : ext e n [] = e := by funext y; simp [ext]

theorem ext_push (e : Env) (n : Nat) (l : List Nat) (z : Nat) : (ext e n l).set (n + l.length) (w z) = ext e n (l ++ [z]) := by
  refine funext fun (y : Nat) => ?_
  simp only [Env.set, ext]
  by_cases h : y = n + l.length
  · subst h
    rw [ite_eq_left rfl, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]; simp
  · rw [ite_eq_right h]
    by_cases c : y < n
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c]
      by_cases k : y - n < l.length
      · rw [List.getElem?_append_left k]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem ext_put (e : Env) (n : Nat) (l : List Nat) (i z : Nat) (hi : i < l.length) : (ext e n l).set (n + i) (w z) = ext e n (l.set i z) := by
  refine funext fun (y : Nat) => ?_
  simp only [Env.set, ext]
  by_cases h : y = n + i
  · subst h
    rw [ite_eq_left rfl, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]; simp [hi]
  · rw [ite_eq_right h]
    by_cases c : y < n
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c, List.getElem?_set_ne (by omega)]

theorem ext_at {e : Env} {n i z : Nat} {l : List Nat} (h : l[i]? = some z) : (Opd.v (n + i)).val (ext e n l) = w z := by
  have c : ¬ n + i < n := by omega
  have k : n + i - n = i := Nat.add_sub_cancel_left _ _
  simp only [Opd.val, ext]
  rw [ite_eq_right c, k, h]

/-- An operand from outside. -/
structure Out (e : Env) (n : Nat) (a : Opd) (z : Nat) : Prop where
  low : a.vars.all (· < n) = true
  val : a.val e = w z

theorem ext_out {e : Env} {n z : Nat} {l : List Nat} {a : Opd} (h : Out e n a z) : a.val (ext e n l) = w z := by
  rw [← h.val]
  cases a with
  | k c => rfl
  | v x =>
    have : x < n := by simpa [Opd.vars] using h.low
    simp only [Opd.val, ext]; exact ite_eq_left this

theorem Out.of {e : Env} {n : Nat} {a : Opd} (h : a.vars.all (· < n) = true) : Out e n a (a.val e).toNat := ⟨h, (w_of _).symm⟩

/-! ## Operations on numbers -/

theorem mulE (x y : Nat) : Op.mul.eval (w x) (w y) = some (w (x * y)) := by simp only [Op.eval, w, UInt64.ofNat_mul]
theorem addE (x y : Nat) : Op.add.eval (w x) (w y) = some (w (x + y)) := by simp only [Op.eval, w, UInt64.ofNat_add]
theorem subE {x y : Nat} (h : y ≤ x) : Op.sub.eval (w x) (w y) = some (w (x - y)) := by
  simp only [Op.eval, Option.some.injEq]
  have : w x = w (x - y) + w y := by rw [w, w, w, ← UInt64.ofNat_add, Nat.sub_add_cancel h]
  rw [this, UInt64.add_sub_cancel]
theorem mulM (x y : Nat) : Op.mul.eval (w x) (w y) = some (w (x * y % 2 ^ 64)) := by rw [mulE]; exact congrArg some (w_eq (Nat.mod_mod _ _).symm)
theorem addM (x y : Nat) : Op.add.eval (w x) (w y) = some (w ((x + y) % 2 ^ 64)) := by rw [addE]; exact congrArg some (w_eq (Nat.mod_mod _ _).symm)
theorem w_pos {y : Nat} (h : 0 < y) (hy : y < 2 ^ 64) : ¬ w y = 0 := fun z => by
  have := congrArg UInt64.toNat z; rw [w_nat hy, show (0 : UInt64).toNat = 0 from rfl] at this; omega
theorem divE {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : 0 < y) : Op.div.eval (w x) (w y) = some (w (x / y)) := by
  simp only [Op.eval, w_pos h hy, ite_false, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, w_nat hx, w_nat hy, w_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
theorem modE {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : 0 < y) : Op.mod.eval (w x) (w y) = some (w (x % y)) := by
  simp only [Op.eval, w_pos h hy, ite_false, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, w_nat hx, w_nat hy, w_nat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]
theorem rshE {x : Nat} (k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) : Op.rsh.eval (w x) (w k) = some (w (x / 2 ^ k)) := by
  simp only [Op.eval, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [shr_nat, w_nat hx, w_nat (by omega), Nat.mod_eq_of_lt hk, w_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
theorem lshE (x : Nat) (k : Nat) (hk : k < 64) : Op.lsh.eval (w x) (w k) = some (w (x * 2 ^ k)) := by
  simp only [Op.eval, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [shl_nat, UInt64.toNat_ofNat', w_nat (by omega), Nat.mod_eq_of_lt hk, UInt64.toNat_ofNat', Nat.mod_mul_mod]
theorem loE {x : Nat} (y : Nat) (hx : x < 2 ^ 64) : Op.lo32.eval (w x) (w y) = some (w (x % 2 ^ 32)) := by
  simp only [Op.eval, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [lo32_nat, w_nat hx, w_nat (by omega)]

/-! ## Steps -/

section
variable {S : Runtime} {N : Nat} {D : List Den} {m : GuestMem} {e : Env} {n : Nat} {l : List Nat}

theorem go {i : Nat} {op : Op} {a b : Opd} {x y z : Nat} {k : T} (ha : a.val (ext e n l) = w x) (hb : b.val (ext e n l) = w y)
    (hv : op.eval (w x) (w y) = some (w z)) (hi : i = l.length) :
    (T.ins (.bin (n + i) op a b) k).run S N D (ext e n l) m = k.run S N D (ext e n (l ++ [z])) m := by
  subst hi
  simp only [T.run, Ins.step, ha, hb, hv, Option.map_some, ext_push]

theorem goMov {i : Nat} {a : Opd} {x : Nat} {k : T} (ha : a.val (ext e n l) = w x) (hi : i = l.length) :
    (T.ins (.mov (n + i) a) k).run S N D (ext e n l) m = k.run S N D (ext e n (l ++ [x])) m := by
  subst hi
  simp only [T.run, Ins.step, ha, ext_push]

/-- An operation into a variable of the list. -/
theorem goPut {i : Nat} {op : Op} {a b : Opd} {x y z : Nat} {k : T} (ha : a.val (ext e n l) = w x) (hb : b.val (ext e n l) = w y)
    (hv : op.eval (w x) (w y) = some (w z)) (hi : i < l.length) :
    (T.ins (.bin (n + i) op a b) k).run S N D (ext e n l) m = k.run S N D (ext e n (l.set i z)) m := by
  simp only [T.run, Ins.step, ha, hb, hv, Option.map_some, ext_put e n l i z hi]

/-- The last operation, into `x`. -/
theorem goLast {op : Op} {a b : Opd} {t x y z : Nat} {k : T} (ha : a.val (ext e n l) = w x) (hb : b.val (ext e n l) = w y)
    (hv : op.eval (w x) (w y) = some (w z)) :
    (T.ins (.bin t op a b) k).run S N D (ext e n l) m = k.run S N D ((ext e n l).set t (w z)) m := by
  simp only [T.run, Ins.step, ha, hb, hv, Option.map_some]
end

theorem ge_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (evalJcc64 .ge (w x) (w y) = true) = (y ≤ x) := by
  simp only [evalJcc64, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, w_nat hx, w_nat hy]
theorem lt_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (evalJcc64 .lt (w x) (w y) = true) = (x < y) := by
  simp only [evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, w_nat hx, w_nat hy]
theorem le_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (evalJcc64 .le (w x) (w y) = true) = (x ≤ y) := by
  simp only [evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le, w_nat hx, w_nat hy]
theorem gt_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (evalJcc64 .gt (w x) (w y) = true) = (y < x) := by
  simp only [evalJcc64, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, w_nat hx, w_nat hy]
theorem w_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : w x = w y ↔ x = y := by
  rw [← UInt64.toNat_inj, w_nat hx, w_nat hy]
theorem eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (evalJcc64 .eq (w x) (w y) = true) = (x = y) := by
  simp only [evalJcc64, beq_iff_eq, w_inj hx hy]
theorem ne_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (evalJcc64 .ne (w x) (w y) = true) = (x ≠ y) := by
  simp only [evalJcc64, bne_iff_ne, ne_eq, w_inj hx hy]

/-- From `e` the code goes to label 0, with `v` in `x`, and the variables below `n` as they were. -/
def Ends (S : Runtime) (N : Nat) (t : T) (n x : Nat) (e : Env) (m : GuestMem) (v : UInt64) : Prop :=
  ∃ e', (∀ y, y ≠ x → y < n → e' y = e y) ∧ e' x = v ∧ ∀ D, t.run S N D e m = (D.getD 0 fun _ _ => .fail) e' m

/-- What `mulDiv` gives, on numbers. -/
def quot (r : Round) (a b d : Nat) : Nat := match r with | .down => a * b / d | .up => (a * b + (d - 1)) / d

theorem ext_low {e : Env} {n y : Nat} {l : List Nat} (h : y < n) : ext e n l y = e y := by simp only [ext]; exact ite_eq_left h

theorem k_val (z : Nat) (e : Env) : (Opd.k (w z)).val e = w z := rfl

attribute [local irreducible] ext Opd.val

theorem nm {op : Op} {x y : UInt64} {z z' : Nat} (h : z = z') (k : op.eval x y = some (w z')) : op.eval x y = some (w z) := h ▸ k

/-- An operand: a variable of the list, one from outside, or a constant. -/
macro "opd" : tactic => `(tactic| first | exact k_val _ _ | exact ext_at rfl | exact ext_out (by assumption))

macro "step " t:term : tactic => `(tactic| (refine Eq.trans (go (by opd) (by opd) $t rfl) ?_; simp only [List.cons_append, List.nil_append]))

theorem ends_set {S : Runtime} {N : Nat} {t : T} {n x : Nat} {e : Env} {m : GuestMem} {l : List Nat} {v : UInt64}
    (h : ∀ D, t.run S N D e m = (T.jmp 0).run S N D ((ext e n l).set x v) m) : Ends S N t n x e m v :=
  ⟨(ext e n l).set x v, fun y h1 h2 => by rw [Env.set_ne _ _ h1]; exact ext_low h2, Env.set_self _ _ _, h⟩

theorem quot_le {r : Round} {a b d : Nat} (h0 : 0 < d) (ha : a ≤ d) : quot r a b d ≤ b := by
  have h : a * b ≤ d * b := Nat.mul_le_mul_right _ ha
  cases r with
  | down => exact Nat.div_le_of_le_mul h
  | up =>
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_succ]; omega

section
variable {S : Runtime} {N : Nat} {m : GuestMem} {e : Env} {n : Nat} {a b d : Opd} {a' b' d' : Nat} (ha : Out e n a a') (hb : Out e n b b') (hd : Out e n d d')
  (lb : b' < 2 ^ 64) (le : a' ≤ d') (h0 : 0 < d')
include ha hb hd lb le h0

set_option maxHeartbeats 4000000 in
theorem wideLow_ok (r : Round) (x : Var) (ld : d' < 2 ^ 59) : Ends S N (wideLow n r x a b d) n x e m (w (quot r a' b' d')) := by
  -- a name for each number
  obtain ⟨ab, hab⟩ : ∃ z, z = a' * b' := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ z, z = (2 ^ 62 - 1) / d' := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ z, z = M * d' := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ z, z = M * a' := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ z, z = E / 2 ^ 30 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ z, z = s0 + 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z, z = A / 2 ^ 30 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ z, z = b' / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨Ah, hAh⟩ : ∃ z, z = A * h := ⟨_, rfl⟩
  obtain ⟨uh, huh⟩ : ∃ z, z = u * h := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = uh / s := ⟨_, rfl⟩
  obtain ⟨qE, hqE⟩ : ∃ z, z = q * E := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ z, z = Ah - qE := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ z, z = R / s := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ z, z = t * 2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = b' % 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨ug, hug⟩ : ∃ z, z = u * g := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ z, z = ug / s := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ z, z = q * 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ z, z = q1 + t4 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ z, z = v1 + p := ⟨_, rfl⟩
  obtain ⟨vd, hvd⟩ : ∃ z, z = v * d' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ z, z = ab - vd := ⟨_, rfl⟩
  have L : E < 2 ^ 62 ∧ A ≤ E ∧ q < 2 ^ 32 ∧ qE ≤ Ah ∧ Ah < qE + 2 ^ 64 ∧ vd ≤ ab ∧ ab + d' < vd + 2 ^ 64 := by
    have := Quotient.low h0 le ld lb
    simp only [← hM, ← hE, ← hA, ← hs0, ← hs, ← hu, ← hh, ← hg, ← hAh, ← huh, ← hug, ← hq, ← hqE, ← hR, ← ht, ← hp, ← hq1, ← hab,
      show t * 4 = t4 from ht4.symm, ← hv1, ← hv, ← hvd] at this
    exact this
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := L
  have ld' : d' < 2 ^ 64 := Nat.lt_trans ld (by decide)
  have b1 : E < 2 ^ 64 := by omega
  have b2 : A < 2 ^ 64 := by omega
  have b3 : s < 2 ^ 64 := by omega
  have p3 : 0 < s := by omega
  have b4 : u < 2 ^ 32 := by omega
  have b5 : h < 2 ^ 32 := by omega
  have b6 : g < 2 ^ 32 := by omega
  have b7 : uh < 2 ^ 64 := by have := Nat.mul_le_mul (Nat.le_of_lt_succ b4) (Nat.le_of_lt_succ b5); rw [huh]; omega
  have b8 : ug < 2 ^ 64 := by have := Nat.mul_le_mul (Nat.le_of_lt_succ b4) (Nat.le_of_lt_succ b6); rw [hug]; omega
  have b9 : R < 2 ^ 64 := by omega
  have b10 : c < 2 ^ 64 := by omega
  apply ends_set (l := match r with | .down => _ | .up => _)
  intro D
  conv => lhs; rw [← ext_nil e n]
  unfold wideLow
  simp only [T.seq, List.foldr_cons, List.foldr_nil]
  step nm hab (mulE _ _)
  refine Eq.trans (goMov (k_val _ _) rfl) ?_
  simp only [List.cons_append, List.nil_append]
  step nm hM (divE (by decide) ld' h0)
  step nm hE (mulE _ _)
  step nm hA (mulE _ _)
  step nm hs0 (rshE 30 b1 (by decide))
  step nm hs (addE _ _)
  step nm hu (rshE 30 b2 (by decide))
  step nm hh (rshE 32 lb (by decide))
  step nm hAh (mulE _ _)
  step nm huh (mulE _ _)
  step nm hq (divE b7 b3 p3)
  step nm hqE (mulE _ _)
  step nm hR (subE l4)
  step nm ht (divE b9 b3 p3)
  step nm ht4 (lshE _ 2 (by decide))
  step nm hg (loE _ lb)
  step nm hug (mulE _ _)
  step nm hp (divE b8 b3 p3)
  step nm hq1 (lshE _ 32 (by decide))
  step nm hv1 (addE _ _)
  step nm hv (addE _ _)
  step nm hvd (mulE _ _)
  step nm hc (subE l6)
  cases r with
  | down =>
    simp only [T.seq, List.foldr_cons, List.foldr_nil]
    step divE b10 ld' h0
    refine Eq.trans (goLast (z := quot .down a' b' d') (by opd) (by opd) (nm ?_ (addE _ _))) rfl
    have := Quotient.finish (P := ab) (v := v) (c := 0) h0 (by rw [← hvd]; exact l6)
    simp only [Nat.add_zero, ← hvd, ← hc] at this
    rw [quot, ← hab]; exact this.symm
  | up =>
    simp only [T.seq, List.foldr_cons, List.foldr_nil]
    step addE _ _
    step subE (y := 1) (by omega)
    step divE (by omega) ld' h0
    refine Eq.trans (goLast (z := quot .up a' b' d') (by opd) (by opd) (nm ?_ (addE _ _))) rfl
    have := Quotient.finish (P := ab) (v := v) (c := d' - 1) h0 (by rw [← hvd]; exact l6)
    simp only [← hvd, ← hc] at this
    rw [quot, ← hab, show c + d' - 1 = c + (d' - 1) by omega]; exact this.symm

end

end SolanaLift.Surface
