-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Opt
import SolanaLift.Surface.SinkSound

/-!
# What the optimizer's facts say, and that it draws true ones from true ones
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

def Rhs.eval (e : Env) (m : GuestMem) : Rhs → Option UInt64
  | .cp a => some (a.val e)
  | .bin op a b => op.eval (a.val e) (b.val e)
  | .ld w b o => m.load w (addr e b o)

def Fact.True (e : Env) (m : GuestMem) : Fact → Prop
  | .eq x r => r.eval e m = some (e x)
  | .rng x lo hi => lo ≤ (e x).toNat ∧ (e x).toNat ≤ hi
  | .le x y => (e x).toNat ≤ (e y).toNat

def Facts.True (F : Facts) (e : Env) (m : GuestMem) : Prop := ∀ f ∈ F, Fact.True e m f

theorem Facts.True.append {F G : Facts} {e : Env} {m : GuestMem} (h : Facts.True F e m) (k : Facts.True G e m) : Facts.True (F ++ G) e m :=
  fun f hf => (List.mem_append.mp hf).elim (h f) (k f)

theorem Facts.True.cons {F : Facts} {f : Fact} {e : Env} {m : GuestMem} (h : Fact.True e m f) (k : Facts.True F e m) : Facts.True (f :: F) e m :=
  fun g hg => (List.mem_cons.mp hg).elim (fun x => x ▸ h) (k g)

theorem Facts.True.nil {e : Env} {m : GuestMem} : Facts.True [] e m := fun _ h => by cases h

theorem Facts.True.filter {F : Facts} {e : Env} {m : GuestMem} (h : Facts.True F e m) (p : Fact → Bool) : Facts.True (F.filter p) e m :=
  fun f hf => h f (List.mem_filter.mp hf).1

section
variable {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m)
include T

theorem rng_ok (a : Opd) : (F.rng a).1 ≤ (a.val e).toNat ∧ (a.val e).toNat ≤ (F.rng a).2 := by
  cases a with
  | k c => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | v x =>
    have step : ∀ (G : Facts) (p : Nat × Nat), Facts.True G e m → p.1 ≤ (e x).toNat ∧ (e x).toNat ≤ p.2 →
        (G.foldl (rngStep x) p).1 ≤ (e x).toNat ∧ (e x).toNat ≤ (G.foldl (rngStep x) p).2 := by
      intro G
      induction G with
      | nil => intro p _ h; exact h
      | cons f G ih =>
        intro p t h
        refine ih _ (fun g hg => t g (by simp [hg])) ?_
        unfold rngStep
        split
        · rename_i y lo hi
          split
          · rename_i c; subst c
            have := t (.rng y lo hi) (by simp)
            simp only [Fact.True] at this
            simp only; omega
          · exact h
        · exact h
    have := (e x).toNat_lt
    exact step F (0, top) T ⟨Nat.zero_le _, by simp only [top]; omega⟩

theorem leq_ok : ∀ (n : Nat) (a b : Opd), F.leq n a b = true → (a.val e).toNat ≤ (b.val e).toNat := by
  intro n
  induction n with
  | zero =>
    intro a b h
    unfold Facts.leq at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have ra := rng_ok T a; have rb := rng_ok T b
    rcases h with (rfl | h) | h
    · exact Nat.le_refl _
    · omega
    · exact absurd h (by simp)
  | succ n ih =>
    intro a b h
    unfold Facts.leq at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have ra := rng_ok T a; have rb := rng_ok T b
    rcases h with (rfl | h) | h
    · exact Nat.le_refl _
    · omega
    · split at h
      · rename_i n' x hn
        simp only [Nat.succ.injEq] at hn; subst hn
        simp only [List.any_eq_true] at h
        obtain ⟨f, hf, h⟩ := h
        split at h
        · rename_i y z
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          have h1 := T _ hf
          have h2 := ih _ _ h
          simp only [Fact.True, Opd.val] at h1 h2 ⊢
          omega
        · cases h
      · cases h

theorem opd_ok (a : Opd) : (F.opd a).val e = a.val e := by
  cases a with
  | k c => rfl
  | v x =>
    have r := rng_ok T (.v x)
    simp only [Facts.opd]
    split
    · rename_i c
      apply UInt64.toNat_inj.mp
      simp only [Opd.val] at r ⊢
      rw [UInt64.toNat_ofNat']
      have := (e x).toNat_lt
      omega
    · split
      · rename_i y b h
        have k := List.find?_some h
        have hf := T _ (List.mem_of_find?_eq_some h)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at k
        obtain ⟨rfl, _⟩ := k
        simp only [Fact.True, Rhs.eval, Option.some.injEq] at hf
        exact hf
      · rfl

theorem have_ok {r : Rhs} {y : Var} (h : F.have? r = some y) : r.eval e m = some (e y) := by
  unfold Facts.have? at h
  obtain ⟨f, hf, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i x r'
    have t := T _ hf
    simp only [Fact.True] at t
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨c, rfl⟩ := h
    simp only [Bool.or_eq_true, beq_iff_eq] at c
    rcases c with rfl | c
    · exact t
    · split at c
      · rename_i op a b
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨c1, rfl⟩ := c
        rw [← t]; simp only [Rhs.eval]
        cases op <;> simp only [Op.comm, Bool.false_eq_true] at c1 <;>
          simp only [Op.eval, UInt64.add_comm (a.val e), UInt64.mul_comm (a.val e), UInt64.and_comm (a.val e), UInt64.or_comm (a.val e), UInt64.xor_comm (a.val e)]
      · cases c
  · cases h
end

/-! ## Bounds -/

theorem shift_small {x : UInt64} (h : x.toNat < 64) : (x &&& 63).toNat = x.toNat := by
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem shr_nat (a b : UInt64) : (a >>> (b &&& 63)).toNat = a.toNat / 2 ^ (b.toNat % 64) := by
  have : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [UInt64.toNat_shiftRight, this, Nat.mod_mod, Nat.shiftRight_eq_div_pow]

theorem shl_nat (a b : UInt64) : (a <<< (b &&& 63)).toNat = a.toNat * 2 ^ (b.toNat % 64) % 2 ^ 64 := by
  have : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [UInt64.toNat_shiftLeft, this, Nat.mod_mod, Nat.shiftLeft_eq]

theorem lo32_nat (a : UInt64) : (a &&& 0xffffffff).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem div_zero {b : UInt64} (h : ¬ b = 0) : 0 < b.toNat := by
  rcases Nat.eq_zero_or_pos b.toNat with z | p
  · exact absurd (UInt64.toNat_inj.mp z) h
  · exact p

section
variable {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m)
include T

theorem bin_ok {op : Op} {a b : Opd} {v : UInt64} (h : op.eval (a.val e) (b.val e) = some v) :
    (F.bin op a b).1 ≤ v.toNat ∧ v.toNat ≤ (F.bin op a b).2 := by
  obtain ⟨a1, a2⟩ := rng_ok T a
  obtain ⟨b1, b2⟩ := rng_ok T b
  have lt := v.toNat_lt
  have any : 0 ≤ v.toNat ∧ v.toNat ≤ top := ⟨Nat.zero_le _, by simp only [top]; omega⟩
  have la := (a.val e).toNat_lt; have lb := (b.val e).toNat_lt
  cases op <;> simp only [Op.eval, Option.some.injEq] at h <;> simp only [Facts.bin]
  · subst h; split
    · rename_i c; simp only [top] at c; rw [UInt64.toNat_add]; omega
    · exact any
  · subst h; split
    · rename_i c
      have l := leq_ok T 2 b a c
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr l)]; simp only; omega
    · exact any
  · subst h; split
    · rename_i c; simp only [top] at c
      have h1 := Nat.mul_le_mul a1 b1; have h2 := Nat.mul_le_mul a2 b2
      rw [UInt64.toNat_mul]; simp only
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨h1, h2⟩
    · exact any
  · split at h
    · cases h
    · rename_i nz
      simp only [Option.some.injEq] at h; subst h
      have p := div_zero nz
      rw [UInt64.toNat_div]
      constructor
      · exact Nat.div_le_div a1 b2 (by omega)
      · exact Nat.div_le_div a2 (by omega) (by omega)
  · split at h
    · cases h
    · rename_i nz
      simp only [Option.some.injEq] at h; subst h
      have p := div_zero nz
      rw [UInt64.toNat_mod]
      have h1 := Nat.mod_lt (a.val e).toNat p
      have h2 := Nat.mod_le (a.val e).toNat (b.val e).toNat
      refine ⟨Nat.zero_le _, ?_⟩
      split <;> omega
  · subst h
    have h1 := Nat.and_le_left (n := (a.val e).toNat) (m := (b.val e).toNat)
    have h2 := Nat.and_le_right (n := (a.val e).toNat) (m := (b.val e).toNat)
    rw [UInt64.toNat_and]; omega
  · subst h; exact any
  · subst h; exact any
  · subst h; split
    · rename_i c
      obtain ⟨c1, c2, c3⟩ := c
      have eb : (b.val e).toNat = (F.rng b).1 := by omega
      rw [shl_nat, eb, Nat.mod_eq_of_lt c2]; simp only
      have h1 := Nat.mul_le_mul_right (2 ^ (F.rng b).1) a1
      have h2 := Nat.mul_le_mul_right (2 ^ (F.rng b).1) a2
      simp only [top] at c3
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨h1, h2⟩
    · exact any
  · subst h; split
    · rename_i c
      obtain ⟨c1, c2⟩ := c
      have eb : (b.val e).toNat = (F.rng b).1 := by omega
      rw [shr_nat, eb, Nat.mod_eq_of_lt c2]
      exact ⟨Nat.div_le_div_right a1, Nat.div_le_div_right a2⟩
    · rw [shr_nat]
      exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) a2⟩
  · subst h; exact any
  · subst h; rw [lo32_nat]; split
    · rename_i c; rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨a1, a2⟩
    · simp only; omega

theorem simp_ok (op : Op) (a b : Opd) : (F.simp op a b).eval e m = op.eval (a.val e) (b.val e) := by
  obtain ⟨a1, a2⟩ := rng_ok T a
  obtain ⟨b1, b2⟩ := rng_ok T b
  have la := (a.val e).toNat_lt; have lb := (b.val e).toNat_lt
  have zero : ∀ x : UInt64, x.toNat ≤ 0 → x = 0 := fun x h => UInt64.toNat_inj.mp (by simpa using h)
  have one : ∀ x : UInt64, 1 ≤ x.toNat → x.toNat ≤ 1 → x = 1 := fun x h k => UInt64.toNat_inj.mp (by show x.toNat = 1; omega)
  unfold Facts.simp
  simp only
  split
  · rename_i c
    obtain ⟨c1, c2⟩ := c
    -- the operation has a value
    have some_ : ∃ v, op.eval (a.val e) (b.val e) = some v := by
      cases op <;> first | exact ⟨_, rfl⟩ | skip
      · have p := c2 (.inl rfl)
        have nz : ¬ b.val e = 0 := fun z => by rw [z] at b1; have : (0 : UInt64).toNat = 0 := rfl; omega
        exact ⟨_, by simp only [Op.eval, nz, ite_false]; rfl⟩
      · have p := c2 (.inr rfl)
        have nz : ¬ b.val e = 0 := fun z => by rw [z] at b1; have : (0 : UInt64).toNat = 0 := rfl; omega
        exact ⟨_, by simp only [Op.eval, nz, ite_false]; rfl⟩
    obtain ⟨v, hv⟩ := some_
    have r := bin_ok T hv
    have := v.toNat_lt
    rw [hv]; simp only [Rhs.eval, Opd.val, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']; omega
  · cases op <;> simp only
    · split
      · rename_i c; simp only [Rhs.eval, Op.eval]; rw [zero (a.val e) (by omega), UInt64.zero_add]
      · split
        · rename_i c; simp only [Rhs.eval, Op.eval]; rw [zero (b.val e) (by omega), UInt64.add_zero]
        · rfl
    · split
      · rename_i c; simp only [Rhs.eval, Op.eval]; rw [zero (b.val e) (by omega), UInt64.sub_zero]
      · rfl
    · split
      · rename_i c; simp only [Rhs.eval, Op.eval]; rw [one (a.val e) (by omega) (by omega), UInt64.one_mul]
      · split
        · rename_i c; simp only [Rhs.eval, Op.eval]; rw [one (b.val e) (by omega) (by omega), UInt64.mul_one]
        · rfl
    · split
      · rename_i c; simp only [Rhs.eval, Op.eval]; rw [one (b.val e) (by omega) (by omega)]
        simp only [show ¬ (1 : UInt64) = 0 from by decide, ite_false, Option.some.injEq]
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_div, show (1 : UInt64).toNat = 1 from rfl, Nat.div_one]
      · rfl
    · split
      · rename_i c
        have nz : ¬ b.val e = 0 := fun z => by rw [z] at b1; have : (0 : UInt64).toNat = 0 := rfl; omega
        simp only [Rhs.eval, Op.eval, nz, ite_false, Option.some.injEq]
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod, Nat.mod_eq_of_lt (by omega)]
      · rfl
    all_goals first | rfl | skip
    · split
      · rename_i c
        simp only [Rhs.eval, Op.eval, Option.some.injEq]
        apply UInt64.toNat_inj.mp; rw [lo32_nat, Nat.mod_eq_of_lt (by omega)]
      · rfl
end

/-! ## New values -/

theorem val_set {a : Opd} {x : Var} {v : UInt64} {e : Env} (h : x ∉ a.vars) : a.val (e.set x v) = a.val e := by
  cases a with
  | k c => rfl
  | v y => exact Env.set_ne _ _ (by intro c; subst c; exact h (by simp [Opd.vars]))

theorem rhs_set {r : Rhs} {x : Var} {v : UInt64} {e : Env} {m : GuestMem} (h : x ∉ r.vars) : r.eval (e.set x v) m = r.eval e m := by
  cases r with
  | cp a => simp only [Rhs.eval, val_set h]
  | bin op a b =>
    simp only [Rhs.vars, List.mem_append, not_or] at h
    simp only [Rhs.eval, val_set h.1, val_set h.2]
  | ld w b o =>
    simp only [Rhs.vars, List.mem_singleton] at h
    simp only [Rhs.eval, addr]; rw [Env.set_ne _ _ (Ne.symm h)]

theorem fact_set {f : Fact} {x : Var} {v : UInt64} {e : Env} {m : GuestMem} (h : x ∉ f.vars) (t : f.True e m) : f.True (e.set x v) m := by
  cases f with
  | eq y r =>
    simp only [Fact.vars, List.mem_cons, not_or] at h
    simp only [Fact.True] at t ⊢
    rw [rhs_set h.2, Env.set_ne _ _ (Ne.symm h.1)]; exact t
  | rng y lo hi =>
    simp only [Fact.vars, List.mem_singleton] at h
    simp only [Fact.True] at t ⊢; rw [Env.set_ne _ _ (Ne.symm h)]; exact t
  | le y z =>
    simp only [Fact.vars, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [Fact.True] at t ⊢; rw [Env.set_ne _ _ (Ne.symm h.1), Env.set_ne _ _ (Ne.symm h.2)]; exact t

theorem kill_ok {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m) (x : Var) (v : UInt64) : Facts.True (F.kill x) (e.set x v) m := by
  intro f hf
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hf
  exact fact_set (by simpa using h2) (T f h1)

theorem prune_sub {F : Facts} {f : Fact} (h : f ∈ F.prune) : f ∈ F := by
  unfold Facts.prune at h
  split at h
  · exact h
  · simp only [List.mem_append, List.mem_filter] at h
    rcases h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h.1

theorem def_ok {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m) {x : Var} {r : Rhs} {v : UInt64} {lo hi : Nat} {les : List Fact}
    (hr : r.eval e m = some v) (h1 : lo ≤ v.toNat) (h2 : v.toNat ≤ hi) (hl : Facts.True les (e.set x v) m) :
    Facts.True (F.def x r lo hi les) (e.set x v) m := by
  have a : Facts.True (if r.vars.contains x then [] else [.eq x r]) (e.set x v) m := by
    split
    · exact .nil
    · rename_i c
      refine .cons ?_ .nil
      simp only [Fact.True]; rw [rhs_set (by simpa using c), Env.set_self]; exact hr
  have b : Facts.True (if lo = 0 ∧ hi ≥ top then [] else [.rng x lo hi]) (e.set x v) m := by
    split
    · exact .nil
    · refine .cons ?_ .nil; simp only [Fact.True, Env.set_self]; exact ⟨h1, h2⟩
  exact ((a.append b).append hl).append fun f hf => kill_ok T x v f (prune_sub hf)

theorem leOf_ok {x : Var} {a : Opd} {v : UInt64} {e : Env} {m : GuestMem} (h : v.toNat ≤ (a.val e).toNat) : Facts.True (leOf x a) (e.set x v) m := by
  unfold leOf
  split
  · split
    · exact .nil
    · rename_i y c
      refine .cons ?_ .nil; simp only [Fact.True, Env.set_self]; rw [Env.set_ne _ _ c]; exact h
  · exact .nil

theorem geOf_ok {x : Var} {a : Opd} {v : UInt64} {e : Env} {m : GuestMem} (h : (a.val e).toNat ≤ v.toNat) : Facts.True (geOf x a) (e.set x v) m := by
  unfold geOf
  split
  · split
    · exact .nil
    · rename_i y c
      refine .cons ?_ .nil; simp only [Fact.True, Env.set_self]; rw [Env.set_ne _ _ c]; exact h
  · exact .nil

theorem les_ok {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m) {x : Var} {op : Op} {a b : Opd} {v : UInt64}
    (h : op.eval (a.val e) (b.val e) = some v) : Facts.True (F.les x op a b) (e.set x v) m := by
  obtain ⟨a1, a2⟩ := rng_ok T a
  obtain ⟨b1, b2⟩ := rng_ok T b
  cases op <;> simp only [Op.eval, Option.some.injEq] at h <;> simp only [Facts.les] <;> first | exact .nil | skip
  · subst h; split
    · rename_i c; simp only [top] at c
      have s : (a.val e + b.val e).toNat = (a.val e).toNat + (b.val e).toNat := by rw [UInt64.toNat_add]; omega
      exact (geOf_ok (by omega)).append (geOf_ok (by omega))
    · exact .nil
  · subst h; split
    · rename_i c
      have l := leq_ok T 2 b a c
      exact leOf_ok (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr l)]; omega)
    · exact .nil
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      exact leOf_ok (by rw [UInt64.toNat_div]; exact Nat.div_le_self _ _)
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      exact leOf_ok (by rw [UInt64.toNat_mod]; exact Nat.mod_le _ _)
  · subst h
    exact (leOf_ok (by rw [UInt64.toNat_and]; exact Nat.and_le_left)).append (leOf_ok (by rw [UInt64.toNat_and]; exact Nat.and_le_right))
  · subst h; exact leOf_ok (by rw [shr_nat]; exact Nat.div_le_self _ _)
  · subst h; exact leOf_ok (by rw [lo32_nat]; exact Nat.mod_le _ _)

/-- After a store, or a function of the runtime. -/
theorem store_facts {F : Facts} {e : Env} {m m' : GuestMem} (T : Facts.True F e m) (P : Flat m) {w : MemWidth} {b : Var} {o : Nat} {v : UInt64}
    (h : m.store w (addr e b o) v = some m') : Facts.True (F.store w b o) e m' := by
  intro f hf
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hf
  have t := T f h1
  cases f with
  | eq x r =>
    cases r with
    | ld w' b' o' =>
      simp only [decide_eq_true_eq] at h2
      obtain ⟨rfl, d, l1, l2⟩ := h2
      simp only [Fact.True, Rhs.eval] at t ⊢
      have la := load_apart P h (w' := w') (a' := addr e b' o') (apart_of d.symm l1 l2 (store_low P h))
      rw [la]; exact t
    | _ => exact t
  | _ => exact t

theorem noLoads_facts {F : Facts} {e : Env} {m m' : GuestMem} (T : Facts.True F e m) : Facts.True F.noLoads e m' := by
  intro f hf
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hf
  have t := T f h1
  cases f with
  | eq x r => cases r <;> first | exact t | cases h2
  | _ => exact t

theorem same_facts {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m) {x y : Var} (h : e x = e y) : Facts.True (F.same y x) e m := by
  intro f hf
  simp only [Facts.same, List.mem_filterMap] at hf
  obtain ⟨g, hg, k⟩ := hf
  have t := T g hg
  split at k
  · split at k
    · rename_i c; simp only [Option.some.injEq] at k; subst k; subst c; simp only [Fact.True] at t ⊢; rw [h]; exact t
    · cases k
  · split at k
    · rename_i c; simp only [Option.some.injEq] at k; subst k; subst c; simp only [Fact.True] at t ⊢; rw [h]; exact t
    · split at k
      · rename_i c; simp only [Option.some.injEq] at k; subst k; subst c; simp only [Fact.True] at t ⊢; rw [h]; exact t
      · cases k
  · cases k

/-! ## Tests -/

section
variable {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m)
include T

theorem bound_ok {a : Opd} {lo hi : Nat} (h1 : lo ≤ (a.val e).toNat) (h2 : (a.val e).toNat ≤ hi) : Facts.True (F.bound a lo hi) e m := by
  cases a with
  | k c => exact .nil
  | v x =>
    refine .cons ⟨h1, h2⟩ fun f hf => ?_
    simp only [List.mem_filterMap] at hf
    obtain ⟨g, hg, k⟩ := hf
    split at k
    · rename_i y z c
      split at k
      · rename_i cc
        obtain ⟨rfl, c64⟩ := cc
        simp only [Option.some.injEq] at k; subst k
        have t := T _ hg
        simp only [Fact.True, Rhs.eval, Op.eval, Opd.val, Option.some.injEq] at t h1 h2 ⊢
        have s := shr_nat (e z) c
        rw [t, Nat.mod_eq_of_lt c64] at s
        rw [s] at h1 h2
        have p : 0 < 2 ^ c.toNat := Nat.two_pow_pos _
        have d1 := Nat.div_mul_le_self (e z).toNat (2 ^ c.toNat)
        have d2 := Nat.lt_div_mul_add p (a := (e z).toNat)
        have m1 := Nat.mul_le_mul_right (2 ^ c.toNat) h1
        have m2 := Nat.mul_le_mul_right (2 ^ c.toNat) h2
        omega
      · cases k
    · cases k

theorem learnLe_ok {s : Nat} {a b : Opd} (h : (a.val e).toNat + s ≤ (b.val e).toNat) : Facts.True (F.learnLe s a b) e m := by
  obtain ⟨a1, a2⟩ := rng_ok T a
  obtain ⟨b1, b2⟩ := rng_ok T b
  refine (((bound_ok T a1 (by omega)).append (bound_ok T (by omega) b2)).append ?_).append T
  split
  · rename_i x y
    simp only [Opd.val] at h
    refine .cons (by simp only [Fact.True]; omega) fun f hf => ?_
    simp only [List.mem_filterMap] at hf
    obtain ⟨g, hg, k⟩ := hf
    split at k
    · rename_i z p q
      split at k
      · cases k
      · rename_i zy
        have zy : z = y := Classical.byContradiction zy
        subst zy
        have t := T _ hg
        simp only [Fact.True, Rhs.eval, Op.eval, Option.some.injEq] at t
        have lp := (p.val e).toNat_lt; have lq := (q.val e).toNat_lt
        have t' : ((p.val e).toNat + (q.val e).toNat) % 2 ^ 64 = (e z).toNat := by rw [← UInt64.toNat_add, t]
        split at k
        · rename_i c; subst c
          split at k
          · simp only [Option.some.injEq] at k; subst k
            simp only [Fact.True, Opd.val] at *; omega
          · cases k
        · split at k
          · rename_i c; subst c
            split at k
            · simp only [Option.some.injEq] at k; subst k
              simp only [Fact.True, Opd.val] at *; omega
            · cases k
          · cases k
    · cases k
  · exact .nil

theorem outcome_ok {c : Cond} {r : Bool} (h : F.outcome c = some r) : c.val e = r := by
  obtain ⟨op, a, b⟩ := c
  obtain ⟨a1, a2⟩ := rng_ok T a
  obtain ⟨b1, b2⟩ := rng_ok T b
  have eqn : ∀ x y : UInt64, x = y ↔ x.toNat = y.toNat := fun x y => UInt64.toNat_inj.symm
  cases op <;> simp only [Facts.outcome, reduceCtorEq] at h <;> simp only [Cond.val, evalJcc64]
  -- eq, gt, ge, ne, lt, le
  all_goals first
    | (split at h
       · rename_i c; simp only [Option.some.injEq] at h; subst h
         first
           | (rw [show a.val e = b.val e from (eqn _ _).mpr (by omega)]; simp)
           | (simp only [decide_eq_true_eq, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]; omega)
       · split at h
         · rename_i c; simp only [Option.some.injEq] at h; subst h
           first
             | (have ne : ¬ a.val e = b.val e := fun z => by rw [z] at a1 a2; omega
                simp [ne])
             | (have l := leq_ok T 2 _ _ c
                simp only [decide_eq_true_eq, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]; omega)
         · cases h)

theorem learn_ok (c : Cond) : Facts.True (F.learn c (c.val e)) e m := by
  obtain ⟨op, a, b⟩ := c
  obtain ⟨a1, a2⟩ := rng_ok T a
  obtain ⟨b1, b2⟩ := rng_ok T b
  have side : ∀ a b : Opd, a.val e ≠ b.val e → Facts.True (if (F.rng b).1 = (F.rng b).2 then
        if (F.rng a).1 = (F.rng b).1 then F.bound a ((F.rng a).1 + 1) (F.rng a).2
        else if (F.rng a).2 = (F.rng b).1 then F.bound a (F.rng a).1 ((F.rng a).2 - 1) else []
      else []) e m := by
    intro a b h
    have h' : (a.val e).toNat ≠ (b.val e).toNat := fun z => h (UInt64.toNat_inj.mp z)
    obtain ⟨a1, a2⟩ := rng_ok T a
    obtain ⟨b1, b2⟩ := rng_ok T b
    split
    · split
      · exact bound_ok T (by omega) a2
      · split
        · exact bound_ok T a1 (by omega)
        · exact .nil
    · exact .nil
  have lt_ : ∀ x y : UInt64, x < y ↔ x.toNat < y.toNat := fun x y => UInt64.lt_iff_toNat_lt
  have le_ : ∀ x y : UInt64, x ≤ y ↔ x.toNat ≤ y.toNat := fun x y => UInt64.le_iff_toNat_le
  generalize hr : Cond.val e ⟨op, a, b⟩ = r
  cases op <;> cases r <;> simp only [Cond.val, evalJcc64, beq_eq_false_iff_ne, beq_iff_eq, bne_iff_ne, bne_eq_false_iff_eq, ne_eq,
    decide_eq_true_eq, decide_eq_false_iff_not, gt_iff_lt, ge_iff_le, lt_, le_] at hr <;> simp only [Facts.learn] <;>
    first
      | exact T
      | exact ((side a b hr).append (side b a (Ne.symm hr))).append T
      | exact learnLe_ok T (by omega)
      | (refine (((bound_ok T (by rw [hr]; exact b1) (by rw [hr]; exact b2)).append (bound_ok T (by rw [← hr]; exact a1) (by rw [← hr]; exact a2))).append ?_).append T
         split
         · simp only [Opd.val] at hr
           exact .cons (by simp only [Fact.True, hr]; omega) (.cons (by simp only [Fact.True, hr]; omega) .nil)
         · exact .nil)

theorem cond_ok (c : Cond) : (c.opt F).val e = c.val e := by
  obtain ⟨op, a, b⟩ := c
  have ha := opd_ok T a; have hb := opd_ok T b
  simp only [Cond.opt]
  split
  · rename_i p y h1 h2
    rw [h1] at ha; rw [h2] at hb
    simp only [Cond.val, ← ha, ← hb]
    cases op <;> simp only [JmpCond.swap, evalJcc64, gt_iff_lt, ge_iff_le]
    · rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [UInt64.and_comm]
    · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]; exact ⟨Ne.symm, Ne.symm⟩
  · simp only [Cond.val, ha, hb]

theorem gives_ok {f : Fact} (h : F.gives f = true) : f.True e m := by
  unfold Facts.gives at h
  split at h
  · rename_i x lo hi
    simp only [decide_eq_true_eq] at h
    have := rng_ok T (.v x)
    simp only [Opd.val] at this
    simp only [Fact.True]; omega
  · exact T _ (by simpa using h)

theorem meet_ok {Fs : List Facts} (h : F ∈ Fs) : Facts.True (Facts.meet Fs) e m := by
  cases Fs with
  | nil => cases h
  | cons G Fs =>
    intro f hf
    unfold Facts.meet at hf
    simp only at hf
    have := (List.mem_filter.mp hf).2
    exact gives_ok T (List.all_eq_true.mp this F h)
end

end SolanaLift.Surface
