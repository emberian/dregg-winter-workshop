-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.FactSound

/-!
# The optimizer changes no meaning
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

theorem rd_bound (b : ByteArray) (w : MemWidth) (i : Nat) : (rd b w i).toNat ≤ 2 ^ (8 * len w) - 1 := by
  cases w <;> simp only [rd, readRegionBytes, len, MemWidth.bytes, UInt64.reduceToNat]
  · have := (b.get! i).toNat_lt; simp only [UInt8.toNat_toUInt64]; omega
  · have := (readU16LE b i).toNat_lt; simp only [UInt16.toNat_toUInt64]; omega
  · have := (readU32LE b i).toNat_lt; simp only [UInt32.toNat_toUInt64]; omega
  · have := (readU64LE b i).toNat_lt; omega

theorem load_bound {m : GuestMem} (P : Flat m) {w : MemWidth} {a v : UInt64} (h : m.load w a = some v) : v.toNat ≤ 2 ^ (8 * len w) - 1 := by
  rw [load_def P] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact rd_bound _ _ _)
    | cases h

section
variable {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m)
include T

/-- A copy of `a` into `x`. -/
theorem copy_ok {x : Var} {a : Opd} {v : UInt64} (h : a.val e = v) {lo hi : Nat} (h1 : lo ≤ v.toNat) (h2 : v.toNat ≤ hi) :
    Facts.True (F.def x (.cp a) lo hi (leOf x a ++ geOf x a)) (e.set x v) m :=
  def_ok T (by simp only [Rhs.eval, h]) h1 h2 ((leOf_ok (by rw [h]; exact Nat.le_refl _)).append (geOf_ok (by rw [h]; exact Nat.le_refl _)))

theorem copied_ok (a : Opd) : (F.copy a).val e = a.val e := by
  cases a with
  | v x => exact opd_ok T (.v x)
  | k c =>
    unfold Facts.copy
    simp only
    split
    · rfl
    · split
      · rename_i y hy
        have := have_ok T hy
        simp only [Rhs.eval, Option.some.injEq] at this
        exact this.symm
      · rfl

theorem base_ok (b : Var) : e (F.base b) = e b := by
  have := opd_ok T (.v b)
  unfold Facts.base
  split
  · rename_i c h; rw [h] at this; exact this
  · rfl
end

/-- **One instruction**: the same step, and true facts after it. -/
theorem Ins.opt_ok {S : Runtime} (keep : Var → Bool) {F : Facts} {e : Env} {m : GuestMem} (T : Facts.True F e m) (P : Flat m) (i : Ins) :
    (i.opt keep F).1.step S e m = i.step S e m ∧ ∀ e' m', i.step S e m = some (e', m') → Facts.True (i.opt keep F).2 e' m' := by
  -- an instruction of which only its variable is forgotten
  have forget : ∀ x (o : Option UInt64), i.step S e m = o.map (fun v => (e.set x v, m)) →
      ∀ e' m', i.step S e m = some (e', m') → Facts.True (F.kill x) e' m' := by
    intro x o ho e' m' h
    rw [ho] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v, _, rfl, rfl⟩ := h
    exact kill_ok T x v
  cases i with
  | mov x a =>
    simp only [Ins.opt]
    have va := copied_ok T a
    generalize F.copy a = a' at *
    refine ⟨by simp only [Ins.step, va], fun e' m' h => ?_⟩
    simp only [Ins.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have r := rng_ok T a'
    rw [va] at r
    exact copy_ok T va r.1 r.2
  | bin x op a b =>
    have va := opd_ok T a; have vb := opd_ok T b
    simp only [Ins.opt]
    generalize F.opd a = a' at *
    generalize F.opd b = b' at *
    have si := simp_ok T op a' b'
    rw [va, vb] at si
    have bo := fun v (h : op.eval (a.val e) (b.val e) = some v) => bin_ok T (op := op) (a := a') (b := b') (by rw [va, vb]; exact h)
    have lo := fun v (h : op.eval (a.val e) (b.val e) = some v) => les_ok T (x := x) (op := op) (a := a') (b := b') (by rw [va, vb]; exact h)
    split
    · rename_i c hc
      rw [hc] at si
      have vc := opd_ok T c
      simp only [Rhs.eval] at si
      refine ⟨by simp only [Ins.step, ← si, vc, Option.map_some], fun e' m' h => ?_⟩
      simp only [Ins.step, ← si, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨r1, r2⟩ := bo _ si.symm
      exact def_ok T (by simp only [Rhs.eval, vc]) r1 r2
        (((lo _ si.symm).append (leOf_ok (by rw [vc]; exact Nat.le_refl _))).append (geOf_ok (by rw [vc]; exact Nat.le_refl _)))
    · rename_i r nr
      split
      · rename_i y hy
        have hv := have_ok T hy
        have vy : (F.opd (.v y)).val e = e y := opd_ok T (.v y)
        rw [si] at hv
        refine ⟨by simp only [Ins.step, hv, vy, Option.map_some], fun e' m' h => ?_⟩
        simp only [Ins.step, hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨r1, r2⟩ := bo _ hv
        exact def_ok T (by simp only [Rhs.eval, vy]) r1 r2
          (((lo _ hv).append (leOf_ok (by rw [vy]; exact Nat.le_refl _))).append (geOf_ok (by rw [vy]; exact Nat.le_refl _)))
      · refine ⟨?_, fun e' m' h => ?_⟩
        · split
          · rename_i op' p q hr
            rw [hr] at si; simp only [Rhs.eval] at si
            simp only [Ins.step, si]
          · simp only [Ins.step, va, vb]
        · simp only [Ins.step, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨v, hv, rfl, rfl⟩ := h
          obtain ⟨r1, r2⟩ := bo _ hv
          exact def_ok T (by rw [si]; exact hv) r1 r2 (lo _ hv)
  | ld x w b o =>
    simp only [Ins.opt]
    have vb := base_ok T b
    generalize F.base b = b' at *
    have st : Ins.step S e m (.ld x w b' o) = Ins.step S e m (.ld x w b o) := by simp only [Ins.step, addr, vb]
    have fresh : ∀ e' m', Ins.step S e m (.ld x w b o) = some (e', m') → Facts.True (F.def x (.ld w b' o) 0 (2 ^ (8 * w.bytes.toNat) - 1) []) e' m' := by
      intro e' m' h
      simp only [Ins.step, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl⟩ := h
      exact def_ok T (by simp only [Rhs.eval, addr, vb]; exact hv) (Nat.zero_le _) (load_bound P hv) .nil
    split
    · rename_i y hy
      have hv := have_ok T hy
      simp only [Rhs.eval, addr, vb] at hv
      split
      · split
        · exact ⟨st, fresh⟩
        · rename_i c
          simp only [not_or] at c
          refine ⟨st, fun e' m' h => ?_⟩
          simp only [Ins.step, addr, hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have K := kill_ok T x (e y)
          refine .cons ?_ ((same_facts K ?_).append K)
          · simp only [Fact.True, Rhs.eval, addr, Env.set_self]; rw [Env.set_ne _ _ (Ne.symm c.1), vb]; exact hv
          · rw [Env.set_self, Env.set_ne _ _ (Ne.symm c.2)]
      · have vy : (F.opd (.v y)).val e = e y := opd_ok T (.v y)
        refine ⟨by simp only [Ins.step, addr, hv, vy, Option.map_some], fun e' m' h => ?_⟩
        simp only [Ins.step, addr, hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have r := rng_ok T (F.opd (.v y))
        rw [show (F.opd (.v y)).val e = e y from vy] at r
        exact copy_ok T vy r.1 r.2
    · exact ⟨st, fresh⟩
  | st w b o a =>
    simp only [Ins.opt]
    have vb := base_ok T b
    generalize F.base b = b' at *
    refine ⟨by simp only [Ins.step, addr, vb, opd_ok T a], fun e' m' h => ?_⟩
    simp only [Ins.step, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨m1, h, rfl, rfl⟩ := h
    exact store_facts T P (by simp only [addr, vb]; exact h)
  | addc x a b => exact ⟨rfl, forget x (if (a.val e).toNat + (b.val e).toNat < 2 ^ 64 then some (a.val e + b.val e) else none) (by simp only [Ins.step]; split <;> rfl)⟩
  | subc x a b => exact ⟨rfl, forget x (if (b.val e).toNat ≤ (a.val e).toNat then some (a.val e - b.val e) else none) (by simp only [Ins.step]; split <;> rfl)⟩
  | mulc x a b => exact ⟨rfl, forget x (if (a.val e).toNat * (b.val e).toNat < 2 ^ 64 then some (a.val e * b.val e) else none) (by simp only [Ins.step]; split <;> rfl)⟩
  | md r x a b d => exact ⟨rfl, forget x _ rfl⟩
  | sys x f as =>
    have as' : (as.map F.opd).map (Opd.val e) = as.map (Opd.val e) := by
      rw [List.map_map]; exact List.map_congr_left fun a _ => opd_ok T a
    refine ⟨by simp only [Ins.opt, Ins.step, as'], fun e' m' h => ?_⟩
    simp only [Ins.step, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨v, m1⟩, _, rfl, rfl⟩ := h
    exact kill_ok (noLoads_facts T) x v

/-- Where the first term jumps with facts, the second label goes on as the first. -/
def Joined (J : List (Nat × Facts)) (D D' : List Den) : Prop :=
  ∀ p ∈ J, ∀ e m, Flat m → Facts.True p.2 e m → (D'.getD p.1 fun _ _ => .fail) e m = (D.getD p.1 fun _ _ => .fail) e m

theorem Joined.left {J K : List (Nat × Facts)} {D D' : List Den} (h : Joined (J ++ K) D D') : Joined J D D' :=
  fun p hp => h p (List.mem_append.mpr (.inl hp))
theorem Joined.right {J K : List (Nat × Facts)} {D D' : List Den} (h : Joined (J ++ K) D D') : Joined K D D' :=
  fun p hp => h p (List.mem_append.mpr (.inr hp))

theorem Joined.bind {J : List (Nat × Facts)} {D D' : List Den} (h : Joined (outer J) D D') {d d' : Den}
    (k : ∀ F, (0, F) ∈ J → ∀ e m, Flat m → Facts.True F e m → d' e m = d e m) : Joined J (d :: D) (d' :: D') := by
  rintro ⟨j, F⟩ hp e m P T
  cases j with
  | zero => exact k F hp e m P T
  | succ j =>
    have := h (j, F) (by simp only [outer, List.mem_filterMap]; exact ⟨_, hp, by simp⟩) e m P T
    simpa using this

/-- Terms go on alike when their labels do. -/
theorem T.jumps_run {S : Runtime} (hS : Keeps S) (N : Nat) : ∀ (t : T) (D D' : List Den), Joined t.jumps D D' → ∀ e m, Flat m → t.run S N D' e m = t.run S N D e m
  | .ins i k, D, D', G, e, m, P => by
    simp only [T.run]
    cases x : i.step S e m with
    | none => rfl
    | some p => exact k.jumps_run hS N D D' G _ _ (Ins.step_flat hS P x)
  | .ite c t f, D, D', G, e, m, P => by
    simp only [T.run]; rw [t.jumps_run hS N D D' G.left e m P, f.jumps_run hS N D D' G.right e m P]
  | .jmp j, D, D', G, e, m, P => G (j, []) (by simp [T.jumps]) e m P .nil
  | .join b k, D, D', G, e, m, P =>
    k.jumps_run hS N _ _ (G.right.bind fun _ _ e m P _ => b.jumps_run hS N D D' G.left e m P) e m P
  | .loop b, D, D', G, e, m, P => by
    have all : ∀ n e m, Flat m → rounds (fun x => b.run S N (x :: D')) n e m = rounds (fun x => b.run S N (x :: D)) n e m := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih => intro e m P; exact b.jumps_run hS N _ _ (Joined.bind G fun _ _ e m P _ => ih e m P) e m P
    exact all N e m P
  | .sure c k, D, D', G, e, m, P => by simp only [T.run]; rw [k.jumps_run hS N D D' G e m P]
  | .acc _, _, _, _, _, _, _ => rfl
  | .fail _, _, _, _, _, _, _ => rfl

theorem entry_ok {F : Facts} {b : T} {e : Env} {m : GuestMem} (T : Facts.True F e m) : Facts.True (F.entry b) e m := by
  unfold Facts.entry
  simp only
  split
  · exact noLoads_facts (T.filter _)
  · exact T.filter _

theorem kept_ok {F : Facts} {J : List (Nat × Facts)} {e : Env} {m : GuestMem} (T : Facts.True F e m) : Facts.True (F.kept J) e m := T.filter _

/-- **The optimizer.** Where the facts hold, the optimized term means what the term means. -/
theorem T.opt_run {S : Runtime} (hS : Keeps S) (N : Nat) (keep : Var → Bool) : ∀ (t : T) (F : Facts) (D D' : List Den),
    Joined (t.opt keep F).2 D D' → ∀ e m, Flat m → Facts.True F e m → (t.opt keep F).1.run S N D' e m = t.run S N D e m
  | .ins i k, F, D, D', G, e, m, P, Tr => by
    obtain ⟨s1, s2⟩ := Ins.opt_ok (S := S) keep Tr P i
    simp only [T.opt, T.run]
    rw [s1]
    cases x : i.step S e m with
    | none => rfl
    | some p => exact k.opt_run hS N keep _ D D' G _ _ (Ins.step_flat hS P x) (s2 _ _ x)
  | .ite c t f, F, D, D', G, e, m, P, Tr => by
    have cv := cond_ok Tr c
    simp only [T.opt] at G ⊢
    split at G
    · rename_i o
      have := outcome_ok Tr o
      rw [cv] at this
      simp only [T.run, this, ite_true]
      exact t.opt_run hS N keep F D D' G e m P Tr
    · rename_i o
      have := outcome_ok Tr o
      rw [cv] at this
      simp only [T.run, this, Bool.false_eq_true, ite_false]
      exact f.opt_run hS N keep F D D' G e m P Tr
    · have L := learn_ok Tr (c.opt F)
      simp only [T.run]
      cases h : (c.opt F).val e with
      | true =>
        rw [h] at L; rw [cv] at h
        simp only [h, ite_true]
        exact t.opt_run hS N keep _ D D' G.left e m P L
      | false =>
        rw [h] at L; rw [cv] at h
        simp only [h, Bool.false_eq_true, ite_false]
        exact f.opt_run hS N keep _ D D' G.right e m P L
  | .jmp j, F, D, D', G, e, m, P, Tr => G (j, F) (by simp [T.opt]) e m P Tr
  | .join b k, F, D, D', G, e, m, P, Tr => by
    simp only [T.opt] at G ⊢
    refine k.opt_run hS N keep F _ _ (G.right.bind fun K hK e m P Tr => ?_) e m P Tr
    refine b.opt_run hS N keep _ D D' G.left e m P (meet_ok Tr ?_)
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨_, ⟨hK, rfl⟩, rfl⟩
  | .loop b, F, D, D', G, e, m, P, Tr => by
    simp only [T.opt] at G ⊢
    generalize hF : ((F.entry b).kept (b.opt keep (F.entry b)).2).kept (b.opt keep ((F.entry b).kept (b.opt keep (F.entry b)).2)).2 = H at G ⊢
    have TH : Facts.True H e m := by rw [← hF]; exact kept_ok (kept_ok (entry_ok Tr))
    split at G
    · rename_i fix
      rw [ite_eq_left fix]
      have all : ∀ n e m, Flat m → Facts.True H e m →
          rounds (fun x => (b.opt keep H).1.run S N (x :: D')) n e m = rounds (fun x => b.run S N (x :: D)) n e m := by
        intro n
        induction n with
        | zero => intros; rfl
        | succ n ih =>
          intro e m P Tr
          refine b.opt_run hS N keep H _ _ (Joined.bind G fun K hK e m P TK => ih e m P ?_) e m P Tr
          intro f hf
          rw [← fix] at hf
          have := List.all_eq_true.mp (List.mem_filter.mp hf).2 _ hK
          simp only [bne_self_eq_false, Bool.false_or] at this
          exact gives_ok TK this
      exact all N e m P TH
    · rename_i fix
      rw [ite_eq_right fix]
      exact T.jumps_run hS N (.loop b) D D' G e m P
  | .sure c k, F, D, D', G, e, m, P, Tr => by
    have cv := cond_ok Tr c
    have L := learn_ok Tr (c.opt F)
    simp only [T.opt] at G ⊢
    split at G
    · rename_i o
      have h := outcome_ok Tr o
      rw [h] at L; rw [cv] at h
      simp only [T.run, h, ite_true]
      exact k.opt_run hS N keep _ D D' G e m P L
    · rename_i o
      simp only [T.run, cv]
      cases h : c.val e with
      | true =>
        rw [← cv] at h; rw [h] at L
        simp only [ite_true]
        exact k.opt_run hS N keep _ D D' G e m P L
      | false => rfl
  | .acc _, _, _, _, _, _, _, _, _ => rfl
  | .fail _, _, _, _, _, _, _, _, _ => rfl

end SolanaLift.Surface
