import SolanaLift.Path.LowerPath

/-!
# Conditions another condition of the path implies

A path records a condition at every branch it takes, and real programs test one value many
times: a loop compares its index with a bound on every iteration, a check is repeated after a
call, `x == 13` is tested as `ne` on one branch and `eq` on another. Each condition the circuit
asserts costs a carry word and rows in every lane. `pruneConds cs` keeps the conditions no other
condition of `cs` implies (`impl`): one 64-bit condition between an expression and a constant
confines the expression to an unsigned range (`condRange`), and one range inside another implies
it; an equality or disequality of two expressions (`condEq`) implies itself however it is
written.

* `impl_sound`: `impl k c` and `k` holds give `c`.
* `pruneConds_sub`: every kept condition is one of `cs`, so a run on which `cs` hold makes the
  kept ones hold (what the prover uses).
* `pruneConds_holds`: the kept conditions holding make every condition of `cs` hold (what the
  receiver uses). `pruneConds` returns `cs` itself unless every condition is implied by a kept
  one, so this needs no property of the selection.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym

set_option autoImplicit false

/-- `2^64 - 1`. -/
def maxU : Nat := 2 ^ 64 - 1

/-- The unsigned range `[lo, hi]` that `x op c = t` confines `x` to, when it is one. -/
def rangeOf (op : JmpCond) (t : Bool) (c : UInt64) : Option (Nat × Nat) :=
  match op, t with
  | .eq, true => some (c.toNat, c.toNat)
  | .lt, true | .ge, false => if 0 < c.toNat then some (0, c.toNat - 1) else none
  | .lt, false | .ge, true => some (c.toNat, maxU)
  | .le, true | .gt, false => some (0, c.toNat)
  | .le, false | .gt, true => if c.toNat < maxU then some (c.toNat + 1, maxU) else none
  | _, _ => none

theorem ev_eq (x c : UInt64) : evalJcc64 .eq x c = decide (x.toNat = c.toNat) := by
  simp only [evalJcc64]
  by_cases h : x = c
  · subst h; simp
  · have : x.toNat ≠ c.toNat := fun e => h (UInt64.toNat_inj.1 e)
    simp [h, this]

theorem ev_lt (x c : UInt64) : evalJcc64 .lt x c = decide (x.toNat < c.toNat) := by
  simp only [evalJcc64, UInt64.lt_iff_toNat_lt]

theorem ev_le (x c : UInt64) : evalJcc64 .le x c = decide (x.toNat ≤ c.toNat) := by
  simp only [evalJcc64, UInt64.le_iff_toNat_le]

theorem ev_gt (x c : UInt64) : evalJcc64 .gt x c = decide (c.toNat < x.toNat) := by
  simp only [evalJcc64, GT.gt, UInt64.lt_iff_toNat_lt]

theorem ev_ge (x c : UInt64) : evalJcc64 .ge x c = decide (c.toNat ≤ x.toNat) := by
  simp only [evalJcc64, GE.ge, UInt64.le_iff_toNat_le]

theorem rangeOf_spec {op : JmpCond} {t : Bool} {c : UInt64} {lo hi : Nat}
    (h : rangeOf op t c = some (lo, hi)) (x : UInt64) :
    evalJcc64 op x c = t ↔ lo ≤ x.toNat ∧ x.toNat ≤ hi := by
  have hx := x.toNat_lt
  have hc := c.toNat_lt
  have hm : maxU = 2 ^ 64 - 1 := rfl
  cases op <;> cases t <;> simp only [rangeOf, ev_eq, ev_lt, ev_le, ev_gt, ev_ge] at h ⊢
  all_goals (try split at h)
  all_goals (cases h)
  all_goals (simp only [decide_eq_true_eq, decide_eq_false_iff_not]; omega)

/-- The operation with its operands swapped: `c op x` is `x (swapOp op) c`. -/
def swapOp : JmpCond → JmpCond
  | .lt => .gt
  | .gt => .lt
  | .le => .ge
  | .ge => .le
  | op => op

theorem swapOp_eval (op : JmpCond) (h : op = .eq ∨ op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge)
    (x c : UInt64) : evalJcc64 (swapOp op) x c = evalJcc64 op c x := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [swapOp, evalJcc64, GT.gt, GE.ge] <;>
    first | rfl | exact ⟨Eq.symm, Eq.symm⟩ | (rw [Bool.beq_comm])

/-- A 64-bit condition between an expression and a constant, as the range it confines the
expression to. -/
def condRange (cd : Cond) : Option (E × Nat × Nat) :=
  match cd with
  | .jcc w32 op a b t =>
    if w32 then none else
    match b with
    | .k v => (rangeOf op t v).map fun r => (a, r)
    | _ =>
      match a with
      | .k v =>
        if op = .eq ∨ op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge then
          (rangeOf (swapOp op) t v).map fun r => (b, r)
        else none
      | _ => none
  | .call _ => none

theorem condRange_spec {cd : Cond} {e : E} {lo hi : Nat} (h : condRange cd = some (e, lo, hi))
    (ρ : Env) : cd.holds ρ ↔ lo ≤ (e.eval ρ).toNat ∧ (e.eval ρ).toNat ≤ hi := by
  cases cd with
  | call => simp [condRange] at h
  | jcc w32 op a b t =>
    unfold condRange at h
    cases w32
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      show evalJcc false op (a.eval ρ) (b.eval ρ) = t ↔ _
      simp only [evalJcc, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i v
        obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        exact rangeOf_spec hr _
      · split at h
        · rename_i v hb
          split at h
          · rename_i hop
            obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
            cases he
            rw [← swapOp_eval op hop]
            exact rangeOf_spec hr _
          · cases h
        · cases h
    · simp at h

/-- A 64-bit equality or disequality of two expressions, as `(a, b, t)` with the condition
`decide (a = b) = t`. -/
def condEq : Cond → Option (E × E × Bool)
  | .jcc false .eq a b t => some (a, b, t)
  | .jcc false .ne a b t => some (a, b, !t)
  | _ => none

theorem condEq_spec {cd : Cond} {a b : E} {t : Bool} (h : condEq cd = some (a, b, t)) (ρ : Env) :
    cd.holds ρ ↔ decide (a.eval ρ = b.eval ρ) = t := by
  unfold condEq at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    show evalJcc false .eq _ _ = _ ↔ _
    simp only [evalJcc, Bool.false_eq_true, ↓reduceIte, evalJcc64]
    exact Iff.rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    show evalJcc false .ne _ _ = _ ↔ _
    simp only [evalJcc, evalJcc64, Bool.false_eq_true, ↓reduceIte]
    rename_i t'
    cases t' <;> simp

/-- `k` implies `c`: they are one condition, `k`'s range lies in `c`'s, or they are one equality
or disequality. -/
def impl (k c : Cond) : Bool :=
  k == c ||
    (match condRange k, condRange c with
     | some (e, lo, hi), some (e', lo', hi') => e == e' && decide (lo' ≤ lo) && decide (hi ≤ hi')
     | _, _ => false) ||
    (match condEq k, condEq c with
     | some (a, b, t), some (a', b', t') => a == a' && b == b' && t == t'
     | _, _ => false)

theorem impl_sound {k c : Cond} (h : impl k c = true) (ρ : Env) (hk : k.holds ρ) : c.holds ρ := by
  unfold impl at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [← beq_iff_eq.1 h]; exact hk
    · split at h
      · rename_i e lo hi e' lo' hi' hr hr'
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        have := (condRange_spec hr ρ).1 hk
        exact (condRange_spec hr' ρ).2 ⟨by omega, by omega⟩
      · cases h
  · split at h
    · rename_i a b t a' b' t' hr hr'
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact (condEq_spec hr' ρ).2 ((condEq_spec hr ρ).1 hk)
    · cases h

/-- One step of `keptConds`: `c` is dropped when a condition of `cs` implies it and is not implied
by it, or when one already kept implies it. -/
def keepStep (cs acc : List Cond) (c : Cond) : List Cond :=
  if cs.any (fun k => impl k c && !impl c k) || acc.any (fun k => impl k c) then acc else acc ++ [c]

/-- The conditions of `cs` no other implies (of several that imply each other, the first). -/
def keptConds (cs : List Cond) : List Cond := cs.foldl (keepStep cs) []

theorem keptConds_sub_go (cs : List Cond) : ∀ (l acc : List Cond), (∀ x ∈ l, x ∈ cs) →
    (∀ x ∈ acc, x ∈ cs) → ∀ x ∈ l.foldl (keepStep cs) acc, x ∈ cs
  | [], _, _, hacc => hacc
  | c :: l, acc, hl, hacc => by
    refine keptConds_sub_go cs l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    intro x hx
    unfold keepStep at hx
    split at hx
    · exact hacc x hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hacc x hx
      · rw [List.mem_singleton.1 hx]; exact hl c List.mem_cons_self

/-- The kept conditions, when every condition of `cs` is implied by one of them; otherwise `cs`. -/
def pruneConds (cs : List Cond) : List Cond :=
  if cs.all fun c => (keptConds cs).any fun k => impl k c then keptConds cs else cs

theorem pruneConds_sub {cs : List Cond} {c : Cond} (h : c ∈ pruneConds cs) : c ∈ cs := by
  unfold pruneConds at h
  split at h
  · exact keptConds_sub_go cs cs [] (fun _ hx => hx) (fun _ hx => by cases hx) c h
  · exact h

/-- **The kept conditions imply the path's.** -/
theorem pruneConds_holds {cs : List Cond} {ρ : Env} (h : ∀ k ∈ pruneConds cs, k.holds ρ) :
    ∀ c ∈ cs, c.holds ρ := by
  unfold pruneConds at h
  split at h
  · rename_i hall
    intro c hc
    obtain ⟨k, hk, hkc⟩ := List.any_eq_true.1 (List.all_eq_true.1 hall c hc)
    exact impl_sound hkc ρ (h k hk)
  · exact h

-- A loop bound tested at every iteration keeps its tightest test; `x != 0` taken and `x == 0` not
-- taken are one condition; a condition between two expressions that is not an equality stays.
#guard pruneConds
    [.jcc false .lt (.k 10) (.var 0) true, .jcc false .lt (.k 20) (.var 0) true,
     .jcc false .eq (.var 1) (.k 0) false, .jcc false .ne (.var 1) (.k 0) true,
     .jcc false .le (.var 1) (.var 2) false, .jcc false .ge (.k 40) (.var 0) true] ==
    [.jcc false .lt (.k 20) (.var 0) true, .jcc false .eq (.var 1) (.k 0) false,
     .jcc false .le (.var 1) (.var 2) false, .jcc false .ge (.k 40) (.var 0) true]

end SolanaLift.Path
