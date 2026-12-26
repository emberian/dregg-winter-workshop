-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Asked
import SolanaLift.Vault.Invokes
import SolanaLift.Vault.Stages
import SolanaLift.Vault.Trampoline

/-!
# The trampoline claims before it calls

`trampoline_claims_first`: a run of `Trampoline.execute` that goes through invokes two programs and no other. The first is the one whose address is its sixth account's; when that came back, and not before, it invokes the
one whose address is its seventh account's, and that is the last thing that it does. `trampoline_apart`: the two are not one, and neither is the trampoline.
-/

namespace SolanaLift.Vault.Trampoline
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Invoke

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## The text -/

def row : List Stm := execute.flat
def isInvoke : Stm → Bool
  | .sys name _ => name == sysInvoke
  | _ => false
/-- Where the first call is, and the second. -/
def first : Nat := row.findIdx isInvoke
def second : Nat := first + 1 + (row.drop (first + 1)).findIdx isInvoke

/-- From where the instruction's program is written down to right before the call. -/
def told (program : E) : List Stm → Bool
  | .st .b8 a o v :: l => decide (a = lit ixAt ∧ o = 0 ∧ v = program) && l.all fun
    | .st w a o _ => (at_ ixAt).stays w a o && (at_ (table + 40)).stays w a o && (at_ (table + 48)).stays w a o
    | _ => false
  | _ => false

def quiet_ (l : List Stm) : Bool := l.all fun s => (s.only (fun _ => false) [1, 2, 3].contains []).isSome

theorem text : (row = row.take (first - 7) ++ ((row.drop (first - 7)).take 7 ++ (row.getD first .skip :: ((row.drop (first + 1)).take (second - 7 - (first + 1)) ++ ((row.drop (second - 7)).take 7 ++ [row.getD second .skip]))))) ∧
    (∃ a, row.getD first .skip = .sys sysInvoke (lit ixAt :: a)) ∧ (∃ a, row.getD second .skip = .sys sysInvoke (lit ixAt :: a)) ∧
    told (acct 5 + lit aKey) ((row.drop (first - 7)).take 7) = true ∧ told (acct 6 + lit aKey) ((row.drop (second - 7)).take 7) = true ∧
    quiet_ (row.take first) = true ∧ quiet_ ((row.drop (first + 1)).take (second - (first + 1))) = true :=
  ⟨by decide +kernel, ⟨[lit vInfos, 5, lit signersAt, 1], by decide +kernel⟩, ⟨[lit vInfos, count, lit signersAt, 1], by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section
variable {S : Runtime} {fs : List Stm} {g g' : GuestMem}

/-- The instruction at `ixAt` is for the program whose address is the key of the account that the table has at `p`. -/
def For (p : Nat) (g : GuestMem) : Prop := ∃ a, wd g p = some a ∧ wd g ixAt = some (a + .ofNat aKey)

theorem told_ok {p : Nat} (hp : p = table + 40 ∨ p = table + 48) {l : List Stm} (h : told (at_ p + lit aKey) l = true) (F : Flat g) (r : Runs S fs l g g') : For p g' := by
  unfold told at h
  split at h
  · rename_i a o v l
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
    obtain ⟨n, d, m, e, r⟩ := r.cons
    obtain ⟨x, hx, l1, K⟩ := put_word (p := ixAt) (by decide) F e
    obtain ⟨y, z, hy, hz, rfl⟩ := E.bin_some hx
    cases hz
    rw [at_val] at hy
    have t0 : wd m p = some y := by
      rw [K.wd F (by rcases hp with rfl | rfl <;> decide) (by rcases hp with rfl | rfl <;> decide)]; exact hy
    have go : ∀ {l : List Stm} {m : GuestMem}, (l.all fun
        | .st w a o _ => (at_ ixAt).stays w a o && (at_ (table + 40)).stays w a o && (at_ (table + 48)).stays w a o
        | _ => false) = true → wd m p = some y → wd m ixAt = some (y + .ofNat aKey) → Runs S fs l m g' → For p g' := by
      intro l
      induction l with
      | nil => intro m _ h1 h2 r; cases r; exact ⟨y, h1, h2⟩
      | cons s l ih =>
        intro m h h1 h2 r
        rw [List.all_cons, Bool.and_eq_true] at h
        obtain ⟨n, d, m', e, r'⟩ := r.cons
        obtain ⟨h, hl⟩ := h
        split at h
        · rename_i w a o v
          simp only [Bool.and_eq_true] at h
          have e := Res.of_ok e
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨b, hb, c, -, e⟩ := e
          refine ih hl ?_ ?_ r'
          · rw [← at_val, stays_ok (by rcases hp with rfl | rfl <;> first | exact h.1.2 | exact h.2) hb e, at_val]; exact h1
          · rw [← at_val, stays_ok h.1.1 hb e, at_val]; exact h2
        · cases h
    exact go h t0 l1 r
  · cases h

theorem sys_ok {args : List E} (r : Runs S fs [.sys sysInvoke (lit ixAt :: args)] g g') : ∃ vs, S sysInvoke (.ofNat ixAt :: vs) g = some (0, g') := by
  obtain ⟨n, d, m, e, r⟩ := r.cons
  cases r
  have e := Res.of_ok e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨vs, hv, ⟨x, u⟩, h1, h2⟩ := e
  split at h2
  · cases h2
    rename_i z; dsimp only at z; subst z
    obtain ⟨ws, -, rfl⟩ := Option.map_eq_some_iff.1 (show (vals g args).map (.ofNat ixAt :: ·) = some vs from hv)
    exact ⟨ws, h1⟩
  · cases h2

/-- Statements that invoke nobody leave the same with a runtime that refuses all programs. -/
theorem quiet_ok (K : LaysOut S) (hf : ([1, 2, 3].all fun f => match statements[f]? with | some b => (b.only (fun _ => false) [1, 2, 3].contains []).isSome | none => true) = true) :
    ∀ {l : List Stm} {g g' : GuestMem}, quiet_ l = true → Flat g → Runs S statements l g g' → Runs (S.only fun _ => false) statements l g g' ∧ Flat g'
  | [], _, _, _, F, r => ⟨r, by cases r; exact F⟩
  | s :: l, g, g', q, F, r => by
    unfold quiet_ at q
    rw [List.all_cons, Bool.and_eq_true] at q
    obtain ⟨n, d, m, e, r⟩ := r.cons
    obtain ⟨M, c⟩ := Option.isSome_iff_exists.1 q.1
    obtain ⟨e1, k⟩ := only_same (S := S) K (all_only hf) (n + 1) d s c F (.nil g)
    obtain ⟨r', F'⟩ := quiet_ok K hf q.2 (k m e).1 r
    exact ⟨⟨n + 1, d, m, e1.trans e, r'⟩, F'⟩

theorem cut_six {a b c d : List Stm} {x y : Stm} (r : Runs S fs (a ++ (b ++ (x :: (c ++ (d ++ [y]))))) g g') :
    ∃ u1 m1 m2 u2 m3, Runs S fs a g u1 ∧ Runs S fs b u1 m1 ∧ Runs S fs [x] m1 m2 ∧ Runs S fs c m2 u2 ∧ Runs S fs d u2 m3 ∧ Runs S fs [y] m3 g' := by
  obtain ⟨u1, r1, r⟩ := Runs.cut r
  obtain ⟨m1, r2, r⟩ := Runs.cut r
  obtain ⟨m2, r3, r⟩ := Runs.cut (a := [x]) r
  obtain ⟨u2, r4, r⟩ := Runs.cut r
  obtain ⟨m3, r5, r6⟩ := Runs.cut r
  exact ⟨u1, m1, m2, u2, m3, r1, r2, r3, r4, r5, r6⟩

/-- **The claim comes first.** Up to `m1` nobody is invoked, nor between `m2` and `m3`. -/
theorem trampoline_claims_first (K : LaysOut S) (F : Flat g) {n d : Nat} (r : execute.eval S statements n d g = .ok g') :
    ∃ m1 m2 m3 v1 v2, Runs (S.only fun _ => false) statements (row.take first) g m1 ∧ For (table + 40) m1 ∧ S sysInvoke (.ofNat ixAt :: v1) m1 = some (0, m2) ∧
      Runs (S.only fun _ => false) statements ((row.drop (first + 1)).take (second - (first + 1))) m2 m3 ∧ For (table + 48) m3 ∧ S sysInvoke (.ofNat ixAt :: v2) m3 = some (0, g') := by
  obtain ⟨tx, ⟨a1, s1⟩, ⟨a2, s2⟩, t1, t2, q1, q2⟩ := text
  have fns : ([1, 2, 3].all fun f => match statements[f]? with | some b => (b.only (fun _ => false) [1, 2, 3].contains []).isSome | none => true) = true := by decide +kernel
  have r : Runs S statements row g g' := by
    have := Runs.flat (Runs.one r)
    rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  rw [tx, s1, s2] at r
  obtain ⟨u1, m1, m2, u2, m3, r1, r2, r3, r4, r5, r6⟩ := cut_six r
  have e1 : row.take (first - 7) ++ (row.drop (first - 7)).take 7 = row.take first := by decide +kernel
  have e2 : (row.drop (first + 1)).take (second - 7 - (first + 1)) ++ (row.drop (second - 7)).take 7 = (row.drop (first + 1)).take (second - (first + 1)) := by decide +kernel
  have part : ∀ {a b : List Stm}, quiet_ (a ++ b) = true → quiet_ a = true ∧ quiet_ b = true := fun {a b} h => by
    unfold quiet_ at *; rwa [List.all_append, Bool.and_eq_true] at h
  have p1 := part (e1 ▸ q1)
  have p2 := part (e2 ▸ q2)
  obtain ⟨z1, F1⟩ := quiet_ok K fns p1.1 F r1
  obtain ⟨z2, F2⟩ := quiet_ok K fns p1.2 F1 r2
  obtain ⟨v1, i1⟩ := sys_ok r3
  obtain ⟨z3, F3⟩ := quiet_ok K fns p2.1 (K F2 i1) r4
  obtain ⟨z4, F4⟩ := quiet_ok K fns p2.2 F3 r5
  obtain ⟨v2, i2⟩ := sys_ok r6
  exact ⟨m1, m2, m3, v1, v2, e1 ▸ z1.join z2, told_ok (.inl rfl) t1 F1 r2, i1, e2 ▸ z3.join z4, told_ok (.inr rfl) t2 F3 r5, i2⟩

/-- **The two are not one, and neither is the trampoline itself**, by their addresses in the input. -/
theorem trampoline_apart {g0 : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (seven : 7 ≤ c) (r : execute.eval S statements (n + 1) d g = .ok g') :
    (∃ j, j < 4 ∧ wd g (A 6 + (aKey + 8 * j)) ≠ wd g (A 5 + (aKey + 8 * j))) ∧ (∃ j, j < 4 ∧ wd g (A 5 + (aKey + 8 * j)) ≠ wd g (D + l + 8 * j)) ∧
      ∃ j, j < 4 ∧ wd g (A 6 + (aKey + 8 * j)) ≠ wd g (D + l + 8 * j) := by
  have go : ∀ {pa pb : Nat} {a b : UInt64} {oa ob : Nat}, OrderFill.Points g pa a → OrderFill.Points g pb b → oa ≤ 100 → ob ≤ 100 →
      execute.asked.1.contains ((List.range 4).map fun j => Kit.ne (.ld .b8 (at_ pa) (oa + 8 * j)) (.ld .b8 (at_ pb) (ob + 8 * j))) = true →
      ∃ j, j < 4 ∧ g.load .b8 (a + .ofNat (oa + 8 * j)) ≠ g.load .b8 (b + .ofNat (ob + 8 * j)) := fun {pa pb a b oa ob} P Q ha hb h => by
    obtain ⟨t, ht, m, f, e⟩ := (asked_first B.flat r).2 _ (List.contains_iff_mem.1 h)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    have hj := List.mem_range.1 hj
    obtain ⟨x, y, hx, hy, ne⟩ := ne_held e
    rw [OrderFill.sees_val f B.flat (P.sees_ld .b8 (by omega)), P.ld, off_nat (by omega)] at hx
    rw [OrderFill.sees_val f B.flat (Q.sees_ld .b8 (by omega)), Q.ld, off_nat (by omega)] at hy
    exact ⟨j, hj, by rw [hx, hy]; exact fun e => ne (Option.some.inj e)⟩
  have a5 := B.walked.acct_points (i := 5) (by omega)
  have a6 := B.walked.acct_points (i := 6) (by omega)
  have pr := B.walked.prog_points
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := go a6 a5 (oa := aKey) (ob := aKey) (by decide) (by decide) (by decide +kernel)
    rw [ofNat_add, ofNat_add] at h; exact ⟨j, hj, h⟩
  · obtain ⟨j, hj, h⟩ := go a5 pr (oa := aKey) (ob := 0) (by decide) (by decide) (by decide +kernel)
    rw [ofNat_add, ofNat_add, Nat.zero_add] at h; exact ⟨j, hj, h⟩
  · obtain ⟨j, hj, h⟩ := go a6 pr (oa := aKey) (ob := 0) (by decide) (by decide) (by decide +kernel)
    rw [ofNat_add, ofNat_add, Nat.zero_add] at h; exact ⟨j, hj, h⟩
end

#assert_std_axioms trampoline_claims_first trampoline_apart
end SolanaLift.Vault.Trampoline
