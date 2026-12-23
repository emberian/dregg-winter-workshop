-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Settle

/-!
# The words never leave a question open

`Act.on` is `stuck` where it meets an address that is no word of the input or the heap, or a word of the heap it does not know. No handler gets there, whatever the input: every address is
a constant, or one computed from a number that was compared first.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

theorem bind_stuck {α β : Type} {r : Res α} {f : α → Res β} : r.bind f = .stuck ↔ r = .stuck ∨ ∃ a, r = .ok a ∧ f a = .stuck := by
  cases r <;> simp [Res.bind]

variable {p : Pic} {c : Nat → Pic → Res Pic} {as bs : List Act} {op : JmpCond} {a b e : Ex} {i : Nat}

theorem w_free (h : i < 2 ^ 29) : (w i).on p = .stuck ↔ False := by
  show p.word (ia i) = _ ↔ _
  unfold Pic.word; rw [place_ia h]; dsimp only; split <;> simp
theorem n_free : (n i).on p = .stuck ↔ False := by show Res.ok _ = _ ↔ _; simp
theorem reg7_free : (Ex.reg 7).on p = .stuck ↔ False := by show Res.ok _ = _ ↔ _; simp
theorem reg6_free : (Ex.reg 6).on p = .stuck ↔ False := by show Res.ok _ = _ ↔ _; simp
theorem x_free {k j : Nat} (h6 : p.r6 = ia k) (hj : 8 * j < 32768) (h : k + j < 2 ^ 29) : (x j).on p = .stuck ↔ False := by
  show (p.reg 6).bind (fun b => p.word (b + off (.ofNat (8 * j)))) = _ ↔ _
  simp only [Pic.reg, ite_true, Res.bind_ok, h6, ia_add hj]; exact w_free h
theorem e7_free {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) : (e7 j).on p = .stuck ↔ False := by
  show (p.reg 7).bind (fun b => p.word (b + off (.ofNat (8 * j)))) = _ ↔ _
  have r : p.reg 7 = .ok p.r7 := rfl
  simp only [r, Res.bind_ok, h7, ia_add hj]; exact w_free h
theorem h_free {j : Nat} (h9 : p.r9 = ha 0) (hj : j < 128) : (h j).on p = .stuck ↔ p.heap j = none := by
  have := @h_ok p j h9 hj
  cases e : p.heap j with
  | some v => rw [(this (v := v)).2 e]; simp
  | none =>
    simp only [iff_true]
    cases k : (h j).on p with
    | ok v => rw [this.1 k] at e; cases e
    | stuck => rfl
    | refuse =>
      exfalso
      have k : (p.reg 9).bind (fun b => p.word (b + off (.ofNat (8 * j)))) = .refuse := k
      have r : p.reg 9 = .ok p.r9 := rfl
      have a : ha 0 + off (.ofNat (8 * j)) = ha j := by rw [off_nat (by omega)]; unfold ha; rw [← UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]
      rw [r, Res.bind_ok, h9, a, Pic.word, place_ha hj] at k
      simp only [e] at k; cases k
theorem plus_free : (plus a b).on p = .stuck ↔ a.on p = .stuck ∨ ∃ x, a.on p = .ok x ∧ b.on p = .stuck := by
  show (a.on p).bind (fun x => (b.on p).bind fun y => .ok (x + y)) = _ ↔ _
  simp only [bind_stuck, reduceCtorEq, and_false, exists_false, or_false]
theorem minus_free : (minus a b).on p = .stuck ↔ a.on p = .stuck ∨ ∃ x, a.on p = .ok x ∧ b.on p = .stuck := by
  show (a.on p).bind (fun x => (b.on p).bind fun y => .ok (x - y)) = _ ↔ _
  simp only [bind_stuck, reduceCtorEq, and_false, exists_false, or_false]
theorem bin_free {o : Bin} : (Ex.bin o a b).on p = .stuck ↔ a.on p = .stuck ∨ ∃ x, a.on p = .ok x ∧ b.on p = .stuck := by
  show (a.on p).bind (fun x => (b.on p).bind fun y => .ok (o.val x y)) = _ ↔ _
  simp only [bind_stuck, reduceCtorEq, and_false, exists_false, or_false]
theorem imm_free {o : Imm} {j : Int32} : (Ex.imm o a j).on p = .stuck ↔ a.on p = .stuck := by
  show (a.on p).bind (fun x => .ok (o.val x j)) = _ ↔ _
  simp only [bind_stuck, reduceCtorEq, and_false, exists_false, or_false]
theorem entryAt_free : (entryAt e).on p = .stuck ↔ e.on p = .stuck := by
  unfold entryAt; simp only [plus_free, imm_free, n_free, false_or]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, n_ok.2 rfl, h⟩⟩

theorem nil_free : (Act.all []).on c p = .stuck ↔ False := by show Res.ok p = _ ↔ _; simp

theorem need_free : (Act.all (.need op a b :: as)).on c p = .stuck ↔
    a.on p = .stuck ∨ ∃ x, a.on p = .ok x ∧ (b.on p = .stuck ∨ ∃ y, b.on p = .ok y ∧ evalJcc64 op x y = true ∧ (Act.all as).on c p = .stuck) := by
  rw [all_cons_on]
  show ((a.on p).bind (fun x => (b.on p).bind fun y => if evalJcc64 op x y then .ok p else .refuse)).bind _ = _ ↔ _
  cases a.on p with
  | ok x =>
    cases b.on p with
    | ok y => simp only [Res.bind_ok, reduceCtorEq, false_or, ok_inj, exists_eq_left']; cases evalJcc64 op x y <;> simp [Res.bind]
    | refuse => simp [Res.bind]
    | stuck => simp [Res.bind]
  | refuse => simp [Res.bind]
  | stuck => simp [Res.bind]

theorem same_free : (Act.all (same a b :: as)).on c p = .stuck ↔
    a.on p = .stuck ∨ ∃ x, a.on p = .ok x ∧ (b.on p = .stuck ∨ (b.on p = .ok x ∧ (Act.all as).on c p = .stuck)) := by
  unfold same
  rw [need_free]
  have : ∀ x y : UInt64, evalJcc64 .eq x y = true ↔ x = y := fun x y => by simp [evalJcc64]
  simp only [this]
  constructor
  · rintro (h | ⟨x, hx, h | ⟨y, hy, rfl, h⟩⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, .inl h⟩
    · exact .inr ⟨x, hx, .inr ⟨hy, h⟩⟩
  · rintro (h | ⟨x, hx, h | ⟨hy, h⟩⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, .inl h⟩
    · exact .inr ⟨x, hx, .inr ⟨x, hy, rfl, h⟩⟩

/-- After an expression whose value goes somewhere: the rest, with it. -/
theorem then_free {f : UInt64 → Res Pic} {g : Pic → Res Pic} : ((e.on p).bind f).bind g = .stuck ↔ e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ (f x).bind g = .stuck := by
  cases e.on p <;> simp [Res.bind]

theorem putW_free (h : i < 2 ^ 29) : (Act.all (putW i e :: as)).on c p = .stuck ↔
    e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ i < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp i x } = .stuck := by
  rw [all_cons_on]
  show ((e.on p).bind fun v => p.put (ia i) v).bind _ = _ ↔ _
  rw [then_free]
  simp only [Pic.put, place_ia h]
  refine or_congr .rfl (exists_congr fun x => and_congr .rfl ?_)
  by_cases k : i < p.size <;> simp [k, Res.bind]

theorem bump_free (h : i < 2 ^ 29) : (Act.all (bump i e :: as)).on c p = .stuck ↔
    e.on p = .stuck ∧ i < p.size ∨ ∃ x, e.on p = .ok x ∧ i < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp i (p.inp i + x) } = .stuck := by
  unfold bump
  rw [putW_free h, plus_free, w_free h]
  simp only [plus_ok, w_ok h, false_or]
  constructor
  · rintro (⟨x, ⟨a, _⟩, h⟩ | ⟨_, ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩, b, h⟩)
    · exact .inl ⟨h, a⟩
    · exact .inr ⟨y, hy, b, h⟩
  · rintro (⟨h, a⟩ | ⟨y, hy, b, h⟩)
    · exact .inl ⟨_, ⟨a, rfl⟩, h⟩
    · exact .inr ⟨_, ⟨_, ⟨b, rfl⟩, y, hy, rfl⟩, b, h⟩

theorem set7_free : (Act.all (.set 7 e :: as)).on c p = .stuck ↔ e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ (Act.all as).on c { p with r7 := x } = .stuck := by
  rw [all_cons_on]
  show ((e.on p).bind fun v => .ok (p.set 7 v)).bind _ = _ ↔ _
  rw [then_free]; rfl
theorem set8_free : (Act.all (.set 8 e :: as)).on c p = .stuck ↔ e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ (Act.all as).on c { p with r8 := x } = .stuck := by
  rw [all_cons_on]
  show ((e.on p).bind fun v => .ok (p.set 8 v)).bind _ = _ ↔ _
  rw [then_free]; rfl

theorem put7_free {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) : (Act.all (put7 j e :: as)).on c p = .stuck ↔
    e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ m + j < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp (m + j) x } = .stuck := by
  rw [all_cons_on]
  have r : p.reg 7 = .ok p.r7 := rfl
  show ((e.on p).bind fun v => (p.reg 7).bind fun b => p.put (b + off (.ofNat (8 * j))) v).bind _ = _ ↔ _
  rw [then_free]
  simp only [r, Res.bind_ok, h7, ia_add hj, Pic.put, place_ia h]
  refine or_congr .rfl (exists_congr fun x => and_congr .rfl ?_)
  by_cases k : m + j < p.size <;> simp [k, Res.bind]

theorem putH_free {j : Nat} (h9 : p.r9 = ha 0) (hj : j < 128) : (Act.all (putH j e :: as)).on c p = .stuck ↔
    e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ (Act.all as).on c { p with heap := put1 p.heap j (some x) } = .stuck := by
  rw [all_cons_on]
  have r : p.reg 9 = .ok p.r9 := rfl
  have a : ha 0 + off (.ofNat (8 * j)) = ha j := by rw [off_nat (by omega)]; unfold ha; rw [← UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]
  show ((e.on p).bind fun v => (p.reg 9).bind fun b => p.put (b + off (.ofNat (8 * j))) v).bind _ = _ ↔ _
  rw [then_free]
  simp only [r, Res.bind_ok, h9, a, Pic.put, place_ha hj]

theorem append_free : (Act.all (as ++ bs)).on c p = .stuck ↔ (Act.all as).on c p = .stuck ∨ ∃ r, (Act.all as).on c p = .ok r ∧ (Act.all bs).on c r = .stuck := by
  induction as generalizing p with
  | nil => simp only [List.nil_append, nil_free, false_or, on_nil, exists_eq_left']
  | cons a as ih =>
    simp only [List.cons_append, all_cons_on]
    cases a.on c p with
    | ok r => simp only [Res.bind_ok, ih]
    | refuse => simp [Res.bind]
    | stuck => simp [Res.bind]

theorem unless_free {s : Act} : (Act.all (.unless op a b s :: as)).on c p = .stuck ↔ a.on p = .stuck ∨ ∃ x, a.on p = .ok x ∧ (b.on p = .stuck ∨ ∃ y, b.on p = .ok y ∧
    ((evalJcc64 op x y = true ∧ (Act.all as).on c p = .stuck) ∨ (evalJcc64 op x y = false ∧ (Act.all (s :: as)).on c p = .stuck))) := by
  rw [all_cons_on, all_cons_on, unless_on]
  cases a.on p with
  | ok x =>
    cases b.on p with
    | ok y => simp only [Res.bind_ok, reduceCtorEq, false_or, ok_inj, exists_eq_left']; cases evalJcc64 op x y <;> simp [Res.bind]
    | refuse => simp [Res.bind]
    | stuck => simp [Res.bind]
  | refuse => simp [Res.bind]
  | stuck => simp [Res.bind]

theorem hash_free (h9 : p.r9 = ha 0) : (Act.all (.call fCompress :: as)).on callsOn p = .stuck ↔
    p.heap 0 = none ∨ p.heap 1 = none ∨ p.heap 2 = none ∨ p.heap 3 = none ∨ p.heap 4 = none ∨ p.heap 5 = none ∨ p.heap 6 = none ∨ p.heap 7 = none ∨
    ∃ y0, p.heap 0 = some y0 ∧ ∃ y1, p.heap 1 = some y1 ∧ ∃ y2, p.heap 2 = some y2 ∧ ∃ y3, p.heap 3 = some y3 ∧ ∃ y4, p.heap 4 = some y4 ∧ ∃ y5, p.heap 5 = some y5 ∧
      ∃ y6, p.heap 6 = some y6 ∧ ∃ y7, p.heap 7 = some y7 ∧
      (Act.all as).on callsOn { p with heap := hashed p.heap (PanZk.Zkvm.HiddenSponge.turbo (dgOf y0 y1 y2 y3) (dgOf y4 y5 y6 y7)) } = .stuck := by
  rw [all_cons_on]
  show (hashOn p).bind _ = _ ↔ _
  unfold hashOn
  cases h0 : p.heap 0 <;> simp only [Res.bind, true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h1 : p.heap 1 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h2 : p.heap 2 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h3 : p.heap 3 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h4 : p.heap 4 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h5 : p.heap 5 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h6 : p.heap 6 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  cases h7 : p.heap 7 <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', false_and, exists_false]
  simp only [h9, ite_true]

theorem loop_free {s : Act} : (Act.all (.loop 8 s :: as)).on c p = .stuck ↔ timesOn (s.on c) 8 p.r8.toNat p = .stuck ∨ ∃ r, timesOn (s.on c) 8 p.r8.toNat p = .ok r ∧ (Act.all as).on c r = .stuck := by
  rw [all_cons_on, bind_stuck]; exact Iff.rfl

/-- That a list of acts is `stuck`, taken apart from the front until nothing is left of it. -/
macro "never" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp (disch := first | assumption | rfl | omega) only [on_seq, on_four, on_all, need_free, same_free, putW_free, bump_free, set7_free, set8_free, put7_free, putH_free, hash_free, loop_free,
    unless_free, nil_free, w_free, n_free, x_free, e7_free, h_free, reg6_free, reg7_free, plus_free, minus_free, bin_free, imm_free, entryAt_free,
    w_ok, n_ok, plus_ok, minus_ok, imm_ok, x_ok, h_ok, e7_ok, reg6_ok, reg7_ok, entryAt_ok, fresh, absorb,
    hashed_low, hashed_high, dgOf_dgWord, put1_ne, put1_eq, Option.some.injEq, reduceCtorEq, ex_and_eq, ex_and_eq2, ex_and_eq3, exists_eq_left', exists_eq_left, exists_eq_right, and_false, false_and, or_false, false_or, exists_false,
    List.cons_append, List.nil_append, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul, $ls,*] at $h:ident)

theorem freeze_free {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 27) : freezeF.on callsOn p ≠ .stuck := fun h => by
  unfold freezeF shape vaultIs mine sameX isClock at h
  places at h
  never [] at h

theorem reclaim_free {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 27) : reclaimF.on callsOn p ≠ .stuck := fun h => by
  unfold reclaimF pay shape vaultIs mine sameX at h
  places at h
  never [] at h

theorem close_free {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 27) : closeF.on callsOn p ≠ .stuck := fun h => by
  unfold closeF shape mine sameX sameW at h
  places at h
  never [] at h

theorem open_free {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 27) : openF.on callsOn p ≠ .stuck := fun h => by
  unfold openF at h
  simp only [append_free] at h
  rcases h with h | ⟨r, h1, h | ⟨s, h2, h⟩⟩
  · unfold openChecks shape mine sameX isClock at h
    places at h
    never [] at h
  · have r6 : r.r6 = ia k := by
      unfold openChecks shape mine sameX isClock at h1
      places at h1
      take_apart [] at h1
      subst h1; exact h6
    unfold openNames at h
    places at h
    never [] at h
  · have r6 : s.r6 = ia k := by
      unfold openChecks shape mine sameX isClock at h1
      places at h1
      take_apart [] at h1
      subst h1
      unfold openNames at h2
      places at h2
      take_apart [] at h2
      subst h2; exact h6
    unfold openNumbers at h
    places at h
    never [] at h

theorem deposit_free {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) : depositF.on callsOn p ≠ .stuck := fun h => by
  unfold depositF at h
  simp only [append_free] at h
  have first : ∀ {r}, (Act.all depositChecks).on callsOn p = .ok r → r = p := fun {r} h1 => by
    unfold depositChecks shape vaultIs mine sameX isClock at h1
    places at h1
    take_apart [] at h1
    exact h1.symm
  rcases h with h | ⟨r, h1, h | ⟨s, h2, h⟩⟩
  · unfold depositChecks shape vaultIs mine sameX isClock at h
    places at h
    never [] at h
  · cases first h1
    unfold depositDigest at h
    places at h
    never [] at h
  · cases first h1
    unfold depositDigest at h2
    places at h2
    take_apart [] at h2
    subst h2
    unfold depositWrites at h
    places at h
    never [] at h

theorem claim_free {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 27) : claimF.on callsOn p ≠ .stuck := fun h => by
  unfold claimF at h
  simp only [append_free] at h
  rcases h with h | ⟨r, h1, h⟩
  · unfold claimChecks shape mine sameX sameW at h
    places at h
    never [] at h
  · unfold claimChecks shape mine sameX sameW at h1
    places at h1
    take_apart [] at h1
    subst h1
    have lt : (p.inp (k + 2)).toNat < (p.inp 3422).toNat := by assumption
    have most : (p.inp 3422).toNat ≤ (UInt64.ofNat 64).toNat := by assumption
    have most : (p.inp 3422).toNat ≤ 64 := most
    have ad := exit_addr (i := p.inp (k + 2)) (by omega)
    unfold claimPays pay at h
    places at h
    never [ad] at h

/-! ### Settling -/

theorem take_free {i : Nat} {y : Dg} (h7 : p.r7 = ia (76 + 16 * (i % 128))) (h9 : p.r9 = ha 0) (hy : Dig p y) : takeOne.on callsOn p ≠ .stuck := fun h => by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h7 h9 y0 y1 y2 y3
  subst h7
  unfold takeOne at h
  places at h
  never [y0, y1, y2, y3, reduceIte, Nat.reduceEqDiff, show (1 = 0) = False by simp, show (2 = 0) = False by simp, show (3 = 0) = False by simp] at h

theorem takes_free : ∀ (m : Nat) {p : Pic} {i : Nat} {y : Dg}, p.r7 = ia (76 + 16 * (i % 128)) → p.r9 = ha 0 → Dig p y → timesOn (takeOne.on callsOn) 8 m p ≠ .stuck
  | 0, _, _, _, _, _, _ => by simp [timesOn]
  | m + 1, p, i, y, h7, h9, hy => fun h => by
    simp only [timesOn, bind_stuck] at h
    rcases h with h | ⟨r, h1, h | ⟨u, -, h⟩⟩
    · exact take_free h7 h9 hy h
    · cases h
    · obtain ⟨a7, al, -, dg⟩ := take_one h7 h9 hy h1
      rw [set8] at h
      exact takes_free m (p := { r with r8 := u - 1 }) (i := i + 1) a7 (al.r9.trans h9) dg h

/-- A word of the record at the address in the heap. -/
theorem putR_free {j m : Nat} (hr : p.heap 64 = some (ia m)) (h9 : p.r9 = ha 0) (h : m + j < 2 ^ 29) : (Act.all (putR j e :: as)).on c p = .stuck ↔
    e.on p = .stuck ∨ ∃ x, e.on p = .ok x ∧ m + j < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp (m + j) x } = .stuck := by
  have a : (plus (Core.h 64) (n (8 * j))).on p = .ok (ia (m + j)) := by
    rw [plus_ok]
    exact ⟨ia m, (h_ok h9 (by decide)).2 hr, _, n_ok.2 rfl, ia_plus' m j⟩
  rw [all_cons_on]
  show (((plus (Core.h 64) (n (8 * j))).on p).bind fun a => (e.on p).bind fun v => p.put a v).bind _ = _ ↔ _
  rw [a, Res.bind_ok, then_free]
  simp only [Pic.put, place_ia h]
  refine or_congr .rfl (exists_congr fun x => and_congr .rfl ?_)
  by_cases k : m + j < p.size <;> simp [k, Res.bind]

theorem pay_free {a b : Nat} {s : UInt64} {y : Dg} (h7 : p.r7 = ia a) (h9 : p.r9 = ha 0) (ha_ : a < 2 ^ 28) (hb : b + 8 ≤ 6000) (hab : 7000 ≤ a) (h64 : p.heap 64 = some (ia b)) (h65 : p.heap 65 = some s)
    (hy : Dig p y) : payOne.on callsOn p ≠ .stuck := fun h => by
  unfold payOne at h
  rw [append_free] at h
  rcases h with h | ⟨t, h1, h⟩
  · obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
    obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
    simp only at h7 h9 h64 h65 y0 y1 y2 y3
    subst h7
    unfold payDigest at h
    never [y0, y1, y2, y3, h64, h65, reduceIte, Nat.reduceEqDiff, show (1 = 0) = False by simp, show (2 = 0) = False by simp, show (3 = 0) = False by simp, show (2 = 1) = False by simp,
      show (3 = 1) = False by simp, show (3 = 2) = False by simp] at h
  · obtain ⟨-, -, -, d4, -, d6, d7, -⟩ := pay_digest h7 h9 ha_ h64 h65 hy h1
    replace d4 := d4.trans h7
    replace d6 := d6.trans h9
    clear h1
    obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := t
    simp only at d4 d6 d7
    subst d4
    unfold payRecord toSettler opener at h
    places at h
    never [putR_free, d7] at h

theorem pays_free : ∀ (m : Nat) {p : Pic} {a b : Nat} {s : UInt64} {y : Dg}, p.r7 = ia a → p.r9 = ha 0 → a + 10 * m < 2 ^ 28 → b + 8 * m ≤ 6000 → 7000 ≤ a →
    p.heap 64 = some (ia b) → p.heap 65 = some s → Dig p y → timesOn (payOne.on callsOn) 8 m p ≠ .stuck
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [timesOn]
  | m + 1, p, a, b, s, y, h7, h9, ha_, hb, hab, h64, h65, hy => fun h => by
    simp only [timesOn, bind_stuck] at h
    rcases h with h | ⟨r, h1, h | ⟨u, -, h⟩⟩
    · exact pay_free h7 h9 (by omega) (by omega) hab h64 h65 hy h
    · cases h
    · unfold payOne at h1
      rw [on_append] at h1
      obtain ⟨t, h1, h2⟩ := h1
      obtain ⟨d1, d2, d3, d4, -, d6, d7, d8, d9, d10, d11, -⟩ := pay_digest h7 h9 (by omega) h64 h65 hy h1
      obtain ⟨e1, e2, e3, -, e5, e6, e7, e8, -⟩ := pay_record (d4.trans h7) (d6.trans h9) (by omega) (by omega) hab d7 d8 d9 h2
      rw [set8] at h
      exact pays_free m (p := { r with r8 := u - 1 }) (a := a + 10) (b := b + 8) e3 (e5.trans (d6.trans h9)) (by omega) (by omega) (by omega) e6 e7 e8 h

theorem dig_free {q : Pic} {y : Dg} (hy : Dig q y) (h9 : q.r9 = ha 0) {i : Nat} (hi : i + 3 < 2 ^ 28) : (Act.all [four fun k => same (h k) (w (i + k))]).on c q ≠ .stuck := fun h => by
  never [hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)] at h

theorem zeros (f : Nat → Option UInt64) (j : Nat) (hj : j < 4) :
    put1 (put1 (put1 (put1 f 0 (some (.ofNat 0))) 1 (some (.ofNat 0))) 2 (some (.ofNat 0))) 3 (some (.ofNat 0)) j = some (dgWord Dg.zero j) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- Past the exits of a settlement. -/
theorem past_exits {k : Nat} {m l : UInt64} (hk : k < 2 ^ 27) (hm : m.toNat ≤ 64) (hl : UInt64.ofNat 24 + (Imm.val .lsh m 6 + Imm.val .lsh m 4) = l) :
    ia k + UInt64.ofNat 8 + l = ia (k + 4 + 10 * m.toNat) := by
  subst hl
  have a : (Imm.val .lsh m 6).toNat = 64 * m.toNat := by
    show (_ <<< (sext32To64 6 &&& 63)).toNat = _
    rw [show (sext32To64 6 &&& 63) = 6 by decide, UInt64.toNat_shiftLeft, show (6 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftLeft_eq]; omega
  have b : (Imm.val .lsh m 4).toNat = 16 * m.toNat := by
    show (_ <<< (sext32To64 4 &&& 63)).toNat = _
    rw [show (sext32To64 4 &&& 63) = 4 by decide, UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq]; omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, a, b, ia_nat (by omega), ia_nat (by omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  simp only [inputBase]; omega

/-- What the lengths of the accounts are, where the first comparisons hold. -/
theorem settle_lens {q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : (Act.all (settleChecks ++ (settleAccounts ++ settleStatement))).on callsOn p = .ok q) :
    p.inp 0 = .ofNat 4 ∧ p.inp 11 = .ofNat 16896 ∧ p.inp 3415 = .ofNat 40 ∧ p.inp 4712 = .ofNat 4224 := by
  simp only [on_append] at h
  obtain ⟨r, h1, s, h2, -⟩ := h
  have r1 : r.inp = p.inp ∧ p.inp 0 = .ofNat 4 := by
    unfold settleChecks settleShape settleOwners at h1
    places at h1
    parts [] at h1
    try simp only [and_assoc] at h1
    split_ands h1
    subst h1
    exact ⟨rfl, Eq.symm (by assumption)⟩
  unfold settleAccounts isClock sameW at h2
  places at h2
  parts [] at h2
  try simp only [and_assoc] at h2
  split_ands h2
  rw [r1.1] at *
  exact ⟨r1.2, Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption)⟩

theorem settle_free {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 26)
    (far_ : p.inp 0 = .ofNat 4 → p.inp 11 = .ofNat 16896 → p.inp 3415 = .ofNat 40 → p.inp 4712 = .ofNat 4224 → 7814 ≤ k) : settleF.on callsOn p ≠ .stuck := fun h => by
  have first : ∀ {r}, (Act.all settleShape).on callsOn p = .ok r → r = { p with r7 := ia (k + 4 + 10 * (p.inp (k + 3)).toNat) } ∧ (p.inp (k + 3)).toNat ≤ 64 := fun {r} h1 => by
    unfold settleShape at h1
    places at h1
    have bin_ok : ∀ {a b : Ex} {u : UInt64}, (Ex.bin .add a b).on p = .ok u ↔ ∃ x, a.on p = .ok x ∧ ∃ y, b.on p = .ok y ∧ x + y = u := plus_ok
    parts [bin_ok] at h1
    try simp only [and_assoc] at h1
    split_ands h1
    subst h1
    have most : (p.inp (k + 3)).toNat ≤ (UInt64.ofNat 64).toNat := by assumption
    exact ⟨by rw [h6, past_exits (by omega) most (by assumption)], most⟩
  unfold settleF at h
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc settleChecks, append_free] at h
  rcases h with h | ⟨r, h1, h⟩
  · unfold settleChecks at h
    simp only [List.append_assoc, append_free] at h
    rcases h with h | ⟨r, h1, h⟩
    · unfold settleShape at h
      places at h
      never [] at h
    obtain ⟨rfl, most⟩ := first h1
    clear h1
    rcases h with h | ⟨s, h1, h⟩
    · unfold settleOwners at h
      places at h
      never [] at h
    have hs : s = { p with r7 := ia (k + 4 + 10 * (p.inp (k + 3)).toNat) } := by
      unfold settleOwners at h1
      places at h1
      take_apart [] at h1
      exact h1.symm
    subst hs
    clear h1
    rcases h with h | ⟨s, h1, h⟩
    · unfold settleAccounts isClock sameW at h
      places at h
      never [] at h
    have hs : s = { p with r7 := ia (k + 4 + 10 * (p.inp (k + 3)).toNat) } := by
      unfold settleAccounts isClock sameW at h1
      places at h1
      take_apart [] at h1
      exact h1.symm
    subst hs
    clear h1
    unfold settleStatement st at h
    places at h
    never [] at h
  · obtain ⟨l0, l1, l2, l3⟩ := settle_lens h6 hk h1
    have after := far_ l0 l1 l2 l3
    obtain ⟨a1, -, a3, a4, most, -, -, -, lo, -⟩ := settle_first h6 (by omega) h1
    clear h1
    replace a3 := a3.trans h6
    replace a4 := a4.trans h9
    rw [append_free] at h
    rcases h with h | ⟨s, h2, h⟩
    · obtain ⟨tl, hl⟩ : ∃ tl, tl = [four fun k => same (Core.h k) (st (24 + k))] := ⟨_, rfl⟩
      unfold settleTakes at h
      rw [← hl] at h
      places at h
      never [] at h
      obtain ⟨-, -, h⟩ := h
      rcases h with h | ⟨t, ht, h⟩
      · exact (fun a b d => takes_free _ (i := (r.inp 37).toNat) (y := Dg.zero) a b d h) rfl a4 (zeros _)
      · obtain ⟨al, dg⟩ := (fun a b d => takes_ok _ (i := (r.inp 37).toNat) (y := Dg.zero) a b d ht) rfl a4 (zeros _)
        subst hl
        exact dig_free (i := 6574) dg (al.r9.trans a4) (by decide) h
    obtain ⟨b1, -, b3, b4, -⟩ := settle_takes a3 a4 (by omega) (by rw [a1]; exact lo) h2
    replace b1 := b1.trans a1
    replace b3 := b3.trans a3
    replace b4 := b4.trans a4
    clear h2
    rw [append_free] at h
    have e4 : Imm.val .add (ia k) 32 = ia (k + 4) := ia_plus (j := 4) (by decide)
    rcases h with h | ⟨t, h3, h⟩
    · obtain ⟨tl, hl⟩ : ∃ tl, tl = [four fun k => same (Core.h k) (st (28 + k))] := ⟨_, rfl⟩
      unfold settlePays at h
      rw [← hl] at h
      places at h
      never [] at h
      obtain ⟨-, h⟩ := h
      have z6 : ∀ (f : Nat → Option UInt64) (u w : Option UInt64) j, j < 4 → put1 (put1 (put1 (put1 (put1 (put1 f 0 (some (.ofNat 0))) 1 (some (.ofNat 0))) 2 (some (.ofNat 0))) 3 (some (.ofNat 0))) 64 u) 65 w j =
          some (dgWord Dg.zero j) := fun f u w j hj => by
        rw [put1_ne (by omega), put1_ne (by omega)]; exact zeros _ j hj
      have m64 : (s.inp (k + 3)).toNat ≤ 64 := by rw [b1]; exact most
      rcases h with h | ⟨t, ht, h⟩
      · exact (fun a b d e f g i j => pays_free _ (a := k + 4) (b := 4729) (s := 0) (y := Dg.zero) a b d e f g i j h) (by show Imm.val .add s.r6 32 = _; rw [b3]; exact e4) b4
          (by show k + 4 + 10 * (s.inp (k + 3)).toNat < _; omega) (by show 4729 + 8 * (s.inp (k + 3)).toNat ≤ _; omega) (by omega) rfl rfl (z6 _ _ _)
      · have P := (fun a b d e f g i j l => pays_ok _ (a := k + 4) (b := 4729) (s := 0) (y := Dg.zero) a b d e f g i j l ht) (by show Imm.val .add s.r6 32 = _; rw [b3]; exact e4) b4
          (by show k + 4 + 10 * (s.inp (k + 3)).toNat < _; omega) (by show 4729 + 8 * (s.inp (k + 3)).toNat ≤ _; omega) (by omega) rfl rfl (by decide) (z6 _ _ _)
        have dg := P.dig
        subst hl
        exact dig_free (i := 6578) dg (P.r9.trans b4) (by decide) h
    obtain ⟨P, -⟩ := settle_pays b3 b4 (by omega) after (by rw [b1]; exact most) h3
    obtain ⟨u, h65, -, -⟩ := P.sum
    have t6 : t.r6 = ia k := P.r6.trans b3
    have t9 : t.r9 = ha 0 := P.r9.trans b4
    clear h3 P
    rw [append_free] at h
    rcases h with h | ⟨v', h4, h⟩
    · unfold settleSums at h
      places at h
      never [h65] at h
    have v6 : v'.r6 = ia k := by
      unfold settleSums at h4
      places at h4
      rw [on_unless] at h4
      parts [ex_and_eq, h65] at h4
      try simp only [and_assoc] at h4
      split_ands h4
      rcases h4 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> try simp only [and_assoc] at h4
      all_goals split_ands h4
      all_goals subst h4
      all_goals exact t6
    clear h4
    unfold settleWrites opener st at h
    places at h
    never [] at h

#assert_std_axioms freeze_free reclaim_free close_free open_free deposit_free claim_free takes_free pays_free settle_free

end SolanaLift.Vault.Core
