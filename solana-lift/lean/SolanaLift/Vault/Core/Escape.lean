-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Settle

/-!
# An account of the settled ledger leaves a frozen vault

`climb_ok`: the loop over the siblings leaves the root of the ledger's tree that they and the record make. `escape_acts`: an accepted escape is the model's.

An account leaves once. The places paid are the nodes of a sorted list, each an account of the program's, and `Links` is what is kept of them: between a node and the next one it names there is no
other. So a place that fits between two neighbours was not paid.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

variable {M : Type} {Q : Asked} {N : Native M} {name : Dg}

attribute [local irreducible] turbo

/-- The root over the siblings `l` of the node `y` at place `i`. -/
def climb : List Dg → Nat → Dg → Dg
  | [], _, y => y
  | s :: l, i, y => climb l (i / 2) (if i % 2 = 1 then turbo s y else turbo y s)

/-- The blocks it hashes. -/
def climbed : List Dg → Nat → Dg → List (Dg × Dg)
  | [], _, _ => []
  | s :: l, i, y => (if i % 2 = 1 then (s, y) else (y, s)) :: climbed l (i / 2) (if i % 2 = 1 then turbo s y else turbo y s)

theorem climb_path : ∀ (l : List Dg) (i : Nat) (y : Dg), i < 2 ^ l.length → (∀ b ∈ climbed l i y, Q b.1 b.2) → Path turbo Q l i y (climb l i y)
  | [], i, y, h, _ => ⟨by simpa using h, rfl⟩
  | s :: l, i, y, h, q => by
    have hi : i / 2 < 2 ^ l.length := by rw [List.length_cons, Nat.pow_succ] at h; omega
    have q1 := q _ List.mem_cons_self
    have q2 := fun b hb => q b (List.mem_cons_of_mem _ hb)
    simp only [Path, climb]
    by_cases c : i % 2 = 1
    · simp only [c, ite_true] at q1 q2 ⊢
      exact ⟨q1, climb_path l _ _ hi q2⟩
    · simp only [c, ite_false] at q1 q2 ⊢
      exact ⟨q1, climb_path l _ _ hi q2⟩

/-- One level. -/
theorem climb_one {p q : Pic} {a : Nat} {i : UInt64} {y : Dg} (h7 : p.r7 = ia a) (h9 : p.r9 = ha 0) (ha_ : a < 2 ^ 28) (h64 : p.heap 64 = some i) (hy : Dig p y)
    (h : climbOne.on callsOn p = .ok q) :
    q.inp = p.inp ∧ q.size = p.size ∧ q.r6 = p.r6 ∧ q.r7 = ia (a + 4) ∧ q.r9 = p.r9 ∧ (∃ j, q.heap 64 = some j ∧ j.toNat = i.toNat / 2) ∧
      Dig q (if i.toNat % 2 = 1 then turbo (dgF p.inp a) y else turbo y (dgF p.inp a)) := by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h7 h9 h64 y0 y1 y2 y3
  subst h7
  have odd : (Imm.val .and i 1).toNat = i.toNat % 2 := by
    show (i &&& sext32To64 1).toNat = _
    rw [show sext32To64 1 = 1 by decide, UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have half : (Imm.val .rsh i 1).toNat = i.toNat / 2 := by
    show (i >>> (sext32To64 1 &&& 63)).toNat = _
    rw [show (sext32To64 1 &&& 63) = 1 by decide, UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have e4 : Imm.val .add (ia a) 32 = ia (a + 4) := ia_plus (j := 4) (by decide)
  have is1 : ∀ {u : UInt64}, evalJcc64 .eq u (.ofNat 0) = true ↔ u.toNat = 0 := fun {u} => by
    simp only [evalJcc64, beq_iff_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp h⟩
  have is0 : ∀ {u : UInt64}, evalJcc64 .ne u (.ofNat 0) = true ↔ u.toNat ≠ 0 := fun {u} => by
    rw [cmp_ne]; exact ⟨fun h e => h (UInt64.toNat_inj.mp e), fun h e => h (by rw [e]; rfl)⟩
  unfold climbOne at h
  rw [on_unless] at h
  simp (disch := first | assumption | rfl | omega) only [imm_ok, h_ok, h64, n_ok, Option.some.injEq, exists_eq_left'] at h
  rcases h with ⟨c, h⟩ | ⟨c, h⟩
  · rw [is0, odd] at c
    rw [on_unless] at h
    simp (disch := first | assumption | rfl | omega) only [imm_ok, h_ok, h64, n_ok, Option.some.injEq, exists_eq_left'] at h
    rcases h with ⟨c', -⟩ | ⟨-, h⟩
    · rw [is1, odd] at c'; exact absurd c' c
    · parts [y0, y1, y2, y3, h64, e4] at h
      try simp only [and_assoc] at h
      split_ands h
      subst h
      rw [ite_eq_left (by omega)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, by simp only [put1_eq], half⟩, fun j hj => by simp (disch := omega) only [put1_ne, hashed_low]; rfl⟩
  · have c : i.toNat % 2 = 0 := by
      cases k : i.toNat % 2 with
      | zero => rfl
      | succ m => rw [is0.2 (by rw [odd]; omega)] at c; cases c
    parts [y0, y1, y2, y3, h64] at h
    try simp only [and_assoc] at h
    split_ands h
    rw [on_unless] at h
    simp (disch := first | assumption | rfl | omega) only [imm_ok, h_ok, put1_ne, h64, n_ok, Option.some.injEq, exists_eq_left'] at h
    rcases h with ⟨-, h⟩ | ⟨c', -⟩
    · parts [y0, y1, y2, y3, h64, e4] at h
      try simp only [and_assoc] at h
      split_ands h
      subst h
      rw [ite_eq_right (by omega)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, by simp only [put1_eq], half⟩, fun j hj => by simp (disch := omega) only [put1_ne, hashed_low]; rfl⟩
    · rw [is1.2 (by rw [odd]; exact c)] at c'; cases c'

/-- The siblings at word `a` of the input. -/
def sibs (g : Nat → UInt64) (a m : Nat) : List Dg := (List.range m).map fun j => dgF g (a + 4 * j)

theorem sibs_succ (g : Nat → UInt64) (a m : Nat) : sibs g a (m + 1) = dgF g a :: sibs g (a + 4) m := by
  unfold sibs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  show dgF g (a + 4 * (j + 1)) = dgF g (a + 4 + 4 * j)
  congr 1; omega

/-- **The root the siblings make.** -/
theorem climb_ok : ∀ (m : Nat) {p q : Pic} {a : Nat} {i : UInt64} {y : Dg}, p.r7 = ia a → p.r9 = ha 0 → a + 4 * m < 2 ^ 28 → p.heap 64 = some i → Dig p y →
    timesOn (climbOne.on callsOn) 8 m p = .ok q → q.inp = p.inp ∧ q.size = p.size ∧ q.r6 = p.r6 ∧ q.r9 = p.r9 ∧ Dig q (climb (sibs p.inp a m) i.toNat y)
  | 0, p, q, a, i, y, _, _, _, _, hy, h => by cases h; exact ⟨rfl, rfl, rfl, rfl, hy⟩
  | m + 1, p, q, a, i, y, h7, h9, ha_, h64, hy, h => by
    simp only [timesOn, bind_ok_iff] at h
    obtain ⟨r, h1, u, -, h⟩ := h
    obtain ⟨e1, e2, e3, e4, e5, ⟨j, e6, e7⟩, e8⟩ := climb_one h7 h9 (by omega) h64 hy h1
    rw [set8] at h
    obtain ⟨f1, f2, f3, f4, f5⟩ := climb_ok m (p := { r with r8 := u - 1 }) (a := a + 4) e4 (e5.trans h9) (by omega) e6 e8 h
    refine ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e5, ?_⟩
    simp only [e1, e7] at f5
    rw [sibs_succ]; exact f5

/-! ## What an escape shows -/

/-- The account's record, its place, and the other parts of the ledger's root, from the instruction's data at word `k`. -/
def recOf (g : Nat → UInt64) (k : Nat) : List Dg := [dgF g (k + 14), dgF g (k + 18), dgF g (k + 22), dgF g (k + 26), dgF g (k + 30), dgF g (k + 34)]
def accOf (g : Nat → UInt64) (k : Nat) : Dg := climb (sibs g (k + 38) 32) (slotOf (dgF g (k + 14))) (chain turbo (recOf g k))
def lowOf (g : Nat → UInt64) (k : Nat) : List Dg := [accOf g k, dgF g (k + 2), dgOf (g (k + 11)) (g 37) 0 0]
def topOf (g : Nat → UInt64) (k : Nat) : List Dg := [chain turbo (lowOf g k), dgF g (k + 6), dgOf (g (k + 10)) (g (k + 12)) (g (k + 13)) 0]

def chained : Dg → List Dg → List (Dg × Dg)
  | _, [] => []
  | x, y :: l => (x, y) :: chained (turbo x y) l

theorem chained_in : ∀ (l : List Dg) (x : Dg), (∀ b ∈ chained x l, Q b.1 b.2) → ChainIn turbo Q x l
  | [], _, _ => trivial
  | _ :: l, _, h => ⟨h _ List.mem_cons_self, chained_in l _ fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- The blocks the program hashes. -/
def escBlocks (g : Nat → UInt64) (k : Nat) : List (Dg × Dg) :=
  chained Dg.zero (recOf g k) ++ (climbed (sibs g (k + 38) 32) (slotOf (dgF g (k + 14))) (chain turbo (recOf g k)) ++ (chained Dg.zero (lowOf g k) ++ chained Dg.zero (topOf g k)))

/-- **What is shown is a record under the root.** -/
theorem opens_of {g : Nat → UInt64} {k : Nat} {root : Dg} (asked : ∀ b ∈ escBlocks g k, Q b.1 b.2) (e : root = chain turbo (topOf g k)) :
    Opens turbo Q root (slotOf (dgF g (k + 14))) (recOf g k) := by
  unfold escBlocks at asked
  simp only [List.mem_append] at asked
  refine ⟨dgF g (k + 14), accOf g k, dgF g (k + 2), dgF g (k + 6), dgOf (g (k + 11)) (g 37) 0 0, dgOf (g (k + 10)) (g (k + 12)) (g (k + 13)) 0, rfl, rfl,
    chained_in _ _ fun b hb => asked b (.inl hb), ⟨sibs g (k + 38) 32, by simp [sibs, depth], ?_⟩, chained_in _ _ fun b hb => asked b (.inr (.inr (.inl hb))),
    chained_in _ _ fun b hb => asked b (.inr (.inr (.inr hb))), e⟩
  refine climb_path _ _ _ ?_ fun b hb => asked b (.inr (.inl hb))
  rw [show (sibs g (k + 38) 32).length = 32 by simp [sibs]]
  exact Nat.mod_lt _ (by decide)

/-! ## The places paid -/

/-- The nodes of a vault: `S a b`, there is one of place `a` that names `b` as the next. No two are of one place, and between one and its next there is none. -/
structure Links (S : Nat → Nat → Prop) (paid : List (Nat × Nat)) : Prop where
  one : ∀ a b b', S a b → S a b' → b = b'
  gap : ∀ a b c d, S a b → S c d → ¬ (a < c ∧ c < b)
  all : ∀ e ∈ paid, ∃ b, S (e.1 + 1) b

/-- After the node `(a, b)` was made to name `c`, and a node `(c, b)` added. -/
def linked (S : Nat → Nat → Prop) (a b c : Nat) : Nat → Nat → Prop := fun x y => (S x y ∧ x ≠ a) ∨ (x = a ∧ y = c) ∨ (x = c ∧ y = b)

theorem Links.fresh {S : Nat → Nat → Prop} {paid : List (Nat × Nat)} (h : Links S paid) {a b i : Nat} (s : S a b) (lo : a < i + 1) (hi : i + 1 < b) : out paid i = 0 := by
  have no : ∀ e ∈ paid, e.1 ≠ i := fun e m c => by
    obtain ⟨d, hd⟩ := h.all e m
    rw [c] at hd
    exact h.gap a b (i + 1) d s hd ⟨lo, hi⟩
  clear h
  induction paid with
  | nil => rfl
  | cons e l ih => simp only [out, no e List.mem_cons_self, ite_false, Nat.zero_add]; exact ih fun x m => no x (List.mem_cons_of_mem _ m)

theorem Links.pay {S : Nat → Nat → Prop} {paid : List (Nat × Nat)} (h : Links S paid) {a b i : Nat} (s : S a b) (lo : a < i + 1) (hi : i + 1 < b) (m : Nat) :
    Links (linked S a b (i + 1)) ((i, m) :: paid) := by
  have none_ : ∀ d, ¬ S (i + 1) d := fun d hd => h.gap a b (i + 1) d s hd ⟨lo, hi⟩
  refine ⟨fun x y y' h1 h2 => ?_, fun x y z t h1 h2 h3 => ?_, fun e he => ?_⟩
  · rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h2 with ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨p', q'⟩
    · exact h.one x y y' p p'
    · exact absurd p' q
    · subst p'; exact absurd p (none_ _)
    · exact absurd p q'
    · omega
    · omega
    · subst p; exact absurd p' (none_ _)
    · omega
    · omega
  · rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h2 with ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨p', q'⟩
    · exact h.gap x y z t p p' h3
    · subst p'; exact h.gap x y z b p s h3
    · -- the new place is between `a` and `b`, so a node that spans it spans one of them or is spanned
      subst p'
      rcases Nat.lt_trichotomy x a with c | c | c
      · exact h.gap x y a b p s ⟨c, by omega⟩
      · exact q c
      · exact h.gap a b x y s p ⟨c, by omega⟩
    · subst p; subst q; exact h.gap x b z t s p' ⟨h3.1, by omega⟩
    · omega
    · omega
    · subst p; subst q; exact h.gap a y z t s p' ⟨by omega, h3.2⟩
    · omega
    · omega
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨b, .inr (.inr ⟨rfl, rfl⟩)⟩
    · obtain ⟨d, hd⟩ := h.all e he
      by_cases c : e.1 + 1 = a
      · exact ⟨i + 1, .inr (.inl ⟨c, rfl⟩)⟩
      · exact ⟨d, .inl ⟨hd, c⟩⟩

/-! ## The instruction -/

theorem place_is (x : UInt64) : (Imm.val .rsh (Imm.val .lsh x 32) 32).toNat = x.toNat % 2 ^ 32 := by
  show ((x <<< (sext32To64 32 &&& 63)) >>> (sext32To64 32 &&& 63)).toNat = _
  rw [show (sext32To64 32 &&& 63) = 32 by decide, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := x.toNat_lt; omega

theorem place_slot (g : Nat → UInt64) (i : Nat) : (g i).toNat % 2 ^ 32 = slotOf (dgF g i) := rfl

/-- `q` is `p` with the digest `y` and other words in the block of the compression. -/
structure Now (p q : Pic) (y : Dg) : Prop where
  inp : q.inp = p.inp
  size : q.size = p.size
  r6 : q.r6 = p.r6
  r9 : q.r9 = p.r9
  heap : ∀ j, 60 ≤ j → q.heap j = p.heap j
  dig : Dig q y

theorem Now.trans {p q r : Pic} {y z : Dg} (h : Now p q y) (k : Now q r z) : Now p r z :=
  ⟨k.inp.trans h.inp, k.size.trans h.size, k.r6.trans h.r6, k.r9.trans h.r9, fun j hj => (k.heap j hj).trans (h.heap j hj), k.dig⟩

theorem absorb_ok {p q : Pic} {y : Dg} {f : Nat → Ex} {as : List Act} {v0 v1 v2 v3 : UInt64} (h9 : p.r9 = ha 0) (hy : Dig p y)
    (hf : ∀ hp : Nat → Option UInt64, (∀ j, 60 ≤ j → hp j = p.heap j) → ∀ u, ((f 0).on { p with heap := hp } = .ok u → u = v0) ∧ ((f 1).on { p with heap := hp } = .ok u → u = v1) ∧
      ((f 2).on { p with heap := hp } = .ok u → u = v2) ∧ ((f 3).on { p with heap := hp } = .ok u → u = v3))
    (h : (Act.all (absorb f :: as)).on callsOn p = .ok q) : ∃ r, Now p r (turbo y (dgOf v0 v1 v2 v3)) ∧ (Act.all as).on callsOn r = .ok q := by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h9 y0 y1 y2 y3
  parts [y0, y1, y2, y3] at h
  obtain ⟨u0, e0, u1, e1, u2, e2, u3, e3, -, h⟩ := h
  cases (hf _ (fun j hj => rfl) u0).1 e0
  cases (hf _ (fun j hj => put1_ne (by omega)) u1).2.1 e1
  cases (hf _ (fun j hj => by simp (disch := omega) only [put1_ne]) u2).2.2.1 e2
  cases (hf _ (fun j hj => by simp (disch := omega) only [put1_ne]) u3).2.2.2 e3
  refine ⟨_, ?_, h⟩
  exact ⟨rfl, rfl, rfl, rfl, fun j hj => by simp (disch := omega) only [hashed_high, put1_ne], fun j hj => hashed_low hj⟩

theorem absorb_x {p q : Pic} {y : Dg} {k j : Nat} {as : List Act} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hy : Dig p y) (hj : 8 * (j + 3) < 32768) (hk : k + (j + 3) < 2 ^ 29)
    (h : (Act.all (absorb (fun i => x (j + i)) :: as)).on callsOn p = .ok q) : ∃ r, Now p r (turbo y (dgF p.inp (k + j))) ∧ (Act.all as).on callsOn r = .ok q := by
  refine absorb_ok h9 hy (fun hp _ u => ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩) h
  · exact ((x_ok (p := { p with heap := hp }) h6 (by omega) (by omega)).1 e).2.symm
  · exact ((x_ok (p := { p with heap := hp }) h6 (by omega) (by omega)).1 e).2.symm
  · exact ((x_ok (p := { p with heap := hp }) h6 (by omega) (by omega)).1 e).2.symm
  · exact ((x_ok (p := { p with heap := hp }) h6 (by omega) (by omega)).1 e).2.symm

theorem absorb_h {p q : Pic} {y z : Dg} {as : List Act} (h9 : p.r9 = ha 0) (hy : Dig p y) (hz : ∀ j, j < 4 → p.heap (66 + j) = some (dgWord z j))
    (h : (Act.all (absorb (fun i => Core.h (66 + i)) :: as)).on callsOn p = .ok q) : ∃ r, Now p r (turbo y z) ∧ (Act.all as).on callsOn r = .ok q := by
  have := absorb_ok (v0 := dgWord z 0) (v1 := dgWord z 1) (v2 := dgWord z 2) (v3 := dgWord z 3) h9 hy (fun hp e u => ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩) h
  · rwa [dgOf_dgWord] at this
  · have b := (h_ok (p := { p with heap := hp }) h9 (by decide)).1 a; rw [show ({ p with heap := hp } : Pic).heap = hp from rfl, e _ (by decide), hz 0 (by decide)] at b; exact (Option.some.inj b).symm
  · have b := (h_ok (p := { p with heap := hp }) h9 (by decide)).1 a; rw [show ({ p with heap := hp } : Pic).heap = hp from rfl, e _ (by decide), hz 1 (by decide)] at b; exact (Option.some.inj b).symm
  · have b := (h_ok (p := { p with heap := hp }) h9 (by decide)).1 a; rw [show ({ p with heap := hp } : Pic).heap = hp from rfl, e _ (by decide), hz 2 (by decide)] at b; exact (Option.some.inj b).symm
  · have b := (h_ok (p := { p with heap := hp }) h9 (by decide)).1 a; rw [show ({ p with heap := hp } : Pic).heap = hp from rfl, e _ (by decide), hz 3 (by decide)] at b; exact (Option.some.inj b).symm

theorem fresh_ok {p q : Pic} {as : List Act} (h9 : p.r9 = ha 0) (h : (Act.all (fresh :: as)).on callsOn p = .ok q) : ∃ r, Now p r Dg.zero ∧ (Act.all as).on callsOn r = .ok q := by
  parts [] at h
  refine ⟨_, ?_, h⟩
  exact ⟨rfl, rfl, rfl, rfl, fun j hj => by simp (disch := omega) only [put1_ne], fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl⟩

/-- The digest put by, to be a block of the next. -/
theorem keep_ok {p q : Pic} {y : Dg} {as : List Act} (h9 : p.r9 = ha 0) (hy : Dig p y) (h : (Act.all ((four fun k => putH (66 + k) (Core.h k)) :: as)).on callsOn p = .ok q) :
    ∃ r, r.inp = p.inp ∧ r.size = p.size ∧ r.r6 = p.r6 ∧ r.r9 = p.r9 ∧ (∀ j, j < 4 → r.heap (66 + j) = some (dgWord y j)) ∧ (Act.all as).on callsOn r = .ok q := by
  parts [hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)] at h
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- The record's digest. -/
theorem record_ok {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) (h : (Act.all escapeRecord).on callsOn p = .ok q) :
    Now p q (chain turbo (recOf p.inp k)) := by
  unfold escapeRecord at h
  obtain ⟨a0, n0, h⟩ := fresh_ok h9 h
  obtain ⟨a1, n1, h⟩ := absorb_x (n0.r6.trans h6) (n0.r9.trans h9) n0.dig (by decide) (by omega) h
  have N1 := n0.trans n1; rw [n0.inp] at N1; clear n0 n1
  obtain ⟨a2, n2, h⟩ := absorb_x (N1.r6.trans h6) (N1.r9.trans h9) N1.dig (by decide) (by omega) h
  have N2 := N1.trans n2; rw [N1.inp] at N2; clear N1 n2
  obtain ⟨a3, n3, h⟩ := absorb_x (N2.r6.trans h6) (N2.r9.trans h9) N2.dig (by decide) (by omega) h
  have N3 := N2.trans n3; rw [N2.inp] at N3; clear N2 n3
  obtain ⟨a4, n4, h⟩ := absorb_x (N3.r6.trans h6) (N3.r9.trans h9) N3.dig (by decide) (by omega) h
  have N4 := N3.trans n4; rw [N3.inp] at N4; clear N3 n4
  obtain ⟨a5, n5, h⟩ := absorb_x (N4.r6.trans h6) (N4.r9.trans h9) N4.dig (by decide) (by omega) h
  have N5 := N4.trans n5; rw [N4.inp] at N5; clear N4 n5
  obtain ⟨r, n6, h⟩ := absorb_x (N5.r6.trans h6) (N5.r9.trans h9) N5.dig (by decide) (by omega) h
  cases on_nil.1 h
  have := N5.trans n6; rw [N5.inp] at this; exact this

/-- Up to the root: what the program checked before it writes. -/
theorem escape_first {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27)
    (h : (Act.all (escapeRecord ++ (escapeClimb ++ escapeRoot))).on callsOn p = .ok q) :
    q.inp = p.inp ∧ q.size = p.size ∧ q.r6 = p.r6 ∧ q.r9 = p.r9 ∧ dgF p.inp (v 4) = chain turbo (topOf p.inp k) := by
  rw [on_append] at h
  obtain ⟨r, h1, h⟩ := h
  have N := record_ok h6 h9 hk h1
  -- the climb
  rw [on_append] at h
  obtain ⟨s, h2, h⟩ := h
  have r6 := N.r6.trans h6
  have r9 := N.r9.trans h9
  unfold escapeClimb escPlace at h2
  parts [] at h2
  try simp only [and_assoc] at h2
  obtain ⟨-, s, h2, rfl⟩ := h2
  have e38 : Imm.val .add r.r6 304 = ia (k + 38) := by rw [r6]; exact ia_plus (j := 38) (by decide)
  have dz : ∀ (f : Option UInt64) j, j < 4 → put1 r.heap 64 f j = some (dgWord (chain turbo (recOf p.inp k)) j) := fun f j hj => (put1_ne (by omega)).trans (N.dig j hj)
  obtain ⟨c1, c2, c3, c4, c5⟩ := (fun a b d e f => climb_ok 32 (a := k + 38) (i := Imm.val .rsh (Imm.val .lsh (r.inp (k + 14)) 32) 32) (y := chain turbo (recOf p.inp k)) a b d e f h2) e38 r9 (by omega)
    (by simp only [put1_eq]) (dz _)
  have cz : Dig s (accOf p.inp k) := by
    rw [place_is, place_slot r.inp (k + 14)] at c5
    simp only [N.inp] at c5
    exact c5
  replace c1 := c1.trans N.inp
  replace c2 := c2.trans N.size
  replace c3 := c3.trans N.r6
  replace c4 := c4.trans N.r9
  clear h2 c5 N
  -- the two digests over it
  unfold escapeRoot at h
  obtain ⟨t, t1, t2, t3, t4, t5, h⟩ := keep_ok (c4.trans h9) cz h
  obtain ⟨b0, m0, h⟩ := fresh_ok (t4.trans (c4.trans h9)) h
  obtain ⟨b1, m1, h⟩ := absorb_h (m0.r9.trans (t4.trans (c4.trans h9))) m0.dig (fun j hj => (m0.heap _ (by omega)).trans (t5 j hj)) h
  have M1 := m0.trans m1
  obtain ⟨b2, m2, h⟩ := absorb_x (M1.r6.trans (t3.trans (c3.trans h6))) (M1.r9.trans (t4.trans (c4.trans h9))) M1.dig (by decide) (by omega) h
  have M2 := M1.trans m2
  rw [M1.inp, t1, c1] at M2
  have i2 : b2.inp = p.inp := M2.inp.trans (t1.trans c1)
  have six2 : b2.r6 = ia k := M2.r6.trans (t3.trans (c3.trans h6))
  have nine2 : b2.r9 = ha 0 := M2.r9.trans (t4.trans (c4.trans h9))
  have A := fun hf => absorb_ok (v0 := p.inp (k + 11)) (v1 := p.inp 37) (v2 := .ofNat 0) (v3 := .ofNat 0) nine2 M2.dig hf h
  obtain ⟨b3, m3, h⟩ := A fun hp _ u => by
    refine ⟨fun e => ?_, fun e => ?_, fun e => (n_ok.1 e).symm, fun e => (n_ok.1 e).symm⟩
    · rw [← ((x_ok (p := { b2 with heap := hp }) (j := 11) six2 (by decide) (by omega)).1 e).2]; exact congrFun i2 _
    · rw [← ((w_ok (p := { b2 with heap := hp }) (i := v 25) (by decide)).1 e).2]; exact congrFun i2 _
  have M3 : Now t b3 (chain turbo (lowOf p.inp k)) := M2.trans m3
  have six3 : b3.r6 = ia k := M3.r6.trans (t3.trans (c3.trans h6))
  have nine3 : b3.r9 = ha 0 := M3.r9.trans (t4.trans (c4.trans h9))
  have i3 : b3.inp = p.inp := M3.inp.trans (t1.trans c1)
  have z3 : b3.size = p.size := M3.size.trans (t2.trans c2)
  have g3 := M3.dig
  have r63 : b3.r6 = p.r6 := six3.trans h6.symm
  have r93 : b3.r9 = p.r9 := nine3.trans h9.symm
  clear M1 M2 M3 m0 m1 m2 m3
  obtain ⟨u, u1, u2, u3, u4, u5, h⟩ := keep_ok nine3 g3 h
  obtain ⟨b4, m0, h⟩ := fresh_ok (u4.trans nine3) h
  obtain ⟨b5, m1, h⟩ := absorb_h (m0.r9.trans (u4.trans nine3)) m0.dig (fun j hj => (m0.heap _ (by omega)).trans (u5 j hj)) h
  have M1 := m0.trans m1
  obtain ⟨b6, m2, h⟩ := absorb_x (M1.r6.trans (u3.trans six3)) (M1.r9.trans (u4.trans nine3)) M1.dig (by decide) (by omega) h
  have M2 := M1.trans m2
  rw [M1.inp, u1, i3] at M2
  have i6 : b6.inp = p.inp := M2.inp.trans (u1.trans i3)
  have six6 : b6.r6 = ia k := M2.r6.trans (u3.trans six3)
  have nine6 : b6.r9 = ha 0 := M2.r9.trans (u4.trans nine3)
  have A := fun hf => absorb_ok (v0 := p.inp (k + 10)) (v1 := p.inp (k + 12)) (v2 := p.inp (k + 13)) (v3 := .ofNat 0) nine6 M2.dig hf h
  obtain ⟨b7, m3, h⟩ := A fun hp _ w => by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => (n_ok.1 e).symm⟩
    · rw [← ((x_ok (p := { b6 with heap := hp }) (j := 10) six6 (by decide) (by omega)).1 e).2]; exact congrFun i6 _
    · rw [← ((x_ok (p := { b6 with heap := hp }) (j := 12) six6 (by decide) (by omega)).1 e).2]; exact congrFun i6 _
    · rw [← ((x_ok (p := { b6 with heap := hp }) (j := 13) six6 (by decide) (by omega)).1 e).2]; exact congrFun i6 _
  have M3 : Now u b7 (chain turbo (topOf p.inp k)) := M2.trans m3
  have i7 : b7.inp = p.inp := M3.inp.trans (u1.trans i3)
  obtain ⟨rfl, e⟩ := dig_dgF (i := v 4) M3.dig (M3.r9.trans (u4.trans nine3)) (by decide) h
  rw [i7] at e
  exact ⟨i7, M3.size.trans (u2.trans z3), M3.r6.trans (u3.trans r63), M3.r9.trans (u4.trans r93), e⟩

theorem Holds.escape {P : Port} {L L' : UInt64} {f g : Nat → UInt64} (h : Holds P L f) {a : UInt64} {i : Nat} (rich : a.toNat ≤ P.v.lamports) (l : L' = L - a) (g3 : g 3 = f 3 - a)
    (g32 : (g 32).toNat = P.v.left + a.toNat) (same : ∀ i, i < 2112 → i ≠ 3 → i ≠ 32 → g i = f i) :
    Holds ⟨{ P.v with escaped := (i, a.toNat) :: P.v.escaped, lamports := P.v.lamports - a.toNat }, P.sent, P.window, P.gap⟩ L' g := by
  subst l
  have r := h.rent; have a3 := h.held
  have s1 : (f 3 - a).toNat = (f 3).toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have s2 : (L - a).toNat = L.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have low : ∀ i, i < 64 → i ≠ 3 → i ≠ 32 → g i = f i := fun i hi a b => same i (by omega) a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.few, h.gap, fun i to n t a b c => (h.waits i to n t a b c).congr (fun k hk => ?_) rfl .rfl⟩
  · rw [low 0] <;> first | exact h.tag | decide
  · rw [low 1] <;> first | exact h.frozen | decide
  · rw [g3, s1, a3]
  · rw [low 2, g3, s1, s2] <;> first | omega | decide
  · exact (dgF_congr fun k hk => low _ (by omega) (by omega) (by omega)).trans h.root
  · rw [low 20] <;> first | exact h.window | decide
  · rw [low 21] <;> first | exact h.lease | decide
  · rw [low 22] <;> first | exact h.wind | decide
  · rw [low 20, low 21, low 22] <;> first | exact h.bounds | decide
  · rw [low 23] <;> first | exact h.settled | decide
  · rw [low 23] <;> first | exact h.early | decide
  · rw [low 24] <;> first | exact h.made | decide
  · rw [low 25] <;> first | exact h.inbox | decide
  · rw [low 26] <;> first | exact h.sum | decide
  · rw [low 26] <;> first | exact h.sum62 | decide
  · rw [low 27] <;> first | exact h.taken | decide
  · rw [low 29] <;> first | exact h.exits | decide
  · rw [g32]; show _ = ((a.toNat :: P.v.escaped.map (·.2))).sum; rw [List.sum_cons, Nat.add_comm]; rfl
  · have := ent_range i; unfold vaultWords queue at this; exact same _ (by omega) (by omega) (by omega)

/-- **An accepted escape is the model's**: a Solana account of the settled ledger has its lamports at its own address, once. `S` is the nodes of the vault before; after, the list has the
account's place in it. -/
theorem escape_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) (after : 7297 ≤ k) (h : escapeF.on callsOn p = .ok q)
    (asked : ∀ b ∈ escBlocks p.inp k, Q b.1 b.2) {P : Port} {clock : Nat} (since : Since turbo Q N name clock P) (hP : Holds P (p.inp (lamports V)) (vw p.inp))
    {S : Nat → Nat → Prop} (links : Links S P.v.escaped) (node : S (p.inp (dat nodeP + 5)).toNat (p.inp (dat nodeP + 6)).toNat) (now : Nat) :
    ∃ i m P', Acts turbo Q N name now P [(dgF p.inp (key escTo), m)] P' ∧ Holds P' (q.inp (lamports V)) (vw q.inp) ∧ i = slotOf (dgF p.inp (key escTo)) ∧
      Links (linked S (p.inp (dat nodeP + 5)).toNat (p.inp (dat nodeP + 6)).toNat (i + 1)) P'.v.escaped ∧
      (q.inp (dat nodeP + 6)).toNat = i + 1 ∧ (q.inp (dat nodeN + 5)).toNat = i + 1 ∧ q.inp (dat nodeN + 6) = p.inp (dat nodeP + 6) ∧ q.inp (dat nodeN) = .ofNat tagNode ∧
      q.inp (lamports escTo) = p.inp (lamports escTo) + .ofNat m := by
  unfold escapeF at h
  rw [← List.append_assoc escapeClimb, ← List.append_assoc escapeRecord, on_append] at h
  obtain ⟨r, h1, h⟩ := h
  unfold escapeChecks shape vaultIs mine sameX sameW at h1
  places at h1
  take_apart [] at h1
  subst h1
  rw [on_append] at h
  obtain ⟨s, h2, h⟩ := h
  obtain ⟨s1, -, s6, s9, root⟩ := escape_first h6 h9 hk h2
  clear h2
  replace s6 := s6.trans h6
  replace s9 := s9.trans h9
  unfold escapeLeaves pay escPlace at h
  places at h
  take_apart [] at h
  subst h
  have froz : P.v.frozen = true := hP.ended (by unfold vw; places; exact Eq.symm ‹UInt64.ofNat 1 = p.inp 13›)
  have kept := reached_kept (port_reached since)
  have who : dgF p.inp (k + 14) = dgF p.inp (key escTo) := by
    refine dgF_inj.2 ⟨?_, ?_, ?_, ?_⟩ <;> (places; assumption)
  have pl : (Imm.val .rsh (Imm.val .lsh (s.inp (k + 14)) 32) 32).toNat = slotOf (dgF p.inp (k + 14)) := by rw [place_is, s1]; rfl
  obtain ⟨i, hi⟩ : ∃ i, i = slotOf (dgF p.inp (k + 14)) := ⟨_, rfl⟩
  have i32 : i < 2 ^ 32 := by rw [hi]; exact Nat.mod_lt _ (by decide)
  have pl1 : (Imm.val .add (Imm.val .rsh (Imm.val .lsh (s.inp (k + 14)) 32) 32) 1).toNat = i + 1 := by
    show (_ + sext32To64 1).toNat = _
    rw [show sext32To64 1 = 1 by decide, UInt64.toNat_add, pl, ← hi]; simp only [UInt64.reduceToNat]; omega
  have lo : (s.inp 3421).toNat < (Imm.val .add (Imm.val .rsh (Imm.val .lsh (s.inp (k + 14)) 32) 32) 1).toNat := by assumption
  have up : (Imm.val .add (Imm.val .rsh (Imm.val .lsh (s.inp (k + 14)) 32) 32) 1).toNat < (s.inp 3422).toNat := by assumption
  rw [pl1] at lo up
  have rich : (s.inp (k + 23)).toNat ≤ (s.inp 15).toNat := by assumption
  have cover : (s.inp 41 + (s.inp 44 + s.inp (k + 23))).toNat ≤ (s.inp 39).toNat := by assumption
  rw [s1] at lo up rich cover
  have n60 : (p.inp (k + 23)).toNat < (UInt64.ofNat (2 ^ 60)).toNat := by assumption
  have n60 : (p.inp (k + 23)).toNat < 2 ^ 60 := n60
  have n0 : p.inp (k + 23) ≠ UInt64.ofNat 0 := by assumption
  have m0 : p.inp (k + 22) ≠ UInt64.ofNat 0 := by assumption
  have m3 : (p.inp (k + 22)).toNat ≤ (UInt64.ofNat 3).toNat := by assumption
  have m3 : (p.inp (k + 22)).toNat ≤ 3 := m3
  have a3 : (p.inp 15).toNat = P.v.lamports := hP.held
  have e41 : (p.inp 41).toNat = amt P.v.exits := hP.exits
  have e39 : (p.inp 39).toNat = P.v.taken := hP.taken
  have e44 : (p.inp 44).toNat = P.v.left := hP.left
  have cov := kept.covered
  have all : amt P.v.deposits < 2 ^ 62 := by rw [← hP.sum]; exact hP.sum62
  have tk : P.v.taken ≤ amt P.v.deposits := by have := amt_take_drop P.v.deposits P.v.inbox; unfold Vault.taken; omega
  have l44 : (p.inp 44 + p.inp (k + 23)).toNat = P.v.left + (p.inp (k + 23)).toNat := by rw [UInt64.toNat_add]; omega
  rw [UInt64.toNat_add, l44] at cover
  have kind : (dgF p.inp (k + 22)).a = 1#64 ∨ (dgF p.inp (k + 22)).a = 2#64 ∨ (dgF p.inp (k + 22)).a = 3#64 := by
    show (p.inp (k + 22)).toBitVec = _ ∨ (p.inp (k + 22)).toBitVec = _ ∨ (p.inp (k + 22)).toBitVec = _
    have ne : (p.inp (k + 22)).toNat ≠ 0 := fun e => m0 (UInt64.toNat_inj.mp e)
    have := m3
    rcases (by omega : (p.inp (k + 22)).toNat = 1 ∨ (p.inp (k + 22)).toNat = 2 ∨ (p.inp (k + 22)).toNat = 3) with e | e | e
    · exact .inl (BitVec.eq_of_toNat_eq e)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq e))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq e))
  have lam : lamportsOf (recOf p.inp k) = (p.inp (k + 23)).toNat := ite_eq_left kind
  have op := opens_of (Q := Q) asked (hP.root.symm.trans root)
  rw [← hi] at op
  have fresh_ := links.fresh node lo up
  have some_ : 0 < (p.inp (k + 23)).toNat := Nat.pos_of_ne_zero fun e => n0 (UInt64.toNat_inj.mp e)
  refine ⟨i, (p.inp (k + 23)).toNat, ⟨_, P.sent, P.window, P.gap⟩, .rest P [(_, _)] _ (.escape P.v i _ (recOf p.inp k) none _ froz op ?_ some_ (by rw [fresh_, lam]; omega) (by omega) (by omega)) rfl rfl rfl,
    hP.escape (i := i) (a := p.inp (k + 23)) (by omega) ?_ ?_ ?_ fun j hj a b => ?_, by rw [hi, who], links.pay node lo up _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← who, ← lam]; exact .itself _ _ _ _ _ _ _ kind
  · places; far []; rw [s1]
  · unfold vw; places; far []; rw [s1]
  · unfold vw; places; far []; rw [s1]; exact l44
  · unfold vw; places; far []; rw [s1]
  · places; far []; exact pl1
  · places; far []; exact pl1
  · places; far []; rw [s1]
  · places; far []
  · places; far []; rw [s1, UInt64.ofNat_toNat]

#assert_std_axioms climb_ok climb_path opens_of Links.fresh Links.pay escape_first escape_acts

end SolanaLift.Vault.Core
