-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Progress
import SolanaLift.Vault.Taken

/-!
# An input that is laid out is walked through

`Walk.walked` says of a walk over the accounts that went through what it left. `starts` is the converse: where the input is laid out as the runtime lays it out (`Laid`), the walk goes through, for any
number of accounts up to 32 of which any may be given twice, and a handler begins (`Began`) with just these accounts and this data.

`Stm.eval_le`: more rounds change nothing of a statement that ended, so there is one memory that a statement leaves.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## One outcome -/

section
variable {S : Runtime} {fs : List Stm}

theorem Stm.evalWith_more {again more : Nat → Stm → GuestMem → Res} (h : ∀ d s g g', again d s g = .ok g' → more d s g = .ok g') : ∀ (s : Stm) {d : Nat} {g g' : GuestMem}, s.evalWith S fs again d g = .ok g' → s.evalWith S fs more d g = .ok g'
  | .skip, _, _, _, e | .st .., _, _, _, e | .sys .., _, _, _, e | .ask .., _, _, _, e | .refuse _, _, _, _, e | .raw _, _, _, _, e => e
  | .seq a b, d, g, g', e => by
    obtain ⟨m, h1, h2⟩ := Res.bind_ok (show (a.evalWith S fs again d g).bind (b.evalWith S fs again d) = _ from e)
    show (a.evalWith S fs more d g).bind (b.evalWith S fs more d) = _
    rw [evalWith_more h a h1]; exact evalWith_more h b h2
  | .unless t s, d, g, g', e => by
    simp only [Stm.evalWith] at e ⊢
    split at e
    · cases e
    · exact e
    · exact evalWith_more h s e
  | .loop s t, d, g, g', e => by
    simp only [Stm.evalWith] at e ⊢
    obtain ⟨m, h1, h2⟩ := Res.bind_ok e
    rw [evalWith_more h s h1]
    show (match t.val m with | none => Res.no | some true => more d (.loop s t) m | some false => .ok m) = _
    split at h2
    · cases h2
    · rename_i q; rw [q]; exact h _ _ _ _ h2
    · rename_i q; rw [q]; exact h2
  | .ite t a b, d, g, g', e => by
    simp only [Stm.evalWith] at e ⊢
    split at e
    · cases e
    · exact evalWith_more h a e
    · exact evalWith_more h b e
  | .call f, d, g, g', e => by
    simp only [Stm.evalWith] at e ⊢
    split at e
    · rename_i q
      rw [ite_eq_left q]
      split at e
      · exact h _ _ _ _ e
      · cases e
    · cases e

theorem Stm.eval_more : ∀ (n : Nat) {d : Nat} {s : Stm} {g g' : GuestMem}, s.eval S fs n d g = .ok g' → s.eval S fs (n + 1) d g = .ok g'
  | 0, _, _, _, _, e => by cases e
  | n + 1, _, s, _, _, e => Stm.evalWith_more (fun _ _ _ _ => eval_more n) s e

theorem Stm.eval_le {n k d : Nat} {s : Stm} {g g' : GuestMem} (l : n ≤ k) (e : s.eval S fs n d g = .ok g') : s.eval S fs k d g = .ok g' := by
  induction l with
  | refl => exact e
  | step _ ih => exact eval_more _ ih

/-- **A statement leaves one memory**, however many rounds it is given. -/
theorem Stm.eval_one {n k d : Nat} {s : Stm} {g a b : GuestMem} (h : s.eval S fs n d g = .ok a) (h' : s.eval S fs k d g = .ok b) : a = b := by
  have := (Stm.eval_le (Nat.le_max_left n k) h).symm.trans (Stm.eval_le (Nat.le_max_right n k) h')
  cases this; rfl
end

theorem Thru.one {S : Runtime} {d n : Nat} {s : Stm} {g a b : GuestMem} (t : Thru S d s g a) (h : s.eval S statements n d g = .ok b) : b = a := by
  obtain ⟨k, e⟩ := t.ok; exact Stm.eval_one h e

/-! ## An input laid out -/

/-- The bytes from an account to the next. -/
def stride (len : Nat) : Nat := (len + 10343) / 8 * 8

/-- **The runtime's input**: `c` accounts, whose places are `P` and whose headers are at `A` with `L` bytes of data each, and then the `l` bytes of the instruction's data at `D`. What is given again is one byte that says
which it is, and seven more. -/
structure Laid (g : GuestMem) (c : Nat) (P A L : Nat → Nat) (D l : Nat) : Prop where
  few : c ≤ maxAccounts
  count : wd g input = some (.ofNat c)
  first : P 0 = input + 8
  each : ∀ k, k < c → (g.load .b1 (.ofNat (P k)) = some 0xff ∧ A k = P k ∧ wd g (P k + aLen) = some (.ofNat (L k)) ∧ L k ≤ maxLen ∧ P (k + 1) = P k + stride (L k)) ∨
    ∃ j, j < k ∧ g.load .b1 (.ofNat (P k)) = some (.ofNat j) ∧ A k = A j ∧ L k = L j ∧ P (k + 1) = P k + 8
  data : D = P c + 8
  long : wd g (P c) = some (.ofNat l)
  most : l ≤ maxLen

section
variable {S : Runtime} {d : Nat} {g0 g g' m : GuestMem} {c D l k : Nat} {P A L : Nat → Nat}

/-- Where the first `k` accounts are. -/
theorem Laid.places (La : Laid g0 c P A L D l) : ∀ k, k ≤ c → input + 8 ≤ P k ∧ P k ≤ input + 8 + k * step ∧
    (∀ i, i < k → input + 8 ≤ A i ∧ wd g0 (A i + aLen) = some (.ofNat (L i)) ∧ L i ≤ maxLen ∧ A i + span (L i) ≤ P k) ∧
    ∀ i j, i < k → j < k → (A i = A j ∧ L i = L j) ∨ A i + span (L i) ≤ A j ∨ A j + span (L j) ≤ A i
  | 0, _ => ⟨by rw [La.first]; exact Nat.le_refl _, by rw [La.first]; omega, fun i h => absurd h (Nat.not_lt_zero _), fun i j h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨lo, hi, each, ap⟩ := places La k (by omega)
    have cs : step = 16788216 := rfl
    have cm : maxLen = 16777216 := rfl
    have ns : (k + 1) * step = k * step + step := Nat.succ_mul _ _
    have wide : ∀ n, span n ≤ stride n := fun n => by simp only [span, stride, aData, growth]; omega
    -- What is said of the new one, and of it with those before.
    have go : input + 8 ≤ A k ∧ wd g0 (A k + aLen) = some (.ofNat (L k)) ∧ L k ≤ maxLen ∧ A k + span (L k) ≤ P (k + 1) ∧ P k ≤ P (k + 1) ∧ P (k + 1) ≤ P k + step ∧
        ∀ j, j < k → (A k = A j ∧ L k = L j) ∨ A k + span (L k) ≤ A j ∨ A j + span (L j) ≤ A k := by
      rcases La.each k (by omega) with ⟨-, a, w, s, n⟩ | ⟨j, hj, -, a, b, n⟩
      · have := wide (L k)
        have st : stride (L k) ≤ step := by simp only [stride]; omega
        exact ⟨by omega, by rw [a]; exact w, s, by omega, by omega, by omega, fun j hj => .inr (.inr (by have := (each j hj).2.2.2; omega))⟩
      · obtain ⟨e1, e2, e3, e4⟩ := each j hj
        rw [a, b]
        exact ⟨e1, e2, e3, by omega, by omega, by omega, fun i hi => ap j i hj hi⟩
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := go
    refine ⟨by omega, by omega, fun i hi => ?_, fun i j hi hj => ?_⟩
    · by_cases e : i = k
      · subst e; exact ⟨n1, n2, n3, n4⟩
      · obtain ⟨e1, e2, e3, e4⟩ := each i (by omega); exact ⟨e1, e2, e3, by omega⟩
    · by_cases e : i = k <;> by_cases e' : j = k
      · subst e; subst e'; exact .inl ⟨rfl, rfl⟩
      · subst e; exact n7 j (by omega)
      · subst e'
        rcases n7 i (by omega) with ⟨a, b⟩ | a | a
        · exact .inl ⟨a.symm, b.symm⟩
        · exact .inr (.inr a)
        · exact .inr (.inl a)
      · exact ap i j (by omega) (by omega)

/-! ## Statements that go through -/

theorem test_val {t : Test} {x y : UInt64} (ha : t.a.val g = some x) (hb : t.b.val g = some y) : t.val g = some (evalJcc64 t.op x y) := by
  show (t.a.val g).bind (fun a => (t.b.val g).map (evalJcc64 t.op a)) = _
  rw [ha, hb]; rfl

/-- A word is stored in the heap. -/
theorem st_goes {fs : List Stm} {a e : E} {p : Nat} {v : UInt64} (F : Flat g) (R : Roomy 32768 g) (hp : heap ≤ p ∧ p + 8 ≤ heap + 32768) (ha : a.val g = some (.ofNat p)) (he : e.val g = some v) :
    ∃ m, (∀ n d, (Stm.st .b8 a 0 e).eval S fs (n + 1) d g = .ok m) ∧ Keeps [(p, 8)] g m ∧ wd m p = some v := by
  have h0 : heap = 12884901888 := rfl
  have np : (UInt64.ofNat p).toNat = p := lit_toNat (by omega)
  obtain ⟨m, hm⟩ := store_some F (w := .b8) (a := .ofNat p) v (heap_there R (by rw [np]; exact hp)) (by rw [np]; omega)
  have K := store_keeps F hm
  rw [np] at K
  refine ⟨m, fun n d => ?_, K, store_load F hm⟩
  show Res.of ((a.val g).bind fun a => (e.val g).bind fun v => g.store .b8 (a + off (.ofNat 0)) v) = _
  rw [ha, he, Option.bind_some, Option.bind_some, off_zero, UInt64.add_zero, hm]; rfl

theorem put_goes_ {fs : List Stm} {e : E} {p : Nat} {v : UInt64} (F : Flat g) (R : Roomy 32768 g) (hp : heap ≤ p ∧ p + 8 ≤ heap + 32768) (he : e.val g = some v) :
    ∃ m, (∀ n d, (put p e).eval S fs (n + 1) d g = .ok m) ∧ Keeps [(p, 8)] g m ∧ wd m p = some v := st_goes F R hp rfl he

theorem Keeps.other {p q : Nat} (K : Keeps [(p, 8)] g m) (F : Flat g) (hq : q < 2 ^ 40) (o : q + 8 ≤ p ∨ p + 8 ≤ q) : Vault.wd m q = Vault.wd g q :=
  K.wd F (by omega) fun x hx => by cases List.mem_singleton.1 hx; exact o

theorem Keeps.owned {p : Nat} (K : Keeps [(p, 8)] g m) (a : heap ≤ p) (b : p + 8 ≤ heap + 1200) : Keeps own_ g m :=
  K.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; exact ⟨a, b⟩⟩

/-- What the walk writes is no part of the input. -/
theorem input_same (F : Flat g0) (K : Keeps own_ g0 g) {w : MemWidth} {p : Nat} (a : input ≤ p) (b : p < 2 ^ 42) : g.load w (.ofNat p) = g0.load w (.ofNat p) :=
  K.load F (by
    rw [lit_toNat (by omega)]; intro x hx; cases List.mem_singleton.1 hx
    have h0 : heap = 12884901888 := rfl
    have i0 : input = 17179869184 := rfl
    simp only; omega)

/-! ## The walk -/

/-- Between two rounds, of which `k` were made. -/
structure Round (g0 g : GuestMem) (c k : Nat) (P A : Nat → Nat) : Prop where
  kept : Keeps own_ g0 g
  count : wd g countAt = some (.ofNat c)
  here : wd g walkP = some (.ofNat (P k))
  num : wd g walkI = some (.ofNat k)
  table : ∀ i, i < k → wd g (table + 8 * i) = some (.ofNat (A i))

/-- The end of a round: the account is noted, and the next is looked at. -/
theorem round_ends {y : Nat} (R0 : Roomy 32768 g0) (M : Round g0 g c k P A) (hk : k < 32) (hP : P k < 2 ^ 39) (hy : y ≤ step) (a : wd g walkA = some (.ofNat (A k))) (n : wd g walkN = some (.ofNat y)) (next : P (k + 1) = P k + y) :
    ∃ g', Thru S d (.seq (.st .b8 (lit table + .bin .lsh (at_ walkI) 3) 0 (at_ walkA)) (.seq (put walkP (at_ walkP + at_ walkN)) (put walkI (at_ walkI + 1)))) g g' ∧ Round g0 g' c (k + 1) P A := by
  have cA : walkA = 12884903048 := rfl
  have cN : walkN = 12884903056 := rfl
  have cP : walkP = 12884902176 := rfl
  have cI : walkI = 12884902184 := rfl
  have ct : table = 12884901920 := rfl
  have cc : countAt = 12884901888 := rfl
  have ch : heap = 12884901888 := rfl
  have F := M.kept.flat
  have R := R0.keeps M.kept
  have at_k : (lit table + .bin .lsh (at_ walkI) 3 : E).val g = some (.ofNat (table + 8 * k)) := by
    show ((E.val g (at_ walkI)).bind fun a => some (a <<< ((3 : UInt64) &&& 63))).map (fun b => UInt64.ofNat table + b) = _
    rw [at_val, M.num]
    show some (UInt64.ofNat table + UInt64.ofNat k <<< ((3 : UInt64) &&& 63)) = _
    rw [place_at k hk]
  obtain ⟨m1, r1, K1, w1_⟩ := st_goes (S := S) (fs := statements) (e := at_ walkA) F R (by omega) at_k ((at_val _ _).trans a)
  have e2 : (at_ walkP + at_ walkN : E).val m1 = some (.ofNat (P (k + 1))) := by
    show (E.val m1 (at_ walkP)).bind (fun a => (E.val m1 (at_ walkN)).map (a + ·)) = _
    rw [at_val, at_val, K1.other F (by omega) (by omega), K1.other F (by omega) (by omega), M.here, n, next]
    exact congrArg some (ofNat_add _ _)
  obtain ⟨m2, r2, K2, w2⟩ := put_goes_ (S := S) (fs := statements) (p := walkP) K1.flat (R.keeps K1) (by omega) e2
  have e3 : (at_ walkI + 1 : E).val m2 = some (.ofNat (k + 1)) := by
    show (E.val m2 (at_ walkI)).bind (fun a => some (a + 1)) = _
    rw [at_val, K2.other K1.flat (by omega) (by omega), K1.other F (by omega) (by omega), M.num]
    exact congrArg some (ofNat_add _ _)
  obtain ⟨m3, r3, K3, w3⟩ := put_goes_ (S := S) (fs := statements) (p := walkI) K2.flat ((R.keeps K1).keeps K2) (by omega) e3
  refine ⟨m3, (Thru.now fun n => r1 n d).seq ((Thru.now fun n => r2 n d).seq (.now fun n => r3 n d)),
    ((M.kept.trans (K1.owned (by omega) (by omega))).trans (K2.owned (by omega) (by omega))).trans (K3.owned (by omega) (by omega)), ?_, ?_, w3, fun i hi => ?_⟩
  · rw [K3.other K2.flat (by omega) (by omega), K2.other K1.flat (by omega) (by omega), K1.other F (by omega) (by omega)]; exact M.count
  · rw [K3.other K2.flat (by omega) (by omega)]; exact w2
  · rw [K3.other K2.flat (by omega) (by omega), K2.other K1.flat (by omega) (by omega)]
    by_cases e : i = k
    · subst e; exact w1_
    · rw [K1.other F (by omega) (by omega)]; exact M.table i (by omega)

theorem stride_val {n : Nat} (h : n ≤ maxLen) : ((UInt64.ofNat n + .ofNat (aData + growth + 15)) >>> ((3 : UInt64) &&& 63)) <<< ((3 : UInt64) &&& 63) = .ofNat (stride n) := by
  simp only [maxLen] at h
  have a : (UInt64.ofNat n + UInt64.ofNat (aData + growth + 15)).toNat = n + 10343 := by
    rw [ofNat_add, lit_toNat (by simp only [aData, growth]; omega)]; rfl
  have three : ((3 : UInt64) &&& 63).toNat % 64 = 3 := by decide
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, three, a, lit_toNat (by simp only [stride]; omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [stride]; omega

theorem round_goes (F0 : Flat g0) (R0 : Roomy 32768 g0) (La : Laid g0 c P A L D l) (M : Round g0 g c k P A) (hk : k < c) : ∃ g', Thru S d walkBody g g' ∧ Round g0 g' c (k + 1) P A := by
  have cT : walkT = 12884903040 := rfl
  have cA : walkA = 12884903048 := rfl
  have cN : walkN = 12884903056 := rfl
  have cP : walkP = 12884902176 := rfl
  have cI : walkI = 12884902184 := rfl
  have ct : table = 12884901920 := rfl
  have cc : countAt = 12884901888 := rfl
  have ch : heap = 12884901888 := rfl
  have ci : input = 17179869184 := rfl
  have cs : step = 16788216 := rfl
  have cm : maxLen = 16777216 := rfl
  have few : c ≤ 32 := La.few
  obtain ⟨lo, hi, -, -⟩ := La.places k (by omega)
  have kk : k * step ≤ 32 * step := Nat.mul_le_mul_right _ (by omega)
  have F := M.kept.flat
  have R := R0.keeps M.kept
  obtain ⟨t, ht⟩ : ∃ t, g0.load .b1 (.ofNat (P k)) = some t := by
    rcases La.each k hk with h | ⟨j, -, h, -⟩
    · exact ⟨_, h.1⟩
    · exact ⟨_, h⟩
  have e1 : (w1 (at_ walkP)).val g = some t := by
    rw [w1, ld_at M.here, off_zero, UInt64.add_zero, input_same F0 M.kept (by omega) (by omega)]; exact ht
  obtain ⟨m1, r1, K1, w1_⟩ := put_goes_ (S := S) (fs := statements) (p := walkT) F R (by omega) e1
  have e2 : (at_ walkP).val m1 = some (.ofNat (P k)) := by rw [at_val, K1.other F (by omega) (by omega)]; exact M.here
  obtain ⟨m2, r2, K2, w2⟩ := put_goes_ (S := S) (fs := statements) (p := walkA) K1.flat (R.keeps K1) (by omega) e2
  obtain ⟨m3, r3, K3, w3⟩ := put_goes_ (S := S) (fs := statements) (p := walkN) (e := 8) (v := 8) K2.flat ((R.keeps K1).keeps K2) (by omega) rfl
  have K13 : Keeps own_ g0 m3 := ((M.kept.trans (K1.owned (by omega) (by omega))).trans (K2.owned (by omega) (by omega))).trans (K3.owned (by omega) (by omega))
  have same : ∀ q, q + 8 ≤ walkT → wd m3 q = wd g q := fun q hq => by
    rw [K3.other K2.flat (by omega) (by omega), K2.other K1.flat (by omega) (by omega), K1.other F (by omega) (by omega)]
  have M3 : Round g0 m3 c k P A := ⟨K13, (same _ (by omega)).trans M.count, (same _ (by omega)).trans M.here, (same _ (by omega)).trans M.num, fun i hi => (same _ (by omega)).trans (M.table i hi)⟩
  have t3 : wd m3 walkT = some t := by rw [K3.other K2.flat (by omega) (by omega), K2.other K1.flat (by omega) (by omega)]; exact w1_
  have a3 : wd m3 walkA = some (.ofNat (P k)) := by rw [K3.other K2.flat (by omega) (by omega)]; exact w2
  have R3 := R0.keeps K13
  have begin : ∀ {rest : Stm} {u : GuestMem}, Thru S d rest m3 u → Thru S d (.seq (put walkT (w1 (at_ walkP))) (.seq (put walkA (at_ walkP)) (.seq (put walkN 8) rest))) g u := fun h =>
    (Thru.now fun n => r1 n d).seq ((Thru.now fun n => r2 n d).seq ((Thru.now fun n => r3 n d).seq h))
  rcases La.each k hk with ⟨h1, h2, h3, h4, h5⟩ | ⟨j, hj, h1, h2, h3, h5⟩
  · -- A new account.
    cases ht.symm.trans h1
    have q1 : (eq (at_ walkT) 0xff).val m3 = some true := test_val (t := eq (at_ walkT) 0xff) ((at_val _ _).trans t3) rfl
    have q2 : (ne (at_ walkT) 0xff).val m3 = some false := test_val (t := ne (at_ walkT) 0xff) ((at_val _ _).trans t3) rfl
    have ln : (w8 (at_ walkP) aLen).val m3 = some (.ofNat (L k)) := by
      have : aLen = 80 := rfl
      rw [w8, ld_at M3.here, ofNat_off _ (by decide), input_same F0 K13 (by omega) (by omega)]; exact h3
    have q3 : (le (w8 (at_ walkP) aLen) (lit maxLen)).val m3 = some true := by
      rw [test_val (t := le (w8 (at_ walkP) aLen) (lit maxLen)) ln rfl]
      refine congrArg some (decide_eq_true (UInt64.le_iff_toNat_le.2 ?_))
      rw [lit_toNat (by omega), lit_toNat (by omega)]; exact h4
    have e4 : (E.bin .lsh (.bin .rsh (w8 (at_ walkP) aLen + lit (aData + growth + 15)) 3) 3).val m3 = some (.ofNat (stride (L k))) := by
      show (((E.val m3 (w8 (at_ walkP) aLen)).bind fun a => some (a + .ofNat (aData + growth + 15))).bind fun a => some (a >>> ((3 : UInt64) &&& 63))).bind (fun a => some (a <<< ((3 : UInt64) &&& 63))) = _
      rw [ln, ← stride_val h4]; rfl
    obtain ⟨m4, r4, K4, w4⟩ := put_goes_ (S := S) (fs := statements) (p := walkN) K13.flat R3 (by omega) e4
    have o4 : ∀ q, q + 8 ≤ walkN → wd m4 q = wd m3 q := fun q hq => K4.other K13.flat (by omega) (by omega)
    obtain ⟨g', r, M'⟩ := round_ends (S := S) (d := d) (y := stride (L k)) R0 (g := m4)
      ⟨K13.trans (K4.owned (by omega) (by omega)), (o4 _ (by omega)).trans M3.count, (o4 _ (by omega)).trans M3.here, (o4 _ (by omega)).trans M3.num, fun i hi => (o4 _ (by omega)).trans (M3.table i hi)⟩
      (by omega) (by omega) (by simp only [stride]; omega) (by rw [o4 _ (by omega), h2]; exact a3) w4 h5
    exact ⟨g', begin ((Thru.held q1).seq ((Thru.other q2 ((Thru.held q3).seq (.now fun n => r4 n d))).seq r)), M'⟩
  · -- One given before.
    cases ht.symm.trans h1
    have ne : UInt64.ofNat j ≠ 0xff := fun e => by have := congrArg UInt64.toNat e; rw [lit_toNat (by omega)] at this; have : (0xff : UInt64).toNat = 255 := rfl; omega
    have q1 : (eq (at_ walkT) 0xff).val m3 = some false := (test_val (t := eq (at_ walkT) 0xff) ((at_val _ _).trans t3) rfl).trans (congrArg some (beq_eq_false_iff_ne.2 ne))
    have q3 : (lt (at_ walkT) (at_ walkI)).val m3 = some true := by
      rw [test_val (t := lt (at_ walkT) (at_ walkI)) ((at_val _ _).trans t3) ((at_val _ _).trans M3.num)]
      refine congrArg some (decide_eq_true (UInt64.lt_iff_toNat_lt.2 ?_))
      rw [lit_toNat (by omega), lit_toNat (by omega)]; exact hj
    have e4 : (w8 (lit table + .bin .lsh (at_ walkT) 3)).val m3 = some (.ofNat (A k)) := by
      show (((E.val m3 (at_ walkT)).bind fun a => some (a <<< ((3 : UInt64) &&& 63))).map fun b => UInt64.ofNat table + b).bind (fun a => m3.load .b8 (a + off (.ofNat 0))) = _
      rw [at_val, t3, off_zero]
      show m3.load .b8 (UInt64.ofNat table + UInt64.ofNat j <<< ((3 : UInt64) &&& 63) + 0) = _
      rw [UInt64.add_zero, place_at _ (by omega), h2]
      exact M3.table _ hj
    obtain ⟨m4, r4, K4, w4⟩ := put_goes_ (S := S) (fs := statements) (p := walkA) K13.flat R3 (by omega) e4
    have o4 : ∀ q, q < 2 ^ 40 → q + 8 ≤ walkA ∨ walkA + 8 ≤ q → wd m4 q = wd m3 q := fun q hq o => K4.other K13.flat hq o
    have q2 : (Kit.ne (at_ walkT) 0xff).val m4 = some true :=
      (test_val (t := Kit.ne (at_ walkT) 0xff) ((at_val _ _).trans ((o4 _ (by omega) (by omega)).trans t3)) rfl).trans (congrArg some (bne_iff_ne.2 ne))
    obtain ⟨g', r, M'⟩ := round_ends (S := S) (d := d) (y := 8) R0 (g := m4)
      ⟨K13.trans (K4.owned (by omega) (by omega)), (o4 _ (by omega) (by omega)).trans M3.count, (o4 _ (by omega) (by omega)).trans M3.here, (o4 _ (by omega) (by omega)).trans M3.num,
        fun i hi => (o4 _ (by omega) (by omega)).trans (M3.table i hi)⟩
      (by omega) (by omega) (by omega) w4 ((o4 _ (by omega) (by omega)).trans w3) h5
    exact ⟨g', begin ((Thru.other q1 ((Thru.held q3).seq (.now fun n => r4 n d))).seq ((Thru.held q2).seq r)), M'⟩

/-- All rounds from the one after the first `k`. -/
theorem rounds_go (F0 : Flat g0) (R0 : Roomy 32768 g0) (La : Laid g0 c P A L D l) : ∀ (n : Nat) {k : Nat} {g : GuestMem}, k + (n + 1) = c → Round g0 g c k P A →
    ∃ g', Thru S d (.loop walkBody (lt (at_ walkI) (at_ countAt))) g g' ∧ Round g0 g' c c P A := by
  have few : c ≤ 32 := La.few
  have told : ∀ {k : Nat} {g : GuestMem}, k ≤ 32 → Round g0 g c k P A → (lt (at_ walkI) (at_ countAt)).val g = some (decide (k < c)) := fun {k g} hk M => by
    rw [test_val (t := lt (at_ walkI) (at_ countAt)) ((at_val _ _).trans M.num) ((at_val _ _).trans M.count)]
    refine congrArg some (decide_eq_decide.2 ?_)
    rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]
  intro n
  induction n with
  | zero =>
    intro k g hk M
    obtain ⟨g', r, M'⟩ := round_goes (S := S) (d := d) F0 R0 La M (by omega)
    have t := told (by omega) M'
    rw [decide_eq_false (by omega)] at t
    obtain rfl : k + 1 = c := hk
    exact ⟨g', r.last t, M'⟩
  | succ n ih =>
    intro k g hk M
    obtain ⟨m, r, M'⟩ := round_goes (S := S) (d := d) F0 R0 La M (by omega)
    have t := told (by omega) M'
    rw [decide_eq_true (by omega)] at t
    obtain ⟨g', r', M''⟩ := ih (by omega) M'
    exact ⟨g', r.round t r', M''⟩

/-- **The walk goes through an input that is laid out**, and leaves these accounts in its table. -/
theorem accounts_go (F0 : Flat g0) (R0 : Roomy 32768 g0) (La : Laid g0 c P A L D l) : ∃ m, Thru S d accounts g0 m ∧ Keeps own_ g0 m ∧ Walked m c A L D l := by
  have cP : walkP = 12884902176 := rfl
  have cI : walkI = 12884902184 := rfl
  have ct : table = 12884901920 := rfl
  have cc : countAt = 12884901888 := rfl
  have cd : dataAt = 12884901896 := rfl
  have cl : lenAt = 12884901904 := rfl
  have cp : idAt = 12884901912 := rfl
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have cs : step = 16788216 := rfl
  have cm : maxLen = 16777216 := rfl
  have few : c ≤ 32 := La.few
  have most := La.most
  obtain ⟨lo, hi, each, apart⟩ := La.places c (Nat.le_refl _)
  have kk : c * step ≤ 32 * step := Nat.mul_le_mul_right _ (by omega)
  have c0 : (w8 (lit input)).val g0 = some (.ofNat c) := by
    show g0.load .b8 (.ofNat input + off (.ofNat 0)) = _
    rw [off_zero, UInt64.add_zero]; exact La.count
  have q1 : (le (w8 (lit input)) (lit maxAccounts)).val g0 = some true := by
    rw [test_val (t := le (w8 (lit input)) (lit maxAccounts)) c0 rfl]
    refine congrArg some (decide_eq_true (UInt64.le_iff_toNat_le.2 ?_))
    rw [lit_toNat (by omega), lit_toNat (by decide)]; exact La.few
  obtain ⟨m1, r1, K1, w1_⟩ := put_goes_ (S := S) (fs := statements) (p := countAt) F0 R0 (by omega) c0
  obtain ⟨m2, r2, K2, w2⟩ := put_goes_ (S := S) (fs := statements) (p := walkP) (e := lit (input + 8)) K1.flat (R0.keeps K1) (by omega) rfl
  obtain ⟨m3, r3, K3, w3⟩ := put_goes_ (S := S) (fs := statements) (p := walkI) (e := 0) (v := 0) K2.flat ((R0.keeps K1).keeps K2) (by omega) rfl
  have M : Round g0 m3 c 0 P A := ⟨((K1.owned (by omega) (by omega)).trans (K2.owned (by omega) (by omega))).trans (K3.owned (by omega) (by omega)),
    by rw [K3.other K2.flat (by omega) (by omega), K2.other K1.flat (by omega) (by omega)]; exact w1_, by rw [K3.other K2.flat (by omega) (by omega), La.first]; exact w2, w3, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have loop : ∃ m, Thru S d (.unless (eq (at_ countAt) 0) (.loop walkBody (lt (at_ walkI) (at_ countAt)))) m3 m ∧ Round g0 m c c P A := by
    have t := test_val (t := eq (at_ countAt) 0) ((at_val _ _).trans M.count) rfl
    by_cases z : c = 0
    · subst z; exact ⟨m3, .held (t.trans rfl), M⟩
    · obtain ⟨m, r, M'⟩ := rounds_go (S := S) (d := d) F0 R0 La (c - 1) (by omega) M
      refine ⟨m, .other (t.trans (congrArg some (beq_eq_false_iff_ne.2 fun e => z ?_))) r, M'⟩
      have := congrArg UInt64.toNat e
      rwa [lit_toNat (by omega)] at this
  obtain ⟨m4, r4, M4⟩ := loop
  have F4 := M4.kept.flat
  have R4 := R0.keeps M4.kept
  have l4 : (w8 (at_ walkP)).val m4 = some (.ofNat l) := by
    rw [w8, ld_at M4.here, off_zero, UInt64.add_zero, input_same F0 M4.kept (by omega) (by omega)]; exact La.long
  have q5 : (le (w8 (at_ walkP)) (lit maxLen)).val m4 = some true := by
    rw [test_val (t := le (w8 (at_ walkP)) (lit maxLen)) l4 rfl]
    refine congrArg some (decide_eq_true (UInt64.le_iff_toNat_le.2 ?_))
    rw [lit_toNat (by omega), lit_toNat (by omega)]; exact La.most
  obtain ⟨m6, r6, K6, w6⟩ := put_goes_ (S := S) (fs := statements) (p := lenAt) F4 R4 (by omega) l4
  have P6 : wd m6 walkP = some (.ofNat (P c)) := by rw [K6.other F4 (by omega) (by omega)]; exact M4.here
  have e7 : (at_ walkP + 8 : E).val m6 = some (.ofNat D) := by
    show (E.val m6 (at_ walkP)).bind (fun a => some (a + 8)) = _
    rw [at_val, P6, La.data]; exact congrArg some (ofNat_add _ _)
  obtain ⟨m7, r7, K7, w7⟩ := put_goes_ (S := S) (fs := statements) (p := dataAt) K6.flat (R4.keeps K6) (by omega) e7
  have e8 : (at_ walkP + 8 + at_ lenAt : E).val m7 = some (.ofNat (D + l)) := by
    show ((E.val m7 (at_ walkP)).bind (fun a => some (a + 8))).bind (fun a => (E.val m7 (at_ lenAt)).map (a + ·)) = _
    rw [at_val, at_val, K7.other K6.flat (by omega) (by omega), P6, K7.other K6.flat (by omega) (by omega), w6, La.data]
    show some (UInt64.ofNat (P c) + UInt64.ofNat 8 + .ofNat l) = _
    rw [ofNat_add, ofNat_add]
  obtain ⟨m8, r8, K8, w8_⟩ := put_goes_ (S := S) (fs := statements) (p := idAt) K7.flat ((R4.keeps K6).keeps K7) (by omega) e8
  have K : Keeps own_ g0 m8 := ((M4.kept.trans (K6.owned (by omega) (by omega))).trans (K7.owned (by omega) (by omega))).trans (K8.owned (by omega) (by omega))
  have same : ∀ q, q < 2 ^ 40 → (q + 8 ≤ dataAt ∨ idAt + 8 ≤ q) → wd m8 q = wd m4 q := fun q hq o => by
    rw [K8.other K7.flat hq (by omega), K7.other K6.flat hq (by omega), K6.other F4 hq (by omega)]
  have hD : D = P c + 8 := La.data
  refine ⟨m8, (Thru.held q1).seq ((Thru.now fun n => r1 n d).seq ((Thru.now fun n => r2 n d).seq ((Thru.now fun n => r3 n d).seq (r4.seq ((Thru.held q5).seq ((Thru.now fun n => r6 n d).seq
      ((Thru.now fun n => r7 n d).seq (.now fun n => r8 n d)))))))), K, ?_⟩
  refine ⟨few, (same _ (by omega) (by omega)).trans M4.count, ⟨fun i hi => (same _ (by omega) (by omega)).trans (M4.table i hi), fun i hi => (each i hi).1, fun i hi => ?_, fun i hi => (each i hi).2.2.1,
    fun i hi => by have := (each i hi).2.2.2; omega, apart⟩, ?_, ?_, most, w8_, by omega, by omega⟩
  · obtain ⟨a, b, -, e⟩ := each i hi
    have : aLen = 80 := rfl
    simp only [span, aData, growth] at e
    exact (input_same F0 K (w := .b8) (by omega) (by omega)).trans b
  · rw [K8.other K7.flat (by omega) (by omega)]; exact w7
  · rw [K8.other K7.flat (by omega) (by omega), K7.other K6.flat (by omega) (by omega)]; exact w6

/-- **A handler begins**: after an input that is laid out, whose data begins with the instruction's number, the walk and the two statements after it go through, and leave what `Began` says of these very accounts. -/
theorem starts {op : Nat} (F0 : Flat g0) (La : Laid g0 c P A L D l) (W : Whole g0 D l) (some_ : 0 < l) (first : g0.load .b1 (.ofNat D) = some (.ofNat op)) :
    ∃ m0 m, Thru S 0 accounts g0 m0 ∧ (Kit.ne ixl 0).val m0 = some true ∧ (∀ n, (put tagAt (w1 ixd)).eval S statements (n + 1) 0 m0 = .ok m) ∧ (w1 ixd).val m0 = some (.ofNat op) ∧ Keeps [(tagAt, 8)] m0 m ∧
      (at_ tagAt).val m = some (.ofNat op) ∧ Began g0 m c A L D l ∧ Whole m D l := by
  obtain ⟨y, hy⟩ := W.heap
  have R0 : Roomy 32768 g0 := roomy_of F0 (o := 32760) (by decide) hy
  obtain ⟨m0, r, K, wk⟩ := accounts_go (S := S) (d := 0) F0 R0 La
  have ch : heap = 12884901888 := rfl
  have ci : input = 17179869184 := rfl
  have t0 : tagAt = heap + 1176 := rfl
  have := wk.most; have := wk.low; have := wk.high
  have cm : maxLen = 16777216 := rfl
  have e : (w1 ixd).val m0 = some (.ofNat op) := by
    rw [w1, ixd, ld_at wk.data, off_zero, UInt64.add_zero, input_same F0 K (by omega) (by omega)]; exact first
  obtain ⟨m, rn, Kt, wt⟩ := put_goes_ (S := S) (fs := statements) (p := tagAt) K.flat (R0.keeps K) (by omega) e
  have K' : Keeps own_ g0 m := K.trans (Kt.owned (by omega) (by omega))
  refine ⟨m0, m, r, ?_, fun n => rn n 0, e, Kt, (at_val _ _).trans wt, ⟨K'.flat, wk.keeps K.flat Kt (by intro x hx; cases List.mem_singleton.1 hx; simp only; omega), K'⟩, K'.there F0 ⟨y, hy⟩, ?_⟩
  · rw [ixl, test_val (t := Kit.ne (at_ lenAt) 0) (y := 0) ((at_val _ _).trans wk.long) rfl]
    refine congrArg some (bne_iff_ne.2 fun e => ?_)
    have e := congrArg UInt64.toNat e
    rw [lit_toNat (by omega), show (0 : UInt64).toNat = 0 from rfl] at e
    omega
  · obtain ⟨z, hz⟩ := W.input
    exact ⟨z, (input_same F0 K' (w := .b8) (by omega) (by omega)).trans hz⟩
end

#assert_std_axioms Stm.eval_one starts

/-- The runtime and the initial memory fix the instruction pointer, the length
word and the dispatched byte, even when the two walks use different fuel. -/
theorem InputOpcode.unique {S : Runtime} {g0 m m' : GuestMem} {D l D' l' : Nat}
    (a : InputOpcode S g0 m D l) (b : InputOpcode S g0 m' D' l') :
    UInt64.ofNat D = .ofNat D' ∧ UInt64.ofNat l = .ofNat l' ∧
    (at_ tagAt).val m = (at_ tagAt).val m' := by
  obtain ⟨_, _, h, ptr, len, -, -⟩ := a.walk
  obtain ⟨_, _, h', ptr', len', -, -⟩ := b.walk
  obtain rfl := Stm.eval_one h h'
  have dp := Option.some.inj (ptr.symm.trans ptr')
  exact ⟨dp, Option.some.inj (len.symm.trans len'), by rw [a.tag, b.tag, dp]⟩

/-- Replacing the dispatch heap cannot change the selected opcode, even if
the replacement also supplies its own pointer and length witnesses. -/
#tooth tooth_retagged_instruction : ∀ {S : Runtime} {g0 m m' : GuestMem} {D l D' l' : Nat},
    InputOpcode S g0 m D l → (at_ tagAt).val m ≠ (at_ tagAt).val m' →
    ¬ InputOpcode S g0 m' D' l' := by
  intro S g0 m m' D l D' l' a changed b
  exact changed (a.unique b).2.2

/-- A missing tag or a word outside the byte range would evade every handler. -/
#tooth tooth_skipped_dispatch : ∀ {S : Runtime} {g0 m : GuestMem} {D l : Nat},
    (∀ op : Nat, op < 256 → (at_ tagAt).val m ≠ some (.ofNat op)) →
    ¬ InputOpcode S g0 m D l := by
  intro S g0 m D l skip a
  obtain ⟨x, hx, first⟩ := a.listed
  have small : x.1 < 256 := of_decide_eq_true (List.all_eq_true.mp
    (show handlers.all (fun y => decide (y.1 < 256)) = true by decide) x hx)
  exact skip x.1 small (a.tag.trans first)

#assert_std_axioms InputOpcode.unique tooth_retagged_instruction tooth_skipped_dispatch
end SolanaLift.Vault
