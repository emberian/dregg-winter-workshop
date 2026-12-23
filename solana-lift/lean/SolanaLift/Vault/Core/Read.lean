-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Steps

/-!
# Taking an accepted instruction apart

`simp only [ok_simps]`-style facts: when each act and expression of the vault's text is `ok`, and with what. A handler that is `ok` is so
taken to its comparisons, each about words of the input, and the words it leaves.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

theorem bind_ok_iff {α β : Type} {r : Res α} {f : α → Res β} {b : β} : r.bind f = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [Res.bind]

theorem ok_inj {α : Type} {a b : α} : Res.ok a = .ok b ↔ a = b := ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

theorem if_ok {α : Type} {c : Prop} [Decidable c] {r : Res α} {b : α} : (if c then r else .refuse) = .ok b ↔ c ∧ r = .ok b := by
  split <;> simp_all

theorem if_stuck {α : Type} {c : Prop} [Decidable c] {r : Res α} {b : α} : (if c then r else .stuck) = .ok b ↔ c ∧ r = .ok b := by
  split <;> simp_all

variable {p q : Pic} {c : Nat → Pic → Res Pic}

theorem w_ok {i : Nat} (h : i < 2 ^ 29) {v : UInt64} : (w i).on p = .ok v ↔ i < p.size ∧ p.inp i = v := by
  show p.word (ia i) = _ ↔ _
  unfold Pic.word
  rw [place_ia h]
  simp only [if_ok, ok_inj]

theorem off_nat {m : Nat} (h : m < 32768) : off (.ofNat m) = .ofNat m := by
  unfold off
  rw [Int16.toInt_ofNat_of_lt (by omega)]
  apply UInt64.toNat_inj.mp
  show (Int64.toUInt64 (Int64.ofInt m)).toNat = _
  rw [show Int64.ofInt (m : Int) = Int64.ofNat m from rfl, Int64.toUInt64_ofNat']

theorem ia_add {k j : Nat} (h : 8 * j < 32768) : ia k + off (.ofNat (8 * j)) = ia (k + j) := by
  rw [off_nat h]; unfold ia; rw [← UInt64.ofNat_add]; congr 1; omega

theorem x_ok {k j : Nat} (h6 : p.r6 = ia k) (hj : 8 * j < 32768) (h : k + j < 2 ^ 29) {v : UInt64} :
    (x j).on p = .ok v ↔ k + j < p.size ∧ p.inp (k + j) = v := by
  show (p.reg 6).bind (fun b => p.word (b + off (.ofNat (8 * j)))) = _ ↔ _
  simp only [Pic.reg, ite_true, Res.bind_ok, h6, ia_add hj]
  exact w_ok h

theorem h_ok {j : Nat} (h9 : p.r9 = ha 0) (hj : j < 128) {v : UInt64} : (h j).on p = .ok v ↔ p.heap j = some v := by
  show (p.reg 9).bind (fun b => p.word (b + off (.ofNat (8 * j)))) = _ ↔ _
  have e : ha 0 + off (.ofNat (8 * j)) = ha j := by
    rw [off_nat (by omega)]; unfold ha; rw [← UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]
  have r : p.reg 9 = .ok p.r9 := rfl
  simp only [r, Res.bind_ok, h9, e, Pic.word, place_ha hj]
  cases p.heap j <;> simp

theorem n_ok {i : Nat} {v : UInt64} : (n i).on p = .ok v ↔ UInt64.ofNat i = v := ok_inj
theorem lit_ok {u v : UInt64} : (Ex.lit u).on p = .ok v ↔ u = v := ok_inj
theorem reg7_ok {v : UInt64} : (Ex.reg 7).on p = .ok v ↔ p.r7 = v := ok_inj
theorem plus_ok {a b : Ex} {v : UInt64} : (plus a b).on p = .ok v ↔ ∃ x, a.on p = .ok x ∧ ∃ y, b.on p = .ok y ∧ x + y = v := by
  show (a.on p).bind (fun x => (b.on p).bind fun y => .ok (x + y)) = _ ↔ _
  simp only [bind_ok_iff, ok_inj]
theorem minus_ok {a b : Ex} {v : UInt64} : (minus a b).on p = .ok v ↔ ∃ x, a.on p = .ok x ∧ ∃ y, b.on p = .ok y ∧ x - y = v := by
  show (a.on p).bind (fun x => (b.on p).bind fun y => .ok (x - y)) = _ ↔ _
  simp only [bind_ok_iff, ok_inj]
theorem imm_ok {b : Imm} {a : Ex} {i : Int32} {v : UInt64} : (Ex.imm b a i).on p = .ok v ↔ ∃ x, a.on p = .ok x ∧ b.val x i = v := by
  show (a.on p).bind (fun x => .ok (b.val x i)) = _ ↔ _
  simp only [bind_ok_iff, ok_inj]

theorem need_ok {op : JmpCond} {a b : Ex} : (Act.need op a b).on c p = .ok q ↔ ∃ x, a.on p = .ok x ∧ ∃ y, b.on p = .ok y ∧ evalJcc64 op x y = true ∧ p = q := by
  show (a.on p).bind (fun x => (b.on p).bind fun y => if evalJcc64 op x y then .ok p else .refuse) = _ ↔ _
  simp only [bind_ok_iff, if_ok, ok_inj]
theorem same_ok {a b : Ex} : (same a b).on c p = .ok q ↔ ∃ x, a.on p = .ok x ∧ b.on p = .ok x ∧ p = q := by
  unfold same
  rw [need_ok]
  constructor
  · rintro ⟨x, hx, y, hy, e, rfl⟩
    have : x = y := by simpa [evalJcc64] using e
    subst this; exact ⟨x, hx, hy, rfl⟩
  · rintro ⟨x, hx, hy, rfl⟩; exact ⟨x, hx, x, hy, by simp [evalJcc64], rfl⟩

theorem seq_ok {a b : Act} : (Act.seq a b).on c p = .ok q ↔ ∃ r, a.on c p = .ok r ∧ b.on c r = .ok q := bind_ok_iff
theorem nop_ok : Act.nop.on c p = .ok q ↔ p = q := ok_inj

theorem putW_ok {i : Nat} (h : i < 2 ^ 29) {e : Ex} : (putW i e).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ i < p.size ∧ { p with inp := put1 p.inp i v } = q := by
  show (Res.ok (ia i)).bind (fun a => (e.on p).bind fun v => p.put a v) = _ ↔ _
  simp only [Res.bind_ok, bind_ok_iff, Pic.put, place_ia h, if_ok, ok_inj]

theorem set7_ok {e : Ex} : (Act.set 7 e).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ { p with r7 := v } = q := by
  show (if 6 ≤ 7 ∧ 7 ≤ 9 then (e.on p).bind fun v => .ok (p.set 7 v) else .stuck) = _ ↔ _
  simp only [show (6 ≤ 7 ∧ 7 ≤ 9) = True by simp, ite_true, bind_ok_iff, ok_inj]
  rfl

/-- The word `o` past `r7`, which is at word `m` of the input. -/
theorem at7_ok {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) {v : UInt64} :
    (Ex.at_ 7 (.ofNat (8 * j))).on p = .ok v ↔ m + j < p.size ∧ p.inp (m + j) = v := by
  show (p.reg 7).bind (fun b => p.word (b + off (.ofNat (8 * j)))) = _ ↔ _
  have r : p.reg 7 = .ok p.r7 := rfl
  simp only [r, Res.bind_ok, h7, ia_add hj]
  exact w_ok h

theorem putAt7_ok {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) {e : Ex} :
    (Act.putAt 7 (.ofNat (8 * j)) e).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ m + j < p.size ∧ { p with inp := put1 p.inp (m + j) v } = q := by
  have r : p.reg 7 = .ok p.r7 := rfl
  show (e.on p).bind (fun v => (p.reg 7).bind fun b => p.put (b + off (.ofNat (8 * j))) v) = _ ↔ _
  simp only [bind_ok_iff, r, ok_inj, exists_eq_left', h7, ia_add hj, Pic.put, place_ia h, if_ok]

/-- An act that only compares leaves the picture. -/
def Quiet (a : Act) : Prop := ∀ {c : Nat → Pic → Res Pic} {p q : Pic}, a.on c p = .ok q → q = p

theorem all_cons_ok {a : Act} {as : List Act} : (Act.all (a :: as)).on c p = .ok q ↔ ∃ r, a.on c p = .ok r ∧ (Act.all as).on c r = .ok q := by
  cases as with
  | nil => show a.on c p = _ ↔ ∃ r, a.on c p = .ok r ∧ Res.ok r = _; simp
  | cons b bs => exact bind_ok_iff
theorem all_nil_ok : (Act.all []).on c p = .ok q ↔ p = q := ok_inj

theorem four_ok {f : Nat → Act} : (four f).on c p = .ok q ↔ ∃ r, (f 0).on c p = .ok r ∧ ∃ s, (f 1).on c r = .ok s ∧ ∃ t, (f 2).on c s = .ok t ∧ (f 3).on c t = .ok q := by
  show (Act.all [f 0, f 1, f 2, f 3]).on c p = _ ↔ _
  simp only [all_cons_ok, all_nil_ok, exists_eq_right]

/-- Four words of a function of numbers, as a digest. -/
def dgF (f : Nat → UInt64) (i : Nat) : PanZk.Zkvm.SolanaSquared.Book.Dg := dgOf (f i) (f (i + 1)) (f (i + 2)) (f (i + 3))

theorem sameW_ok {i j : Nat} (hi : i + 3 < 2 ^ 29) (hj : j + 3 < 2 ^ 29) (h : (sameW i j).on c p = .ok q) : q = p ∧ ∀ k, k < 4 → p.inp (i + k) = p.inp (j + k) := by
  simp only [sameW, four_ok, same_ok, w_ok (show i + 0 < _ by omega), w_ok (show i + 1 < _ by omega), w_ok (show i + 2 < _ by omega), w_ok hi,
    w_ok (show j + 0 < _ by omega), w_ok (show j + 1 < _ by omega), w_ok (show j + 2 < _ by omega), w_ok hj] at h
  obtain ⟨_, ⟨_, ⟨_, a⟩, ⟨_, a'⟩, rfl⟩, _, ⟨_, ⟨_, b⟩, ⟨_, b'⟩, rfl⟩, _, ⟨_, ⟨_, c⟩, ⟨_, c'⟩, rfl⟩, _, ⟨_, d⟩, ⟨_, d'⟩, rfl⟩ := h
  refine ⟨rfl, fun k hk => ?_⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  all_goals first | exact a.trans a'.symm | exact b.trans b'.symm | exact c.trans c'.symm | exact d.trans d'.symm

theorem sameX_ok {i j k : Nat} (h6 : p.r6 = ia k) (hi : i + 3 < 2 ^ 29) (hj : 8 * (j + 3) < 32768) (hk : k + (j + 3) < 2 ^ 29) (h : (sameX i j).on c p = .ok q) :
    q = p ∧ ∀ m, m < 4 → p.inp (i + m) = p.inp (k + (j + m)) := by
  simp only [sameX, four_ok, same_ok] at h
  obtain ⟨_, ⟨_, a, a', rfl⟩, _, ⟨_, b, b', rfl⟩, _, ⟨_, c, c', rfl⟩, _, d, d', rfl⟩ := h
  rw [w_ok (by omega)] at a b c d
  rw [x_ok h6 (by omega) (by omega)] at a' b' c' d'
  refine ⟨rfl, fun m hm => ?_⟩
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  all_goals first | exact a.2.trans a'.2.symm | exact b.2.trans b'.2.symm | exact c.2.trans c'.2.symm | exact d.2.trans d'.2.symm

theorem shape_ok {a m k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (h : (shape a m).on c p = .ok q) : q = p ∧ p.inp 0 = .ofNat a ∧ p.inp k = .ofNat (8 * m) := by
  simp only [shape, seq_ok, same_ok, w_ok (show 0 < 2 ^ 29 by decide), n_ok] at h
  obtain ⟨_, ⟨_, ⟨_, e⟩, e', rfl⟩, _, d, d', rfl⟩ := h
  rw [x_ok h6 (by omega) (by omega)] at d
  exact ⟨rfl, e.trans e'.symm, d.2.trans d'.symm⟩

theorem mine_ok {m a d k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (ha : a < 2 ^ 28) (hm : m < 4000) (h : (mine m a d).on c p = .ok q) :
    q = p ∧ p.inp (dataLen a) = .ofNat (8 * d) ∧ ∀ i, i < 4 → p.inp (owner a + i) = p.inp (k + (1 + m + i)) := by
  simp only [mine, seq_ok, same_ok, w_ok (show dataLen a < 2 ^ 29 by unfold dataLen; omega), n_ok] at h
  obtain ⟨_, ⟨_, ⟨_, e⟩, e', rfl⟩, h⟩ := h
  obtain ⟨rfl, h⟩ := sameX_ok h6 (by unfold owner; omega) (by omega) (by omega) h
  exact ⟨rfl, e.trans e'.symm, h⟩

theorem vaultIs_ok {m z k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (hm : m < 4000) (h : (vaultIs m z).on c p = .ok q) :
    q = p ∧ p.inp (v 0) = .ofNat tagVault ∧ p.inp (v 1) = .ofNat z ∧ p.inp (dataLen V) = .ofNat (8 * vaultWords) ∧ ∀ i, i < 4 → p.inp (owner V + i) = p.inp (k + (1 + m + i)) := by
  simp only [vaultIs, all_cons_ok, all_nil_ok, exists_eq_right] at h
  obtain ⟨_, h, h'⟩ := h
  obtain ⟨rfl, l, o⟩ := mine_ok h6 hk (by decide) hm h
  simp only [same_ok, w_ok (show v 0 < 2 ^ 29 by decide), w_ok (show v 1 < 2 ^ 29 by decide), n_ok] at h'
  obtain ⟨_, ⟨_, ⟨_, a⟩, a', rfl⟩, _, ⟨_, b⟩, b', rfl⟩ := h'
  exact ⟨rfl, a.trans a'.symm, b.trans b'.symm, l, o⟩

theorem bump_ok {i : Nat} (h : i < 2 ^ 29) {e : Ex} : (bump i e).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ i < p.size ∧ { p with inp := put1 p.inp i (p.inp i + v) } = q := by
  unfold bump
  rw [putW_ok h]
  simp only [plus_ok, w_ok h]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩, b, e⟩; exact ⟨y, hy, b, e⟩
  · rintro ⟨y, hy, b, e⟩; exact ⟨_, ⟨_, ⟨b, rfl⟩, y, hy, rfl⟩, b, e⟩

theorem ex_and_eq {α : Type} {P : Prop} {b : α} {R : α → Prop} : (∃ a, (P ∧ b = a) ∧ R a) ↔ P ∧ R b :=
  ⟨fun ⟨_, ⟨p, e⟩, r⟩ => ⟨p, e ▸ r⟩, fun ⟨p, r⟩ => ⟨b, ⟨p, rfl⟩, r⟩⟩

theorem ex_and_eq2 {α : Type} {P S : Prop} {b : α} {R : α → Prop} : (∃ a, (P ∧ S ∧ b = a) ∧ R a) ↔ (P ∧ S) ∧ R b :=
  ⟨fun ⟨_, ⟨p, s, e⟩, r⟩ => ⟨⟨p, s⟩, e ▸ r⟩, fun ⟨⟨p, s⟩, r⟩ => ⟨b, ⟨p, s, rfl⟩, r⟩⟩

theorem ex_and_eq3 {α : Type} {P S T : Prop} {b : α} {R : α → Prop} : (∃ a, (P ∧ S ∧ T ∧ b = a) ∧ R a) ↔ (P ∧ S ∧ T) ∧ R b :=
  ⟨fun ⟨_, ⟨p, s, t, e⟩, r⟩ => ⟨⟨p, s, t⟩, e ▸ r⟩, fun ⟨⟨p, s, t⟩, r⟩ => ⟨b, ⟨p, s, t, rfl⟩, r⟩⟩

/-! ### A list of acts from the front -/

variable {as bs : List Act} {op : JmpCond} {a b e : Ex} {i : Nat}

theorem all_cons_on (x : Act) : (Act.all (x :: as)).on c p = (x.on c p).bind ((Act.all as).on c) := by
  cases as with
  | nil => show x.on c p = (x.on c p).bind Res.ok; cases x.on c p <;> rfl
  | cons b bs => rfl

theorem on_seq {x y : Act} : (Act.all (.seq x y :: as)).on c p = (Act.all (x :: y :: as)).on c p := by
  simp only [all_cons_on]
  show ((x.on c p).bind (y.on c)).bind _ = _
  cases x.on c p with
  | ok r => simp only [Res.bind_ok, all_cons_on]
  | refuse => rfl
  | stuck => rfl

theorem on_four {f : Nat → Act} : (Act.all (four f :: as)).on c p = (Act.all (f 0 :: f 1 :: f 2 :: f 3 :: as)).on c p := by
  show (Act.all (.seq (f 0) (.seq (f 1) (.seq (f 2) (f 3))) :: as)).on c p = _
  rw [on_seq, all_cons_on, all_cons_on]
  congr 1; funext r
  rw [on_seq, all_cons_on, all_cons_on]
  congr 1; funext r
  rw [on_seq]

theorem on_nil : (Act.all []).on c p = .ok q ↔ p = q := ok_inj

theorem on_need : (Act.all (.need op a b :: as)).on c p = .ok q ↔ ∃ x, a.on p = .ok x ∧ ∃ y, b.on p = .ok y ∧ evalJcc64 op x y = true ∧ (Act.all as).on c p = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  simp only [need_ok]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, e, rfl⟩, h⟩ => ⟨x, hx, y, hy, e, h⟩, fun ⟨x, hx, y, hy, e, h⟩ => ⟨_, ⟨x, hx, y, hy, e, rfl⟩, h⟩⟩

theorem on_same : (Act.all (same a b :: as)).on c p = .ok q ↔ ∃ x, a.on p = .ok x ∧ b.on p = .ok x ∧ (Act.all as).on c p = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  simp only [same_ok]
  exact ⟨fun ⟨_, ⟨x, hx, hy, rfl⟩, h⟩ => ⟨x, hx, hy, h⟩, fun ⟨x, hx, hy, h⟩ => ⟨_, ⟨x, hx, hy, rfl⟩, h⟩⟩

theorem on_putW (h : i < 2 ^ 29) : (Act.all (putW i e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ i < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp i v } = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  simp only [putW_ok h]
  exact ⟨fun ⟨_, ⟨x, hx, hy, rfl⟩, h⟩ => ⟨x, hx, hy, h⟩, fun ⟨x, hx, hy, h⟩ => ⟨_, ⟨x, hx, hy, rfl⟩, h⟩⟩

theorem on_bump (h : i < 2 ^ 29) : (Act.all (bump i e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ i < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp i (p.inp i + v) } = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  simp only [bump_ok h]
  exact ⟨fun ⟨_, ⟨x, hx, hy, rfl⟩, h⟩ => ⟨x, hx, hy, h⟩, fun ⟨x, hx, hy, h⟩ => ⟨_, ⟨x, hx, hy, rfl⟩, h⟩⟩

theorem on_set7 : (Act.all (.set 7 e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ (Act.all as).on c { p with r7 := v } = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  simp only [set7_ok]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩⟩

theorem on_putAt7 {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) :
    (Act.all (.putAt 7 (.ofNat (8 * j)) e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ m + j < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp (m + j) v } = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  simp only [putAt7_ok h7 hj h]
  exact ⟨fun ⟨_, ⟨x, hx, hy, rfl⟩, h⟩ => ⟨x, hx, hy, h⟩, fun ⟨x, hx, hy, h⟩ => ⟨_, ⟨x, hx, hy, rfl⟩, h⟩⟩

theorem e7_ok {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) {v : UInt64} :
    (e7 j).on p = .ok v ↔ m + j < p.size ∧ p.inp (m + j) = v := at7_ok h7 hj h

theorem on_put7 {m j : Nat} (h7 : p.r7 = ia m) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) :
    (Act.all (put7 j e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ m + j < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp (m + j) v } = .ok q :=
  on_putAt7 h7 hj h

theorem on_putH {j : Nat} (h9 : p.r9 = ha 0) (hj : j < 128) :
    (Act.all (putH j e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ (Act.all as).on c { p with heap := put1 p.heap j (some v) } = .ok q := by
  have r : p.reg 9 = .ok p.r9 := rfl
  have a : ha 0 + off (.ofNat (8 * j)) = ha j := by
    rw [off_nat (by omega)]; unfold ha; rw [← UInt64.ofNat_add, Nat.mul_zero, Nat.add_zero]
  rw [all_cons_on]
  show ((e.on p).bind fun v => (p.reg 9).bind fun b => p.put (b + off (.ofNat (8 * j))) v).bind _ = _ ↔ _
  simp only [r, Res.bind_ok, h9, a, Pic.put, place_ha hj]
  cases e.on p <;> simp [Res.bind]

theorem on_hash : (Act.all (.call fCompress :: as)).on callsOn p = .ok q ↔ ∃ a, p.heap 0 = some a ∧ ∃ b, p.heap 1 = some b ∧ ∃ c, p.heap 2 = some c ∧ ∃ d, p.heap 3 = some d ∧
    ∃ e, p.heap 4 = some e ∧ ∃ f, p.heap 5 = some f ∧ ∃ g, p.heap 6 = some g ∧ ∃ h, p.heap 7 = some h ∧ p.r9 = ha 0 ∧
      (Act.all as).on callsOn { p with heap := hashed p.heap (PanZk.Zkvm.HiddenSponge.turbo (dgOf a b c d) (dgOf e f g h)) } = .ok q := by
  rw [all_cons_on]
  show (hashOn p).bind _ = _ ↔ _
  unfold hashOn
  split
  · rename_i h0 h1 h2 h3 h4 h5 h6 h7
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, Option.some.injEq, exists_eq_left']
    split <;> simp_all [Res.bind]
  · rename_i no
    refine ⟨fun h => by simp [Res.bind] at h, ?_⟩
    rintro ⟨a, h0, b, h1, c, h2, d, h3, e, h4, f, h5, g, h6, i, h7, -⟩
    exact (no a b c d e f g i h0 h1 h2 h3 h4 h5 h6 h7).elim

theorem hashed_low {f : Nat → Option UInt64} {y : PanZk.Zkvm.SolanaSquared.Book.Dg} {j : Nat} (h : j < 4) : hashed f y j = some (dgWord y j) := ite_eq_left h
theorem hashed_high {f : Nat → Option UInt64} {y : PanZk.Zkvm.SolanaSquared.Book.Dg} {j : Nat} (h : 60 ≤ j) : hashed f y j = f j := by
  unfold hashed; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem dgOf_dgWord (y : PanZk.Zkvm.SolanaSquared.Book.Dg) : dgOf (dgWord y 0) (dgWord y 1) (dgWord y 2) (dgWord y 3) = y := rfl

theorem put1_ne {α : Type} {f : Nat → α} {i j : Nat} {a : α} (h : j ≠ i) : put1 f i a j = f j := ite_eq_right h
theorem put1_eq {α : Type} {f : Nat → α} {i : Nat} {a : α} : put1 f i a i = a := ite_eq_left rfl

/-- The address of entry `e`'s place in the queue. -/
theorem entry_addr (e : UInt64) : UInt64.ofNat (inputBase + 8 * v 64) + Imm.val .lsh (Imm.val .and e 127) 7 = ia (v (64 + 16 * (e.toNat % queue))) := by
  have a : (Imm.val .and e 127).toNat = e.toNat % 128 := by
    show (e &&& sext32To64 127).toNat = _
    rw [show sext32To64 127 = 127 by decide, UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  have b : (Imm.val .lsh (Imm.val .and e 127) 7).toNat = 128 * (e.toNat % 128) := by
    show (_ <<< (sext32To64 7 &&& 63)).toNat = _
    rw [show (sext32To64 7 &&& 63) = 7 by decide, UInt64.toNat_shiftLeft, a, show (7 : UInt64).toNat % 64 = 7 from rfl, Nat.shiftLeft_eq]
    omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, b, UInt64.toNat_ofNat', ia_nat (by simp only [v, dat, V, queue]; omega)]
  simp only [inputBase, v, dat, V, queue]; omega

theorem on_append : (Act.all (as ++ bs)).on c p = .ok q ↔ ∃ r, (Act.all as).on c p = .ok r ∧ (Act.all bs).on c r = .ok q := by
  induction as generalizing p with
  | nil => simp only [List.nil_append, on_nil, exists_eq_left']
  | cons a as ih =>
    simp only [List.cons_append, all_cons_on, bind_ok_iff, ih]
    exact ⟨fun ⟨x, hx, r, hr, h⟩ => ⟨r, ⟨x, hx, hr⟩, h⟩, fun ⟨r, ⟨x, hx, hr⟩, h⟩ => ⟨x, hx, r, hr, h⟩⟩

theorem on_all : (Act.all (.all bs :: as)).on c p = (Act.all (bs ++ as)).on c p := by
  induction bs generalizing p with
  | nil => rw [all_cons_on]; rfl
  | cons b bs ih =>
    rw [all_cons_on, all_cons_on, List.cons_append, all_cons_on]
    cases b.on c p with
    | ok r => simp only [Res.bind_ok]; rw [← ih, all_cons_on]
    | refuse => rfl
    | stuck => rfl

theorem cmp_lt {a b : UInt64} : evalJcc64 .lt a b = true ↔ a.toNat < b.toNat := by simp [evalJcc64, UInt64.lt_iff_toNat_lt]
theorem cmp_le {a b : UInt64} : evalJcc64 .le a b = true ↔ a.toNat ≤ b.toNat := by simp [evalJcc64, UInt64.le_iff_toNat_le]
theorem cmp_gt {a b : UInt64} : evalJcc64 .gt a b = true ↔ b.toNat < a.toNat := by simp [evalJcc64, UInt64.lt_iff_toNat_lt]
theorem cmp_ge {a b : UInt64} : evalJcc64 .ge a b = true ↔ b.toNat ≤ a.toNat := by simp [evalJcc64, UInt64.le_iff_toNat_le]
theorem cmp_ne {a b : UInt64} : evalJcc64 .ne a b = true ↔ a ≠ b := by simp [evalJcc64]

theorem entryAt_ok {u : UInt64} : (entryAt e).on p = .ok u ↔ ∃ x, e.on p = .ok x ∧ ia (76 + 16 * (x.toNat % 128)) = u := by
  unfold entryAt
  simp only [plus_ok, imm_ok, n_ok, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [entry_addr]; congr 1; simp only [v, dat, V, queue]; omega⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by rw [entry_addr]; congr 1; simp only [v, dat, V, queue]; omega⟩

theorem unless_on {x y : Ex} {s : Act} : (Act.unless op x y s).on c p = (x.on p).bind fun a => (y.on p).bind fun b => if evalJcc64 op a b then .ok p else s.on c p := rfl

theorem on_unless {s : Act} : (Act.all (.unless op a b s :: as)).on c p = .ok q ↔ ∃ x, a.on p = .ok x ∧ ∃ y, b.on p = .ok y ∧
    ((evalJcc64 op x y = true ∧ (Act.all as).on c p = .ok q) ∨ (evalJcc64 op x y = false ∧ (Act.all (s :: as)).on c p = .ok q)) := by
  rw [all_cons_on, bind_ok_iff]
  simp only [unless_on, bind_ok_iff]
  constructor
  · rintro ⟨r, ⟨x, hx, y, hy, e⟩, h⟩
    refine ⟨x, hx, y, hy, ?_⟩
    cases hc : evalJcc64 op x y with
    | true => rw [hc] at e; cases e; exact .inl ⟨rfl, h⟩
    | false => rw [hc] at e; exact .inr ⟨rfl, by rw [all_cons_on, show s.on c p = .ok r from e]; exact h⟩
  · rintro ⟨x, hx, y, hy, ⟨hc, h⟩ | ⟨hc, h⟩⟩
    · exact ⟨p, ⟨x, hx, y, hy, by rw [hc]; rfl⟩, h⟩
    · rw [all_cons_on, bind_ok_iff] at h
      obtain ⟨r, e, h⟩ := h
      exact ⟨r, ⟨x, hx, y, hy, by rw [hc]; exact e⟩, h⟩

theorem on_set8 : (Act.all (.set 8 e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ (Act.all as).on c { p with r8 := v } = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  show (∃ a, (if 6 ≤ 8 ∧ 8 ≤ 9 then (e.on p).bind fun v => .ok (p.set 8 v) else .stuck) = .ok a ∧ _) ↔ _
  simp only [show (6 ≤ 8 ∧ 8 ≤ 9) = True by simp, ite_true, bind_ok_iff, ok_inj]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨_, ⟨v, hv, rfl⟩, h⟩⟩

theorem on_loop {s : Act} : (Act.all (.loop 8 s :: as)).on c p = .ok q ↔ ∃ r, timesOn (s.on c) 8 p.r8.toNat p = .ok r ∧ (Act.all as).on c r = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  exact Iff.rfl

theorem reg6_ok {v : UInt64} : (Ex.reg 6).on p = .ok v ↔ p.r6 = v := ok_inj

/-- A word of the input at an address that is known. -/
theorem on_putR {j m : Nat} (hr : p.heap 64 = some (ia m)) (h9 : p.r9 = ha 0) (hj : 8 * j < 32768) (h : m + j < 2 ^ 29) :
    (Act.all (putR j e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ m + j < p.size ∧ (Act.all as).on c { p with inp := put1 p.inp (m + j) v } = .ok q := by
  have a : (plus (Core.h 64) (n (8 * j))).on p = .ok (ia (m + j)) := by
    rw [plus_ok]
    refine ⟨ia m, (h_ok h9 (by decide)).2 hr, _, n_ok.2 rfl, ?_⟩
    unfold ia; rw [← UInt64.ofNat_add]; congr 1; omega
  rw [all_cons_on]
  show (((plus (Core.h 64) (n (8 * j))).on p).bind fun a => (e.on p).bind fun v => p.put a v).bind _ = _ ↔ _
  simp only [a, Res.bind_ok, Pic.put, place_ia h]
  cases e.on p with
  | ok v => simp only [Res.bind_ok, ok_inj, exists_eq_left']; by_cases k : m + j < p.size <;> simp [k, Res.bind]
  | refuse => simp [Res.bind]
  | stuck => simp [Res.bind]

/-- Where the parts of an input are, as numbers. -/
macro "places" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [v, dat, key, owner, lamports, dataLen, V, A1, R, C, room, vaultWords, recordWords, exitsMost, nodeWords, nodeP, nodeN, escTo, escapeArgs, queue, Nat.reduceAdd, Nat.reduceMul] $[$l]?)

/-- Take a list of acts that is `ok` apart, from the front: the comparisons as facts, the words left as `put1`s. -/
macro "parts" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp (disch := first | assumption | rfl | omega) only [on_seq, on_four, on_nil, on_need, on_same, on_putW, on_bump, on_set7, on_putAt7, on_all, on_put7, on_putH, on_hash, on_set8, on_loop, on_putR, reg6_ok, h_ok, e7_ok, entryAt_ok, fresh, absorb,
    hashed_low, hashed_high, dgOf_dgWord, put1_ne, put1_eq, Option.some.injEq, Nat.reduceAdd, Nat.reduceMul,
    w_ok, n_ok, lit_ok, plus_ok, minus_ok, imm_ok, x_ok, at7_ok, reg7_ok, ex_and_eq, ex_and_eq2, ex_and_eq3, exists_eq_left',
    cmp_lt, cmp_le, cmp_gt, cmp_ge, cmp_ne, Nat.add_zero, List.cons_append, List.nil_append, $ls,*] at $h:ident)

open Lean Elab Tactic Meta in
/-- Every part of a conjunction as a fact of its own, without a name; the last keeps the name. -/
elab "split_ands" h:ident : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut f ← getFVarId h
  let name := h.getId
  repeat
    let next ← g.withContext do
      let t ← instantiateMVars (← f.getType)
      match t with
      | .app (.app (.const ``And _) a) b =>
        let e := mkFVar f
        let g₁ ← g.assert `this a (mkApp3 (mkConst ``And.left) a b e)
        let (_, g₂) ← g₁.intro (← mkFreshUserName `this)
        let g₃ ← g₂.assert name b (mkApp3 (mkConst ``And.right) a b e)
        let (f', g₄) ← g₃.intro name
        let g₅ ← g₄.tryClear f
        pure (some (g₅, f'))
      | _ => pure none
    match next with
    | some (g', f') => g := g'; f := f'
    | none => break
  replaceMainGoal [g]

/-- A handler's `ok`, as facts without names and the picture it leaves. -/
macro "take_apart" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| (parts [$ls,*] at $h:ident; try simp only [and_assoc] at $h:ident
             split_ands $h))

#assert_std_axioms vaultIs_ok mine_ok

end SolanaLift.Vault.Core
