-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.OrderSound

/-!
# The walk of the accounts

`walked`: when `accounts` goes through, the table has a pointer into the input for each account the input counts, and so do the words for the instruction's data and the program's address.
Two of the accounts are one, or lie apart with all the room each may grow into, and the instruction's data lies after them all (`Walk`). Nothing is asked of the input: the program bounds
each length as it goes, so that no pointer leaves the input or wraps.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## One statement at a time -/

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g g' : GuestMem}

theorem all_ok {a b : Stm} {l : List Stm} (h : (Stm.all (a :: b :: l)).eval S fs (n + 1) d g = .ok g') :
    ∃ m, a.eval S fs (n + 1) d g = .ok m ∧ (Stm.all (b :: l)).eval S fs (n + 1) d m = .ok g' := Res.bind_ok h

theorem unless_ok {t : Test} {s : Stm} (h : (Stm.unless t s).eval S fs (n + 1) d g = .ok g') :
    (t.val g = some true ∧ g' = g) ∨ (t.val g = some false ∧ s.eval S fs (n + 1) d g = .ok g') := by
  change (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + 1) d g) = _ at h
  split at h
  · cases h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by assumption, h⟩

theorem must_ok {r : Nat} {t : Test} (h : (must r t).eval S fs (n + 1) d g = .ok g') : t.val g = some true ∧ g' = g := by
  rcases unless_ok h with h | ⟨-, h⟩
  · exact h
  · cases h

theorem eq_false {a b : E} {m : GuestMem} (h : (Kit.eq a b).val m = some false) : ∃ x y, a.val m = some x ∧ b.val m = some y ∧ x ≠ y := by
  simp only [Test.val, Kit.eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, by simpa [evalJcc64] using h⟩

theorem ne_false {a b : E} {m : GuestMem} (h : (Kit.ne a b).val m = some false) : ∃ x, a.val m = some x ∧ b.val m = some x := by
  simp only [Test.val, Kit.ne, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  have : x = y := by simpa [evalJcc64] using h
  exact ⟨x, hx, this ▸ hy⟩

theorem lt_held {a b : E} {m : GuestMem} (h : (Kit.lt a b).val m = some true) : ∃ x y, a.val m = some x ∧ b.val m = some y ∧ x.toNat < y.toNat := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  exact ⟨x, y, hx, hy, by simpa [evalJcc64, Kit.lt, UInt64.lt_iff_toNat_lt] using e⟩

theorem lt_false {a b : E} {m : GuestMem} (h : (Kit.lt a b).val m = some false) : ∃ x y, a.val m = some x ∧ b.val m = some y ∧ y.toNat ≤ x.toNat := by
  simp only [Test.val, Kit.lt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, by simpa [evalJcc64, UInt64.le_iff_toNat_le] using h⟩

theorem le_held {a b : E} {m : GuestMem} (h : (Kit.le a b).val m = some true) : ∃ x y, a.val m = some x ∧ b.val m = some y ∧ x.toNat ≤ y.toNat := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  exact ⟨x, y, hx, hy, by simpa [evalJcc64, Kit.le, UInt64.le_iff_toNat_le] using e⟩
end

/-! ## Words at fixed places -/

/-- The word at `p`. -/
def wd (g : GuestMem) (p : Nat) : Option UInt64 := g.load .b8 (.ofNat p)

theorem at_val (g : GuestMem) (p : Nat) : (at_ p).val g = wd g p := by
  show (some (UInt64.ofNat p)).bind (fun a => g.load .b8 (a + off (.ofNat 0))) = _
  rw [show off (.ofNat 0) = 0 from by decide]; simp [wd]

theorem ld_at {g : GuestMem} {p : Nat} {x : UInt64} (h : wd g p = some x) (w : MemWidth) (o : Nat) : (E.ld w (at_ p) o).val g = g.load w (x + off (.ofNat o)) := by
  simp only [E.val, at_val, h, Option.bind_some]

theorem off_zero : off (.ofNat 0) = 0 := by decide

/-- A word put at a fixed place, and what it leaves. -/
theorem put_word {S : Runtime} {fs : List Stm} {n d p : Nat} {e : E} {g g' : GuestMem} (hp : p < 2 ^ 64) (F : Flat g) (h : (put p e).eval S fs (n + 1) d g = .ok g') :
    ∃ v, e.val g = some v ∧ wd g' p = some v ∧ Keeps [(p, 8)] g g' := by
  obtain ⟨v, hv, l, k⟩ := put_ok F h
  rw [off_zero, UInt64.add_zero] at l k
  rw [lit_toNat hp] at k
  exact ⟨v, hv, l, k⟩

theorem Keeps.wd {W : List (Nat × Nat)} {g g' : GuestMem} (K : Keeps W g g') (F : Flat g) {p : Nat} (hp : p < 2 ^ 64) (o : Off W p 8) : wd g' p = wd g p :=
  K.load F (w := .b8) (by rw [lit_toNat hp]; exact o)

/-! ## What the walk leaves -/

/-- The bytes of an account that the runtime leaves room for: its header, its data and what it may grow by. -/
def span (len : Nat) : Nat := aData + len + growth

/-- The table of `k` accounts at `A`, whose data are `L` bytes long, all before `P`. -/
structure Walk (g : GuestMem) (k P : Nat) (A L : Nat → Nat) : Prop where
  table : ∀ i, i < k → wd g (table + 8 * i) = some (.ofNat (A i))
  low : ∀ i, i < k → input + 8 ≤ A i
  len : ∀ i, i < k → wd g (A i + aLen) = some (.ofNat (L i))
  most : ∀ i, i < k → L i ≤ maxLen
  top : ∀ i, i < k → A i + span (L i) ≤ P
  /-- Two are one account, or apart. -/
  apart : ∀ i j, i < k → j < k → (A i = A j ∧ L i = L j) ∨ A i + span (L i) ≤ A j ∨ A j + span (L j) ≤ A i

/-- Room for an account, at most. -/
def step : Nat := maxLen + 11000

theorem Walk.keeps {g g' : GuestMem} {k P : Nat} {A L : Nat → Nat} (w : Walk g k P A L) (F : Flat g) (hP : P < 2 ^ 40) {W : List (Nat × Nat)} (K : Keeps W g g') (hk : k ≤ 32)
    (o : ∀ x ∈ W, heap ≤ x.1 ∧ x.1 + x.2 ≤ input ∧ (x.1 + x.2 ≤ Vault.table ∨ Vault.table + 8 * k ≤ x.1)) : Walk g' k P A L := by
  have t0 : Vault.table = 12884901920 := rfl
  have i0 : input = 17179869184 := rfl
  refine ⟨fun i hi => ?_, w.low, fun i hi => ?_, w.most, w.top, w.apart⟩
  · rw [K.wd F (by omega) fun x hx => ?_]; exact w.table i hi
    have := o x hx; omega
  · have h1 := w.low i hi; have h2 := w.top i hi; simp only [span, aData, growth] at h2
    simp only [aLen]
    rw [K.wd F (by omega) fun x hx => ?_]; exact w.len i hi
    have := o x hx; omega

theorem ofNat_add (a b : Nat) : UInt64.ofNat a + UInt64.ofNat b = .ofNat (a + b) := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_ofNat']

theorem place_at (k : Nat) (hk : k < 32) : UInt64.ofNat table + UInt64.ofNat k <<< ((3 : UInt64) &&& 63) = .ofNat (table + 8 * k) := by
  have : UInt64.ofNat k <<< ((3 : UInt64) &&& 63) = .ofNat (8 * k) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [this, ofNat_add]

theorem ofNat_off (a : Nat) {o : Nat} (ho : o < 32768) : UInt64.ofNat a + off (.ofNat o) = .ofNat (a + o) := by rw [off_nat ho, ofNat_add]

/-- The bytes to the next account. -/
theorem next_at {x : UInt64} (h : x.toNat ≤ maxLen) : ∃ y : Nat, ((x + .ofNat (aData + growth + 15)) >>> ((3 : UInt64) &&& 63)) <<< ((3 : UInt64) &&& 63) = .ofNat y ∧ span x.toNat ≤ y ∧ y ≤ step - 8 := by
  have a : (x + UInt64.ofNat (aData + growth + 15)).toNat = x.toNat + 10343 := by
    rw [UInt64.toNat_add, show (UInt64.ofNat (aData + growth + 15)).toNat = 10343 from rfl]; simp only [maxLen] at h; omega
  simp only [maxLen] at h
  have e : ((x + .ofNat (aData + growth + 15)) >>> ((3 : UInt64) &&& 63)) <<< ((3 : UInt64) &&& 63) = .ofNat ((x.toNat + 10343) / 8 * 8) := by
    have three : ((3 : UInt64) &&& 63).toNat % 64 = 3 := by decide
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, three, a, lit_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have b : span x.toNat = x.toNat + 10328 := by simp only [span, aData, growth]; omega
  have c : step = 16788216 := rfl
  exact Exists.intro _ (And.intro e (And.intro (by omega) (by omega)))

section
variable {S : Runtime} {fs : List Stm}

/-- What one round of the walk does. -/
def walkBody : Stm := .all [
  put walkT (w1 (at_ walkP)), put walkA (at_ walkP), put walkN 8,
  .unless (eq (at_ walkT) 0xff) <| .all [
    must 2 (lt (at_ walkT) (at_ walkI)),
    put walkA (w8 (lit table + .bin .lsh (at_ walkT) 3))],
  .unless (ne (at_ walkT) 0xff) <| .all [
    must 3 (le (w8 (at_ walkP) aLen) (lit maxLen)),
    put walkN (.bin .lsh (.bin .rsh (w8 (at_ walkP) aLen + lit (aData + growth + 15)) 3) 3)],
  .st .b8 (lit table + .bin .lsh (at_ walkI) 3) 0 (at_ walkA),
  put walkP (at_ walkP + at_ walkN), put walkI (at_ walkI + 1)]

/-- Ranges that are in others. -/
theorem Keeps.widen {W W' : List (Nat × Nat)} {a b : GuestMem} (x : Keeps W a b) (s : ∀ w ∈ W, ∃ v ∈ W', v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2) : Keeps W' a b :=
  ⟨x.flat, x.rd, x.wr, fun p h => x.byte p fun ⟨w, m, q⟩ => by
    obtain ⟨v, hv, r⟩ := s w m
    exact h ⟨v, hv, by omega⟩⟩

/-- The words of the heap that the walk writes. -/
def own_ : List (Nat × Nat) := [(heap, 1200)]

/-- The state between two rounds of a walk from `g0`: `k` accounts are in the table, and the next is at `P`. -/
structure Mid (g0 g : GuestMem) (c k P : Nat) (A L : Nat → Nat) : Prop where
  flat : Flat g
  count : wd g countAt = some (.ofNat c)
  few : c ≤ 32
  here : wd g walkP = some (.ofNat P)
  num : wd g walkI = some (.ofNat k)
  low : input + 8 ≤ P
  high : P ≤ input + 8 + k * step
  walk : Walk g k P A L
  kept : Keeps own_ g0 g

theorem body_ok {n d c k P : Nat} {A L : Nat → Nat} {g0 g g' : GuestMem} (M : Mid g0 g c k P A L) (hk : k < 32) (h : walkBody.eval S fs (n + 1) d g = .ok g') :
    ∃ P' A' L', Mid g0 g' c (k + 1) P' A' L' := by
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
  have hi := M.high
  have low := M.low
  have kk : k * step ≤ 32 * step := Nat.mul_le_mul_right _ (by omega)
  have pP : P < 2 ^ 40 := by omega
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨m7, h7, h8⟩ := all_ok h
  obtain ⟨t, ht, w1', K1⟩ := put_word (by omega) M.flat h1
  obtain ⟨a, ha, w2, K2⟩ := put_word (by omega) K1.flat h2
  obtain ⟨b, hb, w3, K3⟩ := put_word (by omega) K2.flat h3
  cases hb
  have K13 : Keeps [(walkT, 8), (walkA, 8), (walkN, 8)] g m3 :=
    ((K1.mono (by simp)).trans (K2.mono (by simp))).trans (K3.mono (by simp))
  rw [at_val, K1.wd M.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega), M.here] at ha
  cases ha
  -- Where nothing of this round is written.
  have away : ∀ {W : List (Nat × Nat)} {u v : GuestMem} {p : Nat}, Keeps W u v → Flat u → (∀ x ∈ W, x = (walkT, 8) ∨ x = (walkA, 8) ∨ x = (walkN, 8)) → p < 2 ^ 40 →
      (p + 8 ≤ walkT ∨ walkN + 8 ≤ p) → wd v p = wd u p := fun K F q hp o => K.wd F (by omega) fun x hx => by
    rcases q x hx with rfl | rfl | rfl <;> simp only <;> omega
  have t3 : wd m3 walkT = some t := by
    rw [K3.wd K2.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp only; omega),
      K2.wd K1.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp only; omega)]; exact w1'
  have a3 : wd m3 walkA = some (.ofNat P) := by
    rw [K3.wd K2.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp only; omega)]; exact w2
  have P3 : wd m3 walkP = some (.ofNat P) := (away K13 M.flat (by simp) (by omega) (by omega)).trans M.here
  have I3 : wd m3 walkI = some (.ofNat k) := (away K13 M.flat (by simp) (by omega) (by omega)).trans M.num
  have W3 := M.walk.keeps M.flat pP K13 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> simp only <;> omega)
  -- Whatever the account's first byte says: its header is one that the table has already or the next, and the next after it is further on.
  have two : ∃ (a l y : Nat), Keeps [(walkA, 8), (walkN, 8)] m3 m5 ∧ wd m5 walkA = some (.ofNat a) ∧ wd m5 walkN = some (.ofNat y) ∧ y ≤ step ∧ wd m5 (a + aLen) = some (.ofNat l) ∧ l ≤ maxLen ∧
      ((∃ j, j < k ∧ a = A j ∧ l = L j) ∨ (a = P ∧ span l ≤ y)) := by
    by_cases c : t = 0xff
    · -- A new account.
      have e4 : m4 = m3 := by
        rcases unless_ok h4 with ⟨-, e⟩ | ⟨e, -⟩
        · exact e
        · obtain ⟨x, y, hx, hy, ne⟩ := eq_false e
          rw [at_val, t3] at hx; cases hx; cases hy; exact absurd c ne
      subst e4
      rcases unless_ok h5 with ⟨e, -⟩ | ⟨-, h5⟩
      · obtain ⟨x, y, hx, hy, ne⟩ := ne_held e
        rw [at_val, t3] at hx; cases hx; cases hy; exact absurd c ne
      obtain ⟨u, q1, q2⟩ := all_ok h5
      obtain ⟨le', rfl⟩ := must_ok q1
      obtain ⟨x, z, hx, hz, le'⟩ := le_held le'
      cases hz
      rw [show (UInt64.ofNat maxLen).toNat = maxLen from rfl] at le'
      obtain ⟨v, hv, wN, K5⟩ := put_word (by omega) K3.flat q2
      rw [w8, ld_at P3, ofNat_off _ (by decide)] at hx
      obtain ⟨y, ey, y1, y2⟩ := next_at le'
      have ev : v = .ofNat y := by
        have : (E.bin .lsh (.bin .rsh (w8 (at_ walkP) aLen + lit (aData + growth + 15)) 3) 3).val u = some (.ofNat y) := by
          show (((E.val u (w8 (at_ walkP) aLen)).bind fun a => some (a + .ofNat (aData + growth + 15))).bind fun a => some (a >>> ((3 : UInt64) &&& 63))).bind (fun a => some (a <<< ((3 : UInt64) &&& 63))) = _
          rw [w8, ld_at P3, ofNat_off _ (by decide), hx, ← ey]; rfl
        exact Option.some.inj (hv.symm.trans this)
      subst ev
      have far : ∀ p, p < 2 ^ 40 → (p + 8 ≤ walkN ∨ walkN + 8 ≤ p) → wd m5 p = wd u p := fun p hp o =>
        K5.wd K3.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact o)
      refine ⟨P, x.toNat, y, K5.mono (by simp), (far _ (by omega) (by omega)).trans a3, wN, by omega, ?_, le', .inr ⟨rfl, y1⟩⟩
      simp only [aLen]
      rw [far _ (by omega) (by omega)]
      rw [UInt64.ofNat_toNat]; exact hx
    · -- One given before.
      rcases unless_ok h4 with ⟨e, -⟩ | ⟨-, h4⟩
      · obtain ⟨x, hx, hy⟩ := eq_held e
        rw [at_val, t3] at hx; cases hx; cases hy; exact absurd rfl c
      have e5 : m5 = m4 := by
        rcases unless_ok h5 with ⟨-, e⟩ | ⟨e, -⟩
        · exact e
        · obtain ⟨x, hx, hy⟩ := ne_false e
          have : wd m4 walkT = some t := by
            obtain ⟨u, q1, q2⟩ := all_ok h4
            obtain ⟨-, rfl⟩ := must_ok q1
            obtain ⟨v, -, -, K4⟩ := put_word (by omega) K3.flat q2
            rw [K4.wd K3.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp only; omega)]; exact t3
          rw [at_val, this] at hx; cases hx; cases hy; exact absurd rfl c
      subst e5
      obtain ⟨u, q1, q2⟩ := all_ok h4
      obtain ⟨lt', rfl⟩ := must_ok q1
      obtain ⟨x, z, hx, hz, lt'⟩ := lt_held lt'
      rw [at_val, t3] at hx; cases hx
      rw [at_val, I3] at hz; cases hz
      rw [lit_toNat (by omega)] at lt'
      obtain ⟨v, hv, wA, K4⟩ := put_word (by omega) K3.flat q2
      have far : ∀ p, p < 2 ^ 40 → (p + 8 ≤ walkA ∨ walkA + 8 ≤ p) → wd m5 p = wd u p := fun p hp o =>
        K4.wd K3.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact o)
      have ev : v = .ofNat (A t.toNat) := by
        have : (w8 (lit table + .bin .lsh (at_ walkT) 3)).val u = some (.ofNat (A t.toNat)) := by
          show (((E.val u (at_ walkT)).bind fun a => some (a <<< ((3 : UInt64) &&& 63))).map fun b => UInt64.ofNat table + b).bind (fun a => u.load .b8 (a + off (.ofNat 0))) = _
          rw [at_val, t3, off_zero]
          show u.load .b8 (UInt64.ofNat table + t <<< ((3 : UInt64) &&& 63) + 0) = _
          rw [UInt64.add_zero, show t = UInt64.ofNat t.toNat from (UInt64.ofNat_toNat).symm, place_at _ (by omega), UInt64.ofNat_toNat]
          exact W3.table _ lt'
        exact Option.some.inj (hv.symm.trans this)
      subst ev
      have l1 := W3.low _ lt'; have l2 := W3.top _ lt'; simp only [span, aData, growth] at l2
      refine ⟨A t.toNat, L t.toNat, 8, K4.mono (by simp), wA, (far _ (by omega) (by omega)).trans w3, by omega, ?_, W3.most _ lt', .inl ⟨_, lt', rfl, rfl⟩⟩
      simp only [aLen] at *
      rw [far _ (by omega) (by omega)]; exact W3.len _ lt'
  obtain ⟨a, l, y, K5, a5, n5, hy, l5, lm, which⟩ := two
  have F5 := K5.flat
  have P5 : wd m5 walkP = some (.ofNat P) := (away K5 K3.flat (by simp) (by omega) (by omega)).trans P3
  have I5 : wd m5 walkI = some (.ofNat k) := (away K5 K3.flat (by simp) (by omega) (by omega)).trans I3
  have C5 : wd m5 countAt = some (.ofNat c) := (away K5 K3.flat (by simp) (by omega) (by omega)).trans ((away K13 M.flat (by simp) (by omega) (by omega)).trans M.count)
  have W5 := W3.keeps K3.flat pP K5 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> simp only <;> omega)
  -- Its place in the table.
  have h6 := Res.of_ok h6
  have sl : ((lit table + .bin .lsh (at_ walkI) 3 : E)).val m5 = some (.ofNat (table + 8 * k)) := by
    show ((E.val m5 (at_ walkI)).bind fun a => some (a <<< ((3 : UInt64) &&& 63))).map (fun b => UInt64.ofNat table + b) = _
    rw [at_val, I5]
    show some (UInt64.ofNat table + UInt64.ofNat k <<< ((3 : UInt64) &&& 63)) = _
    rw [place_at k hk]
  rw [sl, at_val, a5] at h6
  simp only [Option.bind_some, off_zero, UInt64.add_zero] at h6
  have l6 := store_load F5 h6
  have K6 := store_keeps F5 h6
  rw [lit_toNat (by omega)] at K6
  have far6 : ∀ p, p < 2 ^ 40 → (p + 8 ≤ table + 8 * k ∨ table + 8 * k + 8 ≤ p) → wd m6 p = wd m5 p := fun p hp o =>
    K6.wd F5 (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact o)
  have W6 := W5.keeps F5 pP K6 (by omega) (by simp only [List.mem_singleton, size]; rintro x rfl; simp only; omega)
  -- To the next.
  obtain ⟨v, hv, w7, K7⟩ := put_word (by omega) K6.flat h7
  have ev : v = .ofNat (P + y) := by
    have : (at_ walkP + at_ walkN : E).val m6 = some (.ofNat (P + y)) := by
      show (E.val m6 (at_ walkP)).bind (fun a => (E.val m6 (at_ walkN)).map (a + ·)) = _
      rw [at_val, at_val, far6 _ (by omega) (by omega), far6 _ (by omega) (by omega), P5, n5]
      exact congrArg some (ofNat_add _ _)
    exact Option.some.inj (hv.symm.trans this)
  subst ev
  have far7 : ∀ p, p < 2 ^ 40 → (p + 8 ≤ walkP ∨ walkP + 8 ≤ p) → wd m7 p = wd m6 p := fun p hp o =>
    K7.wd K6.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact o)
  obtain ⟨v, hv, w8', K8⟩ := put_word (by omega) K7.flat (show (put walkI (at_ walkI + 1)).eval S fs (n + 1) d m7 = .ok g' from h8)
  have ev : v = .ofNat (k + 1) := by
    have : (at_ walkI + 1 : E).val m7 = some (.ofNat (k + 1)) := by
      show (E.val m7 (at_ walkI)).bind (fun a => some (a + 1)) = _
      rw [at_val, far7 _ (by omega) (by omega), far6 _ (by omega) (by omega), I5]
      exact congrArg some (ofNat_add _ _)
    exact Option.some.inj (hv.symm.trans this)
  subst ev
  have far8 : ∀ p, p < 2 ^ 40 → (p + 8 ≤ walkI ∨ walkI + 8 ≤ p) → wd g' p = wd m7 p := fun p hp o =>
    K8.wd K7.flat (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact o)
  have on : ∀ p, p < 2 ^ 40 → (p + 8 ≤ table + 8 * k ∨ table + 8 * k + 8 ≤ p) → (p + 8 ≤ walkP ∨ walkI + 8 ≤ p) → wd g' p = wd m5 p := fun p hp o o' =>
    (far8 p hp (by omega)).trans ((far7 p hp (by omega)).trans (far6 p hp o))
  have W8 := (W6.keeps K6.flat pP K7 (by omega) (by simp only [List.mem_singleton]; rintro x rfl; simp only; omega)).keeps K7.flat pP K8 (by omega)
    (by simp only [List.mem_singleton]; rintro x rfl; simp only; omega)
  have la : input + 8 ≤ a ∧ a + span l ≤ P + y := by
    rcases which with ⟨j, hj, rfl, rfl⟩ | ⟨rfl, hs⟩
    · have := W5.low j hj; have := W5.top j hj; omega
    · have := M.low; omega
  have up : P + y < 2 ^ 40 := by omega
  have ns : (k + 1) * step = k * step + step := Nat.succ_mul _ _
  refine ⟨P + y, fun i => if i = k then a else A i, fun i => if i = k then l else L i, K8.flat, (on _ (by omega) (by omega) (by omega)).trans C5, M.few,
    (far8 _ (by omega) (by omega)).trans w7, w8', by have := M.low; omega, by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases e : i = k
    · subst e; simp only [ite_true]
      rw [far8 _ (by omega) (by omega), far7 _ (by omega) (by omega)]; exact l6
    · simp only [e, ite_false]; exact W8.table i (by omega)
  · intro i hi
    by_cases e : i = k
    · simp only [e, ite_true]; exact la.1
    · simp only [e, ite_false]; exact W8.low i (by omega)
  · intro i hi
    by_cases e : i = k
    · simp only [e, ite_true]
      have := la.2; simp only [span, aData, growth, aLen] at *
      rw [on _ (by omega) (by omega) (by omega)]; exact l5
    · simp only [e, ite_false]; exact W8.len i (by omega)
  · intro i hi
    by_cases e : i = k
    · simp only [e, ite_true]; exact lm
    · simp only [e, ite_false]; exact W8.most i (by omega)
  · intro i hi
    by_cases e : i = k
    · simp only [e, ite_true]; exact la.2
    · simp only [e, ite_false]; have := W8.top i (by omega); omega
  · have new : ∀ j, j < k → (a = A j ∧ l = L j) ∨ a + span l ≤ A j ∨ A j + span (L j) ≤ a := fun j hj => by
      rcases which with ⟨i, hi, rfl, rfl⟩ | ⟨rfl, -⟩
      · exact W8.apart i j hi hj
      · exact .inr (.inr (W8.top j hj))
    intro i j hi hj
    by_cases e : i = k <;> by_cases e' : j = k
    · subst e; subst e'; exact .inl ⟨rfl, rfl⟩
    · simp only [e, e', ite_true, ite_false]; exact new j (by omega)
    · simp only [e, e', ite_true, ite_false]
      rcases new i (by omega) with ⟨h1, h2⟩ | h | h
      · exact .inl ⟨h1.symm, h2.symm⟩
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · simp only [e, e', ite_false]; exact W8.apart i j (by omega) (by omega)
  · have all := ((((K13.mono (W' := [(walkT, 8), (walkA, 8), (walkN, 8), (table + 8 * k, 8), (walkP, 8), (walkI, 8)]) (by simp)).trans (K5.mono (by simp))).trans
      (K6.mono (by simp [size]))).trans (K7.mono (by simp))).trans (K8.mono (by simp))
    refine M.kept.trans (all.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The rounds, to the last. -/
theorem loop_ok : ∀ (n d : Nat) {c k P : Nat} {A L : Nat → Nat} {g0 g g' : GuestMem}, Mid g0 g c k P A L → k < c → (Stm.loop walkBody (lt (at_ walkI) (at_ countAt))).eval S fs n d g = .ok g' →
    ∃ P' A' L', Mid g0 g' c c P' A' L'
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, c, k, P, A, L, g0, g, g', M, hk, h => by
    obtain ⟨m, h1, h2⟩ := Res.bind_ok h
    obtain ⟨P', A', L', M'⟩ := body_ok M (by have := M.few; omega) h1
    have tv : ∀ b, (lt (at_ walkI) (at_ countAt)).val m = some b → (b = true ↔ k + 1 < c) := fun b e => by
      have few := M.few
      cases b with
      | true =>
        obtain ⟨x, y, hx, hy, l⟩ := lt_held e
        rw [at_val, M'.num] at hx; rw [at_val, M'.count] at hy; cases hx; cases hy
        rw [lit_toNat (by omega), lit_toNat (by omega)] at l; simp [l]
      | false =>
        obtain ⟨x, y, hx, hy, l⟩ := lt_false e
        rw [at_val, M'.num] at hx; rw [at_val, M'.count] at hy; cases hx; cases hy
        rw [lit_toNat (by omega), lit_toNat (by omega)] at l; simp; omega
    split at h2
    · cases h2
    · rename_i e; exact loop_ok n d M' ((tv _ e).1 rfl) h2
    · rename_i e; cases h2
      have : k + 1 = c := by have := tv _ e; simp only [Bool.false_eq_true, false_iff] at this; omega
      subst this; exact ⟨_, _, _, M'⟩

/-- What the walk leaves: `c` accounts at `A` with `L` bytes each, the instruction's `l` bytes of data at `D` after them, and the program's address after that. -/
structure Walked (g : GuestMem) (c : Nat) (A L : Nat → Nat) (D l : Nat) : Prop where
  few : c ≤ 32
  count : wd g countAt = some (.ofNat c)
  walk : Walk g c (D - 8) A L
  data : wd g dataAt = some (.ofNat D)
  long : wd g lenAt = some (.ofNat l)
  most : l ≤ maxLen
  prog : wd g idAt = some (.ofNat (D + l))
  low : input + 16 ≤ D
  high : D + l < 2 ^ 40

/-- **The walk of the accounts leaves the tables pointing into the input**, whatever the input is. -/
theorem walked {n d : Nat} {g g' : GuestMem} (F : Flat g) (h : accounts.eval S fs (n + 1) d g = .ok g') : ∃ c A L D l, Keeps own_ g g' ∧ Walked g' c A L D l := by
  unfold accounts at h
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
  have one : ∀ {p q : Nat} {u v : GuestMem}, Keeps [(p, 8)] u v → Flat u → q < 2 ^ 40 → (q + 8 ≤ p ∨ p + 8 ≤ q) → wd v q = wd u q := fun K F hq o =>
    K.wd F (by omega) (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact o)
  have mine : ∀ {p : Nat} {u v : GuestMem}, Keeps [(p, 8)] u v → heap ≤ p → p + 8 ≤ heap + 1200 → Keeps own_ u v := fun K a b =>
    K.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; exact ⟨a, b⟩⟩
  obtain ⟨m0, h0, hr⟩ := all_ok h
  obtain ⟨t0, e0⟩ := must_ok h0
  subst e0
  clear h
  obtain ⟨x, y, hx, hy, few⟩ := le_held t0
  cases hy
  rw [show (UInt64.ofNat maxAccounts).toNat = 32 from rfl] at few
  obtain ⟨m1, h1, h⟩ := all_ok hr
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨m7, h7, h8⟩ := all_ok h
  obtain ⟨v, hv, w1', K1⟩ := put_word (by omega) F h1
  rw [hx] at hv; cases hv
  obtain ⟨v, hv, w2, K2⟩ := put_word (by omega) K1.flat h2
  cases hv
  obtain ⟨v, hv, w3, K3⟩ := put_word (by omega) K2.flat h3
  cases hv
  have M : Mid m0 m3 x.toNat 0 (input + 8) (fun _ => 0) (fun _ => 0) := by
    refine ⟨K3.flat, ?_, few, ?_, w3, by omega, by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [one K3 K2.flat (by omega) (by omega), one K2 K1.flat (by omega) (by omega), w1', UInt64.ofNat_toNat]
    · exact (one (q := walkP) K3 K2.flat (by omega) (by omega)).trans w2
    iterate 6 (intro i hi; omega)
    exact ((mine K1 (by omega) (by omega)).trans (mine K2 (by omega) (by omega))).trans (mine K3 (by omega) (by omega))
  have fin : ∃ P A L, Mid m0 m4 x.toNat x.toNat P A L := by
    rcases unless_ok h4 with ⟨e, rfl⟩ | ⟨e, h4⟩
    · obtain ⟨z, hz, h0⟩ := eq_held e
      rw [at_val, M.count, UInt64.ofNat_toNat] at hz
      have z0 : z = 0 := (Option.some.inj h0).symm
      have x0 : x.toNat = 0 := by rw [Option.some.inj hz, z0]; rfl
      rw [x0] at M ⊢
      exact ⟨_, _, _, M⟩
    · obtain ⟨a, b, ha, hb, ne⟩ := eq_false e
      rw [at_val, M.count, UInt64.ofNat_toNat] at ha; cases ha; cases hb
      have : x.toNat ≠ 0 := fun e => ne (UInt64.toNat_inj.mp (by rw [e]; rfl))
      exact loop_ok (n + 1) d M (by omega) h4
  obtain ⟨P, A, L, M⟩ := fin
  have hi : P ≤ input + 8 + 32 * step := Nat.le_trans M.high (by have := Nat.mul_le_mul_right step few; omega)
  have lo := M.low
  obtain ⟨t5, rfl⟩ := must_ok h5
  obtain ⟨l, y, hl, hy, most⟩ := le_held t5
  cases hy
  rw [show (UInt64.ofNat maxLen).toNat = 16777216 from rfl] at most
  rw [w8, ld_at M.here, off_zero, UInt64.add_zero] at hl
  obtain ⟨v, hv, w6, K6⟩ := put_word (by omega) M.flat h6
  rw [w8, ld_at M.here, off_zero, UInt64.add_zero, hl] at hv; cases hv
  have P6 : wd m6 walkP = some (.ofNat P) := (one K6 M.flat (by omega) (by omega)).trans M.here
  obtain ⟨v, hv, w7, K7⟩ := put_word (by omega) K6.flat h7
  have ev : v = .ofNat (P + 8) := by
    have : (at_ walkP + 8 : E).val m6 = some (.ofNat (P + 8)) := by
      show (E.val m6 (at_ walkP)).bind (fun a => some (a + 8)) = _
      rw [at_val, P6]; exact congrArg some (ofNat_add _ _)
    exact Option.some.inj (hv.symm.trans this)
  subst ev
  obtain ⟨v, hv, w8', K8⟩ := put_word (by omega) K7.flat (show (put idAt (at_ walkP + 8 + at_ lenAt)).eval S fs (n + 1) d m7 = .ok g' from h8)
  have ev : v = .ofNat (P + 8 + l.toNat) := by
    have : (at_ walkP + 8 + at_ lenAt : E).val m7 = some (.ofNat (P + 8 + l.toNat)) := by
      show ((E.val m7 (at_ walkP)).bind (fun a => some (a + 8))).bind (fun a => (E.val m7 (at_ lenAt)).map (a + ·)) = _
      rw [at_val, at_val, one K7 K6.flat (by omega) (by omega), P6, one K7 K6.flat (by omega) (by omega), w6]
      show some (UInt64.ofNat P + UInt64.ofNat 8 + l) = _
      rw [ofNat_add, ← ofNat_add _ l.toNat, UInt64.ofNat_toNat]
    exact Option.some.inj (hv.symm.trans this)
  subst ev
  have near : ∀ {x : Nat × Nat} {p k : Nat}, p + 8 ≤ table → heap ≤ p → x = (p, 8) → heap ≤ x.1 ∧ x.1 + x.2 ≤ input ∧ (x.1 + x.2 ≤ table ∨ table + 8 * k ≤ x.1) := fun a b e => by
    subst e; exact ⟨b, by simp only; omega, .inl a⟩
  refine ⟨_, A, L, P + 8, l.toNat, ((M.kept.trans (mine K6 (by omega) (by omega))).trans (mine K7 (by omega) (by omega))).trans (mine K8 (by omega) (by omega)), few, ?_, ?_, ?_, ?_, most, w8', by omega, by omega⟩
  · rw [one K8 K7.flat (by omega) (by omega), one K7 K6.flat (by omega) (by omega), one K6 M.flat (by omega) (by omega)]; exact M.count
  · rw [show P + 8 - 8 = P by omega]
    exact ((M.walk.keeps M.flat (by omega) K6 few fun x hx => near (by omega) (by omega) (List.mem_singleton.1 hx)).keeps K6.flat (by omega) K7 few fun x hx =>
      near (by omega) (by omega) (List.mem_singleton.1 hx)).keeps K7.flat (by omega) K8 few fun x hx => near (by omega) (by omega) (List.mem_singleton.1 hx)
  · rw [one K8 K7.flat (by omega) (by omega)]; exact w7
  · rw [one K8 K7.flat (by omega) (by omega), one K7 K6.flat (by omega) (by omega), w6, UInt64.ofNat_toNat]

end

/-- It holds after writes elsewhere in the heap. -/
theorem Walked.keeps {g g' : GuestMem} {c : Nat} {A L : Nat → Nat} {D l : Nat} (w : Walked g c A L D l) (F : Flat g) {W : List (Nat × Nat)} (K : Keeps W g g')
    (o : ∀ x ∈ W, heap + 288 ≤ x.1 ∧ x.1 + x.2 ≤ input) : Walked g' c A L D l := by
  have ct : table = 12884901920 := rfl
  have cc : countAt = 12884901888 := rfl
  have cd : dataAt = 12884901896 := rfl
  have cl : lenAt = 12884901904 := rfl
  have cp : idAt = 12884901912 := rfl
  have ch : heap = 12884901888 := rfl
  have := w.high; have := w.few
  have same : ∀ p, p + 8 ≤ heap + 288 → wd g' p = wd g p := fun p hp => K.wd F (p := p) (by omega) fun x hx => by have := o x hx; omega
  have few := w.few
  have wk : Walk g' c (D - 8) A L := by
    refine Walk.keeps w.walk F ?_ K few ?_
    · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) w.high
    · intro x hx
      obtain ⟨a, b⟩ := o x hx
      rw [ch] at a ⊢
      rw [ct]
      exact ⟨by omega, b, .inr (by omega)⟩
  have e1 := same countAt (by omega)
  have e2 := same dataAt (by omega)
  have e3 := same lenAt (by omega)
  have e4 := same idAt (by omega)
  exact { few := few, count := e1.trans w.count, walk := wk, data := e2.trans w.data, long := e3.trans w.long, most := w.most, prog := e4.trans w.prog, low := w.low, high := w.high }

section
variable {g : GuestMem} {c : Nat} {A L : Nat → Nat} {D l : Nat} (w : Walked g c A L D l)
include w

theorem Walked.data_points : OrderFill.Points g dataAt (.ofNat D) := by
  have := w.high; have := w.low
  exact ⟨by decide, w.data, by rw [lit_toNat (by omega)]; omega⟩
theorem Walked.prog_points : OrderFill.Points g idAt (.ofNat (D + l)) := by
  have := w.high; have := w.low
  exact ⟨by decide, w.prog, by rw [lit_toNat (by omega)]; omega⟩
theorem Walked.acct_points {i : Nat} (hi : i < c) : OrderFill.Points g (table + 8 * i) (.ofNat (A i)) := by
  have := w.high; have := w.few; have := w.walk.low i hi; have := w.walk.top i hi
  exact ⟨by simp only [table, heap]; omega, w.walk.table i hi, by rw [lit_toNat (by omega)]; omega⟩
end

#assert_std_axioms walked Walked.keeps Walked.acct_points
end SolanaLift.Vault
