-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# A one-time key signs once

`SigOk` is a signature of hash chains (`Program`): a one-time key is the digest of the ends of 128 chains of three steps,
and a signature shows, of each chain, the value as many steps from its start as a base-four digit of the salted message.
Whoever has a signature can walk each chain on towards its end, to the values of greater digits, and cannot walk it back.
The digits of every signed message add up to one number (`sigSum`), so another message has a smaller digit somewhere.

* `digit_below`: numbers that differ, with digits of one sum, have a digit that is smaller in the second.
* `sig_once`: two signatures under one one-time key, of different messages. On some chain the second shows a value
  nearer the start than the first's, and its steps reach the first's: the last of them is a block that was hashed
  and whose digest is the value the first signature showed. Or the blocks hashed are `Broken`.
* `sig_once_other`: the same of the first, on another chain. A key that signs twice has shown both.
* `one_nonce`: a one-time key is good at one nonce. Two signatures under one key by the one-time key at one place are for one nonce, for the nonce's generation is in what the
  one-time key is the digest of. So whatever keys an account has one after another, no one-time key signs for it again (`Rotation`).

So a second signature made from a first one names an input of the hash for a digest the first one gave. The blocks are
those of the two checks (`Q`), and the input is written down.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Digits -/

theorem Dg.nat_lt (m : Dg) : m.nat < 4 ^ sigChains := by
  have := m.a.isLt; have := m.b.isLt; have := m.c.isLt; have := m.d.isLt
  simp only [Dg.nat, sigChains]
  omega

theorem Dg.nat_inj {m m' : Dg} (e : m.nat = m'.nat) : m = m' := by
  have := m.a.isLt; have := m.b.isLt; have := m.c.isLt; have := m.d.isLt
  have := m'.a.isLt; have := m'.b.isLt; have := m'.c.isLt; have := m'.d.isLt
  simp only [Dg.nat] at e
  exact Dg.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))
    (BitVec.eq_of_toNat_eq (by omega))

/-- **Digits of one sum.** Two numbers of `n` digits that differ, the second's digits adding up to no more than the first's:
some digit of the second is smaller. -/
theorem digit_below : ∀ (n : Nat) {a b : Nat}, a < 4 ^ n → b < 4 ^ n → a ≠ b → digitSum n b ≤ digitSum n a →
    ∃ j, j < n ∧ b / 4 ^ j % 4 < a / 4 ^ j % 4
  | 0, a, b, ha, hb, ne, _ => absurd (by simp only [Nat.pow_zero] at ha hb; omega) ne
  | n + 1, a, b, ha, hb, ne, le => by
    by_cases h : b % 4 < a % 4
    · exact ⟨0, by omega, by simpa using h⟩
    · have ha' : a / 4 < 4 ^ n := by rw [Nat.pow_succ] at ha; omega
      have hb' : b / 4 < 4 ^ n := by rw [Nat.pow_succ] at hb; omega
      simp only [digitSum] at le
      have ne' : a / 4 ≠ b / 4 := by
        intro e
        rw [e] at le
        omega
      obtain ⟨j, hj, lt⟩ := digit_below n ha' hb' ne' (by omega)
      refine ⟨j + 1, by omega, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ j) 4, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact lt

/-! ## Chains -/

theorem walk_add : ∀ (k j : Nat) (x : Dg), walk H (k + j) x = walk H j (walk H k x)
  | 0, j, x => by rw [Nat.zero_add]; rfl
  | k + 1, j, x => by rw [Nat.add_right_comm]; exact walk_add k j (H x Dg.zero)

theorem WalkIn.add : ∀ {k j : Nat} {x : Dg}, WalkIn H Q (k + j) x ↔ WalkIn H Q k x ∧ WalkIn H Q j (walk H k x)
  | 0, j, x => by rw [Nat.zero_add]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | k + 1, j, x => by
    rw [Nat.add_right_comm]
    simp only [WalkIn, walk, WalkIn.add (k := k), and_assoc]

/-- The last step of a walk. -/
theorem walk_last (k : Nat) (x : Dg) : walk H (k + 1) x = H (walk H k x) Dg.zero := walk_add k 1 x

theorem WalkIn.last {k : Nat} {x : Dg} (h : WalkIn H Q (k + 1) x) : Q (walk H k x) Dg.zero := (WalkIn.add.1 h).2.1

/-- Walks of one length to one value, by blocks that were asked, began in one value. -/
theorem walk_inj (nb : ¬ Broken H Q) : ∀ (k : Nat) {x y : Dg}, WalkIn H Q k x → WalkIn H Q k y → walk H k x = walk H k y → x = y
  | 0, _, _, _, _, e => e
  | k + 1, _, _, hx, hy, e => (block_inj nb hx.1 hy.1 (walk_inj nb k hx.2 hy.2 e)).1

/-- The end of chain `j`. -/
theorem ends_get : ∀ {xs : List Dg} (m : Nat) {j : Nat} {x : Dg}, xs[j]? = some x →
    (ends H xs m)[j]? = some (walk H (3 - m / 4 ^ j % 4) x)
  | [], _, _, _, h => by simp at h
  | y :: l, m, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp only [ends, List.getElem?_cons_zero, Nat.pow_zero, Nat.div_one, h]
  | y :: l, m, j + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [ends, List.getElem?_cons_succ]
    rw [ends_get (m / 4) h, Nat.pow_succ, Nat.mul_comm (4 ^ j) 4, ← Nat.div_div_eq_div_mul]

theorem EndsIn.get : ∀ {xs : List Dg} {m : Nat} {j : Nat} {x : Dg}, EndsIn H Q xs m → xs[j]? = some x →
    WalkIn H Q (3 - m / 4 ^ j % 4) x
  | [], _, _, _, _, h => by simp at h
  | y :: l, m, 0, x, hi, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simpa only [Nat.pow_zero, Nat.div_one, h] using hi.1
  | y :: l, m, j + 1, x, hi, h => by
    simp only [List.getElem?_cons_succ] at h
    have := EndsIn.get hi.2 h
    rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this

/-- Paths of one length from one place to one root began in one value. -/
theorem path_leaf (nb : ¬ Broken H Q) : ∀ {l l' : List Dg} {i : Nat} {v v' r : Dg}, l.length = l'.length →
    Path H Q l i v r → Path H Q l' i v' r → v = v'
  | [], [], _, _, _, _, _, h, h' => h.2.trans h'.2.symm
  | [], _ :: _, _, _, _, _, e, _, _ => by simp at e
  | _ :: _, [], _, _, _, _, e, _, _ => by simp at e
  | s :: l, s' :: l', i, v, v', r, e, h, h' => by
    simp only [Path] at h h'
    have e' : l.length = l'.length := by simpa using e
    by_cases m : i % 2 = 1
    · rw [ite_eq_left m] at h h'
      exact (block_inj nb h.1 h'.1 (path_leaf nb e' h.2 h'.2)).2
    · rw [ite_eq_right m] at h h'
      exact (block_inj nb h.1 h'.1 (path_leaf nb e' h.2 h'.2)).1

theorem ends_length : ∀ (xs : List Dg) (m : Nat), (ends H xs m).length = xs.length
  | [], _ => rfl
  | _ :: l, m => by rw [ends, List.length_cons, List.length_cons, ends_length l]

/-- Chains of one length with one digest, by blocks that were asked, have one start and the same blocks. -/
theorem chainFrom_inj (nb : ¬ Broken H Q) : ∀ {l m : List Dg} {x y : Dg}, l.length = m.length → ChainIn H Q x l → ChainIn H Q y m →
    chainFrom H x l = chainFrom H y m → x = y ∧ l = m
  | [], [], _, _, _, _, _, e => ⟨e, rfl⟩
  | [], _ :: _, _, _, len, _, _, _ => by simp at len
  | _ :: _, [], _, _, len, _, _, _ => by simp at len
  | _ :: _, _ :: _, _, _, len, hl, hm, e => by
    obtain ⟨e₁, rfl⟩ := chainFrom_inj nb (by simpa using len) hl.2 hm.2 e
    obtain ⟨rfl, rfl⟩ := block_inj nb hl.1 hm.1 e₁
    exact ⟨rfl, rfl⟩

/-! ## Signatures -/

/-- Two signatures under one one-time key show values that end their chains in the same values. -/
theorem sig_ends (nb : ¬ Broken H Q) {vk m₁ m₂ : Dg} {i : Nat} {s₁ s₂ : Sig} {p₁ p₂ : List Dg}
    (h₁ : SigOk H Q vk i m₁ s₁ p₁) (h₂ : SigOk H Q vk i m₂ s₂ p₂) :
    ends H s₁.shown (salted H m₁ s₁.salt) = ends H s₂.shown (salted H m₂ s₂.salt) :=
  (chainFrom_inj nb (by rw [ends_length, ends_length, h₁.1, h₂.1]) h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1
    (path_leaf nb (h₁.2.1.trans h₂.2.1.symm) h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2)).2

theorem genOf_inj {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (e : genOf i = genOf j) : i / 2 ^ keyDepth = j / 2 ^ keyDepth := by
  have e := congrArg (fun x : Dg => x.b.toNat) e
  simp only [genOf, BitVec.toNat_ofNat] at e
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hj)] at e

/-- **A one-time key is good at one nonce.** Two signatures under one key of an account, for nonces whose one-time keys are at one place, are for one nonce, or the blocks hashed are
`Broken`. A key that comes back in a later generation has the same places and other nonces, and none of its one-time keys signs there. -/
theorem one_nonce (nb : ¬ Broken H Q) {vk m₁ m₂ : Dg} {i j : Nat} {s₁ s₂ : Sig} {p₁ p₂ : List Dg} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h₁ : SigOk H Q vk i m₁ s₁ p₁) (h₂ : SigOk H Q vk j m₂ s₂ p₂) (place : i % 2 ^ keyDepth = j % 2 ^ keyDepth) : i = j := by
  have p := h₂.2.2.2.2.2.2
  rw [← place] at p
  have g := genOf_inj hi hj (chainFrom_inj nb (by rw [ends_length, ends_length, h₁.1, h₂.1]) h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1
    (path_leaf nb (h₁.2.1.trans h₂.2.1.symm) h₁.2.2.2.2.2.2 p)).1
  rw [← Nat.div_add_mod i (2 ^ keyDepth), ← Nat.div_add_mod j (2 ^ keyDepth), g, place]

/-- **A one-time key signs once.** Two signatures with one one-time key of an account, of different messages: on some chain `j` the
second shows a value `y` at a smaller digit than the first's `x`, and `k + 1` steps from `y` reach `x`. The last of those steps is a
block that was hashed, `walk H k y`, and its digest is `x`, which the first signature showed. A second signature made by somebody who
has the first and not the key names an input of the hash for an output it was given; and one key that makes both has shown, of that
chain, a value before the one its first signature showed. This holds unless the blocks hashed are `Broken`. -/
theorem sig_once (nb : ¬ Broken H Q) {vk m₁ m₂ : Dg} {i : Nat} {s₁ s₂ : Sig} {p₁ p₂ : List Dg}
    (h₁ : SigOk H Q vk i m₁ s₁ p₁) (h₂ : SigOk H Q vk i m₂ s₂ p₂) (ne : m₁ ≠ m₂) :
    ∃ (j k : Nat) (x y : Dg), s₁.shown[j]? = some x ∧ s₂.shown[j]? = some y ∧
      salted H m₂ s₂.salt / 4 ^ j % 4 + (k + 1) = salted H m₁ s₁.salt / 4 ^ j % 4 ∧
      Q (walk H k y) Dg.zero ∧ H (walk H k y) Dg.zero = x := by
  have same := sig_ends nb h₁ h₂
  obtain ⟨l₁, _, q₁, t₁, e₁, _, _⟩ := h₁
  obtain ⟨l₂, _, q₂, t₂, e₂, _, _⟩ := h₂
  have nm : salted H m₁ s₁.salt ≠ salted H m₂ s₂.salt := fun e => ne (block_inj nb q₁ q₂ (Dg.nat_inj e)).1
  obtain ⟨j, hj, lt⟩ : ∃ j, j < sigChains ∧ salted H m₂ s₂.salt / 4 ^ j % 4 < salted H m₁ s₁.salt / 4 ^ j % 4 :=
    digit_below sigChains (Dg.nat_lt _) (Dg.nat_lt _) nm (Nat.le_of_eq (t₂.trans t₁.symm))
  have g₁ : s₁.shown[j]? = some (s₁.shown[j]'(by rw [l₁]; exact hj)) := List.getElem?_eq_getElem _
  have g₂ : s₂.shown[j]? = some (s₂.shown[j]'(by rw [l₂]; exact hj)) := List.getElem?_eq_getElem _
  generalize s₁.shown[j]'(by rw [l₁]; exact hj) = x at g₁
  generalize s₂.shown[j]'(by rw [l₂]; exact hj) = y at g₂
  have w₁ := EndsIn.get e₁ g₁
  have w₂ := EndsIn.get e₂ g₂
  have e : walk H (3 - salted H m₁ s₁.salt / 4 ^ j % 4) x = walk H (3 - salted H m₂ s₂.salt / 4 ^ j % 4) y := by
    have a := ends_get (H := H) (salted H m₁ s₁.salt) g₁
    rw [same, ends_get (H := H) (salted H m₂ s₂.salt) g₂] at a
    exact (Option.some.inj a).symm
  have ha : salted H m₁ s₁.salt / 4 ^ j % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize ea : salted H m₁ s₁.salt / 4 ^ j % 4 = a at lt w₁ e ha
  generalize eb : salted H m₂ s₂.salt / 4 ^ j % 4 = b at lt w₂ e
  obtain ⟨k, rfl⟩ : ∃ k, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
  have split : 3 - b = (k + 1) + (3 - (b + (k + 1))) := by omega
  rw [split, walk_add] at e
  rw [split] at w₂
  obtain ⟨u, v⟩ := WalkIn.add.1 w₂
  have x_eq := walk_inj nb _ w₁ v e
  exact ⟨j, k, x, y, g₁, g₂, by rw [ea, eb], u.last, by rw [x_eq, walk_last]⟩

/-- The same of the first signature: where the second has a greater digit, the first shows a value before the second's. Two signatures of
different messages under one one-time key each give away, on some chain, what the other kept. -/
theorem sig_once_other (nb : ¬ Broken H Q) {vk m₁ m₂ : Dg} {i : Nat} {s₁ s₂ : Sig} {p₁ p₂ : List Dg}
    (h₁ : SigOk H Q vk i m₁ s₁ p₁) (h₂ : SigOk H Q vk i m₂ s₂ p₂) (ne : m₁ ≠ m₂) :
    ∃ (j k : Nat) (x y : Dg), s₂.shown[j]? = some x ∧ s₁.shown[j]? = some y ∧
      salted H m₁ s₁.salt / 4 ^ j % 4 + (k + 1) = salted H m₂ s₂.salt / 4 ^ j % 4 ∧
      Q (walk H k y) Dg.zero ∧ H (walk H k y) Dg.zero = x :=
  sig_once nb h₂ h₁ (Ne.symm ne)

#assert_std_axioms digit_below walk_inj path_leaf chainFrom_inj sig_ends genOf_inj one_nonce sig_once sig_once_other

end PanZk.Zkvm.SolanaSquared.Book
