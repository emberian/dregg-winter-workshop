-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Claims
import SolanaLift.Vault.Ends
import SolanaLift.Vault.Leaves
import SolanaLift.Vault.Stakers

/-!
# What a certificate that the vault takes is of

The rule is `PanZk.Zkvm.Samasika.Certify.Takes`: signers whose keys ascend, none of them convicted, behind whom stood more than two thirds of what is left of the table when its epoch began. Here is what the text
of `certify` counts, piece by piece, over the accounts as they were given: what a signer weighs (`weighed`), what is left of a table (`leftOf`), that one key is below the next (`Below`), and more than two
thirds without a product that could wrap (`two_thirds_ok`).
-/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit SealedQueue PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault.Crossing (sf)

set_option autoImplicit false

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g m m' : GuestMem}

/-! ## Words -/

theorem toNat_sub {x y : UInt64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)

theorem val2 {op : Bop} {a b : E} {x y : UInt64} (ha : a.val m = some x) (hb : b.val m = some y) (no : op ≠ .div ∧ op ≠ .mod := by decide) : (E.bin op a b).val m = some (op.val x y) := by
  rw [E.bin_val no, ha, hb]; rfl

/-- Checks change no memory. -/
theorem foot_keeps_nothing {r : Nat} : ∀ {ts : List Test} {m m' : GuestMem}, (need r ts).eval S fs (n + 1) d m = .ok m' → m' = m
  | [], _, _, h => by cases h
  | _ :: _, _, _, h => by
    rcases unless_ok h with ⟨-, e⟩ | ⟨-, h⟩
    · exact e
    · exact foot_keeps_nothing h

/-- **More than two thirds**, as the text finds it: with what is missing of the total, `r`, that is `2 r < s`. -/
theorem two_thirds_ok {left signed : UInt64} (hl : (at_ kLeft).val m = some left) (hs : (at_ kSigned).val m = some signed) (F : Flat m) (h : twoThirds.eval S fs (n + 1) d m = .ok m') :
    2 * left.toNat < 3 * signed.toNat ∧ Keeps [(kN, 8)] m m' := by
  rcases unless_ok h with ⟨t, rfl⟩ | ⟨t, h⟩
  · obtain ⟨x, y, e1, e2, lt⟩ := lt_held t
    rw [hl] at e1; rw [hs] at e2; cases e1; cases e2
    exact ⟨by omega, .refl F⟩
  · obtain ⟨x, y, e1, e2, le⟩ := lt_false t
    rw [hl] at e1; rw [hs] at e2; cases e1; cases e2
    obtain ⟨u, h1, q1⟩ := Res.bind_ok h
    obtain ⟨v, hv, w, k⟩ := put_word (by decide) F h1
    obtain rfl : left - signed = v := Option.some.inj ((val2 (op := .sub) hl hs).symm.trans hv)
    have s2 : (at_ kSigned).val u = some signed := by rw [at_val, k.wd F (by decide) (by decide), ← at_val]; exact hs
    have n2 : (at_ kN).val u = some (left - signed) := by rw [at_val]; exact w
    obtain ⟨u2, h2, q2⟩ := Res.bind_ok q1
    obtain ⟨t1, e⟩ := must_ok h2
    rw [e] at q2
    obtain ⟨t2, e⟩ := must_ok q2
    obtain ⟨x, y, e1, e2, lt1⟩ := lt_held t1
    rw [n2] at e1; rw [s2] at e2; cases e1; cases e2
    obtain ⟨x, y, e1, e2, lt2⟩ := lt_held t2
    rw [n2] at e1; cases e1
    obtain rfl : signed - (left - signed) = y := Option.some.inj ((val2 (op := .sub) s2 n2).symm.trans e2)
    have a1 := toNat_sub le
    have a2 := toNat_sub (x := signed) (y := left - signed) (by omega)
    rw [e]
    exact ⟨by omega, k⟩

/-! ## A quotient -/

/-- The state of the division between two bits: `b` of them are left, and of the bits above the quotient and the rest are there. -/
structure Halfway (num unit : UInt64) (b : Nat) (m : GuestMem) : Prop where
  flat : Flat m
  num_ : wd m kNum = some num
  unit_ : wd m kUnit = some unit
  bit : wd m kBit = some (.ofNat b)
  so_far : ∃ q r : UInt64, wd m kQuot = some q ∧ wd m kRem = some r ∧ num.toNat / 2 ^ b = q.toNat * unit.toNat + r.toNat ∧ r.toNat < unit.toNat

/-- The body of the division's loop. -/
def bitBody : Stm := .all [
  put kBit (at_ kBit - 1), put kRem (.bin .or (.bin .lsh (at_ kRem) 1) (.bin .and (.bin .rsh (at_ kNum) (at_ kBit)) 1)), put kQuot (.bin .lsh (at_ kQuot) 1),
  .unless (lt (at_ kRem) (at_ kUnit)) <| put kRem (at_ kRem - at_ kUnit) ++ put kQuot (at_ kQuot + 1)]
theorem quotF_text : quotF = .all [put kQuot 0, put kRem 0, put kBit 64, .loop bitBody (ne (at_ kBit) 0)] := rfl

/-- A bit more below a rest that has room for it. -/
theorem push_bit {r num : UInt64} {b : Nat} (hb : b < 64) (hr : r.toNat < 2 ^ 63) :
    ((r <<< ((1 : UInt64) &&& 63)) ||| ((num >>> (UInt64.ofNat b &&& 63)) &&& 1)).toNat = 2 * r.toNat + num.toNat / 2 ^ b % 2 := by
  have e63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := rfl
  have b' : (UInt64.ofNat b &&& 63).toNat = b := by rw [UInt64.toNat_and, lit_toNat (by omega), e63, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e1 : (r <<< ((1 : UInt64) &&& 63)).toNat = r.toNat <<< 1 := by
    rw [UInt64.toNat_shiftLeft, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide]
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have e2 : ((num >>> (UInt64.ofNat b &&& 63)) &&& 1).toNat = num.toNat / 2 ^ b % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, b', show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb]
  rw [UInt64.toNat_or, e1, e2, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

theorem bit_ok {num unit : UInt64} (hu : unit.toNat < 2 ^ 63) {b : Nat} (hb : b < 64) (H : Halfway num unit (b + 1) m) (h : bitBody.eval S fs (n + 1) d m = .ok m') : Halfway num unit b m' ∧
    Keeps [(kQuot, 24)] m m' := by
  obtain ⟨q, r, hq, hr, eq_, lt⟩ := H.so_far
  have F := H.flat
  have c1 : kNum = kBase + 144 := rfl
  have c2 : kUnit = kBase + 152 := rfl
  have c3 : kQuot = kBase + 160 := rfl
  have c4 : kRem = kBase + 168 := rfl
  have c5 : kBit = kBase + 176 := rfl
  have cb : kBase = 12884905392 := rfl
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨v1, e1, w1, k1⟩ := put_word (by decide) F h1
  have v1e : v1 = .ofNat b := by
    have := (val2 (op := .sub) ((at_val m kBit).trans H.bit) (show (1 : E).val m = some 1 from rfl)).symm.trans e1
    rw [← Option.some.inj this]
    show UInt64.ofNat (b + 1) - 1 = _
    exact UInt64.toNat_inj.mp (by rw [toNat_sub (by rw [lit_toNat (by omega)]; show 1 ≤ _; omega), lit_toNat (by omega), lit_toNat (by omega)]; rfl)
  subst v1e
  have F1 := k1.flat
  have p1 : ∀ {p : Nat} {x : UInt64}, p < 2 ^ 40 → (p + 8 ≤ kBit ∨ kBit + 8 ≤ p) → wd m p = some x → wd m1 p = some x := fun hp o e => (k1.wd F (by omega) (by simp only [Off, List.mem_singleton, forall_eq]; omega)).trans e
  obtain ⟨v2, e2, w2, k2⟩ := put_word (by decide) F1 h2
  have v2e : v2.toNat = 2 * r.toNat + num.toNat / 2 ^ b % 2 := by
    have := (val2 (op := .or) (val2 (op := .lsh) ((at_val m1 kRem).trans (p1 (by omega) (by omega) hr)) (show (1 : E).val m1 = some 1 from rfl))
      (val2 (op := .and) (val2 (op := .rsh) ((at_val m1 kNum).trans (p1 (by omega) (by omega) H.num_)) ((at_val m1 kBit).trans w1)) (show (1 : E).val m1 = some 1 from rfl))).symm.trans e2
    rw [← Option.some.inj this]; exact push_bit hb (by omega)
  have F2 := k2.flat
  have p2 : ∀ {p : Nat} {x : UInt64}, p < 2 ^ 40 → (p + 8 ≤ kRem ∨ kRem + 8 ≤ p) → wd m1 p = some x → wd m2 p = some x := fun hp o e => (k2.wd F1 (by omega) (by simp only [Off, List.mem_singleton, forall_eq]; omega)).trans e
  obtain ⟨v3, e3, w3, k3⟩ := put_word (by decide) F2 h3
  have big : num.toNat < 2 ^ 64 := num.toNat_lt
  have half : num.toNat / 2 ^ (b + 1) = num.toNat / 2 ^ b / 2 := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have upos : 0 < unit.toNat := by omega
  have qs : q.toNat ≤ num.toNat / 2 ^ (b + 1) := by rw [eq_]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ upos) (Nat.le_add_right _ _)
  have qh : q.toNat < 2 ^ 63 := by have := Nat.div_le_self num.toNat (2 ^ b); omega
  have v3e : v3.toNat = 2 * q.toNat := by
    have := (val2 (op := .lsh) ((at_val m2 kQuot).trans (p2 (by omega) (by omega) (p1 (by omega) (by omega) hq))) (show (1 : E).val m2 = some 1 from rfl)).symm.trans e3
    rw [← Option.some.inj this]
    show (q <<< ((1 : UInt64) &&& 63)).toNat = _
    rw [UInt64.toNat_shiftLeft, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide, Nat.shiftLeft_eq]; omega
  have F3 := k3.flat
  have p3 : ∀ {p : Nat} {x : UInt64}, p < 2 ^ 40 → (p + 8 ≤ kQuot ∨ kQuot + 8 ≤ p) → wd m2 p = some x → wd m3 p = some x := fun hp o e => (k3.wd F2 (by omega) (by simp only [Off, List.mem_singleton, forall_eq]; omega)).trans e
  have total : num.toNat / 2 ^ b = 2 * q.toNat * unit.toNat + (2 * r.toNat + num.toNat / 2 ^ b % 2) := by rw [Nat.mul_assoc]; omega
  have all : Keeps [(kQuot, 24)] m m3 := by
    have in_ : ∀ {p : Nat}, kQuot ≤ p → p + 8 ≤ kQuot + 24 → ∀ x ∈ [(p, 8)], ∃ v ∈ [(kQuot, 24)], v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun a b x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, a, b⟩
    exact ((k1.widen (in_ (by omega) (by omega))).trans (k2.widen (in_ (by omega) (by omega)))).trans (k3.widen (in_ (by omega) (by omega)))
  have num3 := p3 (by omega) (by omega) (p2 (by omega) (by omega) (p1 (by omega) (by omega) H.num_))
  have unit3 := p3 (by omega) (by omega) (p2 (by omega) (by omega) (p1 (by omega) (by omega) H.unit_))
  have bit3 := p3 (p := kBit) (by omega) (by omega) (p2 (by omega) (by omega) w1)
  have rem3 := p3 (p := kRem) (by omega) (by omega) w2
  rcases unless_ok h with ⟨t, rfl⟩ | ⟨t, h⟩
  · obtain ⟨x, y, a1, a2, l⟩ := lt_held t
    rw [at_val, rem3] at a1; rw [at_val, unit3] at a2; cases a1; cases a2
    exact ⟨⟨F3, num3, unit3, bit3, v3, v2, w3, rem3, by rw [v3e, v2e]; exact total, l⟩, all⟩
  · obtain ⟨x, y, a1, a2, l⟩ := lt_false t
    rw [at_val, rem3] at a1; rw [at_val, unit3] at a2; cases a1; cases a2
    obtain ⟨m4, h4, h5⟩ := Res.bind_ok h
    obtain ⟨v4, e4, w4, k4⟩ := put_word (by decide) F3 h4
    have v4e : v4.toNat = v2.toNat - unit.toNat := by
      have := (val2 (op := .sub) ((at_val m3 kRem).trans rem3) ((at_val m3 kUnit).trans unit3)).symm.trans e4
      rw [← Option.some.inj this]; exact toNat_sub l
    have F4 := k4.flat
    have p4 : ∀ {p : Nat} {x : UInt64}, p < 2 ^ 40 → (p + 8 ≤ kRem ∨ kRem + 8 ≤ p) → wd m3 p = some x → wd m4 p = some x := fun hp o e => (k4.wd F3 (by omega) (by simp only [Off, List.mem_singleton, forall_eq]; omega)).trans e
    obtain ⟨v5, e5, w5, k5⟩ := put_word (by decide) F4 h5
    have v5e : v5.toNat = 2 * q.toNat + 1 := by
      have := (val2 (op := .add) ((at_val m4 kQuot).trans (p4 (by omega) (by omega) w3)) (show (1 : E).val m4 = some 1 from rfl)).symm.trans e5
      rw [← Option.some.inj this]
      show (v3 + 1).toNat = _
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
    have p5 : ∀ {p : Nat} {x : UInt64}, p < 2 ^ 40 → (p + 8 ≤ kQuot ∨ kQuot + 8 ≤ p) → wd m4 p = some x → wd m' p = some x := fun hp o e => (k5.wd F4 (by omega) (by simp only [Off, List.mem_singleton, forall_eq]; omega)).trans e
    have in_ : ∀ {p : Nat}, kQuot ≤ p → p + 8 ≤ kQuot + 24 → ∀ x ∈ [(p, 8)], ∃ v ∈ [(kQuot, 24)], v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun a b x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, a, b⟩
    refine ⟨⟨k5.flat, p5 (by omega) (by omega) (p4 (by omega) (by omega) num3), p5 (by omega) (by omega) (p4 (by omega) (by omega) unit3), p5 (by omega) (by omega) (p4 (by omega) (by omega) bit3), v5, v4, w5,
      p5 (by omega) (by omega) w4, ?_, by omega⟩, (all.trans (k4.widen (in_ (by omega) (by omega)))).trans (k5.widen (in_ (by omega) (by omega)))⟩
    rw [v5e, v4e, v2e, total, Nat.add_mul, Nat.one_mul]; omega

theorem bits_ok {num unit : UInt64} (hu : unit.toNat < 2 ^ 63) : ∀ (n d b : Nat) {m m' : GuestMem}, b < 64 → Halfway num unit (b + 1) m → (Stm.loop bitBody (ne (at_ kBit) 0)).eval S fs n d m = .ok m' →
    Halfway num unit 0 m' ∧ Keeps [(kQuot, 24)] m m'
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, b, m, m', hb, H, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    obtain ⟨H1, k⟩ := bit_ok hu hb H h1
    have e : (ne (at_ kBit) 0).val u = some (decide (b ≠ 0)) := by
      simp only [Test.val, Kit.ne, at_val, H1.bit, Option.bind_some]
      show some (UInt64.ofNat b != 0) = _
      refine congrArg some ?_
      by_cases z : b = 0
      · subst z; rfl
      · have : UInt64.ofNat b ≠ 0 := fun e => z (by have := congrArg UInt64.toNat e; rwa [lit_toNat (by omega)] at this)
        simp [this, z]
    rw [e] at h2
    cases b with
    | zero => cases h2; exact ⟨H1, k⟩
    | succ b => obtain ⟨H2, k2⟩ := bits_ok hu n d b (by omega) H1 h2; exact ⟨H2, k.trans k2⟩

/-- **The quotient and the rest.** -/
theorem quot_ok {num unit : UInt64} (hu : 0 < unit.toNat ∧ unit.toNat < 2 ^ 63) (F : Flat m) (h1 : wd m kNum = some num) (h2 : wd m kUnit = some unit) (h : quotF.eval S fs (n + 1) d m = .ok m') :
    (∃ q r : UInt64, wd m' kQuot = some q ∧ wd m' kRem = some r ∧ q.toNat = num.toNat / unit.toNat ∧ r.toNat = num.toNat % unit.toNat) ∧ Keeps [(kQuot, 24)] m m' := by
  rw [quotF_text] at h
  obtain ⟨m1, e1, h⟩ := Res.bind_ok h
  obtain ⟨m2, e2, h⟩ := Res.bind_ok h
  obtain ⟨m3, e3, h⟩ := Res.bind_ok h
  obtain ⟨v1, a1, w1, k1⟩ := put_word (by decide) F e1
  obtain ⟨v2, a2, w2, k2⟩ := put_word (by decide) k1.flat e2
  obtain ⟨v3, a3, w3, k3⟩ := put_word (by decide) k2.flat e3
  cases a1; cases a2; cases a3
  have K : Keeps [(kQuot, 24)] m m3 := by
    have in_ : ∀ {p : Nat}, kQuot ≤ p ∧ p + 8 ≤ kQuot + 24 → ∀ x ∈ [(p, 8)], ∃ v ∈ [(kQuot, 24)], v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun a x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, a⟩
    exact ((k1.widen (in_ (by decide))).trans (k2.widen (in_ (by decide)))).trans (k3.widen (in_ (by decide)))
  have H : Halfway num unit 64 m3 := ⟨k3.flat, (K.wd F (by decide) (by decide)).trans h1, (K.wd F (by decide) (by decide)).trans h2, w3, 0, 0,
    (k3.wd k2.flat (by decide) (by decide)).trans ((k2.wd k1.flat (by decide) (by decide)).trans w1), (k3.wd k2.flat (by decide) (by decide)).trans w2,
    by rw [Nat.div_eq_of_lt num.toNat_lt]; show 0 = 0 * _ + 0; omega, hu.1⟩
  obtain ⟨H, k⟩ := bits_ok hu.2 (n + 1) d 63 (by decide) H (show (Stm.loop bitBody (ne (at_ kBit) 0)).eval S fs (n + 1) d m3 = .ok m' from h)
  obtain ⟨q, r, hq, hr, e, lt⟩ := H.so_far
  rw [Nat.pow_zero, Nat.div_one] at e
  refine ⟨⟨q, r, hq, hr, ?_, ?_⟩, K.trans k⟩
  · rw [e, Nat.mul_comm, Nat.mul_add_div hu.1, Nat.div_eq_of_lt lt]; omega
  · rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

/-! ## A page of the table -/

/-- **A page that an instruction goes on with is whole**: as long as a page is, under the name of one, and given to be written. So nothing is read past its end, nor written where the runtime would not have it. -/
theorem page_whole (h : pageF.eval S fs (n + 1) d m = .ok m') : (w8 (at_ kPage) aLen).val m' = some (.ofNat pageLen) ∧ (w8 (at_ kPage) (sf 0)).val m' = some pageTag ∧
    ∃ x, (w1 (at_ kPage) aWritable).val m' = some x ∧ x ≠ 0 := by
  obtain ⟨m1, -, h⟩ := Res.bind_ok h
  obtain ⟨m2, -, h⟩ := Res.bind_ok h
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨m4, h4, h5⟩ := Res.bind_ok h
  obtain ⟨t5, rfl⟩ := must_ok h5
  obtain ⟨t4, rfl⟩ := must_ok h4
  obtain ⟨t3, rfl⟩ := must_ok h3
  obtain ⟨x, a1, a2⟩ := eq_held t3
  obtain ⟨y, b1, b2⟩ := eq_held t4
  obtain ⟨z, w, c1, c2, ne⟩ := ne_held t5
  cases a2; cases b2; cases c2
  exact ⟨a1, b1, z, c1, ne⟩

/-! ## What a signer weighs -/

/-- The word at a field of the account at `a`. -/
def fw (g : GuestMem) (a o : Nat) : UInt64 := wAt g (.ofNat (a + sf o))

/-- Whether the staker of the account at `a` was convicted, as the text tells it. -/
def isConvicted (g : GuestMem) (a : Nat) : Prop := ∃ x, g.load .b1 (.ofNat (a + sf sConvicted)) = some x ∧ x ≠ 0

/-- What the signature of the staker with the account at `a` counts for now: the stake behind it, while it has one of its own to lose. -/
def weightNow (g : GuestMem) (a : Nat) : UInt64 := if fw g a sBonded = 0 then 0 else fw g a sBehind
/-- What it counted for when epoch `e` began: what is written down of that epoch, or what it is since the account changed last. -/
def weightAt (g : GuestMem) (a : Nat) (e : UInt64) : UInt64 := if fw g a sBegun ≤ e then weightNow g a else wAt g (.ofNat (a + sf sWeights) + ((e &&& 3) <<< 3))

/-- Writes to words of the heap, none of them the pointer at `p`. -/
def Spares (W : List (Nat × Nat)) (p : Nat) : Prop := ∀ x ∈ W, x.1 + x.2 ≤ input ∧ (x.1 + x.2 ≤ p ∨ p + 8 ≤ x.1)
instance (W : List (Nat × Nat)) (p : Nat) : Decidable (Spares W p) := inferInstanceAs (Decidable (∀ x ∈ W, _))

/-- What is read through a pointer into the input is what was there, whatever the heap has got since. -/
theorem ptr_val {W : List (Nat × Nat)} {p a : Nat} (F : Flat m) (K : Keeps W m m') (hW : Spares W p) (hp : p < 2 ^ 40) (hx : wd m p = some (.ofNat a)) (ha : input ≤ a ∧ a < 2 ^ 41) (w : MemWidth) {o : Nat}
    (ho : o < 32768) : (E.ld w (at_ p) o).val m' = m.load w (.ofNat (a + o)) := by
  have x' : wd m' p = some (.ofNat a) := (K.wd F (by omega) fun x h => by have := (hW x h).2; omega).trans hx
  have sz := size_pos w
  rw [ld_at x', ofNat_off _ ho]
  exact K.load F fun x h => by rw [lit_toNat (by omega)]; have := (hW x h).1; omega

theorem word_of (F : Flat m) {p a o : Nat} {w : UInt64} (h : m.load .b8 (.ofNat (a + sf o)) = some w) : fw m a o = w := wAt_load F h

theorem weight_ok {a : Nat} {e : UInt64} (F : Flat m) (hr : wd m kRecord = some (.ofNat a)) (ha : input ≤ a ∧ a < 2 ^ 41) (ht : wd m kTable = some e) (h : weightThen.eval S fs (n + 1) d m = .ok m') :
    Keeps [(kWeight, 8)] m m' ∧ ((isConvicted m a ∧ wd m' kWeight = some 0) ∨ (¬ isConvicted m a ∧ wd m' kWeight = some (weightAt m a e) ∧ (¬ fw m a sBegun ≤ e → (fw m a sBegun - e).toNat ≤ 4))) := by
  have W : Spares [(kWeight, 8)] kRecord := by decide
  have rd : ∀ {u : GuestMem} (w : MemWidth) {o : Nat}, Keeps [(kWeight, 8)] m u → o < 32768 → (E.ld w rec_ o).val u = m.load w (.ofNat (a + o)) := fun w _ K ho => ptr_val F K W (by decide) hr ha w ho
  have rd8 : ∀ {u : GuestMem} {o : Nat}, Keeps [(kWeight, 8)] m u → o < 32768 → (w8 rec_ o).val u = m.load .b8 (.ofNat (a + o)) := fun K ho => rd .b8 K ho
  have rd1 : ∀ {u : GuestMem} {o : Nat}, Keeps [(kWeight, 8)] m u → o < 32768 → (w1 rec_ o).val u = m.load .b1 (.ofNat (a + o)) := fun K ho => rd .b1 K ho
  have tb : ∀ {u : GuestMem}, Keeps [(kWeight, 8)] m u → (at_ kTable).val u = some e := fun K => by rw [at_val, K.wd F (by decide) (by decide)]; exact ht
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  obtain ⟨m3, h3, h4⟩ := Res.bind_ok h
  obtain ⟨v1, e1, w1, K1⟩ := put_word (by decide) F h1
  rw [rd8 (.refl F) (by decide)] at e1
  have b1 : fw m a sBehind = v1 := wAt_load F e1
  -- What it weighs now.
  have now_ : Keeps [(kWeight, 8)] m m2 ∧ wd m2 kWeight = some (weightNow m a) := by
    rcases unless_ok h2 with ⟨t, rfl⟩ | ⟨t, h⟩
    · obtain ⟨x, y, a1, a2, ne⟩ := ne_held t
      rw [rd8 K1 (by decide)] at a1; cases a2
      refine ⟨K1, w1.trans (congrArg some ?_)⟩
      rw [weightNow, show fw m a sBonded = x from wAt_load F a1, ite_eq_right (show ¬ x = 0 from ne), b1]
    · obtain ⟨x, a1, a2⟩ := ne_false t
      rw [rd8 K1 (by decide)] at a1; cases a2
      obtain ⟨v, e, w, K⟩ := put_word (by decide) K1.flat h
      cases e
      exact ⟨K1.trans K, w.trans (congrArg some (by rw [weightNow, show fw m a sBonded = 0 from wAt_load F a1, ite_eq_left rfl]; rfl))⟩
  obtain ⟨K2, w2⟩ := now_
  have then_ : Keeps [(kWeight, 8)] m m3 ∧ wd m3 kWeight = some (weightAt m a e) ∧ (¬ fw m a sBegun ≤ e → isConvicted m a ∨ (fw m a sBegun - e).toNat ≤ 4) := by
    rcases unless_ok h3 with ⟨t, rfl⟩ | ⟨t, h⟩
    · obtain ⟨x, y, a1, a2, ge⟩ := Test.held t
      rw [show (Test.mk .ge (at_ kTable) (w8 rec_ (sf sBegun))).a = at_ kTable from rfl, tb K2] at a1; cases a1
      rw [show (Test.mk .ge (at_ kTable) (w8 rec_ (sf sBegun))).b = w8 rec_ (sf sBegun) from rfl, rd8 K2 (by decide)] at a2
      have b : fw m a sBegun = y := wAt_load F a2
      have le : fw m a sBegun ≤ e := by rw [b]; simpa [evalJcc64] using ge
      exact ⟨K2, w2.trans (congrArg some (by rw [weightAt, ite_eq_left le])), fun no => absurd le no⟩
    · have t : ∃ x y, (at_ kTable).val m2 = some x ∧ (w8 rec_ (sf sBegun)).val m2 = some y ∧ evalJcc64 .ge x y = false := by
        simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t
        obtain ⟨x, hx, y, hy, t⟩ := t; exact ⟨x, y, hx, hy, t⟩
      obtain ⟨x, y, a1, a2, lt⟩ := t
      rw [tb K2] at a1; cases a1
      rw [rd8 K2 (by decide)] at a2
      have b : fw m a sBegun = y := wAt_load F a2
      have nle : ¬ fw m a sBegun ≤ e := by rw [b]; simpa [evalJcc64] using lt
      obtain ⟨u, g1, g2⟩ := Res.bind_ok h
      have ok := need_held g1
      obtain rfl : u = m2 := by
        obtain ⟨t', _, _⟩ := ok
        have k := foot_keeps_nothing g1
        exact k
      obtain ⟨v, ev, w, K⟩ := put_word (by decide) K2.flat g2
      refine ⟨K2.trans K, w.trans (congrArg some ?_), fun _ => ?_⟩
      · rw [weightAt, ite_eq_right nle]
        have at_a : (rec_ + E.bin .lsh (.bin .and (at_ kTable) 3) 3).val u = some (.ofNat a + (e &&& 3) <<< ((3 : UInt64) &&& 63)) :=
          val2 (op := .add) ((at_val u kRecord).trans ((K2.wd F (by decide) (by decide)).trans hr)) (val2 (op := .lsh) (b := 3) (val2 (op := .and) (b := 3) (tb K2) rfl) rfl)
        have this : ((rec_ + E.bin .lsh (.bin .and (at_ kTable) 3) 3).val u).bind (fun x => u.load .b8 (x + off (.ofNat (sf sWeights)))) = some v := ev
        rw [at_a, Option.bind_some, off_nat (by decide)] at this
        have low : (e &&& 3).toNat ≤ 3 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
        have sh : ((e &&& 3) <<< 3).toNat = 8 * (e &&& 3).toNat := by rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
        have ad : UInt64.ofNat a + (e &&& 3) <<< ((3 : UInt64) &&& 63) + UInt64.ofNat (sf sWeights) = .ofNat (a + sf sWeights) + ((e &&& 3) <<< 3) := by
          rw [show ((3 : UInt64) &&& 63) = 3 from by decide, ← ofNat_add, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm ((e &&& 3) <<< 3)]
        rw [ad, K2.load F (fun x hx => by
          cases List.mem_singleton.1 hx
          right
          rw [UInt64.toNat_add, lit_toNat (by have : sf sWeights = 285 := rfl; omega), sh]
          have : sf sWeights = 285 := rfl
          have : kWeight + 8 ≤ input := by decide
          show kWeight + 8 ≤ _
          omega)] at this
        exact (wAt_load F this).symm
      · obtain ⟨t', ht', ok⟩ := ok
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl
        · obtain ⟨x, a1, a2⟩ := eq_held ok
          cases a2
          rw [rd1 K2 (by decide)] at a1
          exact .inl ⟨1, a1, by decide⟩
        · obtain ⟨x, z, a1, a3, le⟩ := le_held ok
          cases a3
          have : x = fw m a sBegun - e := by
            have := (val2 (op := .sub) ((rd8 K2 (by decide)).trans a2) (tb K2)).symm.trans a1
            rw [b]; exact (Option.some.inj this).symm
          rw [← this]; exact .inr le
  obtain ⟨K3, w3, old⟩ := then_
  rcases unless_ok h4 with ⟨t, rfl⟩ | ⟨t, h⟩
  · obtain ⟨x, a1, a2⟩ := eq_held t
    cases a2
    rw [rd1 K3 (by decide)] at a1
    have no : ¬ isConvicted m a := fun ⟨x, h1, h2⟩ => h2 (Option.some.inj (h1.symm.trans a1))
    exact ⟨K3, .inr ⟨no, w3, fun x => (old x).resolve_left no⟩⟩
  · obtain ⟨x, y, a1, a2, ne⟩ := eq_false t
    cases a2
    rw [rd1 K3 (by decide)] at a1
    obtain ⟨v, e', w, K⟩ := put_word (by decide) K3.flat h
    cases e'
    exact ⟨K3.trans K, .inl ⟨⟨x, a1, ne⟩, w⟩⟩

/-! ## In the order of their keys -/

/-- A word with its bytes the other way round, as the text makes it. -/
def turned (v : UInt64) : UInt64 := (List.range 7).foldl (fun e i => e <<< ((8 : UInt64) &&& 63) ||| ((v >>> .ofNat (8 * (i + 1))).toUInt8).toUInt64) ((v >>> .ofNat (8 * 0)).toUInt8).toUInt64

/-- The 32 bytes at `p` as a number, the first byte the most: keys are in the order of these. -/
def keyAt (g : GuestMem) (p : Nat) : Nat :=
  (turned (wAt g (.ofNat p))).toNat * 2 ^ 192 + (turned (wAt g (.ofNat (p + 8)))).toNat * 2 ^ 128 + (turned (wAt g (.ofNat (p + 16)))).toNat * 2 ^ 64 + (turned (wAt g (.ofNat (p + 24)))).toNat

theorem byte_in (F : Flat m) {p i : Nat} {v x : UInt64} (hi : i < 8) (h : m.load .b8 (.ofNat p) = some v) (hx : m.load .b1 (.ofNat (p + i)) = some x) : x = ((v >>> .ofNat (8 * i)).toUInt8).toUInt64 := by
  rw [(load_some F hx).2, (load_some F h).2, ← ofNat_add]
  exact congrArg UInt8.toUInt64 (word_byte _ _ hi).symm

theorem be_val (F : Flat m) {q p o : Nat} {v y : UInt64} (hq : wd m q = some (.ofNat p)) (ho : o + 8 < 32768) (h : m.load .b8 (.ofNat (p + o)) = some v) (hy : (be64 (at_ q) o).val m = some y) : y = turned v := by
  have rd : ∀ i, i < 8 → (w1 (at_ q) (o + i)).val m = m.load .b1 (.ofNat (p + o + i)) := fun i hi => by rw [show w1 (at_ q) (o + i) = .ld .b1 (at_ q) (o + i) from rfl, ld_at hq, ofNat_off _ (by omega), Nat.add_assoc]
  have step : ∀ {e : E} {z : UInt64} {i : Nat}, i < 7 → (∀ w, e.val m = some w → w = z) → ∀ w, (E.bin .or (.bin .lsh e 8) (w1 (at_ q) (o + i + 1))).val m = some w →
      w = z <<< ((8 : UInt64) &&& 63) ||| ((v >>> .ofNat (8 * (i + 1))).toUInt8).toUInt64 := fun {e z i} hi ih w hw => by
    simp only [E.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨a, ⟨b, hb, c, hc, rfl⟩, d, hd, rfl⟩ := hw
    cases hc
    have hd : (w1 (at_ q) (o + i + 1)).val m = some d := hd
    rw [Nat.add_assoc] at hd
    have low := byte_in F (i := i + 1) (by omega) h ((rd (i + 1) (by omega)).symm.trans hd)
    rw [ih b hb, low]
    rfl
  have first : ∀ w, (w1 (at_ q) o).val m = some w → w = ((v >>> .ofNat (8 * 0)).toUInt8).toUInt64 := fun w hw => byte_in F (by decide) h ((rd 0 (by decide)).symm.trans hw)
  exact step (i := 6) (by decide) (step (i := 5) (by decide) (step (i := 4) (by decide) (step (i := 3) (by decide) (step (i := 2) (by decide) (step (i := 1) (by decide) (step (i := 0) (by decide) first)))))) y hy

/-- How the comparison stands after the first `i` words of the keys at `p` and `q`: nothing is known and they are the same, or the first is below, or it is above. -/
def Compared (g : GuestMem) (p q i : Nat) (x : UInt64) : Prop :=
  (x = 0 ∧ ∀ j, j < i → wAt g (.ofNat (p + 8 * j)) = wAt g (.ofNat (q + 8 * j))) ∨
  (x = 1 ∧ ∃ j, j < i ∧ (∀ k, k < j → wAt g (.ofNat (p + 8 * k)) = wAt g (.ofNat (q + 8 * k))) ∧ (turned (wAt g (.ofNat (p + 8 * j)))).toNat < (turned (wAt g (.ofNat (q + 8 * j)))).toNat) ∨ x = 2

def compareWord (i : Nat) : Stm := .unless (ne (at_ kLess) 0) <| .unless (eq (w8 (at_ kPrev) (8 * i)) (w8 rec_ (sf sKey + 8 * i))) <| .all [
  put kLess 2, .unless (.mk .ge (be64 (at_ kPrev) (8 * i)) (be64 rec_ (sf sKey + 8 * i))) <| put kLess 1]
theorem ascends_text : ascends = .all [put kLess 0, .all ((List.range 4).map compareWord), must 763 (eq (at_ kLess) 1)] := rfl

theorem compare_ok {p a i : Nat} (hi : i < 4) {x : UInt64} (F : Flat m) (K : Keeps [(kLess, 8)] g m) (F0 : Flat g) (hp : wd g kPrev = some (.ofNat p)) (hr : wd g kRecord = some (.ofNat a))
    (rp : input ≤ p ∧ p < 2 ^ 41) (ra : input ≤ a ∧ a < 2 ^ 41) (hx : wd m kLess = some x) (C : Compared g p (a + sf sKey) i x) (h : (compareWord i).eval S fs (n + 1) d m = .ok m') :
    ∃ y, Keeps [(kLess, 8)] g m' ∧ wd m' kLess = some y ∧ Compared g p (a + sf sKey) (i + 1) y := by
  have sk : sf sKey = 96 := rfl
  have more : x ≠ 0 → Compared g p (a + sf sKey) (i + 1) x := fun nz => by
    rcases C with ⟨z, -⟩ | ⟨o, j, hj, r⟩ | t
    · exact absurd z nz
    · exact .inr (.inl ⟨o, j, by omega, r⟩)
    · exact .inr (.inr t)
  rcases unless_ok h with ⟨t, rfl⟩ | ⟨t, h⟩
  · obtain ⟨u, v, a1, a2, nz⟩ := ne_held t
    rw [at_val, hx] at a1; cases a1; cases a2
    exact ⟨x, K, hx, more nz⟩
  obtain ⟨u, a1, a2⟩ := ne_false t
  rw [at_val, hx] at a1; cases a1; cases a2
  have same : ∀ j, j < i → wAt g (.ofNat (p + 8 * j)) = wAt g (.ofNat (a + sf sKey + 8 * j)) := by
    rcases C with ⟨-, s⟩ | ⟨o, -⟩ | t
    · exact s
    · exact absurd o (by decide)
    · exact absurd t (by decide)
  have rv : ∀ {W u}, Keeps W g u → Spares W kPrev → Spares W kRecord → (w8 (at_ kPrev) (8 * i)).val u = g.load .b8 (.ofNat (p + 8 * i)) ∧ (w8 rec_ (sf sKey + 8 * i)).val u = g.load .b8 (.ofNat (a + (sf sKey + 8 * i))) :=
    fun K s1 s2 => ⟨ptr_val F0 K s1 (by decide) hp rp .b8 (by omega), ptr_val F0 K s2 (by decide) hr ra .b8 (by omega)⟩
  have s1 : Spares [(kLess, 8)] kPrev := by decide
  have s2 : Spares [(kLess, 8)] kRecord := by decide
  rcases unless_ok h with ⟨t, rfl⟩ | ⟨t, h⟩
  · obtain ⟨v, a1, a2⟩ := eq_held t
    rw [(rv K s1 s2).1] at a1; rw [(rv K s1 s2).2] at a2
    refine ⟨0, K, hx, .inl ⟨rfl, fun j hj => ?_⟩⟩
    by_cases e : j = i
    · subst e; rw [wAt_load F0 a1, Nat.add_assoc, wAt_load F0 a2]
    · exact same j (by omega)
  obtain ⟨v, w, a1, a2, -⟩ := eq_false t
  rw [(rv K s1 s2).1] at a1; rw [(rv K s1 s2).2] at a2
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  obtain ⟨z, ez, wz, k1⟩ := put_word (by decide) F h1
  cases ez
  have K1 := K.trans k1
  have F1 := K1.flat
  rcases unless_ok h2 with ⟨t, rfl⟩ | ⟨t, h⟩
  · exact ⟨2, K1, wz, .inr (.inr rfl)⟩
  · simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t
    obtain ⟨y1, b1, y2, b2, t⟩ := t
    have p1 : wd m1 kPrev = some (.ofNat p) := (K1.wd F0 (by decide) (by decide)).trans hp
    have p2 : wd m1 kRecord = some (.ofNat a) := (K1.wd F0 (by decide) (by decide)).trans hr
    have l1 : m1.load .b8 (.ofNat (p + 8 * i)) = some v := by rw [← ptr_val F1 (.refl (W := []) F1) (by decide) (p := kPrev) (by decide) p1 rp .b8 (by omega)]; exact (rv K1 s1 s2).1.trans a1
    have l2 : m1.load .b8 (.ofNat (a + (sf sKey + 8 * i))) = some w := by rw [← ptr_val F1 (.refl (W := []) F1) (by decide) (p := kRecord) (by decide) p2 ra .b8 (by omega)]; exact (rv K1 s1 s2).2.trans a2
    have e1 := be_val F1 p1 (by omega) l1 b1
    have e2 := be_val F1 p2 (by omega) l2 b2
    obtain ⟨z, ez, wz, k2⟩ := put_word (by decide) F1 h
    cases ez
    refine ⟨1, K1.trans k2, wz, .inr (.inl ⟨rfl, i, by omega, same, ?_⟩)⟩
    rw [wAt_load F0 a1, Nat.add_assoc, wAt_load F0 a2, ← e1, ← e2]
    simpa [evalJcc64, UInt64.lt_iff_toNat_lt] using t

/-- **The key at `kPrev` is below that of the record.** -/
theorem ascends_ok {p a : Nat} (F : Flat m) (hp : wd m kPrev = some (.ofNat p)) (hr : wd m kRecord = some (.ofNat a)) (rp : input ≤ p ∧ p < 2 ^ 41) (ra : input ≤ a ∧ a < 2 ^ 41)
    (h : ascends.eval S fs (n + 1) d m = .ok m') : Keeps [(kLess, 8)] m m' ∧ keyAt m p < keyAt m (a + sf sKey) := by
  rw [ascends_text] at h
  obtain ⟨m0, h0, h⟩ := Res.bind_ok h
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  obtain ⟨z, ez, w0, K0⟩ := put_word (by decide) F h0
  cases ez
  obtain ⟨m1, g1, h4⟩ := Res.bind_ok h4
  obtain ⟨m2, g2, h4⟩ := Res.bind_ok h4
  obtain ⟨m3, g3, g4⟩ := Res.bind_ok h4
  obtain ⟨x1, K1, w1, C1⟩ := compare_ok (by decide) K0.flat K0 F hp hr rp ra w0 (.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) g1
  obtain ⟨x2, K2, w2, C2⟩ := compare_ok (by decide) K1.flat K1 F hp hr rp ra w1 C1 g2
  obtain ⟨x3, K3, w3, C3⟩ := compare_ok (by decide) K2.flat K2 F hp hr rp ra w2 C2 g3
  obtain ⟨x4, K4, w4, C4⟩ := compare_ok (by decide) K3.flat K3 F hp hr rp ra w3 C3 g4
  obtain ⟨t, rfl⟩ := must_ok h
  obtain ⟨y, a1, a2⟩ := eq_held t
  rw [at_val, w4] at a1; cases a1; cases a2
  refine ⟨K4, ?_⟩
  rcases C4 with ⟨z, -⟩ | ⟨-, j, hj, same, lt⟩ | t
  · exact absurd z (by decide)
  · have b := fun v => (turned v).toNat_lt
    unfold keyAt
    have b1 := b (wAt m (.ofNat (p + 8))); have b2 := b (wAt m (.ofNat (p + 16))); have b3 := b (wAt m (.ofNat (p + 24)))
    have e0 : 0 < j → wAt m (.ofNat p) = wAt m (.ofNat (a + sf sKey)) := fun h => same 0 h
    have e1 : 1 < j → wAt m (.ofNat (p + 8)) = wAt m (.ofNat (a + sf sKey + 8)) := fun h => same 1 h
    have e2 : 2 < j → wAt m (.ofNat (p + 16)) = wAt m (.ofNat (a + sf sKey + 16)) := fun h => same 2 h
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · have lt : (turned (wAt m (.ofNat p))).toNat < (turned (wAt m (.ofNat (a + sf sKey)))).toNat := lt
      omega
    · have lt : (turned (wAt m (.ofNat (p + 8)))).toNat < (turned (wAt m (.ofNat (a + sf sKey + 8)))).toNat := lt
      rw [e0 (by decide)]; omega
    · have lt : (turned (wAt m (.ofNat (p + 16)))).toNat < (turned (wAt m (.ofNat (a + sf sKey + 16)))).toNat := lt
      rw [e0 (by decide), e1 (by decide)]; omega
    · have lt : (turned (wAt m (.ofNat (p + 24)))).toNat < (turned (wAt m (.ofNat (a + sf sKey + 24)))).toNat := lt
      rw [e0 (by decide), e1 (by decide), e2 (by decide)]; omega
  · exact absurd t (by decide)

/-! ## Whose the account is -/

/-- Checks one after another change no memory, and each held. -/
theorem musts_ok : ∀ {ts : List (Nat × Test)} {m m' : GuestMem}, Runs S fs (ts.map fun x => must x.1 x.2) m m' → m' = m ∧ ∀ x ∈ ts, x.2.val m = some true
  | [], _, _, h => by cases h; exact ⟨rfl, fun _ h => by cases h⟩
  | t :: ts, m, m', h => by
    obtain ⟨n, d, u, e, r⟩ := Runs.cons h
    obtain ⟨t', rfl⟩ := must_ok e
    obtain ⟨rfl, all⟩ := musts_ok r
    exact ⟨rfl, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ t') (all x)⟩

/-- **The account at `a` is that of a staker** of the vault at `v`, of the program whose address is at `p`: the program's, of that shape and tag, at the address that is derived from the key in it. -/
structure IsStaker (S : Runtime) (g : GuestMem) (v p a : Nat) : Prop where
  own : ∀ j, j < 4 → ∃ x, wd g (a + (aOwner + 8 * j)) = some x ∧ wd g (p + 8 * j) = some x
  len : wd g (a + aLen) = some (.ofNat stakerLen)
  tag : wd g (a + sf 0) = some stakerTag
  place : Derived S (dgOf g (.ofNat p)) [tagB "SSQSTAKE", dgB (dgOf g (.ofNat (v + aKey))), dgB (dgOf g (.ofNat (a + sf sKey)))] (dgOf g (.ofNat (a + aKey)))

/-- What `stakerF` writes: the seeds, their name, the address. -/
def stakerOuts : List (Nat × Nat) := [(slices, 192), (names, 8), (pdaAt, 32), (bumpAt, 1)]

/-- **An account that goes through `stakerF` is one of the vault's stakers.** -/
theorem staker_ok {v p a : Nat} (T : Tidy S) (F : Flat m) (ha : wd m kAcc = some (.ofNat a)) (hv : wd m kVault = some (.ofNat v)) (hp : wd m idAt = some (.ofNat p)) (ra : input ≤ a ∧ a < 2 ^ 41)
    (rv : input ≤ v ∧ v < 2 ^ 41) (rp : input ≤ p ∧ p < 2 ^ 41) (h : stakerF.eval S fs (n + 1) d m = .ok m') : IsStaker S m v p a ∧ Keeps stakerOuts m m' := by
  have ak : aKey = 8 := rfl
  have sk : sf sKey = 96 := rfl
  have i0 : input = 17179869184 := rfl
  have top : ∀ {W : List (Nat × Nat)}, (∀ x ∈ W, x.1 + x.2 ≤ input) → ∀ {q : Nat}, input ≤ q → Off W q 32 := fun h _ hq x hx => by have := h x hx; omega
  have ra0 : ∀ {w : MemWidth} {o : Nat}, o < 32768 → (E.ld w (at_ kAcc) o).val m = m.load w (.ofNat (a + o)) := fun ho => ptr_val F (.refl (W := []) F) (by decide) (by decide) ha ra _ ho
  have rp0 : ∀ {w : MemWidth} {o : Nat}, o < 32768 → (E.ld w pid o).val m = m.load w (.ofNat (p + o)) := fun ho => ptr_val F (.refl (W := []) F) (by decide) (by decide) hp rp _ ho
  obtain ⟨m1, h1, q1⟩ := Res.bind_ok h
  obtain ⟨m2, h2, q2⟩ := Res.bind_ok q1
  obtain ⟨m5, h3, h6⟩ := Res.bind_ok q2
  obtain ⟨e1, own⟩ := same_words h1
  rw [e1] at h2
  obtain ⟨u1, s1, r1⟩ := Res.bind_ok h2
  obtain ⟨t1, e⟩ := must_ok s1; rw [e] at r1
  obtain ⟨u2, s2, s3⟩ := Res.bind_ok r1
  obtain ⟨t2, e⟩ := must_ok s2; rw [e] at s3
  obtain ⟨-, e2⟩ := must_ok s3
  rw [e2] at h3
  obtain ⟨x1, a1, b1⟩ := eq_held t1
  obtain ⟨x2, a2, b2⟩ := eq_held t2
  cases b1; cases b2
  have a1 := (ra0 (w := .b8) (o := aLen) (by decide)).symm.trans a1
  have a2 := (ra0 (w := .b8) (o := sf 0) (by decide)).symm.trans a2
  -- The address of the key that it has.
  obtain ⟨m3, h3, h4⟩ := Res.bind_ok h3
  obtain ⟨nv, hn, wn, k3⟩ := put_word (by decide) F h3
  cases hn
  have F3 := k3.flat
  have at3 : ∀ {q : Nat} {x : UInt64}, q < 2 ^ 40 → (q + 8 ≤ names ∨ names + 8 ≤ q) → wd m q = some x → wd m3 q = some x := fun hq o e =>
    (k3.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; exact o)).trans e
  obtain ⟨m4, h4, h5⟩ := Res.bind_ok h4
  obtain ⟨k4, sl, -⟩ := slices_ok [(lit (nameAt 0), 8), (vlt + lit aKey, 32), (at_ kAcc + lit (sf sKey), 32)] 0 [(.ofNat (nameAt 0), 8), (.ofNat (v + aKey), 32), (.ofNat (a + sf sKey), 32)] rfl (by decide)
    (g0 := m3) (fun j x y hx hy u K => by
      have pt : ∀ {q b o : Nat}, q < 2 ^ 40 → Spares [(slices, 192)] q → wd m3 q = some (.ofNat b) → (at_ q + lit o).val u = some (.ofNat (b + o)) := fun {q b o} hq sp e => by
        have := val2 (op := .add) (b := lit o) ((at_val u q).trans ((K.wd F3 (by omega) fun x hx => by have := (sp x hx).2; omega).trans e)) rfl
        rw [← ofNat_add]; exact this
      match j, hx, hy with
      | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | 1, hx, hy => cases hx; cases hy; exact ⟨pt (by decide) (by decide) (at3 (by decide) (by decide) hv), rfl⟩
      | 2, hx, hy => cases hx; cases hy; exact ⟨pt (by decide) (by decide) (at3 (by decide) (by decide) ha), rfl⟩
      | j + 3, hx, _ => simp at hx) m3 m4 (.refl F3) h4
  have F4 := k4.flat
  have h5 := Res.of_ok h5
  have pd : pid.val m4 = some (.ofNat p) := by
    show (at_ idAt).val m4 = _
    rw [at_val, k4.wd F3 (by decide) (by decide)]; exact at3 (by decide) (by decide) hp
  have args : vals m4 [lit slices, lit 3, pid, lit pdaAt, lit bumpAt] = some [.ofNat slices, .ofNat 3, .ofNat p, .ofNat pdaAt, .ofNat bumpAt] := by
    simp only [vals, pd, Option.bind_some, Option.map_some]; rfl
  change ((vals m4 [lit slices, lit 3, pid, lit pdaAt, lit bumpAt]).bind _) = _ at h5
  rw [args, Option.bind_some, Option.bind_eq_some_iff] at h5
  obtain ⟨⟨r, m4'⟩, hs, h5⟩ := h5
  dsimp only at h5
  split at h5
  · rename_i r0
    have em : m4' = m5 := by cases h5; rfl
    rw [em] at hs
    subst r0
    have k5 : Keeps [(pdaAt, 32), (bumpAt, 1)] m4 m5 := by
      have := T _ _ _ m4 _ m5 F4 (show outArgs sysFindPda = some [(3, 32), (4, 1)] from rfl) hs
      simpa [lit_toNat (show pdaAt < 2 ^ 64 by decide), lit_toNat (show bumpAt < 2 ^ 64 by decide)] using this
    obtain ⟨e6, key⟩ := same_words h6
    subst e6
    have K : Keeps stakerOuts m m' := by
      have a : Keeps stakerOuts m m3 := k3.mono (by decide)
      have b : Keeps stakerOuts m3 m4 := k4.mono (by decide)
      have c : Keeps stakerOuts m4 m' := k5.mono (by decide)
      exact (a.trans b).trans c
    have K4 : Keeps stakerOuts m m4 := (k3.mono (W' := stakerOuts) (by decide)).trans (k4.mono (by decide))
    have dg : ∀ {W u}, Keeps W m u → (∀ x ∈ W, x.1 + x.2 ≤ input) → ∀ {q : Nat}, input ≤ q → q < 2 ^ 42 → dgOf u (.ofNat q) = dgOf m (.ofNat q) := fun K h _ hq hl =>
      K.dg (by rw [lit_toNat (by omega)]; exact top h hq) (by rw [lit_toNat (by omega)]; omega)
    have named : wd m4 (nameAt 0) = some (word "SSQSTAKE") := (k4.wd F3 (by decide) (by decide)).trans wn
    have sl' : ∀ (j : Nat) (y : UInt64 × UInt64), [((.ofNat (nameAt 0) : UInt64), (8 : UInt64)), (.ofNat (v + aKey), 32), (.ofNat (a + sf sKey), 32)][j]? = some y →
        m4.load .b8 (.ofNat slices + .ofNat (16 * j)) = some y.1 ∧ m4.load .b8 (.ofNat slices + .ofNat (16 * j + 8)) = some y.2 := fun j y hy => by simpa using sl j y hy
    have w : ∀ {o : Nat} {x : UInt64}, m4.load .b8 (.ofNat slices + .ofNat o) = some x → wd m4 (slices + o) = some x := fun h => by rw [ofNat_add] at h; exact h
    have der := derived_at (S := S) F4 (name := "SSQSTAKE") (w (sl' 0 _ rfl).1) (w (sl' 0 _ rfl).2) (w (sl' 1 _ rfl).1) (w (sl' 1 _ rfl).2) (w (sl' 2 _ rfl).1) (w (sl' 2 _ rfl).2) named hs
    rw [show (32 : UInt64).toNat = 32 from rfl, bytes_dg, dg K4 (by decide) rp.1 (by omega), dg K4 (by decide) (q := v + aKey) (by omega) (by omega), dg K4 (by decide) (q := a + sf sKey) (by omega) (by omega)] at der
    have same : dgOf m' (.ofNat pdaAt) = dgOf m (.ofNat (a + aKey)) := by
      rw [← dg K (by decide) (q := a + aKey) (by omega) (by omega)]
      have rd : ∀ i, i < 4 → ∃ x, m'.load .b8 (.ofNat (a + aKey) + .ofNat (8 * i)) = some x ∧ m'.load .b8 (.ofNat pdaAt + .ofNat (8 * i)) = some x := fun i hi => by
        obtain ⟨x, h1, h2⟩ := key i hi
        have acc : wd m' kAcc = some (.ofNat a) := (K.wd F (by decide) (by decide)).trans ha
        refine ⟨x, ?_, ?_⟩
        · rw [ofNat_add, Nat.add_assoc, ← ptr_val K.flat (.refl (W := []) K.flat) (by decide) (p := kAcc) (by decide) acc ra .b8 (by omega)]; exact h1
        · have h2 : (some (UInt64.ofNat pdaAt)).bind (fun b => m'.load .b8 (b + off (.ofNat (0 + 8 * i)))) = some x := h2
          rw [Option.bind_some, off_nat (by omega), Nat.zero_add] at h2; exact h2
      unfold dgOf
      exact Life.dg4_congr fun i hi => by obtain ⟨x, h1, h2⟩ := rd i hi; rw [wAt_load K.flat h1, wAt_load K.flat h2]
    rw [same] at der
    exact ⟨⟨fun j hj => by
      obtain ⟨x, h1, h2⟩ := own j hj
      exact ⟨x, (ra0 (w := .b8) (by have : aOwner = 40 := rfl; omega)).symm.trans h1, by have := (rp0 (w := .b8) (o := 0 + 8 * j) (by omega)).symm.trans h2; rwa [Nat.zero_add] at this⟩, a1, a2, der⟩, K⟩
  · cases h5

end
end SolanaLift.Vault.Stakers
