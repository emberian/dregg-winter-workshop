-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# Accounts, balances and flows of the step book, against the kernel's

The book's blocks of an account are `enc` of the kernel's account; `PortAdd` is the kernel's `adjust`; `FlowIs` says the
three words an execution carries are the net of everything it moved.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Bushel (DeltaVec AssetDelta)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

theorem lim_eq : lim = 4611686018427387904 := rfl

theorem lim_word {n : Nat} (h : n < lim) : (w64 n).toNat = n := w64_toNat (by rw [lim_eq] at h; omega)

theorem w64_of (x : Word) : w64 x.toNat = x := by simp [w64]

theorem w64_inj {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : w64 m = w64 n) : m = n := by
  rw [← w64_toNat hm, ← w64_toNat hn, h]

theorem succ_word {x : Word} (h : x + 1#64 ≠ 0#64) : (x + 1#64).toNat = x.toNat + 1 := by
  have : x.toNat + 1 ≠ 2 ^ 64 := fun e => h (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, e]))
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The first nonce of the next generation, where there is one. -/
theorem nextFirst_toNat {x : Word} (h : nextFirst x ≠ 0#64) : (nextFirst x).toNat = firstOfNext x.toNat := by
  have hx := x.isLt
  have e : (nextFirst x).toNat = (x.toNat / 1024 + 1) * 1024 % 2 ^ 64 := by
    rw [nextFirst, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have ne : (nextFirst x).toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq (by rw [z]; rfl))
  rw [e] at ne ⊢
  unfold firstOfNext generation
  omega

theorem nar_inj {x y : Digest} (hx : Narrow x) (hy : Narrow y) (h : nar x = nar y) : x = y := by rw [hx, hy, h]

theorem portW_nat (n : Nat) : BitVec.ofInt 64 (n : Int) = w64 n := ofInt_nat n

theorem portW_inj {p q : Balances} (hp : GoodPort p) (hq : GoodPort q) (h : portW p = portW q) : p = q := by
  cases hp <;> cases hq <;> simp only [portW, Dg.zero, Dg.mk.injEq, portW_nat] at h
  case none.none => rfl
  case one.one n hn m hm => rw [← lim_word hn, h.2.1, lim_word hm]
  case two.two n a m hn ha hm n' a' m' hn' ha' hm' =>
    obtain ⟨_, h1, rfl, h2⟩ := h
    rw [← lim_word hn, h1, lim_word hn', ← lim_word hm, h2, lim_word hm']
  all_goals (exact absurd h.1 (by decide))

theorem enc_inj {k : Key} {a b : Account} (ha : GoodAcc a) (hb : GoodAcc b) (h : enc k a = enc k b) : a = b := by
  cases ha <;> cases hb <;>
    simp only [enc, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
  case svm.svm l x hl hx l' x' hl' hx' =>
    obtain ⟨e, e'⟩ := h
    rw [nar_inj hx hx' e, ← lim_word hl, e', lim_word hl']
  case token.token l a n x hl ha hn hx l' a' n' x' hl' ha' hn' hx' =>
    obtain ⟨e, e', rfl, e''⟩ := h
    rw [nar_inj hx hx' e, ← lim_word hl, e', lim_word hl', ← lim_word hn, e'', lim_word hn']
  case mint.mint l a n x hl ha hn hx l' a' n' x' hl' ha' hn' hx' =>
    obtain ⟨e, e', rfl, e''⟩ := h
    rw [nar_inj hx hx' e, ← lim_word hl, e', lim_word hl', ← lim_word hn, e'', lim_word hn']
  case vk.vk v hv w hw =>
    have e₁ := h.1
    have e₂ := h.2.1.1
    have e₃ := h.2.1.2
    have e₄ := h.2.2.1
    have e₅ := h.2.2.2.1
    have e₆ := h.2.2.2.2
    clear h
    obtain ⟨vk, fl, cm, pt, n⟩ := v
    obtain ⟨vk', fl', cm', pt', n'⟩ := w
    have h1 := nar_inj hv.vk hw.vk e₁
    have h2 := w64_inj hv.nonce hw.nonce e₃
    have h3 := nar_inj hv.commitment hw.commitment e₅
    have h4 := portW_inj hv.port hw.port e₆
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    have h5 : fl = fl' := by
      cases fl <;> cases fl'
      · rfl
      · exact absurd e₂ (by simp [tagPlain, tagFloor])
      · exact absurd e₂ (by simp [tagPlain, tagFloor])
      · rename_i f f'
        exact congrArg some (nar_inj (hv.floor f rfl) (hw.floor f' rfl) e₄)
    rw [h5]
  case svm.vk v hv => exact absurd h.2.1.1 (by split <;> decide)
  case token.vk v hv => exact absurd h.2.1.1 (by split <;> decide)
  case mint.vk v hv => exact absurd h.2.1.1 (by split <;> decide)
  case vk.svm v hv => exact absurd h.2.1.1 (by split <;> decide)
  case vk.token v hv => exact absurd h.2.1.1 (by split <;> decide)
  case vk.mint v hv => exact absurd h.2.1.1 (by split <;> decide)
  all_goals (exact absurd h.2.1 (by decide))

/-- The blocks of a key's account say what the account is. -/
structure VkBlocks (v : VkAccount) (vk m fl cm pt : Dg) : Prop where
  vk : v.vk = wide vk
  commitment : v.commitment = wide cm
  nonce : v.nonce = m.b.toNat
  zero : m.c = 0#64 ∧ m.d = 0#64
  port : portW v.port = pt
  floor : m.a = tagFloor → v.floor = some (wide fl)
  plain : m.a ≠ tagFloor → v.floor = none

theorem vk_of_enc {k vk m fl cm pt : Dg} {a : Account} (ha : GoodAcc a) (h : enc (wide k) a = [k, vk, m, fl, cm, pt])
    (tag : m.a = tagPlain ∨ m.a = tagFloor) : ∃ v, a = .vk v ∧ GoodVk v ∧ VkBlocks v vk m fl cm pt := by
  cases ha with
  | svm l x =>
    simp only [enc, List.cons.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    rcases tag with t | t <;> exact absurd t (by simp [tagPlain, tagFloor])
  | token l a n x =>
    simp only [enc, List.cons.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    rcases tag with t | t <;> exact absurd t (by simp [tagPlain, tagFloor])
  | mint l a n x =>
    simp only [enc, List.cons.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    rcases tag with t | t <;> exact absurd t (by simp [tagPlain, tagFloor])
  | vk v hv =>
    simp only [enc, List.cons.injEq, and_true] at h
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨v, rfl, hv, hv.vk, hv.commitment, (w64_toNat hv.nonce).symm, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro t
      cases e : v.floor with
      | none => rw [e] at t; exact absurd t (by simp [tagPlain, tagFloor])
      | some f => exact congrArg some (hv.floor f e)
    · intro t
      cases e : v.floor with
      | none => rfl
      | some f => rw [e] at t; exact absurd rfl t

/-- The blocks of the account after a leg or an upgrade: the nonce is `n`, which `w` has. -/
theorem enc_vk {k vk m fl cm pt vk' cm' : Dg} {v : VkAccount} {p : Balances} {w : Word} {n : Nat} (b : VkBlocks v vk m fl cm pt)
    (h : enc (wide k) (.vk v) = [k, vk, m, fl, cm, pt]) (is : w.toNat = n) :
    enc (wide k) (.vk { v with vk := wide vk', commitment := wide cm', port := p, nonce := n }) =
      [k, vk', ⟨m.a, w, m.c, m.d⟩, fl, cm', portW p] := by
  simp only [enc, List.cons.injEq, and_true] at h
  obtain ⟨_, _, hm, hf, _, _⟩ := h
  simp only [enc, nar_wide]
  rw [← is, w64_of, hf]
  subst hm
  rfl

/-! ## Balances -/

/-- A leg's movements: lamports, and one other asset when `a` is one. -/
def deltasOf (d0 a d1 : Word) : DeltaVec := ⟨native, d0⟩ :: if a = 0#64 then [] else [⟨a, d1⟩]

theorem solvent_of_good {p : Balances} (h : GoodPort p) : solvent p = true := by
  cases h <;> simp [solvent]

theorem port_adjust {p : Balances} {d0 a d1 : Word} {q : Dg} (hp : GoodPort p) (h : PortAdd (portW p) d0 a d1 q) :
    GoodPort (adjust p (ofDeltas (deltasOf d0 a d1))) ∧ portW (adjust p (ofDeltas (deltasOf d0 a d1))) = q := by
  obtain ⟨s0, eb, lb, rest⟩ := h
  obtain ⟨qa, qb, qc, qd⟩ := q
  simp only at eb lb rest
  have key : ∀ (n : Nat), n < lim → ∀ {d r : Word}, Small d → r = BitVec.ofInt 64 (n : Int) + d → r.toNat < lim →
      (n : Int) + d.toInt = (r.toNat : Int) := by
    intro n hn d r sd er lr
    rw [portW_nat] at er
    have := amount_add (x := w64 n) (y := d) (by rw [lim_word hn]; exact hn) sd (er ▸ lr)
    rw [lim_word hn] at this
    rw [er]; exact this.symm
  have key0 : ∀ {d r : Word}, Small d → r = 0#64 + d → r.toNat < lim → d.toInt = (r.toNat : Int) := by
    intro d r _ er lr
    rw [BitVec.zero_add] at er; subst er; exact toInt_of_lt lr
  by_cases ha : a = 0#64
  · subst ha
    have r := rest.resolve_right fun r => r.1 rfl
    obtain ⟨_, rfl, rfl, rfl⟩ := r
    simp only [deltasOf, ite_true]
    cases hp with
    | none =>
      have e := key0 s0 eb lb
      simp only [ofDeltas, List.map_cons, List.map_nil, adjust, List.foldl_cons, List.foldl_nil, bump, e]
      exact ⟨.one _ lb, by simp [portW, Dg.zero]⟩
    | one n hn =>
      have e := key n hn s0 eb lb
      simp only [ofDeltas, List.map_cons, List.map_nil, adjust, List.foldl_cons, List.foldl_nil, bump, ite_true, e]
      exact ⟨.one _ lb, by simp [portW]⟩
    | two n b m hn hb hm =>
      have e := key n hn s0 eb lb
      simp only [ofDeltas, List.map_cons, List.map_nil, adjust, List.foldl_cons, List.foldl_nil, bump, ite_true, e]
      exact ⟨.two _ b m lb hb hm, by simp [portW]⟩
  · have r := rest.resolve_left fun r => ha r.1
    obtain ⟨_, hc, s1, rfl, rfl, ed, ld⟩ := r
    have na : ¬ native = qc := fun e => ha e.symm
    simp only [deltasOf, ite_eq_right ha]
    cases hp with
    | none =>
      have e := key0 s0 eb lb
      have e' := key0 s1 ed ld
      simp only [ofDeltas, List.map_cons, List.map_nil, adjust, List.foldl_cons, List.foldl_nil, bump, ite_eq_right na, e, e']
      exact ⟨.two _ _ _ lb ha ld, by simp [portW]⟩
    | one n hn =>
      have e := key n hn s0 eb lb
      have e' := key0 s1 ed ld
      simp only [ofDeltas, List.map_cons, List.map_nil, adjust, List.foldl_cons, List.foldl_nil, bump, ite_true, ite_eq_right na, e, e']
      exact ⟨.two _ _ _ lb ha ld, by simp [portW]⟩
    | two n b m hn hb hm =>
      have hc : b = qc := hc.resolve_left fun t => t rfl
      subst hc
      have e := key n hn s0 eb lb
      have e' := key m hm s1 ed ld
      simp only [ofDeltas, List.map_cons, List.map_nil, adjust, List.foldl_cons, List.foldl_nil, bump, ite_true, ite_eq_right na, e, e']
      exact ⟨.two _ _ _ lb ha ld, by simp [portW]⟩

/-! ## Flows -/

/-- The words `fn`, `fa`, `fv` are the net of `x`. -/
structure FlowIs (fn fa fv : Word) (x : Balances) : Prop where
  small : Small fn
  small' : Small fv
  none : fa = 0#64 → fv = 0#64
  net : ∀ a, net x a = if a = native then fn.toInt else if a = fa then fv.toInt else 0

theorem FlowIs.congr {fn fa fv : Word} {x y : Balances} (h : FlowIs fn fa fv x) (e : ∀ a, SolanaSquared.net y a = SolanaSquared.net x a) :
    FlowIs fn fa fv y := ⟨h.small, h.small', h.none, fun a => (e a).trans (h.net a)⟩

theorem flow_start : FlowIs 0#64 0#64 0#64 [] :=
  ⟨by rw [small_iff]; decide, by rw [small_iff]; decide, fun _ => rfl, fun a => by simp [SolanaSquared.net]⟩

theorem FlowIs.lamports {fn fa fv d : Word} {x : Balances} (h : FlowIs fn fa fv x) (hd : Small d) (hs : Small (fn + d)) :
    FlowIs (fn + d) fa fv (x ++ [(native, d.toInt)]) := by
  refine ⟨hs, h.small', h.none, fun a => ?_⟩
  rw [net_append, h.net a, small_add h.small hd]
  simp only [SolanaSquared.net]
  by_cases e : a = native
  · subst e; simp
  · simp [e, Ne.symm e]

theorem FlowIs.add {fn fa fv a v fa' fv' : Word} {x : Balances} (h : FlowIs fn fa fv x) (hf : FlowAdd fa fv a v fa' fv') :
    FlowIs fn fa' fv' (x ++ if a = 0#64 then [] else [(a, v.toInt)]) := by
  rcases hf with ⟨z, rfl, rfl⟩ | ⟨ha, hc, sv, sf, rfl, rfl⟩
  · refine h.congr fun b => ?_
    by_cases e : a = 0#64
    · simp [e]
    · have hv := z.resolve_left e
      subst hv
      rw [ite_eq_right e, net_append]; simp [SolanaSquared.net]
  · rw [ite_eq_right ha]
    refine ⟨h.small, sf, fun e => absurd e ha, fun b => ?_⟩
    rw [net_append, h.net b, small_add h.small' sv]
    simp only [SolanaSquared.net]
    by_cases e : b = native
    · subst e
      have : ¬ fa' = native := ha
      simp [this]
    · rw [ite_eq_right e, ite_eq_right e]
      by_cases q : b = fa'
      · subst q
        rcases hc with rfl | rfl
        · rw [h.none rfl]; simp [show ¬ b = 0#64 from ha]
        · simp
      · rw [ite_eq_right q, ite_eq_right (Ne.symm q)]
        rcases hc with rfl | rfl
        · rw [ite_eq_right (show ¬ b = 0#64 from e)]; rfl
        · rw [ite_eq_right q]; rfl

/-- Nothing left in either word: everything adds up. -/
theorem FlowIs.balanced {fn fa fv fee : Word} {x : Balances} (h : FlowIs fn fa fv x) (hf : fee.toNat < lim)
    (z : fn + fee = 0#64) (z' : fv = 0#64) : balanced (x ++ [(native, (fee.toNat : Int))]) = true := by
  have e : fn.toInt + (fee.toNat : Int) = 0 := by
    rw [← toInt_of_lt hf, ← small_add h.small (small_of_lt hf), z]; rfl
  refine List.all_eq_true.2 fun b _ => ?_
  rw [net_append, h.net b.1, z']
  simp only [SolanaSquared.net, beq_iff_eq]
  by_cases q : b.1 = native
  · rw [q]; simp only [ite_true]; omega
  · simp [q, Ne.symm q]

/-! ## Records of Solana accounts -/

/-- The account whose blocks are `x` and `m`. -/
def solAcc (x m : Dg) : Account :=
  if m.a = 1#64 then .svm m.b.toNat none (wide x)
  else if m.a = 2#64 then .svm m.b.toNat (some (m.c, m.d.toNat)) (wide x) else .mint m.b.toNat m.c m.d.toNat (wide x)

theorem solAcc_enc {k x m : Dg} (h : WriteOk m) : GoodAcc (solAcc x m) ∧ enc (wide k) (solAcc x m) = solRec k x m := by
  obtain ⟨a, b, c, d⟩ := m
  obtain ⟨hb, hd, h⟩ := h
  simp only at hb hd h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl | rfl, hc⟩
  · exact ⟨.svm _ _ hb (narrow_wide x), by simp [solAcc, enc, solRec, nar_wide, w64_of]⟩
  · exact ⟨.token _ _ _ _ hb hc hd (narrow_wide x), by simp [solAcc, enc, solRec, nar_wide, w64_of]⟩
  · exact ⟨.mint _ _ _ _ hb hc hd (narrow_wide x), by simp [solAcc, enc, solRec, nar_wide, w64_of]⟩

theorem neg_word {n : Word} (h : n.toNat < lim) : Small (0#64 - n) ∧ (0#64 - n).toInt = -(n.toNat : Int) := by
  have := lt_lim h
  refine ⟨?_, ?_⟩
  · rw [small_iff, BitVec.toNat_sub]; simp only [BitVec.toNat_zero]; omega
  · rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]; simp only [BitVec.toNat_zero]; split <;> omega

/-- What a record's two amounts say of its holdings. -/
structure Holds (b : Balances) (m : Dg) : Prop where
  lamports : m.b.toNat < lim
  small : Small (tokenOf m)
  small' : Small (0#64 - tokenOf m)
  neg : (0#64 - tokenOf m).toInt = -(tokenOf m).toInt
  net : ∀ a, net b a = (if a = native then (m.b.toNat : Int) else 0) + if m.c = 0#64 then 0 else if a = m.c then (tokenOf m).toInt else 0

theorem holds_zero : Holds [] Dg.zero := by
  refine ⟨by decide, by rw [small_iff]; decide, by rw [small_iff]; decide, by decide, fun a => ?_⟩
  simp [SolanaSquared.net, Dg.zero]

theorem holds_sol {k x m : Dg} {a : Account} (ha : GoodAcc a) (h : enc (wide k) a = solRec k x m)
    (kind : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) : Holds a.holds m ∧ isVk (some a) = false := by
  cases ha with
  | svm l x hl hx =>
    simp only [enc, solRec, List.cons.injEq, and_true] at h
    obtain ⟨_, _, rfl⟩ := h
    refine ⟨⟨by simp only [lim_word hl]; exact hl, ?_, ?_, ?_, fun b => ?_⟩, rfl⟩
    · exact holds_zero.small
    · exact holds_zero.small'
    · exact holds_zero.neg
    · simp only [Account.holds, SolanaSquared.net, lim_word hl, ite_true]
      by_cases e : b = native
      · simp [e]
      · simp [e, Ne.symm e]
  | token l c n x hl hc hn hx =>
    simp only [enc, solRec, List.cons.injEq, and_true] at h
    obtain ⟨_, _, rfl⟩ := h
    have t : tokenOf ⟨2#64, w64 l, c, w64 n⟩ = w64 n := rfl
    have hw : (w64 n).toNat < lim := by rw [lim_word hn]; exact hn
    refine ⟨⟨by simp only [lim_word hl]; exact hl, ?_, ?_, ?_, fun b => ?_⟩, rfl⟩
    · rw [t]; exact small_of_lt hw
    · rw [t]; exact (neg_word hw).1
    · rw [t, (neg_word hw).2, toInt_of_lt hw]
    · rw [t, toInt_of_lt hw, lim_word hn]
      simp only [Account.holds, SolanaSquared.net, lim_word hl, ite_eq_right (show ¬ c = 0#64 from hc)]
      simp only [eq_comm (a := native) (b := b), eq_comm (a := c) (b := b), Int.add_zero]
  | mint l c n x hl hc hn hx =>
    simp only [enc, solRec, List.cons.injEq, and_true] at h
    obtain ⟨_, _, rfl⟩ := h
    have t : tokenOf ⟨3#64, w64 l, c, w64 n⟩ = 0#64 - w64 n := rfl
    have hw : (w64 n).toNat < lim := by rw [lim_word hn]; exact hn
    have tt : 0#64 - (0#64 - w64 n) = w64 n := by simp
    refine ⟨⟨by simp only [lim_word hl]; exact hl, ?_, ?_, ?_, fun b => ?_⟩, rfl⟩
    · rw [t]; exact (neg_word hw).1
    · rw [t, tt]; exact small_of_lt hw
    · rw [t, tt, (neg_word hw).2, toInt_of_lt hw]; omega
    · rw [t, (neg_word hw).2, lim_word hn]
      simp only [Account.holds, SolanaSquared.net, lim_word hl, ite_eq_right (show ¬ c = 0#64 from hc)]
      simp only [eq_comm (a := native) (b := b), eq_comm (a := c) (b := b), Int.add_zero]
  | vk v hv =>
    simp only [enc, solRec, List.cons.injEq, and_true] at h
    obtain ⟨_, _, rfl, _⟩ := h
    simp only at kind
    split at kind <;> exact absurd kind (by decide)

#assert_std_axioms enc_inj vk_of_enc enc_vk port_adjust FlowIs.add FlowIs.balanced solAcc_enc holds_sol

end PanZk.Zkvm.SolanaSquared.Book
