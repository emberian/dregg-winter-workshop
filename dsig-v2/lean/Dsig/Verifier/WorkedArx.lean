-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WorkedForms
import Dsig.Verifier.HidEnd
import Dsig.Tooth

/-! # The hash prover's clauses are met by an evaluation

As `Dsig.Verifier.WorkedWiring` for the wiring: some operations meet every clause of
`ArxCEnd.OpsSound` and `HidEnd.ArxSound`, at an evaluation that did not fail. -/

namespace Dsig.Verifier.WorkedArx

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Piop.Twist (eqTab sumTo sumTo_congr)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena Dsig.Verifier.WorkedForms
open Dsig.Verifier.WiringCEnd (PH)
open Dsig.Verifier.ArxCEnd (PT Pair PairT)

set_option autoImplicit false

/-- The statement's environment; its messages are `D.Ph`, every node and pinned point is `0` and every
skip point `1`. -/
def env (D : Data) : ArxCSound.Env GF2 := ⟨fun _ => zero, fun _ => one, fun _ => zero, D.w, fun _ _ => [], D.ch⟩

/-! ## A scratch list as one number

This receiver's list has two thousand entries. The kernel reads entry `i` of a number by one shift, where a
list is walked; so the evaluation is given by the number that packs its list. -/

/-- Entry `i` of the list of `n` words that `N` packs, zero past it. -/
def ent (n N i : Nat) : UInt64 := if i < n then UInt64.ofNat ((N >>> (64 * i)) % 2 ^ 64) else 0

/-- That list. -/
def unpack (n N : Nat) : List UInt64 := (List.range n).map (ent n N)

theorem unpack_getD (n N i : Nat) : (unpack n N).getD i 0 = ent n N i := by
  unfold unpack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < n
  · simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp [ent, h]

/-- An evaluation whose scratch list is packed. -/
structure Packed where
  base : Data
  n : Nat
  N : Nat
  qs : List UInt64

/-- The evaluation as `WorkedForms` has it. -/
def Packed.data (D : Packed) : Data := { D.base with scr := unpack D.n D.N, qs := D.qs }

/-- Entry `i` of its scratch list. -/
def Packed.at_ (D : Packed) (i : Nat) : UInt64 := ent D.n D.N i

theorem at_eq (D : Packed) (i : Nat) : D.data.scr.getD i 0 = D.at_ i := unpack_getD _ _ _

/-- The entries `b .. b + n` of a list, as public values. -/
def entries (f : Nat → UInt64) (b n : Nat) : List GF2 := (List.range n).map fun u => cst (f (b + u))

/-- The handle of `Σ_{i < n} x_i y_i`, the products those of the evaluation. -/
def dotW (l : List (UInt64 × UInt64 × UInt64)) (s : Nat → UInt64) (x y : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => addW (dotW l s x y n) (mulW l (s (x + n)) (s (y + n)))

/-- The handle of the sum of the entries at the set bits of `m`. -/
def msumW (s : Nat → UInt64) (x m : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => addW (msumW s x m n) (if m.testBit n then s (x + n) else 0)

/-- The operations of the evaluation `D`. -/
@[reducible] def ops (D : Packed) : ArxC.Ops UInt64 UInt64 where
  mul := mulW D.base.prods
  add := addW
  zero := pubW zero
  one := pubW one
  sub := addW
  inv h := h
  node _ := pubW zero
  skipPt _ := pubW one
  pinPt _ := pubW zero
  eqIdx _ b n i := pubW (eqTab (entries D.at_ b.toNat n.toNat) i.toNat)
  eqPush t _ n := t + UInt64.ofNat (2 ^ n.toNat)
  dot _ x y n := dotW D.base.prods D.at_ x.toNat y.toNat n.toNat
  vadd t _ _ _ n := t + n
  msum _ x m n := msumW D.at_ x.toNat m.toNat n.toNat
  word := D.base.w
  push t _ := t + 1
  get _ i := D.at_ i.toNat
  len t := t
  recv t _ k := t + k
  draw t := t + 1
  assertZero t _ := t

section ref

variable (D : Packed) (b : Nat → GF2)

/-- A handle of the checked run. -/
abbrev RH : Type := Chk (PH (D.data.arena.at b)) PH.g

/-- A token of the checked run. -/
abbrev RT : Type := Chk (PT (D.data.arena.at b)) PT.g

/-- The checked run's handles and tokens, indexed by what its products and checks read: that the arena
holds at the bank. -/
def RHb (_ : D.data.arena.Holds b) : Type := RH D b
def RTb (_ : D.data.arena.Holds b) : Type := RT D b

variable {D b}

theorem val_eq (x : RH D b) (h : x.ok = true) : (carry x.p.a).eval b = x.p.v := x.p.agree (x.g h)

variable (hb : D.data.arena.Holds b)

theorem zero_name (b : Nat → GF2) : (carry 0).eval b = zero := rfl

/-- Entry `t` of the final scratch list is `h`. -/
def entOk (D : Packed) (t : Nat) (h : UInt64) : Bool := decide (D.at_ t = h)

theorem ent_of {t : Nat} {h : UInt64} (hk : entOk D t h = true) : D.data.scr.getD t 0 = h :=
  (at_eq D t).trans (of_decide_eq_true hk)

/-- The `k` entries from `t` name the message `l`. -/
def rcvOk (D : Packed) (l : List (GF2 × Option Nat)) (t k : UInt64) : Bool :=
  (List.range k.toNat).all fun j => valOk l j (D.at_ (t.toNat + j))

theorem rcv_of {l : List (GF2 × Option Nat)} {t k : UInt64} (hk : rcvOk D l t k = true)
    (j : Nat) (hj : j < k.toNat) :
    (carry (D.data.scr.getD (t.toNat + j) 0)).eval b = (l.map (padv b)).getD j zero := by
  rw [at_eq]; exact val_of_ok (List.all_eq_true.1 hk j (List.mem_range.2 hj)) b

/-- An entry below the token, as the model reads it. -/
theorem entry_eq (t : RT D b) (h : t.p.g) {i : Nat} (hi : i < t.p.t.toNat) :
    (carry (D.at_ i)).eval b = t.p.σ.s.getD i zero := by
  obtain ⟨i1, -, i3⟩ := t.p.inv h
  rw [← at_eq]; exact i3 _ (i1 ▸ hi)

theorem entries_eq (t : RT D b) (h : t.p.g) {c n : Nat}
    (hc : ∀ u, u < n → c + u < t.p.t.toNat ∧ car (D.at_ (c + u)) = false) :
    entries D.at_ c n = ArxCSound.vec t.p.σ.s c n :=
  List.map_congr_left fun u hu => by
    have hu' := hc u (List.mem_range.1 hu)
    exact (eval_pubW b _ hu'.2).symm.trans (entry_eq t h hu'.1)

theorem msum_eq (t : RT D b) (h : t.p.g) (x m n : Nat) (hx : ∀ u, u < n → x + u < t.p.t.toNat) :
    (carry (msumW D.at_ x m n)).eval b =
      sumTo (fun u => if m.testBit u then t.p.σ.s.getD (x + u) zero else zero) n := by
  induction n with
  | zero => exact zero_name b
  | succ n ih =>
    show (carry (addW _ _)).eval b = add (sumTo _ n) _
    rw [eval_addW, ih fun u hu => hx u (by omega)]
    congr 1
    by_cases hm : m.testBit n = true
    · simp only [hm, ↓reduceIte]; exact entry_eq t h (hx n (by omega))
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact zero_name b

include hb in
theorem mulEq (x y : UInt64) (h : mulOk D.base.prods x y = true) :
    (carry (mulW D.base.prods x y)).eval b = mul ((carry x).eval b) ((carry y).eval b) := eval_mulW b _ hb.prods x y h

theorem mulOk_pub (x : UInt64) (v : GF2) : mulOk D.base.prods x (pubW v) = true := by
  unfold mulOk; rw [car_pubW]; simp

include hb in
theorem dot_eq (t : RT D b) (h : t.p.g) (x y n : Nat)
    (hx : ∀ u, u < n → (x + u < t.p.t.toNat ∧ y + u < t.p.t.toNat) ∧
      mulOk D.base.prods (D.at_ (x + u)) (D.at_ (y + u)) = true) :
    (carry (dotW D.base.prods D.at_ x y n)).eval b =
      sumTo (fun u => mul (t.p.σ.s.getD (x + u) zero) (t.p.σ.s.getD (y + u) zero)) n := by
  induction n with
  | zero => exact zero_name b
  | succ n ih =>
    have hn := hx n (by omega)
    show (carry (addW _ _)).eval b = add (sumTo _ n) _
    rw [eval_addW, ih fun u hu => hx u (by omega), mulEq hb _ _ hn.2, entry_eq t h hn.1.1, entry_eq t h hn.1.2]

/-- **The checked run's operations.** -/
noncomputable instance ref : ArxC.Ops (RHb D b hb) (RTb D b hb) where
  mul x y := ⟨ArxC.Ops.mul (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) x.p y.p,
    x.ok && y.ok && mulOk D.base.prods x.p.a y.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1.1, y.g h.1.2, mulEq hb _ _ h.2⟩⟩
  add x y := ⟨ArxC.Ops.add (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  zero := ⟨ArxC.Ops.zero (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)), true, fun _ => by
    show (carry (ArxC.Ops.zero (H := UInt64) (self := ops D))).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  one := ⟨ArxC.Ops.one (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)), true, fun _ => by
    show (carry (ArxC.Ops.one (H := UInt64) (self := ops D))).eval b = (one : GF2)
    exact eval_pubW' b _⟩
  sub x y := ⟨ArxC.Ops.sub (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  inv x := ⟨ArxC.Ops.inv (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) x.p, x.ok, fun h => ⟨x.g h, rfl⟩⟩
  node i := ⟨ArxC.Ops.node (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) i, true, fun _ => by
    show (carry ((ops D).node i)).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  skipPt i := ⟨ArxC.Ops.skipPt (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) i, true, fun _ => by
    show (carry ((ops D).skipPt i)).eval b = (one : GF2)
    exact eval_pubW' b _⟩
  pinPt i := ⟨ArxC.Ops.pinPt (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) i, true, fun _ => by
    show (carry ((ops D).pinPt i)).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  eqIdx t c n i := ⟨ArxC.Ops.eqIdx (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p c n i,
    t.ok && (List.range n.toNat).all fun u => decide (c.toNat + u < t.p.t.toNat) && !car (D.at_ (c.toNat + u)),
    fun h => by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true'] at h
      refine ⟨t.g h.1, ?_⟩
      show (carry (pubW (eqTab (entries D.at_ c.toNat n.toNat) i.toNat))).eval b = _
      rw [eval_pubW', entries_eq t (t.g h.1) h.2]⟩
  eqPush t c n := ⟨ArxC.Ops.eqPush (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p c n,
    t.ok && small t.p.t && decide (n.toNat < 62) && ((List.range n.toNat).all fun u =>
        decide (c.toNat + u < t.p.t.toNat) && !car (D.at_ (c.toNat + u))) &&
      (List.range (2 ^ n.toNat)).all fun u =>
        entOk D (t.p.t.toNat + u) (pubW (eqTab (entries D.at_ c.toNat n.toNat) u)), fun h => by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have hp : 2 ^ n.toNat < 2 ^ 62 := Nat.pow_lt_pow_right (by omega) h3
      have hn : (UInt64.ofNat (2 ^ n.toNat)).toNat = 2 ^ n.toNat :=
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
      refine ⟨t.g h1, (small_add h2 (decide_eq_true (by rw [hn]; exact hp))).trans (by rw [hn]), fun u hu => ?_⟩
      show (carry (D.data.scr.getD _ 0)).eval b = _
      rw [ent_of (h5 u hu), eval_pubW', entries_eq t (t.g h1) h4]⟩
  dot t x y n := ⟨ArxC.Ops.dot (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p x y n,
    t.ok && (List.range n.toNat).all fun u => decide (x.toNat + u < t.p.t.toNat) && decide (y.toNat + u < t.p.t.toNat) &&
      mulOk D.base.prods (D.at_ (x.toNat + u)) (D.at_ (y.toNat + u)), fun h => by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
      exact ⟨t.g h.1, dot_eq hb t (t.g h.1) x.toNat y.toNat n.toNat h.2⟩⟩
  vadd t x y z n := ⟨ArxC.Ops.vadd (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p x y z n,
    t.ok && small t.p.t && small n && (List.range n.toNat).all fun u =>
      decide (x.toNat + u < t.p.t.toNat) && decide (y.toNat + u < t.p.t.toNat) && decide (z.toNat + u < t.p.t.toNat) &&
        entOk D (t.p.t.toNat + u)
          (addW (addW (D.at_ (x.toNat + u)) (D.at_ (y.toNat + u))) (D.at_ (z.toNat + u))), fun h => by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
      refine ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, fun u hu => ?_⟩
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h.2 u hu
      show (carry (D.data.scr.getD _ 0)).eval b = _
      rw [ent_of e4, eval_addW, eval_addW, entry_eq t (t.g h.1.1.1) e1, entry_eq t (t.g h.1.1.1) e2,
        entry_eq t (t.g h.1.1.1) e3]⟩
  msum t x m n := ⟨ArxC.Ops.msum (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p x m n,
    t.ok && (List.range n.toNat).all fun u => decide (x.toNat + u < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
      exact ⟨t.g h.1, msum_eq t (t.g h.1) x.toNat m.toNat n.toNat h.2⟩⟩
  word := D.base.w
  push t x := ⟨ArxC.Ops.push (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p x.p,
    t.ok && x.ok && small t.p.t && entOk D t.p.t.toNat x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, x.g h.1.1.2, small_succ h.1.2, ent_of h.2⟩⟩
  get t i := ⟨ArxC.Ops.get (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p i,
    t.ok && decide (i.toNat < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, of_decide_eq_true h.2, (at_eq D _).symm⟩⟩
  len t := if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
  recv t tag k := ⟨ArxC.Ops.recv (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p tag k,
    t.ok && small t.p.t && small k && rcvOk D (D.base.Ph (D.base.ch.take t.p.σ.d) t.p.σ.n) t.p.t k, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, rcv_of h.2⟩⟩
  draw t := ⟨ArxC.Ops.draw (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p,
    t.ok && small t.p.t && entOk D t.p.t.toNat (pubW (D.base.ch.getD t.p.σ.d zero)), fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1, small_succ h.1.2, ?_⟩
      show (carry (D.data.scr.getD _ 0)).eval b = _
      rw [ent_of h.2]; exact eval_pubW' b _⟩
  assertZero t x := ⟨ArxC.Ops.assertZero (H := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) t.p x.p,
    t.ok && x.ok && zeroOk D.data x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1, x.g h.1.2, rfl, zero_of_ok h.2 hb⟩⟩

/-- **The checked run is the paired run beside its checks.** -/
theorem refHom : ArxCRecord.Hom (H₁ := RHb D b hb) (T₁ := RTb D b hb)
    (H₂ := Pair (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b)) (T₂ := PairT (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b))
    (fun x => Chk.p x) (fun t => Chk.p t) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  sub _ _ := rfl
  inv _ := rfl
  node _ := rfl
  skipPt _ := rfl
  pinPt _ := rfl
  eqIdx _ _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len t := by
    show UInt64.ofNat t.p.σ.s.length = if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
    by_cases h : t.ok = true
    · rw [ite_eq_left h, ← (t.p.inv (t.g h)).1, UInt64.ofNat_toNat]
    · rw [ite_eq_right h]
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  eqPush _ _ _ := rfl
  dot _ _ _ _ := rfl
  vadd _ _ _ _ _ := rfl
  msum _ _ _ _ := rfl

/-- The first token. -/
def rstart : RTb D b hb := ⟨ArxCEnd.start _, true, fun _ => trivial⟩

/-- **A checked run that ends in `ok = true`, at the scratch list's length, meets `OpsSound`.** -/
theorem sound
    (h : ((ArxC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).ok &&
      decide (D.n = (ArxC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).p.t.toNat)) = true) :
    ArxCEnd.OpsSound (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b) := by
  rw [Bool.and_eq_true] at h
  have e : (ArxC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).p =
      ArxCEnd.run (ops D) (axClear (env D.data) D.base.Ph b) (D.data.arena.at b) :=
    ArxCRecord.receive_hom (refHom hb) (rstart hb)
  refine ⟨fun _ => rfl, fun _ => ?_, fun _ => ?_⟩
  · rw [← e]; exact (ArxC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb)).g h.1
  · rw [← e]; exact (by simp [Packed.data, unpack, HArena.at, Data.arena] : _ = D.n).trans (of_decide_eq_true h.2)

end ref

/-! ## A statement on which the checked run ends in `ok = true` -/

/-- A recording: the scratch list packed, its length, the challenges drawn and the carried values
checked. -/
structure PRec where
  n : Nat
  N : Nat
  d : Nat
  qs : List UInt64

/-- One entry more. -/
def PRec.add1 (t : PRec) (h : UInt64) : PRec := { t with n := t.n + 1, N := t.N + h.toNat <<< (64 * t.n) }

/-- The entries `f 0 .. f (k - 1)`, one after another. -/
def PRec.addN (t : PRec) (f : Nat → UInt64) (k : Nat) : PRec := (List.range k).foldl (fun t j => t.add1 (f j)) t

/-- The recording run's handles. -/
def RecH (_ : Data) : Type := UInt64

/-- The operations of `ops`, with the scratch list in the token. -/
instance recOps (D : Data) : ArxC.Ops (RecH D) PRec where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  sub := addW
  inv h := h
  node _ := pubW zero
  skipPt _ := pubW one
  pinPt _ := pubW zero
  eqIdx t b n i := pubW (eqTab (entries (ent t.n t.N) b.toNat n.toNat) i.toNat)
  eqPush t b n := t.addN (fun u => pubW (eqTab (entries (ent t.n t.N) b.toNat n.toNat) u)) (2 ^ n.toNat)
  dot t x y n := dotW D.prods (ent t.n t.N) x.toNat y.toNat n.toNat
  vadd t x y z n := t.addN (fun u => addW (addW (ent t.n t.N (x.toNat + u)) (ent t.n t.N (y.toNat + u)))
    (ent t.n t.N (z.toNat + u))) n.toNat
  msum t x m n := msumW (ent t.n t.N) x.toNat m.toNat n.toNat
  word := D.w
  push t h := t.add1 (@id UInt64 h)
  get t i := ent t.n t.N i.toNat
  len t := UInt64.ofNat t.n
  recv t _ k := t.addN (fun j => ((D.Ph (D.ch.take t.d) 0)[j]?.map wireW).getD 0) k.toNat
  draw t := { t.add1 (pubW (D.ch.getD t.d zero)) with d := t.d + 1 }
  assertZero t h := if isZ h then t else { t with qs := t.qs ++ [@id UInt64 h] }

/-- The evaluation its recording gives. -/
def packed (D : Data) : Packed :=
  let r := ArxC.receive (H := RecH D) (⟨0, 0, 0, []⟩ : PRec)
  ⟨D, r.n, r.N, r.qs⟩

/-- One instance shape: 32-bit words, one input `x`, the sum `x + x`, which is the output; four instances. -/
def words : List UInt64 := [32, 1, 1, 1, 1, 1, 7, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0]

/-- The first slot of the message received after `d` challenges. -/
def slotAt (d : Nat) : Nat := if d = 1 then 0 else if d = 2 then 30 else if d = 3 then 33 else if d = 12 then 52 else 36 + 2 * (d - 4)

/-- The evaluation: twelve challenges and a hundred and fifty-one received values. A handle has room for
sixty-two slots, so of the skip message's hundred and twenty-eight values the first thirty are padded and
the others are in the clear; every other value has its own slot, and the product of the first two finals
has slot `53`. -/
def base : Data where
  w := wordsOf words
  ch := [one, zero, zero, one, one, one, one, zero, one, zero, one, zero]
  Ph := fun c _ => (List.range 128).map fun i =>
    (g2 ((c.length + i) % 2 == 0), if c.length = 1 && 30 ≤ i then none else some (slotAt c.length + i))
  scr := []
  prods := [(wireW (zero, some 33), wireW (one, some 34), wireW (one, some 53))]
  qs := []

/-- The same with what its recording leaves. -/
def worked : Packed := packed base

set_option maxRecDepth 100000 in
/-- **Some operations meet the hash prover's clauses in the hiding mode**, at every bank at which the arena
holds, by an evaluation that did not fail and multiplied two carried values. -/
theorem worked_hiding : HidEnd.ArxSound (ops worked) (env worked.data) worked.base.Ph worked.data.arena :=
  fun _ hb => sound hb (by kernel_rfl)

/-- A bank at which its arena holds. -/
def bank : Nat → GF2 := bankOf [33, 35, 52]

theorem worked_holds : worked.data.arena.Holds bank := holds_of (by kernel_rfl)

/-- The transparent evaluation: the same statement and challenges, the messages in the clear. -/
def workedClear : Packed := packed (base.clear bank)

/-- Replay the checked receiver on the supplied record at this bank. -/
noncomputable def checkClear (D : Packed) (hb : D.data.arena.Holds bank) : RTb D bank hb :=
  ArxC.receive (H := RHb D bank hb) (T := RTb D bank hb) (rstart hb)

set_option maxRecDepth 100000 in
theorem workedClear_holds : workedClear.data.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
/-- The checked receiver validates every call and consumes exactly the recorded scratch
length. These are the two checks used to establish the operations' contract. -/
theorem worked_transparent :
    let t := checkClear workedClear workedClear_holds
    workedClear.qs = [] ∧ t.ok = true ∧ workedClear.n = t.p.t.toNat ∧
    ArxCEnd.OpsSound (ops workedClear) (axClear (env workedClear.data) workedClear.base.Ph bank)
      (workedClear.data.arena.at bank) := by
  intro t
  have h : (t.ok && decide (workedClear.n = t.p.t.toNat)) = true := by kernel_rfl
  have hs := sound workedClear_holds h
  rw [Bool.and_eq_true] at h
  exact ⟨by kernel_rfl, h.1, of_decide_eq_true h.2, hs⟩

set_option maxRecDepth 100000 in
/-- Erasing scratch preserves the arena flag and empty query list but fails replay. -/
#tooth tooth_empty_scratch :
    (checkClear { workedClear with n := 0, N := 0 } (holds_of (by kernel_rfl))).ok = false := by
  kernel_rfl

#assert_std_axioms refHom sound worked_hiding worked_holds workedClear_holds worked_transparent tooth_empty_scratch

end Dsig.Verifier.WorkedArx
