import Dsig.Spine.IntMulBitz
import Dsig.BinField.BinExt
import Dsig.BinField.K192
import Dsig.Spine.MappedSumcheck

/-!
# `Dsig.Spine.IntMulBitzLift` — challenges of `Z / q` drawn as `GF(2^320)` or `GF(2^192)` elements

The multiplier's receiver draws its challenges as elements of a binary field `K m` of `d` words
(`GF(2^320)`, `BinExt320`, `d = 5`; `GF(2^192)`, `K192`, `d = 3`) and the counted reductions of
`Dsig.Spine.IntMulSound` count tuples of them. A BitZ front's sum-checks run
over `Z / q` (`q = 2^176 - 233`, `Dsig.Spine.IntMulBitz.q`); the prototype maps a drawn element to
`Z / q` by `phi c = low c % q`, `low c` the integer of its low 176 bits (`bitz_proto`'s
`Fq::from_challenge`: words 0 and 1 and the low 48 bits of word 2, `low_eq_words`). A step over
`Z / q` whose bad challenges are `e` residues then has at most `fibreBound m · e` bad drawn
elements, `fibreBound m = 2 · 2^(64 d - 176)`:

* `fibre_count`: in any duplicate-free list of elements, at most `fibreBound m` map to a given
  residue. On the fibre of `r` the low part is `r` or `r + q` (it is below `2^176 < 2 q`), and the
  low part with the other `64 d - 176` bits determines the element (`toNat_inj`).
* `bad_count`, `fib_phiQ`: at most `fibreBound m * B.length` of them map into a list `B` of
  residues; `fib_phiQ320` (`2^145`) and `fib_phiQ192` (`2^17`) are its two fields.
* `zeroCheck_flip`: so a sum-check over `Z / q` run on drawn challenges (`MappedSumcheck.scLiveM`
  with `phiQ`) flips on at most `fibreBound m * degAt` of the challenges of any duplicate-free list
  (`MappedSumcheck.sumcheck_flip_boundM` over the enumeration `enumQ` of `Z / q`).
-/

namespace Dsig.Spine.IntMulBitzLift

open Dsig.Piop Dsig.BinField
open Dsig.Spine.IntMulBitz (q)

set_option autoImplicit false

/-! ## Counting through an injection -/

theorem nodup_map_of_injOn {α : Type} (f : α → Nat) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_injOn f hnd.2 fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj b (.tail _ hb) a List.mem_cons_self he ▸ hb)

theorem nodup_map_of_injOn' {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_injOn' hnd.2 fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj b (.tail _ hb) a List.mem_cons_self he ▸ hb)

/-- A duplicate-free list that a map sends injectively below `N` has at most `N` elements. -/
theorem length_le_of_injOn {α : Type} (f : α → Nat) (N : Nat) {l : List α} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hlt : ∀ x ∈ l, f x < N) : l.length ≤ N := by
  have h := Dsig.Piop.nodup_sublist_len_le (l.map f) (List.range N) (nodup_map_of_injOn f hnd hinj)
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact List.mem_range.mpr (hlt x hx))
  rwa [List.length_map, List.length_range] at h

/-! ## The low part and the high part of an element

An element of `K m = GF2_64[Y]/(m)` is `d = deg m` words (`5` in `GF(2^320)`, `3` in `GF(2^192)`);
`toNat` is the integer of its `64 d` bits, word `0` lowest. -/

section Parts

variable {m : Modulus GF2_64}

/-- The zero word. -/
def wzero : GF2_64 := ⟨0, Nat.two_pow_pos 64⟩

/-- Word `i` of an element (its coefficient of `Y^i`). -/
def word (c : K m) (i : Nat) : Nat := (c.1.getD i wzero).val

theorem word_lt (c : K m) (i : Nat) : word c i < 2 ^ 64 := (c.1.getD i wzero).isLt

/-- The integer of a list of words, the first word lowest. -/
def wordsNat : List GF2_64 → Nat
  | [] => 0
  | w :: ws => w.val + 2 ^ 64 * wordsNat ws

theorem wordsNat_lt : ∀ l : List GF2_64, wordsNat l < 2 ^ (64 * l.length)
  | [] => by simp [wordsNat]
  | w :: ws => by
    have hw := w.isLt
    have ih := wordsNat_lt ws
    show w.val + 2 ^ 64 * wordsNat ws < 2 ^ (64 * (ws.length + 1))
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (64 * ws.length))]
    have : 2 ^ 64 * (wordsNat ws + 1) ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_succ] at this
    omega

theorem wordsNat_inj : ∀ l l' : List GF2_64, l.length = l'.length → wordsNat l = wordsNat l' → l = l'
  | [], [], _, _ => rfl
  | w :: ws, w' :: ws', hl, he => by
    have hw := w.isLt
    have hw' := w'.isLt
    have he' : w.val + 2 ^ 64 * wordsNat ws = w'.val + 2 ^ 64 * wordsNat ws' := he
    have e1 : w.val = w'.val := by omega
    have e2 : wordsNat ws = wordsNat ws' := by omega
    rw [GF2_64.ext e1, wordsNat_inj ws ws' (by simpa using hl) e2]

/-- The integer of an element's `64 d` bits. -/
def toNat (c : K m) : Nat := wordsNat c.1

/-- The integer of the low 176 bits. -/
def low (c : K m) : Nat := toNat c % 2 ^ 176

/-- The integer of the other `64 d - 176` bits. -/
def high (c : K m) : Nat := toNat c / 2 ^ 176

/-- The map of a drawn element to `Z / q`, as a residue. -/
def phi (c : K m) : Nat := low c % q

theorem low_lt (c : K m) : low c < 2 ^ 176 := Nat.mod_lt _ (Nat.two_pow_pos 176)

theorem high_lt (c : K m) : high c < 2 ^ (64 * m.low.length - 176) := by
  have h := wordsNat_lt c.1
  rw [c.2] at h
  have hle : 2 ^ (64 * m.low.length) ≤ 2 ^ 176 * 2 ^ (64 * m.low.length - 176) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le h hle)

/-- The low and high parts determine the element. -/
theorem toNat_inj {c c' : K m} (hl : low c = low c') (hh : high c = high c') : c = c' := by
  have e : toNat c = toNat c' := by
    rw [← Nat.div_add_mod (toNat c) (2 ^ 176), ← Nat.div_add_mod (toNat c') (2 ^ 176)]
    unfold high at hh
    unfold low at hl
    rw [hh, hl]
  exact K.ext (wordsNat_inj _ _ (c.2.trans c'.2.symm) e)

/-- **The low part is what the Rust reads** (`Fq::from_challenge`): words `0` and `1` and the low
`48` bits of word `2`, for a field of at least three words. -/
theorem low_eq_words (hd : 3 ≤ m.low.length) (c : K m) :
    low c = word c 0 + 2 ^ 64 * word c 1 + 2 ^ 128 * (word c 2 % 2 ^ 48) := by
  obtain ⟨v, hv⟩ := c
  match v, hv with
  | w0 :: w1 :: w2 :: rest, _ =>
    have h0 := w0.isLt
    have h1 := w1.isLt
    have h2 := w2.isLt
    show (w0.val + 2 ^ 64 * (w1.val + 2 ^ 64 * (w2.val + 2 ^ 64 * wordsNat rest))) % 2 ^ 176
      = w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * (w2.val % 2 ^ 48)
    omega
  | [], hv' | [_], hv' | [_, _], hv' => simp at hv'; omega

end Parts

/-! ## The fibres of `phi` -/

theorem q_val : q = 2 ^ 176 - 233 := rfl

/-- The most drawn elements of a field of `d = deg m` words over one residue: `2 · 2^(64 d - 176)`
(`2^145` at `GF(2^320)`, `2^17` at `GF(2^192)`). -/
def fibreBound (m : Modulus GF2_64) : Nat := 2 * 2 ^ (64 * m.low.length - 176)

theorem split_two {a b x y B : Nat} (ha : a < 2) (hb : b < 2) (hx : x < B) (hy : y < B)
    (h : a * B + x = b * B + y) : a = b ∧ x = y := by
  match a, b, ha, hb with
  | 0, 0, _, _ => simp at h; exact ⟨rfl, h⟩
  | 0, 1, _, _ => simp at h; omega
  | 1, 0, _, _ => simp at h; omega
  | 1, 1, _, _ => simp at h; exact ⟨rfl, h⟩

section Fibres

variable {m : Modulus GF2_64}

/-- **At most `fibreBound m` drawn elements of a duplicate-free list map to one residue.** On the
fibre of `r` the low part is `r` or `r + q` (it is below `2^176 < 2 q`), and the low part with the
high part determines the element (`toNat_inj`). -/
theorem fibre_count (S : List (K m)) (hS : S.Nodup) (r : Nat) :
    (S.filter (fun c => phi c == r)).length ≤ fibreBound m := by
  let B := 2 ^ (64 * m.low.length - 176)
  let f : K m → Nat := fun c => low c / q * B + high c
  have hq : 2 ^ 175 < q := by rw [q_val]; decide
  have hd2 : ∀ c : K m, low c / q < 2 := fun c => Nat.div_lt_of_lt_mul (by have := low_lt c; omega)
  have hsub := (List.filter_sublist (p := fun c => phi c == r) (l := S)).nodup hS
  refine length_le_of_injOn f (2 * B) hsub ?_ ?_
  · intro x hx y hy he
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [beq_iff_eq, phi] at hx' hy'
    obtain ⟨hdiv, hhigh⟩ := split_two (hd2 x) (hd2 y) (high_lt x) (high_lt y) he
    have hlow : low x = low y := by
      rw [← Nat.div_add_mod (low x) q, ← Nat.div_add_mod (low y) q, hdiv, hx', hy']
    exact toNat_inj hlow hhigh
  · intro x _
    have hd := hd2 x
    have hh := high_lt x
    show low x / q * B + high x < 2 * B
    have : low x / q * B ≤ 1 * B := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **At most `fibreBound m` per residue of `B` map into `B`.** -/
theorem bad_count (S : List (K m)) (hS : S.Nodup) :
    ∀ B : List Nat, (S.filter (fun c => B.contains (phi c))).length ≤ fibreBound m * B.length
  | [] => by simp
  | b :: bs => by
    have hsplit : (S.filter (fun c => (b :: bs).contains (phi c))).length
        ≤ (S.filter (fun c => phi c == b)).length + (S.filter (fun c => bs.contains (phi c))).length := by
      have key : ∀ T : List (K m), (T.filter (fun c => (b :: bs).contains (phi c))).length
          ≤ (T.filter (fun c => phi c == b)).length + (T.filter (fun c => bs.contains (phi c))).length := by
        intro T
        induction T with
        | nil => exact Nat.zero_le _
        | cons x xs ih =>
          have hx : (b :: bs).contains (phi x) = ((phi x == b) || bs.contains (phi x)) := List.contains_cons
          rw [List.filter_cons, List.filter_cons, List.filter_cons, hx]
          generalize (phi x == b) = u
          generalize bs.contains (phi x) = v
          cases u <;> cases v <;> simp only [Bool.or_true, Bool.or_false,
            List.length_cons, Bool.false_eq_true, ↓reduceIte] <;> omega
      exact key S
    have := fibre_count S hS b
    have := bad_count S hS bs
    rw [List.length_cons, Nat.mul_succ]
    omega

end Fibres

/-! ## Sum-checks over `Z / q` on drawn challenges -/

open Dsig.Spine.PrimeField Dsig.Spine.MappedSumcheck Dsig.Piop.Twist

/-- A drawn element as an element of `Z / q`. -/
def phiQ {m : Modulus GF2_64} (c : K m) : PField q := PField.ofNat (low c)

theorem phiQ_val {m : Modulus GF2_64} (c : K m) : (phiQ c).val = phi c := rfl

/-- Every element of `Z / q`, once. -/
def enumQ : List (PField q) := (List.range q).map PField.ofNat

theorem enumQ_nodup : enumQ.Nodup :=
  nodup_map_of_injOn' (List.nodup_range) fun x hx y hy he => by
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    have := congrArg PField.val he
    simp only [PField.ofNat_val, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
    exact this

theorem mem_enumQ (x : PField q) : x ∈ enumQ :=
  List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, PField.ext (by rw [PField.ofNat_val, PField.val_of_lt])⟩

/-- At most `fibreBound m` per element of `B` of the drawn challenges map into `B`. -/
theorem fib_phiQ {m : Modulus GF2_64} (S : List (K m)) (hS : S.Nodup) (B : List (PField q)) :
    (S.filter (fun r => B.contains (phiQ r))).length ≤ fibreBound m * B.length := by
  have h := bad_count S hS (B.map PField.val)
  rw [List.length_map] at h
  refine Nat.le_trans (length_filter_mono' S _ _ fun r _ hr => ?_) h
  have hm : phiQ r ∈ B := List.contains_iff_mem.mp hr
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨phiQ r, hm, phiQ_val r⟩)

/-- **At `GF(2^320)`: at most `2^145` drawn challenges a residue.** -/
theorem fib_phiQ320 (S : List BinExt320) (hS : S.Nodup) (B : List (PField q)) :
    (S.filter (fun r => B.contains (phiQ r))).length ≤ 2 ^ 145 * B.length := by
  have h : fibreBound mExt = 2 ^ 145 := by decide
  rw [← h]; exact fib_phiQ S hS B

/-- **At `GF(2^192)`: at most `2^17` drawn challenges a residue.** -/
theorem fib_phiQ192 (S : List K192) (hS : S.Nodup) (B : List (PField q)) :
    (S.filter (fun r => B.contains (phiQ r))).length ≤ 2 ^ 17 * B.length := by
  have h : fibreBound mK192 = 2 ^ 17 := by decide
  rw [← h]; exact fib_phiQ S hS B

/-- **A sum-check over `Z / q` on drawn challenges flips on at most `fibreBound m * degAt` of them.** -/
theorem zeroCheck_flip {m : Modulus GF2_64} (S : List (K m)) (hS : S.Nodup) (N : Nat) (degAt : Nat → Nat)
    (Tsum : List (K m) → PField q) (G : List (K m) → UniPoly (PField q))
    (hG : ∀ pref r, pref.length < N → (G pref).eval (phiQ r) = Tsum (pref ++ [r]))
    (hGz : ∀ pref, pref.length < N →
      CommRingOps.add ((G pref).eval CommRingOps.zero) ((G pref).eval CommRingOps.one) = Tsum pref)
    (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
    (P : List (K m) → UniPoly (PField q)) (claim : PField q) (pref : List (K m)) (hlen : pref.length < N)
    (hdead : scLiveM P degAt phiQ Tsum claim pref = false) :
    (S.filter (fun r => scLiveM P degAt phiQ Tsum claim (pref ++ [r]))).length ≤ fibreBound m * degAt pref.length :=
  sumcheck_flip_boundM enumQ enumQ_nodup mem_enumQ phiQ S (fibreBound m) (fib_phiQ S hS) N degAt Tsum G hG hGz hdeg
    P claim pref hlen hdead

end Dsig.Spine.IntMulBitzLift

#assert_std_axioms Dsig.Spine.IntMulBitzLift.fibre_count Dsig.Spine.IntMulBitzLift.bad_count
  Dsig.Spine.IntMulBitzLift.zeroCheck_flip Dsig.Spine.IntMulBitzLift.fib_phiQ
  Dsig.Spine.IntMulBitzLift.fib_phiQ320 Dsig.Spine.IntMulBitzLift.fib_phiQ192
  Dsig.Spine.IntMulBitzLift.low_eq_words Dsig.Spine.IntMulBitzLift.toNat_inj
