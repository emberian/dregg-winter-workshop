import Dsig.Spine.IntMulBitz
import Dsig.BinField.BinExt
import Dsig.Spine.MappedSumcheck

/-!
# `Dsig.Spine.IntMulBitzLift` — challenges of `Z / q` drawn as `GF(2^320)` elements

The multiplier's receiver draws its challenges as elements of `GF(2^320)` (`BinExt320`) and the
counted reductions of `Dsig.Spine.IntMulSound` count tuples of them. A BitZ front's sum-checks run
over `Z / q` (`q = 2^176 - 233`, `Dsig.Spine.IntMulBitz.q`); the prototype maps a drawn element to
`Z / q` by `phi c = low c % q`, `low c` the integer of its low 176 bits (`bitz_proto`'s
`Fq::from_challenge`: words 0 and 1 and the low 48 bits of word 2). A step over `Z / q` whose bad
challenges are `d` residues then has at most `2^145 d` bad drawn elements:

* `fibre_count`: in any duplicate-free list of `BinExt320` values, at most `2^145` map to a given
  residue. On the fibre of `r` the low part is `r` or `r + q` (it is below `2^176 < 2 q`), and the
  low part with the other 144 bits determines the element (`toNat_inj`).
* `bad_count`: at most `2^145 * B.length` of them map into a list `B` of residues.
* `zeroCheck_flip`: so a sum-check over `Z / q` run on drawn challenges (`MappedSumcheck.scLiveM`
  with `phiQ`) flips on at most `2^145 * degAt` of the challenges of any duplicate-free list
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

/-! ## The low part and the high part of an element -/

/-- The zero word. -/
def wzero : GF2_64 := ⟨0, Nat.two_pow_pos 64⟩

/-- Word `i` of an element (its coefficient of `Y^i`). -/
def word (c : BinExt320) (i : Nat) : Nat := (c.1.getD i wzero).val

theorem word_lt (c : BinExt320) (i : Nat) : word c i < 2 ^ 64 := (c.1.getD i wzero).isLt

/-- The integer of the low 176 bits. -/
def low (c : BinExt320) : Nat := word c 0 + 2 ^ 64 * word c 1 + 2 ^ 128 * (word c 2 % 2 ^ 48)

/-- The integer of the other 144 bits. -/
def high (c : BinExt320) : Nat := word c 2 / 2 ^ 48 + 2 ^ 16 * word c 3 + 2 ^ 80 * word c 4

/-- The map of a drawn element to `Z / q`, as a residue. -/
def phi (c : BinExt320) : Nat := low c % q

theorem low_lt (c : BinExt320) : low c < 2 ^ 176 := by
  have h0 := word_lt c 0
  have h1 := word_lt c 1
  have h2 : word c 2 % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)
  unfold low
  omega

theorem high_lt (c : BinExt320) : high c < 2 ^ 144 := by
  have h2 := word_lt c 2
  have h3 := word_lt c 3
  have h4 := word_lt c 4
  have h2' : word c 2 / 2 ^ 48 < 2 ^ 16 := Nat.div_lt_of_lt_mul (by omega)
  unfold high
  omega

/-- The five words determine the element. -/
theorem eq_of_words {c c' : BinExt320} (h : ∀ i, i < 5 → word c i = word c' i) : c = c' := by
  obtain ⟨v, hv⟩ := c
  obtain ⟨v', hv'⟩ := c'
  have hl : v.length = 5 := hv
  have hl' : v'.length = 5 := hv'
  apply Subtype.ext
  apply List.ext_getElem (hl.trans hl'.symm)
  intro i hi hi'
  apply GF2_64.ext
  have := h i (by omega)
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
    Option.getD_some] at this
  exact this

/-- The low and high parts determine the element. -/
theorem toNat_inj {c c' : BinExt320} (hl : low c = low c') (hh : high c = high c') : c = c' := by
  have w0 := word_lt c 0; have w1 := word_lt c 1; have w2 := word_lt c 2; have w3 := word_lt c 3
  have w4 := word_lt c 4; have v0 := word_lt c' 0; have v1 := word_lt c' 1; have v2 := word_lt c' 2
  have v3 := word_lt c' 3; have v4 := word_lt c' 4
  unfold low at hl
  unfold high at hh
  have m2 : word c 2 % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)
  have m2' : word c' 2 % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)
  have d2 : word c 2 / 2 ^ 48 < 2 ^ 16 := Nat.div_lt_of_lt_mul (by omega)
  have d2' : word c' 2 / 2 ^ 48 < 2 ^ 16 := Nat.div_lt_of_lt_mul (by omega)
  have e0 : word c 0 = word c' 0 := by omega
  have e1 : word c 1 = word c' 1 := by omega
  have e2m : word c 2 % 2 ^ 48 = word c' 2 % 2 ^ 48 := by omega
  have e2d : word c 2 / 2 ^ 48 = word c' 2 / 2 ^ 48 := by omega
  have e3 : word c 3 = word c' 3 := by omega
  have e4 : word c 4 = word c' 4 := by omega
  have e2 : word c 2 = word c' 2 := by
    rw [← Nat.div_add_mod (word c 2) (2 ^ 48), ← Nat.div_add_mod (word c' 2) (2 ^ 48), e2d, e2m]
  apply eq_of_words
  intro i hi
  match i, hi with
  | 0, _ => exact e0
  | 1, _ => exact e1
  | 2, _ => exact e2
  | 3, _ => exact e3
  | 4, _ => exact e4

/-! ## The fibres of `phi` -/

theorem q_val : q = 2 ^ 176 - 233 := rfl

/-- **At most `2^145` drawn elements of a duplicate-free list map to one residue.** -/
theorem fibre_count (S : List BinExt320) (hS : S.Nodup) (r : Nat) :
    (S.filter (fun c => phi c == r)).length ≤ 2 ^ 145 := by
  let f : BinExt320 → Nat := fun c => low c / q * 2 ^ 144 + high c
  have hq : 2 ^ 175 < q := by rw [q_val]; decide
  have hsub := (List.filter_sublist (p := fun c => phi c == r) (l := S)).nodup hS
  refine length_le_of_injOn f (2 ^ 145) hsub ?_ ?_
  · intro x hx y hy he
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [beq_iff_eq, phi] at hx' hy'
    have hhx := high_lt x
    have hhy := high_lt y
    have hsplit : low x / q = low y / q ∧ high x = high y := by
      have he' : low x / q * 2 ^ 144 + high x = low y / q * 2 ^ 144 + high y := he
      generalize low x / q = a at he'
      generalize low y / q = b at he'
      generalize high x = hx at he' hhx
      generalize high y = hy at he' hhy
      omega
    have hdiv := hsplit.1
    have hhigh := hsplit.2
    have hlow : low x = low y := by
      rw [← Nat.div_add_mod (low x) q, ← Nat.div_add_mod (low y) q, hdiv, hx', hy']
    exact toNat_inj hlow hhigh
  · intro x _
    have hl := low_lt x
    have hd : low x / q < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hh := high_lt x
    show low x / q * 2 ^ 144 + high x < 2 ^ 145
    have : low x / q * 2 ^ 144 ≤ 1 * 2 ^ 144 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **At most `2^145` per residue of `B` map into `B`.** -/
theorem bad_count (S : List BinExt320) (hS : S.Nodup) :
    ∀ B : List Nat, (S.filter (fun c => B.contains (phi c))).length ≤ 2 ^ 145 * B.length
  | [] => by simp
  | b :: bs => by
    have hsplit : (S.filter (fun c => (b :: bs).contains (phi c))).length
        ≤ (S.filter (fun c => phi c == b)).length + (S.filter (fun c => bs.contains (phi c))).length := by
      have key : ∀ T : List BinExt320, (T.filter (fun c => (b :: bs).contains (phi c))).length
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

/-! ## Sum-checks over `Z / q` on drawn challenges -/

open Dsig.Spine.PrimeField Dsig.Spine.MappedSumcheck Dsig.Piop.Twist

/-- A drawn element as an element of `Z / q`. -/
def phiQ (c : BinExt320) : PField q := PField.ofNat (low c)

theorem phiQ_val (c : BinExt320) : (phiQ c).val = phi c := rfl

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

/-- At most `2^145` per element of `B` of the drawn challenges map into `B`. -/
theorem fib_phiQ (S : List BinExt320) (hS : S.Nodup) (B : List (PField q)) :
    (S.filter (fun r => B.contains (phiQ r))).length ≤ 2 ^ 145 * B.length := by
  have h := bad_count S hS (B.map PField.val)
  rw [List.length_map] at h
  refine Nat.le_trans (length_filter_mono' S _ _ fun r _ hr => ?_) h
  have hm : phiQ r ∈ B := List.contains_iff_mem.mp hr
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨phiQ r, hm, phiQ_val r⟩)

/-- **A sum-check over `Z / q` on drawn challenges flips on at most `2^145 * degAt` of them.** -/
theorem zeroCheck_flip (S : List BinExt320) (hS : S.Nodup) (N : Nat) (degAt : Nat → Nat)
    (Tsum : List BinExt320 → PField q) (G : List BinExt320 → UniPoly (PField q))
    (hG : ∀ pref r, pref.length < N → (G pref).eval (phiQ r) = Tsum (pref ++ [r]))
    (hGz : ∀ pref, pref.length < N →
      CommRingOps.add ((G pref).eval CommRingOps.zero) ((G pref).eval CommRingOps.one) = Tsum pref)
    (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
    (P : List BinExt320 → UniPoly (PField q)) (claim : PField q) (pref : List BinExt320) (hlen : pref.length < N)
    (hdead : scLiveM P degAt phiQ Tsum claim pref = false) :
    (S.filter (fun r => scLiveM P degAt phiQ Tsum claim (pref ++ [r]))).length ≤ 2 ^ 145 * degAt pref.length :=
  sumcheck_flip_boundM enumQ enumQ_nodup mem_enumQ phiQ S (2 ^ 145) (fib_phiQ S hS) N degAt Tsum G hG hGz hdeg
    P claim pref hlen hdead

end Dsig.Spine.IntMulBitzLift

#assert_std_axioms Dsig.Spine.IntMulBitzLift.fibre_count Dsig.Spine.IntMulBitzLift.bad_count
  Dsig.Spine.IntMulBitzLift.zeroCheck_flip
