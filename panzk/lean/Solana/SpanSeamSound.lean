-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SpanReceipt
import Dsig.Spine.HonestRounds
import Dsig.Piop.SpanWindow
import Dsig.Piop.TwistEndToEndBinExt
import Dsig.Piop.TwistEndToEndChar2

/-!
# The seam of a span: one challenge, one sum-check a step, and the records read are the records written

`solana_slot::seam` (Rust, `panzk-zkvm`) proves that every record a bank step reads instead of opening
is, word for word, the record an earlier step of the span wrote. This file states that protocol over the
steps' committed words and proves it: its conclusion is `BankKey.Seamed`, the hypothesis of
`BankKey.readings_pub`, `SpanReceipt.receive_span_sound` and `SpanFinality.span_is_execution`.

**The run.** Each word of a read record has a place of its own (`links`): the steps in order, a step's
head words `headWords` apart, then its lattice words `latWords` apart, as the reading step lays them
out. A `Link` is a place, the word read and the word of the record its shape names (`source`, which is
the check on picks that `bands` makes). `runLength` is the number of places: 320 for each record read.

**The protocol** (`Accepts`). After every step's commitment one `r` is drawn. Step `s` answers for the
words it holds, on either side: its sum is `Σ_y W_s(y) F_s(y)` over a block of its words, where the
weight `W_s(y)` adds `r ^ (lift + place)` for each link that word `y` is an end of. The verifier adds the
sums to zero and runs a sum-check of degree 2 on each, which ends at `W~_s(ρ) F~_s(ρ)`: it computes the
first factor, and the step's bank proof opens the second.

* `stepSums_total`: in characteristic 2 the true sums add to `r ^ lift · Σ r ^ place (read - written)`.
* `seam_roots_le`: if some record read is not the one named, the true sums add to zero for at most
  `runLength` of any distinct challenges: a root of the difference's polynomial, or `r = 0`.
* `claim_false_le`: a claimed sum that is not the true one passes its sum-check at no more than
  `2 k |S| ^ (k - 1)` of the points `S ^ k` (`honest_sumcheck_sound`).
* `spanSeam_sound`: an accepting run has `Seamed`, or `r` is in the explicit root set, or a sum-check
  ended true from a false claim. The two bounds above count the last two.
* `seamed_total`: a seamed span's true sums do add to zero.
* `receive_span_accepted`: `receive_span_sound` with the seam's run in place of `Seamed`.

The bounds are for fixed committed words. That a commitment fixes them, or a short list of them, is the
opening's soundness, as it is for the steps' own circuits.
-/

namespace Solana.SpanSeamSound

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.SpanWindow CommRingOps LawfulCommRing
open Solana.BankKey (Reading Seamed SameWords)
open PanZk.Solana.BankOpen (RecAt readRec addRec headWords recordWords latWords)

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## Places -/

/-- A word of a step's table: the step's number and the word's address. -/
abbrev Cell := Nat × Nat

/-- One word of a read record: its place in the run, where it is, and the word it must equal. -/
structure Link where
  place : Nat
  read : Cell
  wrote : Cell

/-- The record read as number `k` of step `t` is: its step's number, its own number there, its step. -/
def source (xs : List Reading) (t : Nat) (x : Reading) (k : Nat) : Option (Nat × Nat × Reading) :=
  match x.shape.picks[k]? with
  | none => none
  | some (back, index) =>
    if 1 ≤ back ∧ back ≤ t then
      match xs[t - back]? with
      | none => none
      | some y => if index < y.shape.adds then some (t - back, index, y) else none
    else none

/-- `n` words of consecutive addresses, at consecutive places. -/
def pairs (place : Nat) (a b : Cell) (n : Nat) : List Link :=
  (List.range n).map fun i => ⟨place + i, (a.1, a.2 + i), (b.1, b.2 + i)⟩

/-- One array of the records step `t` reads: record `k` has `len` words, `stride` places after `k - 1`'s. -/
def arrayLinks (xs : List Reading) (t : Nat) (x : Reading) (place stride len : Nat) (at_ : RecAt → Nat) : List Link :=
  (List.range x.shape.reads).flatMap fun k =>
    match source xs t x k with
    | none => []
    | some (s, j, y) =>
      pairs (place + stride * k) (t, at_ ((readRec x.shape).on k)) (s, at_ ((addRec y.shape).on j)) len

/-- Places before step `t`. -/
def offset (xs : List Reading) : Nat → Nat
  | 0 => 0
  | t + 1 => offset xs t + (headWords + latWords) * ((xs[t]?.map (·.shape.reads)).getD 0)

/-- The run's length: `headWords + latWords` places for each record read. -/
def runLength (xs : List Reading) : Nat := offset xs xs.length

def stepLinks (xs : List Reading) (t : Nat) : List Link :=
  match xs[t]? with
  | none => []
  | some x =>
    arrayLinks xs t x (offset xs t) headWords recordWords RecAt.head ++
      arrayLinks xs t x (offset xs t + headWords * x.shape.reads) latWords latWords RecAt.lat

def links (xs : List Reading) : List Link := (List.range xs.length).flatMap (stepLinks xs)

/-- What the verifier checks of the picks before it draws anything: each names a record an earlier step
adds. -/
def picksOk (xs : List Reading) : Bool :=
  (List.range xs.length).all fun t =>
    match xs[t]? with
    | none => true
    | some x => (List.range x.shape.reads).all fun k => (source xs t x k).isSome

/-- The word of a cell. -/
def word (xs : List Reading) (c : Cell) : Word :=
  match xs[c.1]? with
  | some x => x.w c.2
  | none => 0#64

theorem source_some {xs : List Reading} {t k s j : Nat} {x y : Reading} (h : source xs t x k = some (s, j, y)) :
    ∃ back, x.shape.picks[k]? = some (back, j) ∧ 1 ≤ back ∧ back ≤ t ∧ s = t - back ∧ xs[t - back]? = some y ∧
      j < y.shape.adds := by
  unfold source at h
  split at h
  · cases h
  · rename_i back index e
    split at h
    · rename_i g
      split at h
      · cases h
      · rename_i y' ey
        split at h
        · rename_i lt
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨back, e, g.1, g.2, rfl, ey, lt⟩
        · cases h
    · cases h

/-- **Equal ends are a seam.** -/
theorem seamed_of_links {xs : List Reading} (picks : picksOk xs = true)
    (h : ∀ l ∈ links xs, word xs l.read = word xs l.wrote) : Seamed xs := by
  intro t x hx k hk
  have ht : t < xs.length := (List.getElem?_eq_some_iff.1 hx).1
  have p := List.all_eq_true.1 picks t (List.mem_range.2 ht)
  rw [hx] at p
  have p := List.all_eq_true.1 p k (List.mem_range.2 hk)
  obtain ⟨⟨s, j, y⟩, e⟩ := Option.isSome_iff_exists.1 p
  obtain ⟨back, pick, one, le, rfl, hy, lt⟩ := source_some e
  have cell : ∀ l ∈ stepLinks xs t, word xs l.read = word xs l.wrote := fun l hl =>
    h l (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hl⟩)
  simp only [stepLinks, hx, List.mem_append] at cell
  have part : ∀ (place stride len : Nat) (at_ : RecAt → Nat),
      (∀ l ∈ arrayLinks xs t x place stride len at_, word xs l.read = word xs l.wrote) →
      ∀ i, i < len → x.w (at_ ((readRec x.shape).on k) + i) = y.w (at_ ((addRec y.shape).on j) + i) := by
    intro place stride len at_ all i hi
    have := all ⟨place + stride * k + i, (t, at_ ((readRec x.shape).on k) + i),
      (t - back, at_ ((addRec y.shape).on j) + i)⟩ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by
        simp only [e]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
    simpa only [word, hx, hy] using this
  exact ⟨back, j, y, pick, one, le, hy, lt, part _ _ _ RecAt.head fun l hl => cell l (.inl hl),
    part _ _ _ RecAt.lat fun l hl => cell l (.inr hl)⟩

/-- A seam makes the ends of every link equal. -/
theorem links_of_seamed {xs : List Reading} (seam : Seamed xs) : ∀ l ∈ links xs, word xs l.read = word xs l.wrote := by
  intro l hl
  obtain ⟨t, _, hl⟩ := List.mem_flatMap.1 hl
  unfold stepLinks at hl
  split at hl
  · cases hl
  · rename_i x hx
    have part : ∀ (place stride len : Nat) (at_ : RecAt → Nat),
        (∀ (y : Reading) k j, SameWords x.w y.w ((readRec x.shape).on k) ((addRec y.shape).on j) →
          ∀ i, i < len → x.w (at_ ((readRec x.shape).on k) + i) = y.w (at_ ((addRec y.shape).on j) + i)) →
        l ∈ arrayLinks xs t x place stride len at_ → word xs l.read = word xs l.wrote := by
      intro place stride len at_ same h
      obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
      split at h
      · cases h
      · rename_i s j y e
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        obtain ⟨back, pick, _, _, rfl, hy, _⟩ := source_some e
        obtain ⟨back', j', y', pick', _, _, hy', _, w⟩ := seam t x hx k (List.mem_range.1 hk)
        cases pick.symm.trans pick'
        cases hy.symm.trans hy'
        simpa only [word, hx, hy] using same y k j w i (List.mem_range.1 hi)
    rcases List.mem_append.1 hl with h | h
    · exact part _ _ _ RecAt.head (fun _ _ _ w => w.1) h
    · exact part _ _ _ RecAt.lat (fun _ _ _ w => w.2) h

/-! ### The places are distinct and below the run's length -/

theorem pairs_place {p n : Nat} {a b : Cell} : ∀ l ∈ pairs p a b n, p ≤ l.place ∧ l.place < p + n := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  have := List.mem_range.1 hi
  show p ≤ p + i ∧ p + i < p + n
  omega

theorem pairs_sorted (p : Nat) (a b : Cell) (n : Nat) : (pairs p a b n).Pairwise (·.place < ·.place) :=
  List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h p)

/-- Consecutive runs of sorted places, each inside its own window, are sorted. -/
theorem windows_sorted {f : Nat → List Link} {lo : Nat → Nat} (n : Nat)
    (inside : ∀ k, k < n → ∀ l ∈ f k, lo k ≤ l.place ∧ l.place < lo (k + 1)) (mono : ∀ k, lo k ≤ lo (k + 1))
    (each : ∀ k, k < n → (f k).Pairwise (·.place < ·.place)) :
    ((List.range n).flatMap f).Pairwise (·.place < ·.place) ∧
      ∀ l ∈ (List.range n).flatMap f, lo 0 ≤ l.place ∧ l.place < lo n := by
  have up : ∀ a d, lo a ≤ lo (a + d) := by
    intro a d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (mono _)
  have le : ∀ {a b}, a ≤ b → lo a ≤ lo b := fun {a b} h => by
    rw [show b = a + (b - a) by omega]; exact up _ _
  constructor
  · rw [List.pairwise_flatMap]
    refine ⟨fun k hk => each k (List.mem_range.1 hk), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb lt x hx y hy
    have h1 := (inside a (List.mem_range.1 ha) x hx).2
    have h2 := (inside b (List.mem_range.1 hb) y hy).1
    have := le (show a + 1 ≤ b from lt)
    omega
  · intro l hl
    obtain ⟨k, hk, hl⟩ := List.mem_flatMap.1 hl
    have hk := List.mem_range.1 hk
    have h := inside k hk l hl
    have := le (Nat.zero_le k)
    have := le (show k + 1 ≤ n from hk)
    omega

theorem arrayLinks_sorted (xs : List Reading) (t : Nat) (x : Reading) {place stride len : Nat} (at_ : RecAt → Nat)
    (fit : len ≤ stride) :
    (arrayLinks xs t x place stride len at_).Pairwise (·.place < ·.place) ∧
      ∀ l ∈ arrayLinks xs t x place stride len at_, place ≤ l.place ∧ l.place < place + stride * x.shape.reads := by
  refine windows_sorted (lo := fun k => place + stride * k) x.shape.reads (fun k _ l hl => ?_)
    (fun k => Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ k)) _) fun k _ => ?_
  · split at hl
    · cases hl
    · have := pairs_place l hl
      show _ ∧ l.place < place + stride * (k + 1)
      rw [Nat.mul_succ]; omega
  · split
    · exact .nil
    · exact pairs_sorted _ _ _ _

theorem stepLinks_sorted (xs : List Reading) (t : Nat) :
    (stepLinks xs t).Pairwise (·.place < ·.place) ∧
      ∀ l ∈ stepLinks xs t, offset xs t ≤ l.place ∧ l.place < offset xs (t + 1) := by
  unfold stepLinks
  cases hx : xs[t]? with
  | none => exact ⟨.nil, fun _ h => absurd h List.not_mem_nil⟩
  | some x =>
    obtain ⟨s1, b1⟩ := arrayLinks_sorted xs t x (place := offset xs t) RecAt.head (show recordWords ≤ headWords by decide)
    obtain ⟨s2, b2⟩ := arrayLinks_sorted xs t x (place := offset xs t + headWords * x.shape.reads) RecAt.lat
      (Nat.le_refl latWords)
    have step : offset xs (t + 1) = offset xs t + headWords * x.shape.reads + latWords * x.shape.reads := by
      simp only [offset, hx, Option.map_some, Option.getD_some, Nat.add_mul, Nat.add_assoc]
    refine ⟨List.pairwise_append.2 ⟨s1, s2, fun a ha b hb => ?_⟩, fun l hl => ?_⟩
    · have := b1 a ha; have := b2 b hb; omega
    · rw [step]
      rcases List.mem_append.1 hl with h | h
      · have := b1 l h; omega
      · have := b2 l h; omega

theorem links_sorted (xs : List Reading) :
    (links xs).Pairwise (·.place < ·.place) ∧ ∀ l ∈ links xs, l.place < runLength xs := by
  obtain ⟨s, b⟩ := windows_sorted (f := stepLinks xs) (lo := offset xs) xs.length
    (fun t _ => (stepLinks_sorted xs t).2) (fun t => Nat.le_add_right _ _) fun t _ => (stepLinks_sorted xs t).1
  exact ⟨s, fun l hl => (b l hl).2⟩

/-- Both ends of a link are words of steps of the span. -/
theorem links_cells {xs : List Reading} {l : Link} (h : l ∈ links xs) : l.read.1 < xs.length ∧ l.wrote.1 < xs.length := by
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
  have ht := List.mem_range.1 ht
  have arr : ∀ {x place stride len at_}, l ∈ arrayLinks xs t x place stride len at_ →
      l.read.1 < xs.length ∧ l.wrote.1 < xs.length := by
    intro x place stride len at_ h
    obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
    split at h
    · cases h
    · rename_i s j y e
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
      obtain ⟨back, _, _, _, rfl, _, _⟩ := source_some e
      exact ⟨ht, show t - back < xs.length by omega⟩
  unfold stepLinks at h
  split at h
  · cases h
  · rcases List.mem_append.1 h with h | h <;> exact arr h

/-! ## The sums -/

variable {R : Type}

/-- `r ^ place` times the difference of the ends, over the links. -/
def spread [CommRingOps R] (d : Link → R) (r : R) : List Link → R
  | [] => zero
  | l :: ls => add (mul (pw r l.place) (d l)) (spread d r ls)

/-- The coefficient of `r ^ p`: the difference of the ends at place `p`. -/
def coefficient [CommRingOps R] (d : Link → R) : List Link → Nat → R
  | [], _ => zero
  | l :: ls, p => add (if l.place = p then d l else zero) (coefficient d ls p)

section Algebra

variable [LawfulIntegralDomain R]

theorem spread_eq (d : Link → R) (r : R) (n : Nat) : ∀ ls : List Link, (∀ l ∈ ls, l.place < n) →
    spread d r ls = SpanRlc.rlc (window (coefficient d ls) 0 n) r
  | ls, h => by
    have e := window_sum (coefficient d ls) r n 0 n (by omega)
    have one' : mul (pw r 0) (SpanRlc.rlc (window (coefficient d ls) 0 n) r) =
        SpanRlc.rlc (window (coefficient d ls) 0 n) r := by
      show mul one _ = _; field_alg
    rw [← one', ← e]
    clear one' e
    unfold claimSum
    induction ls with
    | nil =>
      show zero = _
      rw [lsum_congr _ (fun _ => zero) n fun p _ => ?_, lsum_zero]
      show (if _ then mul (pw r p) zero else zero) = zero
      split
      · field_alg
      · rfl
    | cons l ls ih =>
      have hl := h l List.mem_cons_self
      rw [spread, ih fun x hx => h x (List.mem_cons_of_mem _ hx),
        ← lsum_point (mul (pw r l.place) (d l)) l.place n hl, ← lsum_add]
      refine lsum_congr _ _ n fun p hp => ?_
      have g : 0 ≤ p ∧ p < 0 + n := by omega
      simp only [g, and_self, ite_true, coefficient]
      by_cases e : p = l.place
      · subst e; simp only [ite_true]; field_alg
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; field_alg

/-- A link's difference is the coefficient at its place, when the places are distinct. -/
theorem coefficient_at (d : Link → R) : ∀ {ls : List Link}, ls.Pairwise (·.place < ·.place) → ∀ l ∈ ls,
    coefficient d ls l.place = d l
  | a :: ls, s, l, hl => by
    have none : ∀ (ls : List Link) p, (∀ x ∈ ls, x.place ≠ p) → coefficient d ls p = zero := by
      intro ls p
      induction ls with
      | nil => intro _; rfl
      | cons x ls ih =>
        intro h
        rw [coefficient, ih fun y hy => h y (List.mem_cons_of_mem _ hy), ite_eq_right (h x List.mem_cons_self)]
        field_alg
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 s
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [coefficient, none ls _ fun x hx => Nat.ne_of_gt (first x hx), ite_eq_left rfl]; field_alg
    · rw [coefficient, coefficient_at d rest l hl, ite_eq_right (Nat.ne_of_lt (first l hl))]; field_alg

theorem window_get {α : Type} (F : Nat → α) : ∀ (n s i : Nat), i < n → F (s + i) ∈ window F s n
  | n + 1, s, 0, _ => List.mem_cons_self
  | n + 1, s, i + 1, h => List.mem_cons_of_mem _ (by
      have := window_get F n (s + 1) i (by omega)
      rwa [show s + 1 + i = s + (i + 1) by omega] at this)

theorem window_length {α : Type} (F : Nat → α) : ∀ n s, (window F s n).length = n
  | 0, _ => rfl
  | n + 1, s => by rw [window, List.length_cons, window_length F n]

theorem pw_eq_zero {r : R} : ∀ {n : Nat}, pw r n = zero → r = zero
  | 0, h => by
    have e : r = mul r (pw r 0) := by show r = mul r one; field_alg
    rw [e, h]; field_alg
  | n + 1, h => ((LawfulIntegralDomain.mul_eq_zero_iff _ _).1 h).elim id pw_eq_zero

/-! ### What each step answers for -/

/-- The weight of a word of a step's table: `r ^ (lift + place)` for each link it is an end of. -/
def weight (lift : Nat) (r : R) : List Link → Cell → R
  | [], _ => zero
  | l :: ls, c => add (add (if l.read = c then pw r (lift + l.place) else zero)
      (if l.wrote = c then pw r (lift + l.place) else zero)) (weight lift r ls c)

/-- The words of a step's table its sum-check runs over: `2 ^ vars` of them from `start`. -/
structure Block where
  start : Nat
  vars : Nat

/-- The blocks hold every word of a read record and of a record read. -/
def Covers (block : Nat → Block) (ls : List Link) : Prop :=
  ∀ l ∈ ls, ∀ c ∈ [l.read, l.wrote],
    (block c.1).start ≤ c.2 ∧ c.2 < (block c.1).start + 2 ^ (block c.1).vars

/-- The same aligned window as `Block::around(lo, hi + 1)`, with inclusive
endpoints. The highest bit on which they differ is the last bit to vary. -/
def Block.around (lo hi : Nat) : Block :=
  let d := lo ^^^ hi
  let n := if d = 0 then 0 else d.log2 + 1
  ⟨2 ^ n * (lo / 2 ^ n), n⟩

theorem Block.around_mem {lo hi w : Nat} (lower : lo ≤ w) (upper : w ≤ hi) :
    (Block.around lo hi).start ≤ w ∧ w < (Block.around lo hi).start + 2 ^ (Block.around lo hi).vars := by
  let n := if lo ^^^ hi = 0 then 0 else (lo ^^^ hi).log2 + 1
  have small : lo ^^^ hi < 2 ^ n := by
    unfold n
    split
    · next h => rw [h]; decide
    · exact Nat.lt_log2_self
  have common : lo / 2 ^ n = hi / 2 ^ n := by
    have zero : (lo ^^^ hi) >>> n = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
    rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at zero
    have h := congrArg (fun x : Nat => x ^^^ (hi / 2 ^ n)) zero
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h
  change 2 ^ n * (lo / 2 ^ n) ≤ w ∧ w < 2 ^ n * (lo / 2 ^ n) + 2 ^ n
  refine ⟨Nat.le_trans (Nat.mul_div_le _ _) lower, ?_⟩
  rw [common]
  have := Nat.div_add_mod hi (2 ^ n)
  have := Nat.mod_lt hi (Nat.two_pow_pos n)
  omega

/-- Enumerating the ends of the unrolled bands retains their extrema.
A step with no ends contributes no weight, so its default block is immaterial. -/
def seamBlock (ls : List Link) (s : Nat) : Block :=
  let addrs := ((ls.flatMap fun l => [l.read, l.wrote]).filter fun c => c.1 == s).map Prod.snd
  Block.around (addrs.min?.getD 0) (addrs.max?.getD 0)

theorem seamBlock_covers (ls : List Link) : Covers (seamBlock ls) ls := by
  intro l hl c hc
  have mem : c.2 ∈ ((ls.flatMap fun x => [x.read, x.wrote]).filter fun y => y.1 == c.1).map Prod.snd :=
    List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨l, hl, hc⟩, by simp⟩, rfl⟩
  exact Block.around_mem (List.min?_getD_le_of_mem mem) (List.le_max?_getD_of_mem mem)

/-- Step `s`'s true sum: its block's words, each with its weight. -/
def stepSum (value : Cell → R) (block : Nat → Block) (lift : Nat) (r : R) (ls : List Link) (s : Nat) : R :=
  sumTo (fun y => mul (weight lift r ls (s, (block s).start + y)) (value (s, (block s).start + y))) (2 ^ (block s).vars)

theorem sumTo_plus (f g : Nat → R) : ∀ n, sumTo (fun i => add (f i) (g i)) n = add (sumTo f n) (sumTo g n)
  | 0 => by show (zero : R) = add zero zero; field_alg
  | n + 1 => by
    show add (sumTo (fun i => add (f i) (g i)) n) (add (f n) (g n)) = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_plus f g n]; field_alg

theorem sumTo_at (c : R) (k : Nat) : ∀ n, sumTo (fun i => if i = k then c else zero) n = if k < n then c else zero
  | 0 => rfl
  | n + 1 => by
    show add (sumTo (fun i => if i = k then c else zero) n) (if n = k then c else zero) = _
    rw [sumTo_at c k n]
    by_cases h : k < n
    · rw [ite_eq_left h, ite_eq_right (show n ≠ k by omega), ite_eq_left (show k < n + 1 by omega)]; field_alg
    · by_cases e : n = k
      · subst e; rw [ite_eq_right h, ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self n)]; field_alg
      · rw [ite_eq_right h, ite_eq_right e, ite_eq_right (show ¬ k < n + 1 by omega)]; field_alg

/-- One end of a link in a step's sum. -/
theorem end_sum (value : Cell → R) (b : Block) (s : Nat) (c : Cell) (v : R)
    (fit : c.1 = s → b.start ≤ c.2 ∧ c.2 < b.start + 2 ^ b.vars) :
    sumTo (fun y => mul (if c = (s, b.start + y) then v else zero) (value (s, b.start + y))) (2 ^ b.vars) =
      if s = c.1 then mul v (value c) else zero := by
  obtain ⟨t, a⟩ := c
  by_cases h : s = t
  · subst h
    obtain ⟨lo, hi⟩ := fit rfl
    rw [sumTo_congr (g := fun y => if y = a - b.start then mul v (value (s, a)) else zero) _ fun y _ => ?_, sumTo_at,
      ite_eq_left (show a - b.start < 2 ^ b.vars by simp only at lo hi; omega), ite_eq_left rfl]
    simp only at lo hi
    by_cases e : y = a - b.start
    · subst e
      have e' : b.start + (a - b.start) = a := by omega
      rw [e', ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right (show ¬ (s, a) = (s, b.start + y) from fun h => e (by cases h; omega))]
      field_alg
  · rw [ite_eq_right h]
    refine sumTo_eq_zero _ fun y _ => ?_
    rw [ite_eq_right (show ¬ (t, a) = (s, b.start + y) from fun e => h (by cases e; rfl))]
    field_alg

theorem stepSum_cons (value : Cell → R) (block : Nat → Block) (lift : Nat) (r : R) (l : Link) (ls : List Link)
    (cov : Covers block (l :: ls)) (s : Nat) :
    stepSum value block lift r (l :: ls) s =
      add (add (if s = l.read.1 then mul (pw r (lift + l.place)) (value l.read) else zero)
        (if s = l.wrote.1 then mul (pw r (lift + l.place)) (value l.wrote) else zero))
        (stepSum value block lift r ls s) := by
  have fit : ∀ c ∈ [l.read, l.wrote], c.1 = s → (block s).start ≤ c.2 ∧ c.2 < (block s).start + 2 ^ (block s).vars := by
    rintro c hc rfl; exact cov l List.mem_cons_self c hc
  rw [← end_sum value (block s) s l.read _ (fit _ (by simp)), ← end_sum value (block s) s l.wrote _ (fit _ (by simp)),
    stepSum, stepSum, ← sumTo_plus, ← sumTo_plus]
  refine sumTo_congr _ fun y _ => ?_
  rw [weight]; field_alg

/-- **The true sums add to the difference of the two runs**, in characteristic 2, where the ends of a link
are added and subtracted alike. -/
theorem stepSums_total (two : ∀ x : R, add x x = zero) (value : Cell → R) (block : Nat → Block) (lift : Nat) (r : R)
    (steps : Nat) : ∀ ls : List Link, Covers block ls → (∀ l ∈ ls, l.read.1 < steps ∧ l.wrote.1 < steps) →
      sumTo (stepSum value block lift r ls) steps =
        mul (pw r lift) (spread (fun l => sub (value l.read) (value l.wrote)) r ls)
  | [], _, _ => by
    rw [sumTo_eq_zero _ fun s _ => ?_]
    · show zero = mul _ zero; field_alg
    · exact sumTo_eq_zero _ fun y _ => by show mul zero _ = zero; field_alg
  | l :: ls, cov, cells => by
    obtain ⟨h1, h2⟩ := cells l List.mem_cons_self
    have ih := stepSums_total two value block lift r steps ls (fun x hx => cov x (List.mem_cons_of_mem _ hx))
      fun x hx => cells x (List.mem_cons_of_mem _ hx)
    rw [sumTo_congr _ fun s _ => stepSum_cons value block lift r l ls cov s, sumTo_plus, sumTo_plus, sumTo_at, sumTo_at,
      ite_eq_left h1, ite_eq_left h2, ih, spread, pw_add]
    have minus : ∀ x y : R, sub x y = add x y := by
      intro x y
      have h : sub x y = add (sub x y) (add y y) := by rw [two]; field_alg
      rw [h]; field_alg
    rw [minus]; field_alg

end Algebra

/-! ## Soundness -/

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The difference of the two runs, place by place: what was read less what was written, as field elements. -/
def difference (embed : Word → R) (xs : List Reading) : List R :=
  window (coefficient (fun l => sub (embed (word xs l.read)) (embed (word xs l.wrote))) (links xs)) 0 (runLength xs)

omit [DecidableEq R] in
theorem difference_length (embed : Word → R) (xs : List Reading) : (difference embed xs).length = runLength xs :=
  window_length _ _ _

omit [DecidableEq R] in
/-- A span that is not seamed has a nonzero difference. -/
theorem difference_ne (embed : Word → R) (inj : Function.Injective embed) {xs : List Reading}
    (picks : picksOk xs = true) (bad : ¬ Seamed xs) : ∃ c ∈ difference embed xs, c ≠ zero := by
  refine Classical.byContradiction fun all => bad (seamed_of_links picks fun l hl => ?_)
  obtain ⟨sorted, below⟩ := links_sorted xs
  have at_ := coefficient_at (fun l => sub (embed (word xs l.read)) (embed (word xs l.wrote))) sorted l hl
  have mem := window_get (coefficient (fun l => sub (embed (word xs l.read)) (embed (word xs l.wrote))) (links xs))
    (runLength xs) 0 l.place (below l hl)
  rw [Nat.zero_add, at_] at mem
  exact inj (eq_of_sub_eq_zero (Classical.byContradiction fun ne => all ⟨_, mem, ne⟩))

/-- The step sums of a span's words. -/
abbrev trueSum (embed : Word → R) (xs : List Reading) (block : Nat → Block) (lift : Nat) (r : R) (s : Nat) : R :=
  stepSum (fun c => embed (word xs c)) block lift r (links xs) s

omit [DecidableEq R] in
/-- The challenges at which the true sums of a span add to zero: the roots of the difference, and zero. -/
theorem total_zero_iff (two : ∀ x : R, add x x = zero) (embed : Word → R) {xs : List Reading} {block : Nat → Block}
    (cov : Covers block (links xs)) (lift : Nat) (r : R) (h : sumTo (trueSum embed xs block lift r) xs.length = zero) :
    r = zero ∨ SpanRlc.rlc (difference embed xs) r = zero := by
  rw [stepSums_total two _ block lift r _ _ cov fun l hl => links_cells hl, spread_eq _ r (runLength xs) _ (links_sorted xs).2] at h
  exact ((LawfulIntegralDomain.mul_eq_zero_iff _ _).1 h).imp_left pw_eq_zero

omit [LawfulIntegralDomain R] [DecidableEq R] in
/-- What `p` picks is picked by `q`, or by `e` among the rest. -/
theorem count_split (p q e : R → Bool) (h : ∀ r, p r = true → q r = true ∨ e r = true) : ∀ S : List R,
    (S.filter p).length ≤ (S.filter q).length + ((S.filter fun r => !q r).filter e).length
  | [] => Nat.zero_le _
  | r :: S => by
    have ih := count_split p q e h S
    have hr := h r
    cases hp : p r <;> cases hq : q r <;> cases he : e r <;>
      simp only [hp, hq, he, Bool.false_eq_true, or_false, or_true, or_self, imp_self, forall_const,
        List.filter_cons, ite_true, ite_false, Bool.not_true, Bool.not_false, List.length_cons] at hr ⊢ <;> omega

/-- **One challenge catches a changed record.** If some record a step reads is not, word for word, the one its
shape names, then of any distinct challenges at most `runLength xs`, 320 for each record read, make the true
sums add to zero. -/
theorem seam_roots_le (two : ∀ x : R, add x x = zero) (embed : Word → R) (inj : Function.Injective embed)
    {xs : List Reading} (picks : picksOk xs = true) {block : Nat → Block} (cov : Covers block (links xs)) (lift : Nat)
    (bad : ¬ Seamed xs) (S : List R) (hS : S.Nodup) :
    (S.filter fun r => decide (sumTo (trueSum embed xs block lift r) xs.length = zero)).length ≤ runLength xs := by
  have ne := difference_ne embed inj picks bad
  obtain ⟨n, hn⟩ : ∃ n, runLength xs = n + 1 := by
    obtain ⟨c, hc, _⟩ := ne
    have := List.length_pos_of_mem hc
    rw [difference_length] at this
    exact ⟨runLength xs - 1, by omega⟩
  have roots := schwartzZippel_roots_le_deg n ⟨difference embed xs⟩ (S.filter fun r => decide (r ≠ zero))
    (hS.sublist List.filter_sublist) (by show (difference embed xs).length ≤ _; rw [difference_length, hn]; omega) ne
  -- Split the challenges at zero.
  have zeros : (S.filter fun r => decide (r = zero)).length ≤ 1 := by
    have nd := hS.sublist (List.filter_sublist (p := fun r => decide (r = zero)))
    match h : S.filter fun r => decide (r = zero) with
    | [] => exact Nat.zero_le _
    | [_] => exact Nat.le_refl _
    | a :: b :: rest =>
      rw [h] at nd
      have ha : a ∈ S.filter fun r => decide (r = zero) := by rw [h]; exact List.mem_cons_self
      have hb : b ∈ S.filter fun r => decide (r = zero) := by rw [h]; simp
      have ea := of_decide_eq_true (List.mem_filter.1 ha).2
      have eb := of_decide_eq_true (List.mem_filter.1 hb).2
      exact absurd (List.mem_cons_self (a := b) (l := rest)) (ea.trans eb.symm ▸ (List.pairwise_cons.1 nd).1 |> fun f m => f b m rfl)
  have := count_split (fun r => decide (sumTo (trueSum embed xs block lift r) xs.length = zero)) (fun r => decide (r = zero))
    (fun r => decide ((⟨difference embed xs⟩ : UniPoly R).eval r = zero)) (fun r h => by
      rcases total_zero_iff two embed cov lift r (of_decide_eq_true h) with z | z
      · exact .inl (decide_eq_true z)
      · exact .inr (decide_eq_true z)) S
  have e : (S.filter fun r => !decide (r = zero)) = S.filter fun r => decide (r ≠ zero) :=
    List.filter_congr fun r _ => by simp
  rw [e] at this
  omega

omit [DecidableEq R] in
/-- **A seamed span's sums add to zero**, at every challenge: the honest claims pass the verifier's first check. -/
theorem seamed_total (two : ∀ x : R, add x x = zero) (embed : Word → R) {xs : List Reading} {block : Nat → Block}
    (cov : Covers block (links xs)) (seam : Seamed xs) (lift : Nat) (r : R) :
    sumTo (trueSum embed xs block lift r) xs.length = zero := by
  rw [stepSums_total two _ block lift r _ _ cov fun l hl => links_cells hl]
  have none : ∀ ls : List Link, (∀ l ∈ ls, word xs l.read = word xs l.wrote) →
      spread (fun l => sub (embed (word xs l.read)) (embed (word xs l.wrote))) r ls = zero := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons l ls ih =>
      intro h
      rw [spread, ih fun x hx => h x (List.mem_cons_of_mem _ hx), h l List.mem_cons_self, sub_self]; field_alg
  rw [none _ (links_of_seamed seam)]; field_alg

/-- What the verifier of the seam accepts at the challenge `r`: claimed sums that add to zero, and for each
step a sum-check of degree 2 from its claim to the product of the weight's extension, which it computes, and
the committed words', which the step's bank proof opens. -/
structure Accepts (embed : Word → R) (xs : List Reading) (block : Nat → Block) (lift : Nat) (r : R)
    (claims : Nat → R) (rounds : Nat → List R → UniPoly R) (points : Nat → List R) : Prop where
  total : sumTo claims xs.length = zero
  ends : ∀ s, s < xs.length →
    scRun (rounds s) (fun _ => 2) [] (claims s) (points s) =
      some (mul (mle (fun y => weight lift r (links xs) (s, (block s).start + y)) (points s))
        (mle (fun y => embed (word xs (s, (block s).start + y))) (points s)))

/-- **A false claim rarely survives its sum-check**: of the points `S ^ k`, `k` the variables of the step's
block, at most `2 k |S| ^ (k - 1)` end at the committed words' value. -/
theorem claim_false_le (embed : Word → R) (xs : List Reading) (block : Nat → Block) (lift : Nat) (r : R) (s : Nat)
    (S : List R) (hS : S.Nodup) (rounds : List R → UniPoly R) (claim : R) (wrong : claim ≠ trueSum embed xs block lift r s) :
    ((tuples S (block s).vars).filter fun ρ => decide (scRun rounds (fun _ => 2) [] claim ρ =
        some (mul (mle (fun y => weight lift r (links xs) (s, (block s).start + y)) ρ)
          (mle (fun y => embed (word xs (s, (block s).start + y))) ρ)))).length * S.length ≤
      (2 * (block s).vars) * S.length ^ (block s).vars :=
  Dsig.Spine.HonestRounds.honest_sumcheck_sound S hS _ _ _ rounds claim wrong

/-- **The seam is sound.** When the verifier accepts, every record a step of the span reads is the one its
shape names, word for word; or the challenge is zero or a root of the nonzero difference of the two runs, a
polynomial of `runLength xs` coefficients (`seam_roots_le`); or some step's sum-check ended at
the committed words' value from a claim that is not its sum (`claim_false_le`). -/
theorem spanSeam_sound (two : ∀ x : R, add x x = zero) (embed : Word → R) (inj : Function.Injective embed)
    {xs : List Reading} (picks : picksOk xs = true) {block : Nat → Block} (cov : Covers block (links xs)) {lift : Nat} {r : R}
    {claims : Nat → R} {rounds : Nat → List R → UniPoly R} {points : Nat → List R}
    (acc : Accepts embed xs block lift r claims rounds points) :
    Seamed xs ∨
      ((∃ c ∈ difference embed xs, c ≠ zero) ∧ (r = zero ∨ SpanRlc.rlc (difference embed xs) r = zero)) ∨
      ∃ s, s < xs.length ∧ claims s ≠ trueSum embed xs block lift r s ∧
        scRun (rounds s) (fun _ => 2) [] (claims s) (points s) =
          some (mul (mle (fun y => weight lift r (links xs) (s, (block s).start + y)) (points s))
            (mle (fun y => embed (word xs (s, (block s).start + y))) (points s))) := by
  by_cases seam : Seamed xs
  · exact .inl seam
  by_cases true_ : ∀ s, s < xs.length → claims s = trueSum embed xs block lift r s
  · refine .inr (.inl ⟨difference_ne embed inj picks seam, total_zero_iff two embed cov lift r ?_⟩)
    rw [← sumTo_congr _ true_]; exact acc.total
  · obtain ⟨s, h⟩ := Classical.not_forall.1 true_
    obtain ⟨lt, ne⟩ := Classical.not_imp.1 h
    exact .inr (.inr ⟨s, lt, ne, acc.ends s lt⟩)

end Sound

/-! ## Over the channel's field -/

open Dsig.BinField in
/-- A committed word as the element of `GF(2^320)` the opening reads it as. -/
def ofWord (x : Word) : BinExt320 := binNode x.toNat

theorem ofWord_injective : Function.Injective ofWord := fun a b h =>
  BitVec.eq_of_toNat_eq (binNode_inj a.isLt b.isLt h)

open Dsig.BinField in
theorem two_zero (x : BinExt320) : add x x = zero := by
  have h : add (one : BinExt320) one = zero := binExt_char2
  rw [← LawfulCommRing.mul_one x, ← LawfulCommRing.left_distrib, h, LawfulCommRing.mul_zero]

open Dsig.BinField in
/-- The seam's challenge is drawn from all of `GF(2^320)`: at most `runLength xs` of its `2 ^ 320` values pass a
span that is not seamed. -/
theorem seam_roots_le_binExt320 {xs : List Reading} (picks : picksOk xs = true) {block : Nat → Block}
    (cov : Covers block (links xs)) (lift : Nat) (bad : ¬ Seamed xs) :
    BinExt320.elems.length = 2 ^ 320 ∧
      (BinExt320.elems.filter fun r => decide (sumTo (trueSum ofWord xs block lift r) xs.length = zero)).length ≤ runLength xs :=
  ⟨BinExt320.length_elems, seam_roots_le two_zero ofWord ofWord_injective picks cov lift bad _ BinExt320.nodup_elems⟩

open Dsig.BinField in
/-- What an accepting seam leaves open: a challenge in the root set, or a sum-check that ended true from a
false claim. -/
def Escapes (xs : List Reading) (block : Nat → Block) (lift : Nat) (r : BinExt320)
    (claims : Nat → BinExt320) (rounds : Nat → List BinExt320 → UniPoly BinExt320) (points : Nat → List BinExt320) : Prop :=
  ((∃ c ∈ difference ofWord xs, c ≠ zero) ∧ (r = zero ∨ SpanRlc.rlc (difference ofWord xs) r = zero)) ∨
    ∃ s, s < xs.length ∧ claims s ≠ trueSum ofWord xs block lift r s ∧
      scRun (rounds s) (fun _ => 2) [] (claims s) (points s) =
        some (mul (mle (fun y => weight lift r (links xs) (s, (block s).start + y)) (points s))
          (mle (fun y => ofWord (word xs (s, (block s).start + y))) (points s)))

open Dsig.BinField in
theorem seamed_of_accepts {xs : List Reading} (picks : picksOk xs = true) {block : Nat → Block}
    (cov : Covers block (links xs)) {lift : Nat} {r : BinExt320} {claims : Nat → BinExt320}
    {rounds : Nat → List BinExt320 → UniPoly BinExt320} {points : Nat → List BinExt320}
    (acc : Accepts ofWord xs block lift r claims rounds points) :
    Seamed xs ∨ Escapes xs block lift r claims rounds points :=
  spanSeam_sound two_zero ofWord ofWord_injective picks cov acc

open Dsig.BinField Solana.SpanReceipt Solana.SlotReceipt in
/-- **`receive_span_sound` from the seam's own run.** As there, with `Seamed` no longer assumed: the seam's
verifier accepted (`picks`, `cov`, `acc`), and what is left beside the conclusion is `Escapes`. -/
theorem receive_span_accepted (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SpanReceipt} {st : SpanStatement}
    (ok : receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.tip.payload
      (Consensus.keyTable (Votor.ranks h.schedule) r.tip.cert.notar.bits) st.tip.signature)
    {steps : List Reading} (banks : ∀ x ∈ steps, x.Ok) (pubs : steps.map (·.pubIo) = st.pubIos)
    (picks : picksOk steps = true) {block : Nat → Block} (cov : Covers block (links steps)) {lift : Nat} {q : BinExt320}
    {claims : Nat → BinExt320} {rounds : Nat → List BinExt320 → UniPoly BinExt320} {points : Nat → List BinExt320}
    (acc : Accepts ofWord steps block lift q claims rounds points) :
    Escapes steps block lift q claims rounds points ∨
      (Votor.receive (AlpenglowBlock.runChecks r.tip.opening) h.schedule [] r.tip.cert ⟨st.tip.target, 0⟩ =
          some st.tip.target ∧
        (Dsig.CollisionIn PanZk.Passkey.sha256 (steps.flatMap BankKey.Reading.seamInputs) ∨
          ∃ (inner : Solana.SlotReceipt.Bytes) (s0 s : Chain.State) (bs : List Root.Block),
          bs.length = r.links.length + 1 ∧
          Chain.OpensWith ⟨h.parent, st.tip.target.slot⟩ inner s0 ∧ Root.Chain s0 bs s ∧
          s.hash = PanZk.Passkey.beBytes 32 st.tip.target.bank ∧
          Paired (fun (b : Root.Block) (x : Solana.SlotReceipt.Bytes × List PanZk.Solana.Poh.Entry) =>
            PanZk.Solana.Poh.Gives .alpenglow x.1 x.2 b.last b.signatures) bs (st.slots h.parentLast))) := by
  rcases seamed_of_accepts picks cov acc with seam | esc
  · exact .inr (receive_span_sound hE ok cert banks seam pubs)
  · exact .inl esc

open Dsig.BinField Solana.SpanReceipt Solana.SlotReceipt in
/-- Receipt soundness for the blocks chosen from the span's actual link addresses.
The opening and escape events refer to those same blocks. -/
theorem receive_span_layout (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SpanReceipt} {st : SpanStatement}
    (ok : receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.tip.payload
      (Consensus.keyTable (Votor.ranks h.schedule) r.tip.cert.notar.bits) st.tip.signature)
    {steps : List Reading} (banks : ∀ x ∈ steps, x.Ok) (pubs : steps.map (·.pubIo) = st.pubIos)
    (picks : picksOk steps = true) {lift : Nat} {q : BinExt320}
    {claims : Nat → BinExt320} {rounds : Nat → List BinExt320 → UniPoly BinExt320} {points : Nat → List BinExt320}
    (acc : Accepts ofWord steps (seamBlock (links steps)) lift q claims rounds points) :
    Escapes steps (seamBlock (links steps)) lift q claims rounds points ∨
      (Votor.receive (AlpenglowBlock.runChecks r.tip.opening) h.schedule [] r.tip.cert ⟨st.tip.target, 0⟩ =
          some st.tip.target ∧
        (Dsig.CollisionIn PanZk.Passkey.sha256 (steps.flatMap BankKey.Reading.seamInputs) ∨
          ∃ (inner : Solana.SlotReceipt.Bytes) (s0 s : Chain.State) (bs : List Root.Block),
          bs.length = r.links.length + 1 ∧
          Chain.OpensWith ⟨h.parent, st.tip.target.slot⟩ inner s0 ∧ Root.Chain s0 bs s ∧
          s.hash = PanZk.Passkey.beBytes 32 st.tip.target.bank ∧
          Paired (fun (b : Root.Block) (x : Solana.SlotReceipt.Bytes × List PanZk.Solana.Poh.Entry) =>
            PanZk.Solana.Poh.Gives .alpenglow x.1 x.2 b.last b.signatures) bs (st.slots h.parentLast))) :=
  receive_span_accepted hE ok cert banks pubs picks (seamBlock_covers _) acc

#assert_std_axioms seamed_of_links links_sorted stepSums_total seamed_total seam_roots_le claim_false_le spanSeam_sound
  seam_roots_le_binExt320 receive_span_accepted

end Solana.SpanSeamSound
