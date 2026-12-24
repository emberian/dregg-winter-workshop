-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DispatchPlan

/-!
# Values in pieces among custodians

`N` custodians, any `t` of whom are enough. Each provider writes each of its values as a sum of random pieces, modulo `2 ^ 64`: one piece for each set of `t - 1`
custodians, held by all the *others*. The pieces' digests are public. What a clearing needs is the sum of each piece over the providers, and one custodian who
holds that piece can show it alone, by a proof. No custodian multiplies anything, or waits for another.

* `any_t_have_all`, `cleared_by_any_t`: any `t` of them hold every piece between them. So when `t` of them do their part, there is an answer for every piece that
  a receiver takes, whatever the other `N - t` send or do not send. That is so for every `t` and `N`: a wrong answer is one that has no proof, so none has
  to be corrected, or outvoted.
* `fewer_lack_one`: any fewer lack a piece.
* `fewer_see_nothing`: so whatever plans the providers have, with the same sums, there are as many ways to deal them that fewer than `t` custodians
  see the same of, the public sums included: `turn` is a bijection between the two.
* `seal_hides`: nor do the digests of the pieces they lack say anything, over a random hash, to whoever does not ask it at a salt it has not.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldedDispatch

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## Who holds what -/

/-- The sets of `k` of the numbers below `N`. -/
def choose : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | N + 1, k + 1 => choose N (k + 1) ++ (choose N k).map (· ++ [N])

theorem choose_mem : ∀ {N k : Nat} {A : List Nat}, A ∈ choose N k → A.length = k ∧ ∀ x ∈ A, x < N
  | _, 0, A, h => by
    rw [choose.eq_def] at h
    simp only [List.mem_singleton] at h
    subst h; exact ⟨rfl, nofun⟩
  | 0, _ + 1, A, h => by simp [choose] at h
  | N + 1, k + 1, A, h => by
    simp only [choose, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨A', h, rfl⟩
    · have := choose_mem h
      exact ⟨this.1, fun x hx => by have := this.2 x hx; omega⟩
    · have := choose_mem h
      refine ⟨by simp [this.1], fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · have := this.2 x hx; omega
      · rw [List.mem_singleton.1 hx]; omega

theorem length_le_of_mem : ∀ (l m : List Nat), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, nd, h => by
    have hx := h x List.mem_cons_self
    have nd' := List.nodup_cons.1 nd
    have := length_le_of_mem l (m.erase x) nd'.2 fun y hy =>
      (List.mem_erase_of_ne fun e => nd'.1 (by subst e; exact hy)).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- **No more than `k` of them are inside a set of `k`.** -/
theorem inside_one : ∀ {N k : Nat} {C : List Nat}, k ≤ N → C.Nodup → (∀ x ∈ C, x < N) → C.length ≤ k → ∃ A ∈ choose N k, ∀ x ∈ C, x ∈ A
  | N, 0, C, _, _, _, len => ⟨[], by rw [choose.eq_def]; exact List.mem_singleton.2 rfl, fun x hx => by
      have : C = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact hx⟩
  | 0, _ + 1, _, le, _, _, _ => absurd le (by omega)
  | N + 1, k + 1, C, le, nd, below, len => by
    by_cases last : N ∈ C
    · have len' : (C.erase N).length ≤ k := by rw [List.length_erase_of_mem last]; omega
      obtain ⟨A, hA, sub⟩ := inside_one (N := N) (k := k) (C := C.erase N) (by omega) (nd.erase N)
        (fun x hx => by
          have := below x (List.mem_of_mem_erase hx)
          have ne : x ≠ N := fun e => by subst e; exact (List.Nodup.not_mem_erase nd) hx
          omega) len'
      refine ⟨A ++ [N], by simp only [choose, List.mem_append, List.mem_map]; exact .inr ⟨A, hA, rfl⟩, fun x hx => ?_⟩
      by_cases e : x = N
      · subst e; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · exact List.mem_append_left _ (sub x ((List.mem_erase_of_ne e).2 hx))
    · have below' : ∀ x ∈ C, x < N := fun x hx => by
        have := below x hx
        have ne : x ≠ N := fun e => last (e ▸ hx)
        omega
      by_cases e : k + 1 ≤ N
      · obtain ⟨A, hA, sub⟩ := inside_one e nd below' len
        exact ⟨A, by simp only [choose, List.mem_append]; exact .inl hA, sub⟩
      · have short : C.length ≤ k := by
          have := length_le_of_mem C (List.range N) nd fun x hx => List.mem_range.2 (below' x hx)
          rw [List.length_range] at this; omega
        obtain ⟨A, hA, sub⟩ := inside_one (N := N) (k := k) (by omega) nd below' short
        exact ⟨A ++ [N], by simp only [choose, List.mem_append, List.mem_map]; exact .inr ⟨A, hA, rfl⟩, fun x hx => List.mem_append_left _ (sub x hx)⟩

/-- How many custodians there are, and how many of them are enough. -/
structure Committee where
  t : Nat
  N : Nat
  some_ : 0 < t
  fits : t ≤ N

/-- The sets that lack a piece each. -/
def Committee.pieces (C : Committee) : List (List Nat) := choose C.N (C.t - 1)

/-- Custodian `j` holds piece `a`. -/
def Committee.Holds (C : Committee) (j a : Nat) : Prop := ∃ A, C.pieces[a]? = some A ∧ j ∉ A

/-- **Any `t` custodians hold every piece between them.** -/
theorem any_t_have_all (C : Committee) {who : List Nat} (nd : who.Nodup) (enough : C.t ≤ who.length) {a : Nat} (ha : a < C.pieces.length) :
    ∃ j ∈ who, C.Holds j a := by
  have hA := choose_mem (List.getElem_mem ha)
  refine Classical.byContradiction fun no => ?_
  have all : ∀ x ∈ who, x ∈ C.pieces[a] := fun x hx => Classical.byContradiction fun h =>
    no ⟨x, hx, C.pieces[a], List.getElem?_eq_getElem ha, h⟩
  have := length_le_of_mem who _ nd all
  have := C.some_
  omega

/-- **Fewer lack a piece**, one and the same all of them. -/
theorem fewer_lack_one (C : Committee) {who : List Nat} (nd : who.Nodup) (them : ∀ j ∈ who, j < C.N) (fewer : who.length < C.t) :
    ∃ a < C.pieces.length, ∀ j ∈ who, ¬ C.Holds j a := by
  have := C.fits
  obtain ⟨A, hA, sub⟩ := inside_one (k := C.t - 1) (by omega) nd them (by omega)
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hA
  refine ⟨a, ha, fun j hj ⟨B, hB, out⟩ => out ?_⟩
  rw [show C.pieces[a]? = some (choose C.N (C.t - 1))[a] from List.getElem?_eq_getElem ha] at hB
  cases hB; exact sub j hj

/-- **`t` custodians that do their part clear a cell, whatever the others send.** `sent j a` is what custodian `j` answers for piece `a`, if it answers, and `Takes a`
what the receiver takes of it. When `who` have their pieces and answer for them, every piece has an answer that is taken. -/
theorem cleared_by_any_t {α : Type} (C : Committee) {who : List Nat} (nd : who.Nodup) (enough : C.t ≤ who.length) {sent : Nat → Nat → Option α}
    {Takes : Nat → α → Prop} (work : ∀ j ∈ who, ∀ a, C.Holds j a → ∃ x, sent j a = some x ∧ Takes a x) :
    ∀ a < C.pieces.length, ∃ j x, sent j a = some x ∧ Takes a x := fun _ ha => by
  obtain ⟨j, hj, holds⟩ := any_t_have_all C nd enough ha
  exact ⟨j, work j hj _ holds⟩

/-! ## What they see -/

/-- `f 0 + ... + f (n - 1)`, modulo `2 ^ 64`. -/
def sumW : Nat → (Nat → Word) → Word
  | 0, _ => 0#64
  | n + 1, f => sumW n f + f n

theorem sumW_congr {f g : Nat → Word} : ∀ {n : Nat}, (∀ i < n, f i = g i) → sumW n f = sumW n g
  | 0, _ => rfl
  | n + 1, h => by simp only [sumW]; rw [sumW_congr fun i hi => h i (by omega), h n (by omega)]

theorem sumW_add (f g : Nat → Word) : ∀ n : Nat, sumW n (fun i => f i + g i) = sumW n f + sumW n g
  | 0 => by simp [sumW]
  | n + 1 => by simp only [sumW, sumW_add f g n]; ac_rfl

theorem sumW_zero : ∀ n : Nat, sumW n (fun _ => 0#64) = 0#64
  | 0 => rfl
  | n + 1 => by simp [sumW, sumW_zero n]

theorem sumW_swap (f : Nat → Nat → Word) (m : Nat) : ∀ n : Nat, sumW n (fun i => sumW m (f i)) = sumW m fun j => sumW n fun i => f i j
  | 0 => by simp [sumW, sumW_zero]
  | n + 1 => by simp only [sumW]; rw [sumW_swap f m n, sumW_add]

theorem sumW_single {l : Nat} (x : Word) : ∀ {n : Nat}, l < n → sumW n (fun i => if i = l then x else 0#64) = x
  | n + 1, h => by
    simp only [sumW]
    by_cases e : n = l
    · subst e
      rw [sumW_congr (g := fun _ => 0#64) fun i hi => ite_eq_right (by omega), sumW_zero, ite_eq_left rfl, BitVec.zero_add]
    · rw [sumW_single (n := n) x (by omega), ite_eq_right e, BitVec.add_zero]

/-- A sum of numbers that is below the modulus is the sum modulo it. -/
theorem sumW_toNat {f : Nat → Word} {c : Nat} : ∀ {n : Nat}, (∀ i < n, (f i).toNat ≤ c) → n * c < 2 ^ 64 →
    ((sumW n f).toNat : Int) = PanZk.Bushel.UnimodularClearing.sumGoods n fun i => ((f i).toNat : Int)
  | 0, _, _ => rfl
  | n + 1, h, small => by
    rw [Nat.add_mul, Nat.one_mul] at small
    have ih := sumW_toNat (n := n) (fun i hi => h i (by omega)) (by omega)
    have le := sum_le_const (n := n) (f := fun i => ((f i).toNat : Int)) (c := c) fun i hi => by have := h i (by omega); omega
    have := h n (by omega)
    simp only [sumW, PanZk.Bushel.UnimodularClearing.sumGoods, BitVec.toNat_add]
    rw [← ih] at le ⊢
    rw [← Int.natCast_mul] at le
    rw [Nat.mod_eq_of_lt (by omega), Int.natCast_add]

/-- Value `k` of provider `i`. -/
abbrev Values := Nat → Nat → Word
/-- Piece `a` of value `k` of provider `i`. -/
abbrev Deal := Nat → Nat → Nat → Word

/-- `r` deals the values `v` of `n` providers in `P` pieces. -/
def Deals (P n : Nat) (v : Values) (r : Deal) : Prop := ∀ i < n, ∀ k, sumW P (fun a => r i a k) = v i k

/-- What is made public of a deal: the sum of each piece. -/
def shown (n : Nat) (r : Deal) (a k : Nat) : Word := sumW n fun i => r i a k

/-- **What is public adds up to the values' sums**, and that is all a receiver uses. -/
theorem shown_adds {P n : Nat} {v : Values} {r : Deal} (h : Deals P n v r) (k : Nat) : sumW P (fun a => shown n r a k) = sumW n fun i => v i k := by
  unfold shown
  rw [← sumW_swap (fun i a => r i a k)]
  exact sumW_congr fun i hi => h i hi k

/-- `r` with piece `a` changed by what `v'` has over `v`. -/
def turn (a : Nat) (v v' : Values) (r : Deal) : Deal := fun i b k => if b = a then r i b k + (v' i k - v i k) else r i b k

theorem turn_back (a : Nat) (v v' : Values) (r : Deal) : turn a v' v (turn a v v' r) = r := by
  funext i b k
  by_cases e : b = a
  · simp only [turn, e, ite_true]
    rw [BitVec.add_assoc, BitVec.sub_add_eq_add_sub_aux, BitVec.add_zero]
  · simp only [turn, e, ite_false]
where
  BitVec.sub_add_eq_add_sub_aux {x y : Word} : x - y + (y - x) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt; have := y.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **Fewer than `t` custodians see nothing of a plan.** There is a piece that all of them lack. Whatever other values the providers had, with the same sums, `turn` at that
piece takes the deals of the one to the deals of the other, one to one (`turn_back`), and each keeps all that these custodians hold and all that is made public. So as the
pieces are drawn at random, what they see has one distribution whatever the plans are. -/
theorem fewer_see_nothing (C : Committee) {who : List Nat} (nd : who.Nodup) (them : ∀ j ∈ who, j < C.N) (fewer : who.length < C.t) :
    ∃ a < C.pieces.length, ∀ (n : Nat) (v v' : Values), (∀ k, sumW n (fun i => v i k) = sumW n fun i => v' i k) → ∀ r,
      Deals C.pieces.length n v r → Deals C.pieces.length n v' (turn a v v' r) ∧ turn a v' v (turn a v v' r) = r ∧
        (∀ j ∈ who, ∀ b, C.Holds j b → ∀ i k, turn a v v' r i b k = r i b k) ∧ ∀ b k, shown n (turn a v v' r) b k = shown n r b k := by
  obtain ⟨a, ha, lack⟩ := fewer_lack_one C nd them fewer
  refine ⟨a, ha, fun n v v' same r deals => ⟨fun i hi k => ?_, turn_back a v v' r, fun j hj b holds i k => ?_, fun b k => ?_⟩⟩
  · have cut : (fun b => turn a v v' r i b k) = fun b => r i b k + if b = a then v' i k - v i k else 0#64 := by
      funext b; unfold turn; split <;> simp
    rw [cut, sumW_add, deals i hi k, sumW_single _ ha]
    apply BitVec.eq_of_toNat_eq
    have := (v i k).isLt; have := (v' i k).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub]; omega
  · have ne : b ≠ a := fun e => lack j hj (e ▸ holds)
    simp [turn, ne]
  · by_cases e : b = a
    · subst e
      have cut : (fun i => turn b v v' r i b k) = fun i => r i b k + (v' i k - v i k) := by funext i; simp [turn]
      have diff : ∀ m, sumW m (fun i => v' i k - v i k) + sumW m (fun i => v i k) = sumW m fun i => v' i k := fun m => by
        rw [← sumW_add]
        exact sumW_congr fun i _ => BitVec.sub_add_cancel _ _
      have zero : sumW n (fun i => v' i k - v i k) = 0#64 := by
        have h := diff n
        rw [← same k] at h
        have h' : sumW n (fun i => v' i k - v i k) + sumW n (fun i => v i k) = 0#64 + sumW n fun i => v i k := by rw [h, BitVec.zero_add]
        have e := congrArg (fun z : Word => z - sumW n fun i => v i k) h'
        simp only [BitVec.add_sub_cancel] at e
        exact e
      unfold shown
      rw [cut, sumW_add, zero, BitVec.add_zero]
    · unfold shown
      exact sumW_congr fun i _ => by simp [turn, e]

/-! ## Digests -/

/-- `H` with its values at `x` and `y` exchanged. -/
def exchange {α β : Type} [DecidableEq α] (H : α → β) (x y : α) : α → β := fun z => if z = x then H y else if z = y then H x else H z

/-- Exchanging twice is nothing: it is a bijection of hashes. -/
theorem exchange_twice {α β : Type} [DecidableEq α] (H : α → β) (x y : α) : exchange (exchange H x y) x y = H := by
  funext z
  by_cases hx : z = x
  · subst hx
    by_cases hy : y = z
    · subst hy; simp [exchange]
    · simp [exchange, hy]
  · by_cases hy : z = y
    · subst hy; simp [exchange, hx]
    · simp [exchange, hx, hy]

/-- **A digest says nothing of what is behind a salt.** In a list of messages put `y` where `x` is, neither of which is there otherwise: they have a salt of their own.
The digests are those that the hash with two values exchanged gives of the first list. So over a random hash the two lists look alike to whoever does not ask it at either. -/
theorem seal_hides {α β : Type} [DecidableEq α] (H : α → β) {l r : List α} {x y : α} (hx : x ∉ l ++ r) (hy : y ∉ l ++ r) :
    (l ++ x :: r).map (exchange H x y) = (l ++ y :: r).map H := by
  have other : ∀ z ∈ l ++ r, exchange H x y z = H z := fun z hz => by
    have h₁ : z ≠ x := fun e => hx (e ▸ hz)
    have h₂ : z ≠ y := fun e => hy (e ▸ hz)
    simp [exchange, h₁, h₂]
  simp only [List.map_append, List.map_cons]
  congr 1
  · exact List.map_congr_left fun z hz => other z (List.mem_append_left _ hz)
  · congr 1
    · simp [exchange]
    · exact List.map_congr_left fun z hz => other z (List.mem_append_right _ hz)

/-- Two of three, and three of five: how many pieces there are, and who lacks each. -/
theorem committees_table : (choose 3 1, (choose 5 2).length, (choose 4 0).length, (choose 4 3).length) = ([[0], [1], [2]], 10, 1, 4) := by decide

#assert_std_axioms any_t_have_all fewer_lack_one cleared_by_any_t shown_adds turn_back fewer_see_nothing exchange_twice seal_hides committees_table

end PanZk.Zkvm.SolanaSquared.ShieldedDispatch
