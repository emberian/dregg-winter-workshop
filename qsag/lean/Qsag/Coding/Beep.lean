module
public import Qsag.Math.Counting
public import Qsag.Spec.Algebra
public import Qsag.Math.Tactic.CommRing
import Qsag.Tactic.AssuranceKit

/-!
# BEEP: DEEP sampling with `m` evader replies for list-decodable linear codes

Bloemen and Garreta, *BEEP: IOPPs from list decoding with better elimination of pretenders*
(ePrint `2026/2930`), Section 3. The fold of two words is `u₁ + α u₂`
(`θ₁(α) = 1`, `θ₂(α) = α`, so `a₁ d₂ - a₂ d₁ = 1 ≠ 0`).

* `Pretender`: Definition 3.2. A codeword agreeing with `u₁ + α u₂` on a set `S` of at least
  `n - e` positions over which `(u₁, u₂)` has no correlated agreement. Here `e = ⌊δ n⌋`.
* `beep_line_pretenders_le`: Lemma 3.7. A parameterized line of codewords carries at most
  `e + 1` pretenders.
* `beep_colin_vanishes`: Lemma 3.9. Three consistent points have a colinearity defect that the
  evader maps to zero.
* `beep_heavy_of_bad`: Lemma 3.10. A sample `z` with `t` distinct DEEP-MCA-bad challenges has at
  least `t (t - 1) (t - e - 1)` good triples.
* `beep_heavy_count_le`: double counting (equations (5)–(6)). The number of heavy samples times
  `t (t - 1) (t - e - 1)` is at most `|P|³ E`, where `P` covers every pretender pair and `E`
  bounds the number of samples at which the evader kills a nonzero codeword.
* `beep_theorem_3_4`: Theorem 3.4 with the prover's replies an arbitrary function of the sample,
  and `beep_fold_round`: after a non-heavy sample at `t = e + 2`, at most `e + 1` challenges are
  DEEP-MCA-bad (the fold-round error `(⌊δn⌋ + 1) / |F|`).
* `beep_pretender_pairs_cover` / `beep_pretender_pairs_length_le`: `P` from a list decoder at
  radius `e`, of length at most `|F| · L`.
* `beep_johnson_list_le`: the classical Johnson bound for any code whose distinct codewords agree
  on at most `t` positions, reducing to `JohnsonBound.johnson_set_system_card_le`.

All counts are exact natural numbers; probabilities are the counts divided by `|Z|` or `|F|`.
-/

public section
namespace Qsag
namespace Beep
set_option autoImplicit false
open CommRingOps

/-! ## Finite sums and filters -/

/-- Sum of a list of natural numbers. -/
@[expose] def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

theorem natSum_nil : natSum [] = 0 := by rfl

theorem natSum_cons (x : Nat) (xs : List Nat) : natSum (x :: xs) = x + natSum xs := by rfl

/-- `0/1` indicator of a boolean. -/
@[expose] def ind (b : Bool) : Nat := if b then 1 else 0

theorem ind_true : ind true = 1 := by rfl

theorem ind_false : ind false = 0 := by rfl

theorem natSum_map_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α, natSum (xs.map (fun z => f z + g z)) = natSum (xs.map f) + natSum (xs.map g)
  | [] => by rfl
  | x :: xs => by
    simp only [List.map_cons, natSum_cons]
    rw [natSum_map_add f g xs]
    omega

theorem natSum_map_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ z ∈ xs, f z ≤ g z) → natSum (xs.map f) ≤ natSum (xs.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, natSum_cons]
    exact Nat.add_le_add (h x (.head _)) (natSum_map_le f g xs (fun z hz => h z (.tail _ hz)))

theorem natSum_map_const {α : Type} (c : Nat) :
    ∀ xs : List α, natSum (xs.map (fun _ => c)) = xs.length * c
  | [] => by simp [natSum_nil]
  | _ :: xs => by
    simp only [List.map_cons, natSum_cons, List.length_cons]
    rw [natSum_map_const c xs, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem natSum_ind {α : Type} (p : α → Bool) :
    ∀ D : List α, natSum (D.map (fun z => ind (p z))) = (D.filter p).length
  | [] => by rfl
  | z :: zs => by
    have ih := natSum_ind p zs
    simp only [List.map_cons, natSum_cons]
    cases hp : p z with
    | true =>
      rw [List.filter_cons_of_pos hp, List.length_cons, ind_true, ih]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide), ind_false, ih]
      omega

/-- Exchange of a double sum. -/
theorem natSum_swap {α β : Type} (f : α → β → Nat) :
    ∀ (A : List α) (B : List β),
      natSum (A.map (fun a => natSum (B.map (fun b => f a b)))) =
        natSum (B.map (fun b => natSum (A.map (fun a => f a b))))
  | [], B => by
    simp only [List.map_nil, natSum_nil]
    rw [natSum_map_const 0 B, Nat.mul_zero]
  | a :: A, B => by
    simp only [List.map_cons, natSum_cons]
    rw [natSum_swap f A B, natSum_map_add (fun b => f a b) (fun b => natSum (A.map (fun a => f a b)))]

/-- Erase the first occurrence. -/
def dropFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: dropFirst x ys

theorem natSum_dropFirst {α : Type} [DecidableEq α] (f : α → Nat) (x : α) :
    ∀ {M : List α}, x ∈ M → natSum (M.map f) = f x + natSum ((dropFirst x M).map f)
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : x = y
    · subst hxy
      have hd : dropFirst x (x :: ys) = ys := by
        show (if x = x then ys else x :: dropFirst x ys) = ys
        exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
      rw [hd, List.map_cons, natSum_cons]
    · have hd : dropFirst x (y :: ys) = y :: dropFirst x ys := by
        show (if x = y then ys else y :: dropFirst x ys) = y :: dropFirst x ys
        exact ite_eq_right_of_eq_false _ _ (eq_false hxy)
      have hm : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      rw [hd, List.map_cons, List.map_cons, natSum_cons, natSum_cons, natSum_dropFirst f x hm]
      omega

theorem mem_dropFirst_of_ne {α : Type} [DecidableEq α] {x z : α} (hne : z ≠ x) :
    ∀ {M : List α}, z ∈ M → z ∈ dropFirst x M
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hxy : x = y
    · have hd : dropFirst x (y :: ys) = ys := by
        show (if x = y then ys else y :: dropFirst x ys) = ys
        exact ite_eq_left_of_eq_true _ _ (eq_true hxy)
      rw [hd]
      cases h with
      | head => exact absurd hxy.symm hne
      | tail _ hm => exact hm
    · have hd : dropFirst x (y :: ys) = y :: dropFirst x ys := by
        show (if x = y then ys else y :: dropFirst x ys) = y :: dropFirst x ys
        exact ite_eq_right_of_eq_false _ _ (eq_false hxy)
      rw [hd]
      cases h with
      | head => exact .head _
      | tail _ hm => exact .tail _ (mem_dropFirst_of_ne hne hm)

/-- A duplicate-free sublist-by-membership carries at most the sum of the ambient list. -/
theorem natSum_le_of_nodup_subset {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {Y M : List α}, Y.Nodup → (∀ y ∈ Y, y ∈ M) → natSum (Y.map f) ≤ natSum (M.map f)
  | [], _, _, _ => Nat.zero_le _
  | y :: ys, M, hnd, hsub => by
    obtain ⟨hnot, hnd'⟩ := List.pairwise_cons.mp hnd
    have hyM : y ∈ M := hsub y (.head _)
    have hsub' : ∀ z ∈ ys, z ∈ dropFirst y M := fun z hz =>
      mem_dropFirst_of_ne (fun heq => hnot z hz heq.symm) (hsub z (.tail _ hz))
    have ih := natSum_le_of_nodup_subset f hnd' hsub'
    rw [List.map_cons, natSum_cons, natSum_dropFirst f y hyM]
    exact Nat.add_le_add_left ih _

theorem len_filter_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ D : List α, (∀ x ∈ D, p x = true → q x = true) →
      (D.filter p).length ≤ (D.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := len_filter_le_of_imp p q xs (fun y hy => h y (.tail _ hy))
    cases hp : p x with
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide)]
      cases hq : q x with
      | false => rw [List.filter_cons_of_neg (by rw [hq]; decide)]; exact ih
      | true => rw [List.filter_cons_of_pos hq, List.length_cons]; omega
    | true =>
      have hq := h x (.head _) hp
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq, List.length_cons,
        List.length_cons]
      omega

theorem len_filter_false {α : Type} : ∀ D : List α, (D.filter (fun _ => false)).length = 0
  | [] => by rfl
  | _ :: xs => by
    rw [List.filter_cons_of_neg (by decide)]
    exact len_filter_false xs

theorem len_flatMap_le {α β : Type} (f : α → List β) (L : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ L) → (xs.flatMap f).length ≤ xs.length * L
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := len_flatMap_le f L xs (fun y hy => h y (.tail _ hy))
    have := h x (.head _)
    omega

theorem len_filter_add_not {α : Type} (q : α → Bool) :
    ∀ D : List α, (D.filter q).length + (D.filter (fun x => !q x)).length = D.length
  | [] => by rfl
  | x :: xs => by
    have ih := len_filter_add_not q xs
    cases hq : q x with
    | true =>
      rw [List.filter_cons_of_pos hq,
        List.filter_cons_of_neg (by rw [hq]; decide), List.length_cons, List.length_cons]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by rw [hq]; decide),
        List.filter_cons_of_pos (by rw [hq]; decide), List.length_cons, List.length_cons]
      omega

theorem len_filter_split {α : Type} (p q : α → Bool) :
    ∀ D : List α, (D.filter p).length =
      (D.filter (fun x => p x && q x)).length + (D.filter (fun x => p x && !q x)).length
  | [] => by rfl
  | x :: xs => by
    have ih := len_filter_split p q xs
    cases hp : p x <;> cases hq : q x <;>
      simp only [List.filter_cons, hp, hq, Bool.and_true, Bool.and_false, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Pairwise disjoint filters indexed by a duplicate-free list sum to at most the count of
    their common upper bound `q`. -/
theorem natSum_disjoint_le {β α : Type} [DecidableEq β] (p : β → α → Bool) (q : α → Bool)
    (D : List α) :
    ∀ {As : List β}, As.Nodup →
      (∀ a ∈ As, ∀ x ∈ D, p a x = true → q x = true) →
      (∀ a ∈ As, ∀ b ∈ As, a ≠ b → ∀ x ∈ D, p a x = true → p b x = true → False) →
      natSum (As.map (fun a => (D.filter (p a)).length)) ≤ (D.filter q).length
  | [], _, _, _ => Nat.zero_le _
  | a :: As, hnd, hq, hdis => by
    obtain ⟨hnot, hnd'⟩ := List.pairwise_cons.mp hnd
    let q' : α → Bool := fun x => q x && !p a x
    have ih := natSum_disjoint_le p q' D hnd'
      (fun b hb x hx hpb => by
        have hqx := hq b (.tail _ hb) x hx hpb
        have hpa : p a x = false := by
          cases hpa : p a x with
          | false => rfl
          | true => exact (hdis a (.head _) b (.tail _ hb)
              (fun e => hnot b hb e) x hx hpa hpb).elim
        show (q x && !p a x) = true
        rw [hqx, hpa]; rfl)
      (fun b hb c hc hbc x hx => hdis b (.tail _ hb) c (.tail _ hc) hbc x hx)
    rw [List.map_cons, natSum_cons]
    have hsplit := len_filter_split q (p a) D
    have hpa : (D.filter (p a)).length ≤ (D.filter (fun x => q x && p a x)).length :=
      len_filter_le_of_imp _ _ D (fun x hx hpx => by
        show (q x && p a x) = true
        rw [hq a (.head _) x hx hpx, hpx]; rfl)
    have hq' : (D.filter q').length = (D.filter (fun x => q x && !p a x)).length := rfl
    omega

/-! ## Words, codes, evaders -/

variable {I F J Z : Type} [LawfulField F]

/-- The combination `a u + b v` of two words. -/
@[expose] def comb (a b : F) (u v : I → F) : I → F := fun x => add (mul a (u x)) (mul b (v x))

/-- The word `u₁ + α u₂` (the fold, and a parameterized line of codewords). -/
@[expose] def lineW (u₁ u₂ : I → F) (α : F) : I → F := fun x => add (u₁ x) (mul α (u₂ x))

/-- The zero word. -/
@[expose] def zeroW : I → F := fun _ => zero

/-- A linear code: closed under linear combinations of two codewords. -/
structure LinearCode (C : (I → F) → Prop) : Prop where
  comb_mem : ∀ (a b : F) (u v : I → F), C u → C v → C (comb a b u v)

theorem LinearCode.line_mem {C : (I → F) → Prop} (hC : LinearCode C) {u v : I → F}
    (hu : C u) (hv : C v) (α : F) : C (lineW u v α) := by
  have h := hC.comb_mem one α u v hu hv
  have e : comb one α u v = lineW u v α := by
    funext x
    show add (mul one (u x)) (mul α (v x)) = add (u x) (mul α (v x))
    rw [LawfulCommRing.one_mul]
  rw [e] at h
  exact h

/-- `(u₁, u₂)` has correlated agreement with `C` over the positions `S` of `D`. -/
def CorrAgree (D : List I) (C : (I → F) → Prop) (u₁ u₂ : I → F) (S : I → Bool) : Prop :=
  ∃ c₁ c₂ : I → F, C c₁ ∧ C c₂ ∧ ∀ x ∈ D, S x = true → u₁ x = c₁ x ∧ u₂ x = c₂ x

/-- **Definition 3.2.** `c` is an `α`-pretender at agreement loss `e`: a codeword that agrees
    with `u₁ + α u₂` on a set `S` of at least `n - e` positions of `D` over which `(u₁, u₂)` has
    no correlated agreement. -/
def Pretender (D : List I) (C : (I → F) → Prop) (e : Nat) (u₁ u₂ : I → F) (α : F)
    (c : I → F) : Prop :=
  C c ∧ ∃ S : I → Bool, D.length ≤ (D.filter S).length + e ∧
    (∀ x ∈ D, S x = true → c x = lineW u₁ u₂ α x) ∧ ¬ CorrAgree D C u₁ u₂ S

/-- Consistency (Definition 3.3): `φ_z(c) = b₁ + α b₂` on every evader coordinate. -/
@[expose] def consB [DecidableEq F] (Js : List J) (φ : Z → (I → F) → J → F) (z : Z) (b₁ b₂ : J → F)
    (α : F) (c : I → F) : Bool :=
  Js.all (fun j => decide (φ z c j = add (b₁ j) (mul α (b₂ j))))

/-- `α` is DEEP-MCA-bad for the sample `z` and replies `b₁, b₂`. -/
def DeepBad [DecidableEq F] (D : List I) (C : (I → F) → Prop) (e : Nat) (u₁ u₂ : I → F)
    (Js : List J) (φ : Z → (I → F) → J → F) (z : Z) (b₁ b₂ : J → F) (α : F) : Prop :=
  ∃ c : I → F, Pretender D C e u₁ u₂ α c ∧ consB Js φ z b₁ b₂ α c = true

/-- The evader is linear on codewords. -/
@[expose] def EvaderLinear (C : (I → F) → Prop) (Js : List J) (φ : Z → (I → F) → J → F) : Prop :=
  ∀ (z : Z) (a b : F) (u v : I → F), C u → C v → ∀ j ∈ Js,
    φ z (comb a b u v) j = add (mul a (φ z u j)) (mul b (φ z v j))

/-- `φ_z(c) = 0` on every evader coordinate. -/
@[expose] def vanishes [DecidableEq F] (Js : List J) (φ : Z → (I → F) → J → F) (z : Z) (c : I → F) :
    Bool :=
  Js.all (fun j => decide (φ z c j = zero))

/-- Evader error as a count: every nonzero codeword is killed by at most `E` of the samples
    `Zs` (Definition 2.2 with `ε = E / |Zs|`). -/
@[expose] def EvaderError [DecidableEq F] (C : (I → F) → Prop) (Js : List J)
    (φ : Z → (I → F) → J → F) (Zs : List Z) (E : Nat) : Prop :=
  ∀ c : I → F, C c → c ≠ zeroW → (Zs.filter (fun z => vanishes Js φ z c)).length ≤ E

/-! ## Lemma 3.7: a line carries at most `e + 1` pretenders -/

/-- **Lemma 3.7.** For codewords `c₁, c₂`, any duplicate-free list of challenges `α` at which
    `c₁ + α c₂` is an `α`-pretender has at most `e + 1` entries. -/
theorem beep_line_pretenders_le [DecidableEq F] (D : List I) (C : (I → F) → Prop) (e : Nat)
    (u₁ u₂ c₁ c₂ : I → F) (hc₁ : C c₁) (hc₂ : C c₂) (As : List F) (hAs : As.Nodup)
    (hP : ∀ α ∈ As, Pretender D C e u₁ u₂ α (lineW c₁ c₂ α)) :
    As.length ≤ e + 1 := by
  let bad : I → Bool := fun x => !(decide (u₁ x = c₁ x) && decide (u₂ x = c₂ x))
  let agr : F → I → Bool := fun α x => decide (lineW c₁ c₂ α x = lineW u₁ u₂ α x)
  let p : F → I → Bool := fun α x => agr α x && bad x
  have hdis : ∀ α ∈ As, ∀ β ∈ As, α ≠ β → ∀ x ∈ D, p α x = true → p β x = true → False := by
    intro α _ β _ hαβ x _ hα hβ
    obtain ⟨hα₁, hbad⟩ := Bool.and_eq_true_iff.mp hα
    have hβ₁ := (Bool.and_eq_true_iff.mp hβ).1
    have ea := of_decide_eq_true hα₁
    have eb := of_decide_eq_true hβ₁
    change add (c₁ x) (mul α (c₂ x)) = add (u₁ x) (mul α (u₂ x)) at ea
    change add (c₁ x) (mul β (c₂ x)) = add (u₁ x) (mul β (u₂ x)) at eb
    have hd : sub α β ≠ zero := fun h => hαβ (LawfulCommRing.sub_eq_zero_iff.mp h)
    have hm : mul (sub α β) (sub (c₂ x) (u₂ x)) = zero := by
      have e1 : mul (sub α β) (sub (c₂ x) (u₂ x)) =
          sub (sub (add (c₁ x) (mul α (c₂ x))) (add (u₁ x) (mul α (u₂ x))))
            (sub (add (c₁ x) (mul β (c₂ x))) (add (u₁ x) (mul β (u₂ x)))) := by
        constructive_ring
      rw [e1, ea, eb, LawfulCommRing.sub_self, LawfulCommRing.sub_self, LawfulCommRing.sub_self]
    have h2 : c₂ x = u₂ x := by
      rcases LawfulField.mul_eq_zero hm with h | h
      · exact absurd h hd
      · exact LawfulCommRing.sub_eq_zero_iff.mp h
    have h1 : c₁ x = u₁ x := by
      have e2 : c₁ x = sub (add (c₁ x) (mul α (c₂ x))) (mul α (c₂ x)) := by constructive_ring
      rw [e2, ea, h2]
      constructive_ring
    have : bad x = false := by
      show (!(decide (u₁ x = c₁ x) && decide (u₂ x = c₂ x))) = false
      rw [decide_eq_true h1.symm, decide_eq_true h2.symm]
      rfl
    rw [this] at hbad
    exact Bool.false_ne_true hbad
  have hsum := natSum_disjoint_le p bad D hAs
    (fun α _ x _ h => (Bool.and_eq_true_iff.mp h).2) hdis
  have hlow : ∀ α ∈ As, 1 ≤ (D.filter (p α)).length ∧
      (D.filter bad).length ≤ (D.filter (p α)).length + e := by
    intro α hα
    obtain ⟨_, S, hS, hSagr, hnoCA⟩ := hP α hα
    have hSA : (D.filter S).length ≤ (D.filter (agr α)).length :=
      len_filter_le_of_imp _ _ D (fun x hx hSx => decide_eq_true (hSagr x hx hSx))
    have hsplit := len_filter_split (agr α) bad D
    have hnb : (D.filter (fun x => agr α x && !bad x)).length ≤
        (D.filter (fun x => !bad x)).length :=
      len_filter_le_of_imp _ _ D (fun x _ h => (Bool.and_eq_true_iff.mp h).2)
    have htot := len_filter_add_not bad D
    have hpa : (D.filter (p α)).length = (D.filter (fun x => agr α x && bad x)).length := rfl
    refine ⟨?_, by omega⟩
    refine Decidable.byContradiction (fun hzero => hnoCA ⟨c₁, c₂, hc₁, hc₂, ?_⟩)
    intro x hx hSx
    have hagr : agr α x = true := decide_eq_true (hSagr x hx hSx)
    cases hb : bad x with
    | true =>
      have hmem : x ∈ D.filter (p α) := List.mem_filter.mpr ⟨hx, by
        show (agr α x && bad x) = true
        rw [hagr, hb]; rfl⟩
      exact absurd (List.length_pos_of_mem hmem) hzero
    | false =>
      have hb' : (decide (u₁ x = c₁ x) && decide (u₂ x = c₂ x)) = true := by
        have : (!(decide (u₁ x = c₁ x) && decide (u₂ x = c₂ x))) = false := hb
        cases h : (decide (u₁ x = c₁ x) && decide (u₂ x = c₂ x)) with
        | true => rfl
        | false => rw [h] at this; exact Bool.noConfusion this
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb'
      exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  let dd := (D.filter bad).length
  have hone : As.length * 1 ≤ natSum (As.map (fun α => (D.filter (p α)).length)) := by
    rw [← natSum_map_const 1 As]
    exact natSum_map_le _ _ As (fun α hα => (hlow α hα).1)
  by_cases hsmall : dd ≤ e + 1
  · have : As.length ≤ dd := by rw [Nat.mul_one] at hone; exact Nat.le_trans hone hsum
    omega
  · have hr : As.length * (dd - e) ≤ natSum (As.map (fun α => (D.filter (p α)).length)) := by
      rw [← natSum_map_const (dd - e) As]
      exact natSum_map_le _ _ As (fun α hα => by have := (hlow α hα).2; omega)
    have hk : As.length * (dd - e) ≤ dd := Nat.le_trans hr hsum
    refine Decidable.byContradiction (fun hbig => ?_)
    have hk2 : (e + 2) * (dd - e) ≤ As.length * (dd - e) :=
      Nat.mul_le_mul_right _ (by omega)
    have hr2 : 2 ≤ dd - e := by omega
    have he2 : e * 2 ≤ e * (dd - e) := Nat.mul_le_mul_left e hr2
    have hexp : (e + 2) * (dd - e) = e * (dd - e) + 2 * (dd - e) := Nat.add_mul _ _ _
    generalize e * (dd - e) = er at he2 hexp
    omega

/-! ## Lemmas 3.8 and 3.9: colinearity -/

/-- The colinearity defect `(α₃ - α₁)(v₂ - v₁) - (α₂ - α₁)(v₃ - v₁)` of three points. -/
def colin (p₁ p₂ p₃ : F × (I → F)) : I → F :=
  comb (sub p₃.1 p₁.1) (neg (sub p₂.1 p₁.1)) (comb one (neg one) p₂.2 p₁.2)
    (comb one (neg one) p₃.2 p₁.2)

theorem colin_mem {C : (I → F) → Prop} (hC : LinearCode C) (p₁ p₂ p₃ : F × (I → F))
    (h₁ : C p₁.2) (h₂ : C p₂.2) (h₃ : C p₃.2) : C (colin p₁ p₂ p₃) :=
  hC.comb_mem _ _ _ _ (hC.comb_mem _ _ _ _ h₂ h₁) (hC.comb_mem _ _ _ _ h₃ h₁)

/-- **Lemma 3.9.** Three codeword points consistent with `(z, b₁, b₂)` have a colinearity defect
    killed by `φ_z`. -/
theorem beep_colin_vanishes [DecidableEq F] (C : (I → F) → Prop) (hC : LinearCode C)
    (Js : List J) (φ : Z → (I → F) → J → F) (hφ : EvaderLinear C Js φ) (z : Z) (b₁ b₂ : J → F)
    (p₁ p₂ p₃ : F × (I → F)) (h₁ : C p₁.2) (h₂ : C p₂.2) (h₃ : C p₃.2)
    (k₁ : consB Js φ z b₁ b₂ p₁.1 p₁.2 = true) (k₂ : consB Js φ z b₁ b₂ p₂.1 p₂.2 = true)
    (k₃ : consB Js φ z b₁ b₂ p₃.1 p₃.2 = true) :
    vanishes Js φ z (colin p₁ p₂ p₃) = true := by
  unfold vanishes
  rw [List.all_eq_true]
  intro j hj
  apply decide_eq_true
  have e₁ := of_decide_eq_true ((List.all_eq_true.mp k₁) j hj)
  have e₂ := of_decide_eq_true ((List.all_eq_true.mp k₂) j hj)
  have e₃ := of_decide_eq_true ((List.all_eq_true.mp k₃) j hj)
  unfold colin
  rw [hφ z _ _ _ _ (hC.comb_mem _ _ _ _ h₂ h₁) (hC.comb_mem _ _ _ _ h₃ h₁) j hj,
    hφ z _ _ _ _ h₂ h₁ j hj, hφ z _ _ _ _ h₃ h₁ j hj, e₁, e₂, e₃]
  constructive_ring

/-- Coefficients of the line through `(α₁, v₁)` and `(α₂, v₂)`. -/
def slope (p₁ p₂ : F × (I → F)) : I → F :=
  comb (LawfulField.inv (sub p₂.1 p₁.1)) (neg (LawfulField.inv (sub p₂.1 p₁.1))) p₂.2 p₁.2

def intercept (p₁ p₂ : F × (I → F)) : I → F :=
  comb one (neg p₁.1) p₁.2 (slope p₁ p₂)

theorem line_through_left (p₁ p₂ : F × (I → F)) :
    p₁.2 = lineW (intercept p₁ p₂) (slope p₁ p₂) p₁.1 := by
  funext x
  show p₁.2 x = add (add (mul one (p₁.2 x)) (mul (neg p₁.1) (slope p₁ p₂ x)))
    (mul p₁.1 (slope p₁ p₂ x))
  constructive_ring

/-- **Lemma 3.8 (the direction used).** If `α₁ ≠ α₂` and the defect vanishes, then `(α₃, v₃)`
    lies on the line through `(α₁, v₁)` and `(α₂, v₂)`. -/
theorem on_line_of_colin_zero (p₁ p₂ p₃ : F × (I → F)) (h12 : p₁.1 ≠ p₂.1)
    (hU : colin p₁ p₂ p₃ = zeroW) :
    p₃.2 = lineW (intercept p₁ p₂) (slope p₁ p₂) p₃.1 := by
  have hd : sub p₂.1 p₁.1 ≠ zero := fun h => h12 (LawfulCommRing.sub_eq_zero_iff.mp h).symm
  have hi := LawfulField.mul_inv_cancel hd
  generalize hk : LawfulField.inv (sub p₂.1 p₁.1) = k at hi
  funext x
  have hx := congrFun hU x
  change add (mul (sub p₃.1 p₁.1) (add (mul one (p₂.2 x)) (mul (neg one) (p₁.2 x))))
      (mul (neg (sub p₂.1 p₁.1)) (add (mul one (p₃.2 x)) (mul (neg one) (p₁.2 x)))) = zero at hx
  show p₃.2 x = add (add (mul one (p₁.2 x))
      (mul (neg p₁.1) (comb (LawfulField.inv (sub p₂.1 p₁.1))
        (neg (LawfulField.inv (sub p₂.1 p₁.1))) p₂.2 p₁.2 x)))
    (mul p₃.1 (comb (LawfulField.inv (sub p₂.1 p₁.1))
        (neg (LawfulField.inv (sub p₂.1 p₁.1))) p₂.2 p₁.2 x))
  rw [hk]
  show p₃.2 x = add (add (mul one (p₁.2 x))
      (mul (neg p₁.1) (add (mul k (p₂.2 x)) (mul (neg k) (p₁.2 x)))))
    (mul p₃.1 (add (mul k (p₂.2 x)) (mul (neg k) (p₁.2 x))))
  -- `v₃ - v₁ = k (d v₃ - d v₁)` with `d k = 1`, and `d (v₃ - v₁) = (α₃ - α₁)(v₂ - v₁)`.
  have e : p₃.2 x = add (mul (mul (sub p₂.1 p₁.1) k) (sub (p₃.2 x) (p₁.2 x))) (p₁.2 x) := by
    rw [hi]; constructive_ring
  rw [e]
  have e2 : mul (mul (sub p₂.1 p₁.1) k) (sub (p₃.2 x) (p₁.2 x)) =
      sub (mul k (mul (sub p₃.1 p₁.1) (sub (p₂.2 x) (p₁.2 x))))
        (mul k (add (mul (sub p₃.1 p₁.1) (add (mul one (p₂.2 x)) (mul (neg one) (p₁.2 x))))
          (mul (neg (sub p₂.1 p₁.1)) (add (mul one (p₃.2 x)) (mul (neg one) (p₁.2 x)))))) := by
    constructive_ring
  rw [e2, hx, LawfulCommRing.mul_zero, LawfulCommRing.sub_zero]
  constructive_ring

theorem line_through_right (p₁ p₂ : F × (I → F)) (h12 : p₁.1 ≠ p₂.1) :
    p₂.2 = lineW (intercept p₁ p₂) (slope p₁ p₂) p₂.1 := by
  have hd : sub p₂.1 p₁.1 ≠ zero := fun h => h12 (LawfulCommRing.sub_eq_zero_iff.mp h).symm
  have hi := LawfulField.mul_inv_cancel hd
  generalize hk : LawfulField.inv (sub p₂.1 p₁.1) = k at hi
  funext x
  show p₂.2 x = add (add (mul one (p₁.2 x))
      (mul (neg p₁.1) (comb (LawfulField.inv (sub p₂.1 p₁.1))
        (neg (LawfulField.inv (sub p₂.1 p₁.1))) p₂.2 p₁.2 x)))
    (mul p₂.1 (comb (LawfulField.inv (sub p₂.1 p₁.1))
        (neg (LawfulField.inv (sub p₂.1 p₁.1))) p₂.2 p₁.2 x))
  rw [hk]
  show p₂.2 x = add (add (mul one (p₁.2 x))
      (mul (neg p₁.1) (add (mul k (p₂.2 x)) (mul (neg k) (p₁.2 x)))))
    (mul p₂.1 (add (mul k (p₂.2 x)) (mul (neg k) (p₁.2 x))))
  have e : add (add (mul one (p₁.2 x))
      (mul (neg p₁.1) (add (mul k (p₂.2 x)) (mul (neg k) (p₁.2 x)))))
      (mul p₂.1 (add (mul k (p₂.2 x)) (mul (neg k) (p₁.2 x)))) =
      add (p₁.2 x) (mul (mul (sub p₂.1 p₁.1) k) (sub (p₂.2 x) (p₁.2 x))) := by
    constructive_ring
  rw [e, hi]
  constructive_ring

theorem slope_mem {C : (I → F) → Prop} (hC : LinearCode C) (p₁ p₂ : F × (I → F))
    (h₁ : C p₁.2) (h₂ : C p₂.2) : C (slope p₁ p₂) :=
  hC.comb_mem _ _ _ _ h₂ h₁

theorem intercept_mem {C : (I → F) → Prop} (hC : LinearCode C) (p₁ p₂ : F × (I → F))
    (h₁ : C p₁.2) (h₂ : C p₂.2) : C (intercept p₁ p₂) :=
  hC.comb_mem _ _ _ _ h₁ (slope_mem hC p₁ p₂ h₁ h₂)

/-! ## Lemma 3.10 and the double count -/

/-- A good triple for `(z, b₁, b₂)`: three consistent points with distinct challenges and a
    nonzero colinearity defect (the set `T_z` without the pretender condition). -/
def good [DecidableEq F] [DecidableEq (I → F)] (Js : List J) (φ : Z → (I → F) → J → F) (z : Z)
    (b : (J → F) × (J → F)) (p₁ p₂ p₃ : F × (I → F)) : Bool :=
  decide (consB Js φ z b.1 b.2 p₁.1 p₁.2 = true ∧ consB Js φ z b.1 b.2 p₂.1 p₂.2 = true ∧
    consB Js φ z b.1 b.2 p₃.1 p₃.2 = true ∧ p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₃.1 ∧ p₂.1 ≠ p₃.1 ∧
    colin p₁ p₂ p₃ ≠ zeroW)

/-- Number of good ordered triples drawn from `P`. -/
def goodCount [DecidableEq F] [DecidableEq (I → F)] (Js : List J) (φ : Z → (I → F) → J → F)
    (P : List (F × (I → F))) (z : Z) (b : (J → F) × (J → F)) : Nat :=
  natSum (P.map (fun p₁ => natSum (P.map (fun p₂ => natSum (P.map (fun p₃ =>
    ind (good Js φ z b p₁ p₂ p₃)))))))

theorem eq_of_fst_eq {α β : Type} :
    ∀ {Y : List (α × β)}, (Y.map Prod.fst).Nodup → ∀ {y y' : α × β}, y ∈ Y → y' ∈ Y →
      y.1 = y'.1 → y = y'
  | [], _, _, _, h, _, _ => by cases h
  | a :: Y, hnd, y, y', hy, hy', he => by
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := List.pairwise_cons.mp hnd
    cases hy with
    | head =>
      cases hy' with
      | head => rfl
      | tail _ hm => exact absurd he (hnot _ (List.mem_map_of_mem hm))
    | tail _ hm =>
      cases hy' with
      | head => exact absurd he.symm (hnot _ (List.mem_map_of_mem hm))
      | tail _ hm' => exact eq_of_fst_eq hnd' hm hm' he

theorem nodup_of_map_fst {α β : Type} :
    ∀ {Y : List (α × β)}, (Y.map Prod.fst).Nodup → Y.Nodup
  | [], _ => .nil
  | a :: Y, hnd => by
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := List.pairwise_cons.mp hnd
    exact List.pairwise_cons.mpr ⟨fun b hb e => hnot _ (List.mem_map_of_mem hb) (by rw [e]),
      nodup_of_map_fst hnd'⟩

/-- Count of the inner sum: for consistent pretender points `Y` with distinct challenges and
    `y₁, y₂ ∈ Y` with distinct challenges, all but at most `e + 1` choices of `y₃ ∈ Y` are good. -/
theorem inner_good_ge [DecidableEq F] [DecidableEq (I → F)] (D : List I) (C : (I → F) → Prop)
    (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J) (φ : Z → (I → F) → J → F)
    (z : Z) (b : (J → F) × (J → F)) (Y : List (F × (I → F))) (hY : (Y.map Prod.fst).Nodup)
    (hPY : ∀ y ∈ Y, Pretender D C e u₁ u₂ y.1 y.2 ∧ consB Js φ z b.1 b.2 y.1 y.2 = true)
    (y₁ y₂ : F × (I → F)) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (h12 : y₁.1 ≠ y₂.1) :
    Y.length - (e + 1) ≤ natSum (Y.map (fun y₃ => ind (good Js φ z b y₁ y₂ y₃))) := by
  rw [natSum_ind]
  let g : F × (I → F) → Bool := fun y₃ => good Js φ z b y₁ y₂ y₃
  have hsplit := len_filter_add_not g Y
  have honline : ∀ y₃ ∈ Y.filter (fun y => !g y),
      y₃.2 = lineW (intercept y₁ y₂) (slope y₁ y₂) y₃.1 := by
    intro y₃ hy₃
    obtain ⟨hy₃Y, hng⟩ := List.mem_filter.mp hy₃
    have hgf : g y₃ = false := by
      cases h : g y₃ with
      | false => rfl
      | true => rw [h] at hng; exact absurd hng Bool.false_ne_true
    have hnot := of_decide_eq_false hgf
    by_cases h13 : y₁.1 = y₃.1
    · rw [← eq_of_fst_eq hY hy₁ hy₃Y h13]
      exact line_through_left y₁ y₂
    · by_cases h23 : y₂.1 = y₃.1
      · rw [← eq_of_fst_eq hY hy₂ hy₃Y h23]
        exact line_through_right y₁ y₂ h12
      · have hU : colin y₁ y₂ y₃ = zeroW := Decidable.byContradiction (fun hU =>
          hnot ⟨(hPY y₁ hy₁).2, (hPY y₂ hy₂).2, (hPY y₃ hy₃Y).2, h12, h13, h23, hU⟩)
        exact on_line_of_colin_zero y₁ y₂ y₃ h12 hU
  have hc₁ : C y₁.2 := (hPY y₁ hy₁).1.1
  have hc₂ : C y₂.2 := (hPY y₂ hy₂).1.1
  have hnd : ((Y.filter (fun y => !g y)).map Prod.fst).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hY
  have hle := beep_line_pretenders_le D C e u₁ u₂ (intercept y₁ y₂) (slope y₁ y₂)
    (intercept_mem hC y₁ y₂ hc₁ hc₂) (slope_mem hC y₁ y₂ hc₁ hc₂)
    ((Y.filter (fun y => !g y)).map Prod.fst) hnd (by
      intro α hα
      obtain ⟨y₃, hy₃, rfl⟩ := List.mem_map.mp hα
      have hp := (hPY y₃ (List.mem_filter.mp hy₃).1).1
      rw [honline y₃ hy₃] at hp
      exact hp)
  rw [List.length_map] at hle
  have hg : (List.filter (good Js φ z b y₁ y₂) Y).length =
      (List.filter (fun y₃ => good Js φ z b y₁ y₂ y₃) Y).length := rfl
  have hg' : (Y.filter g).length = (List.filter (fun y₃ => good Js φ z b y₁ y₂ y₃) Y).length :=
    rfl
  omega

theorem natSum_filter_ge {α : Type} (f : α → Nat) (q : α → Bool) (c : Nat) :
    ∀ Y : List α, (∀ y ∈ Y, q y = true → c ≤ f y) →
      (Y.filter q).length * c ≤ natSum (Y.map f)
  | [], _ => by simp [natSum_nil]
  | y :: Y, h => by
    have ih := natSum_filter_ge f q c Y (fun y' hy' => h y' (.tail _ hy'))
    rw [List.map_cons, natSum_cons]
    cases hq : q y with
    | true =>
      rw [List.filter_cons_of_pos hq, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := h y (.head _) hq
      omega
    | false =>
      rw [List.filter_cons_of_neg (by rw [hq]; decide)]
      omega

/-- **Lemma 3.10.** `|Y| (|Y| - 1) (|Y| - e - 1)` good triples inside `Y`. -/
theorem good_triples_ge [DecidableEq F] [DecidableEq (I → F)] (D : List I) (C : (I → F) → Prop)
    (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J) (φ : Z → (I → F) → J → F)
    (z : Z) (b : (J → F) × (J → F)) (Y : List (F × (I → F))) (hY : (Y.map Prod.fst).Nodup)
    (hPY : ∀ y ∈ Y, Pretender D C e u₁ u₂ y.1 y.2 ∧ consB Js φ z b.1 b.2 y.1 y.2 = true) :
    Y.length * (Y.length - 1) * (Y.length - (e + 1)) ≤
      natSum (Y.map (fun p₁ => natSum (Y.map (fun p₂ => natSum (Y.map (fun p₃ =>
        ind (good Js φ z b p₁ p₂ p₃))))))) := by
  rw [Nat.mul_assoc, ← natSum_map_const ((Y.length - 1) * (Y.length - (e + 1))) Y]
  apply natSum_map_le
  intro y₁ hy₁
  have hcnt : Y.length - 1 ≤ (Y.filter (fun y₂ => decide (y₁.1 ≠ y₂.1))).length := by
    have hsplit := len_filter_add_not (fun y₂ => decide (y₁.1 ≠ y₂.1)) Y
    have hle : (Y.filter (fun y₂ => !decide (y₁.1 ≠ y₂.1))).length ≤ 1 := by
      have hsub : ∀ y ∈ Y.filter (fun y₂ => !decide (y₁.1 ≠ y₂.1)), y = y₁ := by
        intro y hy
        obtain ⟨hyY, hne⟩ := List.mem_filter.mp hy
        have : y₁.1 = y.1 := by
          refine Decidable.byContradiction (fun h => ?_)
          rw [decide_eq_true h] at hne
          exact Bool.false_ne_true hne
        exact (eq_of_fst_eq hY hy₁ hyY this).symm
      have hnd : (Y.filter (fun y₂ => !decide (y₁.1 ≠ y₂.1))).Nodup :=
        List.Nodup.sublist List.filter_sublist (nodup_of_map_fst hY)
      cases hl : Y.filter (fun y₂ => !decide (y₁.1 ≠ y₂.1)) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b' rest' =>
          rw [hl] at hsub hnd
          have ha := hsub a (.head _)
          have hb := hsub b' (.tail _ (.head _))
          have hab := (List.pairwise_cons.mp hnd).1 b' (.head _)
          exact absurd (ha.trans hb.symm) hab
    omega
  have hfg := natSum_filter_ge (fun p₂ => natSum (Y.map (fun p₃ => ind (good Js φ z b y₁ p₂ p₃))))
    (fun y₂ => decide (y₁.1 ≠ y₂.1)) (Y.length - (e + 1)) Y (fun y₂ hy₂ hne =>
      inner_good_ge D C hC e u₁ u₂ Js φ z b Y hY hPY y₁ y₂ hy₁ hy₂ (of_decide_eq_true hne))
  exact Nat.le_trans (Nat.mul_le_mul_right _ hcnt) hfg

/-- Every list of challenges with witnessing pretenders lifts to a list of pairs. -/
theorem lift_witnesses {α β : Type} (R : α → β → Prop) :
    ∀ As : List α, (∀ a ∈ As, ∃ c, R a c) → ∃ Y : List (α × β), Y.map Prod.fst = As ∧
      ∀ y ∈ Y, R y.1 y.2
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | a :: As, h => by
    obtain ⟨c, hc⟩ := h a (.head _)
    obtain ⟨Y, hY, hYR⟩ := lift_witnesses R As (fun a' ha' => h a' (.tail _ ha'))
    refine ⟨(a, c) :: Y, by rw [List.map_cons, hY], ?_⟩
    intro y hy
    cases hy with
    | head => exact hc
    | tail _ hm => exact hYR y hm

theorem cube_mono {a b e : Nat} (h : a ≤ b) :
    a * (a - 1) * (a - (e + 1)) ≤ b * (b - 1) * (b - (e + 1)) :=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)

/-- **Lemma 3.10, applied.** A sample `z` with `t` distinct DEEP-MCA-bad challenges for the
    replies `b` is heavy: at least `t (t - 1) (t - e - 1)` good triples from `P`. -/
theorem beep_heavy_of_bad [DecidableEq F] [DecidableEq (I → F)] (D : List I)
    (C : (I → F) → Prop) (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J)
    (φ : Z → (I → F) → J → F) (P : List (F × (I → F)))
    (hPcov : ∀ (α : F) (c : I → F), Pretender D C e u₁ u₂ α c → (α, c) ∈ P)
    (z : Z) (b : (J → F) × (J → F)) (t : Nat) (As : List F) (hAs : As.Nodup)
    (ht : t ≤ As.length) (hBad : ∀ α ∈ As, DeepBad D C e u₁ u₂ Js φ z b.1 b.2 α) :
    t * (t - 1) * (t - (e + 1)) ≤ goodCount Js φ P z b := by
  obtain ⟨Y, hYA, hYR⟩ := lift_witnesses (fun α c => Pretender D C e u₁ u₂ α c ∧
    consB Js φ z b.1 b.2 α c = true) As hBad
  have hY : (Y.map Prod.fst).Nodup := by rw [hYA]; exact hAs
  have hlen : Y.length = As.length := by rw [← hYA, List.length_map]
  have hlow := good_triples_ge D C hC e u₁ u₂ Js φ z b Y hY hYR
  have hYP : ∀ y ∈ Y, y ∈ P := fun y hy => hPcov y.1 y.2 (hYR y hy).1
  have hnd := nodup_of_map_fst hY
  have hsub : natSum (Y.map (fun p₁ => natSum (Y.map (fun p₂ => natSum (Y.map (fun p₃ =>
        ind (good Js φ z b p₁ p₂ p₃))))))) ≤ goodCount Js φ P z b := by
    unfold goodCount
    refine Nat.le_trans (natSum_map_le _ _ Y (fun p₁ _ => Nat.le_trans
      (natSum_map_le _ _ Y (fun p₂ _ => natSum_le_of_nodup_subset _ hnd hYP))
      (natSum_le_of_nodup_subset _ hnd hYP))) ?_
    exact natSum_le_of_nodup_subset _ hnd hYP
  refine Nat.le_trans ?_ (Nat.le_trans hlow hsub)
  rw [hlen]
  exact cube_mono ht

/-- **Equations (5)–(6).** Summed over the samples, the good triples from `P` number at most
    `|P|³ E`, whatever the replies `b z` are. -/
theorem beep_goodCount_sum_le [DecidableEq F] [DecidableEq (I → F)] (C : (I → F) → Prop)
    (hC : LinearCode C) (Js : List J) (φ : Z → (I → F) → J → F) (hφ : EvaderLinear C Js φ)
    (Zs : List Z) (E : Nat) (hEv : EvaderError C Js φ Zs E) (P : List (F × (I → F)))
    (hPC : ∀ p ∈ P, C p.2) (b : Z → (J → F) × (J → F)) :
    natSum (Zs.map (fun z => goodCount Js φ P z (b z))) ≤
      P.length * P.length * P.length * E := by
  unfold goodCount
  rw [natSum_swap]
  rw [Nat.mul_assoc, Nat.mul_assoc, ← natSum_map_const (P.length * (P.length * E)) P]
  apply natSum_map_le
  intro p₁ hp₁
  rw [natSum_swap, ← natSum_map_const (P.length * E) P]
  apply natSum_map_le
  intro p₂ hp₂
  rw [natSum_swap, ← natSum_map_const E P]
  apply natSum_map_le
  intro p₃ hp₃
  rw [natSum_ind (fun z => good Js φ z (b z) p₁ p₂ p₃) Zs]
  by_cases hU : colin p₁ p₂ p₃ = zeroW
  · refine Nat.le_trans (len_filter_le_of_imp _ (fun _ => false) Zs (fun z _ hg =>
      absurd hU (of_decide_eq_true hg).2.2.2.2.2.2)) ?_
    rw [len_filter_false]
    exact Nat.zero_le _
  · refine Nat.le_trans (len_filter_le_of_imp _ (fun z => vanishes Js φ z (colin p₁ p₂ p₃)) Zs
      (fun z _ hg => ?_)) (hEv _ (colin_mem hC p₁ p₂ p₃ (hPC p₁ hp₁) (hPC p₂ hp₂) (hPC p₃ hp₃))
        hU)
    obtain ⟨k₁, k₂, k₃, _⟩ := of_decide_eq_true hg
    exact beep_colin_vanishes C hC Js φ hφ z (b z).1 (b z).2 p₁ p₂ p₃ (hPC p₁ hp₁) (hPC p₂ hp₂)
      (hPC p₃ hp₃) k₁ k₂ k₃

/-- The decidable heavy-sample event at threshold `t`. -/
def heavy [DecidableEq F] [DecidableEq (I → F)] (Js : List J) (φ : Z → (I → F) → J → F)
    (P : List (F × (I → F))) (e t : Nat) (b : Z → (J → F) × (J → F)) (z : Z) : Bool :=
  decide (t * (t - 1) * (t - (e + 1)) ≤ goodCount Js φ P z (b z))

/-- **Theorem 3.4 (counting form).** The heavy samples number at most
    `|P|³ E / (t (t - 1) (t - e - 1))`. -/
theorem beep_heavy_count_le [DecidableEq F] [DecidableEq (I → F)] (C : (I → F) → Prop)
    (hC : LinearCode C) (Js : List J) (φ : Z → (I → F) → J → F) (hφ : EvaderLinear C Js φ)
    (Zs : List Z) (E : Nat) (hEv : EvaderError C Js φ Zs E) (P : List (F × (I → F)))
    (hPC : ∀ p ∈ P, C p.2) (b : Z → (J → F) × (J → F)) (e t : Nat) :
    (Zs.filter (heavy Js φ P e t b)).length * (t * (t - 1) * (t - (e + 1))) ≤
      P.length * P.length * P.length * E :=
  Nat.le_trans (natSum_filter_ge (fun z => goodCount Js φ P z (b z)) (heavy Js φ P e t b) _ Zs
    (fun _ _ h => of_decide_eq_true h)) (beep_goodCount_sum_le C hC Js φ hφ Zs E hEv P hPC b)

/-- **Theorem 3.4.** For any reply strategy `b`, every sample whose DEEP-MCA-bad set has `t`
    distinct members lies in the heavy set, and the heavy set has at most
    `|P|³ E / (t (t - 1) (t - e - 1))` samples. With `P` from a list decoder
    (`beep_pretender_pairs_length_le`), `|P| ≤ |F| L`. -/
theorem beep_theorem_3_4 [DecidableEq F] [DecidableEq (I → F)] (D : List I)
    (C : (I → F) → Prop) (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J)
    (φ : Z → (I → F) → J → F) (hφ : EvaderLinear C Js φ) (Zs : List Z) (E : Nat)
    (hEv : EvaderError C Js φ Zs E) (P : List (F × (I → F))) (hPC : ∀ p ∈ P, C p.2)
    (hPcov : ∀ (α : F) (c : I → F), Pretender D C e u₁ u₂ α c → (α, c) ∈ P)
    (b : Z → (J → F) × (J → F)) (t : Nat) :
    (∀ z (As : List F), As.Nodup → t ≤ As.length →
        (∀ α ∈ As, DeepBad D C e u₁ u₂ Js φ z (b z).1 (b z).2 α) →
        heavy Js φ P e t b z = true) ∧
    (Zs.filter (heavy Js φ P e t b)).length * (t * (t - 1) * (t - (e + 1))) ≤
      P.length * P.length * P.length * E :=
  ⟨fun z As hAs ht hBad => decide_eq_true
      (beep_heavy_of_bad D C hC e u₁ u₂ Js φ P hPcov z (b z) t As hAs ht hBad),
    beep_heavy_count_le C hC Js φ hφ Zs E hEv P hPC b e t⟩

/-- **The fold round.** After a sample that is not heavy at `t = e + 2`, any duplicate-free list
    of DEEP-MCA-bad challenges has at most `e + 1` entries: the fold-round error is
    `(e + 1) / |F|`. -/
theorem beep_fold_round [DecidableEq F] [DecidableEq (I → F)] (D : List I) (C : (I → F) → Prop)
    (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J) (φ : Z → (I → F) → J → F)
    (P : List (F × (I → F)))
    (hPcov : ∀ (α : F) (c : I → F), Pretender D C e u₁ u₂ α c → (α, c) ∈ P)
    (b : Z → (J → F) × (J → F)) (z : Z) (hz : heavy Js φ P e (e + 2) b z = false)
    (As : List F) (hAs : As.Nodup) (hBad : ∀ α ∈ As, DeepBad D C e u₁ u₂ Js φ z (b z).1 (b z).2 α) :
    As.length ≤ e + 1 := by
  refine Decidable.byContradiction (fun hlen => ?_)
  have h := beep_heavy_of_bad D C hC e u₁ u₂ Js φ P hPcov z (b z) (e + 2) As hAs (by omega) hBad
  have h' : heavy Js φ P e (e + 2) b z = true := decide_eq_true h
  rw [h'] at hz
  exact Bool.noConfusion hz

/-! ## Pretender pairs from a list decoder, and the Johnson bound -/

/-- The pairs `(α, c)` with `c` in the decoded list at `α`. -/
def pretenderPairs (Fs : List F) (close : F → List (I → F)) : List (F × (I → F)) :=
  Fs.flatMap (fun α => (close α).map (fun c => (α, c)))

/-- A list decoder at loss `e` covers every pretender pair. -/
theorem beep_pretender_pairs_cover [DecidableEq F] (D : List I) (C : (I → F) → Prop) (e : Nat)
    (u₁ u₂ : I → F) (Fs : List F) (hFs : ∀ α : F, α ∈ Fs) (close : F → List (I → F))
    (hclose : ∀ (α : F) (c : I → F), C c →
      D.length ≤ (D.filter (fun x => decide (c x = lineW u₁ u₂ α x))).length + e → c ∈ close α)
    (α : F) (c : I → F) (h : Pretender D C e u₁ u₂ α c) : (α, c) ∈ pretenderPairs Fs close := by
  obtain ⟨hc, S, hS, hSagr, _⟩ := h
  have hagr : (D.filter S).length ≤ (D.filter (fun x => decide (c x = lineW u₁ u₂ α x))).length :=
    len_filter_le_of_imp _ _ D (fun x hx hSx => decide_eq_true (hSagr x hx hSx))
  have hmem := hclose α c hc (by omega)
  exact List.mem_flatMap.mpr ⟨α, hFs α, List.mem_map.mpr ⟨c, hmem, rfl⟩⟩

omit [LawfulField F] in
theorem beep_pretender_pairs_codewords (C : (I → F) → Prop) (Fs : List F)
    (close : F → List (I → F)) (hcode : ∀ α, ∀ c ∈ close α, C c) :
    ∀ p ∈ pretenderPairs Fs close, C p.2 := by
  intro p hp
  obtain ⟨α, _, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  exact hcode α c hc

omit [LawfulField F] in
theorem beep_pretender_pairs_length_le (Fs : List F) (close : F → List (I → F)) (L : Nat)
    (hL : ∀ α, (close α).length ≤ L) : (pretenderPairs Fs close).length ≤ Fs.length * L := by
  unfold pretenderPairs
  exact len_flatMap_le _ L Fs (fun α _ => by rw [List.length_map]; exact hL α)

omit [LawfulField F] in
/-- **Johnson bound.** If distinct codewords agree on at most `t` positions of the
    duplicate-free domain `D`, then a duplicate-free list of codewords each agreeing with the
    word `w` on at least `B` positions, with `n t < B²`, has at most `⌊n (B - t) / (B² - n t)⌋`
    entries. -/
theorem beep_johnson_list_le [DecidableEq F] [DecidableEq I] (D : List I) (hD : D.Nodup) (t B : Nat)
    (w : I → F) (cs : List (I → F)) (hcs : cs.Nodup)
    (hdist : ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' →
      (D.filter (fun x => decide (c x = c' x))).length ≤ t)
    (hagr : ∀ c ∈ cs, B ≤ (D.filter (fun x => decide (c x = w x))).length)
    (hDen : D.length * t < B * B) :
    cs.length ≤ JohnsonBound.johnsonBound D.length B t := by
  refine JohnsonBound.johnson_set_system_card_le D cs (fun c x => decide (c x = w x)) B t hD
    hagr ?_ hDen
  refine JohnsonBound.pairwise_of_nodup hcs ?_
  intro c hc c' hc' hne
  refine Nat.le_trans (len_filter_le_of_imp _ (fun x => decide (c x = c' x)) D ?_)
    (hdist c hc c' hc' hne)
  intro x _ h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)

-- Owning-module audit certificates.
#verify_constructive Qsag.Beep.beep_line_pretenders_le
#verify_constructive Qsag.Beep.beep_colin_vanishes
#verify_constructive Qsag.Beep.beep_heavy_of_bad
#verify_constructive Qsag.Beep.beep_heavy_count_le
#verify_constructive Qsag.Beep.beep_theorem_3_4
#verify_constructive Qsag.Beep.beep_fold_round
#verify_constructive Qsag.Beep.beep_pretender_pairs_cover
#verify_constructive Qsag.Beep.beep_pretender_pairs_length_le
#verify_constructive Qsag.Beep.beep_johnson_list_le

end Beep
end Qsag
end
