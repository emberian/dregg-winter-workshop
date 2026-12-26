-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# What the aggregate of a quiet batch says of its one trader

A batch of flow curves is opened to its sum alone (`solana_squared::flow_curve`). With one trader in it the sum is the trader's
order. A liquidity provider that adds a random curve of its own to each batch hides it, as far as this module says.

A curve is a list of steps, the buy steps and then the sell steps, and what everybody sees is `view t c = t + c` for the
trader's `t` and the cover `c`. That the sum of a batch is this view, and that the published demand and supply say the same as
it, is in `PanZk.Pool.AmbientFlowCurve`. A cover is one of `cover M n`: every list of `n` steps of at most `M` lots, each as likely as another.

* `mem_candidates`, `length_candidates`: the trades that a view `v` leaves possible are exactly those within `M` below it at
  each step, and there are `∏ (min vᵢ M + 1)` of them.
* `shift_shared`, `shift_shift`: the covers of `t` whose view is also a view of `t'` go one to one to covers of `t'` with that
  same view. `length_shared`: there are `∏ (M + 1 - |tᵢ - t'ᵢ|)` of them, of `(M + 1)ⁿ`.
* `advantage`: so no test of the view tells `t` from `t'` but in the other covers, whatever it computes.
* `beyond_bound`: two trades that differ by more than `M` at one step share no view. A cover hides sizes up to its own bound.
* `mirrored_reveals`, `balanced_reveals`: a cover that buys what it sells, at each price or in all, hides nothing of the
  trader's net order there: subtract the two sides. The sides of a cover have to be drawn apart.
* `coverer_learns`: whoever made the only cover reads the trade. `coverers_apart`: with two of them, each is left with a view
  under the other's cover.

It is of one batch. A trader who sends the same order in batch after batch is averaged out, and that somebody sent a curve is
seen in any case: the number of ciphertexts of a batch is public.
-/

namespace PanZk.Pool.AmbientFlowPrivacy

set_option autoImplicit false

/-! ## Boxes of lists -/

/-- Each entry of the list is in its interval, given by its least number and how many it has. -/
def In : List (Nat × Nat) → List Nat → Prop
  | [], [] => True
  | (lo, k) :: b, x :: xs => lo ≤ x ∧ x < lo + k ∧ In b xs
  | _, _ => False

/-- The lists in the box, one after the other. -/
def grid : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (lo, k) :: b => (List.range k).flatMap fun d => (grid b).map ((lo + d) :: ·)

def prod (l : List Nat) : Nat := l.foldr (· * ·) 1

theorem mem_grid : ∀ (b : List (Nat × Nat)) (x : List Nat), x ∈ grid b ↔ In b x
  | [], [] => by simp [grid, In]
  | [], _ :: _ => by simp [grid, In]
  | (lo, k) :: b, [] => by simp [grid, In]
  | (lo, k) :: b, x :: xs => by
    simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, In]
    constructor
    · rintro ⟨d, hd, y, hy, rfl, rfl⟩
      exact ⟨by omega, by omega, (mem_grid b y).1 hy⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨x - lo, by omega, xs, (mem_grid b xs).2 h3, by omega, rfl⟩

private theorem length_flatMap_const {α β : Type} (f : α → List β) (n : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      length_flatMap_const f n l fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

theorem length_grid : ∀ b : List (Nat × Nat), (grid b).length = prod (b.map (·.2))
  | [] => rfl
  | (lo, k) :: b => by
    rw [grid, length_flatMap_const _ (grid b).length _ fun a _ => List.length_map _, List.length_range, length_grid b]
    rfl

theorem nodup_grid : ∀ b : List (Nat × Nat), (grid b).Nodup
  | [] => by simp [grid]
  | (lo, k) :: b => by
    rw [grid, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun d _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.1 (nodup_grid b)).imp fun h e => h (List.cons.inj e).2
    · refine (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun {a c} h x hx y hy e => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact h (by have := (List.cons.inj e).1; omega)

private theorem length_le_of_subset : ∀ {a b : List (List Nat)}, a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: a, b, h, s => by
    have hx := s x List.mem_cons_self
    have h' := List.nodup_cons.1 h
    have := length_le_of_subset (b := b.erase x) h'.2 fun y hy =>
      (List.mem_erase_of_ne fun e => h'.1 (by rw [← e]; exact hy)).2 (s y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem length_split (p : List Nat → Bool) : ∀ l : List (List Nat),
    l.length = (l.filter p).length + (l.filter fun x => !p x).length
  | [] => rfl
  | x :: l => by
    have := length_split p l
    cases h : p x <;> simp [h] <;> omega

/-! ## Views -/

/-- What the batch opens to: at each step the trader's lots and the cover's. -/
def view (t c : List Nat) : List Nat := List.zipWith (· + ·) t c

/-- Every cover of `n` steps of at most `M` lots. -/
def cover (M n : Nat) : List (List Nat) := grid (List.replicate n (0, M + 1))

theorem mem_cover (M : Nat) : ∀ (n : Nat) (c : List Nat), c ∈ cover M n ↔ c.length = n ∧ ∀ x ∈ c, x ≤ M := by
  intro n c
  rw [cover, mem_grid]
  induction n generalizing c with
  | zero => cases c <;> simp [In]
  | succ n ih =>
    cases c with
    | nil => simp [List.replicate_succ, In]
    | cons x xs =>
      simp only [List.replicate_succ, In, ih, List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega, h3⟩

theorem length_cover (M n : Nat) : (cover M n).length = (M + 1) ^ n := by
  rw [cover, length_grid]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, Nat.pow_succ, Nat.mul_comm, ← ih]
    rfl

/-- The trades that somebody who sees `v` cannot exclude. -/
def candidates (M : Nat) (v : List Nat) : List (List Nat) := grid (v.map fun x => (x - M, min x M + 1))

/-- **The trades that a view leaves possible** are those that some cover takes to it. -/
theorem mem_candidates (M : Nat) : ∀ v t : List Nat,
    t ∈ candidates M v ↔ t.length = v.length ∧ ∃ c ∈ cover M v.length, view t c = v := by
  intro v t
  rw [candidates, mem_grid]
  induction v generalizing t with
  | nil => cases t <;> simp [In, view, mem_cover]
  | cons x v ih =>
    cases t with
    | nil => simp [In]
    | cons a t =>
      simp only [List.map_cons, In, ih, List.length_cons]
      constructor
      · rintro ⟨h1, h2, h3, c, hc, e⟩
        have hc := (mem_cover M _ _).1 hc
        refine ⟨by omega, (x - a) :: c, (mem_cover M _ _).2 ⟨by simp [hc.1], ?_⟩, ?_⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · omega
          · exact hc.2 y hy
        · simp only [view, List.zipWith_cons_cons] at e ⊢
          rw [e]; congr 1; omega
      · rintro ⟨h1, c, hc, e⟩
        have hc := (mem_cover M _ _).1 hc
        cases c with
        | nil => simp at hc
        | cons y c =>
          simp only [view, List.zipWith_cons_cons, List.cons.injEq] at e
          have hy := hc.2 y List.mem_cons_self
          exact ⟨by omega, by omega, by omega, c,
            (mem_cover M _ _).2 ⟨by simpa using hc.1, fun z hz => hc.2 z (List.mem_cons_of_mem _ hz)⟩, e.2⟩

/-- **How many there are**: the trader is one among so many. -/
theorem length_candidates (M : Nat) (v : List Nat) :
    (candidates M v).length = prod (v.map fun x => min x M + 1) ∧ (candidates M v).Nodup :=
  ⟨by rw [candidates, length_grid, List.map_map]; rfl, nodup_grid _⟩

/-! ## Two trades under one cover -/

/-- The covers of `t` whose view is a view of `t'` too. -/
def shared (M : Nat) (t t' : List Nat) : List (List Nat) :=
  grid (List.zipWith (fun a b => (b - a, M + 1 - ((a - b) + (b - a)))) t t')

/-- The cover of `t'` with the view that `c` gives `t`. -/
def shift : List Nat → List Nat → List Nat → List Nat
  | a :: t, b :: t', x :: c => (a + x - b) :: shift t t' c
  | _, _, _ => []

/-- **From a cover of the one trade to a cover of the other, with the same view.** -/
theorem shift_shared (M : Nat) : ∀ {t t' c : List Nat}, t.length = t'.length → c ∈ shared M t t' →
    c ∈ cover M t.length ∧ shift t t' c ∈ shared M t' t ∧ view t' (shift t t' c) = view t c := by
  intro t t' c hl hc
  rw [shared, mem_grid] at hc ⊢
  rw [cover, mem_grid]
  induction t generalizing t' c with
  | nil => cases t' <;> cases c <;> simp_all [In, shift, view]
  | cons a t ih =>
    cases t' with
    | nil => simp at hl
    | cons b t' =>
      cases c with
      | nil => simp [In] at hc
      | cons x c =>
        simp only [List.zipWith_cons_cons, In] at hc
        obtain ⟨i1, i2, i3⟩ := ih (by simpa using hl) hc.2.2
        simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, In, shift, view, List.cons.injEq]
        exact ⟨⟨by omega, by omega, i1⟩, ⟨by omega, by omega, i2⟩, by omega, i3⟩

/-- And back. -/
theorem shift_shift (M : Nat) : ∀ {t t' c : List Nat}, t.length = t'.length → c ∈ shared M t t' →
    shift t' t (shift t t' c) = c := by
  intro t t' c hl hc
  rw [shared, mem_grid] at hc
  induction t generalizing t' c with
  | nil => cases t' <;> cases c <;> simp_all [In, shift]
  | cons a t ih =>
    cases t' with
    | nil => simp at hl
    | cons b t' =>
      cases c with
      | nil => simp [In] at hc
      | cons x c =>
        simp only [List.zipWith_cons_cons, In] at hc
        simp only [shift, ih (by simpa using hl) hc.2.2, List.cons.injEq, and_true]
        omega

/-- No other cover of `t` has a view that `t'` could have. -/
theorem mem_shared (M : Nat) : ∀ {t t' c : List Nat}, t.length = t'.length →
    (c ∈ shared M t t' ↔ c ∈ cover M t.length ∧ ∃ c' ∈ cover M t.length, view t' c' = view t c) := by
  intro t t' c hl
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := shift_shared M hl h
    exact ⟨h1, _, hl ▸ (shift_shared M hl.symm h2).1, h3⟩
  · rintro ⟨h1, c', h2, h3⟩
    rw [cover, mem_grid] at h1 h2
    rw [shared, mem_grid]
    induction t generalizing t' c c' with
    | nil => cases t' <;> cases c <;> simp_all [In]
    | cons a t ih =>
      cases t' with
      | nil => simp at hl
      | cons b t' =>
        cases c with
        | nil => simp [List.replicate_succ, In] at h1
        | cons x c =>
          cases c' with
          | nil => simp [List.replicate_succ, In] at h2
          | cons y c' =>
            simp only [List.length_cons, List.replicate_succ, In] at h1 h2
            simp only [view, List.zipWith_cons_cons, List.cons.injEq] at h3
            simp only [List.zipWith_cons_cons, In]
            exact ⟨by omega, by omega, ih (by simpa using hl) h1.2.2 c' h2.2.2 h3.2⟩

/-- **How many covers the two trades share**, of the `(M + 1) ^ n` there are. -/
theorem length_shared (M : Nat) (t t' : List Nat) :
    (shared M t t').length = prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a))) t t') := by
  rw [shared, length_grid, List.map_zipWith]

/-- **No test of the view tells two trades apart** but in covers that they do not share: of the `(M + 1) ^ n` covers, `D` says
yes of `t` in at most `(M + 1) ^ n - ∏ (M + 1 - |tᵢ - t'ᵢ|)` more than of `t'`. `D` is any function at all. -/
theorem advantage (M : Nat) (D : List Nat → Bool) {t t' : List Nat} (hl : t.length = t'.length) :
    ((cover M t.length).filter fun c => D (view t c)).length ≤
      ((cover M t.length).filter fun c => D (view t' c)).length +
        ((M + 1) ^ t.length - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a))) t t')) := by
  let p : List Nat → Bool := fun c => decide (c ∈ shared M t t')
  have nd := nodup_grid (List.replicate t.length (0, M + 1))
  rw [length_split p ((cover M t.length).filter fun c => D (view t c))]
  refine Nat.add_le_add ?_ ?_
  · rw [← List.length_map (f := shift t t')]
    refine length_le_of_subset ?_ ?_
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 ((nd.filter _).filter _))
      intro a b ha hb ne e
      have ha := of_decide_eq_true (List.mem_filter.1 ha).2
      have hb := of_decide_eq_true (List.mem_filter.1 hb).2
      exact ne (by rw [← shift_shift M hl ha, ← shift_shift M hl hb, e])
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hc, hs⟩ := List.mem_filter.1 hc
      have hD := (List.mem_filter.1 hc).2
      obtain ⟨_, h2, h3⟩ := shift_shared M hl (of_decide_eq_true hs)
      exact List.mem_filter.2 ⟨hl ▸ (shift_shared M hl.symm h2).1, by rw [h3]; exact hD⟩
  · have whole := length_split p (cover M t.length)
    have some : (shared M t t').length ≤ ((cover M t.length).filter p).length :=
      length_le_of_subset (nodup_grid _) fun c hc =>
        List.mem_filter.2 ⟨(shift_shared M hl hc).1, decide_eq_true hc⟩
    have rest : (((cover M t.length).filter fun c => D (view t c)).filter fun x => !p x).length ≤
        ((cover M t.length).filter fun x => !p x).length :=
      length_le_of_subset ((nd.filter _).filter _) fun x hx =>
        List.mem_filter.2 ⟨(List.mem_filter.1 (List.mem_filter.1 hx).1).1, (List.mem_filter.1 hx).2⟩
    rw [length_cover] at whole
    rw [length_shared] at some
    omega

/-- **A cover hides sizes up to its bound and no larger**: trades that differ by more at a step have no view in common. -/
theorem beyond_bound (M : Nat) {t t' : List Nat} (hl : t.length = t'.length) (i : Nat) (hi : i < t.length)
    (far : M < (t[i] - t'[i]) + (t'[i] - t[i])) : shared M t t' = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
  rw [shared, mem_grid] at hc
  induction t generalizing t' c i with
  | nil => simp at hi
  | cons a t ih =>
    cases t' with
    | nil => simp at hl
    | cons b t' =>
      cases c with
      | nil => simp [In] at hc
      | cons x c =>
        simp only [List.zipWith_cons_cons, In] at hc
        cases i with
        | zero => simp only [List.getElem_cons_zero] at far; omega
        | succ i =>
          exact ih (by simpa using hl) i (by simpa using hi) (by simpa using far) c hc.2.2

/-! ## Covers that hide nothing -/

private theorem sum_view : ∀ {t c : List Nat}, t.length = c.length → (view t c).sum = t.sum + c.sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: t, x :: c, h => by
    have := sum_view (t := t) (c := c) (by simpa using h)
    simp only [view, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    omega

/-- **A cover with the same lots on both sides of a price** leaves the trader's net order there to be read off. -/
theorem mirrored_reveals (buy sell c : List Nat) (i : Nat) (h1 : i < buy.length) (h2 : i < sell.length) (h3 : i < c.length) :
    ((view buy c)[i]'(by simp [view]; omega) : Int) - ((view sell c)[i]'(by simp [view]; omega) : Int) =
      (buy[i] : Int) - (sell[i] : Int) := by
  simp only [view, List.getElem_zipWith]
  omega

/-- **A cover that buys as much as it sells in all** leaves the trader's net size to be read off. -/
theorem balanced_reveals {buy sell c d : List Nat} (h1 : buy.length = c.length) (h2 : sell.length = d.length)
    (even : c.sum = d.sum) : ((view buy c).sum : Int) - ((view sell d).sum : Int) = (buy.sum : Int) - (sell.sum : Int) := by
  rw [sum_view h1, sum_view h2]
  omega

/-- **Whoever made the only cover** reads the trade. -/
theorem coverer_learns : ∀ {t c : List Nat}, t.length = c.length → List.zipWith (· - ·) (view t c) c = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: t, x :: c, h => by
    have := coverer_learns (t := t) (c := c) (by simpa using h)
    simp only [view, List.zipWith_cons_cons, List.cons.injEq] at this ⊢
    exact ⟨by omega, this⟩

/-- **Of two covers, whoever made one** takes it off and has what the other leaves: a view of the trade under a whole cover. -/
theorem coverers_apart {t c d : List Nat} (h1 : t.length = c.length) (h2 : t.length = d.length) :
    List.zipWith (· - ·) (view (view t d) c) c = view t d :=
  coverer_learns (by simp [view]; omega)

#assert_std_axioms
  mem_candidates
  length_candidates
  shift_shared
  shift_shift
  mem_shared
  length_shared
  advantage
  beyond_bound
  mirrored_reveals
  balanced_reveals
  coverer_learns
  coverers_apart

end PanZk.Pool.AmbientFlowPrivacy
