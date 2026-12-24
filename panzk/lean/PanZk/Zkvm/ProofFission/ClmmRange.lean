-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Clmm

/-!
# The ranges of a concentrated pool

A pool's liquidity is somebody's: each `Range` has some between two prices. The pool that orders trade with (`Ranged.pool`) is made of
the ranges: a tick's net is what the ranges that begin there have, less those that end there, and the liquidity in force is that of the
ranges the price is in. So neither can be anything else.

**What a range is worth** at a price is an exact number (`solOf`, `tokOf`). An order takes the price from tick to tick, and in each lane what
comes in is no less than what the ranges' worth in it grows by, and what goes out no more than what their other worth falls by
(`lane_moves`, `walk_value`): so what is rounded stays in the pool.

**Fees.** Beside each tick is what a unit of liquidity earned while the price was between it and the next (`Cell.grown`). An order's
fee is divided among its lanes by the lamports each moved (`Ranged.trade`), so it goes to the ranges in force there and then. A tick
that is put in begins with nothing, and one that is taken out leaves what it has to the tick before it: neither changes what is
`inside` a range (`inside_put`, `inside_tidyFrom`).

`ClmmRangeSound` has the acts on ranges and what holds after any run of them.
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

/-! ## Ranges and ticks -/

/-- Liquidity between two prices. -/
structure Range where
  owner : Nat
  lo : Nat
  hi : Nat
  liq : Nat
  /-- What was `inside` it when its fees were last taken out. -/
  seen : Nat
  /-- What it is owed beside its liquidity: change, fees, and what liquidity that was taken out came to. -/
  lamports : Nat
  tokens : Nat
  deriving DecidableEq

/-- A tick, and what a unit of liquidity earned while the price was between it and the next: lamports in Q64.64. -/
structure Cell where
  price : Nat
  grown : Nat
  deriving DecidableEq

/-- What the ranges have together of `f`. -/
def load (f : Range → Nat) : List Range → Nat
  | [] => 0
  | r :: l => f r + load f l

/-- The liquidity of the ranges that the price is in when `h` is the last tick at or below it. -/
def force (rs : List Range) (h : Nat) : Nat := load (fun r => if r.lo ≤ h ∧ h < r.hi then r.liq else 0) rs

/-- What a rising price finds more of behind a tick at `p`. -/
def netAt (rs : List Range) (p : Nat) : Int :=
  (load (fun r => if r.lo = p then r.liq else 0) rs : Int) - (load (fun r => if r.hi = p then r.liq else 0) rs : Int)

/-- What a unit of liquidity between `lo` and `hi` has earned. -/
def inside : List Cell → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: cs, lo, hi => (if lo ≤ c.price ∧ c.price < hi then c.grown else 0) + inside cs lo hi

/-- How many ticks are at or below `h`. -/
def rank : List Cell → Nat → Nat
  | [], _ => 0
  | c :: cs, h => (if c.price ≤ h then 1 else 0) + rank cs h

def tk (rs : List Range) (c : Cell) : Tick := ⟨c.price, netAt rs c.price⟩

/-- There is a tick at `x`. -/
def Has (cs : List Cell) (x : Nat) : Prop := ∃ c ∈ cs, c.price = x

theorem has_cons {c : Cell} {cs : List Cell} {x : Nat} : Has (c :: cs) x ↔ c.price = x ∨ Has cs x := by simp [Has]

/-- Ticks that rise from `lo`. -/
def Up : Nat → List Cell → Prop
  | _, [] => True
  | lo, c :: cs => lo < c.price ∧ c.price < high ∧ Up c.price cs

theorem Up.rise {rs : List Range} : ∀ {cs : List Cell} {lo : Nat}, Up lo cs → Rise lo (cs.map (tk rs))
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, h.2.1, Up.rise h.2.2⟩

theorem Up.has : ∀ {cs : List Cell} {lo x : Nat}, Up lo cs → Has cs x → lo < x ∧ x < high
  | [], _, _, _, h => by obtain ⟨_, m, _⟩ := h; cases m
  | c :: cs, lo, x, h, m => by
    rcases has_cons.1 m with e | m
    · have := h.1; have := h.2.1; omega
    · have := Up.has h.2.2 m; have := h.1; omega

theorem Up.mono : ∀ {cs : List Cell} {a b : Nat}, Up b cs → a ≤ b → Up a cs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, l => ⟨Nat.lt_of_le_of_lt l h.1, h.2⟩

def cellAt (cs : List Cell) (i : Nat) : Cell := cs.getD i ⟨0, 0⟩

theorem cellAt_has : ∀ {cs : List Cell} {i : Nat}, i < cs.length → Has cs (cellAt cs i).price
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => has_cons.2 (.inl rfl)
  | _ :: _, _ + 1, h => has_cons.2 (.inr (cellAt_has (by simpa using h)))

theorem tickAt_map (rs : List Range) : ∀ {cs : List Cell} {i : Nat}, i < cs.length → tickAt (cs.map (tk rs)) i = tk rs (cellAt cs i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: cs, i + 1, h => tickAt_map rs (cs := cs) (i := i) (by simpa using h)

theorem rank_none : ∀ {cs : List Cell} {lo h : Nat}, Up lo cs → h ≤ lo → rank cs h = 0
  | [], _, _, _, _ => rfl
  | c :: cs, lo, h, u, l => by
    have := u.1
    rw [rank, rank_none u.2.2 (by omega), ite_eq_right (by omega)]

theorem rank_cellAt : ∀ {cs : List Cell} {lo i : Nat}, Up lo cs → i < cs.length → rank cs (cellAt cs i).price = i + 1
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, lo, 0, u, _ => by
    show (if c.price ≤ c.price then 1 else 0) + rank cs c.price = 1
    rw [rank_none u.2.2 (Nat.le_refl _), ite_eq_left (Nat.le_refl _)]
  | c :: cs, lo, i + 1, u, h => by
    have hi : i < cs.length := by simpa using h
    have := (Up.has u.2.2 (cellAt_has hi)).1
    show (if c.price ≤ (cellAt cs i).price then 1 else 0) + rank cs (cellAt cs i).price = i + 1 + 1
    rw [rank_cellAt u.2.2 hi, ite_eq_left (by omega)]; omega

theorem has_cellAt : ∀ {cs : List Cell} {x : Nat}, Has cs x → ∃ i, i < cs.length ∧ (cellAt cs i).price = x
  | [], _, h => by obtain ⟨_, m, _⟩ := h; cases m
  | c :: cs, x, h => by
    rcases has_cons.1 h with e | h
    · exact ⟨0, Nat.zero_lt_succ _, e⟩
    · obtain ⟨i, l, e⟩ := has_cellAt h
      exact ⟨i + 1, Nat.succ_lt_succ l, e⟩

/-- Above a tick the next one is the first. -/
theorem next_first : ∀ {cs : List Cell} {lo i x : Nat}, Up lo cs → i < cs.length → Has cs x → (cellAt cs i).price < x →
    i + 1 < cs.length ∧ (cellAt cs (i + 1)).price ≤ x
  | [], _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | c :: cs, lo, 0, x, u, _, m, l => by
    have l : c.price < x := l
    rcases has_cons.1 m with e | m
    · omega
    · match cs, m, u.2.2 with
      | [], m, _ => obtain ⟨_, m, _⟩ := m; cases m
      | d :: ds, m, v =>
        refine ⟨by simp, ?_⟩
        show d.price ≤ x
        rcases has_cons.1 m with e | m
        · omega
        · have := (Up.has v.2.2 m).1; omega
  | c :: cs, lo, i + 1, x, u, h, m, l => by
    have hi : i < cs.length := by simpa using h
    have l : (cellAt cs i).price < x := l
    rcases has_cons.1 m with e | m
    · have := (Up.has u.2.2 (cellAt_has hi)).1; omega
    · obtain ⟨a, b⟩ := next_first u.2.2 hi m l
      exact ⟨by simpa using a, b⟩

/-- No tick is between a tick and the next. -/
theorem gap_at {cs : List Cell} {lo i x : Nat} (u : Up lo cs) (h : i + 1 < cs.length) (m : Has cs x) :
    x ≤ (cellAt cs i).price ∨ (cellAt cs (i + 1)).price ≤ x := by
  by_cases l : (cellAt cs i).price < x
  · exact .inr (next_first u (by omega) m l).2
  · exact .inl (by omega)

theorem cellAt_step {cs : List Cell} {i : Nat} (u : Up 0 cs) (h : i + 1 < cs.length) : (cellAt cs i).price < (cellAt cs (i + 1)).price := by
  have := Rise.step (u.rise (rs := [])) (i := i) (by simpa using h)
  rwa [tickAt_map [] (by omega), tickAt_map [] h] at this

/-! ## Where the price is -/

/-- The price `p` is between the tick `h` and the next. -/
structure At (cs : List Cell) (h p : Nat) : Prop where
  there : Has cs h
  le : h ≤ p
  next : ∀ x, Has cs x → h < x → p ≤ x
  more : ∃ x, Has cs x ∧ h < x

theorem At.placed {cs : List Cell} {h p L : Nat} (rs : List Range) (u : Up 0 cs) (a : At cs h p) (l : 0 < L ∧ L < lim) :
    Placed (cs.map (tk rs)) ⟨p, L, rank cs h - 1⟩ ∧ (tickAt (cs.map (tk rs)) (rank cs h - 1)).price = h := by
  obtain ⟨i, hi, e⟩ := has_cellAt a.there
  have k : rank cs h - 1 = i := by rw [← e, rank_cellAt u hi]; rfl
  obtain ⟨x, hx, lx⟩ := a.more
  obtain ⟨n, _⟩ := next_first u hi hx (by omega)
  have up := cellAt_step u n
  have t := tickAt_map rs hi
  have t' := tickAt_map rs n
  rw [k]
  refine ⟨⟨by simpa using n, ?_, ?_, l⟩, by rw [t]; exact e⟩
  · show (tickAt _ i).price ≤ p
    rw [t]; show (cellAt cs i).price ≤ p; have := a.le; omega
  · show p ≤ (tickAt _ (i + 1)).price
    rw [t']; exact a.next _ (cellAt_has n) (show h < (cellAt cs (i + 1)).price by omega)

theorem at_of_placed {cs : List Cell} {rs : List Range} {s : Spot} (u : Up 0 cs) (pl : Placed (cs.map (tk rs)) s) :
    At cs (tickAt (cs.map (tk rs)) s.tick).price s.price ∧ rank cs (tickAt (cs.map (tk rs)) s.tick).price - 1 = s.tick := by
  obtain ⟨n, lo, hi, _⟩ := pl
  have n : s.tick + 1 < cs.length := by simpa using n
  have t := tickAt_map rs (cs := cs) (i := s.tick) (by omega)
  have t' := tickAt_map rs n
  rw [t'] at hi
  rw [t] at lo ⊢
  have hi : s.price ≤ (cellAt cs (s.tick + 1)).price := hi
  refine ⟨⟨cellAt_has (by omega), lo, fun x m l => Nat.le_trans hi (next_first u (by omega) m l).2, _, cellAt_has n, cellAt_step u n⟩, ?_⟩
  show rank cs (cellAt cs s.tick).price - 1 = s.tick
  rw [rank_cellAt u (by omega)]; rfl

/-- The last tick at or below `p`. -/
def below : List Cell → Nat → Nat
  | [], _ => 0
  | c :: cs, p => if c.price ≤ p then max c.price (below cs p) else below cs p

theorem below_spec : ∀ {cs : List Cell} {p : Nat}, (∃ x, Has cs x ∧ x ≤ p) →
    Has cs (below cs p) ∧ below cs p ≤ p ∧ ∀ x, Has cs x → x ≤ p → x ≤ below cs p
  | [], _, ⟨_, ⟨_, m, _⟩, _⟩ => by cases m
  | c :: cs, p, ⟨x, m, l⟩ => by
    unfold below
    by_cases some_ : ∃ y, Has cs y ∧ y ≤ p
    · obtain ⟨a, b, g⟩ := below_spec some_
      split
      · refine ⟨?_, by omega, fun y hy ly => ?_⟩
        · by_cases z : c.price ≤ below cs p
          · rw [Nat.max_eq_right z]; exact has_cons.2 (.inr a)
          · rw [Nat.max_eq_left (by omega)]; exact has_cons.2 (.inl rfl)
        · rcases has_cons.1 hy with e | hy
          · omega
          · have := g y hy ly; omega
      · refine ⟨has_cons.2 (.inr a), b, fun y hy ly => ?_⟩
        rcases has_cons.1 hy with e | hy
        · omega
        · exact g y hy ly
    · have here : c.price ≤ p := by
        rcases has_cons.1 m with e | m
        · omega
        · exact absurd ⟨x, m, l⟩ some_
      have none_ : below cs p = 0 := by
        clear m
        induction cs with
        | nil => rfl
        | cons d ds ih =>
          have no : ¬ d.price ≤ p := fun h => some_ ⟨_, has_cons.2 (.inl rfl), h⟩
          rw [below, ite_eq_right no]
          exact ih fun ⟨y, hy, ly⟩ => some_ ⟨y, has_cons.2 (.inr hy), ly⟩
      rw [ite_eq_left here, none_, Nat.max_eq_left (Nat.zero_le _)]
      refine ⟨has_cons.2 (.inl rfl), here, fun y hy ly => ?_⟩
      rcases has_cons.1 hy with e | hy
      · omega
      · exact absurd ⟨y, hy, ly⟩ some_

theorem below_at {cs : List Cell} {p x y : Nat} (hx : Has cs x) (lx : x ≤ p) (hy : Has cs y) (ly : p < y) : At cs (below cs p) p := by
  obtain ⟨a, b, g⟩ := below_spec ⟨x, hx, lx⟩
  exact ⟨a, b, fun z m l => by
    by_cases h : z ≤ p
    · have := g z m h; omega
    · omega, y, hy, by omega⟩

/-! ## Ticks in and out -/

/-- A tick at `p`, if there is none. -/
def putTick (p : Nat) : List Cell → List Cell
  | [] => [⟨p, 0⟩]
  | c :: cs => if p < c.price then ⟨p, 0⟩ :: c :: cs else if p = c.price then c :: cs else c :: putTick p cs

theorem put_up {p : Nat} (hp : p < high) : ∀ {cs : List Cell} {lo : Nat}, Up lo cs → lo < p → Up lo (putTick p cs)
  | [], _, _, l => ⟨l, hp, trivial⟩
  | c :: cs, lo, u, l => by
    unfold putTick
    split
    · exact ⟨l, hp, by assumption, u.2⟩
    · split
      · exact u
      · exact ⟨u.1, u.2.1, put_up hp u.2.2 (by omega)⟩

theorem put_has {p x : Nat} : ∀ {cs : List Cell}, Has (putTick p cs) x ↔ x = p ∨ Has cs x
  | [] => by simp [putTick, Has, eq_comm]
  | c :: cs => by
    unfold putTick
    split
    · rw [has_cons, eq_comm]
    · split
      · rename_i e
        constructor
        · exact .inr
        · rintro (rfl | h)
          · exact has_cons.2 (.inl e.symm)
          · exact h
      · rw [has_cons, put_has (cs := cs), has_cons]
        constructor <;> rintro (h | h | h) <;> simp [h]

theorem inside_put (p lo hi : Nat) : ∀ cs : List Cell, inside (putTick p cs) lo hi = inside cs lo hi
  | [] => by simp [putTick, inside]
  | c :: cs => by
    unfold putTick
    split
    · simp [inside]
    · split
      · rfl
      · simp only [inside, inside_put p lo hi cs]

/-- The ticks from `c` on without those that `keep` says nothing of. What one had earned is its neighbour's below. -/
def tidyFrom (keep : Nat → Bool) (c : Cell) : List Cell → List Cell
  | [] => [c]
  | d :: cs => if keep d.price then c :: tidyFrom keep d cs else tidyFrom keep ⟨c.price, c.grown + d.grown⟩ cs

def tidy (keep : Nat → Bool) : List Cell → List Cell
  | [] => []
  | c :: cs => tidyFrom keep c cs

section
variable {keep : Nat → Bool}

theorem tidyFrom_up : ∀ {cs : List Cell} {c : Cell} {lo : Nat}, Up lo (c :: cs) → Up lo (tidyFrom keep c cs)
  | [], _, _, u => u
  | d :: cs, c, lo, u => by
    unfold tidyFrom
    split
    · exact ⟨u.1, u.2.1, tidyFrom_up u.2.2⟩
    · exact tidyFrom_up (c := ⟨c.price, c.grown + d.grown⟩) ⟨u.1, u.2.1, u.2.2.2.2.mono (Nat.le_of_lt u.2.2.1)⟩

theorem tidyFrom_has {x : Nat} (k : keep x = true) : ∀ {cs : List Cell} {c : Cell}, Has (c :: cs) x → Has (tidyFrom keep c cs) x
  | [], _, h => h
  | d :: cs, c, h => by
    unfold tidyFrom
    split
    · rcases has_cons.1 h with e | h
      · exact has_cons.2 (.inl e)
      · exact has_cons.2 (.inr (tidyFrom_has k h))
    · rename_i no
      refine tidyFrom_has (c := ⟨c.price, c.grown + d.grown⟩) k ?_
      rcases has_cons.1 h with e | h
      · exact has_cons.2 (.inl e)
      · rcases has_cons.1 h with e | h
        · subst e; exact absurd k no
        · exact has_cons.2 (.inr h)

/-- **Taking out ticks where no range ends changes nobody's fees.** -/
theorem inside_tidyFrom {lo hi : Nat} : ∀ {cs : List Cell} {c : Cell} {b : Nat}, Up b (c :: cs) →
    (lo ≤ c.price ∨ (Has cs lo ∧ keep lo = true)) → (hi ≤ c.price ∨ (Has cs hi ∧ keep hi = true)) →
    inside (tidyFrom keep c cs) lo hi = inside (c :: cs) lo hi
  | [], _, _, _, _, _ => rfl
  | d :: cs, c, b, u, kl, kh => by
    have cd := u.2.2.1
    have pass : ∀ {x : Nat}, (x ≤ c.price ∨ (Has (d :: cs) x ∧ keep x = true)) → x ≤ d.price ∨ (Has cs x ∧ keep x = true) := by
      rintro x (h | ⟨h, k⟩)
      · exact .inl (by omega)
      · rcases has_cons.1 h with e | h
        · exact .inl (by omega)
        · exact .inr ⟨h, k⟩
    unfold tidyFrom
    split
    · show _ + inside (tidyFrom keep d cs) lo hi = _ + inside (d :: cs) lo hi
      rw [inside_tidyFrom u.2.2 (pass kl) (pass kh)]
    · rename_i no
      have side : ∀ {x : Nat}, (x ≤ c.price ∨ (Has (d :: cs) x ∧ keep x = true)) → x ≤ c.price ∨ (Has cs x ∧ keep x = true ∧ d.price < x) := by
        rintro x (h | ⟨h, k⟩)
        · exact .inl h
        · rcases has_cons.1 h with e | h
          · subst e; exact absurd k no
          · exact .inr ⟨h, k, (Up.has u.2.2.2.2 h).1⟩
      have sl := side kl
      have sh := side kh
      rw [inside_tidyFrom (c := ⟨c.price, c.grown + d.grown⟩) (b := b) ⟨u.1, u.2.1, u.2.2.2.2.mono (Nat.le_of_lt cd)⟩
        (sl.imp id fun h => ⟨h.1, h.2.1⟩) (sh.imp id fun h => ⟨h.1, h.2.1⟩)]
      have same : (lo ≤ c.price ∧ c.price < hi) ↔ (lo ≤ d.price ∧ d.price < hi) := by omega
      simp only [inside, ← same]
      split <;> omega

end

/-- `δ` more for a unit of liquidity above the tick at `h`. -/
def bump (h δ : Nat) : List Cell → List Cell
  | [] => []
  | c :: cs => if c.price = h then ⟨c.price, c.grown + δ⟩ :: cs else c :: bump h δ cs

theorem bump_tk (rs : List Range) (h δ : Nat) : ∀ cs : List Cell, (bump h δ cs).map (tk rs) = cs.map (tk rs)
  | [] => rfl
  | c :: cs => by unfold bump; split <;> simp [tk, bump_tk rs h δ cs]

theorem bump_rank (h δ x : Nat) : ∀ cs : List Cell, rank (bump h δ cs) x = rank cs x
  | [] => rfl
  | c :: cs => by unfold bump; split <;> simp [rank, bump_rank h δ x cs]

theorem bump_has (h δ x : Nat) : ∀ cs : List Cell, Has (bump h δ cs) x ↔ Has cs x
  | [] => Iff.rfl
  | c :: cs => by unfold bump; split <;> simp [has_cons, bump_has h δ x cs]

theorem bump_up (h δ : Nat) : ∀ {cs : List Cell} {lo : Nat}, Up lo cs → Up lo (bump h δ cs)
  | [], _, _ => trivial
  | c :: cs, _, u => by
    unfold bump; split
    · exact ⟨u.1, u.2.1, u.2.2⟩
    · exact ⟨u.1, u.2.1, bump_up h δ u.2.2⟩

/-- **A fee is earned by who is in force where it was paid**, and by nobody else. -/
theorem inside_bump {h : Nat} (δ lo hi : Nat) : ∀ {cs : List Cell}, Has cs h →
    inside (bump h δ cs) lo hi = inside cs lo hi + if lo ≤ h ∧ h < hi then δ else 0
  | [], m => by obtain ⟨_, m, _⟩ := m; cases m
  | c :: cs, m => by
    unfold bump
    split
    · rename_i e
      subst e
      simp only [inside]
      split <;> omega
    · rename_i ne
      rcases has_cons.1 m with e | m
      · exact absurd e ne
      · simp only [inside, inside_bump δ lo hi m]; omega

/-! ## Sums over ranges -/

theorem load_append (f : Range → Nat) : ∀ l m : List Range, load f (l ++ m) = load f l + load f m
  | [], m => by simp [load]
  | r :: l, m => by simp only [List.cons_append, load, load_append f l m]; omega

theorem load_add (f g : Range → Nat) : ∀ l : List Range, load (fun r => f r + g r) l = load f l + load g l
  | [] => rfl
  | r :: l => by simp only [load, load_add f g l]; omega

theorem load_congr {f g : Range → Nat} : ∀ {l : List Range}, (∀ r ∈ l, f r = g r) → load f l = load g l
  | [], _ => rfl
  | r :: l, h => by
    simp only [load, h r List.mem_cons_self, load_congr fun x m => h x (List.mem_cons_of_mem _ m)]

theorem load_le {f g : Range → Nat} : ∀ {l : List Range}, (∀ r ∈ l, f r ≤ g r) → load f l ≤ load g l
  | [], _ => Nat.le_refl _
  | r :: l, h => by
    have := h r List.mem_cons_self
    have := load_le (l := l) fun x m => h x (List.mem_cons_of_mem _ m)
    simp only [load]; omega

theorem load_pos {f : Range → Nat} : ∀ {l : List Range}, 0 < load f l → ∃ r ∈ l, 0 < f r
  | [], h => absurd h (Nat.lt_irrefl _)
  | r :: l, h => by
    by_cases z : 0 < f r
    · exact ⟨r, List.mem_cons_self, z⟩
    · have h : 0 < f r + load f l := h
      obtain ⟨x, m, hx⟩ := load_pos (f := f) (l := l) (by omega)
      exact ⟨x, List.mem_cons_of_mem _ m, hx⟩

/-- A range's ends: it has some between them, inside the fixed ticks at the ends of all prices, and while it has liquidity there are ticks at both. -/
structure Ends (cs : List Cell) (r : Range) : Prop where
  lo : 1 < r.lo
  some_ : r.lo < r.hi
  hi : r.hi < high - 1
  ticks : r.liq = 0 ∨ (Has cs r.lo ∧ Has cs r.hi)

/-- **The liquidity in force behind a tick is what the tick's net makes of it.** -/
theorem force_cross {rs : List Range} {cs : List Cell} {h t : Nat} (ends : ∀ r ∈ rs, Ends cs r) (lt : h < t)
    (gap : ∀ x, Has cs x → x ≤ h ∨ t ≤ x) : (force rs t : Int) = force rs h + netAt rs t := by
  have key : load (fun r => (if r.lo ≤ t ∧ t < r.hi then r.liq else 0) + if r.hi = t then r.liq else 0) rs =
      load (fun r => (if r.lo ≤ h ∧ h < r.hi then r.liq else 0) + if r.lo = t then r.liq else 0) rs := load_congr fun r m => by
    obtain ⟨_, some_, _, ticks⟩ := ends r m
    rcases ticks with z | ⟨a, b⟩
    · simp [z]
    · have := gap _ a
      have := gap _ b
      repeat' split
      all_goals omega
  rw [load_add, load_add] at key
  unfold force netAt
  omega

/-! ## What ranges are worth -/

def worth (f : Range → Rat) : List Range → Rat
  | [] => 0
  | r :: l => f r + worth f l

theorem worth_append (f : Range → Rat) : ∀ l m : List Range, worth f (l ++ m) = worth f l + worth f m
  | [], m => by simp only [List.nil_append, worth]; grind
  | r :: l, m => by simp only [List.cons_append, worth, worth_append f l m]; grind

theorem worth_congr {f g : Range → Rat} : ∀ {l : List Range}, (∀ r ∈ l, f r = g r) → worth f l = worth g l
  | [], _ => rfl
  | r :: l, h => by simp only [worth, h r List.mem_cons_self, worth_congr fun x m => h x (List.mem_cons_of_mem _ m)]

theorem worth_nonneg {f : Range → Rat} : ∀ {l : List Range}, (∀ r ∈ l, 0 ≤ f r) → 0 ≤ worth f l
  | [], _ => Rat.le_refl
  | r :: l, h => by
    have := h r List.mem_cons_self
    have := worth_nonneg (l := l) fun x m => h x (List.mem_cons_of_mem _ m)
    simp only [worth]; grind

/-- What changes by `k` for each unit in force changes together by `k` times the liquidity in force. -/
theorem worth_lin {f g : Range → Rat} {h : Nat} {k : Rat} : ∀ {rs : List Range},
    (∀ r ∈ rs, f r = g r + (if r.lo ≤ h ∧ h < r.hi then (r.liq : Rat) else 0) * k) → worth f rs = worth g rs + (force rs h : Rat) * k
  | [], _ => by
    show (0 : Rat) = 0 + ((0 : Nat) : Rat) * k
    have : ((0 : Nat) : Rat) = 0 := rfl
    grind
  | r :: rs, e => by
    have ih := worth_lin (rs := rs) fun x m => e x (List.mem_cons_of_mem _ m)
    have e₀ := e r List.mem_cons_self
    have cut : (force (r :: rs) h : Rat) = (if r.lo ≤ h ∧ h < r.hi then (r.liq : Rat) else 0) + (force rs h : Rat) := by
      show ((((if r.lo ≤ h ∧ h < r.hi then r.liq else 0) + force rs h : Nat)) : Rat) = _
      rw [Rat.natCast_add]
      by_cases c : r.lo ≤ h ∧ h < r.hi
      · rw [ite_eq_left c, ite_eq_left c]
      · rw [ite_eq_right c, ite_eq_right c]; rfl
    simp only [worth]
    rw [e₀, ih, cut]
    grind

/-- Where the price is of the range. -/
def Range.part (r : Range) (p : Nat) : Nat := max r.lo (min p r.hi)

/-- The lamports and the tokens in a range at the price `p`, exactly. -/
def solOf (p : Nat) (r : Range) : Rat := (r.liq : Rat) * (((r.part p : Nat) : Rat) - (r.lo : Rat)) / (Q : Rat)
def tokOf (p : Nat) (r : Range) : Rat := (r.liq : Rat) * ((Q : Rat) * (((r.part p : Nat) : Rat)⁻¹ - (r.hi : Rat)⁻¹))

section
variable {cs : List Cell} {r : Range} {h t x y : Nat}

theorem part_cases (e : Ends cs r) (nz : r.liq ≠ 0) (_lt : h < t) (gap : ∀ x, Has cs x → x ≤ h ∨ t ≤ x) (hx : h ≤ x) (xy : x ≤ y) (yt : y ≤ t) :
    (r.lo ≤ h ∧ h < r.hi ∧ r.part x = x ∧ r.part y = y) ∨ (¬ (r.lo ≤ h ∧ h < r.hi) ∧ r.part x = r.part y) := by
  obtain ⟨_, some_, _, ticks⟩ := e
  rcases ticks with z | ⟨a, b⟩
  · exact absurd z nz
  · have := gap _ a
    have := gap _ b
    unfold Range.part
    omega

theorem solOf_move (e : Ends cs r) (lt : h < t) (gap : ∀ x, Has cs x → x ≤ h ∨ t ≤ x) (hx : h ≤ x) (xy : x ≤ y) (yt : y ≤ t) :
    solOf y r = solOf x r + (if r.lo ≤ h ∧ h < r.hi then (r.liq : Rat) else 0) * (((y : Rat) - (x : Rat)) / (Q : Rat)) := by
  by_cases nz : r.liq = 0
  · have z : (r.liq : Rat) = 0 := by rw [nz]; rfl
    unfold solOf; rw [z]; split <;> grind
  · rcases part_cases e nz lt gap hx xy yt with ⟨a, b, c, d⟩ | ⟨a, b⟩
    · unfold solOf; rw [c, d, ite_eq_left ⟨a, b⟩]; grind
    · unfold solOf; rw [b, ite_eq_right a]; grind

theorem tokOf_move (e : Ends cs r) (lt : h < t) (gap : ∀ x, Has cs x → x ≤ h ∨ t ≤ x) (hx : h ≤ x) (xy : x ≤ y) (yt : y ≤ t) :
    tokOf x r = tokOf y r + (if r.lo ≤ h ∧ h < r.hi then (r.liq : Rat) else 0) * ((Q : Rat) * ((x : Rat)⁻¹ - (y : Rat)⁻¹)) := by
  by_cases nz : r.liq = 0
  · have z : (r.liq : Rat) = 0 := by rw [nz]; rfl
    unfold tokOf; rw [z]; split <;> grind
  · rcases part_cases e nz lt gap hx xy yt with ⟨a, b, c, d⟩ | ⟨a, b⟩
    · unfold tokOf; rw [c, d, ite_eq_left ⟨a, b⟩]; grind
    · unfold tokOf; rw [b, ite_eq_right a]; grind

end

/-! ## Rounding -/

theorem rat_le_of {a n d : Nat} (hd : 0 < d) (h : a ≤ n * d) : (a : Rat) / (d : Rat) ≤ (n : Rat) := by
  have h := Rat.natCast_le_natCast.2 h
  rw [Rat.natCast_mul] at h
  have pd : (0 : Rat) < (d : Rat) := Rat.natCast_pos.2 hd
  refine Rat.le_of_mul_le_mul_right ?_ pd
  rw [Rat.div_mul_cancel (by grind)]; exact h

theorem rat_floor {a d : Nat} (hd : 0 < d) : ((a / d : Nat) : Rat) ≤ (a : Rat) / (d : Rat) := by
  have h := Rat.natCast_le_natCast.2 (Nat.div_mul_le_self a d)
  rw [Rat.natCast_mul] at h
  have pd : (0 : Rat) < (d : Rat) := Rat.natCast_pos.2 hd
  refine Rat.le_of_mul_le_mul_right ?_ pd
  rw [Rat.div_mul_cancel (by grind)]; exact h

theorem rat_pos {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 := by
  have : (0 : Rat) < (n : Rat) := Rat.natCast_pos.2 h
  grind

/-- Lamports between two prices, over `2 ^ 64`. -/
theorem sol_frac {L x y : Nat} (xy : x ≤ y) : ((L * (y - x) : Nat) : Rat) / (Q : Rat) = (L : Rat) * (((y : Rat) - (x : Rat)) / (Q : Rat)) := by
  obtain ⟨d, rfl⟩ := Nat.le.dest xy
  rw [Nat.add_sub_cancel_left, Rat.natCast_mul, Rat.natCast_add]
  have := rat_pos Q_pos
  grind

/-- Tokens between two prices, over their product. -/
theorem tok_frac {L x y : Nat} (hx : 0 < x) (xy : x ≤ y) :
    ((L * Q * (y - x) : Nat) : Rat) / ((y * x : Nat) : Rat) = (L : Rat) * ((Q : Rat) * ((x : Rat)⁻¹ - (y : Rat)⁻¹)) := by
  have nx := rat_pos hx
  have ny := rat_pos (Nat.lt_of_lt_of_le hx xy)
  obtain ⟨d, rfl⟩ := Nat.le.dest xy
  rw [Nat.add_sub_cancel_left]
  simp only [Rat.natCast_mul, Rat.natCast_add] at ny ⊢
  grind

/-- What comes in, `n`, is no less than what a move from `cur` to `x` takes. -/
def Takes (sell : Bool) (L cur x n : Nat) : Prop :=
  if sell then (L : Rat) * ((Q : Rat) * ((x : Rat)⁻¹ - (cur : Rat)⁻¹)) ≤ (n : Rat) else (L : Rat) * (((x : Rat) - (cur : Rat)) / (Q : Rat)) ≤ (n : Rat)

theorem need_takes {sell : Bool} {L cur t : Nat} (ht : 0 < t) (way : if sell then t ≤ cur else cur ≤ t) : Takes sell L cur t (need sell L cur t) := by
  cases sell with
  | true =>
    simp only [ite_true] at way
    simp only [Takes, need, ite_true, deltaA]
    rw [← tok_frac ht way]
    have hd : 0 < cur * t := Nat.mul_pos (by omega) ht
    exact rat_le_of hd ((ceilDiv_le hd).1 (Nat.le_refl _))
  | false =>
    simp only [Bool.false_eq_true, ite_false] at way
    simp only [Takes, need, Bool.false_eq_true, ite_false, deltaB, ite_true]
    rw [← sol_frac way]
    exact rat_le_of Q_pos ((ceilDiv_le Q_pos).1 (Nat.le_refl _))

theorem next_takes {sell : Bool} {L cur rem : Nat} (hL : 0 < L) (hc : 0 < cur) : Takes sell L cur (nextPrice sell L cur rem) rem := by
  cases sell with
  | true =>
    simp only [Takes, nextPrice, ite_true]
    have hN : 0 < L * Q := Nat.mul_pos hL Q_pos
    have h : L * Q * cur ≤ nextA L cur rem * (L * Q + rem * cur) := (ceilDiv_le (by omega)).1 (Nat.le_refl _)
    have px : 0 < nextA L cur rem := Nat.pos_of_ne_zero fun z => by
      rw [z, Nat.zero_mul] at h
      have := Nat.mul_pos hN hc
      omega
    generalize nextA L cur rem = x at h px
    have h := Rat.natCast_le_natCast.2 h
    simp only [Rat.natCast_mul, Rat.natCast_add] at h
    have nx := rat_pos px
    have nc := rat_pos hc
    have qx : (0 : Rat) < (x : Rat)⁻¹ := Rat.inv_pos.2 (Rat.natCast_pos.2 px)
    have qc : (0 : Rat) < (cur : Rat)⁻¹ := Rat.inv_pos.2 (Rat.natCast_pos.2 hc)
    have m := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos qx qc))
    have e₁ : (L : Rat) * (Q : Rat) * (cur : Rat) * ((x : Rat)⁻¹ * (cur : Rat)⁻¹) = (L : Rat) * (Q : Rat) * (x : Rat)⁻¹ := by grind
    have e₂ : (x : Rat) * ((L : Rat) * (Q : Rat) + (rem : Rat) * (cur : Rat)) * ((x : Rat)⁻¹ * (cur : Rat)⁻¹) =
        (L : Rat) * (Q : Rat) * (cur : Rat)⁻¹ + (rem : Rat) := by grind
    rw [e₁, e₂] at m
    grind
  | false =>
    simp only [Takes, nextPrice, Bool.false_eq_true, ite_false, nextB]
    rw [← sol_frac (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact rat_le_of Q_pos (by rw [Nat.mul_comm L]; exact Nat.div_mul_le_self _ _)

theorem got_least {sell : Bool} {L cur x : Nat} (hx : 0 < x) (hc : 0 < cur) (way : if sell then x ≤ cur else cur ≤ x) :
    ((got sell L cur x : Nat) : Rat) ≤ if sell then (L : Rat) * (((cur : Rat) - (x : Rat)) / (Q : Rat)) else (L : Rat) * ((Q : Rat) * ((cur : Rat)⁻¹ - (x : Rat)⁻¹)) := by
  cases sell with
  | true =>
    simp only [ite_true] at way
    simp only [got, ite_true, deltaB, Bool.false_eq_true, ite_false]
    rw [← sol_frac way]; exact rat_floor Q_pos
  | false =>
    simp only [Bool.false_eq_true, ite_false] at way
    simp only [got, Bool.false_eq_true, ite_false, deltaA]
    rw [← tok_frac hc way]; exact rat_floor (Nat.mul_pos hx hc)

/-! ## An order's way -/

/-- The price goes from `p` to `x`: what came in covers what the ranges' worth in it grew by, and what went out what their other worth fell by. -/
def Moves (rs : List Range) (sell : Bool) (p x n out : Nat) : Prop :=
  if sell then worth (tokOf x) rs ≤ worth (tokOf p) rs + (n : Rat) ∧ worth (solOf x) rs + (out : Rat) ≤ worth (solOf p) rs
  else worth (solOf x) rs ≤ worth (solOf p) rs + (n : Rat) ∧ worth (tokOf x) rs + (out : Rat) ≤ worth (tokOf p) rs

theorem Moves.trans {rs : List Range} {sell : Bool} {p x y a b c d : Nat} (h : Moves rs sell p x a b) (k : Moves rs sell x y c d) :
    Moves rs sell p y (a + c) (b + d) := by
  unfold Moves at *
  rw [Rat.natCast_add, Rat.natCast_add]
  cases sell <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> constructor <;> grind

theorem Moves.more {rs : List Range} {sell : Bool} {p x a b c : Nat} (h : Moves rs sell p x a b) (l : a ≤ c) : Moves rs sell p x c b := by
  have l := Rat.natCast_le_natCast.2 l
  unfold Moves at *
  cases sell <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> constructor <;> grind

section
variable {cs : List Cell} {rs : List Range}

/-- **A lane pays for itself.** -/
theorem lane_moves (u : Up 0 cs) (ends : ∀ r ∈ rs, Ends cs r) {sell : Bool} {s : Spot} (pl : Placed (cs.map (tk rs)) s)
    (fl : s.liq = force rs (tickAt (cs.map (tk rs)) s.tick).price) {x n : Nat}
    (way : if sell then (tickAt (cs.map (tk rs)) s.tick).price ≤ x ∧ x ≤ s.price else s.price ≤ x ∧ x ≤ (tickAt (cs.map (tk rs)) (s.tick + 1)).price)
    (tk_ : Takes sell s.liq s.price x n) : Moves rs sell s.price x n (got sell s.liq s.price x) := by
  obtain ⟨lt, lo, hi, _⟩ := pl
  have lt : s.tick + 1 < cs.length := by simpa using lt
  have t := tickAt_map rs (cs := cs) (i := s.tick) (by omega)
  have t' := tickAt_map rs lt
  have gap := fun z (m : Has cs z) => gap_at u lt m
  have step := cellAt_step u lt
  have pos := (u.has (cellAt_has (cs := cs) (i := s.tick) (by omega))).1
  rw [t] at lo fl way
  rw [t'] at hi way
  have lo : (cellAt cs s.tick).price ≤ s.price := lo
  have hi : s.price ≤ (cellAt cs (s.tick + 1)).price := hi
  have fl : s.liq = force rs (cellAt cs s.tick).price := fl
  unfold Moves Takes at *
  cases sell with
  | true =>
    simp only [ite_true] at way tk_ ⊢
    have way : (cellAt cs s.tick).price ≤ x ∧ x ≤ s.price := way
    have g := got_least (sell := true) (L := s.liq) (x := x) (cur := s.price) (by omega) (by omega) way.2
    simp only [ite_true] at g
    have a := worth_lin (rs := rs) (f := tokOf x) (g := tokOf s.price) fun r m => tokOf_move (ends r m) step gap way.1 way.2 hi
    have b := worth_lin (rs := rs) (f := solOf s.price) (g := solOf x) fun r m => solOf_move (ends r m) step gap way.1 way.2 hi
    rw [← fl] at a b
    constructor <;> grind
  | false =>
    simp only [Bool.false_eq_true, ite_false] at way tk_ ⊢
    have way : s.price ≤ x ∧ x ≤ (cellAt cs (s.tick + 1)).price := way
    have g := got_least (sell := false) (L := s.liq) (x := x) (cur := s.price) (by omega) (by omega) way.1
    simp only [Bool.false_eq_true, ite_false] at g
    have a := worth_lin (rs := rs) (f := solOf x) (g := solOf s.price) fun r m => solOf_move (ends r m) step gap lo way.1 way.2
    have b := worth_lin (rs := rs) (f := tokOf s.price) (g := tokOf x) fun r m => tokOf_move (ends r m) step gap lo way.1 way.2
    rw [← fl] at a b
    constructor <;> grind

/-- Behind the next tick the ranges there are in force. -/
theorem behind_force (u : Up 0 cs) (ends : ∀ r ∈ rs, Ends cs r) {sell : Bool} {s : Spot} (pl : Placed (cs.map (tk rs)) s)
    (fl : s.liq = force rs (tickAt (cs.map (tk rs)) s.tick).price) (m : 0 < room (cs.map (tk rs)).length sell s.tick) :
    (behind (cs.map (tk rs)) sell s).toNat = force rs (tickAt (cs.map (tk rs)) (if sell then s.tick - 1 else s.tick + 1)).price := by
  have lt : s.tick + 1 < cs.length := by simpa using pl.tick
  rw [tickAt_map rs (by omega)] at fl
  have fl : s.liq = force rs (cellAt cs s.tick).price := fl
  cases sell with
  | true =>
    simp only [room, ite_true] at m
    have e : s.tick - 1 + 1 = s.tick := by omega
    have c := force_cross ends (by have := cellAt_step u (i := s.tick - 1) (by omega); exact this) fun z hz => gap_at u (i := s.tick - 1) (by omega) hz
    rw [e] at c
    simp only [behind, nextTick, ite_true]
    rw [tickAt_map rs (by omega), tickAt_map rs (by omega)]
    simp only [tk]
    omega
  | false =>
    have c := force_cross ends (cellAt_step u lt) fun z hz => gap_at u lt hz
    simp only [behind, nextTick, Bool.false_eq_true, ite_false]
    rw [tickAt_map rs lt]
    simp only [tk]
    omega

end

/-- What a lane of an order moved in lamports, and where: the tick at or below it, and the liquidity in force. -/
structure Lane where
  here : Nat
  liq : Nat
  lamports : Nat
  deriving DecidableEq

/-- The lane of an order that has `rem` left at `s`: to the next tick, or to where the rest takes the price. -/
def laneAt (ts : List Tick) (sell : Bool) (s : Spot) (rem : Nat) : Lane :=
  let t := target ts sell s
  let n := need sell s.liq s.price t
  ⟨(tickAt ts s.tick).price, s.liq, if sell then got sell s.liq s.price (if n ≤ rem then t else nextPrice sell s.liq s.price rem) else min n rem⟩

/-- The lanes of an order that is filled: `walk`, step by step. -/
def trail (ts : List Tick) (sell : Bool) : Nat → Spot → Nat → List Lane
  | 0, s, rem => [laneAt ts sell s rem]
  | left + 1, s, rem => laneAt ts sell s rem ::
      if need sell s.liq s.price (target ts sell s) < rem then
        trail ts sell left ⟨target ts sell s, (behind ts sell s).toNat, if sell then s.tick - 1 else s.tick + 1⟩
          (rem - need sell s.liq s.price (target ts sell s))
      else []

/-- A lane is of the ranges in force at a tick that is there. -/
def Lane.Of (cs : List Cell) (rs : List Range) (l : Lane) : Prop := l.liq = force rs l.here ∧ 0 < l.liq ∧ Has cs l.here

section
variable {cs : List Cell} {rs : List Range}

theorem short_way {sell : Bool} {s : Spot} (u : Up 0 cs) (pl : Placed (cs.map (tk rs)) s) {rem : Nat}
    (n : ¬ need sell s.liq s.price (target (cs.map (tk rs)) sell s) ≤ rem) :
    if sell then (tickAt (cs.map (tk rs)) s.tick).price ≤ nextPrice sell s.liq s.price rem ∧ nextPrice sell s.liq s.price rem ≤ s.price
    else s.price ≤ nextPrice sell s.liq s.price rem ∧ nextPrice sell s.liq s.price rem ≤ (tickAt (cs.map (tk rs)) (s.tick + 1)).price := by
  have st := stays u.rise pl n
  cases sell with
  | true =>
    have lo := st.lo
    simp only [nextPrice, ite_true] at lo ⊢
    exact ⟨lo, nextA_le pl.liq.1⟩
  | false =>
    have hi := st.hi
    simp only [nextPrice, Bool.false_eq_true, ite_false] at hi ⊢
    refine ⟨?_, hi⟩
    unfold nextB
    exact Nat.le_add_right _ _

theorem target_way {sell : Bool} {s : Spot} (u : Up 0 cs) (pl : Placed (cs.map (tk rs)) s) :
    0 < target (cs.map (tk rs)) sell s ∧
    (if sell then target (cs.map (tk rs)) sell s ≤ s.price else s.price ≤ target (cs.map (tk rs)) sell s) ∧
    if sell then (tickAt (cs.map (tk rs)) s.tick).price ≤ target (cs.map (tk rs)) sell s ∧ target (cs.map (tk rs)) sell s ≤ s.price
    else s.price ≤ target (cs.map (tk rs)) sell s ∧ target (cs.map (tk rs)) sell s ≤ (tickAt (cs.map (tk rs)) (s.tick + 1)).price := by
  have t := pl.tick
  cases sell with
  | true =>
    simp only [target, nextTick, ite_true]
    exact ⟨(Rise.get u.rise (by omega)).1, pl.lo, Nat.le_refl _, pl.lo⟩
  | false =>
    simp only [target, nextTick, Bool.false_eq_true, ite_false]
    exact ⟨(Rise.get u.rise t).1, pl.hi, pl.hi, Nat.le_refl _⟩

/-- **An order pays for what it changes.** After a walk the liquidity in force is that of the ranges there; what the order put in covers what the ranges'
worth grew by, and what it is owed is covered by what their other worth fell by. Each of its lanes was in ranges that were in force. -/
theorem walk_value (u : Up 0 cs) (ends : ∀ r ∈ rs, Ends cs r) {sell : Bool} {limit : Option Nat} : ∀ {left : Nat} {s s' : Spot} {rem out g : Nat},
    left = room (cs.map (tk rs)).length sell s.tick → Placed (cs.map (tk rs)) s →
    s.liq = force rs (tickAt (cs.map (tk rs)) s.tick).price → walk (cs.map (tk rs)) sell limit left s rem out = some (s', g) →
    s'.liq = force rs (tickAt (cs.map (tk rs)) s'.tick).price ∧ (∃ d, g = out + d ∧ Moves rs sell s.price s'.price rem d) ∧
      ∀ l ∈ trail (cs.map (tk rs)) sell left s rem, l.Of cs rs := by
  intro left
  induction left with
  | zero =>
    intro s s' rem out g e pl fl w
    have has : Has cs (tickAt (cs.map (tk rs)) s.tick).price := by
      have := pl.tick
      simp only [List.length_map] at this
      rw [tickAt_map rs (by omega)]; exact cellAt_has (by omega)
    unfold walk at w
    dsimp only at w
    split at w
    · split at w <;> cases w
    · rename_i n
      split at w
      · cases w
      · cases w
        have pos : 0 < s.price := Nat.lt_of_lt_of_le (Rise.get u.rise (by have := pl.tick; omega)).1 pl.lo
        refine ⟨fl, ⟨_, rfl, lane_moves u ends pl fl (short_way u pl n) (next_takes pl.liq.1 pos)⟩, fun l m => ?_⟩
        rw [trail, List.mem_singleton] at m
        subst m
        exact ⟨fl, pl.liq.1, has⟩
  | succ left ih =>
    intro s s' rem out g e pl fl w
    have has : Has cs (tickAt (cs.map (tk rs)) s.tick).price := by
      have := pl.tick
      simp only [List.length_map] at this
      rw [tickAt_map rs (by omega)]; exact cellAt_has (by omega)
    have first : (laneAt (cs.map (tk rs)) sell s rem).Of cs rs := ⟨fl, pl.liq.1, has⟩
    unfold walk at w
    dsimp only at w
    rw [trail]
    split at w
    · rename_i n
      split at w
      · cases w
      split at w
      · rename_i b
        obtain ⟨tp, tw, tw'⟩ := target_way (sell := sell) u pl
        have room_ : 0 < room (cs.map (tk rs)).length sell s.tick := by rw [← e]; exact Nat.succ_pos _
        have next := passes u.rise pl room_ b
        have nf := behind_force (sell := sell) u ends pl fl room_
        have lane := lane_moves u ends pl fl tw' (need_takes tp tw)
        by_cases q : rem = need sell s.liq s.price (target (cs.map (tk rs)) sell s)
        · rw [ite_eq_left q] at w
          cases w
          rw [ite_eq_right (show ¬ need sell s.liq s.price (target (cs.map (tk rs)) sell s) < rem by omega)]
          refine ⟨nf, ⟨_, rfl, lane.more n⟩, fun l m => ?_⟩
          rw [List.mem_singleton] at m
          subst m
          exact first
        · rw [ite_eq_right q] at w
          rw [ite_eq_left (show need sell s.liq s.price (target (cs.map (tk rs)) sell s) < rem by omega)]
          obtain ⟨a, ⟨d, gd, mv⟩, c⟩ := ih (by
            cases sell <;> simp only [room, ite_true, Bool.false_eq_true, ite_false] at e ⊢ <;> omega) next nf w
          refine ⟨a, ⟨got sell s.liq s.price (target (cs.map (tk rs)) sell s) + d, by omega, ?_⟩, fun l m => ?_⟩
          · have := lane.trans mv
            rwa [Nat.add_sub_cancel' n] at this
          · rcases List.mem_cons.1 m with rfl | m
            · exact first
            · exact c l m
      · cases w
    · rename_i n
      split at w
      · cases w
      · cases w
        have pos : 0 < s.price := Nat.lt_of_lt_of_le (Rise.get u.rise (by have := pl.tick; omega)).1 pl.lo
        refine ⟨fl, ⟨_, rfl, lane_moves u ends pl fl (short_way u pl n) (next_takes pl.liq.1 pos)⟩, fun l m => ?_⟩
        rw [ite_eq_right (show ¬ need sell s.liq s.price (target (cs.map (tk rs)) sell s) < rem by omega), List.mem_singleton] at m
        subst m
        exact first

end

#assert_std_axioms gap_at At.placed at_of_placed below_at inside_put inside_tidyFrom inside_bump force_cross worth_lin tok_frac need_takes next_takes
  got_least lane_moves behind_force walk_value

end PanZk.Zkvm.ProofFission.Clmm
