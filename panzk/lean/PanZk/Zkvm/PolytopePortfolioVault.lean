-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Zkvm.MarketPortfolio
import PanZk.ZkLean.ReflectiveTacticLratFarkas

/-!
# One collateral under a portfolio of several markets

`solana_squared::polytope_margin`. `Portfolio.cover` puts whole sets under each market by itself, as if every market could come to its worst at once. Markets that read the
same feeds cannot. Here a vault holds the long legs of a program as notes of their markets, owes the short legs as bearer claims of its own, and has one amount of money for the
worst that the markets can come to together.

What they can come to together is `JointAttainable`: there is one history of the chains, and each market has its rule's number of it **or `failure`**. Any of them may fail by
itself, for nobody may have shown its evidence in time. So a long leg of one market stands against a short leg of another only with what it is paid when its own market fails
(`tooth_same_rule_hedge_needs_collateral`, `failure_row_nets`): short legs that exclude each other net freely, long against short nets through the failure row.

* `Atom`, `valueAt`, `eval_value`: a rule is a function of the numbers of its paths and medians, for all of which one history answers.
* `Envelope`: what the legs of a market are paid in each cell of its number, exactly for ranges and between bounds for splines.
* `Cert`: the markets in groups, each checked over the cells of its own atoms against a sum of thresholds `u ≤ atom`; and Farkas multipliers that bound the thresholds of all
  groups together. One group is full enumeration; many are a linear program. `follows` are the inequalities between thresholds of paths over one window: the least is at most the
  last, a level that was touched is at most the most.
* `margin_sound`: an accepted certificate covers. `farkas_lia_covers`: so does one whose multipliers an accepted run of `R_farkas_lia` had, which nobody else then sees.
* `VStep`: the vault. `polytope_vault_zero_liquidation`: along any run what it has covers what it owes at every joint outcome that is left; nobody is asked for more, and there is
  no step that takes a position from anybody.
* `polytope_holder_unilateral_exit`: a claim is paid by steps that its holder can take alone. With a certificate for prompt payment, from when its own market has an outcome or is
  over; with any certificate, from when all are over. Money of long legs comes when their markets settle, so without the first a claim that is known early can have to wait.
* `polytope_strictly_beats_separable_cover`: four bands of one price need one set, where `cover` has four, when failure pays the sold legs nothing.
  `even_failure_costs`: when it pays every leg its part they need two sets less an atom.
-/

namespace PanZk.Zkvm.SolanaSquared.PolytopeVault

open PanZk.Zkvm.SolanaSquared.PartitionMarket
open PanZk.Zkvm.SolanaSquared.MarketRule
open PanZk.Zkvm.SolanaSquared.Portfolio
open PanZk.Bushel.UnimodularClearing (sumGoods sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg sumGoods_le)
open PanZk.ZkLean.ReflectiveTacticBooks (LinIneq LinSystem dotInt farkas_unsat_sound LinSysAt farkasLiaBook_sound reflectiveTacticsSemBook)

set_option autoImplicit false

/-! ## Sums -/

theorem sum_range (f : Nat → Int) : ∀ n : Nat, ((List.range n).map f).sum = sumGoods n f
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_range f n]; simp [sumGoods]

theorem sum_perm {α : Type} (f : α → Int) {l m : List α} (h : l.Perm m) : (l.map f).sum = (m.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem sum_flatMap {α β : Type} (f : β → Int) (g : α → List β) : ∀ l : List α, ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum
  | [] => rfl
  | x :: l => by simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_flatMap f g l]

theorem sum_le {α : Type} (f g : α → Int) : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Int.le_refl _
  | x :: l, h => by
    have h₁ := h x List.mem_cons_self
    have h₂ := sum_le f g (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]; omega

/-- A sum changed at one place. -/
theorem sumGoods_change {f g : Nat → Int} {k : Nat} : ∀ {n : Nat}, k < n → (∀ i < n, i ≠ k → g i = f i) → sumGoods n g = sumGoods n f + (g k - f k)
  | n + 1, hk, h => by
    simp only [sumGoods]
    by_cases e : k = n
    · subst e; rw [sumGoods_congr fun i hi => h i (by omega) (by omega)]; omega
    · rw [sumGoods_change (n := n) (by omega) fun i hi => h i (by omega), h n (by omega) (Ne.symm e)]; omega

/-- A sum of what is not above nothing is at most any of its terms. -/
theorem sumGoods_le_term {f : Nat → Int} {k : Nat} : ∀ {n : Nat}, k < n → (∀ i < n, f i ≤ 0) → sumGoods n f ≤ f k
  | n + 1, hk, h => by
    have rest : ∀ m ≤ n, sumGoods m f ≤ 0 := fun m hm => by
      have := sumGoods_le m f (fun _ => 0) fun i hi => h i (by omega)
      rwa [sumGoods_zero] at this
    simp only [sumGoods]
    by_cases e : k = n
    · subst e; have := rest k (Nat.le_refl _); omega
    · have := sumGoods_le_term (f := f) (k := k) (n := n) (by omega) fun i hi => h i (by omega)
      have := h n (by omega); omega

/-- Each thing once. -/
def once {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: l => if x ∈ once l then once l else x :: once l

theorem mem_once {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ once l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: l => by
    have ih := mem_once (x := x) (l := l)
    simp only [once]
    split
    · next h =>
      rw [List.mem_cons, ih]
      exact ⟨.inr, fun e => e.elim (fun e => by subst e; exact mem_once.1 h) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

/-! ## What the markets can come to together -/

/-- **One history of the chains for all of them, and any of them may have failed.** -/
def JointAttainable {Ω : Type} (N : Nat) (Ms : Nat → Market Ω) (ω : Nat → Outcome Ω) : Prop :=
  ∃ V : View, ∀ m < N, ByState (Ms m) V (ω m)

/-- A number that a rule takes from the chains. -/
inductive Atom where
  | path (p : Path)
  | median (of : List Path)
  deriving DecidableEq, Repr

/-- The samples of a path, `0` where the history has none. -/
def readings (V : View) (p : Path) : List Nat := p.window.times.map fun t => p.read.of ((V p.feed t).getD 0)

def Atom.num (V : View) : Atom → Nat
  | .path p => p.stat.of (readings V p)
  | .median l => (medianOf (l.map fun p => p.stat.of (readings V p))).getD 0

/-- What a rule comes to where its atoms are `a`. -/
def valueAt (a : Atom → Nat) : Rule → Nat
  | .path p => a (.path p)
  | .median l => a (.median l)
  | .joint x cuts y cuts' => cellOf cuts (valueAt a x) * (cuts'.length + 1) + cellOf cuts' (valueAt a y)
  | .given x cuts row y cuts' => if cellOf cuts (valueAt a x) = row then cellOf cuts' (valueAt a y) else cuts'.length + 1

/-- The history with `0` for all that it does not have. -/
def whole (V : View) : View := fun f t => some ((V f t).getD 0)

theorem part_whole (V : View) : Part V (whole V) := fun f t x h => by simp [whole, h]

theorem path_num {V : View} {p : Path} {x : Nat} (h : p.eval V = some x) : x = p.stat.of (readings V p) := by
  have some_ : p.window.count ≠ 0 := fun e => by simp [Path.eval, e] at h
  have all : allOf (p.samples (whole V)) = some (readings V p) := by
    have : p.samples (whole V) = (readings V p).map some := by simp [Path.samples, readings, whole]
    rw [this]; exact allOf_map _
  exact Option.some.inj ((Path.eval_mono (part_whole V) h).symm.trans (Path.eval_full some_ all))

/-- **Every rule's number is a function of the atoms of one history.** -/
theorem eval_value {V : View} : ∀ {r : Rule} {x : Nat}, r.eval V = some x → x = valueAt (Atom.num V) r
  | .path _, _, h => path_num h
  | .median l, x, h => by
    obtain ⟨xs, hxs, m⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, all⟩ := allOf_paths hxs
    have e' : xs = l.map fun p => p.stat.of (readings V p) := e.trans (List.map_congr_left fun p hp => path_num (all p hp))
    simp only [valueAt, Atom.num]
    rw [← e', m]; rfl
  | .joint a cuts b cuts', z, h => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [valueAt, ← eval_value hx, ← eval_value hy]
  | .given a cuts row b cuts', z, h => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [valueAt, ← eval_value hx]
    split at h
    · next c =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [ite_eq_left c, ← eval_value hy]
    · next c => rw [ite_eq_right c]; exact (Option.some.inj h).symm

/-! ## Cells -/

/-- The highest of `G` that `x` has reached. -/
def round (G : List Nat) (x : Nat) : Nat := mostOf (G.filter (· ≤ x))

theorem mostOf_le {x : Nat} : ∀ {l : List Nat}, (∀ y ∈ l, y ≤ x) → mostOf l ≤ x
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.max_le.2 ⟨h _ List.mem_cons_self, mostOf_le fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- A number and its round have reached the same of `G`. -/
theorem le_round {G : List Nat} {x g : Nat} (hg : g ∈ G) : g ≤ round G x ↔ g ≤ x :=
  ⟨fun h => Nat.le_trans h (mostOf_le fun _ hy => of_decide_eq_true (List.mem_filter.1 hy).2),
    fun h => le_mostOf (List.mem_filter.2 ⟨hg, decide_eq_true h⟩)⟩

theorem round_mem (G : List Nat) (x : Nat) : round G x ∈ 0 :: G := by
  unfold round
  by_cases h : G.filter (· ≤ x) = []
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_filter.1 (mostOf_mem h)).1

theorem cellOf_round {G cuts : List Nat} (h : ∀ c ∈ cuts, c ∈ G) (x : Nat) : cellOf cuts (round G x) = cellOf cuts x :=
  List.countP_congr fun c hc => by simp only [decide_eq_true_eq]; exact le_round (h c hc)

def atomsOf : Rule → List Atom
  | .path p => [.path p]
  | .median l => [.median l]
  | .joint a _ b _ | .given a _ _ b _ => atomsOf a ++ atomsOf b

/-- The cuts inside a rule. -/
def testsOf : Rule → List Nat
  | .path _ | .median _ => []
  | .joint a cuts b cuts' | .given a cuts _ b cuts' => cuts ++ cuts' ++ (testsOf a ++ testsOf b)

/-- **A rule sees its atoms by their cells alone.** -/
theorem value_round {G : List Nat} {a a' : Atom → Nat} : ∀ {r : Rule}, (∀ x ∈ atomsOf r, a' x = round G (a x)) → (∀ c ∈ testsOf r, c ∈ G) →
    ∀ {cuts : List Nat}, (∀ c ∈ cuts, c ∈ G) → cellOf cuts (valueAt a' r) = cellOf cuts (valueAt a r)
  | .path _, same, _, cuts, h | .median _, same, _, cuts, h => by
    simp only [valueAt]; rw [same _ (by simp [atomsOf])]; exact cellOf_round h _
  | .joint x c y c', same, inside, cuts, h | .given x c _ y c', same, inside, cuts, h => by
    have hx := value_round (r := x) (fun z hz => same z (List.mem_append_left _ hz)) (fun z hz => inside z (by simp [testsOf, hz]))
      (cuts := c) fun z hz => inside z (by simp [testsOf, hz])
    have hy := value_round (r := y) (fun z hz => same z (List.mem_append_right _ hz)) (fun z hz => inside z (by simp [testsOf, hz]))
      (cuts := c') fun z hz => inside z (by simp [testsOf, hz])
    simp only [valueAt, hx, hy]

/-- `k` at all rounds of the atoms `l`. -/
def sweep (G : List Nat) (k : (Atom → Nat) → Bool) : List Atom → (Atom → Nat) → Bool
  | [], a => k a
  | x :: l, a => (0 :: G).all fun v => sweep G k l fun y => if y = x then v else a y

theorem sweep_sound {G : List Nat} {k : (Atom → Nat) → Bool} (a : Atom → Nat) : ∀ {l : List Atom} {a₀ : Atom → Nat}, sweep G k l a₀ = true →
    ∃ a', k a' = true ∧ ∀ x, x ∈ l ∨ a₀ x = round G (a x) → a' x = round G (a x)
  | [], a₀, h => ⟨a₀, h, fun _ hx => hx.elim nofun id⟩
  | x :: l, a₀, h => by
    obtain ⟨a', ka, same⟩ := sweep_sound a (List.all_eq_true.1 h _ (round_mem G (a x)))
    refine ⟨a', ka, fun y hy => same y ?_⟩
    by_cases e : y = x
    · subst e; exact .inr (ite_eq_left rfl)
    · rcases hy with hy | hy
      · exact .inl ((List.mem_cons.1 hy).resolve_left e)
      · exact .inr ((ite_eq_right e).trans hy)

/-! ## What legs are paid in a cell -/

/-- Bounds on what each leg of a market is paid while its number is in a cell of `cuts`. -/
structure Envelope {Ω : Type} (M : Market Ω) where
  cuts : List Nat
  lo : Nat → Nat → Nat
  hi : Nat → Nat → Nat
  holds : ∀ x i, i < M.K → lo (cellOf cuts x) i ≤ M.pays.pay (.valid (M.decode x)) i ∧ M.pays.pay (.valid (M.decode x)) i ≤ hi (cellOf cuts x) i

/-- What holders of `c i` of each leg `i` are paid. -/
def rowAt {Ω : Type} (M : Market Ω) (c : Nat → Int) (ω : Outcome Ω) : Int := sumGoods M.K fun i => c i * M.pays.pay ω i

def rowLow {Ω : Type} {M : Market Ω} (E : Envelope M) (c : Nat → Int) (cell : Nat) : Int :=
  sumGoods M.K fun i => if 0 ≤ c i then c i * E.lo cell i else c i * E.hi cell i

theorem rowLow_le {Ω : Type} {M : Market Ω} (E : Envelope M) (c : Nat → Int) (x : Nat) :
    rowLow E c (cellOf E.cuts x) ≤ rowAt M c (.valid (M.decode x)) := by
  refine sumGoods_le _ _ _ fun i hi => ?_
  obtain ⟨lo, up⟩ := E.holds x i hi
  split
  · next h => exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 lo) h
  · next h => exact Int.mul_le_mul_of_nonpos_left (by omega) (Int.ofNat_le.2 up)

/-- The least that a market comes to while its number is in a cell: it may fail, and for prompt payment it may also not have come to anything yet. -/
def floorAt {Ω : Type} {M : Market Ω} (prompt : Bool) (E : Envelope M) (c : Nat → Int) (cell : Nat) : Int :=
  let f := min (rowAt M c .failure) (rowLow E c cell)
  if prompt then min 0 f else f

/-- Ranges of a number, whose failure pays `fail`. With cuts `1, 2, …` the legs are the cells of a joint or a conditional rule. -/
def rangesMarket (Q : Nat) (pos : 0 < Q) (cuts : List Nat) (fail : Basis Unit (cuts.length + 1) Q) (rule : Rule) (opens deadline : Nat) : Market Nat where
  K := cuts.length + 1
  Q := Q
  worth := pos
  basis := ranges Q cuts
  fail := fail
  rule := rule
  decode := id
  opens := opens
  deadline := deadline

/-- When nobody could say, leg `j` has all. -/
def failTo (Q K j : Nat) (h : j < K) : Basis Unit K Q := categorical Q (fun _ => j) fun _ => h

def Envelope.ofRanges (Q : Nat) (pos : 0 < Q) (cuts : List Nat) (fail : Basis Unit (cuts.length + 1) Q) (rule : Rule) (opens deadline : Nat) :
    Envelope (rangesMarket Q pos cuts fail rule opens deadline) where
  cuts := cuts
  lo cell i := if i = cell then Q else 0
  hi cell i := if i = cell then Q else 0
  holds _ _ _ := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- A forecast by splines. -/
def splineMarket (Q cells h d : Nat) (pos : 0 < Q) (some_ : 0 < cells) (wide : 0 < h) (fail : Basis Unit (cells + d) Q) (rule : Rule) (opens deadline : Nat) :
    Market Nat where
  K := cells + d
  Q := Q
  worth := pos
  basis := spline Q cells h d some_ wide
  fail := fail
  rule := rule
  decode := id
  opens := opens
  deadline := deadline

theorem cellOf_steps {h : Nat} (wide : 0 < h) (x : Nat) : ∀ n : Nat, cellOf ((List.range n).map fun k => (k + 1) * h) x = min (x / h) n
  | 0 => by simp [cellOf]
  | n + 1 => by
    have ih := cellOf_steps wide x n
    unfold cellOf at ih ⊢
    rw [List.range_succ, List.map_append, List.countP_append, ih]
    have : (n + 1) * h ≤ x ↔ n + 1 ≤ x / h := (Nat.le_div_iff_mul_le wide).symm
    simp only [List.map_cons, List.map_nil, List.countP_singleton, decide_eq_true_eq, this]
    split <;> omega

/-- In a cell of its scale a spline market pays its `d + 1` legs there, and no other. -/
def Envelope.ofSpline (Q cells h d : Nat) (pos : 0 < Q) (some_ : 0 < cells) (wide : 0 < h) (fail : Basis Unit (cells + d) Q) (rule : Rule) (opens deadline : Nat) :
    Envelope (splineMarket Q cells h d pos some_ wide fail rule opens deadline) where
  cuts := (List.range (cells - 1)).map fun k => (k + 1) * h
  lo _ _ := 0
  hi cell i := if cell ≤ i ∧ i ≤ cell + d then Q else 0
  holds x i hi := by
    refine ⟨Nat.zero_le _, ?_⟩
    rw [cellOf_steps wide]
    show (spline Q cells h d some_ wide).pay x i ≤ _
    split
    · exact Basis.pay_le _ _ hi
    · next far => rw [spline_local (by simp only [place]; omega)]; exact Nat.zero_le _

/-- Of any market this much is known. -/
def Envelope.ofAny {Ω : Type} (M : Market Ω) : Envelope M where
  cuts := []
  lo _ _ := 0
  hi _ _ := M.Q
  holds _ _ hi := ⟨Nat.zero_le _, M.pays.pay_le _ hi⟩

/-! ## Thresholds -/

/-- That an atom has reached a level. -/
structure Lit where
  atom : Atom
  level : Nat
  deriving DecidableEq, Repr

def Lit.val (a : Atom → Nat) (l : Lit) : Int := if l.level ≤ a l.atom then 1 else 0

/-- Of any samples the one statistic is at most the other. -/
def under : Stat → Stat → Bool
  | .least, .last | .least, .mean | .least, .most | .last, .most | .mean, .most => true
  | _, _ => false

def isSample : Stat → Bool
  | .last | .mean | .least | .most => true
  | _ => false

/-- When `s` has reached `u`, `t` has reached `v`. -/
def statFollows (s : Stat) (u : Nat) (t : Stat) (v : Nat) : Bool :=
  match s, t with
  | .touches up l, .touches up' l' => up == up' && (if up then decide (l' ≤ l) else decide (l ≤ l')) && decide (1 ≤ u) && decide (v ≤ 1)
  | .touches true l, .most => decide (1 ≤ u) && decide (v ≤ l)
  | s, .touches true l => isSample s && decide (l ≤ u) && decide (1 ≤ u) && decide (v ≤ 1)
  | s, t => under s t && decide (v ≤ u)

theorem last_mem {l : List Nat} (h : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; exact List.getLast_mem h

theorem under_le {s t : Stat} (h : under s t = true) (l : List Nat) : s.of l ≤ t.of l := by
  by_cases e : l = []
  · subst e; cases s <;> cases t <;> simp_all [under, Stat.of, leastOf, mostOf]
  · obtain ⟨lm, mm, between⟩ := least_most e
    have last := between _ (last_mem e)
    have mean := mean_between e between
    cases s <;> cases t <;> first | exact last.1 | exact last.2 | exact mean.1 | exact mean.2 | exact (between _ lm).2 | exact absurd h (by simp [under])

theorem sample_le_most {s : Stat} (h : isSample s = true) (l : List Nat) : s.of l ≤ Stat.most.of l := by
  cases s <;> first | exact Nat.le_refl _ | exact under_le rfl l | exact absurd h (by simp [isSample])

theorem touched {up : Bool} {level u : Nat} {l : List Nat} (pos : 1 ≤ u) (h : u ≤ (Stat.touches up level).of l) : ∃ y ∈ l, hits up level y = true := by
  simp only [Stat.of] at h
  split at h
  · next e => exact List.any_eq_true.1 e
  · omega

theorem touches_of {up : Bool} {level : Nat} {l : List Nat} {y : Nat} (hy : y ∈ l) (h : hits up level y = true) : (Stat.touches up level).of l = 1 := by
  simp only [Stat.of]; exact ite_eq_left (List.any_eq_true.2 ⟨y, hy, h⟩)

theorem statFollows_sound {s t : Stat} {u v : Nat} (h : statFollows s u t v = true) {l : List Nat} (hs : u ≤ s.of l) : v ≤ t.of l := by
  have plain : (under s t && decide (v ≤ u)) = true → v ≤ t.of l := fun h => by
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.le_trans h.2 (Nat.le_trans hs (under_le h.1 l))
  have reach : ∀ level, (isSample s && decide (level ≤ u) && decide (1 ≤ u) && decide (v ≤ 1)) = true → v ≤ (Stat.touches true level).of l := fun level h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨smp, le⟩, pos⟩, one⟩ := h
    have top := Nat.le_trans hs (sample_le_most smp l)
    have some_ : l ≠ [] := fun e => by subst e; simp only [Stat.of, mostOf] at top; omega
    rw [touches_of (y := Stat.most.of l) (mostOf_mem some_) (by simp only [hits, ite_true, decide_eq_true_eq]; omega)]; exact one
  unfold statFollows at h
  split at h
  · next up a up' b =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, le⟩, pos⟩, one⟩ := h
    obtain ⟨y, hy, hit⟩ := touched pos hs
    refine Nat.le_trans one (Nat.le_of_eq (touches_of hy ?_).symm)
    cases up <;> simp only [hits, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hit le ⊢ <;> omega
  · next a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨y, hy, hit⟩ := touched h.1 hs
    simp only [hits, ite_true, decide_eq_true_eq] at hit
    exact Nat.le_trans h.2 (Nat.le_trans hit (le_mostOf hy))
  · exact reach _ h
  · exact plain h

/-- When the one threshold is reached so is the other, on every history. -/
def follows (a b : Lit) : Bool :=
  (decide (a.atom = b.atom) && decide (b.level ≤ a.level)) ||
    match a.atom, b.atom with
    | .path p, .path q => decide (p.feed = q.feed ∧ p.read = q.read ∧ p.window = q.window) && statFollows p.stat a.level q.stat b.level
    | _, _ => false

theorem follows_sound {a b : Lit} (h : follows a b = true) (V : View) : a.val (Atom.num V) ≤ b.val (Atom.num V) := by
  have key : a.level ≤ a.atom.num V → b.level ≤ b.atom.num V := by
    intro ha
    simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨e, le⟩ | h
    · rw [← e]; exact Nat.le_trans le ha
    · obtain ⟨x, u⟩ := a
      obtain ⟨y, v⟩ := b
      cases x <;> cases y <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      next p q =>
      obtain ⟨⟨f, r, w⟩, s⟩ := h
      have same : readings V p = readings V q := by simp only [readings, f, r, w]
      simp only [Atom.num, same] at ha ⊢
      exact statFollows_sound s ha
  unfold Lit.val
  split
  · next ha => rw [ite_eq_left (key ha)]; exact Int.le_refl _
  · split <;> decide

/-! ## Certificates -/

/-- Markets that are checked together: over the cells of their atoms they come to `base` at least, and `pot k` where threshold `k` is reached, in units. -/
structure Group where
  markets : List Nat
  base : Int
  pot : List Int
  deriving DecidableEq, Repr

structure Cert where
  /-- What the numbers of the certificate are counted in. -/
  unit : Nat
  lits : List Lit
  groups : List Group
  /-- Pairs of thresholds of which the second follows from the first. -/
  links : List (Nat × Nat)
  /-- Farkas multipliers, one a row of `marginSystem`. -/
  weights : List Nat
  deriving DecidableEq, Repr

def valOf (lits : List Lit) (a : Atom → Nat) (k : Nat) : Int :=
  match lits[k]? with
  | some l => l.val a
  | none => 0

/-- The thresholds that a group has something on. -/
def usedLits (lits : List Lit) (pot : List Int) : List Lit := (List.range lits.length).filterMap fun k => if pot.getD k 0 = 0 then none else lits[k]?

theorem mem_usedLits {lits : List Lit} {pot : List Int} {k : Nat} {l : Lit} (h : lits[k]? = some l) (some_ : pot.getD k 0 ≠ 0) : l ∈ usedLits lits pot := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.1 h
  exact List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, by rw [ite_eq_right some_]; exact h⟩

def weightOf (groups : List Group) (k : Nat) : Int := (groups.map fun g => g.pot.getD k 0).sum
def baseOf (groups : List Group) : Int := (groups.map Group.base).sum

/-- **What cannot be**: thresholds between `0` and `1`, each at most those that follow from it, at which the groups come to less than `posted` units under nothing. -/
def marginSystem (c : Cert) (posted : Nat) : LinSystem :=
  let n := c.lits.length
  ⟨(List.range n).map (weightOf c.groups), -(posted + baseOf c.groups) - 1⟩ ::
    (((List.range n).map fun k => ⟨(List.range n).map fun j => if j = k then 1 else 0, 1⟩) ++
      (((List.range n).map fun k => ⟨(List.range n).map fun j => if j = k then -1 else 0, 0⟩) ++
        c.links.map fun e => ⟨(List.range n).map fun j => (if j = e.1 then 1 else 0) - (if j = e.2 then 1 else 0), 0⟩))

section
variable {Ω : Type} (N : Nat) (Ms : Nat → Market Ω) (env : ∀ m, Envelope (Ms m)) (coef : Nat → Nat → Int) (prompt : Bool)

def groupAtoms (c : Cert) (g : Group) : List Atom := once (g.markets.flatMap (fun m => atomsOf (Ms m).rule) ++ (usedLits c.lits g.pot).map Lit.atom)
def groupGrid (c : Cert) (g : Group) : List Nat :=
  once (g.markets.flatMap (fun m => (env m).cuts ++ testsOf (Ms m).rule) ++ (usedLits c.lits g.pot).map Lit.level)

/-- The least that the markets of a group come to together where the atoms are `a`. -/
def groupFloor (g : Group) (a : Atom → Nat) : Int :=
  (g.markets.map fun m => floorAt prompt (env m) (coef m) (cellOf (env m).cuts (valueAt a (Ms m).rule))).sum

def groupOk (c : Cert) (g : Group) : Bool :=
  sweep (groupGrid Ms env c g)
    (fun a => decide ((c.unit : Int) * (g.base + sumGoods c.lits.length fun k => g.pot.getD k 0 * valOf c.lits a k) ≤ groupFloor Ms env coef prompt g a))
    (groupAtoms Ms c g) fun _ => 0

def linkOk (c : Cert) (e : Nat × Nat) : Bool :=
  match c.lits[e.1]?, c.lits[e.2]? with
  | some a, some b => follows a b
  | _, _ => false

/-- Every market is in one group, each group keeps its bound, and each link follows. -/
def certShape (c : Cert) : Bool :=
  (c.groups.flatMap Group.markets).isPerm (List.range N) && c.groups.all (groupOk Ms env coef prompt c) && c.links.all (linkOk c)

end

def farkasOk (nVars : Nat) (sys : LinSystem) (lam : List Nat) : Bool :=
  decide (∀ q ∈ sys, q.coeffs.length = nVars) &&
  decide (∀ j < nVars, (List.range sys.length).foldl (fun acc i => acc + Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0) 0 = 0) &&
  decide ((List.range sys.length).foldl (fun acc i => acc + Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).rhs) 0 < 0)

/-- **The check**: `posted` money under `coef m i` of each leg. -/
def checkPolytopeMarginCert {Ω : Type} (N : Nat) (Ms : Nat → Market Ω) (env : ∀ m, Envelope (Ms m)) (coef : Nat → Nat → Int) (prompt : Bool) (posted : Nat) (c : Cert) : Bool :=
  certShape N Ms env coef prompt c && farkasOk c.lits.length (marginSystem c (posted / c.unit)) c.weights

/-! ### What it says -/

theorem foldl_range (g : Nat → Int) : ∀ n : Nat, (List.range n).foldl (fun acc j => acc + g j) 0 = sumGoods n g
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, foldl_range g n]; rfl

theorem dot_range (n : Nat) (f x : Nat → Int) : dotInt ((List.range n).map f) x = sumGoods n fun k => f k * x k := by
  unfold dotInt
  rw [foldl_range, List.length_map, List.length_range]
  exact sumGoods_congr fun k hk => by simp [List.getD_eq_getElem?_getD, hk]

theorem pick (n k : Nat) (hk : k < n) (c : Int) (x : Nat → Int) : sumGoods n (fun j => (if j = k then c else 0) * x j) = c * x k := by
  rw [sumGoods_one hk fun j _ ne => by rw [ite_eq_right ne, Int.zero_mul], ite_eq_left rfl]

theorem valOf_unit (lits : List Lit) (a : Atom → Nat) (k : Nat) : 0 ≤ valOf lits a k ∧ valOf lits a k ≤ 1 := by
  unfold valOf; split
  · unfold Lit.val; split <;> decide
  · decide

/-- Where the system has no solution, no history takes the groups below what is posted. -/
theorem thresholds_bounded {c : Cert} {posted : Nat} (links : c.links.all (linkOk c) = true) (unsat : LinSystem.Unsat (marginSystem c posted)) (V : View) :
    0 ≤ (posted : Int) + (baseOf c.groups + sumGoods c.lits.length fun k => weightOf c.groups k * valOf c.lits (Atom.num V) k) := by
  refine Classical.byContradiction fun low => unsat (valOf c.lits (Atom.num V)) fun q hq => ?_
  unfold LinIneq.Sat
  simp only [marginSystem, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨e, he, rfl⟩
  · rw [dot_range]; dsimp only; omega
  · rw [dot_range, pick _ _ hk]; have := (valOf_unit c.lits (Atom.num V) k).2; dsimp only; omega
  · rw [dot_range, pick _ _ hk]; have := (valOf_unit c.lits (Atom.num V) k).1; dsimp only; omega
  · have ok := List.all_eq_true.1 links e he
    unfold linkOk at ok
    split at ok
    · next a b ha hb =>
      rw [dot_range]
      dsimp only
      rw [sumGoods_congr (g := fun j => (if j = e.1 then 1 else 0) * valOf c.lits (Atom.num V) j - (if j = e.2 then 1 else 0) * valOf c.lits (Atom.num V) j)
        fun j _ => Int.sub_mul _ _ _, sumGoods_sub, pick _ _ (List.getElem?_eq_some_iff.1 ha).1, pick _ _ (List.getElem?_eq_some_iff.1 hb).1]
      have := follows_sound ok V
      simp only [valOf, ha, hb]; omega
    · cases ok

section
variable {Ω : Type} {N : Nat} {Ms : Nat → Market Ω} {env : ∀ m, Envelope (Ms m)} {coef : Nat → Nat → Int} {prompt : Bool}

/-- What is paid of a market that counts. -/
def term (Ms : Nat → Market Ω) (coef : Nat → Nat → Int) (ω : Nat → Outcome Ω) (sub : Nat → Bool) (m : Nat) : Int :=
  if sub m then rowAt (Ms m) (coef m) (ω m) else 0

theorem floor_le {V : View} {ω : Nat → Outcome Ω} {sub : Nat → Bool} {m : Nat} (by_ : ByState (Ms m) V (ω m)) (all : prompt = false → sub m = true) :
    floorAt prompt (env m) (coef m) (cellOf (env m).cuts (valueAt (Atom.num V) (Ms m).rule)) ≤ term Ms coef ω sub m := by
  have key : min (rowAt (Ms m) (coef m) .failure) (rowLow (env m) (coef m) (cellOf (env m).cuts (valueAt (Atom.num V) (Ms m).rule))) ≤ rowAt (Ms m) (coef m) (ω m) := by
    rcases by_ with e | ⟨x, hx, e⟩
    · rw [e]; exact Int.min_le_left _ _
    · rw [e, ← eval_value hx]; exact Int.le_trans (Int.min_le_right _ _) (rowLow_le _ _ _)
  simp only [floorAt, term]
  cases prompt with
  | false => rw [all rfl]; exact key
  | true =>
    simp only [ite_true]
    split
    · exact Int.le_trans (Int.min_le_right _ _) key
    · exact Int.min_le_left _ _

theorem group_bound {c : Cert} {g : Group} (ok : groupOk Ms env coef prompt c g = true) {V : View} {ω : Nat → Outcome Ω} {sub : Nat → Bool}
    (by_ : ∀ m ∈ g.markets, ByState (Ms m) V (ω m)) (all : prompt = false → ∀ m ∈ g.markets, sub m = true) :
    (c.unit : Int) * (g.base + sumGoods c.lits.length fun k => g.pot.getD k 0 * valOf c.lits (Atom.num V) k) ≤ (g.markets.map (term Ms coef ω sub)).sum := by
  obtain ⟨a', ka, same⟩ := sweep_sound (Atom.num V) ok
  have at_ : ∀ x ∈ groupAtoms Ms c g, a' x = round (groupGrid Ms env c g) (Atom.num V x) := fun x hx => same x (.inl hx)
  have vals : ∀ k < c.lits.length, g.pot.getD k 0 * valOf c.lits (Atom.num V) k = g.pot.getD k 0 * valOf c.lits a' k := fun k _ => by
    by_cases z : g.pot.getD k 0 = 0
    · rw [z, Int.zero_mul, Int.zero_mul]
    · unfold valOf
      split
      · next l hl =>
        have mem := mem_usedLits hl z
        have h₁ := at_ l.atom (mem_once.2 (List.mem_append_right _ (List.mem_map_of_mem mem)))
        have h₂ : l.level ∈ groupGrid Ms env c g := mem_once.2 (List.mem_append_right _ (List.mem_map_of_mem mem))
        simp only [Lit.val, h₁, le_round h₂]
      · rfl
  rw [sumGoods_congr vals]
  refine Int.le_trans (of_decide_eq_true ka) (sum_le _ _ fun m hm => ?_)
  have cell := value_round (G := groupGrid Ms env c g) (a := Atom.num V) (a' := a') (r := (Ms m).rule)
    (fun x hx => at_ x (mem_once.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, hx⟩))))
    (fun x hx => mem_once.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, List.mem_append_right _ hx⟩)))
    (cuts := (env m).cuts) (fun x hx => mem_once.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, List.mem_append_left _ hx⟩)))
  rw [cell]
  exact floor_le (by_ m hm) fun e => all e m hm

theorem groups_sum (unit : Int) (n : Nat) (z : Nat → Int) : ∀ gs : List Group,
    (gs.map fun g => unit * (g.base + sumGoods n fun k => g.pot.getD k 0 * z k)).sum = unit * (baseOf gs + sumGoods n fun k => weightOf gs k * z k)
  | [] => by simp [baseOf, weightOf, sumGoods_zero]
  | g :: gs => by
    have ih := groups_sum unit n z gs
    simp only [baseOf, weightOf, List.map_cons, List.sum_cons, Int.add_mul, sumGoods_add] at ih ⊢
    rw [ih, ← Int.mul_add]; congr 1; omega

/-- **An accepted certificate covers.** Whatever one history makes of the markets, whichever of them fail and, for prompt payment, whichever have not come to anything yet, the
legs and what is posted are together not below nothing. -/
theorem margin_sound {c : Cert} {posted : Nat} (shape : certShape N Ms env coef prompt c = true) (unsat : LinSystem.Unsat (marginSystem c (posted / c.unit)))
    {ω : Nat → Outcome Ω} (at_ : JointAttainable N Ms ω) {sub : Nat → Bool} (all : prompt = false → ∀ m < N, sub m = true) :
    0 ≤ (posted : Int) + sumGoods N (term Ms coef ω sub) := by
  obtain ⟨V, by_⟩ := at_
  simp only [certShape, Bool.and_eq_true] at shape
  obtain ⟨⟨perm, groups⟩, links⟩ := shape
  have perm := List.isPerm_iff.1 perm
  have inside : ∀ g ∈ c.groups, ∀ m ∈ g.markets, m < N := fun g hg m hm => List.mem_range.1 (perm.mem_iff.1 (List.mem_flatMap.2 ⟨g, hg, hm⟩))
  have low := sum_le _ (fun g : Group => (g.markets.map (term Ms coef ω sub)).sum) fun g hg =>
    group_bound (List.all_eq_true.1 groups g hg) (V := V) (ω := ω) (sub := sub) (fun m hm => by_ m (inside g hg m hm)) fun e m hm => all e m (inside g hg m hm)
  rw [groups_sum, ← sum_flatMap, sum_perm _ perm, sum_range] at low
  have bound := Int.mul_nonneg (Int.natCast_nonneg c.unit) (thresholds_bounded links unsat V)
  rw [Int.mul_add] at bound
  have down : (c.unit : Int) * ((posted / c.unit : Nat) : Int) ≤ posted := by
    rw [← Int.natCast_mul]; exact Int.ofNat_le.2 (Nat.mul_div_le _ _)
  omega

theorem farkasOk_sound {n : Nat} {sys : LinSystem} {lam : List Nat} (h : farkasOk n sys lam = true) : LinSystem.Unsat sys := by
  simp only [farkasOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact farkas_unsat_sound n sys lam h.1.1 h.1.2 h.2

theorem check_sound {c : Cert} {posted : Nat} (h : checkPolytopeMarginCert N Ms env coef prompt posted c = true) {ω : Nat → Outcome Ω} (at_ : JointAttainable N Ms ω)
    {sub : Nat → Bool} (all : prompt = false → ∀ m < N, sub m = true) : 0 ≤ (posted : Int) + sumGoods N (term Ms coef ω sub) := by
  simp only [checkPolytopeMarginCert, Bool.and_eq_true] at h
  exact margin_sound h.1 (farkasOk_sound h.2) at_ all

/-- **The multipliers may stay with whoever has them.** An accepted run of `R_farkas_lia` on the certificate's system does for them. -/
theorem farkas_lia_covers {c : Cert} {posted : Nat} (shape : certShape N Ms env coef prompt c = true)
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {sponge : List (BitVec 64) → Prop} {r : PanZk.Zkvm.SemVmRefine.SRec}
    (run : PanZk.Zkvm.SemVmRefine.BookSem reflectiveTacticsSemBook heap sponge r) (region : r.region = 5#64) (done : r.status = 0#64) (start : r.arg0 = 0#64)
    (sys : LinSysAt heap r.arg1 c.lits.length (marginSystem c (posted / c.unit)).length (marginSystem c (posted / c.unit)))
    {ω : Nat → Outcome Ω} (at_ : JointAttainable N Ms ω) {sub : Nat → Bool} (all : prompt = false → ∀ m < N, sub m = true) :
    0 ≤ (posted : Int) + sumGoods N (term Ms coef ω sub) :=
  margin_sound shape (farkasLiaBook_sound run region done start sys) at_ all

/-- **Of a program**: at every joint outcome it pays, with what is posted, not less than nothing. -/
theorem polytope_cover {p : Prog} (inside : p.In N fun m => (Ms m).K) {c : Cert} {posted : Nat}
    (h : checkPolytopeMarginCert N Ms env p.coef prompt posted c = true) :
    ∀ ω, JointAttainable N Ms ω → 0 ≤ p.worth (fun m i => (Ms m).pays.pay (ω m) i) + posted := fun ω at_ => by
  have : 0 ≤ (posted : Int) + sumAll N (fun m => (Ms m).K) fun m i => p.coef m i * (Ms m).pays.pay (ω m) i :=
    check_sound h at_ (sub := fun _ => true) fun _ _ _ => rfl
  rw [worth_by_leg _ inside]; omega

end

/-! ## The vault -/

/-- A bearer claim on the vault: what `amount` of a leg are paid. -/
structure Claim where
  market : Nat
  leg : Nat
  amount : Nat
  deriving DecidableEq, Repr

/-- How many of leg `i` of market `m` the vault owes. -/
def owedOn : List Claim → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: l, m, i => (if c.market = m ∧ c.leg = i then c.amount else 0) + owedOn l m i

theorem owedOn_append (m i : Nat) : ∀ l l' : List Claim, owedOn (l ++ l') m i = owedOn l m i + owedOn l' m i
  | [], _ => by simp [owedOn]
  | c :: l, l' => by simp only [List.cons_append, owedOn, owedOn_append m i l l']; omega

/-- The markets, the notes of them that are the vault's, the claims on it, and its money. -/
structure Vault (Ω : Type) where
  markets : Nat → State Ω
  longs : Nat → Nat → Nat
  out : List Claim
  cash : Int

def put {α : Type} (f : Nat → α) (m : Nat) (x : α) : Nat → α := fun k => if k = m then x else f k

theorem put_at {α : Type} (f : Nat → α) (m : Nat) (x : α) : put f m x m = x := ite_eq_left rfl
theorem put_off {α : Type} (f : Nat → α) {m k : Nat} (x : α) (h : k ≠ m) : put f m x k = f k := ite_eq_right h

/-- What so many of each leg are paid. -/
def paidFor {Ω : Type} (M : Market Ω) (n : Nat → Nat) (ω : Outcome Ω) : Int := sumGoods M.K fun i => (n i : Int) * M.pays.pay ω i

/-- One act at slot `now`. None of them takes a position from anybody, and none is an owner's to refuse. -/
inductive VStep {Ω : Type} (R : Seen) (N : Nat) (Ms : Nat → Market Ω) (now : Nat) : Vault Ω → Vault Ω → Prop
  /-- Anything that a market does, which leaves the vault its notes. -/
  | market (w : Vault Ω) (m : Nat) (t : State Ω) (hm : m < N) (h : Step R (Ms m) now (w.markets m) t) (kept : ∀ i < (Ms m).K, w.longs m i ≤ supply t.notes i) :
      VStep R N Ms now w ⟨put w.markets m t, w.longs, w.out, w.cash⟩
  /-- Claims change hands, are split and are joined. -/
  | trade (w : Vault Ω) (out : List Claim) (inside : ∀ c ∈ out, c.market < N ∧ c.leg < (Ms c.market).K) (same : ∀ m i, owedOn out m i = owedOn w.out m i) :
      VStep R N Ms now w ⟨w.markets, w.longs, out, w.cash⟩
  /-- Somebody puts money in. -/
  | post (w : Vault Ω) (n : Nat) : VStep R N Ms now w ⟨w.markets, w.longs, w.out, w.cash + n⟩
  /-- The vault's notes of a market that has an outcome are redeemed, by anybody. -/
  | collect (w : Vault Ω) (m : Nat) (ω : Outcome Ω) (rest : List Note) (hm : m < N) (known : (w.markets m).outcome = some ω) (legs : ∀ n ∈ rest, n.leg < (Ms m).K)
      (less : ∀ i < (Ms m).K, supply rest i + w.longs m i = supply (w.markets m).notes i) :
      VStep R N Ms now w ⟨put w.markets m ⟨rest, (w.markets m).sets, (w.markets m).hoard - paidFor (Ms m) (w.longs m) ω, (w.markets m).outcome⟩, put w.longs m fun _ => 0, w.out,
        w.cash + paidFor (Ms m) (w.longs m) ω⟩
  /-- A claim is paid what its leg is, out of money that is there. -/
  | pay (w : Vault Ω) (l r : List Claim) (c : Claim) (ω : Outcome Ω) (there : w.out = l ++ c :: r) (known : (w.markets c.market).outcome = some ω)
      (funded : (c.amount : Int) * (Ms c.market).pays.pay ω c.leg ≤ w.cash) :
      VStep R N Ms now w ⟨w.markets, w.longs, l ++ r, w.cash - c.amount * (Ms c.market).pays.pay ω c.leg⟩

/-- Runs whose acts are at slots of which `when_` holds. -/
inductive VRuns {Ω : Type} (R : Seen) (N : Nat) (Ms : Nat → Market Ω) (when_ : Nat → Prop) : Vault Ω → Vault Ω → Prop
  | refl (w : Vault Ω) : VRuns R N Ms when_ w w
  | step {u v w : Vault Ω} (now : Nat) (at_ : when_ now) (h : VStep R N Ms now u v) (r : VRuns R N Ms when_ v w) : VRuns R N Ms when_ u w

/-- The vault of a program, before anybody did anything with it: its long legs in notes, its short legs in claims, and `posted` money. -/
structure Opened {Ω : Type} (R : Seen) (N : Nat) (Ms : Nat → Market Ω) (coef : Nat → Nat → Int) (posted : Nat) (w : Vault Ω) : Prop where
  ran : ∀ m < N, Runs R (Ms m) .empty (w.markets m)
  kept : ∀ m < N, ∀ i < (Ms m).K, w.longs m i ≤ supply (w.markets m).notes i
  inside : ∀ c ∈ w.out, c.market < N ∧ c.leg < (Ms c.market).K
  long : ∀ m < N, ∀ i < (Ms m).K, w.longs m i = (coef m i).toNat
  short : ∀ m < N, ∀ i < (Ms m).K, owedOn w.out m i = (-coef m i).toNat
  cash : w.cash = posted

section
variable {Ω : Type} {R : Seen} {N : Nat} {Ms : Nat → Market Ω} {prompt : Bool} {when_ : Nat → Prop}

/-- What the vault has of a market less what it owes on it. -/
def Vault.net (Ms : Nat → Market Ω) (w : Vault Ω) (ω : Nat → Outcome Ω) (m : Nat) : Int :=
  paidFor (Ms m) (w.longs m) (ω m) - paidFor (Ms m) (owedOn w.out m) (ω m)

/-- `ω` is what the markets with outcomes came to, and those all count. -/
def Agrees (N : Nat) (w : Vault Ω) (ω : Nat → Outcome Ω) (sub : Nat → Bool) : Prop :=
  ∀ m < N, ∀ o, (w.markets m).outcome = some o → ω m = o ∧ sub m = true

/-- What holds of a vault after any run. -/
structure Good (R : Seen) (N : Nat) (Ms : Nat → Market Ω) (prompt : Bool) (w : Vault Ω) : Prop where
  ran : ∀ m < N, Runs R (Ms m) .empty (w.markets m)
  kept : ∀ m < N, ∀ i < (Ms m).K, w.longs m i ≤ supply (w.markets m).notes i
  inside : ∀ c ∈ w.out, c.market < N ∧ c.leg < (Ms c.market).K
  money : 0 ≤ w.cash
  cover : ∀ ω sub, (∀ m < N, ByState (Ms m) R.view (ω m)) → Agrees N w ω sub → (prompt = false → ∀ m < N, sub m = true) →
    0 ≤ w.cash + sumGoods N fun m => if sub m then w.net Ms ω m else 0

theorem paidFor_nonneg (M : Market Ω) (n : Nat → Nat) (ω : Outcome Ω) : 0 ≤ paidFor M n ω :=
  sumGoods_nonneg fun _ _ => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem paidFor_zero (M : Market Ω) {n : Nat → Nat} (h : ∀ i < M.K, n i = 0) (ω : Outcome Ω) : paidFor M n ω = 0 :=
  sumGoods_none fun i hi => by rw [h i hi]; simp

/-- What is owed on a market with a claim is what is owed without it, and the claim. -/
theorem paidFor_claim (Ms : Nat → Market Ω) (l r : List Claim) (c : Claim) (hi : c.leg < (Ms c.market).K) (ω : Outcome Ω) :
    paidFor (Ms c.market) (owedOn (l ++ c :: r) c.market) ω = paidFor (Ms c.market) (owedOn (l ++ r) c.market) ω + c.amount * (Ms c.market).pays.pay ω c.leg := by
  unfold paidFor
  rw [sumGoods_change (f := fun i => (owedOn (l ++ r) c.market i : Int) * (Ms c.market).pays.pay ω i) hi fun i _ ne => ?_]
  · simp only [owedOn_append, owedOn, and_self, ite_true, Int.natCast_add, Int.add_mul]; omega
  · simp only [owedOn_append, owedOn, true_and, ite_eq_right (Ne.symm ne), Nat.zero_add]

theorem runs_append {M : Market Ω} {s t u : State Ω} (h : Runs R M s t) (g : Runs R M t u) : Runs R M s u := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact .step now h (ih g)

theorem supply_legs (h : Nat → Nat) (j : Nat) : ∀ n : Nat, supply ((List.range n).map fun i => ⟨i, h i⟩) j = if j < n then h j else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, supply_append, supply_legs h j n]
    simp only [List.map_cons, List.map_nil, supply]
    by_cases e : n = j
    · subst e; simp
    · simp only [ite_eq_right e]; repeat' split
      all_goals omega

/-- **Collecting is what a market does**: a move that puts the vault's notes first, and their redemption. So the money is the market's hoard, which has it. -/
theorem collect_is_run {M : Market Ω} (now : Nat) {s : State Ω} {ω : Outcome Ω} (known : s.outcome = some ω) (n : Nat → Nat) {rest : List Note}
    (legs : ∀ x ∈ rest, x.leg < M.K) (less : ∀ i < M.K, supply rest i + n i = supply s.notes i) :
    Runs R M s ⟨rest, s.sets, s.hoard - paidFor M n ω, s.outcome⟩ := by
  let mine : List Note := (List.range M.K).map fun i => ⟨i, n i⟩
  have r := redeem_all (R := R) (M := M) now mine ⟨mine ++ rest, s.sets, s.hoard, s.outcome⟩ rest rfl known
  have e : (claims M ω mine : Int) = paidFor M n ω := claims_of_legs M ω n M.K
  rw [e] at r
  refine .step now (.move s (mine ++ rest) (fun x hx => ?_) fun i hi => ?_) r
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.1 hi
    · exact legs x hx
  · have := less i hi
    rw [supply_append, supply_legs, ite_eq_left hi]; omega

theorem VStep.good {now : Nat} {v w : Vault Ω} (h : VStep R N Ms now v w) (g : Good R N Ms prompt v) : Good R N Ms prompt w := by
  cases h with
  | market m t hm h kept =>
    have run : Runs R (Ms m) (v.markets m) t := .step now h (.refl _)
    refine ⟨fun k hk => ?_, fun k hk i hi => ?_, g.inside, g.money, fun ω sub by_ ag all => g.cover ω sub by_ (fun k hk o ho => ?_) all⟩
    · by_cases e : k = m
      · subst e; simp only [put_at]; exact runs_append (g.ran k hk) run
      · simp only [put_off _ _ e]; exact g.ran k hk
    · by_cases e : k = m
      · subst e; simp only [put_at]; exact kept i hi
      · simp only [put_off _ _ e]; exact g.kept k hk i hi
    · refine ag k hk o ?_
      by_cases e : k = m
      · subst e; simp only [put_at]; exact outcome_unique run ho
      · simp only [put_off _ _ e]; exact ho
  | trade out inside same =>
    have e : owedOn out = owedOn v.out := funext fun m => funext (same m)
    exact ⟨g.ran, g.kept, inside, g.money, fun ω sub by_ ag all => by have := g.cover ω sub by_ ag all; simpa only [Vault.net, e] using this⟩
  | post n =>
    refine ⟨g.ran, g.kept, g.inside, ?_, fun ω sub by_ ag all => ?_⟩
    · have := g.money; show 0 ≤ v.cash + n; omega
    · have := g.cover ω sub by_ ag all
      show 0 ≤ v.cash + n + sumGoods N fun m => if sub m then v.net Ms ω m else 0
      omega
  | collect m ω₀ rest hm known legs less =>
    refine ⟨fun k hk => ?_, fun k hk i hi => ?_, g.inside, ?_, fun ω sub by_ ag all => ?_⟩
    · by_cases e : k = m
      · subst e; simp only [put_at]; exact runs_append (g.ran k hk) (collect_is_run now known _ legs less)
      · simp only [put_off _ _ e]; exact g.ran k hk
    · by_cases e : k = m
      · subst e; simp only [put_at]; exact Nat.zero_le _
      · simp only [put_off _ _ e]; exact g.kept k hk i hi
    · have := g.money; have := paidFor_nonneg (Ms m) (v.longs m) ω₀
      show 0 ≤ v.cash + paidFor (Ms m) (v.longs m) ω₀; omega
    · have before : Agrees N v ω sub := fun k hk o ho => ag k hk o (by
        by_cases e : k = m
        · subst e; simp only [put_at]; exact ho
        · simp only [put_off _ _ e]; exact ho)
      obtain ⟨here, counts⟩ := before m hm ω₀ known
      have old := g.cover ω sub by_ before all
      rw [sumGoods_change (f := fun m => if sub m then v.net Ms ω m else 0) hm fun k _ ne => by simp only [Vault.net, put_off _ _ ne]]
      simp only [counts, ite_true, Vault.net, put_at, here, paidFor_zero (Ms m) (n := fun _ => 0) fun _ _ => rfl] at old ⊢
      omega
  | pay l r c ω₀ there known funded =>
    obtain ⟨hm, hi⟩ := g.inside c (there ▸ List.mem_append_right _ List.mem_cons_self)
    refine ⟨g.ran, g.kept, fun x hx => g.inside x ?_, ?_, fun ω sub by_ ag all => ?_⟩
    · rw [there]
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    · show 0 ≤ v.cash - _; omega
    · obtain ⟨here, counts⟩ := ag c.market hm ω₀ known
      have old := g.cover ω sub by_ ag all
      rw [sumGoods_change (f := fun m => if sub m then v.net Ms ω m else 0) hm fun k _ ne => by
        simp only [Vault.net, there]
        have : owedOn (l ++ c :: r) k = owedOn (l ++ r) k := funext fun i => by
          simp only [owedOn_append, owedOn, Ne.symm ne, false_and, ite_false, Nat.zero_add]
        rw [this]]
      have one := paidFor_claim Ms l r c hi ω₀
      simp only [counts, ite_true, Vault.net, here, there] at old ⊢
      omega

theorem VRuns.good {v w : Vault Ω} (h : VRuns R N Ms when_ v w) (g : Good R N Ms prompt v) : Good R N Ms prompt w := by
  induction h with
  | refl => exact g
  | step now _ h _ ih => exact ih (h.good g)

theorem VRuns.append {u v w : Vault Ω} (h : VRuns R N Ms when_ u v) (g : VRuns R N Ms when_ v w) : VRuns R N Ms when_ u w := by
  induction h with
  | refl => exact g
  | step now a h _ ih => exact .step now a h (ih g)

/-- **A certificate opens a vault.** -/
theorem Opened.good {env : ∀ m, Envelope (Ms m)} {coef : Nat → Nat → Int} {posted : Nat} {c : Cert} {w : Vault Ω} (o : Opened R N Ms coef posted w)
    (h : checkPolytopeMarginCert N Ms env coef prompt posted c = true) : Good R N Ms prompt w := by
  refine ⟨o.ran, o.kept, o.inside, by rw [o.cash]; exact Int.natCast_nonneg _, fun ω sub by_ _ all => ?_⟩
  have := check_sound h ⟨R.view, by_⟩ all
  rw [o.cash, sumGoods_congr (g := term Ms coef ω sub) fun m hm => ?_]
  · exact this
  · have e : w.net Ms ω m = rowAt (Ms m) (coef m) (ω m) := by
      unfold Vault.net paidFor rowAt
      rw [← sumGoods_sub]
      refine sumGoods_congr fun i hi => ?_
      rw [o.long m hm i hi, o.short m hm i hi, ← Int.sub_mul]; congr 1; omega
    simp only [term, e]

/-- **Zero margin calls and zero liquidations.** A vault was opened on a certificate, and anything happened since: markets came to numbers early or late, failed, were redeemed; claims
were traded and paid. Whatever one history still makes of all the markets that agrees with what they came to, what the vault has covers what it owes there. For prompt payment the
same holds of any part of the markets that has in it all that have outcomes: what those owe is covered without waiting for the others. Its money was never below nothing. -/
theorem polytope_vault_zero_liquidation {env : ∀ m, Envelope (Ms m)} {coef : Nat → Nat → Int} {posted : Nat} {c : Cert} {v w : Vault Ω}
    (o : Opened R N Ms coef posted v) (h : checkPolytopeMarginCert N Ms env coef prompt posted c = true) (run : VRuns R N Ms when_ v w) :
    0 ≤ w.cash ∧ ∀ ω : Nat → Outcome Ω, (∀ m < N, ByState (Ms m) R.view (ω m)) → (∀ m < N, ∀ x, (w.markets m).outcome = some x → ω m = x) →
      (sumGoods N fun m => paidFor (Ms m) (owedOn w.out m) (ω m)) ≤ w.cash + (sumGoods N fun m => paidFor (Ms m) (w.longs m) (ω m)) ∧
      (prompt = true → ∀ sub : Nat → Bool, (∀ m < N, (w.markets m).outcome ≠ none → sub m = true) →
        (sumGoods N fun m => if sub m then paidFor (Ms m) (owedOn w.out m) (ω m) else 0) ≤ w.cash + (sumGoods N fun m => if sub m then paidFor (Ms m) (w.longs m) (ω m) else 0)) := by
  have g : Good R N Ms prompt w := run.good (o.good h)
  refine ⟨g.money, fun ω by_ ag => ⟨?_, fun e sub known => ?_⟩⟩
  · have := g.cover ω (fun _ => true) by_ (fun m hm x hx => ⟨ag m hm x hx, rfl⟩) fun _ _ _ => rfl
    simp only [ite_true, Vault.net, sumGoods_sub] at this; omega
  · have := g.cover ω sub by_ (fun m hm x hx => ⟨ag m hm x hx, known m hm (by rw [hx]; nofun)⟩) fun e' => absurd (e.symm.trans e') nofun
    rw [sumGoods_congr (g := fun m => (if sub m then paidFor (Ms m) (w.longs m) (ω m) else 0) - if sub m then paidFor (Ms m) (owedOn w.out m) (ω m) else 0)
      fun m _ => by unfold Vault.net; split <;> omega, sumGoods_sub] at this
    omega

/-! ### Out -/

/-- Same-slot preparation of a bearer exit. An overdue market can be unwound and
the vault's own notes can be collected. There is no funding or trading action. -/
inductive Preparation {Ω : Type} (N : Nat) (Ms : Nat → Market Ω) (now : Nat) : Vault Ω → Vault Ω → Prop
  | refl (v : Vault Ω) : Preparation N Ms now v v
  | append {u v w : Vault Ω} (a : Preparation N Ms now u v) (b : Preparation N Ms now v w) : Preparation N Ms now u w
  | unwind (v : Vault Ω) (m : Nat) (hm : m < N) (unknown : (v.markets m).outcome = none)
      (late : (Ms m).deadline ≤ now) (kept : ∀ i < (Ms m).K, v.longs m i ≤ supply (v.markets m).notes i) :
      Preparation N Ms now v { v with markets := put v.markets m { v.markets m with outcome := some .failure } }
  | collect (v : Vault Ω) (m : Nat) (ω : Outcome Ω) (rest : List Note) (hm : m < N)
      (known : (v.markets m).outcome = some ω) (legs : ∀ n ∈ rest, n.leg < (Ms m).K)
      (less : ∀ i < (Ms m).K, supply rest i + v.longs m i = supply (v.markets m).notes i) :
      Preparation N Ms now v ⟨put v.markets m ⟨rest, (v.markets m).sets,
          (v.markets m).hoard - paidFor (Ms m) (v.longs m) ω, (v.markets m).outcome⟩,
        put v.longs m fun _ => 0, v.out, v.cash + paidFor (Ms m) (v.longs m) ω⟩

theorem Preparation.runs {now : Nat} {v w : Vault Ω} (h : Preparation N Ms now v w) : VRuns R N Ms (· = now) v w := by
  induction h with
  | refl => exact .refl _
  | append _ _ a b => exact a.append b
  | unwind v m hm unknown late kept =>
    exact .step now rfl (.market v m _ hm (.unwind _ unknown late) kept) (.refl _)
  | collect v m ω rest hm known legs less =>
    exact .step now rfl (.collect v m ω rest hm known legs less) (.refl _)

/-- Every new unit of cash came from a market hoard. -/
theorem Preparation.reserves {now : Nat} {v w : Vault Ω} (h : Preparation N Ms now v w) :
    w.cash + (sumGoods N fun m => (w.markets m).hoard) = v.cash + (sumGoods N fun m => (v.markets m).hoard) := by
  induction h with
  | refl => rfl
  | append _ _ a b => exact b.trans a
  | unwind v m hm | collect v m _ _ hm =>
    rw [sumGoods_change (f := fun k => (v.markets k).hoard) hm fun k _ ne => by simp only [put_off _ _ ne]]
    simp only [put_at]
    omega

/-- The bearer tenders the claim from their purse and receives its proceeds.
The second component of each purse is its spendable balance. -/
inductive BearerPay {Ω : Type} (Ms : Nat → Market Ω) (ω : Outcome Ω) :
    Vault Ω → Option Claim × Nat → Vault Ω → Option Claim × Nat → Prop
  | pay (w : Vault Ω) (l r : List Claim) (c : Claim) (purse : Nat)
      (there : w.out = l ++ c :: r) (known : (w.markets c.market).outcome = some ω)
      (funded : (c.amount : Int) * (Ms c.market).pays.pay ω c.leg ≤ w.cash) :
      BearerPay Ms ω w (some c, purse)
        { w with out := l ++ r, cash := w.cash - c.amount * (Ms c.market).pays.pay ω c.leg }
        (none, purse + c.amount * (Ms c.market).pays.pay ω c.leg)

theorem BearerPay.step {now : Nat} {v w : Vault Ω} {ω : Outcome Ω} {a b : Option Claim × Nat}
    (h : BearerPay Ms ω v a w b) : VStep R N Ms now v w := by
  cases h with
  | pay l r c _ there known funded => exact .pay v l r c ω there known funded

/-- A post can make an otherwise unaffordable debit look funded. It can never be preparation. -/
#tooth tooth_preparation_excludes_post : ∀ {now : Nat} (v : Vault Ω) (n : Nat), 0 < n →
    ¬ Preparation N Ms now v { v with cash := v.cash + n } := by
  intro now v n pos h
  have := h.reserves
  simp only at this
  omega

/-- What anybody can do about one market at `now`: end it when it is over, and redeem the vault's notes when it has an outcome. -/
theorem settle_one {now m : Nat} (hm : m < N) {v : Vault Ω} (g : Good R N Ms prompt v) :
    ∃ w, Preparation N Ms now v w ∧ w.out = v.out ∧ (∀ k, k ≠ m → w.markets k = v.markets k ∧ w.longs k = v.longs k) ∧
      (∀ x, (v.markets m).outcome = some x → (w.markets m).outcome = some x) ∧ ((w.markets m).outcome ≠ none → ∀ i, w.longs m i = 0) ∧
      ((Ms m).deadline ≤ now → (w.markets m).outcome ≠ none) := by
  have take : ∀ {u : Vault Ω}, Good R N Ms prompt u → ∀ {ω}, (u.markets m).outcome = some ω → ∃ w, Preparation N Ms now u w ∧ w.out = u.out ∧
      (∀ k, k ≠ m → w.markets k = u.markets k ∧ w.longs k = u.longs k) ∧ (w.markets m).outcome = some ω ∧ ∀ i, w.longs m i = 0 := fun {u} gu {ω} known => by
    refine ⟨_, .collect u m ω ((List.range (Ms m).K).map fun i => ⟨i, supply (u.markets m).notes i - u.longs m i⟩) hm known (fun n hn => ?_) fun i hi => ?_, rfl,
      fun k ne => ⟨put_off _ _ ne, put_off _ _ ne⟩, ?_, fun i => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn; exact List.mem_range.1 hi
    · have := gu.kept m hm i hi
      rw [supply_legs, ite_eq_left hi]; omega
    · simp only [put_at]; exact known
    · simp only [put_at]
  cases e : (v.markets m).outcome with
  | some ω =>
    obtain ⟨w, st, out, off, known, none_⟩ := take g e
    exact ⟨w, st, out, off, fun x hx => known.trans hx, fun _ => none_, fun _ => by rw [known]; nofun⟩
  | none =>
    by_cases late : (Ms m).deadline ≤ now
    · let t : State Ω := ⟨(v.markets m).notes, (v.markets m).sets, (v.markets m).hoard, some .failure⟩
      have st : Preparation N Ms now v ⟨put v.markets m t, v.longs, v.out, v.cash⟩ := .unwind v m hm e late (g.kept m hm)
      obtain ⟨w, st', out, off, known, none_⟩ := take (st.runs.good g) (ω := .failure) (by simp only [put_at]; rfl)
      refine ⟨w, st.append st', out, fun k ne => ⟨(off k ne).1.trans (put_off _ _ ne), (off k ne).2⟩, nofun, fun _ => none_, fun _ => by rw [known]; nofun⟩
    · exact ⟨v, .refl _, rfl, fun _ _ => ⟨rfl, rfl⟩, fun x hx => absurd hx nofun, fun h => absurd e h, fun h => absurd h late⟩

theorem settle_all {now : Nat} {v : Vault Ω} (g : Good R N Ms prompt v) : ∀ n ≤ N, ∃ w, Preparation N Ms now v w ∧ w.out = v.out ∧
    (∀ m x, (v.markets m).outcome = some x → (w.markets m).outcome = some x) ∧ (∀ m < n, (w.markets m).outcome ≠ none → ∀ i, w.longs m i = 0) ∧
    ∀ m < n, (Ms m).deadline ≤ now → (w.markets m).outcome ≠ none
  | 0, _ => ⟨v, .refl _, rfl, fun _ _ h => h, nofun, nofun⟩
  | n + 1, h => by
    obtain ⟨u, run, out, keep, none_, over⟩ := settle_all g n (by omega)
    obtain ⟨w, run', out', off, keep', none', over'⟩ := settle_one (now := now) (m := n) (by omega) (run.runs.good g)
    refine ⟨w, run.append run', out'.trans out, fun m x hx => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · by_cases e : m = n
      · subst e; exact keep' x (keep m x hx)
      · rw [(off m e).1]; exact keep m x hx
    · by_cases e : m = n
      · subst e; exact none'
      · rw [(off m e).1, (off m e).2]; exact none_ m (by omega)
    · by_cases e : m = n
      · subst e; exact over'
      · rw [(off m e).1]; exact over m (by omega)

/-- **A holder leaves alone.** Whoever has a claim on a vault that was opened on a certificate is paid it, whatever everybody did before and with nobody else doing anything, all at
slot `now`: when all markets are over, or, on a certificate for prompt payment, when the claim's own market has an outcome or is over. The steps are ending markets that are over,
redeeming the vault's notes, and the payment, which is what the leg is paid. -/
theorem polytope_holder_unilateral_exit {env : ∀ m, Envelope (Ms m)} {coef : Nat → Nat → Int} {posted : Nat} {cert : Cert} {v w : Vault Ω}
    (o : Opened R N Ms coef posted v) (h : checkPolytopeMarginCert N Ms env coef prompt posted cert = true) (run : VRuns R N Ms when_ v w)
    {c : Claim} (mine : c ∈ w.out) {now : Nat}
    (due : (∀ m < N, (Ms m).deadline ≤ now) ∨ prompt = true ∧ ((w.markets c.market).outcome ≠ none ∨ (Ms c.market).deadline ≤ now)) :
    ∃ (ω : Outcome Ω) (u t : Vault Ω) (l r : List Claim), Preparation N Ms now w u ∧ VRuns R N Ms (· = now) w u ∧
      u.cash + (sumGoods N fun m => (u.markets m).hoard) = w.cash + (sumGoods N fun m => (w.markets m).hoard) ∧
      (∀ purse, BearerPay Ms ω u (some c, purse) t (none, purse + c.amount * (Ms c.market).pays.pay ω c.leg)) ∧
      (u.markets c.market).outcome = some ω ∧
      (∀ x, (w.markets c.market).outcome = some x → ω = x) ∧ VStep R N Ms now u t ∧ w.out = l ++ c :: r ∧ t.out = l ++ r ∧
      t.cash = u.cash - c.amount * (Ms c.market).pays.pay ω c.leg ∧ 0 ≤ t.cash := by
  have g : Good R N Ms prompt w := run.good (o.good h)
  obtain ⟨u, run', out, keep, none_, over⟩ := settle_all (now := now) g N (Nat.le_refl _)
  have gu := run'.runs.good g
  obtain ⟨hm, hi⟩ := g.inside c mine
  obtain ⟨l, r, there⟩ := List.append_of_mem mine
  have some_ : (u.markets c.market).outcome ≠ none := by
    rcases due with all | ⟨_, known | late⟩
    · exact over _ hm (all _ hm)
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 known
      rw [keep _ x hx]; nofun
    · exact over _ hm late
  obtain ⟨ω, known⟩ := Option.ne_none_iff_exists'.1 some_
  let ωs : Nat → Outcome Ω := fun m => ((u.markets m).outcome).getD .failure
  let sub : Nat → Bool := fun m => ((u.markets m).outcome).isSome
  have cover := gu.cover ωs sub (fun m hm' => by
      cases e : (u.markets m).outcome with
      | none => exact .inl (by simp only [ωs, e, Option.getD_none])
      | some x => simpa only [ωs, e, Option.getD_some] using (settlement (gu.ran m hm') (Ms m).rule.proved (.refl _) e).1)
    (fun m _ x hx => ⟨by simp only [ωs, hx, Option.getD_some], by simp only [sub, hx, Option.isSome_some]⟩)
    fun e m hm' => by
      rcases due with all | ⟨p, _⟩
      · exact Option.isSome_iff_ne_none.2 (over m hm' (all m hm'))
      · exact absurd (p.symm.trans e) nofun
  have low : ∀ m < N, (if sub m then u.net Ms ωs m else 0) ≤ 0 := fun m hm' => by
    split
    · next e =>
      have := paidFor_nonneg (Ms m) (owedOn u.out m) (ωs m)
      unfold Vault.net
      rw [paidFor_zero (Ms m) fun i _ => none_ m hm' (Option.isSome_iff_ne_none.1 e) i]; omega
    · exact Int.le_refl _
  have one := sumGoods_le_term hm low
  have here : ωs c.market = ω := by simp only [ωs, known, Option.getD_some]
  have counts : sub c.market = true := by simp only [sub, known, Option.isSome_some]
  have split_ := paidFor_claim Ms l r c hi ω
  have rest := paidFor_nonneg (Ms c.market) (owedOn (l ++ r) c.market) ω
  have there' : u.out = l ++ c :: r := out.trans there
  have val : u.net Ms ωs c.market = 0 - paidFor (Ms c.market) (owedOn (l ++ c :: r) c.market) ω := by
    unfold Vault.net; rw [here, there', paidFor_zero (Ms c.market) fun i _ => none_ _ hm some_ i]
  rw [ite_eq_left counts, val] at one
  have funded : (c.amount : Int) * (Ms c.market).pays.pay ω c.leg ≤ u.cash := by omega
  refine ⟨ω, u, _, l, r, run', run'.runs, run'.reserves, fun purse => .pay u l r c purse there' known funded,
    known, fun x hx => ?_, .pay u l r c ω there' known funded, there, rfl, rfl, ?_⟩
  · exact Option.some.inj (known.symm.trans (keep _ x hx))
  · show 0 ≤ u.cash - _; omega

end

/-! ## Any program can be opened -/

def claimsOf (K : Nat → Nat) (n : Nat → Nat → Nat) (N : Nat) : List Claim := (List.range N).flatMap fun m => (List.range (K m)).map fun i => ⟨m, i, n m i⟩

theorem owedOn_row (m : Nat) (n : Nat → Nat) (m' j : Nat) : ∀ k : Nat, owedOn ((List.range k).map fun i => ⟨m, i, n i⟩) m' j = if m = m' ∧ j < k then n j else 0
  | 0 => by simp [owedOn]
  | k + 1 => by
    rw [List.range_succ, List.map_append, owedOn_append, owedOn_row m n m' j k]
    simp only [List.map_cons, List.map_nil, owedOn]
    by_cases e : m = m'
    · by_cases e' : k = j
      · subst e'; simp [e]
      · simp only [e, true_and, ite_eq_right e']; repeat' split
        all_goals omega
    · simp [e]

theorem owedOn_claimsOf (K : Nat → Nat) (n : Nat → Nat → Nat) (m i : Nat) : ∀ N : Nat, owedOn (claimsOf K n N) m i = if m < N ∧ i < K m then n m i else 0
  | 0 => by simp [claimsOf, owedOn]
  | N + 1 => by
    have ih := owedOn_claimsOf K n m i N
    unfold claimsOf at ih ⊢
    rw [List.range_succ, List.flatMap_append, owedOn_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, owedOn_row]
    by_cases e : N = m
    · subst e; simp
    · simp only [e, false_and, ite_false]
      have : m < N + 1 ↔ m < N := by omega
      simp only [this]; rfl

/-- **Every program has a vault**, in markets where as many sets were made as its longest leg needs. -/
theorem opens {Ω : Type} (R : Seen) (N : Nat) (Ms : Nat → Market Ω) (coef : Nat → Nat → Int) (posted : Nat) : ∃ w, Opened R N Ms coef posted w := by
  let sets : Nat → Nat := fun m => short (fun i => -coef m i) (Ms m).K
  refine ⟨⟨fun m => ⟨oneOfEach (Ms m).K (sets m), 0 + sets m, 0 + sets m * (Ms m).Q, none⟩, fun m i => (coef m i).toNat,
    claimsOf (fun m => (Ms m).K) (fun m i => (-coef m i).toNat) N, posted⟩, fun m _ => .step 0 (.split .empty (sets m) rfl) (.refl _), fun m _ i hi => ?_, fun c hc => ?_,
    fun _ _ _ _ => rfl, fun m hm i hi => ?_, rfl⟩
  · have := short_covers (fun i => -coef m i) hi
    simp only [supply_oneOfEach, ite_eq_left hi, sets]; omega
  · obtain ⟨m, hm, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact ⟨List.mem_range.1 hm, List.mem_range.1 hi⟩
  · simp only [owedOn_claimsOf]; exact ite_eq_left ⟨hm, hi⟩

/-! ## Examples -/

/-- A price in a contract of another chain, and one in an account of this one. -/
def ethFeed : Feed := .evm 1 7 3
def solFeed : Feed := .solana 0 9 64

/-- The number of a feed over the times 100, 101 and 102. -/
def seen3 (f : Feed) (s : Stat) : Rule := .path ⟨f, .whole ⟨0, 64⟩, ⟨100, 1, 3⟩, s⟩

/-- `100` a set for whether a number is under `lo`, from there to `hi`, or over it. When nobody could say, leg `j` has all. -/
def band (r : Rule) (lo hi j : Nat) (h : j < 3) : Market Nat := rangesMarket 100 (by decide) [lo, hi] (failTo 100 3 j h) r 200 1000
def bandEnv (r : Rule) (lo hi j : Nat) (h : j < 3) : Envelope (band r lo hi j h) := .ofRanges ..

/-- Four neighbouring bands of one price, from 1000 to 1400. The middle leg is paid inside, and has nothing when nobody could say. -/
def ladder (m : Nat) : Market Nat := band (seen3 ethFeed .last) (1000 + 100 * m) (1100 + 100 * m) 0 (by decide)
def ladderEnv (m : Nat) : Envelope (ladder m) := bandEnv ..

def nothing : Prog := .times 0 (.claim 0 0)

/-- All four sold. -/
def soldLadder : Prog := .less nothing (.both (.both (.claim 0 1) (.claim 1 1)) (.both (.claim 2 1) (.claim 3 1)))

def lastAtom (f : Feed) : Atom := .path ⟨f, .whole ⟨0, 64⟩, ⟨100, 1, 3⟩, .last⟩

/-- Each band by itself is a difference of two thresholds, and all but the outer two cancel. -/
def ladderCert : Cert where
  unit := 100
  lits := (List.range 5).map fun k => ⟨lastAtom ethFeed, 1000 + 100 * k⟩
  groups := [⟨[0], 0, [-1, 1]⟩, ⟨[1], 0, [0, -1, 1]⟩, ⟨[2], 0, [0, 0, -1, 1]⟩, ⟨[3], 0, [0, 0, 0, -1, 1]⟩]
  links := []
  weights := [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- A history in which feeds have what `f` says at all times. -/
def constant (f : Feed → Nat) : View := fun g _ => some (f g)

/-- What a certificate accepts is not below nothing on a history, so what is below on one has none. -/
theorem refused {Ω : Type} {N : Nat} {Ms : Nat → Market Ω} {env : ∀ m, Envelope (Ms m)} {coef : Nat → Nat → Int} {prompt : Bool} {posted : Nat} {ω : Nat → Outcome Ω}
    (at_ : JointAttainable N Ms ω) (low : (posted : Int) + sumGoods N (fun m => rowAt (Ms m) (coef m) (ω m)) < 0) (c : Cert) :
    checkPolytopeMarginCert N Ms env coef prompt posted c = false := by
  cases e : checkPolytopeMarginCert N Ms env coef prompt posted c with
  | false => rfl
  | true =>
    have : 0 ≤ (posted : Int) + sumGoods N fun m => rowAt (Ms m) (coef m) (ω m) := check_sound e at_ (sub := fun _ => true) fun _ _ _ => rfl
    exact absurd this (Int.not_le.2 low)

/-- **A quarter of the collateral.** Under four sold bands of one price lie four sets by `cover`, and one by a certificate, with prompt payment. Less than one no certificate accepts. -/
theorem polytope_strictly_beats_separable_cover :
    (sumGoods 4 fun m => cover (fun m => (ladder m).K) soldLadder m * (ladder m).Q) = 4 * 100 ∧
    checkPolytopeMarginCert 4 ladder ladderEnv soldLadder.coef true (1 * 100) ladderCert = true ∧
    ∀ posted < 100, ∀ prompt c, checkPolytopeMarginCert 4 ladder ladderEnv soldLadder.coef prompt posted c = false := by
  refine ⟨by decide +kernel, by decide +kernel, fun posted h prompt c => ?_⟩
  have ev : ∀ m, (ladder m).rule.eval (constant fun _ => 1050) = some 1050 := fun m => by
    show (seen3 ethFeed .last).eval _ = _; decide +kernel
  refine refused (ω := fun _ => .valid 1050) ⟨constant fun _ => 1050, fun m _ => .inr ⟨1050, ev m, rfl⟩⟩ ?_ c
  have : sumGoods 4 (fun m => rowAt (ladder m) (soldLadder.coef m) (.valid 1050)) = -100 := by decide +kernel
  rw [this]; omega

/-- The same ladder where all legs have their even part when nobody could say, as `solana_squared::partition_key` pays today. -/
def evenLadder (m : Nat) : Market Nat := rangesMarket 100 (by decide) [1000 + 100 * m, 1100 + 100 * m] (even 100 (Nat.succ_pos _)) (seen3 ethFeed .last) 200 1000
def evenLadderEnv (m : Nat) : Envelope (evenLadder m) := .ofRanges ..

/-- **What failure pays is in the price.** One band has its number, the other three fail, and each of those owes a third: under the same four bands go two sets less an atom, not one. -/
theorem even_failure_costs :
    checkPolytopeMarginCert 4 evenLadder evenLadderEnv soldLadder.coef true 199 ⟨1, [], [⟨[0, 1, 2, 3], -199, []⟩], [], [1]⟩ = true ∧
    ∀ posted < 199, ∀ prompt c, checkPolytopeMarginCert 4 evenLadder evenLadderEnv soldLadder.coef prompt posted c = false := by
  refine ⟨by decide +kernel, fun posted h prompt c => ?_⟩
  have ev : (evenLadder 0).rule.eval (constant fun _ => 1050) = some 1050 := by decide +kernel
  refine refused (ω := fun m => if m = 0 then .valid 1050 else .failure) ⟨constant fun _ => 1050, fun m _ => ?_⟩ ?_ c
  · by_cases e : m = 0
    · subst e; exact .inr ⟨1050, ev, rfl⟩
    · exact .inl (ite_eq_right e)
  · have : sumGoods 4 (fun m => rowAt (evenLadder m) (soldLadder.coef m) (if m = 0 then .valid 1050 else .failure)) = -199 := by decide +kernel
    rw [this]; omega

/-- One band bought, and the same band sold in the other market. -/
def hedge : Prog := .less (.claim 0 1) (.claim 1 1)

def twoFeeds (m : Nat) : Market Nat := band (seen3 (if m = 0 then ethFeed else solFeed) .last) 1000 1100 0 (by decide)
def twoFeedsEnv (m : Nat) : Envelope (twoFeeds m) := bandEnv ..

/-- **Another feed is no hedge**: no certificate has less under it than a whole set. -/
theorem tooth_cross_feed_mismatch_is_refused : ∀ posted < 100, ∀ prompt c, checkPolytopeMarginCert 2 twoFeeds twoFeedsEnv hedge.coef prompt posted c = false := by
  intro posted h prompt c
  have ev : ∀ m < 2, (twoFeeds m).rule.eval (constant fun f => if f = solFeed then 1050 else 900) = some (if m = 0 then 900 else 1050) := by decide +kernel
  refine refused (ω := fun m => .valid (if m = 0 then 900 else 1050)) ⟨_, fun m hm => .inr ⟨_, ev m hm, rfl⟩⟩ ?_ c
  have : sumGoods 2 (fun m => rowAt (twoFeeds m) (hedge.coef m) (.valid (if m = 0 then 900 else 1050))) = -100 := by decide +kernel
  rw [this]; omega

/-- Two markets of one rule. When nobody could say, leg `j` of the first and leg 0 of the second have all. -/
def twins (j : Nat) (h : j < 3) (m : Nat) : Market Nat := band (seen3 ethFeed .last) 1000 1100 (if m = 0 then j else 0) (by split <;> omega)
def twinsEnv (j : Nat) (h : j < 3) (m : Nat) : Envelope (twins j h m) := bandEnv ..

/-- **Nor is the same rule, when the market of the long leg may fail and pay it nothing**: nobody shows the first its number, and the second has it. -/
theorem tooth_same_rule_hedge_needs_collateral : ∀ posted < 100, ∀ prompt c,
    checkPolytopeMarginCert 2 (twins 0 (by decide)) (twinsEnv 0 (by decide)) hedge.coef prompt posted c = false := by
  intro posted h prompt c
  have ev : (twins 0 (by decide) 1).rule.eval (constant fun _ => 1050) = some 1050 := by decide +kernel
  refine refused (ω := fun m => if m = 0 then .failure else .valid 1050) ⟨constant fun _ => 1050, fun m hm => ?_⟩ ?_ c
  · by_cases e : m = 0
    · exact .inl (by simp only [e, ite_true])
    · obtain rfl : m = 1 := by omega
      exact .inr ⟨1050, ev, rfl⟩
  · have : sumGoods 2 (fun m => rowAt (twins 0 (by decide) m) (hedge.coef m) (if m = 0 then .failure else .valid 1050)) = -100 := by decide +kernel
    rw [this]; omega

def twinsCert : Cert := ⟨100, [], [⟨[0, 1], 0, []⟩], [], [1]⟩

/-- **A failure row that pays the long leg makes it one**, with nothing under it. Not for prompt payment: the second market may have its number before the first. -/
theorem failure_row_nets :
    checkPolytopeMarginCert 2 (twins 1 (by decide)) (twinsEnv 1 (by decide)) hedge.coef false 0 twinsCert = true ∧
    checkPolytopeMarginCert 2 (twins 1 (by decide)) (twinsEnv 1 (by decide)) hedge.coef true 0 twinsCert = false := by decide +kernel

/-- Whether the second feed is over 50 when the first is over 1000: no, yes, or the first was not. And whether the first was. -/
def conditional (m : Nat) : Market Nat :=
  if m = 0 then rangesMarket 100 (by decide) [1, 2] (failTo 100 3 0 (by decide)) (.given (seen3 ethFeed .last) [1000] 1 (seen3 solFeed .last) [50]) 200 1000
  else rangesMarket 100 (by decide) [1000] (failTo 100 2 1 (by decide)) (seen3 ethFeed .last) 200 1000

def conditionalEnv (m : Nat) : Envelope (conditional m) := by
  unfold conditional; split
  · exact .ofRanges ..
  · exact .ofRanges ..

def conditionalCert : Cert := ⟨100, [], [⟨[0, 1], -1, []⟩], [], [1]⟩

/-- **A leg on condition and one on the condition failing are never paid both**: one set under two that were sold. -/
theorem conditional_legs_net :
    (sumGoods 2 fun m => cover (fun m => (conditional m).K) (.less nothing (.both (.claim 0 1) (.claim 1 0))) m * (conditional m).Q) = 200 ∧
    checkPolytopeMarginCert 2 conditional conditionalEnv (Prog.less nothing (.both (.claim 0 1) (.claim 1 0))).coef true 100 conditionalCert = true := by decide +kernel

/-- Whether 1100 was touched, and whether the most was under it. -/
def barrier (m : Nat) : Market Nat :=
  if m = 0 then rangesMarket 100 (by decide) [1] (failTo 100 2 0 (by decide)) (seen3 ethFeed (.touches true 1100)) 101 1000
  else rangesMarket 100 (by decide) [1100] (failTo 100 2 1 (by decide)) (seen3 ethFeed .most) 200 1000

def barrierEnv (m : Nat) : Envelope (barrier m) := by
  unfold barrier; split
  · exact .ofRanges ..
  · exact .ofRanges ..

def barrierCert : Cert where
  unit := 100
  lits := [⟨.path ⟨ethFeed, .whole ⟨0, 64⟩, ⟨100, 1, 3⟩, .touches true 1100⟩, 1⟩, ⟨.path ⟨ethFeed, .whole ⟨0, 64⟩, ⟨100, 1, 3⟩, .most⟩, 1100⟩]
  groups := [⟨[0], 0, [-1, 0]⟩, ⟨[1], -1, [0, 1]⟩]
  links := [(0, 1)]
  weights := [1, 0, 0, 0, 0, 1]

def barrierSeen : Seen := ⟨before 101 (constant fun _ => 1200)⟩

def barrierVault : Vault Nat :=
  ⟨fun _ => .empty, fun _ _ => 0, [⟨0, 1, 1⟩, ⟨1, 0, 1⟩], 100⟩

/-- The touch market opens on the first observation. At slot 101 the certified
vault pays the bearer 100 while the maximum is still unknown. Removing the link
between the two rules invalidates the margin certificate. -/
theorem barrier_nets_early :
    checkPolytopeMarginCert 2 barrier barrierEnv (Prog.less nothing (.both (.claim 0 1) (.claim 1 0))).coef true 100 barrierCert = true ∧
    checkPolytopeMarginCert 2 barrier barrierEnv (Prog.less nothing (.both (.claim 0 1) (.claim 1 0))).coef true 100 { barrierCert with links := [] } = false ∧
    (barrier 0).rule.eval barrierSeen.view = some 1 ∧ (barrier 1).rule.eval barrierSeen.view = none ∧
    Opened barrierSeen 2 barrier (Prog.less nothing (.both (.claim 0 1) (.claim 1 0))).coef 100 barrierVault ∧
    ∃ u t, VStep barrierSeen 2 barrier 101 barrierVault u ∧ (u.markets 0).outcome = some (.valid 1) ∧
      VStep barrierSeen 2 barrier 101 u t ∧ BearerPay barrier (.valid 1) u (some ⟨0, 1, 1⟩, 0) t (none, 100) ∧
      t.cash = 0 ∧ t.out = [⟨1, 0, 1⟩] ∧ (t.markets 1).outcome = none := by
  have early : (barrier 0).rule.eval barrierSeen.view = some 1 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, early, by decide +kernel, ?_, ?_⟩
  · refine ⟨fun _ _ => .refl _, fun _ _ _ _ => Nat.zero_le _, ?_, ?_, ?_, rfl⟩
    · intro c hc
      simp only [barrierVault, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    all_goals
      intro m hm i hi
      have two : (barrier m).K = 2 := by unfold barrier; split <;> rfl
      rw [two] at hi
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  · have resolve : VStep barrierSeen 2 barrier 101 barrierVault _ :=
      .market barrierVault 0 _ (by decide) (.resolve _ 1 rfl (by decide) (by decide)
        ((says_iff_eval (barrier 0).rule.proved 1).2 early)) (fun _ _ => Nat.zero_le _)
    refine ⟨_, _, resolve, rfl, .pay _ [] [⟨1, 0, 1⟩] ⟨0, 1, 1⟩ (.valid 1) rfl rfl (by decide),
      .pay _ [] [⟨1, 0, 1⟩] ⟨0, 1, 1⟩ 0 rfl rfl (by decide), rfl, rfl, rfl⟩

/-- Two forecasts of one number by quadratic bumps over four cells: legs far from each other are not paid both. -/
def forecasts (_ : Nat) : Market Nat := splineMarket 1000 4 10 2 (by decide) (by decide) (by decide) (failTo 1000 6 3 (by decide)) (seen3 ethFeed .mean) 200 1000
def forecastsEnv (m : Nat) : Envelope (forecasts m) := .ofSpline ..

theorem far_bumps_net :
    (sumGoods 2 fun m => cover (fun m => (forecasts m).K) (.less nothing (.both (.claim 0 0) (.claim 1 5))) m * (forecasts m).Q) = 2000 ∧
    checkPolytopeMarginCert 2 forecasts forecastsEnv (Prog.less nothing (.both (.claim 0 0) (.claim 1 5))).coef true 1000 ⟨1000, [], [⟨[0, 1], -1, []⟩], [], [1]⟩ = true := by
  decide +kernel

/-! ## Bands of any sizes -/

/-- Of band `m` of the ladder `q m` were sold. -/
def soldBands (q : Nat → Nat) (m i : Nat) : Int := if i = 1 then -(q m : Int) else 0

/-- **The largest band is the whole of it.** What a hidden ladder needs is known when each of its sizes is compared with the sets that are posted. -/
theorem bands_covered_iff (q : Nat → Nat) (sets : Nat) :
    (∀ m < 4, q m ≤ sets) ↔ ∀ ω, JointAttainable 4 ladder ω → 0 ≤ ((sets * 100 : Nat) : Int) + sumGoods 4 fun m => rowAt (ladder m) (soldBands q m) (ω m) := by
  have row : ∀ m ω, rowAt (ladder m) (soldBands q m) ω = -(q m * (ladder m).pays.pay ω 1 : Nat) := fun m ω => by
    show sumGoods 3 _ = _
    simp [sumGoods, soldBands, Int.natCast_mul, Int.neg_mul]
  have valid : ∀ m x, (ladder m).pays.pay (.valid ((ladder m).decode x)) 1 = if 1000 + 100 * m ≤ x ∧ x < 1100 + 100 * m then 100 else 0 := fun m x => by
    show (if 1 = List.countP (fun c => decide (c ≤ x)) [1000 + 100 * m, 1100 + 100 * m] then 100 else 0) = _
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    repeat' split
    all_goals omega
  constructor
  · rintro h ω ⟨V, by_⟩
    have paid : ∀ m < 4, (ladder m).pays.pay (ω m) 1 = 0 ∨
        (ladder m).pays.pay (ω m) 1 = 100 ∧ 1000 + 100 * m ≤ Atom.num V (lastAtom ethFeed) ∧ Atom.num V (lastAtom ethFeed) < 1100 + 100 * m := fun m hm => by
      rcases by_ m hm with e | ⟨x, hx, e⟩
      · rw [e]; exact .inl rfl
      · have : x = Atom.num V (lastAtom ethFeed) := eval_value hx
        rw [e, valid, this]
        split
        · next c => exact .inr ⟨rfl, c⟩
        · exact .inl rfl
    have h₀ := h 0 (by omega); have h₁ := h 1 (by omega); have h₂ := h 2 (by omega); have h₃ := h 3 (by omega)
    simp only [sumGoods, row]
    rcases paid 0 (by omega) with p₀ | ⟨p₀, l₀, u₀⟩ <;> rcases paid 1 (by omega) with p₁ | ⟨p₁, l₁, u₁⟩ <;>
      rcases paid 2 (by omega) with p₂ | ⟨p₂, l₂, u₂⟩ <;> rcases paid 3 (by omega) with p₃ | ⟨p₃, l₃, u₃⟩ <;> rw [p₀, p₁, p₂, p₃] <;> omega
  · intro h m hm
    let x := 1000 + 100 * m
    have ev : ∀ k, (ladder k).rule.eval (constant fun _ => x) = some x := fun k => by
      have small : x < 2 ^ 64 := by simp only [x]; omega
      have rd : Read.of (.whole ⟨0, 64⟩) x = x := by
        simp only [Read.of, Bits.of, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt small, cap, most]; omega
      show (if (3 : Nat) = 0 then none else (allOf ((Window.times ⟨100, 1, 3⟩).map fun t => (constant (fun _ => x) ethFeed t).map (Read.of (.whole ⟨0, 64⟩)))).map (Stat.of .last)) = _
      simp only [Window.times, constant, Option.map_some, rd]; rfl
    have := h (fun k => .valid ((ladder k).decode x)) ⟨_, fun k _ => .inr ⟨x, ev k, rfl⟩⟩
    simp only [row, valid] at this
    rw [sumGoods_one (l := m) hm fun k _ ne => by rw [ite_eq_right (by simp only [x]; omega)]; simp, ite_eq_left (by simp only [x]; omega)] at this
    omega

#assert_std_axioms sum_range sum_perm sum_flatMap sum_le sumGoods_change sumGoods_le_term mem_once part_whole path_num mostOf_le le_round round_mem cellOf_round last_mem sample_le_most
  touched touches_of mem_usedLits foldl_range dot_range pick valOf_unit floor_le groups_sum owedOn_append put_at put_off paidFor_nonneg paidFor_zero paidFor_claim runs_append supply_legs
  VRuns.append Preparation.runs Preparation.reserves BearerPay.step tooth_preparation_excludes_post owedOn_row owedOn_claimsOf
#assert_std_axioms eval_value value_round sweep_sound rowLow_le cellOf_steps under_le statFollows_sound follows_sound thresholds_bounded group_bound margin_sound farkasOk_sound
  check_sound farkas_lia_covers polytope_cover collect_is_run VStep.good VRuns.good Opened.good polytope_vault_zero_liquidation settle_one settle_all
  polytope_holder_unilateral_exit opens refused polytope_strictly_beats_separable_cover even_failure_costs tooth_cross_feed_mismatch_is_refused tooth_same_rule_hedge_needs_collateral failure_row_nets
  conditional_legs_net barrier_nets_early far_bumps_net bands_covered_iff

end PanZk.Zkvm.SolanaSquared.PolytopeVault
