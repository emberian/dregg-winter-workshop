-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ClockWindowEnvelope
import PanZk.Zkvm.SlotEncryption

/-!
# Sealed forced entries in the serial queue model

Anybody posts an entry into L1's queue. The queue is taken in order, so an entry that waited for good would hold up
all behind it. A sealed entry is sealed to a window of L1's clock (`ClockWindowEnvelope`). It is taken in once its window
is over on a finalized clock, in a batch that is locked. Then each member whose key it needs gives its key of the window:
first into its own log, then to the others, and again whenever it is asked. As many keys as the threshold open it.

`Act` includes posts of strangers, members that stop at any place and start again with their logs, and members that
never give. This model locks one entry at a time. Its liveness result depends on service fairness, permanent uptime
of a quorum and timely columns. It establishes no such guarantees for a network or a batched implementation.
`Course.Fair` also requires crashes, making permanent uptime impossible for any nonempty quorum.
`steady_four_runs` witnesses the service assumptions together with a live post at threshold three.

**Which entries are opened at all** (`live`). An entry names the seats that it is sealed to, and whoever opens it needs
their columns, of those too that give no key. So those who vote for a batch look at the columns that they have of a
window: an entry is live if it is of the window that it was posted in, sealed to every seat whose column came in good
time (`early`), and to none whose column is not here (`here`). Any other is void. Without the first a stranger names a
silent seat in the place of one that answers (`tooth_a_seat_left_out_stops_the_queue`). Without the second a seat gives
its column to a friend alone, and nobody can tell what the friend's entry holds.

* `every_posted_entry_ends_of_service`: in every service-fair run in which as many members as the threshold are up from some time on, and
  their columns came in good time, each posted entry ends: a live one runs, another is void.
* `no_key_before_the_window_is_over`: a member's key of a window is in no log, and with nobody, before the finalized clock
  is past the window and a locked batch holds a live entry of it.
* `nobody_posts_into_a_window_with_keys`: what is posted after a key is out is of another window. So nobody reads an entry
  before its place in the queue is fixed.
-/

namespace PanZk.Zkvm.ForcedWindowLife

set_option autoImplicit false

open PanZk.Zkvm.ClockWindowEnvelope (windowOf windowOf_eq_iff)
open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_congr)
open PanZk.Zkvm.SlotEncryption (cnt_mono)

/-- An entry of the queue: the slot of L1 that it was posted in, the window that it names, and the seats that it is
sealed to. -/
structure Entry where
  slot : Nat
  names : Nat
  seats : Nat → Bool

/-- What does not change: `n` seats of which `t` open, windows of `2^K` slots, what will be posted by number, and for each
window the seats whose columns came in good time, and those whose columns are here when the entry is taken in. -/
structure Net where
  n : Nat
  t : Nat
  K : Nat
  entry : Nat → Entry
  early : Nat → Nat → Bool
  here : Nat → Nat → Bool

namespace Net

variable (N : Net)

/-- The window that entry `j` was posted in. -/
def win (j : Nat) : Nat := windowOf N.K (N.entry j).slot

/-- Whether entry `j` is opened: it names its own window, it is sealed to the seats whose columns came in good time and to
none whose column is not here, and those are enough. -/
def live (j : Nat) : Bool :=
  (N.entry j).names == N.win j && (List.range N.n).all (fun i =>
      (!N.early (N.win j) i || (N.entry j).seats i) && (!(N.entry j).seats i || N.here (N.win j) i))
    && decide (N.t ≤ cnt N.n (N.entry j).seats)

theorem live_early {j i : Nat} (l : N.live j = true) (hi : i < N.n) (e : N.early (N.win j) i = true) :
    (N.entry j).seats i = true := by
  simp only [live, Bool.and_eq_true, List.all_eq_true] at l
  have := (l.1.2 i (List.mem_range.mpr hi)).1
  simpa [e] using this

/-- The first slot after window `w`. -/
def over (w : Nat) : Nat := (w + 1) * 2 ^ N.K

end Net

inductive End where
  | ran
  | void
  deriving DecidableEq

/-- `final` is the finalized slot of L1, `posted` how many entries the queue has had, and `at_` the first that has not
ended. `locked`: a locked batch holds that one. `logged w i`: the log of member `i` has its key of window `w`; `given w i`:
the others have it. -/
structure State where
  final : Nat
  posted : Nat
  at_ : Nat
  locked : Bool
  logged : Nat → Nat → Bool
  given : Nat → Nat → Bool
  up : Nat → Bool
  ended : Nat → Option End

def init : State :=
  ⟨0, 0, 0, false, fun _ _ => false, fun _ _ => false, fun _ => true, fun _ => none⟩

inductive Act where
  | post
  | tick
  | lock
  | log (i : Nat)
  | send (i : Nat)
  | crash (i : Nat)
  | restart (i : Nat)
  | finish
  deriving DecidableEq

def set2 (f : Nat → Nat → Bool) (w i : Nat) : Nat → Nat → Bool := fun v j => (v == w && j == i) || f v j

/-- Whether the keys that are out open entry `j`. -/
def opens (N : Net) (s : State) (j : Nat) : Bool :=
  decide (N.t ≤ cnt N.n fun i => s.given (N.win j) i && (N.entry j).seats i)

/-- When something can happen. A post is in a slot that is not final yet. A live entry is taken in when its window is
over, and another at once. Nothing is given that the log has not. -/
def can (N : Net) (s : State) : Act → Bool
  | .post => decide (s.final ≤ (N.entry s.posted).slot)
  | .tick => true
  | .lock => decide (s.at_ < s.posted) && !s.locked && (!N.live s.at_ || decide (N.over (N.win s.at_) ≤ s.final))
  | .log i => s.locked && N.live s.at_ && s.up i && !s.logged (N.win s.at_) i
  | .send i => s.locked && N.live s.at_ && s.up i && s.logged (N.win s.at_) i
  | .crash _ => true
  | .restart _ => true
  | .finish => s.locked && (!N.live s.at_ || opens N s s.at_)

/-- A member that stops keeps its log and nothing else. -/
def run (N : Net) (s : State) : Act → State
  | .post => { s with posted := s.posted + 1 }
  | .tick => { s with final := s.final + 1 }
  | .lock => { s with locked := true }
  | .log i => { s with logged := set2 s.logged (N.win s.at_) i }
  | .send i => { s with given := set2 s.given (N.win s.at_) i }
  | .crash i => { s with up := fun j => j != i && s.up j }
  | .restart i => { s with up := fun j => j == i || s.up j }
  | .finish =>
    { s with
      at_ := s.at_ + 1
      locked := false
      ended := fun j => if j = s.at_ then some (if N.live s.at_ then .ran else .void) else s.ended j }

inductive Reached (N : Net) : State → Prop where
  | init : Reached N init
  | step {s : State} (a : Act) : Reached N s → can N s a = true → Reached N (run N s a)

/-! ## What holds in every state -/

/-- What is so in every state that is reached. -/
structure Sound (N : Net) (s : State) : Prop where
  inQueue : s.at_ ≤ s.posted
  held : s.locked = true → s.at_ < s.posted
  over : s.locked = true → N.live s.at_ = true → N.over (N.win s.at_) ≤ s.final
  given : ∀ w i, s.given w i = true → s.logged w i = true
  logged : ∀ w i, s.logged w i = true →
    N.over w ≤ s.final ∧ ∃ j, N.win j = w ∧ N.live j = true ∧ (j < s.at_ ∨ j = s.at_ ∧ s.locked = true)
  ended : ∀ j, j < s.at_ → s.ended j = some (if N.live j then .ran else .void)

theorem set2_true {f : Nat → Nat → Bool} {w i v j : Nat} :
    set2 f w i v j = true ↔ v = w ∧ j = i ∨ f v j = true := by
  simp [set2, Bool.or_eq_true, Bool.and_eq_true]

theorem sound {N : Net} {s : State} (r : Reached N s) : Sound N s := by
  induction r with
  | init => exact ⟨Nat.le_refl _, by simp [init], by simp [init], by simp [init], by simp [init], by simp [init]⟩
  | @step s a _ c ih =>
    obtain ⟨q, h, o, g, l, e⟩ := ih
    cases a with
    | post => exact ⟨Nat.le_succ_of_le q, fun x => Nat.lt_succ_of_lt (h x), o, g, l, e⟩
    | tick =>
      exact ⟨q, h, fun x y => Nat.le_succ_of_le (o x y), g, fun w i x => ⟨Nat.le_succ_of_le (l w i x).1, (l w i x).2⟩, e⟩
    | lock =>
      simp only [can, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at c
      refine ⟨q, fun _ => c.1.1, fun _ y => ?_, g, fun w i x => ⟨(l w i x).1, ?_⟩, e⟩
      · rcases c.2 with z | z
        · rw [show N.live s.at_ = true from y] at z; cases z
        · exact z
      · obtain ⟨j, a, b, d⟩ := (l w i x).2
        exact ⟨j, a, b, d.imp id fun d => ⟨d.1, rfl⟩⟩
    | log k =>
      simp only [can, Bool.and_eq_true] at c
      refine ⟨q, h, o, fun w i x => set2_true.mpr (.inr (g w i x)), fun w i x => ?_, e⟩
      rcases set2_true.mp x with ⟨rfl, _⟩ | x
      · exact ⟨o c.1.1.1 c.1.1.2, s.at_, rfl, c.1.1.2, .inr ⟨rfl, c.1.1.1⟩⟩
      · exact l w i x
    | send k =>
      simp only [can, Bool.and_eq_true] at c
      refine ⟨q, h, o, fun w i x => ?_, l, e⟩
      rcases set2_true.mp x with ⟨rfl, rfl⟩ | x
      · exact c.2
      · exact g w i x
    | crash k => exact ⟨q, h, o, g, l, e⟩
    | restart k => exact ⟨q, h, o, g, l, e⟩
    | finish =>
      simp only [can, Bool.and_eq_true] at c
      refine ⟨h c.1, by simp [run], by simp [run], g, fun w i x => ⟨(l w i x).1, ?_⟩, fun j hj => ?_⟩
      · obtain ⟨j, a, b, d⟩ := (l w i x).2
        refine ⟨j, a, b, .inl ?_⟩
        simp only [run]
        rcases d with d | d <;> omega
      · simp only [run] at hj ⊢
        by_cases z : j = s.at_
        · subst z; simp
        · simp only [z, ite_false]; exact e j (by omega)

/-- **No member's key of a window is out, nor in its log, before the window is over** on the finalized clock, and before a
locked batch holds a live entry of that window. -/
theorem no_key_before_the_window_is_over {N : Net} {s : State} (r : Reached N s) {w i : Nat}
    (out : s.logged w i = true ∨ s.given w i = true) :
    N.over w ≤ s.final ∧ ∃ j, j < s.posted ∧ N.win j = w ∧ N.live j = true ∧ (j < s.at_ ∨ j = s.at_ ∧ s.locked = true) := by
  have S := sound r
  obtain ⟨a, j, b, d, e⟩ := S.logged w i (out.elim id (S.given w i))
  refine ⟨a, j, ?_, b, d, e⟩
  rcases e with e | ⟨rfl, e⟩
  · exact Nat.lt_of_lt_of_le e S.inQueue
  · exact S.held e

/-- **Whoever posts when a key of `w` is out posts into another window**: every entry that the key reads has its place in
the queue already. -/
theorem nobody_posts_into_a_window_with_keys {N : Net} {s : State} (r : Reached N s) {w i : Nat}
    (out : s.logged w i = true ∨ s.given w i = true) (posts : can N s .post = true) : N.win s.posted ≠ w := by
  have a := (no_key_before_the_window_is_over r out).1
  simp only [can, decide_eq_true_eq] at posts
  intro h
  have := ((windowOf_eq_iff N.K _ w).mp h).2
  unfold Net.over at a
  omega

/-! ## What is left to do -/

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => total m f + f m

theorem total_le : ∀ (m : Nat) (f g : Nat → Nat), (∀ j, j < m → f j ≤ g j) → total m f ≤ total m g
  | 0, _, _, _ => Nat.le_refl _
  | m + 1, f, g, h => Nat.add_le_add (total_le m f g fun j hj => h j (by omega)) (h m (by omega))

theorem total_lt : ∀ (m : Nat) (f g : Nat → Nat), (∀ j, j < m → f j ≤ g j) → (∃ j, j < m ∧ f j < g j) →
    total m f < total m g
  | 0, _, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | m + 1, f, g, h, ⟨j, hj, lt⟩ => by
    show total m f + f m < total m g + g m
    have last := h m (by omega)
    by_cases e : j = m
    · subst e
      have := total_le j f g fun i hi => h i (by omega)
      omega
    · have := total_lt m f g (fun i hi => h i (by omega)) ⟨j, by omega, lt⟩
      omega

theorem cnt_lt : ∀ (n : Nat) (a b : Nat → Bool), (∀ i, i < n → a i = true → b i = true) →
    (∃ i, i < n ∧ a i = false ∧ b i = true) → cnt n a < cnt n b
  | 0, _, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | n + 1, a, b, h, ⟨i, hi, ha, hb⟩ => by
    have le := cnt_mono n a b fun j hj => h j (by omega)
    by_cases e : i = n
    · subst e
      simp only [cnt, ha, hb]
      simp
      omega
    · have lt := cnt_lt n a b (fun j hj => h j (by omega)) ⟨i, by omega, ha, hb⟩
      have last := h n (by omega)
      simp only [cnt]
      cases x : a n
      · simp; omega
      · simp [last x]; omega

/-- Of the members `L`, how many keys of `w` are not in their logs, and how many are not out. -/
def missing (N : Net) (L : Nat → Bool) (s : State) (w : Nat) : Nat :=
  cnt N.n (fun i => L i && !s.logged w i) + cnt N.n (fun i => L i && !s.given w i)

/-- What is left to do for entry `j`: slots until its window is over, its lock, the keys of the members `L`, and to
finish it. -/
def left (N : Net) (L : Nat → Bool) (s : State) (j : Nat) : Nat :=
  if j < s.at_ then 0
  else (if j = s.at_ ∧ s.locked = true then 1 else 2)
    + if N.live j = true then (N.over (N.win j) - s.final) + missing N L s (N.win j) else 0

/-- What is left for the entries up to `k`. -/
def work (N : Net) (L : Nat → Bool) (s : State) (k : Nat) : Nat := total (k + 1) (left N L s)

theorem missing_le (N : Net) (L : Nat → Bool) {s s' : State} (w : Nat)
    (l : ∀ i, s.logged w i = true → s'.logged w i = true) (g : ∀ i, s.given w i = true → s'.given w i = true) :
    missing N L s' w ≤ missing N L s w := by
  refine Nat.add_le_add (cnt_mono _ _ _ fun i _ h => ?_) (cnt_mono _ _ _ fun i _ h => ?_)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨h.1, ?_⟩
    cases x : s.logged w i with
    | false => rfl
    | true => rw [l i x] at h; exact absurd h.2 (by decide)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨h.1, ?_⟩
    cases x : s.given w i with
    | false => rfl
    | true => rw [g i x] at h; exact absurd h.2 (by decide)

/-- Nothing that happens makes it more: not a stranger's post, and not a member that stops. -/
theorem left_le {N : Net} (L : Nat → Bool) (s : State) (a : Act) (c : can N s a = true) (j : Nat) :
    left N L (run N s a) j ≤ left N L s j := by
  have keys : ∀ w, missing N L (run N s a) w ≤ missing N L s w := fun w =>
    missing_le N L w (fun i h => by cases a <;> first | exact h | exact set2_true.mpr (.inr h))
      (fun i h => by cases a <;> first | exact h | exact set2_true.mpr (.inr h))
  have keys := keys (N.win j)
  have slots : s.final ≤ (run N s a).final := by cases a <;> simp [run]
  have head : (run N s a).at_ = s.at_ ∧ (s.locked = true → (run N s a).locked = true) ∨
      (run N s a).at_ = s.at_ + 1 ∧ s.locked = true := by
    cases a <;> simp [run]
    case finish => simp only [can, Bool.and_eq_true] at c; exact c.1
  unfold left
  rcases head with ⟨e, k⟩ | ⟨e, k⟩
  · rw [e]
    by_cases x : j < s.at_
    · simp [x]
    · simp only [x, ite_false]
      refine Nat.add_le_add ?_ ?_
      · by_cases y : j = s.at_ ∧ s.locked = true
        · simp [y, k y.2]
        · simp only [y, ite_false]; split <;> omega
      · split <;> omega
  · rw [e]
    by_cases x : j < s.at_ + 1
    · simp [x]
    · have x' : ¬ j < s.at_ := by omega
      have y : ¬ (j = s.at_ + 1 ∧ (run N s a).locked = true) := by
        intro y
        cases a <;> simp [run] at e y
      have z : ¬ (j = s.at_ ∧ s.locked = true) := by omega
      simp only [x, x', y, z, ite_false]
      refine Nat.add_le_add (Nat.le_refl _) ?_
      split <;> omega

/-! ## Who has to do what -/

/-- What brings the first entry nearer to its end: the clock, the batch that takes it in, a key of a member of `L`, or
its opening. -/
def Helps (N : Net) (L : Nat → Bool) (s : State) : Act → Prop
  | .tick => s.at_ < s.posted ∧ s.locked = false ∧ N.live s.at_ = true ∧ s.final < N.over (N.win s.at_)
  | .lock => can N s .lock = true
  | .log i => s.locked = true ∧ N.live s.at_ = true ∧ i < N.n ∧ L i = true ∧ s.logged (N.win s.at_) i = false
  | .send i => s.locked = true ∧ N.live s.at_ = true ∧ i < N.n ∧ L i = true ∧ s.logged (N.win s.at_) i = true ∧
      s.given (N.win s.at_) i = false
  | .finish => can N s .finish = true
  | _ => False

theorem helps_can {N : Net} {L : Nat → Bool} {s : State} {a : Act} (h : Helps N L s a) (up : ∀ i, L i = true → s.up i = true) :
    can N s a = true := by
  cases a with
  | tick => rfl
  | lock => exact h
  | finish => exact h
  | log i => simp [can, h.1, h.2.1, up i h.2.2.2.1, h.2.2.2.2]
  | send i => simp [can, h.1, h.2.1, up i h.2.2.2.1, h.2.2.2.2.1]
  | post => exact h.elim
  | crash _ => exact h.elim
  | restart _ => exact h.elim

/-- What helps leaves less to do. -/
theorem helps_less {N : Net} {L : Nat → Bool} {s : State} {a : Act} (h : Helps N L s a) (c : can N s a = true)
    {k : Nat} (first : s.at_ ≤ k) : work N L (run N s a) k < work N L s k := by
  refine total_lt _ _ _ (fun j _ => left_le L s a c j) ⟨s.at_, by omega, ?_⟩
  cases a with
  | tick =>
    obtain ⟨_, u, l, o⟩ := h
    simp only [left, run, missing, Nat.lt_irrefl, ite_false, u, l, ite_true, Bool.false_eq_true, and_false]
    omega
  | lock =>
    simp only [can, Bool.and_eq_true, Bool.not_eq_true'] at c
    simp only [left, run, missing, Nat.lt_irrefl, ite_false, c.1.2, Bool.false_eq_true, and_false, and_self, ite_true]
    omega
  | finish =>
    simp only [left, run, Nat.lt_succ_self, ite_true, Nat.lt_irrefl, ite_false]
    split <;> omega
  | log i =>
    obtain ⟨u, l, hi, li, un⟩ := h
    have less : cnt N.n (fun x => L x && !set2 s.logged (N.win s.at_) i (N.win s.at_) x)
        < cnt N.n (fun x => L x && !s.logged (N.win s.at_) x) := by
      refine cnt_lt _ _ _ (fun x _ hx => ?_) ⟨i, hi, by simp [set2], by simp [li, un]⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', set2, Bool.or_eq_false_iff] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    simp only [left, run, missing, Nat.lt_irrefl, ite_false, u, l, ite_true, and_self]
    omega
  | send i =>
    obtain ⟨u, l, hi, li, _, un⟩ := h
    have less : cnt N.n (fun x => L x && !set2 s.given (N.win s.at_) i (N.win s.at_) x)
        < cnt N.n (fun x => L x && !s.given (N.win s.at_) x) := by
      refine cnt_lt _ _ _ (fun x _ hx => ?_) ⟨i, hi, by simp [set2], by simp [li, un]⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', set2, Bool.or_eq_false_iff] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    simp only [left, run, missing, Nat.lt_irrefl, ite_false, u, l, ite_true, and_self]
    omega
  | post => exact h.elim
  | crash _ => exact h.elim
  | restart _ => exact h.elim

/-- **There is always something to do.** While an entry waits, the clock, the maker of batches or a member of `L` can bring
the first one nearer to its end, if `L` are as many as open an entry and their columns came in good time. -/
theorem something_helps {N : Net} {L : Nat → Bool} (quorum : N.t ≤ cnt N.n L)
    (known : ∀ j i, N.live j = true → L i = true → N.early (N.win j) i = true) {s : State} (waits : s.at_ < s.posted) :
    ∃ a, Helps N L s a := by
  cases u : s.locked with
  | false =>
    by_cases o : N.live s.at_ = true ∧ s.final < N.over (N.win s.at_)
    · exact ⟨.tick, waits, u, o.1, o.2⟩
    · refine ⟨.lock, ?_⟩
      simp only [Helps, can, u, waits, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      cases l : N.live s.at_ with
      | false => exact .inl rfl
      | true => exact .inr (Nat.le_of_not_lt fun x => o ⟨l, x⟩)
  | true =>
    cases l : N.live s.at_ with
    | false => exact ⟨.finish, by simp [Helps, can, u, l]⟩
    | true =>
      by_cases x : ∃ i, i < N.n ∧ L i = true ∧ s.given (N.win s.at_) i = false
      · obtain ⟨i, hi, li, g⟩ := x
        cases y : s.logged (N.win s.at_) i with
        | false => exact ⟨.log i, u, l, hi, li, y⟩
        | true => exact ⟨.send i, u, l, hi, li, y, g⟩
      · refine ⟨.finish, ?_⟩
        have all : N.t ≤ cnt N.n fun i => s.given (N.win s.at_) i && (N.entry s.at_).seats i := by
          refine Nat.le_trans quorum (cnt_mono _ _ _ fun i hi li => ?_)
          rw [Bool.and_eq_true]
          refine ⟨?_, N.live_early l hi (known _ i l li)⟩
          cases g : s.given (N.win s.at_) i with
          | true => rfl
          | false => exact absurd ⟨i, hi, li, g⟩ x
        simp [Helps, can, u, opens, all]

theorem lock_iff {N : Net} {s : State} : can N s .lock = true ↔
    s.at_ < s.posted ∧ s.locked = false ∧ (N.live s.at_ = false ∨ N.over (N.win s.at_) ≤ s.final) := by
  simp [can, and_assoc]

theorem finish_iff {N : Net} {s : State} : can N s .finish = true ↔
    s.locked = true ∧ (N.live s.at_ = false ∨ N.t ≤ cnt N.n fun i => s.given (N.win s.at_) i && (N.entry s.at_).seats i) := by
  simp [can, opens]

/-- What would help goes on to help until there is less to do. -/
theorem helps_on {N : Net} {L : Nat → Bool} {s : State} {a b : Act} (h : Helps N L s a) (c : can N s b = true) {k : Nat}
    (first : s.at_ ≤ k) (same : work N L (run N s b) k = work N L s k) : Helps N L (run N s b) a := by
  have no : ¬ Helps N L s b := fun x => by have := helps_less x c first; omega
  have queue : s.at_ < s.posted → s.at_ < s.posted + 1 := Nat.lt_succ_of_lt
  cases b with
  | crash i => cases a <;> exact h
  | restart i => cases a <;> exact h
  | lock => exact absurd c no
  | finish => exact absurd c no
  | post =>
    cases a with
    | tick => exact ⟨queue h.1, h.2⟩
    | lock =>
      have h := lock_iff.mp h
      exact lock_iff.mpr ⟨queue h.1, h.2⟩
    | _ => exact h
  | tick =>
    cases a with
    | tick => exact absurd h no
    | lock =>
      have h := lock_iff.mp h
      exact lock_iff.mpr ⟨h.1, h.2.1, h.2.2.imp id Nat.le_succ_of_le⟩
    | _ => exact h
  | log i =>
    simp only [can, Bool.and_eq_true, Bool.not_eq_true'] at c
    cases a with
    | log x =>
      obtain ⟨u, l, hi, li, un⟩ := h
      refine ⟨u, l, hi, li, ?_⟩
      by_cases e : x = i
      · subst e; exact absurd ⟨u, l, hi, li, un⟩ no
      · simp [run, set2, e, un]
    | send x =>
      obtain ⟨u, l, hi, li, lg, un⟩ := h
      exact ⟨u, l, hi, li, set2_true.mpr (.inr lg), un⟩
    | _ => exact h
  | send i =>
    simp only [can, Bool.and_eq_true] at c
    cases a with
    | send x =>
      obtain ⟨u, l, hi, li, lg, un⟩ := h
      refine ⟨u, l, hi, li, lg, ?_⟩
      by_cases e : x = i
      · subst e; exact absurd ⟨u, l, hi, li, lg, un⟩ no
      · simp [run, set2, e, un]
    | finish =>
      have h := finish_iff.mp h
      refine finish_iff.mpr ⟨h.1, h.2.imp id fun g => Nat.le_trans g (cnt_mono _ _ _ fun x _ y => ?_)⟩
      rw [Bool.and_eq_true] at y ⊢
      exact ⟨set2_true.mpr (.inr y.1), y.2⟩
    | _ => exact h

/-! ## Every entry ends -/

/-- What happens, one after another. -/
structure Course (N : Net) where
  state : Nat → State
  act : Nat → Act
  start : state 0 = init
  goes : ∀ m, can N (state m) (act m) = true ∧ state (m + 1) = run N (state m) (act m)

/-- Fairness for every action, including crashes. See `Course.ServiceFair` for liveness with a stable quorum. -/
def Course.Fair {N : Net} (C : Course N) : Prop :=
  ∀ m a, (∀ m', m ≤ m' → can N (C.state m') a = true) → ∃ m', m ≤ m' ∧ C.act m' = a

/-- Service obligations cover the clock, lock, completion and rostered seats. In particular,
an enabled crash is never a reason to require a healthy member to fail. -/
def Act.service (n : Nat) : Act → Bool
  | .tick | .lock | .finish => true
  | .log i | .send i => decide (i < n)
  | .post | .crash _ | .restart _ => false

def Course.ServiceFair {N : Net} (C : Course N) : Prop :=
  ∀ m (a : Act), a.service N.n = true → (∀ m', m ≤ m' → can N (C.state m') a = true) →
    ∃ m', m ≤ m' ∧ C.act m' = a

theorem helps_service {N : Net} {L : Nat → Bool} {s : State} {a : Act} (h : Helps N L s a) :
    a.service N.n = true := by
  cases a <;> first | rfl | exact False.elim h | exact decide_eq_true h.2.2.1

/-- The original all-action fairness forces the permanent quorum to have
size zero. A crash is enabled even if the member never wants to stop. -/
theorem Course.Fair.no_permanent_quorum {N : Net} {C : Course N} (fair : C.Fair)
    {L : Nat → Bool} {from_ : Nat}
    (up : ∀ m i, from_ ≤ m → L i = true → (C.state m).up i = true) :
    cnt N.n L = 0 := by
  have absent (i : Nat) : L i = false := by
    cases h : L i with
    | false => rfl
    | true =>
      obtain ⟨m, late, crash⟩ := fair from_ (.crash i) fun _ _ => rfl
      have live := up (m + 1) i (Nat.le_succ_of_le late) h
      rw [(C.goes m).2, crash] at live
      simp [run] at live
  suffices empty : ∀ n, cnt n L = 0 from empty _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [cnt, ih, absent]

theorem Course.reached {N : Net} (C : Course N) : ∀ m, Reached N (C.state m)
  | 0 => C.start ▸ .init
  | m + 1 => (C.goes m).2 ▸ .step _ (C.reached m) (C.goes m).1

theorem Course.posted_mono {N : Net} (C : Course N) {m m' : Nat} (h : m ≤ m') : (C.state m).posted ≤ (C.state m').posted := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ih ?_
    rw [(C.goes _).2]
    cases C.act _ <;> simp [run]

/-- **Every posted entry ends, whoever posted it and whatever is in it.** Service is fair, and the members `L` are up from
time `from_` on; before that they may have stopped at any place and started again. They are as many as open an entry, and
their columns came in good time for the windows of live entries. Nothing is asked of any other member. A live entry runs, and
another is void. -/
theorem every_posted_entry_ends_of_service {N : Net} (C : Course N) (fair : C.ServiceFair) {L : Nat → Bool} {from_ : Nat}
    (up : ∀ m i, from_ ≤ m → L i = true → (C.state m).up i = true) (quorum : N.t ≤ cnt N.n L)
    (known : ∀ j i, N.live j = true → L i = true → N.early (N.win j) i = true) {m k : Nat} (posted : k < (C.state m).posted) :
    ∃ m', m ≤ m' ∧ (C.state m').ended k = some (if N.live k then .ran else .void) := by
  suffices ends : ∀ (d m : Nat), from_ ≤ m → k < (C.state m).posted → work N L (C.state m) k ≤ d →
      ∃ m', m ≤ m' ∧ k < (C.state m').at_ by
    obtain ⟨m', h, e⟩ := ends _ (max m from_) (Nat.le_max_right _ _)
      (Nat.lt_of_lt_of_le posted (C.posted_mono (Nat.le_max_left _ _))) (Nat.le_refl _)
    exact ⟨m', Nat.le_trans (Nat.le_max_left _ _) h, (sound (C.reached m')).ended k e⟩
  intro d
  induction d with
  | zero =>
    intro m _ _ w
    refine ⟨m, Nat.le_refl _, ?_⟩
    have last : left N L (C.state m) k ≤ work N L (C.state m) k := Nat.le_add_left _ _
    apply Classical.byContradiction
    intro x
    unfold left at last
    simp only [x, ite_false] at last
    split at last <;> omega
  | succ d ih =>
    intro m late there w
    by_cases x : k < (C.state m).at_
    · exact ⟨m, Nat.le_refl _, x⟩
    have x : (C.state m).at_ ≤ k := Nat.le_of_not_lt x
    -- Somewhere later there is less to do, or it would help for good, and what helps is done some time.
    have less : ∃ m', m ≤ m' ∧ work N L (C.state (m' + 1)) k < work N L (C.state m') k ∧
        work N L (C.state m') k ≤ work N L (C.state m) k := by
      apply Classical.byContradiction
      intro none
      have never : ∀ m', m ≤ m' → work N L (C.state m') k = work N L (C.state m) k ∧
          (C.state m').at_ ≤ k ∧ ∀ a, Helps N L (C.state m) a → Helps N L (C.state m') a := by
        intro m' h
        induction h with
        | refl => exact ⟨rfl, x, fun _ h => h⟩
        | @step m' h i =>
          have c := C.goes m'
          have le : work N L (C.state (m' + 1)) k ≤ work N L (C.state m') k := by
            rw [c.2]; exact total_le _ _ _ fun j _ => left_le L _ _ c.1 j
          have same : work N L (C.state (m' + 1)) k = work N L (C.state m') k := by
            refine Nat.le_antisymm le (Nat.le_of_not_lt fun lt => none ⟨m', h, lt, ?_⟩)
            rw [i.1]; exact Nat.le_refl _
          have first : (C.state (m' + 1)).at_ ≤ k := by
            have still : (C.state (m' + 1)).at_ = (C.state m').at_ := by
              rw [c.2]
              cases b : C.act m' <;> try rfl
              have g := c.1
              rw [b] at g
              have := helps_less (N := N) (L := L) (a := .finish) g g i.2.1
              rw [c.2, b] at same
              omega
            rw [still]; exact i.2.1
          refine ⟨same.trans i.1, first, fun a ha => ?_⟩
          rw [c.2] at same ⊢
          exact helps_on (i.2.2 a ha) c.1 i.2.1 same
      obtain ⟨a, ha⟩ := something_helps quorum known (Nat.lt_of_le_of_lt x there)
      obtain ⟨m', h, e⟩ := fair m a (helps_service ha) fun m' h => helps_can ((never m' h).2.2 a ha) fun i => up m' i (Nat.le_trans late h)
      have c := C.goes m'
      have := helps_less ((never m' h).2.2 a ha) (e ▸ c.1) (never m' h).2.1
      refine none ⟨m', h, ?_, Nat.le_of_eq (never m' h).1⟩
      rw [c.2, e]; exact this
    obtain ⟨m', h, lt, le⟩ := less
    obtain ⟨m'', h', e⟩ := ih (m' + 1) (by omega) (Nat.lt_of_lt_of_le there (C.posted_mono (by omega))) (by omega)
    exact ⟨m'', by omega, e⟩

/-- Original all-action statement, retained for callers. With a positive
threshold its premises clash by `Course.Fair.no_permanent_quorum`. -/
theorem every_posted_entry_ends {N : Net} (C : Course N) (fair : C.Fair) {L : Nat → Bool} {from_ : Nat}
    (up : ∀ m i, from_ ≤ m → L i = true → (C.state m).up i = true) (quorum : N.t ≤ cnt N.n L)
    (known : ∀ j i, N.live j = true → L i = true → N.early (N.win j) i = true) {m k : Nat} (posted : k < (C.state m).posted) :
    ∃ m', m ≤ m' ∧ (C.state m').ended k = some (if N.live k then .ran else .void) :=
  every_posted_entry_ends_of_service C (fun m a _ => fair m a) up quorum known posted

/-! ## Schedulers in the model

Try a request each step, ticking if blocked. The request stream visits every
action infinitely often, including actions with arbitrary natural indices.
Suppress failures and restarts for a second schedule with permanent uptime.
These are witnesses in the model. A deployed scheduler still owes service. -/

namespace Schedule

/-- The number of trailing ones in binary. -/
def visit (n : Nat) : Nat :=
  if n % 2 = 0 then 0 else visit (n / 2) + 1
termination_by n
decreasing_by omega

theorem visits (m k : Nat) : ∃ n, m ≤ n ∧ visit n = k := by
  induction k with
  | zero => exact ⟨2*m, by omega, by rw [visit, if_pos (by omega)]⟩
  | succ k ih =>
    obtain ⟨n, h, e⟩ := ih
    exact ⟨2*n+1, by omega, by rw [visit, if_neg (by omega), show (2*n+1)/2 = n by omega, e]⟩

def request : Nat → Act
  | 0 => .post
  | 1 => .tick
  | 2 => .lock
  | 3 => .finish
  | n + 4 =>
    if n % 4 = 0 then .log (n / 4)
    else if n % 4 = 1 then .send (n / 4)
    else if n % 4 = 2 then .crash (n / 4)
    else .restart (n / 4)

theorem requested (m : Nat) (a : Act) : ∃ n, m ≤ n ∧ request (visit n) = a := by
  have index : ∃ k, request k = a := by
    cases a with
    | post => exact ⟨0, rfl⟩
    | tick => exact ⟨1, rfl⟩
    | lock => exact ⟨2, rfl⟩
    | finish => exact ⟨3, rfl⟩
    | log i => exact ⟨4*i+4, by rw [request, if_pos (by omega), show 4*i/4 = i by omega]⟩
    | send i => exact ⟨4*i+1+4, by rw [request, if_neg (by omega), if_pos (by omega),
        show (4*i+1)/4 = i by omega]⟩
    | crash i => exact ⟨4*i+2+4, by rw [request, if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show (4*i+2)/4 = i by omega]⟩
    | restart i => exact ⟨4*i+3+4, by rw [request, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show (4*i+3)/4 = i by omega]⟩
  obtain ⟨k, hk⟩ := index
  obtain ⟨n, hn, eq⟩ := visits m k
  exact ⟨n, hn, by rw [eq, hk]⟩

def choose (N : Net) (s : State) (a : Act) := if can N s a then a else Act.tick

def states (N : Net) (f : Act → Act) : Nat → State
  | 0 => init
  | n + 1 => let s := states N f n
             run N s (choose N s (f (request (visit n))))

def course (N : Net) (f : Act → Act) : Course N where
  state := states N f
  act n := choose N (states N f n) (f (request (visit n)))
  start := rfl
  goes := by
    intro n
    refine ⟨?_, rfl⟩
    unfold choose
    split
    · assumption
    · rfl

theorem serves (N : Net) (f : Act → Act) (m : Nat) (a : Act) (keep : f a = a)
    (enabled : ∀ n, m ≤ n → can N ((course N f).state n) a = true) :
    ∃ n, m ≤ n ∧ (course N f).act n = a := by
  obtain ⟨n, h, hit⟩ := requested m a
  refine ⟨n, h, ?_⟩
  change choose N ((course N f).state n) (f (request (visit n))) = a
  rw [hit, keep, choose, if_pos (enabled n h)]

theorem all_fair (N : Net) : (course N id).Fair :=
  fun m a => serves N id m a rfl

def steady : Act → Act
  | .crash _ | .restart _ => .tick
  | a => a

theorem steady_fair (N : Net) : (course N steady).ServiceFair := by
  intro m a ha
  apply serves
  cases a <;> first | rfl | contradiction

theorem steady_up (N : Net) (m i : Nat) : ((course N steady).state m).up i = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [((course N steady).goes m).2]
    change (run N ((course N steady).state m)
      (choose N _ (steady (request (visit m))))).up i = true
    unfold choose
    split
    · cases request (visit m) <;> exact ih
    · exact ih

end Schedule

/-! ## Four members of whom three open -/

/-- Windows of four slots. Entry 0 is posted in slot 1 and names its window, entry 1 in slot 2 and names another, and the
rest long after. The fourth member's columns are there like the others'. -/
def four : Net where
  n := 4
  t := 3
  K := 2
  entry := fun | 0 => ⟨1, 0, fun _ => true⟩ | 1 => ⟨2, 5, fun _ => true⟩ | j => ⟨100 + j, 0, fun _ => true⟩
  early := fun _ _ => true
  here := fun _ _ => true

/-- A positive threshold with an actual post and a permanent quorum. The
scheduler visits seat indices beyond the roster too. Only three are needed. -/
theorem steady_four_runs :
    let C := Schedule.course four Schedule.steady
    0 < (C.state 1).posted ∧ ∃ n, 1 ≤ n ∧ (C.state n).ended 0 = some .ran := by
  intro C
  have posted : 0 < (C.state 1).posted := by
    rw [(C.goes 0).2, C.start]
    have first : C.act 0 = .post := by
      change Schedule.choose four init (Schedule.steady (Schedule.request (Schedule.visit 0))) = .post
      rw [Schedule.visit, if_pos rfl]
      rfl
    rw [first]
    exact Nat.zero_lt_one
  have ends := every_posted_entry_ends_of_service C (Schedule.steady_fair four)
    (L := fun i => decide (i < 3)) (from_ := 0)
    (fun m i _ _ => Schedule.steady_up four m i) (by decide) (fun _ _ _ _ => rfl) posted
  rw [if_pos (show four.live 0 = true by decide)] at ends
  exact ⟨posted, ends⟩

/-- Do these one after another, if each can be done. -/
def does (N : Net) : State → List Act → Option State
  | s, [] => some s
  | s, a :: l => if can N s a then does N (run N s a) l else none

/-- The fourth member never gives. The second stops after its log has its key and before anybody else does, starts again
and is asked again. The entry runs, and the one that names another window waits for nobody's key. -/
theorem a_restart_between_the_log_and_the_word :
    (does four init [.post, .post, .tick, .tick, .tick, .tick, .lock, .log 0, .send 0, .log 1, .crash 1, .log 2, .send 2,
      .restart 1, .send 1, .finish, .lock, .finish]).map (fun s => (s.ended 0, s.ended 1, s.given 0 3))
      = some (some .ran, some .void, false) := by
  decide

/-- With two keys it does not open, and before its window is over it is not taken in. -/
theorem two_keys_do_not_open :
    (does four init [.post, .tick, .tick, .tick, .lock]).isNone ∧
      (does four init [.post, .tick, .tick, .tick, .tick, .lock, .log 0, .send 0, .log 1, .send 1, .finish]).isNone := by
  decide

/-- **Why an entry has to be sealed to every seat whose column came in good time.** A stranger seals to seats 0, 1 and 3, as many as
open an entry. Seat 3 is silent, seats 0, 1 and 2 are up and give what they have: two of those keys read it, never three.
Such an entry is void. -/
theorem tooth_a_seat_left_out_stops_the_queue :
    let L : Nat → Bool := fun i => decide (i < 3)
    let left_out : Nat → Bool := fun i => i != 2
    3 ≤ cnt 4 L ∧ 3 ≤ cnt 4 left_out ∧ cnt 4 (fun i => L i && left_out i) = 2 ∧
      Net.live { four with entry := fun _ => ⟨1, 0, left_out⟩ } 0 = false := by
  decide

end PanZk.Zkvm.ForcedWindowLife

#assert_std_axioms
  PanZk.Zkvm.ForcedWindowLife.Course.Fair.no_permanent_quorum
  PanZk.Zkvm.ForcedWindowLife.every_posted_entry_ends_of_service
  PanZk.Zkvm.ForcedWindowLife.every_posted_entry_ends
  PanZk.Zkvm.ForcedWindowLife.Schedule.all_fair
  PanZk.Zkvm.ForcedWindowLife.Schedule.steady_fair
  PanZk.Zkvm.ForcedWindowLife.Schedule.steady_up
  PanZk.Zkvm.ForcedWindowLife.steady_four_runs
  PanZk.Zkvm.ForcedWindowLife.a_restart_between_the_log_and_the_word
  PanZk.Zkvm.ForcedWindowLife.two_keys_do_not_open
  PanZk.Zkvm.ForcedWindowLife.tooth_a_seat_left_out_stops_the_queue
