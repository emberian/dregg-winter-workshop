import CommonPlan
import PermissionCircuit

/-!
Clearing while authority is still unresolved.

'CommonPlan.uniform' asks when separate plans in every world imply a
single plan for an upward-closed goal. Here we *compute* the greatest
single plan even when that implication fails. No rectangular support
assumption. A new authenticated observation can shrink the support.

Interpret every stack as authority to settle any permitted prefix, paid
out of exclusive per-port resources including simultaneous receipts.
Outstanding rights are still subject to the original priority order.
The result does not authorize changing that order or fixing a holder's
remaining private choice. Atomic posting, truthful opening balances,
the accuracy of the possible-type sets, and proof privacy are separate
obligations.
-/
namespace Coordination.Clearing
open PrefixNet CommonPlan
set_option autoImplicit false
variable {I A T : Type}

/-- A different uncertainty set at each stack position. -/
abbrev Possible (I T : Type) := I → Nat → T → Prop

def project (worlds : Profile I T → Prop) : Possible I T :=
  fun i k t => ∃ p, worlds p ∧ p i k = t

def Narrows (new old : Possible I T) : Prop :=
  ∀ i k t, new i k t → old i k t

variable (m : System I A) (r : Rules I T) (u : Possible I T)

def Safe (x : Plan I) : Prop :=
  Feasible m x ∧ ∀ i k, k < x i → ∀ t, u i k t → r.accepts i k t x

def Clears (x : Plan I) : Prop :=
  Safe m r u x ∧ ∀ y, Safe m r u y → Below y x

/-- Exact local projection for *unconditional* settlements. This does
not make the same replacement valid for a contingent settlement, which
might exploit correlations on the next observation. -/
theorem project_exact (worlds : Profile I T → Prop) (live : ∃ p, worlds p) (x : Plan I) :
    Safe m r (project worlds) x ↔ ∀ p, worlds p → Allowed m r p x := by
  constructor
  · rintro ⟨feas, auth⟩ p hp
    exact ⟨feas, fun i k active => auth i k active _ ⟨p, hp, rfl⟩⟩
  · intro h
    obtain ⟨p, hp⟩ := live
    refine ⟨(h p hp).1, ?_⟩
    rintro i k active _ ⟨q, hq, rfl⟩
    exact (h q hq).2 i k active

theorem survives {v : Possible I T} (sub : Narrows v u) {x : Plan I}
    (h : Safe m r u x) : Safe m r v x :=
  ⟨h.1, fun i k active t ht => h.2 i k active t (sub i k t ht)⟩

theorem peak_mono {v : Possible I T} (sub : Narrows v u) {x y : Plan I}
    (hx : Clears m r u x) (hy : Clears m r v y) : Below x y :=
  hy.2 _ (survives m r u sub hx.1)

theorem unique {x y : Plan I} (hx : Clears m r u x) (hy : Clears m r u y) : x = y := by
  funext i
  exact Nat.le_antisymm (hy.2 _ hx.1 i) (hx.2 _ hy.1 i)

theorem combine {x y : Plan I} (hx : Safe m r u x) (hy : Safe m r u y) :
    Safe m r u (fun i => max (x i) (y i)) := by
  refine ⟨PrefixNet.join m hx.1 hy.1, ?_⟩
  intro i k active t ht
  have : k < x i ∨ k < y i := by dsimp at active; omega
  rcases this with left | right
  · exact r.up _ _ _ _ _ (fun _ => Nat.le_max_left ..) (hx.2 i k left t ht)
  · exact r.up _ _ _ _ _ (fun _ => Nat.le_max_right ..) (hy.2 i k right t ht)

/-! Executable finite solver. The Boolean test can be replaced, provided
it is exact on a proposed upper bound. It asks only one stack position
at a time, with no enumeration of *joint* completions. -/

abbrev Gate (I : Type) := Plan I → I → Nat → Bool

def ExactGate (gate : Gate I) : Prop :=
  ∀ x i k, gate x i k = true ↔
    (∀ a, m.need i a (k+1) ≤ m.resources i a x) ∧
    ∀ t, u i k t → r.accepts i k t x

def finiteGate (assets : List A) (types : I → Nat → List T)
    (permit : I → Nat → T → Plan I → Bool) : Gate I :=
  fun x i k => (assets.all fun a => decide (m.need i a (k+1) ≤ m.resources i a x)) &&
    (types i k).all (fun t => permit i k t x)

theorem finite_exact (assets : List A) (allAssets : ∀ a, a ∈ assets)
    (types : I → Nat → List T) (cover : ∀ i k t, t ∈ types i k ↔ u i k t)
    (permit : I → Nat → T → Plan I → Bool)
    (ok : ∀ i k t x, permit i k t x = true ↔ r.accepts i k t x) :
    ExactGate m r u (finiteGate m assets types permit) := by
  intro x i k
  simp only [finiteGate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ok, cover]
  simp [allAssets]

def takeFront (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f 0 then takeFront (fun k => f (k+1)) n + 1 else 0

theorem front_spec (f : Nat → Bool) (n y : Nat) :
    y ≤ takeFront f n ↔ y ≤ n ∧ ∀ k, k < y → f k = true := by
  induction n generalizing f y with
  | zero =>
    cases y <;> simp [takeFront]
  | succ n ih =>
    cases y with
    | zero => simp
    | succ y =>
      cases head : f 0 with
      | false =>
        simp only [takeFront, head, Bool.false_eq_true, ↓reduceIte]
        constructor
        · omega
        · rintro ⟨_, all⟩
          exact False.elim (Bool.false_ne_true (head.symm.trans (all 0 (by omega))))
      | true =>
        simp only [takeFront, head, ↓reduceIte, Nat.succ_le_succ_iff, ih]
        constructor
        · rintro ⟨h, rest⟩
          refine ⟨h, fun k hk => ?_⟩
          cases k with
          | zero => exact head
          | succ k => exact rest k (by omega)
        · rintro ⟨h, all⟩
          exact ⟨h, fun k hk => all (k+1) (by omega)⟩

def round (g : Gate I) (x : Plan I) : Plan I :=
  fun i => takeFront (g x i) (x i)

def run (g : Gate I) (x : Plan I) : Nat → Plan I
  | 0 => x
  | n+1 => run g (round g x) n

def clear (roster : List I) (g : Gate I) : Plan I :=
  run g m.cap (roster.map m.cap).sum

theorem shrinking (g : Gate I) (x : Plan I) : Below (round g x) x :=
  fun i => ((front_spec (g x i) (x i) _).mp (Nat.le_refl _)).1

variable {g : Gate I}

theorem retains (hg : ExactGate m r u g) {x y : Plan I}
    (hy : Safe m r u y) (le : Below y x) : Below y (round g x) := by
  intro i
  refine (front_spec ..).mpr ⟨le i, ?_⟩
  intro k active
  apply (hg x i k).mpr
  refine ⟨fun a => ?_, fun t ht => r.up i k t _ _ le (hy.2 i k active t ht)⟩
  exact Nat.le_trans (m.prefixCost i a _ _ active)
    (Nat.le_trans (hy.1.2 i a) (m.positiveReceipts i a _ _ le))

theorem fixed (hg : ExactGate m r u g) {x : Plan I} (cap : Below x m.cap)
    (h : Below x (round g x)) : Safe m r u x := by
  have each (i : I) (k : Nat) (active : k < x i) :=
    (hg x i k).mp (((front_spec ..).mp (h i)).2 k active)
  refine ⟨⟨cap, ?_⟩, fun i k active => (each i k active).2⟩
  intro i a
  cases height : x i with
  | zero => simp [m.noCharge]
  | succ k => exact (each i k (by omega)).1 a

/-- Simultaneous suffix deletion reaches the greatest unconditionally
executable plan, in at most the sum of caps many rounds. No restriction
on rank, cycles, shared policy bits, or number of assets. -/
theorem solve (roster : List I) (all : ∀ i, i ∈ roster)
    (hg : ExactGate m r u g) : Clears m r u (clear m roster g) := by
  have sweep : ∀ n, ∀ x : Plan I, (roster.map x).sum ≤ n → Below x m.cap →
      (∀ y, Safe m r u y → Below y x) → Clears m r u (run g x n) := by
    intro n
    induction n with
    | zero =>
      intro x mass cap upper
      have stable : Below x (round g x) := by
        intro i
        apply Classical.byContradiction
        intro bad
        have := strict_mass roster x _ (shrinking g x) i (all i) (by omega)
        omega
      exact ⟨fixed m r u hg cap stable, upper⟩
    | succ n ih =>
      intro x mass cap upper
      let y := round g x
      have lower : Below y x := shrinking g x
      rw [run]
      by_cases same : Below x y
      · have eq : y = x := funext fun i => Nat.le_antisymm (lower i) (same i)
        have done : ∀ j, run g y j = x := by
          rw [eq]
          have ex : round g x = x := eq
          intro j
          induction j with
          | zero => rfl
          | succ _ prev => rw [run, ex]; exact prev
        rw [done]
        exact ⟨fixed m r u hg cap same, upper⟩
      · obtain ⟨i, bad⟩ := Classical.not_forall.mp same
        have sm := strict_mass roster x y lower i (all i) (by omega)
        exact ih y (by omega) (fun j => Nat.le_trans (lower j) (cap j))
          (fun z hz => retains m r u hg hz (upper z hz))
  exact sweep _ m.cap (Nat.le_refl _) (fun _ => Nat.le_refl _) (fun _ h => h.1.1)

/-! Residual positions. A holder can take q out of the book after the
prefix z is posted. Subsequent movements may only use what remains. -/

abbrev Funds (I A : Type) := I → A → Nat

def plus (x y : Plan I) : Plan I := fun i => x i + y i

def room (x : Plan I) : Funds I A := fun i a => m.resources i a x - m.need i a (x i)

def Fits (x : Plan I) (q : Funds I A) : Prop :=
  ∀ i a, m.need i a (x i) + q i a ≤ m.resources i a x

theorem room_iff (x : Plan I) (ok : Feasible m x) (q : Funds I A) :
    Fits m x q ↔ ∀ i a, q i a ≤ room m x i a := by
  unfold Fits room
  constructor <;> intro h i a <;> specialize h i a <;> have := ok.2 i a <;> omega

def residual (z : Plan I) (q : Funds I A) : System I A where
  cap i := m.cap i - z i
  need i a n := m.need i a (z i + n) - m.need i a (z i)
  resources i a y := m.resources i a (plus z y) - m.need i a (z i) - q i a
  noCharge := by intros; simp
  prefixCost i a _ _ h := Nat.sub_le_sub_right
    (m.prefixCost i a _ _ (Nat.add_le_add_left h _)) _
  positiveReceipts i a _ _ h := Nat.sub_le_sub_right (Nat.sub_le_sub_right
    (m.positiveReceipts i a _ _ (fun j => Nat.add_le_add_left (h j) (z j))) _) _

def remaining (z : Plan I) : Rules I T where
  accepts i k t y := r.accepts i (z i + k) t (plus z y)
  up i k t _ _ h := r.up i (z i + k) t _ _ (fun j => Nat.add_le_add_left (h j) (z j))

def shift (z : Plan I) : Possible I T :=
  fun i k => u i (z i + k)

/-- A residual plan reads only the permissions of still-live positions.
Prior permissions remain valid by upward closure. Immediate availability
of q prevents saturating subtraction from fabricating feasibility. -/
theorem residual_exact {z : Plan I} {q : Funds I A} (hz : Safe m r u z) (cash : Fits m z q)
    (y : Plan I) :
    Safe (residual m z q) (remaining r z) (shift u z) y ↔
      Safe m r u (plus z y) ∧ Fits m (plus z y) q := by
  have le : Below z (plus z y) := fun _ => Nat.le_add_right ..
  have ledger : Feasible (residual m z q) y ↔
      Feasible m (plus z y) ∧ Fits m (plus z y) q := by
    have exactCost (i : I) (a : A) :
        (residual m z q).need i a (y i) ≤ (residual m z q).resources i a y ↔
        m.need i a (plus z y i) + q i a ≤ m.resources i a (plus z y) := by
      have inc := m.prefixCost i a _ _ (le i)
      have paid := Nat.le_trans (cash i a) (m.positiveReceipts i a _ _ le)
      change m.need i a (plus z y i) - m.need i a (z i) ≤
        m.resources i a (plus z y) - m.need i a (z i) - q i a ↔ _
      omega
    constructor
    · rintro ⟨cap, solvent⟩
      have fits : Fits m (plus z y) q := fun i a => (exactCost i a).mp (solvent i a)
      refine ⟨⟨?_, fun i a => Nat.le_trans (Nat.le_add_right ..) (fits i a)⟩, fits⟩
      intro i
      have := hz.1.1 i
      specialize cap i
      simp only [residual] at cap
      simp only [plus]; omega
    · rintro ⟨⟨cap, _⟩, fit⟩
      refine ⟨?_, fun i a => (exactCost i a).mpr (fit i a)⟩
      intro i
      specialize cap i
      simp only [plus] at cap
      simp only [residual]; omega
  constructor
  · rintro ⟨feasible, auth⟩
    obtain ⟨fin, fit⟩ := ledger.mp feasible
    refine ⟨⟨fin, ?_⟩, fit⟩
    intro i k active t ht
    by_cases old : k < z i
    · exact r.up i k t _ _ le (hz.2 i k old t ht)
    · simp only [plus] at active
      have eq : z i + (k - z i) = k := by omega
      have typ : shift u z i (k-z i) t := by simpa [shift, eq] using ht
      simpa only [remaining, eq] using auth i (k-z i) (by omega) t typ
  · rintro ⟨⟨fin, auth⟩, fit⟩
    refine ⟨ledger.mpr ⟨fin, fit⟩, ?_⟩
    intro i k active t ht
    exact auth i (z i + k) (Nat.add_lt_add_left active (z i)) t ht

/-- No withdrawal and no obligations lost. A safe prefix can be posted
now without ruling out any upward-closed future goal. In particular,
both a known target and *all* currently attainable higher alternatives
survive, without having to choose one before posting. -/
theorem opportunity {z : Plan I} (hz : Safe m r u z)
    (goal : Plan I → Prop) (up : ∀ x y, Below x y → goal x → goal y) :
    (∃ x, Safe m r u x ∧ goal x) ↔
    ∃ y, Safe (residual m z (fun _ _ => 0)) (remaining r z) (shift u z) y ∧
      goal (plus z y) := by
  have eq := residual_exact m r u (q := fun _ _ => 0) hz hz.1.2
  constructor
  · rintro ⟨x, good, wins⟩
    let y : Plan I := fun i => x i - z i
    have join : Safe m r u (plus z y) := by
      have : plus z y = fun i => max (z i) (x i) := by
        funext i
        simp only [plus, y]; omega
      rw [this]
      exact combine m r u hz good
    exact ⟨y, (eq y).mpr ⟨join, join.1.2⟩, up x _ (fun i => by simp only [plus, y]; omega) wins⟩
  · rintro ⟨y, good, wins⟩
    exact ⟨_, ((eq y).mp good).1, wins⟩

/-- Executing and then withdrawing at two cuts gives the same remaining
ledger as a single atomic posting of their sum. The eligibility theorems
decide whether each intermediate cut is permitted. -/
theorem splice (z y : Plan I) (q s : Funds I A) :
    residual (residual m z q) y s =
      residual m (plus z y) (fun i a => q i a + s i a) := by
  have cap : (fun i => m.cap i - z i - y i) = (fun i => m.cap i - plus z y i) := by
    funext i
    simp [plus, Nat.sub_sub]
  have cost : (fun i a k =>
      m.need i a (z i + (y i + k)) - m.need i a (z i) -
        (m.need i a (z i + y i) - m.need i a (z i))) =
      fun i a k => m.need i a (plus z y i + k) - m.need i a (plus z y i) := by
    funext i a k
    have := m.prefixCost i a (z i) (z i + y i) (by omega)
    simp only [plus, Nat.add_assoc]
    omega
  have avail : (fun i a x =>
      m.resources i a (plus z (plus y x)) - m.need i a (z i) - q i a -
        (m.need i a (z i + y i) - m.need i a (z i)) - s i a) =
      fun i a x => m.resources i a (plus (plus z y) x) - m.need i a (plus z y i) -
        (q i a + s i a) := by
    funext i a x
    have := m.prefixCost i a (z i) (z i + y i) (by omega)
    have eq : plus z (plus y x) = plus (plus z y) x := by funext; simp [plus, Nat.add_assoc]
    rw [eq]
    simp only [plus]
    omega
  simp only [residual, cap, cost, avail]

/-- The old balance includes precisely what has already been withdrawn
in addition to each unencumbered residual balance. -/
theorem balance {z : Plan I} {q : Funds I A} {y : Plan I}
    (fin : Fits m (plus z y) q) (i : I) (a : A) :
    room (residual m z q) y i a + q i a = room m (plus z y) i a := by
  have inc := m.prefixCost i a (z i) (plus z y i) (Nat.le_add_right ..)
  have := fin i a
  unfold room
  change m.resources i a (plus z y) - m.need i a (z i) - q i a -
    (m.need i a (plus z y i) - m.need i a (z i)) + q i a = _
  omega

def reaches (z : Plan I) (q : Funds I A) (x : Plan I) :=
  ∃ y, Clears (residual m z q) (remaining r z) (shift u z) y ∧ plus z y = x

/-- Exact test for preserving a specific clearing outcome. Immediate
availability must be checked on the actual cut, even if future receipts
would cover the withdrawal later. -/
theorem realizes_iff {z x : Plan I} {q : Funds I A}
    (hz : Safe m r u z) (cash : Fits m z q) (hx : Clears m r u x) :
    reaches m r u z q x ↔ Fits m x q := by
  constructor
  · rintro ⟨y, done, rfl⟩
    exact ((residual_exact m r u hz cash y).mp done.1).2
  · intro covered
    have le := hx.2 z hz
    let d : Plan I := fun i => x i - z i
    have h : plus z d = x := funext fun i => Nat.add_sub_of_le (le i)
    refine ⟨d, ⟨(residual_exact m r u hz cash d).mpr (by rw [h]; exact ⟨hx.1, covered⟩), ?_⟩, h⟩
    intro y hy i
    have limit := hx.2 _ ((residual_exact m r u hz cash y).mp hy).1 i
    simp only [plus] at limit
    simp only [d]; omega

/-- One-shot and staged maximal clearings coincide after disclosure, even
if the prior cut was an arbitrary safe prefix. No reapproval of the old
actions, no construction of a new permission profile. -/
theorem restart {z x y : Plan I} {q : Funds I A} {v : Possible I T}
    (hz : Safe m r u z) (sub : Narrows v u)
    (cash : Fits m z q) (hx : Clears m r v x) (future : Fits m x q)
    (next : Clears (residual m z q) (remaining r z) (shift v z) y) :
    plus z y = x ∧ ∀ i a, room (residual m z q) y i a + q i a = room m x i a := by
  obtain ⟨d, hd, finish⟩ :=
    (realizes_iff m r v (survives m r u sub hz) cash hx).mpr future
  have same := unique _ _ _ next hd
  subst d
  subst x
  exact ⟨rfl, balance m future⟩

/-! A service may owe a clearing at each information state, not just after
full disclosure. A branch required at an intermediate deadline therefore
belongs in the family even if every eventual outcome looks solvent. -/

structure Target (I T : Type) where
  types : Possible I T
  plan : Plan I

def preserves (z : Plan I) (future : List (Target I T)) (q : Funds I A) :=
  Fits m z q ∧ ∀ s ∈ future, reaches m r s.types z q s.plan

def limit (z : Plan I) (future : List (Target I T)) : Funds I A :=
  fun i a => future.foldr (fun s n => min (room m s.plan i a) n) (room m z i a)

theorem limit_spec (z : Plan I) (future : List (Target I T)) (i : I) (a : A) (n : Nat) :
    n ≤ limit m z future i a ↔
      n ≤ room m z i a ∧ ∀ s ∈ future, n ≤ room m s.plan i a := by
  unfold limit
  induction future with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldr_cons, Nat.le_min, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

/-- The pointwise limit is the *greatest jointly withdrawable vector*.
No independence between targets or market actors is assumed. Receipts
and priorities must be unaffected by the distribution of the released
assets elsewhere. -/
theorem withdrawal (z : Plan I) (future : List (Target I T)) (hz : Safe m r u z)
    (complete : ∀ s ∈ future, Narrows s.types u ∧ Clears m r s.types s.plan)
    (q : Funds I A) :
    preserves m r z future q ↔ ∀ i a, q i a ≤ limit m z future i a := by
  constructor
  · rintro ⟨cash, outcomes⟩ i a
    refine (limit_spec ..).mpr ⟨(room_iff m z hz.1 q).mp cash i a, ?_⟩
    intro s h
    obtain ⟨sub, top⟩ := complete s h
    exact (room_iff m _ top.1.1 q).mp
      ((realizes_iff m r _ (survives m r _ sub hz) cash top).mp (outcomes s h)) i a
  · intro bounds
    have each := fun i a => (limit_spec ..).mp (bounds i a)
    have cash := (room_iff m z hz.1 q).mpr (fun i a => (each i a).1)
    refine ⟨cash, ?_⟩
    intro s h
    obtain ⟨sub, top⟩ := complete s h
    exact (realizes_iff m r _ (survives m r _ sub hz) cash top).mpr
      ((room_iff m _ top.1.1 q).mpr (fun i a => (each i a).2 s h))

/-! The gate language of the prefix-market replay is closed under universal
choice. For a conjunction of dependencies, concatenate the lists. A
single impossible alternative blocks the payment. Duplicated indices
are harmless. A packed implementation can OR the masks instead. -/
namespace Stack
open PermissionCircuit
abbrev Clause (I : Type) := Option (List I)

def intersect : List (Clause I) → Clause I
  | [] => some []
  | none :: _ => none
  | some deps :: tail => (intersect tail).map (deps ++ ·)

def merge (choices : I → List (Clause I)) : Gates I :=
  fun i => intersect (choices i)

def eval (x : State I) (c : Clause I) : Bool :=
  match c with
  | none => false
  | some deps => deps.all x

theorem test_all (x : State I) (cs : List (Clause I)) :
    eval x (intersect cs) = true ↔ ∀ c ∈ cs, eval x c = true := by
  induction cs with
  | nil => simp [intersect, eval]
  | cons c cs ih =>
    rw [List.forall_mem_cons, ← ih]
    cases c with
    | none => simp [intersect, eval]
    | some deps =>
      cases h : intersect cs <;> simp [intersect, h, eval]

variable (choices : I → List (Clause I)) (worlds : Gates I → Prop)
  (images : ∀ i c, c ∈ choices i ↔ ∃ p, worlds p ∧ p i = c)
include images

theorem intersection (x : State I) :
    closed (merge choices) x ↔ ∀ p, worlds p → closed p x := by
  constructor
  · intro safe p hp i hi
    exact (test_all x (choices i)).mp (safe i hi) (p i)
      ((images ..).mpr ⟨p, hp, rfl⟩)
  · intro safe i hi
    apply (test_all x (choices i)).mpr
    intro c hc
    obtain ⟨p,hp,rfl⟩ := (images ..).mp hc
    exact safe p hp i hi

/-- Apply the original permission circuit once with the locally intersected
gates. It settles everything compatible with all profiles at once. -/
theorem greatest (roster : List I) (all : ∀ i, i ∈ roster) :
    let p := PermissionCircuit.run (merge choices) roster.length
    (∀ w, worlds w → closed w p) ∧
    ∀ x, (∀ w, worlds w → closed w x) → ∀ i, x i = true → p i = true := by
  obtain ⟨ok, upper⟩ := PermissionCircuit.greatest roster all (merge choices)
  exact ⟨(intersection choices worlds images _).mp ok, fun x h =>
    upper x ((intersection choices worlds images x).mpr h)⟩
end Stack

/-! Three parties and one unit per payment. A pays B when trade occurs.
In one completion B pays A simultaneously. In the other C pays A. Prior
to figuring out who will pay back, the common clearing is A → B alone.
A holds one unit both before the meeting and at every fully disclosed
outcome. A cannot take it out now if the intermediate clearing is due. -/
namespace Refinance

inductive Party where | a | b | c
  deriving Repr, DecidableEq
open Party

inductive World where | idle | returnB | supplyC
  deriving Repr, DecidableEq
open World

def table : System Party Unit where
  cap _ := 1
  need _ _ k := k
  resources i _ x := match i with
    | a => 1 + x b + x c
    | b => x a
    | c => 1
  noCharge _ _ := rfl
  prefixCost _ _ _ _ h := h
  positiveReceipts i _ x y h := by
    have ha := h a
    have hb := h b
    have hc := h c
    cases i <;> simp <;> omega

theorem conservation (x : Plan Party) (ok : Feasible table x) :
    room table x a () + room table x b () + room table x c () = 2 := by
  have ha := ok.2 a ()
  have hb := ok.2 b ()
  have hc := ok.2 c ()
  simp [room, table] at *
  omega

def approval : Rules Party Bool where
  accepts _ _ t _ := t = true
  up _ _ _ _ _ _ h := h

def choice (w : World) : Party → Bool
  | a => decide (w ≠ idle)
  | b => decide (w = returnB)
  | c => decide (w = supplyC)

def types (ws : List World) (i : Party) (_ : Nat) : List Bool :=
  ws.map (fun w => choice w i)

def atStage (ws : List World) : Target Party Bool where
  types i k t := t ∈ types ws i k
  plan := clear table [a,b,c] (finiteGate table [()] (types ws) (fun _ _ t _ => t))

theorem solved (ws : List World) :
    Clears table approval (atStage ws).types (atStage ws).plan := by
  exact solve table approval _ [a,b,c] (by intro i; cases i <;> simp)
    (finite_exact table approval _ [()] (by simp) (types ws)
      (fun _ _ _ => Iff.rfl) (fun _ _ t _ => t) (by intros; rfl))

def before := atStage [idle, returnB, supplyC]
def committed := atStage [returnB, supplyC]
def leaves := [atStage [idle], atStage [returnB], atStage [supplyC]]
def payNow : Funds Party Unit := fun i _ => if i = a then 1 else 0

theorem all_refine (ws : List World) :
    Narrows (atStage ws).types before.types ∧
      Clears table approval (atStage ws).types (atStage ws).plan := by
  refine ⟨?_, solved _⟩
  intro i k t h
  change t ∈ types ws i k at h
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
  apply List.mem_map.mpr
  exact ⟨w, by cases w <;> simp, rfl⟩

theorem by_leaves :
    preserves table approval before.plan leaves payNow := by
  apply (withdrawal table approval before.types _ _ (solved _).1 _ _).mpr
  · intro i u
    cases i <;> cases u <;> decide
  · intro s hs
    simp [leaves] at hs
    rcases hs with rfl | rfl | rfl <;> apply all_refine

theorem with_intermediate :
    ¬ preserves table approval before.plan (committed :: leaves) payNow := by
  intro h
  have common := h.2 committed (by simp)
  have hz := survives table approval before.types (all_refine [returnB, supplyC]).1
    (solved [idle,returnB,supplyC]).1
  have bad : ¬ (table.need a () (committed.plan a) + payNow a () ≤
      table.resources a () committed.plan) := by decide
  exact bad (((realizes_iff table approval _ hz h.1 (solved _)).mp common) a ())

end Refinance

/-!
## A sparse set of blocking profiles

Product support was needed in CommonPlan.worst to combine all refusal
witnesses into one *possible* profile. Without that assumption, an exact
description of today's robust clearing still needs at most one possible
profile per omitted action. Insolvency cuts add none. Keeping just these
profiles is valid for certifying today's maximum. They cannot replace
the actual population once new information arrives.
-/
namespace Blocking

abbrev Support (I T : Type) := Profile I T → Prop

def Includes (worlds : Support I T) (ps : List (Profile I T)) :=
  ∀ p ∈ ps, worlds p

private theorem obstruction (worlds : Support I T) (x : Plan I) (cap : Below x m.cap)
    (bad : ¬ Safe m r (project worlds) x) :
    ∃ i k, ∃ ps : List (Profile I T), k < x i ∧ ps.length ≤ 1 ∧ Includes worlds ps ∧
    ∀ v : Support I T, Includes v ps → ∀ y, Safe m r (project v) y → Below y x → y i ≤ k := by
  by_cases good : Feasible m x
  · have missing : ¬ ∀ i k, k < x i → ∀ t, project worlds i k t → r.accepts i k t x :=
      fun h => bad ⟨good,h⟩
    obtain ⟨i, hi⟩ := Classical.not_forall.mp missing
    obtain ⟨k, hk⟩ := Classical.not_forall.mp hi
    have present : k < x i :=
      Classical.byContradiction (fun h => hk (fun lt => False.elim (h lt)))
    have miss : ¬ ∀ t, project worlds i k t → r.accepts i k t x :=
      fun h => hk (fun _ => h)
    obtain ⟨t, ht⟩ := Classical.not_forall.mp miss
    have witness : project worlds i k t :=
      Classical.byContradiction (fun h => ht (fun hold => False.elim (h hold)))
    obtain ⟨p,hp,rfl⟩ := witness
    refine ⟨i,k,[p],present,by simp,by simp [Includes, hp],?_⟩
    intro v inc y ok le
    apply Nat.le_of_not_gt
    intro active
    have typ : project v i k (p i k) := ⟨p,inc p (by simp),rfl⟩
    exact ht (fun _ => r.up i k _ y x le (ok.2 i k active _ typ))
  · have deficit : ¬ ∀ i a, m.need i a (x i) ≤ m.resources i a x :=
      fun valid => good ⟨cap,valid⟩
    obtain ⟨i, fail⟩ := Classical.not_forall.mp deficit
    obtain ⟨a, insolvent⟩ := Classical.not_forall.mp fail
    refine ⟨i,x i - 1,[],?_,by simp,by simp [Includes],?_⟩
    · have : 0 < x i := by
        cases e : x i with
        | zero => simp [e,m.noCharge] at insolvent
        | succ => omega
      omega
    · intro v _ y ok le
      have xmore := Nat.le_trans (ok.1.2 i a) (m.positiveReceipts i a _ _ le)
      have strict : ¬ x i ≤ y i :=
        fun h => insolvent (Nat.le_trans (m.prefixCost i a _ _ h) xmore)
      omega

/-- Every information set between the blocking profiles and the full
support clears identically. The bound counts profiles, not their size or
the work of finding one rejecting profile. 'core' can be empty when the
pure funding constraints suffice to certify maximality. -/
theorem sparse (roster : List I) (all : ∀ i, i ∈ roster)
    (worlds : Support I T) {x : Plan I} (best : Clears m r (project worlds) x) :
    ∃ core : List (Profile I T), Includes worlds core ∧
      core.length + (roster.map x).sum ≤ (roster.map m.cap).sum ∧
      ∀ v : Support I T, Includes v core → (∀ p, v p → worlds p) →
        Clears m r (project v) x := by
  classical
  have descend : ∀ n, ∀ y, (roster.map y).sum ≤ n → Below y m.cap → Below x y →
      ∃ ps : List (Profile I T), Includes worlds ps ∧
        ps.length + (roster.map x).sum ≤ (roster.map y).sum ∧
        ∀ v : Support I T, Includes v ps →
          ∀ z, Safe m r (project v) z → Below z y → Below z x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y mass cap lo
      by_cases clear : Safe m r (project worlds) y
      · have eq : y = x := funext fun i => Nat.le_antisymm (best.2 y clear i) (lo i)
        subst y
        exact ⟨[],by simp [Includes],by simp,fun _ _ _ _ h => h⟩
      obtain ⟨i,k,ps,lt,one,inside,cut⟩ := obstruction m r worlds y cap clear
      let short : Plan I := fun j => if j = i then k else y j
      have le : Below short y := by
        intro j; by_cases e : j = i
        · subst j; simpa [short] using Nat.le_of_lt lt
        · simp [short,e]
      have trim (v : Support I T) (inc : Includes v ps) (z : Plan I)
          (ok : Safe m r (project v) z) (h : Below z y) : Below z short := by
        intro j
        by_cases e : j = i
        · subst j; simpa [short] using cut v inc z ok h
        · simpa [short,e] using h j
      have decr := strict_mass roster y short le i (all i) (by simpa [short] using lt)
      obtain ⟨tail,sub,small,bound⟩ := ih (roster.map short).sum (by omega)
        short (Nat.le_refl _) (fun j => Nat.le_trans (le j) (cap j))
        (trim worlds inside x best.1 lo)
      refine ⟨ps ++ tail,?_,by rw [List.length_append]; omega,?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact inside p h
        · exact sub p h
      · intro v inc z ok h
        have ip : Includes v ps := fun p hp => inc p (List.mem_append_left _ hp)
        have it : Includes v tail := fun p hp => inc p (List.mem_append_right _ hp)
        exact bound v it z ok (trim v ip z ok h)
  obtain ⟨ps,inside,small,upper⟩ := descend _ m.cap (Nat.le_refl _) (fun _ => Nat.le_refl _)
    best.1.1.1
  refine ⟨ps,inside,small,?_⟩
  intro v inc sub
  have narrower : Narrows (project v) (project worlds) := by
    rintro i k t ⟨p,hp,e⟩
    exact ⟨p,sub p hp,e⟩
  exact ⟨survives m r _ narrower best.1, fun y h => upper v inc y h h.1.1⟩


/-- If every intermediate disclosure is admissible, one only has to
test liquidity on small surviving sets of profiles. With no eliminations,
retain any single profile to represent the nonempty information set. -/
theorem bounded_exposure (roster : List I) (all : ∀ i, i ∈ roster)
    (worlds : Support I T) (q : Funds I A) :
    (∀ v : Support I T, (∀ p, v p → worlds p) → (∃ p, v p) →
      ∀ x, Clears m r (project v) x → Fits m x q) ↔
    (∀ ps : List (Profile I T), Includes worlds ps → ps ≠ [] →
      ps.length ≤ max 1 (roster.map m.cap).sum →
      ∀ x, Clears m r (project (fun p => p ∈ ps)) x → Fits m x q) := by
  constructor
  · intro h ps inc live _ x hx
    apply h _ inc _ x hx
    cases ps with
    | nil => contradiction
    | cons a as => exact ⟨a,by simp⟩
  · intro h v sub live x hx
    obtain ⟨ps,inc,len,stable⟩ := sparse m r roster all v hx
    by_cases empty : ps = []
    · subst ps
      obtain ⟨p,present⟩ := live
      refine h [p] (by simp [Includes, sub p present]) (by simp)
        (by simp only [List.length_cons, List.length_nil]; omega) x ?_
      exact stable _ (by simp [Includes]) (by simpa using present)
    · exact h ps (fun p hp => sub p (inc p hp)) empty (by omega)
        x (stable _ (fun _ hp => hp) inc)

namespace Tight
/- n prefunded actions, each vetoed by one private world, every other
   action approved in that world. No dependencies, no resource deficit. -/
def book (n : Nat) : System (Fin n) Unit where
  cap _ := 1
  need _ _ k := k
  resources _ _ _ := 1
  noCharge _ _ := rfl
  prefixCost _ _ _ _ h := h
  positiveReceipts _ _ _ _ _ := Nat.le_refl _

def rule (n : Nat) : Rules (Fin n) Bool where
  accepts _ _ t _ := t = true
  up _ _ _ _ _ _ h := h

def veto {n : Nat} (i : Fin n) : Profile (Fin n) Bool :=
  fun j _ => decide (i ≠ j)

def worlds (n : Nat) : Support (Fin n) Bool :=
  fun p => ∃ i, p = veto i

theorem blocked (n : Nat) :
    Clears (book n) (rule n) (project (worlds n)) (fun _ => 0) := by
  refine ⟨⟨PrefixNet.empty _, by simp⟩,?_⟩
  intro y h i
  apply Nat.le_of_not_gt
  intro this
  have denied : project (worlds n) i 0 false := ⟨veto i,⟨i,rfl⟩,by simp [veto]⟩
  have : false = true := h.2 i 0 this false denied
  contradiction

theorem tight (n : Nat) (ps : List (Profile (Fin n) Bool)) (inc : Includes (worlds n) ps)
    (same : Clears (book n) (rule n) (project (fun p => p ∈ ps)) (fun _ => 0)) :
    n ≤ ps.length := by
  classical
  have each (i : Fin n) : veto i ∈ ps := by
    apply Classical.byContradiction
    intro missing
    let x : Plan (Fin n) := fun j => if j = i then 1 else 0
    have ok : Safe (book n) (rule n) (project (fun p => p ∈ ps)) x := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro j; simp [book,x]; split <;> decide
      · intro j a; simp [book,x]; split <;> decide
      · rintro j k active t ⟨p,hp,rfl⟩
        have ji : j = i := by
          by_cases h : j = i
          · exact h
          · simp [x,h] at active
        subst j
        obtain ⟨w,rfl⟩ := inc p hp
        have ne : w ≠ i := by intro eq; subst w; contradiction
        simpa [veto, rule] using ne
    have := same.2 x ok i
    simp [x] at this
  have inj : Function.Injective (veto (n := n)) := by
    intro i j eq
    have h := congrFun (congrFun eq i) 0
    by_cases e : i = j
    · exact e
    · simp [veto,Ne.symm e] at h
  have distinct : ((List.finRange n).map veto).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun h eq => h (inj eq))
  have cover : ((List.finRange n).map veto) ⊆ ps := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact each i
  simpa using distinct.length_le_of_subset cover

end Tight
end Blocking
end Coordination.Clearing
