import Dsig.Piop.Ir

/-! # `Dsig.DarkCoord.DarkMechanismAndOpt` — Anchored Capability Ports, Succinct Dual-Face Clearing, and Convex vs. Nonconvex Dispatch

Constructive mechanism and
optimization verification layer built on `Dsig.Piop.Ir`:

1. **`WideAnchor`-Bound Guarded-Hole Capability Ports**:
   - `GuardedHole` and `GuardedHolePort` bind frozen capability shapes and salted payload openings
     to full-width `WideAnchor` commitments (`shapeAnchor`, `valueCommit`) and declared public
     leakage manifests (`LeakView`), with executable verifiers `checkFillPort` and `checkConsumePort`.
   - Layer-1 collision-free-trace theorems (`port_join_ideal`, `composePort_ideal`,
     `consume_confined_once_ideal`) prove unconditional agreement and replay rejection under an
     explicit observed-transcript no-collision hypothesis (`¬ HasHashCollision`), while Layer-2
     computable `Type`-valued extractors (`extractPortJoin`, `extractComposePort`,
     `classifyConsumeReplay`) return explicit `ConcreteCollision` pairs in `Type` rather than
     classical `Prop`-disjuncts.
2. **Wash-Invariant Scoring, Solvency Peak Bounds, and Carathéodory No-Dutch-Book Hulls**:
   - `scoreV2Q_wash_invariant` (`falsifier_scoreV1_wash_inflates`), `P_SOLV_01`, and `hull_no_dutch_book`.
3. **Succinct $O(m \cdot (N + m))$ Nested Dual-Face `lexMin` Clearing (`LexMinFaceCert`)**:
   - Certifies both joint KKT optimality (`certified_joint`) and lexicographic minimality over flat
     optimal dual faces (`certified_lexMin`) via $m$ directional primal-perturbation / dual-face
     witnesses (`LexMinFaceStep`) checked in $O(m \cdot (N + m))$ arithmetic operations—eliminating
     exponential `(scale + 1)^outcomes` price-grid enumeration.
   - Includes $O(1)$-query monotone crossing `checkMonotoneCrossingLex` and V3 residual-trust
     counterexample `falsifier_ownerReceiptsOnly_admits_forged_clearing`.
4. **Convex $O(T)$ KKT Price-Directed Dispatch vs. Clear-Mode Nonconvex Unit Commitment**:
   - **Convex / Zero-Duality-Gap Dispatch (`ConvexPlant`, `checkConvexDispatchKkt`)**: Each provider
     supplies an $O(T)$ integer subgradient + ramp-multiplier KKT certificate (`ConvexPlantKktCert`),
     certifying global optimality with zero Lagrangian duality gap (`primal = dual`, zero grid enumeration).
   - **Nonconvex Unit Commitment (`Plant` with `minimum`, Clear-mode only)**: Keeps exhaustive /
     Bellman-DP Clear-mode verification (`bellman_implies_localBound`) and proves
     `falsifier theorem falsifier_nonconvex_min_output_duality_gap` universally over **all** linear prices `λ : Int`:
     nonconvex `min_output` induces a strictly positive Lagrangian duality gap (`primal - dual ≥ 2 > 0`)
     that no linear price schedule can close.
-/
namespace Dsig.DarkCoord

open Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. `WideAnchor`-Bound Guarded-Hole Capability Ports & `Type`-Valued Collision Extraction -/

structure GuardedHole where
  authority : Nat
  preRoot : WideAnchor
  footprint : List Nat
  guardAnchor : WideAnchor
  effectAnchor : WideAnchor
  deadline : Nat
  nullifier : Nat
  codec : Nat
  continuation : WideAnchor
  deriving DecidableEq, Repr

structure LeakView where
  slotCount : Nat
  portType : Nat
  publicResult : List Nat
  deriving DecidableEq, Repr

/-- Capability port anchored by full-width `WideAnchor` commitments (`shapeAnchor`, `valueCommit`)
    and a frozen public leakage manifest `leak : LeakView`. -/
structure GuardedHolePort where
  shapeAnchor : WideAnchor
  leak : LeakView
  valueCommit : WideAnchor
  deriving DecidableEq, Repr

abbrev PortCommitInput (Y : Type) := GuardedHole × LeakView × Nat × Y

def OpensPort {Y : Type}
    (freeze : GuardedHole → WideAnchor)
    (commit : PortCommitInput Y → WideAnchor)
    (port : GuardedHolePort)
    (h : GuardedHole) (v : LeakView) (salt : Nat) (y : Y) : Prop :=
  freeze h = port.shapeAnchor ∧
  v = port.leak ∧
  commit (h, v, salt, y) = port.valueCommit

/-- `Type`-valued port-join outcome: either exact `(h, v, y)` agreement (allowing distinct salts)
    or an explicit `ConcreteCollision` on `freeze` or `commit` in `Type`. -/
inductive PortJoinOutcome {Y : Type}
    (freeze : GuardedHole → WideAnchor)
    (commit : PortCommitInput Y → WideAnchor)
    (h h' : GuardedHole) (v v' : LeakView) (y z : Y) : Type where
  | matched (hh : h = h') (hv : v = v') (hy : y = z)
  | freezeCollision (col : ConcreteCollision freeze)
  | commitCollision (col : ConcreteCollision commit)

/-- **Computable `Type`-Valued Port-Join Extractor (`extractPortJoin`)**:
    Deterministically classifies two openings of `port` into either exact `(h, v, y)` agreement or
    an explicit `ConcreteCollision` pair in `Type`. -/
def extractPortJoin {Y : Type} [DecidableEq Y]
    {freeze : GuardedHole → WideAnchor}
    {commit : PortCommitInput Y → WideAnchor}
    {port : GuardedHolePort}
    {h h' : GuardedHole} {v v' : LeakView} {s t : Nat} {y z : Y}
    (l : OpensPort freeze commit port h v s y)
    (r : OpensPort freeze commit port h' v' t z) :
    PortJoinOutcome freeze commit h h' v v' y z :=
  if hh : h = h' then
    if hy : y = z then
      .matched hh (l.2.1.trans r.2.1.symm) hy
    else
      .commitCollision ⟨(h, v, s, y), (h', v', t, z),
        fun hEq => hy (congrArg (fun p => p.2.2.2) hEq),
        l.2.2.trans r.2.2.symm⟩
  else
    .freezeCollision ⟨h, h', hh, l.1.trans r.1.symm⟩

/-- Explicit hash-collision event on a finite observed transcript `trace : List α`:
two distinct observed inputs in `trace` collide under `H`. Replaces provably-`False` global
injectivity hypotheses for compressing commitment maps `→ WideAnchor`. -/
def HasHashCollision {α β : Type} (H : α → β) (trace : List α) : Prop :=
  ∃ a ∈ trace, ∃ b ∈ trace, a ≠ b ∧ H a = H b

/-- **Layer-1 No-Collision Port Join (`port_join_ideal`)**:
    Whenever neither `freeze` nor `commit` exhibits a collision on the observed opening pair
    `[h, h']` / `[(h, v, s, y), (h', v', t, z)]`, two openings of `port` agree identically on
    `(h, v, y)` with zero collision disjunct. -/
theorem port_join_ideal {Y : Type} [DecidableEq Y]
    {freeze : GuardedHole → WideAnchor}
    {commit : PortCommitInput Y → WideAnchor}
    {port : GuardedHolePort}
    {h h' : GuardedHole} {v v' : LeakView} {s t : Nat} {y z : Y}
    (hNoFreezeColl : ¬ HasHashCollision freeze [h, h'])
    (hNoCommitColl : ¬ HasHashCollision commit [(h, v, s, y), (h', v', t, z)])
    (l : OpensPort freeze commit port h v s y)
    (r : OpensPort freeze commit port h' v' t z) :
    h = h' ∧ v = v' ∧ y = z := by
  by_cases hh : h = h'
  · by_cases hy : y = z
    · exact ⟨hh, l.2.1.trans r.2.1.symm, hy⟩
    · exfalso
      apply hNoCommitColl
      refine ⟨(h, v, s, y), List.mem_cons_self, (h', v', t, z),
        List.mem_cons_of_mem _ List.mem_cons_self, ?_, l.2.2.trans r.2.2.symm⟩
      intro hEq
      exact hy (congrArg (fun p => p.2.2.2) hEq)
  · exfalso
    apply hNoFreezeColl
    exact ⟨h, List.mem_cons_self, h', List.mem_cons_of_mem _ List.mem_cons_self,
      hh, l.1.trans r.1.symm⟩

/-- `Type`-valued two-leg port composition outcome. -/
inductive ComposePortOutcome {Y : Type}
    (freeze : GuardedHole → WideAnchor)
    (commit : PortCommitInput Y → WideAnchor)
    (expectedShapeAnchor : WideAnchor)
    (F G : GuardedHole → Y → Prop)
    (h h' : GuardedHole) (y z : Y) : Type where
  | joined
      (hAnc : freeze h = expectedShapeAnchor)
      (hh : h = h')
      (hy : y = z)
      (hFG : PLift (F h y ∧ G h y))
  | freezeCollision (col : ConcreteCollision freeze)
  | commitCollision (col : ConcreteCollision commit)

/-- **Computable `Type`-Valued Two-Leg Port Composition (`extractComposePort`)**. -/
def extractComposePort {Y : Type} [DecidableEq Y]
    {freeze : GuardedHole → WideAnchor}
    {commit : PortCommitInput Y → WideAnchor}
    (expectedShapeAnchor : WideAnchor)
    (port : GuardedHolePort)
    (hAnchor : port.shapeAnchor = expectedShapeAnchor)
    (F G : GuardedHole → Y → Prop)
    {h h' : GuardedHole} {v v' : LeakView} {s t : Nat} {y z : Y}
    (left : OpensPort freeze commit port h v s y)
    (right : OpensPort freeze commit port h' v' t z)
    (fl : F h y) (gr : G h' z) :
    ComposePortOutcome freeze commit expectedShapeAnchor F G h h' y z :=
  match extractPortJoin left right with
  | .matched hh _ hy =>
    .joined (left.1.trans hAnchor) hh hy ⟨⟨fl, hh ▸ hy ▸ gr⟩⟩
  | .freezeCollision col => .freezeCollision col
  | .commitCollision col => .commitCollision col

/-- **Layer-1 No-Collision Two-Leg Port Composition (`composePort_ideal`)**. -/
theorem composePort_ideal {Y : Type} [DecidableEq Y]
    {freeze : GuardedHole → WideAnchor}
    {commit : PortCommitInput Y → WideAnchor}
    (expectedShapeAnchor : WideAnchor)
    (port : GuardedHolePort)
    (hAnchor : port.shapeAnchor = expectedShapeAnchor)
    (F G : GuardedHole → Y → Prop)
    {h h' : GuardedHole} {v v' : LeakView} {s t : Nat} {y z : Y}
    (hNoFreezeColl : ¬ HasHashCollision freeze [h, h'])
    (hNoCommitColl : ¬ HasHashCollision commit [(h, v, s, y), (h', v', t, z)])
    (left : OpensPort freeze commit port h v s y)
    (right : OpensPort freeze commit port h' v' t z)
    (fl : F h y) (gr : G h' z) :
    freeze h = expectedShapeAnchor ∧ h = h' ∧ y = z ∧ F h y ∧ G h y := by
  obtain ⟨rfl, _, rfl⟩ := port_join_ideal hNoFreezeColl hNoCommitColl left right
  exact ⟨left.1.trans hAnchor, rfl, rfl, fl, gr⟩

/-- Executable late-fill checker enforcing shape-anchor binding, declared `LeakView` projection,
    authority, deadline, one-shot nullifier freshness, and guard predicate. -/
def checkFillPort {Y : Type}
    (freeze : GuardedHole → WideAnchor)
    (commit : PortCommitInput Y → WideAnchor)
    (project : Y → LeakView)
    (guard : WideAnchor → Y → Bool)
    (port : GuardedHolePort)
    (h : GuardedHole) (used : List Nat) (sender now salt : Nat) (y : Y) : Bool :=
  (freeze h == port.shapeAnchor) &&
  (project y == port.leak) &&
  (commit (h, project y, salt, y) == port.valueCommit) &&
  decide (sender = h.authority) &&
  decide (now ≤ h.deadline) &&
  decide (h.nullifier ∉ used) &&
  guard h.guardAnchor y

def fillPort {Y : Type}
    (freeze : GuardedHole → WideAnchor)
    (commit : PortCommitInput Y → WideAnchor)
    (project : Y → LeakView)
    (port : GuardedHolePort)
    (h : GuardedHole) (used : List Nat) (sender now salt : Nat) (y : Y)
    (guard : WideAnchor → Y → Bool) : Prop :=
  checkFillPort freeze commit project guard port h used sender now salt y = true

theorem consumed_port_rejects {Y : Type}
    (freeze : GuardedHole → WideAnchor)
    (commit : PortCommitInput Y → WideAnchor)
    (project : Y → LeakView)
    (port : GuardedHolePort) (h : GuardedHole)
    (used : List Nat) (sender now salt : Nat) (y : Y)
    (guard : WideAnchor → Y → Bool) :
    ¬ fillPort freeze commit project port h (h.nullifier :: used) sender now salt y guard := by
  unfold fillPort checkFillPort
  simp

/-- Versioned capability interpreter fixed by the verifier; fill witnesses cannot substitute new
    interpreters, widen write footprints, or exceed the declared `LeakView` manifest. -/
structure PortInterpreter (Y : Type) where
  freeze : GuardedHole → WideAnchor
  commit : PortCommitInput Y → WideAnchor
  project : Y → LeakView
  codec : Nat → Y → Bool
  guard : WideAnchor → Y → Bool
  effect : WideAnchor → Y → List (Nat × Nat)

def checkConsumePort {Y : Type} (vm : PortInterpreter Y)
    (expectedShapeAnchor : WideAnchor) (expectedPreRoot : WideAnchor)
    (port : GuardedHolePort) (h : GuardedHole)
    (sender now salt : Nat) (value : Y)
    (before after : List Nat) (writes : List (Nat × Nat)) : Bool :=
  (port.shapeAnchor == expectedShapeAnchor) &&
  (h.preRoot == expectedPreRoot) &&
  vm.codec h.codec value &&
  checkFillPort vm.freeze vm.commit vm.project vm.guard port h before sender now salt value &&
  decide (writes = vm.effect h.effectAnchor value) &&
  writes.all (fun w => decide (w.1 ∈ h.footprint)) &&
  decide (after = h.nullifier :: before)

theorem consume_footprint_confined {Y : Type} {vm : PortInterpreter Y}
    {expectedShapeAnchor expectedPreRoot : WideAnchor}
    {port : GuardedHolePort} {h : GuardedHole}
    {sender now salt : Nat} {value : Y} {before after : List Nat} {writes : List (Nat × Nat)}
    (ok : checkConsumePort vm expectedShapeAnchor expectedPreRoot port h sender now salt value before after writes = true) :
    OpensPort vm.freeze vm.commit port h (vm.project value) salt value ∧
    writes = vm.effect h.effectAnchor value ∧
    (∀ w ∈ writes, w.1 ∈ h.footprint) ∧
    after = h.nullifier :: before := by
  simp only [checkConsumePort, checkFillPort, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨⟨ok.1.1.1.2.1.1.1.1.1.1, ok.1.1.1.2.1.1.1.1.1.2, ok.1.1.1.2.1.1.1.1.2⟩,
    ok.1.1.2, ok.1.2, ok.2⟩

/-- **Computable `Type`-Valued Replay Classifier (`classifyConsumeReplay`)**:
    After an accepted consumption advancing `before` to `after`, any second consumption attempt on
    the same `port` either deterministically evaluates to `false` or yields an explicit
    `ConcreteCollision vm.freeze` pair in `Type`. -/
def classifyConsumeReplay {Y : Type} {vm : PortInterpreter Y}
    {expectedShapeAnchor expectedPreRoot : WideAnchor}
    {port : GuardedHolePort} {h : GuardedHole}
    {sender now salt : Nat} {value : Y} {before after : List Nat} {writes : List (Nat × Nat)}
    (ok : checkConsumePort vm expectedShapeAnchor expectedPreRoot port h sender now salt value before after writes = true)
    (h' : GuardedHole) (sender' time' salt' : Nat) (value' : Y)
    (next : List Nat) (effects : List (Nat × Nat)) :
    Sum
      (PLift (checkConsumePort vm expectedShapeAnchor expectedPreRoot port h' sender' time' salt' value' after next effects = false))
      (ConcreteCollision vm.freeze) :=
  match hReplay : checkConsumePort vm expectedShapeAnchor expectedPreRoot port h' sender' time' salt' value' after next effects with
  | false => .inl ⟨rfl⟩
  | true =>
    if hh : h = h' then
      False.elim (by
        obtain ⟨_, _, _, hAfter⟩ := consume_footprint_confined ok
        rw [← hh, hAfter] at hReplay
        simp only [checkConsumePort, checkFillPort, Bool.and_eq_true, decide_eq_true_eq] at hReplay
        exact hReplay.1.1.1.2.1.2 List.mem_cons_self)
    else
      .inr ⟨h, h', hh,
        (consume_footprint_confined ok).1.1.trans
          (consume_footprint_confined hReplay).1.1.symm⟩

/-- **Layer-1 No-Collision One-Shot Replay Rejection (`consume_confined_once_ideal`)**. -/
theorem consume_confined_once_ideal {Y : Type} {vm : PortInterpreter Y}
    {expectedShapeAnchor expectedPreRoot : WideAnchor}
    {port : GuardedHolePort} {h h' : GuardedHole}
    (hNoFreezeColl : ¬ HasHashCollision vm.freeze [h, h'])
    {sender now salt : Nat} {value : Y} {before after : List Nat} {writes : List (Nat × Nat)}
    (ok : checkConsumePort vm expectedShapeAnchor expectedPreRoot port h sender now salt value before after writes = true)
    (sender' time' salt' : Nat) (value' : Y) (next : List Nat) (effects : List (Nat × Nat)) :
    checkConsumePort vm expectedShapeAnchor expectedPreRoot port h' sender' time' salt' value' after next effects = false := by
  cases hReplay : checkConsumePort vm expectedShapeAnchor expectedPreRoot port h' sender' time' salt' value' after next effects with
  | false => rfl
  | true =>
    exfalso
    by_cases hh : h = h'
    · obtain ⟨_, _, _, hAfter⟩ := consume_footprint_confined ok
      rw [← hh, hAfter] at hReplay
      simp only [checkConsumePort, checkFillPort, Bool.and_eq_true, decide_eq_true_eq] at hReplay
      exact hReplay.1.1.1.2.1.2 List.mem_cons_self
    · apply hNoFreezeColl
      exact ⟨h, List.mem_cons_self, h', List.mem_cons_of_mem _ List.mem_cons_self, hh,
        (consume_footprint_confined ok).1.1.trans (consume_footprint_confined hReplay).1.1.symm⟩

theorem falsifier_spliced_or_leaky_port_rejected :
    let h : GuardedHole := {
      authority := 7
      preRoot := ⟨[1, 0, 0, 0, 0, 0, 0]⟩
      footprint := [10]
      guardAnchor := ⟨[2, 0, 0, 0, 0, 0, 0]⟩
      effectAnchor := ⟨[3, 0, 0, 0, 0, 0, 0]⟩
      deadline := 50
      nullifier := 99
      codec := 1
      continuation := ⟨[4, 0, 0, 0, 0, 0, 0]⟩
    }
    let freeze := fun (g : GuardedHole) => WideAnchor.mk [g.authority.toUInt64, g.nullifier.toUInt64]
    let project := fun (y : Nat) => LeakView.mk 1 0 [y % 2]
    let commit := fun (inp : PortCommitInput Nat) =>
      WideAnchor.mk [inp.1.nullifier.toUInt64, inp.2.2.1.toUInt64, inp.2.2.2.toUInt64]
    let guard := fun (_ : WideAnchor) (y : Nat) => decide (y < 100)
    let port : GuardedHolePort := ⟨freeze h, project 4, commit (h, project 4, 11, 4)⟩
    checkFillPort freeze commit project guard port h [] 7 20 11 4 = true ∧
    -- Spliced even value `6` preserves `LeakView` (`6 % 2 = 0`) but fails `WideAnchor` `valueCommit`
    checkFillPort freeze commit project guard port h [] 7 20 11 6 = false ∧
    -- Value `5` violates frozen `LeakView` (`5 % 2 = 1 ≠ 0`) even if attacker swaps `valueCommit`
    checkFillPort freeze commit project guard
      { port with valueCommit := commit (h, project 5, 11, 5) } h [] 7 20 11 5 = false := by
  decide

/-! ## 2. Finite Sums, Wash-Invariant Scoring, Solvency Peak, and Hull No-Dutch-Book -/

def total {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

private theorem total_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem total_congr {α : Type} (xs : List α) {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  Int.le_antisymm (total_le _ _ _ fun x hx => (by rw [h x hx]; omega))
    (total_le _ _ _ fun x hx => (by rw [h x hx]; omega))

private theorem total_add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + total xs _ = (f x + total xs f) + (g x + total xs g)
    rw [ih]; omega

private theorem total_sub {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x - g x) + total xs _ = (f x + total xs f) - (g x + total xs g)
    rw [ih]; omega

private theorem total_zero {α : Type} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact (Int.zero_add _).trans ih

private theorem total_scale {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => exact (Int.mul_zero _).symm
  | cons x xs ih =>
    change a * f x + total xs _ = a * (f x + total xs f)
    rw [ih, Int.mul_add]

private theorem total_scale_right {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs with
  | nil => exact (Int.zero_mul _).symm
  | cons x xs ih =>
    change f x * c + total xs _ = (f x + total xs f) * c
    rw [ih, Int.add_mul]

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs _)
    rw [ih, total_add]

private theorem total_succ (f : Nat → Int) (n : Nat) :
    total (List.range (n + 1)) f = total (List.range n) f + f n := by
  simp [total, List.range_succ, List.sum_append]

def atN (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0
def atInt (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0

/-- Gross crossed claim flow, before removing complete sets. -/
def scoreV1 (a : List Nat) : Nat := a.sum

def floorCoord (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => min x (floorCoord y ys)

def quotient : List Nat → List Nat
  | [] => []
  | x :: xs => (x :: xs).map (· - floorCoord x xs)

def scoreV2Q (a : List Nat) : Nat := scoreV1 (quotient a)

private theorem floor_shift (q x : Nat) (xs : List Nat) :
    floorCoord (x + q) (xs.map (· + q)) = floorCoord x xs + q := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, floorCoord, ih]; omega

theorem quotient_shift (a : List Nat) (q : Nat) :
    quotient (a.map (· + q)) = quotient a := by
  cases a with
  | nil => rfl
  | cons x xs =>
    simp [quotient, floor_shift, List.map_map, Function.comp_def, Nat.add_sub_add_right]

theorem scoreV2Q_wash_invariant (a : List Nat) (q : Nat) :
    scoreV2Q (a.map (· + q)) = scoreV2Q a := congrArg scoreV1 (quotient_shift a q)

theorem falsifier_scoreV1_wash_inflates :
    scoreV1 [4, 3] > scoreV1 [1, 0] ∧ scoreV2Q [4, 3] = scoreV2Q [1, 0] := by decide

/-- Required collateralized payout ceiling over nonnegative outcome weights `w`. -/
def requiredResolved (T w : List Nat) : Nat :=
  ((w.zipWith (· * ·) T).sum + (w.sum - 1)) / w.sum

def peak (T : List Nat) : Nat := T.foldr max 0

private theorem mem_le_peak {x : Nat} {T : List Nat} (hx : x ∈ T) : x ≤ peak T := by
  induction T with
  | nil => contradiction
  | cons y ys ih =>
    change x ≤ max y (peak ys)
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

private theorem weighted_cap (M : Nat) (T w : List Nat) (h : ∀ x ∈ T, x ≤ M) :
    (w.zipWith (· * ·) T).sum ≤ w.sum * M := by
  induction w generalizing T with
  | nil => simp
  | cons x xs ih =>
    cases T with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left x (h y List.mem_cons_self))
        (ih ys (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem P_SOLV_01 (T w : List Nat) (hw : 0 < w.sum) : requiredResolved T w ≤ peak T := by
  have hb := weighted_cap (peak T) T w (fun _ => mem_le_peak)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hw).2
  rw [Nat.succ_mul, Nat.mul_comm (peak T)]
  omega

structure Atom (World : Type) where
  world : World
  weight : Nat
  deriving DecidableEq, Repr

/-- Carathéodory $O(k \cdot \text{dim})$ convex-hull price certificate over caller-supplied worlds. -/
def checkHullPriceCert {W : Type} (payoff : W → Nat → Int) (p : List Int) (k : Nat)
    (atoms : List (Atom W)) : Bool :=
  let mass := total atoms (fun a => (a.weight : Int))
  decide (atoms.length ≤ k ∧ 0 < mass) && atoms.all (fun a => decide (0 < a.weight)) &&
  (List.range p.length).all fun j =>
    decide (mass * p[j]?.getD 0 = total atoms fun a => (a.weight : Int) * payoff a.world j)

theorem hull_no_dutch_book {W : Type} {payoff : W → Nat → Int} {p : List Int} {k : Nat}
    {atoms : List (Atom W)}
    (ok : checkHullPriceCert payoff p k atoms = true) (position : Nat → Int)
    (safe : ∀ w, 0 ≤ total (List.range p.length) (fun j => position j * payoff w j)) :
    0 ≤ total (List.range p.length) (fun j => position j * p[j]?.getD 0) := by
  simp only [checkHullPriceCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  let mass := total atoms fun a => (a.weight : Int)
  let js := List.range p.length
  have he : mass * total js (fun j => position j * p[j]?.getD 0) =
      total atoms (fun a => (a.weight : Int) * total js (fun j => position j * payoff a.world j)) := calc
    _ = total js (fun j => total atoms (fun a => (a.weight : Int) * (position j * payoff a.world j))) := by
      rw [← total_scale]; apply total_congr; intro j hj
      rw [Int.mul_left_comm, show mass * p[j]?.getD 0 = _ from ok.2 j hj, ← total_scale]
      apply total_congr; intro a _; exact Int.mul_left_comm ..
    _ = _ := by rw [exchange]; apply total_congr; intro a _; apply total_scale
  have hn := total_le atoms (fun _ => 0)
    (fun a => (a.weight : Int) * total js (fun j => position j * payoff a.world j))
    (fun a _ => Int.mul_nonneg (by omega) (safe a.world))
  rw [total_zero, ← he] at hn
  have hm : 0 < mass := ok.1.1.2
  exact Int.nonneg_of_mul_nonneg_right hn hm

theorem falsifier_sparse_hull_uses_attainable_atoms :
    let basis := fun (w : Bool) (j : Nat) => if j = (if w then 1 else 0) then (2 : Int) else 0
    let atoms : List (Atom Bool) := [⟨false, 1⟩, ⟨true, 1⟩]
    checkHullPriceCert basis [1, 1] 2 atoms = true ∧
    checkHullPriceCert basis [2, 0] 2 atoms = false ∧
    checkHullPriceCert basis [1, 1] 1 atoms = false := by decide

/-! ## 3. Succinct $O(m \cdot (N + m))$ Nested Dual-Face `lexMin` Clearing (Zero Price-Grid Enumeration) -/

/-- Integer LP with signed net bundle receipts and mint/merge of complete outcome sets. -/
structure Book where
  outcomes : Nat
  orders : Nat
  scale : Nat
  preSupply : Nat → Nat
  preLocked : Nat
  limit : Nat → Int
  capacity : Nat → Nat
  flow : Nat → Nat → Int

structure Allocation where
  lots : Nat → Nat
  sets : Int

def net (b : Book) (a : Allocation) (j : Nat) : Int :=
  total (List.range b.orders) fun i => (a.lots i : Int) * b.flow i j

def feasible (b : Book) (a : Allocation) : Bool :=
  (List.range b.orders).all (fun i => decide (a.lots i ≤ b.capacity i)) &&
  (List.range b.outcomes).all (fun j => decide (net b a j ≤ a.sets))

def surplus (b : Book) (a : Allocation) : Int :=
  total (List.range b.orders) (fun i => (a.lots i : Int) * b.limit i) - a.sets * b.scale

def quote (b : Book) (p : List Nat) (i : Nat) : Int :=
  total (List.range b.outcomes) fun j => (atN p j : Int) * b.flow i j

def dualObjective (b : Book) (p : List Nat) : Int :=
  total (List.range b.orders) fun i => (b.capacity i : Int) * max 0 (b.limit i - quote b p i)

def simplex (b : Book) (p : List Nat) : Bool :=
  decide (p.length = b.outcomes ∧ total (List.range b.outcomes) (fun j => (atN p j : Int)) = b.scale)
  && p.all (fun x => decide (x ≤ b.scale))

theorem weak_duality (b : Book) (a : Allocation) (p : List Nat)
    (hp : simplex b p = true) (ha : feasible b a = true) :
    surplus b a ≤ dualObjective b p := by
  simp only [simplex, feasible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp ha
  let os := List.range b.orders
  let js := List.range b.outcomes
  have priced : total os (fun i => (a.lots i : Int) * quote b p i) ≤ a.sets * b.scale := calc
    _ = total os (fun i => total js (fun j => (atN p j : Int) * ((a.lots i : Int) * b.flow i j))) := by
      apply total_congr; intro i _
      unfold quote
      rw [← total_scale]
      apply total_congr; intro j _; exact Int.mul_left_comm ..
    _ = total js (fun j => (atN p j : Int) * net b a j) := by
      rw [exchange]; apply total_congr; intro j _; apply total_scale
    _ ≤ total js (fun j => a.sets * (atN p j : Int)) := by
      apply total_le; intro j hj; rw [Int.mul_comm a.sets]
      exact Int.mul_le_mul_of_nonneg_left (ha.2 j hj) (by omega)
    _ = _ := by rw [total_scale, hp.1.2]
  have rows : total os (fun i => (a.lots i : Int) * b.limit i) ≤
      total os (fun i => (a.lots i : Int) * quote b p i) + dualObjective b p := by
    unfold dualObjective
    rw [← total_add]
    apply total_le; intro i hi
    let s := max 0 (b.limit i - quote b p i)
    have h1 : (a.lots i : Int) * b.limit i ≤ (a.lots i : Int) * (quote b p i + s) :=
      Int.mul_le_mul_of_nonneg_left (by dsimp [s]; omega) (by omega)
    have h2 : (a.lots i : Int) * s ≤ (b.capacity i : Int) * s :=
      Int.mul_le_mul_of_nonneg_right (by have := ha.1 i hi; omega) (by dsimp [s]; omega)
    rw [Int.mul_add] at h1
    change _ ≤ _ + _ * s
    omega
  change total os _ - _ ≤ _
  omega

def inventoryCloses (b : Book) (a : Allocation) (T : List Nat) (locked : Nat) : Bool :=
  decide ((locked : Int) = b.preLocked + a.sets) &&
  (List.range b.outcomes).all (fun j => decide ((atN T j : Int) = b.preSupply j + net b a j))

/-- Rational simplex price vector `p_j = num[j] / denom` carried over an explicit positive
    common denominator `denom > 0` (`∑_j num[j] = denom * b.scale`). Eliminates integer-grid
    duality gaps (`FixityEscapes`: half-tick/rational dual optima on `{-1, 0, 1}` bundle books). -/
structure RatPrice where
  num : List Nat
  denom : Nat := 1
  deriving DecidableEq, Repr

def simplexRat (b : Book) (p : RatPrice) : Bool :=
  decide (0 < p.denom ∧ p.num.length = b.outcomes ∧
    total (List.range b.outcomes) (fun j => (atN p.num j : Int)) = (p.denom : Int) * b.scale) &&
  p.num.all (fun x => decide (x ≤ p.denom * b.scale))

def scaledDualObjective (b : Book) (p : RatPrice) : Int :=
  total (List.range b.orders) fun i =>
    (b.capacity i : Int) * max 0 ((p.denom : Int) * b.limit i - quote b p.num i)

theorem weak_duality_rat (b : Book) (a : Allocation) (p : RatPrice)
    (hp : simplexRat b p = true) (ha : feasible b a = true) :
    (p.denom : Int) * surplus b a ≤ scaledDualObjective b p := by
  simp only [simplexRat, feasible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp ha
  let os := List.range b.orders
  let js := List.range b.outcomes
  have priced : total os (fun i => (a.lots i : Int) * quote b p.num i) ≤
      a.sets * ((p.denom : Int) * b.scale) := calc
    _ = total os (fun i => total js (fun j => (atN p.num j : Int) * ((a.lots i : Int) * b.flow i j))) := by
      apply total_congr; intro i _
      unfold quote; rw [← total_scale]
      apply total_congr; intro j _; exact Int.mul_left_comm ..
    _ = total js (fun j => (atN p.num j : Int) * net b a j) := by
      rw [exchange]; apply total_congr; intro j _; apply total_scale
    _ ≤ total js (fun j => a.sets * (atN p.num j : Int)) := by
      apply total_le; intro j hj; rw [Int.mul_comm a.sets]
      exact Int.mul_le_mul_of_nonneg_left (ha.2 j hj) (by omega)
    _ = _ := by rw [total_scale, hp.1.2.2]
  have rows : total os (fun i => (p.denom : Int) * ((a.lots i : Int) * b.limit i)) ≤
      total os (fun i => (a.lots i : Int) * quote b p.num i) + scaledDualObjective b p := by
    unfold scaledDualObjective
    rw [← total_add]
    apply total_le; intro i hi
    let s := max 0 ((p.denom : Int) * b.limit i - quote b p.num i)
    have hEqL : (p.denom : Int) * ((a.lots i : Int) * b.limit i) =
        (a.lots i : Int) * ((p.denom : Int) * b.limit i) := Int.mul_left_comm ..
    have h1 : (a.lots i : Int) * ((p.denom : Int) * b.limit i) ≤ (a.lots i : Int) * (quote b p.num i + s) :=
      Int.mul_le_mul_of_nonneg_left (by dsimp +zetaDelta [s]; omega) (by omega)
    have h2 : (a.lots i : Int) * s ≤ (b.capacity i : Int) * s :=
      Int.mul_le_mul_of_nonneg_right (by have := ha.1 i hi; omega) (by dsimp +zetaDelta [s]; omega)
    rw [hEqL]
    rw [Int.mul_add] at h1
    change _ ≤ _ + _ * s
    omega
  have hSurp : (p.denom : Int) * surplus b a =
      total os (fun i => (p.denom : Int) * ((a.lots i : Int) * b.limit i)) -
      (p.denom : Int) * (a.sets * b.scale) := by
    unfold surplus
    rw [Int.mul_sub, total_scale]
  have hSetAssoc : (p.denom : Int) * (a.sets * b.scale) = a.sets * ((p.denom : Int) * b.scale) :=
    Int.mul_left_comm ..
  omega

/-- Strict rational lexicographic comparison `xs / d₁ <ₗₑₓ ys / d₂` via cross-multiplication. -/
inductive RatLexLt (d₁ : Nat) : List Nat → (d₂ : Nat) → List Nat → Prop
  | rel {x y : Nat} {xs ys : List Nat} {d₂ : Nat} :
      d₂ * x < d₁ * y → RatLexLt d₁ (x :: xs) d₂ (y :: ys)
  | cons {x y : Nat} {xs ys : List Nat} {d₂ : Nat} :
      d₂ * x = d₁ * y → RatLexLt d₁ xs d₂ ys → RatLexLt d₁ (x :: xs) d₂ (y :: ys)

/-- Rational lexicographic order `p ≤ₗₑₓ r` (`¬ (r <ₗₑₓ p)`). -/
def RatPrice.lexLe (p r : RatPrice) : Prop :=
  ¬ RatLexLt r.denom r.num p.denom p.num

/-- Per-coordinate $O(N + m)$ witness certifying `p[k]/p.denom ≤ r[k]/r.denom` for **every**
    rational optimal dual price `r` agreeing with `p` on prefix `0 .. k-1`:
    - `.zeroFloor`: immediate when `p.num[k] = 0` (`0 ≤ r[k]/r.denom`).
    - `.dualFace scaleM orderWeights simplexShift`: exact Farkas witness attaining `p.num[k]/p.denom`
      on the continuous/rational $k$-th optimal-face LP. -/
inductive LexMinFaceStep where
  | zeroFloor
  | dualFace (scaleM : Nat) (orderWeights : List Nat) (simplexShift : Int)
  deriving DecidableEq, Repr

abbrev LexMinFaceCert := List LexMinFaceStep

def faceFlow (b : Book) (y : List Nat) (j : Nat) : Int :=
  total (List.range b.orders) fun i => (atN y i : Int) * b.flow i j

def faceLimit (b : Book) (y : List Nat) : Int :=
  total (List.range b.orders) fun i => (atN y i : Int) * b.limit i

def checkLexMinFaceStep (b : Book) (optVal : Int) (p : RatPrice) (k : Nat) : LexMinFaceStep → Bool
  | .zeroFloor => decide (atN p.num k = 0)
  | .dualFace scaleM y shift =>
    let coeff := fun j => faceFlow b y j - shift
    let tau := coeff k
    let rhs := (p.denom : Int) * (faceLimit b y - (scaleM : Int) * optVal - shift * (b.scale : Int)) -
      total (List.range k) (fun j => (atN p.num j : Int) * coeff j)
    decide (0 < scaleM ∧ y.length = b.orders ∧ 0 < tau) &&
    (List.range b.orders).all (fun i => decide (atN y i ≤ scaleM * b.capacity i)) &&
    (List.range b.outcomes).all (fun j => !(decide (k < j)) || decide (coeff j ≤ 0)) &&
    decide (tau * (atN p.num k : Int) ≤ rhs)

def checkLexMinFaceCert (b : Book) (optVal : Int) (p : RatPrice) (cert : LexMinFaceCert) : Bool :=
  decide (cert.length = b.outcomes) &&
  (List.range b.outcomes).all fun k =>
    match cert[k]? with
    | some step => checkLexMinFaceStep b optVal p k step
    | none => false

/-- Succinct $O(m \cdot (N + m))$ KKT + rational-optimal-face `lexMin` joint clearing verifier. -/
def checkJointClearingKktLexMin (b : Book) (a : Allocation) (p : RatPrice)
    (supply : List Nat) (locked : Nat) (lexCert : LexMinFaceCert) : Bool :=
  decide (0 < b.outcomes ∧ 0 < b.scale ∧ supply.length = b.outcomes ∧
    peak supply ≤ locked ∧ inventoryCloses b a supply locked = true) &&
  feasible b a && simplexRat b p &&
  decide (scaledDualObjective b p = (p.denom : Int) * surplus b a) &&
  checkLexMinFaceCert b (surplus b a) p lexCert

private theorem total_range_upper_split {k m : Nat} (hk : k < m) (f : Nat → Int)
    (hTail : ∀ j, k < j → j < m → f j ≤ 0) :
    total (List.range m) f ≤ total (List.range k) f + f k := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k = n
    · subst hkn
      rw [total_succ]
      exact Int.le_refl _
    · have hkLtN : k < n := by omega
      have hPrev := ih hkLtN (fun j hkj hjn => hTail j hkj (by omega))
      have hLast : f n ≤ 0 := hTail n hkLtN (Nat.lt_succ_self n)
      rw [total_succ]
      omega

private theorem lexMinFaceStep_sound {b : Book} {optVal : Int} {p r : RatPrice}
    {k : Nat} {step : LexMinFaceStep}
    (hk : k < b.outcomes)
    (hpDen : 0 < p.denom)
    (hrSimp : simplexRat b r = true)
    (hrOpt : scaledDualObjective b r = (r.denom : Int) * optVal)
    (hPrefix : ∀ j, j < k → p.denom * atN r.num j = r.denom * atN p.num j)
    (hChk : checkLexMinFaceStep b optVal p k step = true) :
    r.denom * atN p.num k ≤ p.denom * atN r.num k := by
  cases step with
  | zeroFloor =>
    simp only [checkLexMinFaceStep, decide_eq_true_eq] at hChk
    simp [hChk]
  | dualFace scaleM y shift =>
    simp only [checkLexMinFaceStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hChk
    rcases hChk with ⟨⟨⟨⟨_hMPos, _, hTauPos⟩, hCapBnd⟩, hTailNeg⟩, hAttain⟩
    simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq] at hrSimp
    have hrDen : 0 < r.denom := hrSimp.1.1
    let os := List.range b.orders
    let js := List.range b.outcomes
    let coeff := fun j => faceFlow b y j - shift
    have hQuoteSwap : total os (fun i => (atN y i : Int) * quote b r.num i) =
        total js (fun j => (atN r.num j : Int) * faceFlow b y j) := calc
      _ = total os (fun i => total js (fun j => (atN y i : Int) * ((atN r.num j : Int) * b.flow i j))) := by
        apply total_congr; intro i _
        unfold quote; rw [← total_scale]
      _ = _ := by
        rw [exchange]; apply total_congr; intro j _
        unfold faceFlow; rw [← total_scale]
        apply total_congr; intro i _; exact Int.mul_left_comm ..
    have hDualUpper : (r.denom : Int) * faceLimit b y -
        total js (fun j => (atN r.num j : Int) * faceFlow b y j) ≤
        (scaleM : Int) * ((r.denom : Int) * optVal) := by
      rw [← hrOpt, ← hQuoteSwap]
      unfold faceLimit scaledDualObjective
      rw [← total_scale, ← total_sub, ← total_scale]
      apply total_le; intro i hi
      rw [List.mem_range] at hi
      let s := max 0 ((r.denom : Int) * b.limit i - quote b r.num i)
      have hyCap : (atN y i : Int) ≤ (scaleM : Int) * (b.capacity i : Int) := by
        exact_mod_cast hCapBnd i hi
      have hL : (r.denom : Int) * ((atN y i : Int) * b.limit i) =
          (atN y i : Int) * ((r.denom : Int) * b.limit i) := Int.mul_left_comm ..
      have h1 : (atN y i : Int) * ((r.denom : Int) * b.limit i - quote b r.num i) ≤ (atN y i : Int) * s :=
        Int.mul_le_mul_of_nonneg_left (by dsimp +zetaDelta [s]; omega) (by omega)
      have h2 : (atN y i : Int) * s ≤ ((scaleM : Int) * (b.capacity i : Int)) * s :=
        Int.mul_le_mul_of_nonneg_right hyCap (by dsimp +zetaDelta [s]; omega)
      dsimp +zetaDelta [s] at h1 h2
      rw [hL]
      rw [Int.mul_sub, Int.mul_assoc] at * <;> omega
    have hCoeffSum : total js (fun j => (atN r.num j : Int) * coeff j) =
        total js (fun j => (atN r.num j : Int) * faceFlow b y j) -
        shift * ((r.denom : Int) * b.scale) := by
      have hSub : ∀ j ∈ js, (atN r.num j : Int) * coeff j =
          (atN r.num j : Int) * faceFlow b y j - (atN r.num j : Int) * shift := by
        intro j _; dsimp +zetaDelta [coeff]; exact Int.mul_sub ..
      rw [total_congr js hSub, total_sub, total_scale_right, hrSimp.1.2.2, Int.mul_comm]
    have hSplit : total js (fun j => (atN r.num j : Int) * coeff j) ≤
        total (List.range k) (fun j => (atN r.num j : Int) * coeff j) + (atN r.num k : Int) * coeff k := by
      refine total_range_upper_split hk (fun j => (atN r.num j : Int) * coeff j) fun j hkj hjm => ?_
      have hcj : coeff j ≤ 0 := by
        have := hTailNeg j hjm
        simpa +zetaDelta [hkj, coeff] using this
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hcj
    have hPreScaled : (p.denom : Int) * total (List.range k) (fun j => (atN r.num j : Int) * coeff j) =
        (r.denom : Int) * total (List.range k) (fun j => (atN p.num j : Int) * coeff j) := by
      rw [← total_scale, ← total_scale]
      apply total_congr; intro j hj
      rw [List.mem_range] at hj
      have hPj : (p.denom : Int) * (atN r.num j : Int) = (r.denom : Int) * (atN p.num j : Int) := by
        exact_mod_cast hPrefix j hj
      rw [← Int.mul_assoc, hPj, Int.mul_assoc]
    have hLowerR : (r.denom : Int) * (faceLimit b y - (scaleM : Int) * optVal - shift * (b.scale : Int)) ≤
        total (List.range k) (fun j => (atN r.num j : Int) * coeff j) + (atN r.num k : Int) * coeff k := by
      have hLin : (r.denom : Int) * (faceLimit b y - (scaleM : Int) * optVal - shift * (b.scale : Int)) =
          (r.denom : Int) * faceLimit b y - (scaleM : Int) * ((r.denom : Int) * optVal) -
          shift * ((r.denom : Int) * b.scale) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm (r.denom : Int) (scaleM : Int) optVal,
            Int.mul_left_comm (r.denom : Int) shift (b.scale : Int)]
      dsimp +zetaDelta only [js, coeff] at hDualUpper hCoeffSum hSplit ⊢
      omega
    have hScaledL := Int.mul_le_mul_of_nonneg_left hLowerR (by omega : 0 ≤ (p.denom : Int))
    have hScaledAttain := Int.mul_le_mul_of_nonneg_left hAttain (by omega : 0 ≤ (r.denom : Int))
    dsimp +zetaDelta only [coeff] at hTauPos hPreScaled hScaledL hScaledAttain
    rw [Int.mul_add] at hScaledL
    rw [Int.mul_sub, Int.mul_left_comm (r.denom : Int) (p.denom : Int)] at hScaledAttain
    have hTauCross : (r.denom : Int) * ((faceFlow b y k - shift) * (atN p.num k : Int)) ≤
        (p.denom : Int) * ((atN r.num k : Int) * (faceFlow b y k - shift)) := by
      omega
    rw [Int.mul_left_comm (r.denom : Int), Int.mul_comm (atN r.num k : Int),
        Int.mul_left_comm (p.denom : Int)] at hTauCross
    by_cases hle : r.denom * atN p.num k ≤ p.denom * atN r.num k
    · exact hle
    · exfalso
      have hGt : (p.denom : Int) * (atN r.num k : Int) + 1 ≤
          (r.denom : Int) * (atN p.num k : Int) := by
        have hNatGt : p.denom * atN r.num k + 1 ≤ r.denom * atN p.num k := by omega
        exact_mod_cast hNatGt
      have hMulGt := Int.mul_le_mul_of_nonneg_left hGt (by omega : 0 ≤ faceFlow b y k - shift)
      rw [Int.mul_add, Int.mul_one] at hMulGt
      omega

private theorem ratLexLe_of_prefix_step {d₁ d₂ : Nat} :
    ∀ (p r : List Nat), r.length = p.length →
      (∀ k, k < p.length → (∀ j, j < k → d₁ * atN r j = d₂ * atN p j) → d₂ * atN p k ≤ d₁ * atN r k) →
      ¬ RatLexLt d₂ r d₁ p
  | [], [], _, _, hLex => nomatch hLex
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | x :: ps, y :: rs, hlen, hStep, hLex => by
    have h0 : d₂ * x ≤ d₁ * y := hStep 0 (by simp) (fun _ hj => by omega)
    cases hLex with
    | rel hyx => omega
    | cons hEq hTail =>
      refine ratLexLe_of_prefix_step ps rs (Nat.succ.inj hlen) (fun k hk hPre => ?_) hTail
      refine hStep (k + 1) (by simp; omega) fun j hj => ?_
      cases j with
      | zero => exact hEq
      | succ j' => exact hPre j' (by omega)

theorem certified_joint (b : Book) (a other : Allocation) (p : RatPrice) (T : List Nat) (locked : Nat)
    (lexCert : LexMinFaceCert)
    (hc : checkJointClearingKktLexMin b a p T locked lexCert = true)
    (hf : feasible b other = true)
    (w : List Nat) (hw : 0 < w.sum) :
    0 < p.denom ∧ feasible b a = true ∧
    (p.denom : Int) * surplus b other ≤ scaledDualObjective b p ∧
    scaledDualObjective b p = (p.denom : Int) * surplus b a ∧
    surplus b other ≤ surplus b a ∧
    requiredResolved T w ≤ locked := by
  simp only [checkJointClearingKktLexMin, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hpSimp := hc.1.1.2
  simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq] at hpSimp
  have hWeak := weak_duality_rat b other p hc.1.1.2 hf
  have hStrong := hc.1.2
  have hOpt : surplus b other ≤ surplus b a := by
    by_cases hle : surplus b other ≤ surplus b a
    · exact hle
    · exfalso
      have hGt : surplus b a + 1 ≤ surplus b other := by omega
      have hMul := Int.mul_le_mul_of_nonneg_left hGt (by omega : 0 ≤ (p.denom : Int))
      rw [Int.mul_add, Int.mul_one] at hMul
      omega
  exact ⟨hpSimp.1.1, hc.1.1.1.2, hWeak, hStrong, hOpt,
    Nat.le_trans (P_SOLV_01 T w hw) hc.1.1.1.1.2.2.2.1⟩

/-- **Succinct Rational Optimal-Face `lexMin` Theorem (`certified_lexMin`)**:
    An accepted $O(m \cdot (N + m))$ `LexMinFaceCert` guarantees `p.lexLe r` (`p / p.denom ≤ₗₑₓ r / r.denom`)
    against **every** rational simplex price `r` (of ANY positive denominator `r.denom > 0`) on the
    optimal dual face! -/
theorem certified_lexMin {b : Book} {a : Allocation} {p : RatPrice} {T : List Nat} {locked : Nat}
    {lexCert : LexMinFaceCert}
    (hc : checkJointClearingKktLexMin b a p T locked lexCert = true)
    {r : RatPrice} (hr : simplexRat b r = true)
    (htie : scaledDualObjective b r = (r.denom : Int) * surplus b a) :
    p.lexLe r := by
  simp only [checkJointClearingKktLexMin, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hpSimp := hc.1.1.2
  have hCert := hc.2
  simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq] at hpSimp hr
  simp only [checkLexMinFaceCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hCert
  refine ratLexLe_of_prefix_step p.num r.num (hr.1.2.1.trans hpSimp.1.2.1.symm) fun k hk hPre => ?_
  rw [hpSimp.1.2.1] at hk
  have hStepChk := hCert.2 k hk
  cases hGet : lexCert[k]? with
  | none => rw [hGet] at hStepChk; contradiction
  | some step =>
    rw [hGet] at hStepChk
    have hrSimpBool : simplexRat b r = true := by
      simp [simplexRat, hr.1.1, hr.1.2.1, hr.1.2.2, hr.2]
    exact lexMinFaceStep_sound hk hpSimp.1.1 hrSimpBool htie hPre hStepChk

private def jointMint : Book where
  outcomes := 2
  orders := 2
  scale := 2
  preSupply := fun _ => 0
  preLocked := 0
  limit := fun _ => 2
  capacity := fun _ => 1
  flow := fun i j => if i = j then 1 else 0

/-- `theorem`: On `jointMint`'s flat optimal dual face, `[.zeroFloor, .dualFace 1 [1,1] 0]`
    certifies `⟨[0, 2], 1⟩`, while **no** `LexMinFaceCert` of any scale can certify `⟨[1, 1], 1⟩`. -/
theorem falsifier_joint_mint_flat_dual_face :
    let a : Allocation := ⟨fun _ => 1, 1⟩
    let cert02 : LexMinFaceCert := [.zeroFloor, .dualFace 1 [1, 1] 0]
    checkJointClearingKktLexMin jointMint a ⟨[0, 2], 1⟩ [1, 1] 1 cert02 = true ∧
    scaledDualObjective jointMint ⟨[1, 1], 1⟩ = surplus jointMint a ∧
    (∀ anyCert : LexMinFaceCert,
      checkJointClearingKktLexMin jointMint a ⟨[1, 1], 1⟩ [1, 1] 1 anyCert = false) ∧
    checkJointClearingKktLexMin jointMint a ⟨[0, 2], 1⟩ [0, 0] 1 cert02 = false := by
  refine ⟨by decide, by decide, fun anyCert => ?_, by decide⟩
  cases hBad : checkJointClearingKktLexMin jointMint ⟨fun _ => 1, 1⟩ ⟨[1, 1], 1⟩ [1, 1] 1 anyCert with
  | false => rfl
  | true =>
    exfalso
    have hSimp02 : simplexRat jointMint ⟨[0, 2], 1⟩ = true := by decide
    have hTie02 : scaledDualObjective jointMint ⟨[0, 2], 1⟩ = (1 : Int) * surplus jointMint ⟨fun _ => 1, 1⟩ := by decide
    have hLe : RatPrice.lexLe ⟨[1, 1], 1⟩ ⟨[0, 2], 1⟩ := certified_lexMin hBad hSimp02 hTie02
    exact hLe (.rel (by decide : 1 * 0 < 1 * 1))

private def halfTickBundleBook : Book where
  outcomes := 3
  orders := 4
  scale := 5
  preSupply := fun j => if j = 1 then 3 else 0
  preLocked := 0
  limit := fun i => atInt [10, 2, 4, 3] i
  capacity := fun i => atN [3, 1, 2, 1] i
  flow := fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1
    | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -1
    | 3, 0 => 1
    | _, _ => 0

private def simplex3Grid5 : List (List Nat) :=
  (List.range 6).flatMap fun p0 =>
    (List.range (6 - p0)).map fun p1 => [p0, p1, 5 - p0 - p1]

/-- `theorem` (`falsifier_half_tick_rational_dual_optimum`):
    On `halfTickBundleBook` (`scale = 5`, `cap = [3, 1, 2, 1]`, `lim = [10, 2, 4, 3]`), optimal
    primal surplus is `21` (`lots = [3, 1, 1, 0], sets = 3`), **every** integer price `p` (`denom = 1`)
    has `dualObjective ≥ 22 > 21` (no integer dual witness exists!), while our rational-denominator
    verifier certifies the exact half-tick dual `⟨[9, 0, 1], 2⟩` (`(9/2, 0, 1/2)`)! -/
theorem falsifier_half_tick_rational_dual_optimum :
    let a : Allocation := ⟨fun i => atN [3, 1, 1, 0] i, 3⟩
    let certHalf : LexMinFaceCert := [.dualFace 1 [3, 1, 2, 0] 2, .zeroFloor, .dualFace 1 [3, 1, 0, 0] 3]
    surplus halfTickBundleBook a = 21 ∧
    simplex3Grid5.all (fun p => decide (22 ≤ dualObjective halfTickBundleBook p)) = true ∧
    checkJointClearingKktLexMin halfTickBundleBook a ⟨[9, 0, 1], 2⟩ [3, 0, 3] 3 certHalf = true := by
  decide

/-! ### Single-Pair Monotone Crossing ($O(1)$-Probe `lexMin` Witness + V3 Residual-Trust Falsifier) -/

def ownerReceipts (bid ask sizeB sizeS tick volume buy sell : Nat) : Prop :=
  buy ≤ sizeB ∧ sell ≤ sizeS ∧ (buy > 0 → tick ≤ bid) ∧ (sell > 0 → ask ≤ tick) ∧
  buy = volume ∧ sell = volume ∧ tick * buy = tick * sell

def tickVolume (bid ask sizeB sizeS p : Nat) : Nat :=
  min (if p ≤ bid then sizeB else 0) (if ask ≤ p then sizeS else 0)

def firstCrossing (K : Nat) (v : Nat → Nat) : Nat × Nat :=
  (List.range K).foldl (fun (best : Nat × Nat) t =>
    if best.2 < v t then (t, v t) else best) (K, 0)

theorem falsifier_ownerReceiptsOnly_admits_forged_clearing :
    ownerReceipts 3 1 4 4 2 2 2 2 ∧ firstCrossing 4 (tickVolume 3 1 4 4) = (1, 4) ∧
    (2, 2) ≠ firstCrossing 4 (tickVolume 3 1 4 4) := by unfold ownerReceipts; decide

/-- $O(1)$-evaluation boundary certificate for monotone supply `s` and demand `b` on `Fin K`:
    checks only `(p, p-1, d, d-1, d+1)` without scanning all `K` ticks. -/
def checkMonotoneCrossingLex {K : Nat} (s b : Fin K → Nat) (p d : Fin K) (V : Nat) : Bool :=
  decide (min (s d) (b d) = V) &&
  (if hdl : 0 < d.val then decide (s ⟨d.val - 1, by omega⟩ ≤ b d) else true) &&
  (if hdr : d.val + 1 < K then decide (b ⟨d.val + 1, by omega⟩ ≤ s d) else true) &&
  decide (V ≤ s p ∧ V ≤ b p) &&
  (if hp0 : 0 < p.val then decide (s ⟨p.val - 1, by omega⟩ < V) else true)

theorem monotone_crossing_lex {K : Nat} {s b : Fin K → Nat} {p d : Fin K} {V : Nat}
    (sx : ∀ i j, i ≤ j → s i ≤ s j) (bx : ∀ i j, i ≤ j → b j ≤ b i)
    (ok : checkMonotoneCrossingLex s b p d V = true) :
    min (s p) (b p) = V ∧ (∀ i, min (s i) (b i) ≤ V) ∧
    (∀ i, min (s i) (b i) = V → p ≤ i) := by
  simp only [checkMonotoneCrossingLex, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨atD, hLeftAdj⟩, hRightAdj⟩, atP⟩, hFirstAdj⟩
  have bound (i : Fin K) : min (s i) (b i) ≤ V := by
    have hMinL : min (s i) (b i) ≤ s i := Nat.min_le_left _ _
    have hMinR : min (s i) (b i) ≤ b i := Nat.min_le_right _ _
    by_cases l : i < d
    · have hdPos : 0 < d.val := by omega
      simp only [hdPos, ↓reduceDIte, decide_eq_true_eq] at hLeftAdj
      have e := sx i ⟨d.val - 1, by omega⟩ (show i.val ≤ d.val - 1 by omega)
      have esd := sx i d (by omega)
      have hMinD : min (s d) (b d) = if s d ≤ b d then s d else b d := rfl
      rw [hMinD] at atD
      by_cases hsd : s d ≤ b d <;> simp only [hsd, ↓reduceIte] at atD <;> omega
    · by_cases r : d < i
      · have hdNext : d.val + 1 < K := by omega
        simp only [hdNext, ↓reduceDIte, decide_eq_true_eq] at hRightAdj
        have e := bx ⟨d.val + 1, by omega⟩ i (show d.val + 1 ≤ i.val by omega)
        have ebd := bx d i (by omega)
        have hMinD : min (s d) (b d) = if s d ≤ b d then s d else b d := rfl
        rw [hMinD] at atD
        by_cases hsd : s d ≤ b d <;> simp only [hsd, ↓reduceIte] at atD <;> omega
      · have eq : i = d := Fin.ext (by omega)
        rw [eq, atD]
        exact Nat.le_refl _
  refine ⟨by
    have hbp := bound p
    have hMinP : min (s p) (b p) = if s p ≤ b p then s p else b p := rfl
    omega, bound, fun i hi => ?_⟩
  by_cases h : i < p
  · exfalso
    have hpPos : 0 < p.val := by omega
    simp only [hpPos, ↓reduceDIte, decide_eq_true_eq] at hFirstAdj
    have e := sx i ⟨p.val - 1, by omega⟩ (show i.val ≤ p.val - 1 by omega)
    omega
  · omega

/-! ## 4. Convex $O(T)$ KKT Price-Directed Dispatch vs. Clear-Mode Nonconvex Unit Commitment -/

/-! ### 4A. Convex / Zero-Duality-Gap Dispatch with Succinct $O(T)$ KKT Certificates -/

/-- Convex dispatch plant (`0 ≤ q_t ≤ capacity`, linear ramp limits, convex quadratic-linear period
    costs $c_t(q) = a_t q^2 + b_t q + c_{0,t}$ with $a_t \ge 0$, no nonconvex `min_output` hole). -/
structure ConvexPlant where
  bus : Nat
  capacity : Nat
  up : Nat
  down : Nat
  initial : Nat
  available : Nat → Bool
  quadA : Nat → Nat
  linB : Nat → Int
  fixedC : Nat → Int

def convexCost (g : ConvexPlant) (t q : Nat) : Int :=
  (g.quadA t : Int) * (q : Int) * (q : Int) + g.linB t * (q : Int) + g.fixedC t

def convexRampActive (g : ConvexPlant) (t : Nat) : Bool :=
  g.available t && (t == 0 || g.available (t - 1))

def convexStepOK (g : ConvexPlant) (t prev q : Nat) : Bool :=
  (if g.available t then decide (q ≤ g.capacity) else decide (q = 0)) &&
  (!convexRampActive g t || decide (q ≤ prev + g.up ∧ prev ≤ q + g.down))

def convexScheduleOK (g : ConvexPlant) (T : Nat) (q : List Nat) : Bool :=
  decide (g.initial ≤ g.capacity ∧ q.length = T) &&
  (List.range T).all fun t =>
    convexStepOK g t (if t = 0 then g.initial else atN q (t - 1)) (atN q t)

structure ConvexDispatch where
  providers : Nat
  periods : Nat
  buses : Nat
  plant : Nat → ConvexPlant
  demand : Nat → Nat → Nat
  price : Nat → Nat → Int

def convexCharge (d : ConvexDispatch) (i : Nat) (q : List Nat) : Int :=
  total (List.range d.periods) fun t => convexCost (d.plant i) t (atN q t)

def convexInjection (d : ConvexDispatch) (i t b : Nat) (q : List Nat) : Int :=
  if (d.plant i).bus = b then (atN q t : Int) else 0

def convexValuation (d : ConvexDispatch) (q : Nat → Nat → Int) : Int :=
  total (List.range d.periods) fun t => total (List.range d.buses) fun b => d.price t b * q t b

def convexReducedCost (d : ConvexDispatch) (i : Nat) (q : List Nat) : Int :=
  convexCharge d i q - convexValuation d (fun t b => convexInjection d i t b q)

def convexLocalOK (d : ConvexDispatch) (i : Nat) (q : List Nat) : Bool :=
  decide ((d.plant i).bus < d.buses) && convexScheduleOK (d.plant i) d.periods q

def convexBalanced (d : ConvexDispatch) (plan : Nat → List Nat) : Bool :=
  (List.range d.periods).all fun t => (List.range d.buses).all fun b =>
    decide (total (List.range d.providers) (fun i => convexInjection d i t b (plan i)) = d.demand t b)

def convexDispatchFeasible (d : ConvexDispatch) (plan : Nat → List Nat) : Bool :=
  (List.range d.providers).all (fun i => convexLocalOK d i (plan i)) && convexBalanced d plan

def convexPrimalCost (d : ConvexDispatch) (plan : Nat → List Nat) : Int :=
  total (List.range d.providers) fun i => convexCharge d i (plan i)

def convexDualObjective (d : ConvexDispatch) (plan : Nat → List Nat) : Int :=
  total (List.range d.providers) (fun i => convexReducedCost d i (plan i)) +
    convexValuation d (fun t b => d.demand t b)

/-- Linear-size $O(T)$ KKT witness for a single `ConvexPlant`: integer subgradients `subgrad[t]`
    plus nonnegative ramp multipliers `alphaUp[t]`, `betaDown[t]`. -/
structure ConvexPlantKktCert where
  subgrad : List Int
  alphaUp : List Nat
  betaDown : List Nat
  deriving DecidableEq, Repr

def convexSubgradOK (g : ConvexPlant) (t qStar : Nat) (subg : Int) : Bool :=
  let a : Int := g.quadA t
  let twoAq : Int := 2 * a * (qStar : Int) + g.linB t
  decide (twoAq - a ≤ subg ∧ subg ≤ twoAq + a)

private theorem convexCost_subgrad_le (g : ConvexPlant) (t qStar q : Nat) (subg : Int)
    (hSub : convexSubgradOK g t qStar subg = true) :
    convexCost g t qStar + subg * ((q : Int) - (qStar : Int)) ≤ convexCost g t q := by
  simp only [convexSubgradOK, decide_eq_true_eq] at hSub
  unfold convexCost
  let a : Int := g.quadA t
  let d : Int := (q : Int) - (qStar : Int)
  have haNonneg : 0 ≤ a := by dsimp [a]; omega
  have hDiff : a * (q : Int) * (q : Int) + g.linB t * (q : Int) -
      (a * (qStar : Int) * (qStar : Int) + g.linB t * (qStar : Int)) =
      (2 * a * (qStar : Int) + g.linB t) * d + a * (d * d) := by
    have hq : (q : Int) = (qStar : Int) + d := by dsimp [d]; omega
    rw [hq, Int.mul_add (a * _), Int.mul_add a, Int.add_mul, Int.add_mul,
        Int.mul_add (g.linB t), Int.add_mul (2 * a * _)]
    have h1 : a * (qStar : Int) * d + a * d * (qStar : Int) = 2 * a * (qStar : Int) * d := by
      rw [Int.mul_right_comm a d (qStar : Int), Int.two_mul, Int.add_mul, Int.add_mul]
    have h2 : a * d * d = a * (d * d) := Int.mul_assoc a d d
    omega
  by_cases hd0 : d = 0
  · change a * (qStar : Int) * (qStar : Int) + g.linB t * (qStar : Int) + g.fixedC t + subg * d ≤
      a * (q : Int) * (q : Int) + g.linB t * (q : Int) + g.fixedC t
    have hqEq : (q : Int) = (qStar : Int) := by dsimp [d] at hd0; omega
    rw [hd0, hqEq, Int.mul_zero, Int.add_zero]
    exact Int.le_refl _
  · by_cases hdPos : 0 < d
    · have hd1 : 1 ≤ d := hdPos
      have hdd : d ≤ d * d := by simpa using Int.mul_le_mul_of_nonneg_right hd1 (by omega : 0 ≤ d)
      have had : a * d ≤ a * (d * d) := Int.mul_le_mul_of_nonneg_left hdd haNonneg
      have hsd : subg * d ≤ (2 * a * (qStar : Int) + g.linB t + a) * d :=
        Int.mul_le_mul_of_nonneg_right (by dsimp [a]; exact hSub.2) (by omega)
      have hexp : (2 * a * (qStar : Int) + g.linB t + a) * d =
          (2 * a * (qStar : Int) + g.linB t) * d + a * d := Int.add_mul ..
      change a * (qStar : Int) * (qStar : Int) + g.linB t * (qStar : Int) + g.fixedC t + subg * d ≤
        a * (q : Int) * (q : Int) + g.linB t * (q : Int) + g.fixedC t
      omega
    · let m : Int := -d
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hmm : m ≤ m * m := by simpa using Int.mul_le_mul_of_nonneg_right hm1 (by omega : 0 ≤ m)
      have ham : a * m ≤ a * (d * d) := by
        have hmsq : m * m = d * d := by dsimp [m]; rw [Int.neg_mul_neg]
        rw [← hmsq]
        exact Int.mul_le_mul_of_nonneg_left hmm haNonneg
      have hsm : (2 * a * (qStar : Int) + g.linB t - a) * m ≤ subg * m :=
        Int.mul_le_mul_of_nonneg_right (by dsimp [a]; exact hSub.1) (by omega)
      have hsd : subg * d = -(subg * m) := by dsimp [m]; rw [Int.mul_neg, Int.neg_neg]
      have hexp : -((2 * a * (qStar : Int) + g.linB t - a) * m) =
          (2 * a * (qStar : Int) + g.linB t) * d + a * m := by
        have hmSub : (2 * a * (qStar : Int) + g.linB t - a) * m =
            (2 * a * (qStar : Int) + g.linB t) * m - a * m := Int.sub_mul _ _ m
        have hcm : (2 * a * (qStar : Int) + g.linB t) * m =
            -((2 * a * (qStar : Int) + g.linB t) * d) := by
          dsimp +zetaDelta only [m]; exact Int.mul_neg _ d
        omega
      change a * (qStar : Int) * (qStar : Int) + g.linB t * (qStar : Int) + g.fixedC t + subg * d ≤
        a * (q : Int) * (q : Int) + g.linB t * (q : Int) + g.fixedC t
      omega

def checkConvexPlantKkt (d : ConvexDispatch) (i : Nat) (qStar : List Nat)
    (cert : ConvexPlantKktCert) : Bool :=
  let g := d.plant i
  let T := d.periods
  let netRamp := fun t => if t < T then (atN cert.alphaUp t : Int) - (atN cert.betaDown t : Int) else 0
  convexLocalOK d i qStar &&
  decide (cert.subgrad.length = T ∧ cert.alphaUp.length = T ∧ cert.betaDown.length = T) &&
  (List.range T).all fun t =>
    let prevStar := if t = 0 then g.initial else atN qStar (t - 1)
    let qt := atN qStar t
    let priceT := d.price t g.bus
    let kktGrad := atInt cert.subgrad t - priceT + netRamp t - netRamp (t + 1)
    convexSubgradOK g t qt (atInt cert.subgrad t) &&
    (if convexRampActive g t then
      (decide (atN cert.alphaUp t = 0) || decide (qt = prevStar + g.up)) &&
      (decide (atN cert.betaDown t = 0) || decide (prevStar = qt + g.down))
     else
      decide (atN cert.alphaUp t = 0 ∧ atN cert.betaDown t = 0)) &&
    (!g.available t ||
      ((decide (0 ≤ kktGrad) || decide (qt = g.capacity)) &&
       (decide (kktGrad ≤ 0) || decide (qt = 0))))

def checkConvexDispatchKkt (d : ConvexDispatch) (plan : Nat → List Nat)
    (certs : Nat → ConvexPlantKktCert) : Bool :=
  convexBalanced d plan &&
  (List.range d.providers).all fun i => checkConvexPlantKkt d i (plan i) (certs i)

private theorem convexInjection_bus_credit (d : ConvexDispatch) (i t : Nat)
    (hBus : (d.plant i).bus < d.buses) (q : List Nat) :
    total (List.range d.buses) (fun b => d.price t b * convexInjection d i t b q) =
      d.price t (d.plant i).bus * (atN q t : Int) := by
  have aux : ∀ (m : Nat),
      total (List.range m) (fun b => d.price t b * convexInjection d i t b q) =
        if (d.plant i).bus < m then d.price t (d.plant i).bus * (atN q t : Int) else 0 := by
    intro m
    induction m with
    | zero => simp [total]
    | succ n ih =>
      rw [total_succ, ih]
      unfold convexInjection
      by_cases hbn : (d.plant i).bus = n
      · rw [hbn]; simp
      · have hiff : ((d.plant i).bus < n + 1) ↔ ((d.plant i).bus < n) := by omega
        simp [hbn, hiff]
  simpa [hBus] using aux d.buses

theorem convexPlantKkt_local_optimal {d : ConvexDispatch} {i : Nat}
    {qStar q : List Nat} {cert : ConvexPlantKktCert}
    (hKkt : checkConvexPlantKkt d i qStar cert = true)
    (hqFeas : convexLocalOK d i q = true) :
    convexReducedCost d i qStar ≤ convexReducedCost d i q := by
  simp only [checkConvexPlantKkt, convexLocalOK, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hKkt hqFeas
  rcases hKkt with ⟨⟨⟨hBus, hStarSched⟩, _⟩, hRows⟩
  rcases hqFeas with ⟨_, hqSched⟩
  simp only [convexScheduleOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hStarSched hqSched
  let g := d.plant i
  let T := d.periods
  let netRamp := fun t => if t < T then (atN cert.alphaUp t : Int) - (atN cert.betaDown t : Int) else 0
  let delta := fun t => (atN q t : Int) - (atN qStar t : Int)
  let prevDelta := fun t => if t = 0 then (0 : Int) else delta (t - 1)
  have tele : ∀ n, n ≤ T →
      0 ≤ total (List.range n) (fun t => (atInt cert.subgrad t - d.price t g.bus) * delta t) -
        netRamp n * prevDelta n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [total, prevDelta]
    | succ t ih =>
      intro htLe
      have htLt : t < T := by omega
      have hPrev := ih (by omega)
      obtain ⟨⟨hSubg, hRampSlack⟩, hBoxSlack⟩ := hRows t htLt
      have hqStep := hqSched.2 t htLt
      have hStarStep := hStarSched.2 t htLt
      simp only [convexStepOK, Bool.and_eq_true] at hqStep hStarStep
      let prevQ := if t = 0 then g.initial else atN q (t - 1)
      let prevStar := if t = 0 then g.initial else atN qStar (t - 1)
      let kktGrad := atInt cert.subgrad t - d.price t g.bus + netRamp t - netRamp (t + 1)
      have hPrevDiff : (prevQ : Int) - (prevStar : Int) = prevDelta t := by
        dsimp [prevQ, prevStar, prevDelta, delta]
        split <;> omega
      have hBoxTerm : 0 ≤ kktGrad * delta t := by
        cases hAvail : (d.plant i).available t
        · have hq0 : atN q t = 0 := by simpa [hAvail] using hqStep.1
          have hs0 : atN qStar t = 0 := by simpa [hAvail] using hStarStep.1
          have hd0 : delta t = 0 := by dsimp [delta]; rw [hq0, hs0]; rfl
          rw [hd0, Int.mul_zero]; exact Int.le_refl 0
        · have hqCap : atN q t ≤ (d.plant i).capacity := by simpa [hAvail] using hqStep.1
          have hsCap : atN qStar t ≤ (d.plant i).capacity := by simpa [hAvail] using hStarStep.1
          simp only [hAvail, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hBoxSlack
          change (0 ≤ kktGrad ∨ atN qStar t = (d.plant i).capacity) ∧
            (kktGrad ≤ 0 ∨ atN qStar t = 0) at hBoxSlack
          by_cases hkPos : 0 ≤ kktGrad
          · by_cases hkNeg : kktGrad ≤ 0
            · have hk0 : kktGrad = 0 := by omega
              rw [hk0, Int.zero_mul]; exact Int.le_refl 0
            · have hsEq0 : atN qStar t = 0 := hBoxSlack.2.resolve_left hkNeg
              exact Int.mul_nonneg hkPos (by dsimp [delta]; omega)
          · have hsEqCap : atN qStar t = (d.plant i).capacity := hBoxSlack.1.resolve_left hkPos
            have hNeg : 0 ≤ (-kktGrad) * (-delta t) :=
              Int.mul_nonneg (by omega) (by dsimp [delta]; omega)
            rwa [Int.neg_mul_neg] at hNeg
      have hRampTerm : 0 ≤ -(netRamp t * (delta t - prevDelta t)) := by
        have hNetEq : netRamp t = (atN cert.alphaUp t : Int) - (atN cert.betaDown t : Int) := by
          dsimp [netRamp]; simp [htLt]
        rw [hNetEq]
        cases hRA : convexRampActive (d.plant i) t
        · have hRA' : convexRampActive g t = false := hRA
          rw [hRA] at hRampSlack
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hRampSlack
          rw [hRampSlack.1, hRampSlack.2]; simp
        · rw [hRA] at hRampSlack
          simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hRampSlack
          have hqR : atN q t ≤ prevQ + (d.plant i).up ∧ prevQ ≤ atN q t + (d.plant i).down := by
            simpa [hRA] using hqStep.2
          have hAlpha : 0 ≤ -((atN cert.alphaUp t : Int) * (delta t - prevDelta t)) := by
            rcases hRampSlack.1 with ha0 | hUpTight
            · rw [ha0]; simp
            · have hDiffLe : delta t - prevDelta t ≤ 0 := by
                rw [← hPrevDiff]; dsimp [delta, prevQ, prevStar, g] at *; omega
              have hProd := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (atN cert.alphaUp t : Int)) hDiffLe
              omega
          have hBeta : 0 ≤ (atN cert.betaDown t : Int) * (delta t - prevDelta t) := by
            rcases hRampSlack.2 with hb0 | hDnTight
            · rw [hb0]; simp
            · have hDiffGe : 0 ≤ delta t - prevDelta t := by
                rw [← hPrevDiff]; dsimp [delta, prevQ, prevStar, g] at *; omega
              exact Int.mul_nonneg (by omega) hDiffGe
          rw [Int.sub_mul]
          omega
      have hAlg : (atInt cert.subgrad t - d.price t g.bus) * delta t - netRamp (t + 1) * delta t =
          -(netRamp t * prevDelta t) +
          (atInt cert.subgrad t - d.price t g.bus + netRamp t - netRamp (t + 1)) * delta t +
          (-(netRamp t * (delta t - prevDelta t))) := by
        have hSub1 := Int.sub_mul (atInt cert.subgrad t - d.price t g.bus + netRamp t) (netRamp (t + 1)) (delta t)
        have hAdd1 := Int.add_mul (atInt cert.subgrad t - d.price t g.bus) (netRamp t) (delta t)
        have hMul1 := Int.mul_sub (netRamp t) (delta t) (prevDelta t)
        omega
      have hNextPrev : prevDelta (t + 1) = delta t := rfl
      rw [total_succ, hNextPrev]
      have hRearr : total (List.range t) (fun t => (atInt cert.subgrad t - d.price t g.bus) * delta t) +
          (atInt cert.subgrad t - d.price t g.bus) * delta t - netRamp (t + 1) * delta t =
          (total (List.range t) (fun t => (atInt cert.subgrad t - d.price t g.bus) * delta t) -
           netRamp t * prevDelta t) +
          (atInt cert.subgrad t - d.price t g.bus + netRamp t - netRamp (t + 1)) * delta t +
          (-(netRamp t * (delta t - prevDelta t))) := by
        have hAlgUse := hAlg
        omega
      rw [hRearr]
      have hBox' : 0 ≤ (atInt cert.subgrad t - d.price t g.bus + netRamp t - netRamp (t + 1)) * delta t := hBoxTerm
      omega
  have hTeleT := tele T (Nat.le_refl T)
  have hNetRampT : netRamp T = 0 := by dsimp [netRamp]; simp
  rw [hNetRampT, Int.zero_mul, Int.sub_zero] at hTeleT
  have hValEq : ∀ sched : List Nat,
      convexValuation d (fun t b => convexInjection d i t b sched) =
        total (List.range T) (fun t => d.price t g.bus * (atN sched t : Int)) := by
    intro sched
    unfold convexValuation
    apply total_congr; intro t _
    exact convexInjection_bus_credit d i t hBus sched
  unfold convexReducedCost convexCharge
  rw [hValEq qStar, hValEq q]
  dsimp [g, T] at hTeleT ⊢
  rw [← total_sub, ← total_sub]
  have hPointwise : total (List.range d.periods)
      (fun t => (convexCost (d.plant i) t (atN qStar t) - d.price t (d.plant i).bus * (atN qStar t : Int)) +
        (atInt cert.subgrad t - d.price t (d.plant i).bus) * delta t) ≤
      total (List.range d.periods) (fun t => convexCost (d.plant i) t (atN q t) - d.price t (d.plant i).bus * (atN q t : Int)) := by
    apply total_le; intro t ht
    rw [List.mem_range] at ht
    have hSub := convexCost_subgrad_le (d.plant i) t (atN qStar t) (atN q t) (atInt cert.subgrad t) (hRows t ht).1.1
    dsimp [delta] at hSub ⊢
    rw [Int.mul_sub] at hSub
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [total_add] at hPointwise
  omega

/-- **Convex $O(T)$ KKT Global Optimality & Zero Duality Gap (`convexDispatchKkt_exact_global_optimum`)**:
    When every provider supplies an $O(T)$ `ConvexPlantKktCert` and `plan` balances demand,
    `convexPrimalCost d plan = convexDualObjective d plan` (zero duality gap) AND `plan` is globally
    optimal over every feasible schedule `other`. -/
theorem convexDispatchKkt_exact_global_optimum {d : ConvexDispatch}
    {plan other : Nat → List Nat} {certs : Nat → ConvexPlantKktCert}
    (hKkt : checkConvexDispatchKkt d plan certs = true)
    (hOther : convexDispatchFeasible d other = true) :
    convexDispatchFeasible d plan = true ∧
    convexPrimalCost d plan = convexDualObjective d plan ∧
    convexPrimalCost d plan ≤ convexPrimalCost d other := by
  simp only [checkConvexDispatchKkt, convexDispatchFeasible, Bool.and_eq_true,
    List.all_eq_true, List.mem_range] at hKkt hOther
  have creditEq : ∀ (sched : Nat → List Nat), convexBalanced d sched = true →
      total (List.range d.providers) (fun i => convexValuation d (fun t b => convexInjection d i t b (sched i))) =
        convexValuation d (fun t b => d.demand t b) := by
    intro sched hBal
    simp only [convexBalanced, List.all_eq_true, decide_eq_true_eq] at hBal
    unfold convexValuation
    rw [exchange]; apply total_congr; intro t ht
    rw [exchange]; apply total_congr; intro b hb
    rw [total_scale, hBal t ht b hb]
  have hPlanFeas : ∀ i, i < d.providers → convexLocalOK d i (plan i) = true := by
    intro i hi
    have hk := hKkt.2 i hi
    simp only [checkConvexPlantKkt, Bool.and_eq_true] at hk
    exact hk.1.1
  have hZeroGap : convexPrimalCost d plan = convexDualObjective d plan := by
    unfold convexDualObjective convexPrimalCost convexReducedCost
    rw [total_sub, creditEq plan hKkt.1]
    omega
  have hLe : total (List.range d.providers) (fun i => convexReducedCost d i (plan i)) ≤
      total (List.range d.providers) (fun i => convexReducedCost d i (other i)) := by
    apply total_le; intro i hi
    rw [List.mem_range] at hi
    exact convexPlantKkt_local_optimal (hKkt.2 i hi) (hOther.1 i hi)
  have hOtherId : convexPrimalCost d other =
      total (List.range d.providers) (fun i => convexReducedCost d i (other i)) +
        convexValuation d (fun t b => d.demand t b) := by
    unfold convexPrimalCost convexReducedCost
    rw [total_sub, creditEq other hOther.2]
    omega
  have hFeasBool : convexDispatchFeasible d plan = true := by
    simp only [convexDispatchFeasible, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    exact ⟨hPlanFeas, hKkt.1⟩
  refine ⟨hFeasBool, hZeroGap, ?_⟩
  rw [hZeroGap, hOtherId]
  unfold convexDualObjective
  omega

#guard
  -- 2-period convex quadratic dispatch (`c_t(q) = q^2`, demand `[2, 2]`, price `[4, 4]`):
  -- subgradient `g_t = 2*2 = 4 = λ_t` certifies `q* = [2, 2]` in O(T) with zero duality gap!
  let g : ConvexPlant := ⟨0, 5, 2, 2, 2, fun _ => true, fun _ => 1, fun _ => 0, fun _ => 0⟩
  let d : ConvexDispatch := ⟨1, 2, 1, fun _ => g, fun _ _ => 2, fun _ _ => 4⟩
  let cert : ConvexPlantKktCert := ⟨[4, 4], [0, 0], [0, 0]⟩
  checkConvexDispatchKkt d (fun _ => [2, 2]) (fun _ => cert)

/-! ### 4B. Clear-Mode Nonconvex Unit Commitment (`min_output` + On/Off) & Duality-Gap Falsifier -/

def grid {α : Type} (choices : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => choices.flatMap fun x => (grid choices n).map (x :: ·)

theorem mem_grid {α : Type} {choices : List α} {xs : List α} (h : ∀ x ∈ xs, x ∈ choices) :
    xs ∈ grid choices xs.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    exact ⟨x, h x List.mem_cons_self, List.mem_map.mpr
      ⟨xs, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), rfl⟩⟩

structure Plant where
  bus : Nat
  minimum : Nat
  capacity : Nat
  up : Nat
  down : Nat
  initial : Nat
  available : Nat → Bool
  cost : Nat → Nat → Int

def initialOK (g : Plant) : Bool :=
  decide (g.minimum ≤ g.capacity ∧ g.initial ≤ g.capacity ∧ (g.initial = 0 ∨ g.minimum ≤ g.initial))

def stepOK (g : Plant) (t prev q : Nat) : Bool :=
  (if g.available t then decide (q = 0 ∨ (g.minimum ≤ q ∧ q ≤ g.capacity))
   else decide (q = 0)) &&
  (!(g.available t && (t == 0 || g.available (t - 1))) ||
    decide (q ≤ prev + g.up ∧ prev ≤ q + g.down))

def scheduleOK (g : Plant) (T : Nat) (q : List Nat) : Bool :=
  initialOK g && decide (q.length = T) && (List.range T).all fun t =>
    stepOK g t (if t = 0 then g.initial else atN q (t - 1)) (atN q t)

theorem falsifier_hidden_ramp_violation_rejected :
    let g : Plant := ⟨0, 1, 4, 1, 1, 1, fun _ => true, fun _ q => q⟩
    scheduleOK g 2 [2, 4] = false ∧ scheduleOK g 2 [2, 3] = true ∧
    scheduleOK { g with available := fun t => t != 0 } 2 [0, 4] = true := by decide

structure Dispatch where
  providers : Nat
  periods : Nat
  buses : Nat
  plant : Nat → Plant
  demand : Nat → Nat → Nat
  price : Nat → Nat → Int

def charge (d : Dispatch) (i : Nat) (q : List Nat) : Int :=
  total (List.range d.periods) fun t => (d.plant i).cost t (atN q t)

def injection (d : Dispatch) (i t b : Nat) (q : List Nat) : Int :=
  if (d.plant i).bus = b then (atN q t : Int) else 0

def valuation (d : Dispatch) (q : Nat → Nat → Int) : Int :=
  total (List.range d.periods) fun t => total (List.range d.buses) fun b => d.price t b * q t b

def reducedCost (d : Dispatch) (i : Nat) (q : List Nat) : Int :=
  charge d i q - valuation d (fun t b => injection d i t b q)

/-- Clear-mode exhaustive local lower-bound checker over `(capacity + 1)^periods` schedules.
    Explicitly scoped to Clear-mode nonconvex unit commitment (exponential in horizon `periods`). -/
def clearNonconvexLocalBoundOK (d : Dispatch) (i : Nat) (lower : Int) : Bool :=
  (grid (List.range ((d.plant i).capacity + 1)) d.periods).all fun q =>
    !scheduleOK (d.plant i) d.periods q || decide (lower ≤ reducedCost d i q)

def localOK (d : Dispatch) (i : Nat) (q : List Nat) : Bool :=
  decide ((d.plant i).bus < d.buses) && scheduleOK (d.plant i) d.periods q &&
  decide (q.length = d.periods) && q.all (fun x => decide (x ≤ (d.plant i).capacity))

def balanced (d : Dispatch) (plan : Nat → List Nat) : Bool :=
  (List.range d.periods).all fun t => (List.range d.buses).all fun b =>
    decide (total (List.range d.providers) (fun i => injection d i t b (plan i)) = d.demand t b)

def dispatchFeasible (d : Dispatch) (plan : Nat → List Nat) : Bool :=
  (List.range d.providers).all (fun i => localOK d i (plan i)) && balanced d plan

def primalCost (d : Dispatch) (plan : Nat → List Nat) : Int :=
  total (List.range d.providers) fun i => charge d i (plan i)

def dualLowerBound (d : Dispatch) (lower : Nat → Int) : Int :=
  total (List.range d.providers) lower + valuation d (fun t b => d.demand t b)

def checkClearNonconvexDispatch (d : Dispatch) (plan : Nat → List Nat)
    (lower : Nat → Int) (ε : Nat) : Bool :=
  dispatchFeasible d plan &&
  (List.range d.providers).all (fun i => clearNonconvexLocalBoundOK d i (lower i)) &&
  decide (primalCost d plan - dualLowerBound d lower ≤ (ε : Int))

theorem clearNonconvexDispatch_feasible_and_bounded {d : Dispatch} {plan : Nat → List Nat}
    {lower : Nat → Int} {ε : Nat}
    (hc : checkClearNonconvexDispatch d plan lower ε = true)
    {other : Nat → List Nat} (ho : dispatchFeasible d other = true) :
    dispatchFeasible d plan = true ∧ dualLowerBound d lower ≤ primalCost d other ∧
    primalCost d plan ≤ primalCost d other + ε := by
  simp only [checkClearNonconvexDispatch, dispatchFeasible, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hc ho
  let ps := List.range d.providers
  let inj := fun i t b => injection d i t b (other i)
  have credit : total ps (fun i => valuation d (inj i)) = valuation d (fun t b => d.demand t b) := by
    unfold valuation
    rw [exchange]; apply total_congr; intro t ht
    rw [exchange]; apply total_congr; intro b hb
    rw [total_scale]
    have bal := ho.2
    simp only [balanced, List.all_eq_true, decide_eq_true_eq] at bal
    rw [show total ps (fun i => inj i t b) = _ from bal t ht b hb]
  have costs : total ps lower + total ps (fun i => valuation d (inj i)) ≤ primalCost d other := by
    rw [← total_add]; apply total_le; intro i hi
    have loc := ho.1 i hi
    simp only [localOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at loc
    have mem := mem_grid (xs := other i) (choices := List.range ((d.plant i).capacity + 1))
      (fun x hx => List.mem_range.mpr (by have := loc.2 x hx; omega))
    rw [loc.1.2] at mem
    have chk := hc.1.2 i hi
    simp only [clearNonconvexLocalBoundOK, List.all_eq_true] at chk
    have h := chk _ mem
    have hbound : lower i ≤ reducedCost d i (other i) := by simpa [loc.1.1.2] using h
    unfold reducedCost at hbound
    change lower i + valuation d (fun t b => injection d i t b (other i)) ≤ _
    omega
  rw [credit] at costs
  have hb : dualLowerBound d lower ≤ primalCost d other := costs
  exact ⟨by simpa only [dispatchFeasible, Bool.and_eq_true, List.all_eq_true] using hc.1.1,
    hb, by have := hc.2; omega⟩

/-- Nonconvex unit-commitment instance (`minimum = 2`, `capacity = 3`, `demand = 2`,
    `cost(0) = 0`, `cost(2) = 10`, `cost(3) = 12`) parametrized by an arbitrary linear price `lam`. -/
def nonconvexMinOutputDispatch (lam : Int) : Dispatch where
  providers := 1
  periods := 1
  buses := 1
  plant := fun _ => {
    bus := 0
    minimum := 2
    capacity := 3
    up := 3
    down := 3
    initial := 0
    available := fun _ => true
    cost := fun _ q => if q == 0 then 0 else if q == 2 then 10 else 12
  }
  demand := fun _ _ => 2
  price := fun _ _ => lam

/-- `theorem` (`falsifier_nonconvex_min_output_duality_gap`):
    Nonconvex `min_output` (`q ∈ {0} ∪ [2, 3]`) creates a **strictly positive Lagrangian duality gap
    for EVERY linear price `lam : Int`**: `plan = [2]` is feasible with `primalCost = 10`, yet every
    valid local lower bound `lower` satisfies `dualLowerBound ≤ 8` (`primal - dual ≥ 2 > 0`), so
    zero-gap price-directed certification (`ε = 0`) rejects **all** `(lam, lower)`. -/
theorem falsifier_nonconvex_min_output_duality_gap :
    (dispatchFeasible (nonconvexMinOutputDispatch 0) (fun _ => [2]) = true) ∧
    (∀ (lam lower : Int),
      clearNonconvexLocalBoundOK (nonconvexMinOutputDispatch lam) 0 lower = true →
      2 ≤ primalCost (nonconvexMinOutputDispatch lam) (fun _ => [2]) -
            dualLowerBound (nonconvexMinOutputDispatch lam) (fun _ => lower)) ∧
    (∀ (lam lower : Int),
      checkClearNonconvexDispatch (nonconvexMinOutputDispatch lam) (fun _ => [2]) (fun _ => lower) 0 = false) := by
  refine ⟨by decide, fun lam lower hLoc => ?_, fun lam lower => ?_⟩
  · simp only [clearNonconvexLocalBoundOK, List.all_eq_true] at hLoc
    have hMem0 : ([0] : List Nat) ∈ grid (List.range 4) 1 := by decide
    have hMem3 : ([3] : List Nat) ∈ grid (List.range 4) 1 := by decide
    have hSch0 : scheduleOK ((nonconvexMinOutputDispatch lam).plant 0) (nonconvexMinOutputDispatch lam).periods [0] = true := rfl
    have hSch3 : scheduleOK ((nonconvexMinOutputDispatch lam).plant 0) (nonconvexMinOutputDispatch lam).periods [3] = true := rfl
    have h0 : lower ≤ reducedCost (nonconvexMinOutputDispatch lam) 0 [0] := by
      simpa [hSch0] using hLoc [0] hMem0
    have h3 : lower ≤ reducedCost (nonconvexMinOutputDispatch lam) 0 [3] := by
      simpa [hSch3] using hLoc [3] hMem3
    have hr0 : reducedCost (nonconvexMinOutputDispatch lam) 0 [0] = 0 := by
      simp [reducedCost, charge, valuation, injection, nonconvexMinOutputDispatch, total, atN]
    have hr3 : reducedCost (nonconvexMinOutputDispatch lam) 0 [3] = 12 - 3 * lam := by
      simp [reducedCost, charge, valuation, injection, nonconvexMinOutputDispatch, total, atN]
      omega
    have hp2 : primalCost (nonconvexMinOutputDispatch lam) (fun _ => [2]) = 10 := by
      simp [primalCost, charge, nonconvexMinOutputDispatch, total, atN]
    have hd2 : dualLowerBound (nonconvexMinOutputDispatch lam) (fun _ => lower) = lower + 2 * lam := by
      simp [dualLowerBound, valuation, nonconvexMinOutputDispatch, total]
      omega
    rw [hr0] at h0
    rw [hr3] at h3
    rw [hp2, hd2]
    omega
  · cases hChk : checkClearNonconvexDispatch (nonconvexMinOutputDispatch lam) (fun _ => [2]) (fun _ => lower) 0 with
    | false => rfl
    | true =>
      exfalso
      simp only [checkClearNonconvexDispatch, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hChk
      have hLoc0 := hChk.1.2 0 (by simp [nonconvexMinOutputDispatch])
      simp only [clearNonconvexLocalBoundOK, List.all_eq_true] at hLoc0
      have hMem0 : ([0] : List Nat) ∈ grid (List.range 4) 1 := by decide
      have hMem3 : ([3] : List Nat) ∈ grid (List.range 4) 1 := by decide
      have hSch0 : scheduleOK ((nonconvexMinOutputDispatch lam).plant 0) (nonconvexMinOutputDispatch lam).periods [0] = true := rfl
      have hSch3 : scheduleOK ((nonconvexMinOutputDispatch lam).plant 0) (nonconvexMinOutputDispatch lam).periods [3] = true := rfl
      have h0 : lower ≤ reducedCost (nonconvexMinOutputDispatch lam) 0 [0] := by
        simpa [hSch0] using hLoc0 [0] hMem0
      have h3 : lower ≤ reducedCost (nonconvexMinOutputDispatch lam) 0 [3] := by
        simpa [hSch3] using hLoc0 [3] hMem3
      have hr0 : reducedCost (nonconvexMinOutputDispatch lam) 0 [0] = 0 := by
        simp [reducedCost, charge, valuation, injection, nonconvexMinOutputDispatch, total, atN]
      have hr3 : reducedCost (nonconvexMinOutputDispatch lam) 0 [3] = 12 - 3 * lam := by
        simp [reducedCost, charge, valuation, injection, nonconvexMinOutputDispatch, total, atN]
        omega
      have hp2 : primalCost (nonconvexMinOutputDispatch lam) (fun _ => [2]) = 10 := by
        simp [primalCost, charge, nonconvexMinOutputDispatch, total, atN]
      have hd2 : dualLowerBound (nonconvexMinOutputDispatch lam) (fun _ => lower) = lower + 2 * lam := by
        simp [dualLowerBound, valuation, nonconvexMinOutputDispatch, total]
        omega
      rw [hr0] at h0
      rw [hr3] at h3
      have hGap := hChk.2
      rw [hp2, hd2] at hGap
      omega

/-! ### Clear-Mode Bellman Dynamic-Programming Lower Bound (`O(T · capacity²)` vs. `capacity^T`) -/

def periodCredit (d : Dispatch) (i t q : Nat) : Int :=
  total (List.range d.buses) fun b => d.price t b * (if (d.plant i).bus = b then (q : Int) else 0)

def checkBellman (d : Dispatch) (i : Nat) (V : Nat → Nat → Int) : Bool :=
  let g := d.plant i
  let levels := List.range (g.capacity + 1)
  levels.all (fun z => decide (V d.periods z = 0)) &&
  (List.range d.periods).all fun t => levels.all fun z => levels.all fun q =>
    !stepOK g t z q || decide (V t z ≤ g.cost t q - periodCredit d i t q + V (t + 1) q)

private theorem step_capacity {g : Plant} {t prev q : Nat} (h : stepOK g t prev q = true) :
    q ≤ g.capacity := by
  simp only [stepOK, Bool.and_eq_true] at h
  have hl := h.1
  cases hv : g.available t <;> simp [hv] at hl <;> omega

theorem bellman_implies_localBound {d : Dispatch} {i : Nat} {V : Nat → Nat → Int}
    (cert : checkBellman d i V = true) :
    clearNonconvexLocalBoundOK d i (V 0 (d.plant i).initial) = true := by
  apply List.all_eq_true.mpr
  intro q _
  cases ok : scheduleOK (d.plant i) d.periods q with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
    simp only [checkBellman, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cert
    simp only [scheduleOK, Bool.and_eq_true, initialOK, decide_eq_true_eq, List.all_eq_true] at ok
    let prev := fun t => if t = 0 then (d.plant i).initial else atN q (t - 1)
    have bound (t : Nat) (ht : t ≤ d.periods) : prev t ≤ (d.plant i).capacity := by
      cases t with
      | zero => exact ok.1.1.2.1
      | succ t => exact step_capacity (ok.2 t (List.mem_range.mpr (by omega)))
    let f := fun t => (d.plant i).cost t (atN q t)
    let g := fun t => periodCredit d i t (atN q t)
    have prefixBound (n : Nat) (hn : n ≤ d.periods) :
        V 0 (prev 0) ≤ total (List.range n) f - total (List.range n) g + V n (prev n) := by
      induction n with
      | zero =>
        change V 0 (prev 0) ≤ 0 - 0 + V 0 (prev 0)
        rw [Int.sub_self, Int.zero_add]
        exact Int.le_refl _
      | succ n ih =>
        have ht := List.mem_range.mpr (show n < d.periods by omega)
        have active := ok.2 n ht
        have row := cert.2 n ht (prev n) (List.mem_range.mpr (by have := bound n (by omega); omega))
          (atN q n) (List.mem_range.mpr (by have := step_capacity active; omega))
        change stepOK (d.plant i) n (prev n) (atN q n) = true at active
        simp only [active, Bool.not_true, Bool.false_or, decide_eq_true_eq] at row
        change V n (prev n) ≤ f n - g n + V (n + 1) (prev (n + 1)) at row
        rw [total_succ, total_succ]
        have := ih (by omega)
        omega
    have he := prefixBound d.periods (Nat.le_refl _)
    have terminal := cert.1 (prev d.periods) (List.mem_range.mpr (by have := bound d.periods (Nat.le_refl _); omega))
    rw [terminal, Int.add_zero] at he
    exact he

/-- Cyclic three-view XOR-shared AND reconstruction identity (semi-honest local algebraic law). -/
theorem cyclic_and_reconstructs :
    ∀ a b c x y z r s t : Bool,
    (((a && (x ^^ y)) ^^ (b && x) ^^ r ^^ s) ^^
      ((b && (y ^^ z)) ^^ (c && y) ^^ s ^^ t) ^^
      ((c && (z ^^ x)) ^^ (a && z) ^^ t ^^ r)) =
    ((a ^^ b ^^ c) && (x ^^ y ^^ z)) := by decide

end Dsig.DarkCoord
