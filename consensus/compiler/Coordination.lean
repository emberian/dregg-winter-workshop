import Std

/-!
When can two already selected calls be reordered? This extends the write-locality
question of PanZk/Bushel/Footprint.lean with observations at the call sites.
The two slots of the reply pair name the *original* calls, not arrival order.
A refusal carries its reason and has no effect. The pair has no intermediate
observer. External effects, clocks, authority, and publication must either be
fixed inputs or represented in the state and footprints.
-/
namespace Coordination
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Store := Nat → Word

structure Footprint where
  writes : List Nat
  reads : List Nat
  replies : List Nat

def Footprint.dependencies (f : Footprint) : List Nat :=
  f.writes ++ f.reads ++ f.replies

def independent (xs ys : List Nat) : Bool :=
  xs.all fun x => !(ys.contains x)

/-- Sufficient only for actions with checked locality. Shared reads are fine. -/
def canSwap (a b : Footprint) : Bool :=
  independent a.writes b.dependencies && independent b.writes a.dependencies

def Agree (ks : List Nat) (s t : Store) := ∀ k ∈ ks, s k = t k

/-- `E` includes all observable refusal information. Include all outward deltas
and return data in `R`. The next state on failure is forced to be the input. -/
structure Action (R E : Type) where
  run : Store → Except E (R × Store)

variable {R E Q F : Type}

def Action.next (a : Action R E) (s : Store) : Store :=
  match a.run s with
  | .error _ => s
  | .ok (_, t) => t

def Action.reply (a : Action R E) (s : Store) : Except E R :=
  match a.run s with
  | .error e => .error e
  | .ok (r, _) => .ok r

structure Local (a : Action R E) (f : Footprint) : Prop where
  frame : ∀ s k, k ∉ f.writes → a.next s k = s k
  state : ∀ s t, Agree f.dependencies s t → Agree f.writes (a.next s) (a.next t)
  reply : ∀ s t, Agree f.dependencies s t → a.reply s = a.reply t

theorem separate {xs ys : List Nat} (h : independent xs ys = true) :
    ∀ k ∈ ys, k ∉ xs := by
  simp [independent] at h
  exact fun k hy hx => h k hx hy

theorem unaffected {a : Action R E} {f g : Footprint} (ha : Local a f)
    (h : independent f.writes g.dependencies = true) (s : Store) :
    Agree g.dependencies (a.next s) s :=
  fun k hk => ha.frame s k (separate h k hk)

/-- The client can use either result to decide how to continue, once both
calls have returned. A client reading between calls has a different contract. -/
theorem adjacent_swap {a : Action R E} {b : Action Q F} {f g : Footprint}
    (ha : Local a f) (hb : Local b g) (h : canSwap f g = true) (s : Store) :
    (b.next (a.next s), a.reply s, b.reply (a.next s)) =
    (a.next (b.next s), a.reply (b.next s), b.reply s) := by
  obtain ⟨hab, hba⟩ := Bool.and_eq_true _ _ |>.mp h
  have left := unaffected (g := g) ha hab s
  have right := unaffected (g := f) hb hba s
  rw [hb.reply _ _ left, ha.reply _ _ right]
  suffices eq : b.next (a.next s) = a.next (b.next s) by rw [eq]
  funext k
  by_cases hf : k ∈ f.writes
  · have dep : k ∈ f.dependencies := by simp [Footprint.dependencies, hf]
    rw [hb.frame _ _ (separate hba k dep)]
    exact (ha.state _ _ right k hf).symm
  · rw [ha.frame _ _ hf]
    by_cases hg : k ∈ g.writes
    · exact hb.state _ _ left k hg
    · rw [hb.frame _ _ hg, ha.frame _ _ hf, hb.frame _ _ hg]

/-- Any post-batch continuation, including one that reads the resulting store. -/
theorem continue_after_swap {a : Action R E} {b : Action Q F} {f g : Footprint} {X : Type}
    (ha : Local a f) (hb : Local b g) (h : canSwap f g = true) (s : Store)
    (resume : Store × Except E R × Except F Q → X) :
    resume (b.next (a.next s), a.reply s, b.reply (a.next s)) =
    resume (a.next (b.next s), a.reply (b.next s), b.reply s) :=
  congrArg resume (adjacent_swap ha hb h s)

/-- Construct a single-key action from the requested write and its reply.
Rejection returns its reason rather than a proposed value. -/
def single (key : Nat) (op : Store → Except E (Word × R)) : Action R E :=
  ⟨fun s => match op s with
    | .error e => .error e
    | .ok (v, r) => .ok (r, fun i => if i = key then v else s i)⟩

theorem local_single (key : Nat) (reads replies : List Nat)
    (op : Store → Except E (Word × R))
    (agree : ∀ s t, Agree (Footprint.dependencies ⟨[key],reads,replies⟩) s t →
      op s = op t) :
    Local (single key op) ⟨[key], reads, replies⟩ := by
  constructor
  · intro s k hk
    simp only [List.mem_singleton] at hk
    cases h : op s <;> simp [Action.next, single, h, hk]
  · intro s t eq k hk
    obtain rfl := List.mem_singleton.mp hk
    have same := eq k (by simp [Footprint.dependencies])
    cases h : op t <;> simp [Action.next, single, agree _ _ eq, h, same]
  · intro s t eq
    cases h : op t <;> simp [Action.reply, single, agree _ _ eq, h]

namespace Tab

/-!
Specialization of the guards and deltas of `Examples.tabStep` to a grant
with full tick range. The authorization fields are fixed per call.
This compact model uses the eight field indices of `Footprint.tabLayout`.
It does not import or prove refinement of either the SDK or PanZk.
-/
inductive Refusal where
  | unauthorized | closed | stale | overBudget | regression | tooEarly
  deriving Repr, DecidableEq

abbrev Delta := Word × Word -- (asset, signed debit encoded modulo 2^64)

def settlement (payer caller tick budget paid closed who payee asset : Word) :
    Except Refusal (Word × Delta) :=
  if caller ≠ payee ∨ payer ≠ who then .error .unauthorized
  else if closed ≠ 0 then .error .closed
  else if tick.toNat ≤ paid.toNat then .error .stale
  else if budget.toNat < tick.toNat then .error .overBudget
  else .ok (tick, asset, 0 - (tick - paid))

def settle (payer caller tick : Word) : Action Delta Refusal :=
  single 4 (fun s => settlement payer caller tick (s 1) (s 4) (s 5) (s 6) (s 7) (s 0))

def extension (payer until_ expiry closed who : Word) : Except Refusal (Word × Unit) :=
  if payer ≠ who then .error .unauthorized
  else if closed ≠ 0 then .error .closed
  else if until_.toNat < expiry.toNat then .error .regression
  else .ok (until_, ())

def roll (payer until_ : Word) : Action Unit Refusal :=
  single 3 (fun s => extension payer until_ (s 3) (s 5) (s 6))

def expiry (payer era grace deadline closed who asset budget paid : Word) :
    Except Refusal (Word × Delta) :=
  if payer ≠ who then .error .unauthorized
  else if closed ≠ 0 then .error .closed
  else if deadline.toNat > era.toNat ∨ grace.toNat > (era - deadline).toNat then .error .tooEarly
  else .ok (1, asset, 0 - (budget - paid))

def expire (payer era : Word) : Action Delta Refusal :=
  single 5 (fun s => expiry payer era (s 2) (s 3) (s 5) (s 6) (s 0) (s 1) (s 4))

def settleFP : Footprint := ⟨[4], [1,4,5,6,7], [0]⟩
def rollFP : Footprint := ⟨[3], [3,5,6], []⟩
def closeOnly : Footprint := ⟨[5], [2,3,5,6], []⟩
def expireFP : Footprint := { closeOnly with replies := [0,1,4] }

theorem settle_local (payer caller tick : Word) :
    Local (settle payer caller tick) settleFP := by
  apply local_single
  intro s t h
  have same (i : Nat) (hi : i ∈ settleFP.dependencies) := h i hi
  simp only [same 0 (by decide), same 1 (by decide), same 4 (by decide),
    same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem roll_local (payer until_ : Word) :
    Local (roll payer until_) rollFP := by
  apply local_single
  intro s t h
  have same (i : Nat) (hi : i ∈ rollFP.dependencies) := h i hi
  simp only [same 3 (by decide), same 5 (by decide), same 6 (by decide)]

theorem expire_local (payer era : Word) :
    Local (expire payer era) expireFP := by
  apply local_single
  intro s t h
  have same (i : Nat) (hi : i ∈ expireFP.dependencies) := h i hi
  simp only [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide)]

theorem settle_roll (payer caller tick issuer until_ : Word) (s : Store) :
    let a := settle payer caller tick
    let b := roll issuer until_
    (b.next (a.next s), a.reply s, b.reply (a.next s)) =
    (a.next (b.next s), a.reply (b.next s), b.reply s) :=
  adjacent_swap (settle_local payer caller tick) (roll_local issuer until_) (by decide) s

def exampleStore (paid : Word) : Store
  | 0 => 17
  | 1 => 10
  | 2 => 3
  | 3 => 10
  | 4 => paid
  | 6 => 1
  | 7 => 2
  | _ => 0

def refund (s : Store) : Nat :=
  match (expire 1 13).reply s with
  | .error _ => 0
  | .ok (_, debit) => (0 - debit).toNat

/-- The two example stores agree on every key the close footprint lists,
yet expiry refunds 8 and 3: that footprint omits a reply dependency. -/
example : ¬ Local (expire 1 13) closeOnly := by
  intro h
  have same : Agree closeOnly.dependencies (exampleStore 2) (exampleStore 7) := by
    intro k hk
    simp [Footprint.dependencies, closeOnly] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  have amounts : refund (exampleStore 2) = refund (exampleStore 7) := by
    unfold refund
    rw [h.reply _ _ same]
  have refunds : refund (exampleStore 2) = 8 ∧ refund (exampleStore 7) = 3 := by decide
  rw [refunds.1, refunds.2] at amounts
  contradiction

/-- Two authorized settles end at the same paid tick. Call 4 succeeds in
one order and is stale in the other. Equal final stores cannot justify the swap. -/
example :
    let s := exampleStore 2
    let a := settle 1 2 4
    let b := settle 1 2 7
    b.next (a.next s) = a.next (b.next s) ∧
    a.reply s = .ok (17, 0 - 2) ∧
    a.reply (b.next s) = .error .stale := by
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  funext i
  by_cases h : i = 4 <;>
    simp [Action.next, settle, single, settlement, exampleStore, h]

/-- Even the safe settle/roll swap cannot hide an intermediate balance query. -/
example :
    (settle 1 2 4).next (exampleStore 2) 4 ≠
      (roll 1 12).next (exampleStore 2) 4 := by decide

end Tab

open Tab in
def demo : String :=
  s!"settle/roll swap={canSwap settleFP rollFP}, settle/settle swap={canSwap settleFP settleFP}, expiry refunds={refund (exampleStore 2)}/{refund (exampleStore 7)}"

end Coordination
