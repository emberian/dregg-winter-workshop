-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.PaymentMeaning
import PanZk.ZkLean.VaultFloor

/-!
# PanZk.ZkLean.NextSizeUpgrade — moving an account to a larger circuit by a kernel proof

An account settles batches under a key, the name of a circuit of some fixed size. Its **floor** is a relation on public
values that mentions no size. The account changes its key when it is shown a proof, in the `.zolean` kernel, of a
statement about the new circuit. The checker of that proof has a fixed size too, and a long proof is cut into **shards**:
each proves its goal from the goals of earlier ones (`Shard`, `shards_sound`).

* `next_size_upgrade_sound`: whatever keys a run goes through, of whatever sizes, every batch it settles is within the floor
  and so is the key it ends with. The old key proves nothing about the new circuit. The kernel statement does.
* `fixed_key_cannot_grow`: without upgrades no run ever settles a batch of another size.
* `goal_adequate`: for the family `payKey k` (one row of two gates for each of `k + 1` payments) the kernel statement
  `goalE k` means what the floor needs. This step is usually assumed. Here it is read off the set model of
  `PanZk.ZkLean.KernelConsistency`, for derivations that type only sorts below three.
* `every_size_admitted`: a statement that quantifies over the size, proved by three certificates that do not mention one, admits
  the key of every size. `run_two_to_sixteen` goes from 2 payments to 4, 8 and 16.

**Gödel.** The kernel does not prove its own consistency here, and nothing asks it to. The receiver trusts one fixed kernel for
good, by an argument outside it (the set model), and the proofs it is shown are about circuits. A larger circuit is one more
arithmetical statement and needs no stronger kernel.

**Extraction.** `Tree` counts what an extractor that rewinds does when a proof attests the acceptance of other proofs: `m` upgrades
nested in one another cost at least `c ^ m` runs (`nested_cost`); the proofs of a run that upgrades by shards are not
nested and cost `c` each (`flat_cost`), or two levels when an upgrade's shards are folded into one proof (`folded_cost`).
The exponent belongs to rewinding: `PanZk.Zkvm.StraightlineIvcReduction` extracts a nested chain from the oracle's log at linear cost.
-/

namespace PanZk.ZkLean.NextSizeUpgrade

open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelConsistency

set_option autoImplicit false

universe w

/-! ## Accounts -/

/-- A circuit as a receiver knows it: its size and which public values some witness satisfies it at. -/
structure Key (IO Wit : Type) where
  gates : Nat
  sat : IO → Wit → Prop

section Account
variable {IO Wit : Type}

/-- Every satisfying assignment of the circuit has public values within the floor. -/
def FloorAdmits (floor : IO → Prop) (k : Key IO Wit) : Prop := ∀ io wit, k.sat io wit → floor io

inductive Event (IO Wit : Type) where
  | batch (io : IO)
  | upgrade (new : Key IO Wit) (goal : Expr) (shards : List Shard)

/-- What a receiver has established after a list of events. A batch settles when some witness satisfies the current circuit (an
accepted proof yields one). An upgrade is taken when `goal` is a statement that `names` ties to the new key, its shards link up and
are proved, and `goal` is one of theirs. No condition compares the sizes of the keys. -/
inductive Run (N : Nat) (names : Key IO Wit → Expr → Prop) (start : Key IO Wit) : List (Event IO Wit) → Key IO Wit → Prop where
  | nil : Run N names start [] start
  | batch {es k io} : Run N names start es k → (∃ wit, k.sat io wit) → Run N names start (es ++ [.batch io]) k
  | upgrade {es k new goal ss} : Run N names start es k → names new goal → Linked [] ss → (∀ s ∈ ss, Proved N s.stmt) →
      (∃ s ∈ ss, s.goal = goal) → Run N names start (es ++ [.upgrade new goal ss]) new

/-- **Upgrades to the next size keep the floor.** `adequate`: a proved statement about a key says that the key is within the
floor. -/
theorem next_size_upgrade_sound {N : Nat} {names : Key IO Wit → Expr → Prop} {floor : IO → Prop}
    (adequate : ∀ k goal, names k goal → Proved N goal → FloorAdmits floor k) {start last : Key IO Wit}
    (h0 : FloorAdmits floor start) {es : List (Event IO Wit)} (run : Run N names start es last) :
    FloorAdmits floor last ∧ ∀ io, .batch io ∈ es → floor io := by
  induction run with
  | nil => exact ⟨h0, by simp⟩
  | batch _ hw ih =>
    obtain ⟨wit, hw⟩ := hw
    refine ⟨ih.1, fun io h => ?_⟩
    simp only [List.mem_append, List.mem_singleton, Event.batch.injEq] at h
    rcases h with h | rfl
    · exact ih.2 io h
    · exact ih.1 _ wit hw
  | upgrade _ hn hl hp hg ih =>
    obtain ⟨s, hs, rfl⟩ := hg
    refine ⟨adequate _ _ hn (shards_sound (by simp) hl hp s hs), fun io h => ?_⟩
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
    exact ih.2 io h

/-- Without upgrades the key stays, and every batch satisfies its circuit. -/
theorem fixed_key {N : Nat} {names : Key IO Wit → Expr → Prop} {start last : Key IO Wit} {es : List (Event IO Wit)}
    (run : Run N names start es last) (fixed : ∀ k g ss, .upgrade k g ss ∉ es) :
    last = start ∧ ∀ io, .batch io ∈ es → ∃ wit, start.sat io wit := by
  induction run with
  | nil => exact ⟨rfl, by simp⟩
  | batch _ hw ih =>
    obtain ⟨rfl, h⟩ := ih fun k g ss hm => fixed k g ss (List.mem_append_left _ hm)
    refine ⟨rfl, fun io hm => ?_⟩
    simp only [List.mem_append, List.mem_singleton, Event.batch.injEq] at hm
    rcases hm with hm | rfl
    · exact h io hm
    · exact hw
  | upgrade => exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (fixed _ _ _)

end Account

/-! ## What extraction costs -/

mutual
/-- A proof, with the proofs whose acceptance it attests. -/
inductive Tree where
  | proof (inner : Forest)
inductive Forest where
  | nil
  | cons (t : Tree) (f : Forest)
end

mutual
/-- Runs of the prover, when extracting from one proof takes `c` runs and each run has to extract from the inner proofs. -/
def Tree.cost (c : Nat) : Tree → Nat
  | .proof f => c * (1 + f.cost c)
def Forest.cost (c : Nat) : Forest → Nat
  | .nil => 0
  | .cons t f => t.cost c + f.cost c
end

/-- `n` proofs side by side. -/
def flat (t : Tree) : Nat → Forest
  | 0 => .nil
  | n + 1 => .cons t (flat t n)

def single : Tree := .proof .nil

/-- A proof that attests a proof that attests … , `m` deep above the first. -/
def nested : Nat → Tree
  | 0 => single
  | m + 1 => .proof (.cons (nested m) .nil)

theorem nested_cost (c m : Nat) : c ^ (m + 1) ≤ (nested m).cost c := by
  induction m with
  | zero => simp [nested, single, Tree.cost, Forest.cost]
  | succ m ih =>
    simp only [nested, Tree.cost, Forest.cost, Nat.add_zero]
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left c (Nat.le_trans ih (Nat.le_add_left _ _))

theorem flat_cost (c : Nat) (t : Tree) (n : Nat) : (flat t n).cost c = n * t.cost c := by
  induction n with
  | zero => simp [flat, Forest.cost]
  | succ n ih => simp only [flat, Forest.cost, ih, Nat.succ_mul, Nat.add_comm]

theorem single_cost (c : Nat) : single.cost c = c := by simp [single, Tree.cost, Forest.cost]

/-- `n` shards folded into one proof. -/
theorem folded_cost (c n : Nat) : (Tree.proof (flat single n)).cost c = c * (1 + n * c) := by
  simp only [Tree.cost, flat_cost, single_cost]

section RunCost
variable {IO Wit : Type}

/-- The proofs a receiver checks in a run: one for a batch, one for each shard of an upgrade. -/
def proofCount : List (Event IO Wit) → Nat
  | [] => 0
  | .batch _ :: es => 1 + proofCount es
  | .upgrade _ _ ss :: es => ss.length + proofCount es

/-- **Extraction from a run is linear in the proofs it has**, whatever the number of upgrades and the sizes. -/
theorem run_cost (c : Nat) (es : List (Event IO Wit)) : (flat single (proofCount es)).cost c = proofCount es * c := by
  rw [flat_cost, single_cost]

end RunCost

/-! ## The circuits -/

open PanZk.ZkLean.VkRefinement (CircuitDesc Gates Gate Wire CircuitSat rowsSat)

/-- One payment to a row: the pin plus the payment `w₀`, plus one lamport, is the next pin. -/
def payGates : Gates :=
  .cons (.add .inp (.wit 0) (.wit 1)) (.cons (.add (.wit 1) (.lit 1) .out) .nil)

def payCircuit (k : Nat) : CircuitDesc := .mk (k + 1) payGates

/-- Public values: how many payments, and their total. -/
abbrev PayIO := Nat × Nat

/-- The key of the circuit of `k + 1` payments, two gates each. -/
def payKey (k : Nat) : Key PayIO (Nat → Nat → Nat) where
  gates := 2 * (k + 1)
  sat io wit := io.1 = k + 1 ∧ CircuitSat (payCircuit k) 0 io.2 wit

/-- The floor: a batch releases something. It does not mention a size. -/
def payFloor (io : PayIO) : Prop := ∃ q, q + 1 = io.2

/-- The total of `n` payments of `w j + 1`. -/
def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total w n + w n + 1

theorem pay_rows (wit : Nat → Nat → Nat) : ∀ (n o : Nat), rowsSat payGates wit n 0 o → total (fun j => wit j 0) n = o
  | 0, _, h => h
  | n + 1, o, ⟨m, h, g1, g2, _⟩ => by
    have ih := pay_rows wit n m h
    have g1 : VkRefinement.add m (wit n 0) = wit n 1 := g1
    have g2 : VkRefinement.add (wit n 1) 1 = o := g2
    rw [VaultFloor.add_eq] at g1 g2
    show total _ n + wit n 0 + 1 = o
    omega

/-- Payments of one lamport each satisfy the circuit of their number. -/
theorem pay_live (k : Nat) : ∃ wit, (payKey k).sat (k + 1, k + 1) wit := by
  refine ⟨fun j i => if i = 0 then 0 else j, rfl, ?_⟩
  have : ∀ n, rowsSat payGates (fun j i => if i = 0 then 0 else j) n 0 n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨n, ih, rfl, rfl, trivial⟩
  exact this (k + 1)

/-- The statement `goalE k` is the one about `payKey k`. -/
def payNames (key : Key PayIO (Nat → Nat → Nat)) (goal : Expr) : Prop := ∃ k, key = payKey k ∧ goal = goalE k

/-- **What a kernel proof says of a key**: read in a model that covers its sorts, `goalE k` puts the circuit within the floor. -/
theorem goal_floor {N k : Nat} (M : SetModel.{w} N) (p : Proved N (goalE k)) : FloorAdmits payFloor (payKey k) := by
  rintro ⟨n, o⟩ wit ⟨_, hs⟩
  exact goal_true M p (fun j => wit j 0) (total fun j => wit j 0) o (fun _ => rfl) (pay_rows wit (k + 1) o hs)

theorem goal_adequate (key : Key PayIO (Nat → Nat → Nat)) (goal : Expr) (h : payNames key goal) (p : Proved 3 goal) :
    FloorAdmits payFloor key := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact goal_floor KernelSets.threeUniverses p

/-- **Every size is admitted by one kernel proof.** -/
theorem every_size_admitted (k : Nat) : FloorAdmits payFloor (payKey k) := goal_adequate _ _ ⟨k, rfl, rfl⟩ (every_size_proved k)

/-- **An account of payments keeps its floor through any sequence of sizes**, with no hypothesis left. -/
theorem pay_upgrades_sound (k₀ : Nat) {es : List (Event PayIO (Nat → Nat → Nat))} {last : Key PayIO (Nat → Nat → Nat)}
    (run : Run 3 payNames (payKey k₀) es last) : FloorAdmits payFloor last ∧ ∀ io, .batch io ∈ es → payFloor io :=
  next_size_upgrade_sound goal_adequate (every_size_admitted k₀) run

/-- A run through the sizes `ks`: one batch of one-lamport payments after each upgrade. -/
def climb : List Nat → List (Event PayIO (Nat → Nat → Nat))
  | [] => []
  | k :: ks => climb ks ++ [.upgrade (payKey k) (goalE k) (shards k)] ++ [.batch (k + 1, k + 1)]

/-- **Such a run exists for every list of sizes**, the last one first. -/
theorem climb_run (k₀ : Nat) : ∀ ks : List Nat, Run 3 payNames (payKey k₀) (climb ks) (payKey (ks.headD k₀))
  | [] => .nil
  | k :: ks => .batch (.upgrade (climb_run k₀ ks) ⟨k, rfl, rfl⟩ (shards_linked k) (shards_proved k)
      ⟨⟨[allE], goalE k⟩, by simp [shards], rfl⟩) (pay_live k)

/-- From 2 payments, 4 gates, to 4, 8 and 16 payments. The proofs in it: three batches and nine shards. -/
theorem run_two_to_sixteen : Run 3 payNames (payKey 1) (climb [15, 7, 3]) (payKey 15) ∧ (payKey 1).gates = 4 ∧
    (payKey 15).gates = 32 ∧ proofCount (climb [15, 7, 3]) = 12 := ⟨climb_run 1 [15, 7, 3], rfl, rfl, rfl⟩

/-- **A key without upgrades does not grow**: no run under the key of `k + 1` payments alone settles a batch of another number, though
the circuit of that number has such a batch. -/
theorem fixed_key_cannot_grow {k k' : Nat} (h : k ≠ k') {es : List (Event PayIO (Nat → Nat → Nat))}
    {last : Key PayIO (Nat → Nat → Nat)} (run : Run 3 payNames (payKey k) es last) (fixed : ∀ key g ss, .upgrade key g ss ∉ es) :
    (∀ o, .batch (k' + 1, o) ∉ es) ∧ ∃ o wit, (payKey k').sat (k' + 1, o) wit := by
  refine ⟨fun o hm => ?_, _, pay_live k'⟩
  obtain ⟨_, e, _⟩ := (fixed_key run fixed).2 _ hm
  exact h (Nat.succ.inj e.symm)

/-- **Without the proof the floor is lost**: a key that accepts everything is outside it, so `goal_adequate` cannot hold for a naming
that ties such a key to a proved statement. -/
theorem unproved_key_breaks_floor : ¬ FloorAdmits payFloor (⟨0, fun _ _ => True⟩ : Key PayIO (Nat → Nat → Nat)) := fun h => by
  obtain ⟨q, e⟩ := h (0, 0) (fun _ _ => 0) trivial
  exact absurd e (Nat.succ_ne_zero q)

/-! ## The treasury's circuits -/

/-- The public statement `VaultAdmits` holds of circuits of different sizes at one floor: two payments of up to `8 u` lamports, and
sixteen of up to `u`. This is the statement the exporter proves in the kernel; its inductive types are outside `Teeth.E`,
so that a kernel proof of it implies it is not shown here. -/
theorem vault_two_to_sixteen (u : Nat) :
    let pay (s k : Nat) : CircuitDesc := .mk k (.cons (.mul (.lit (u + 1)) (.lit s) (.wit 0))
      (.cons (.add (.wit 1) (.wit 2) (.wit 0)) (.cons (.add .inp (.wit 1) .out) .nil)))
    VaultFloor.VaultAdmits (.mk (.mk (u + 1) 16) (pay 8 2)) ∧ VaultFloor.VaultAdmits (.mk (.mk (u + 1) 16) (pay 1 16)) :=
  ⟨VaultFloor.Proofs.split_admitted (u + 1) 8 2 16 ⟨u, rfl⟩ ⟨7, rfl⟩ ⟨1, rfl⟩ rfl,
    VaultFloor.Proofs.split_admitted (u + 1) 1 16 16 ⟨u, rfl⟩ ⟨0, rfl⟩ ⟨15, rfl⟩ rfl⟩

#assert_std_axioms next_size_upgrade_sound fixed_key nested_cost flat_cost folded_cost run_cost
  goal_floor goal_adequate every_size_admitted pay_upgrades_sound climb_run
  run_two_to_sixteen fixed_key_cannot_grow unproved_key_breaks_floor vault_two_to_sixteen

end PanZk.ZkLean.NextSizeUpgrade
