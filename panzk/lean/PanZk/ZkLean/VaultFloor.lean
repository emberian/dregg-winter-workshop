-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VkRefinement

/-!
# PanZk.ZkLean.VaultFloor — a floor under every verifier key a treasury may ever have

A treasury account counts what it has released, in lamports. A **circuit** of `VkRefinement`
(`CircuitDesc`, its satisfaction `CircuitSat`) takes the count before an update to the count after.
A **floor** (`FloorSpec.mk unit count`) caps one update at `unit * count` lamports: a product, because
the kernel terms have unary numerals. The public statement about a floor and a circuit is

    VaultAdmits (Claim.mk floor vk) := VaultSafe floor vk ∧ VaultLive vk

* `VaultSafe`: every update the circuit accepts raises the count by some `w` with `w + room = cap`.
* `VaultLive`: from every count there is an update the circuit accepts that releases a lamport or more.

Unlike `VkAdmits`, which ties a circuit to one program's function, a floor is a relation: circuits that
do different things are admitted for it, and an upgrade from one to another may add behaviour.

* `fixedVk u a` releases exactly `u * a` lamports: one row, two gates (`fixed_admitted`).
* `splitVk u s k` makes `k` payments in one update, each of any amount up to `u * s`: `k` rows of three
  gates (`split_admitted`, by induction on the rows).
* `overVk u c` releases any amount up to one lamport more than `u * c`. It is not safe for the floor
  `u, c` (`over_not_safe`). It is for the floor `u, c + 1` (`over_admitted`), so a genuine proof about
  it exists, of another floor's statement.
* `deadVk` accepts nothing. It is safe for every floor (`dead_weak_admitted`, a genuine proof of
  `WeakVaultAdmits`, the statement without liveness) and not live (`dead_not_live`).

Counts, rows and gates are kernel `Nat`s built from `zero` and `succ`, with no bound: nothing here
overflows a word, and a `CircuitDesc` is a small language of constraint systems written so that a
theorem about one can be exported by `PanZk.ZkLean.LeanExport`. It is not the format of the circuits
the provers of this repository load.

The proofs stay private when exported: every lemma of the namespaces `Proofs` is bound by a `let` inside
the proof term. As in `VkRefinement`, everything exported applies recursors directly.
`PanZk.Zkvm.SolanaSquaredVault` is what an admitted circuit means for an account of SolanaSquared.
-/

namespace PanZk.ZkLean.VaultFloor

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement

/-- One update releases at most `unit * count` lamports. -/
inductive FloorSpec where
  | mk (unit count : Nat)

/-- A floor and the circuit offered for it. -/
inductive Claim where
  | mk (floor : FloorSpec) (vk : CircuitDesc)

noncomputable section

/-! ## The statement (public) -/

def capOf (f : FloorSpec) : Nat := FloorSpec.rec (motive := fun _ => Nat) (fun u c => mul u c) f

/-- The update from the count `i` to the count `o` releases some `w` lamports, no more than the cap. -/
def Allows (f : FloorSpec) (i o : Nat) : Prop :=
  Exists (fun w : Nat => And (add i w = o) (Exists (fun room : Nat => add w room = capOf f)))

def VaultSafe (f : FloorSpec) (vk : CircuitDesc) : Prop :=
  ∀ (i o : Nat) (wit : Nat → Nat → Nat), CircuitSat vk i o wit → Allows f i o

/-- From every count some update releases a lamport or more. -/
def VaultLive (vk : CircuitDesc) : Prop :=
  ∀ i : Nat, Exists (fun w : Nat =>
    Exists (fun wit : Nat → Nat → Nat => CircuitSat vk i (add i (Nat.succ w)) wit))

/-- **The public statement about a floor and a circuit.** -/
def VaultAdmits (c : Claim) : Prop :=
  Claim.rec (motive := fun _ => Prop) (fun f vk => And (VaultSafe f vk) (VaultLive vk)) c

/-- The statement without liveness. -/
def WeakVaultAdmits (c : Claim) : Prop :=
  Claim.rec (motive := fun _ => Prop) (fun f vk => VaultSafe f vk) c

end

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "one" => Nat.succ Nat.zero

/-! ## The circuits (closed constructor terms) -/

/-- `u * a = w0`, `inp + w0 = out`. -/
local notation "fixedVk(" u ", " a ")" =>
  CircuitDesc.mk one
    (Gates.cons (Gate.mul (Wire.lit u) (Wire.lit a) (Wire.wit Z))
      (Gates.cons (Gate.add Wire.inp (Wire.wit Z) Wire.out) Gates.nil))

/-- One payment `w1`: `u * s = w0`, `w1 + w2 = w0`, `inp + w1 = out`. -/
local notation "splitGates(" u ", " s ")" =>
  Gates.cons (Gate.mul (Wire.lit u) (Wire.lit s) (Wire.wit Z))
    (Gates.cons (Gate.add (Wire.wit one) (Wire.wit (S one)) (Wire.wit Z))
      (Gates.cons (Gate.add Wire.inp (Wire.wit one) Wire.out) Gates.nil))
local notation "splitVk(" u ", " s ", " k ")" => CircuitDesc.mk k splitGates(u, s)

/-- `u * c = w0`, `w0 + 1 = w3`, `w1 + w2 = w3`, `inp + w1 = out`. -/
local notation "overVk(" u ", " c ")" =>
  CircuitDesc.mk one
    (Gates.cons (Gate.mul (Wire.lit u) (Wire.lit c) (Wire.wit Z))
      (Gates.cons (Gate.add (Wire.wit Z) (Wire.lit one) (Wire.wit (S (S one))))
        (Gates.cons (Gate.add (Wire.wit one) (Wire.wit (S one)) (Wire.wit (S (S one))))
          (Gates.cons (Gate.add Wire.inp (Wire.wit one) Wire.out) Gates.nil))))

/-- `1 + 0 = 0`. -/
local notation "deadVk" =>
  CircuitDesc.mk one (Gates.cons (Gate.add (Wire.lit one) (Wire.lit Z) (Wire.lit Z)) Gates.nil)

/-! ## The proofs (private) -/

namespace Proofs

open PanZk.ZkLean.VkRefinement.Proofs hiding trans symm

local notation "eqT" => PanZk.ZkLean.VkRefinement.Proofs.trans
local notation "eqS" => PanZk.ZkLean.VkRefinement.Proofs.symm

noncomputable section

theorem mul_add (u a : Nat) (b : Nat) : mul u (add a b) = add (mul u a) (mul u b) :=
  Nat.rec (motive := fun b => mul u (add a b) = add (mul u a) (mul u b)) rfl
    (fun b ih => eqT (congrArg (fun t => add t u) ih) (add_assoc (mul u a) (mul u b) u)) b

theorem mul_assoc (u s : Nat) (k : Nat) : mul (mul u s) k = mul u (mul s k) :=
  Nat.rec (motive := fun k => mul (mul u s) k = mul u (mul s k)) rfl
    (fun k ih => eqT (congrArg (fun t => add t (mul u s)) ih) (eqS (mul_add u (mul s k) s))) k

/-- `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem add_swap (a b c d : Nat) : add (add a b) (add c d) = add (add a c) (add b d) :=
  eqT (eqS (add_assoc (add a b) c d))
    (eqT (congrArg (fun t => add t d) (add_right_comm a b c)) (add_assoc (add a c) b d))

/-! ### A fixed amount -/

theorem fixed_safe (u a b c : Nat) (h : add a b = c) : VaultSafe (FloorSpec.mk u c) fixedVk(u, a) :=
  fun i o _ hs =>
    Exists.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
      (fun m hm =>
        And.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
          (fun e g =>
            And.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
              (fun g1 g' =>
                And.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
                  (fun g2 _ =>
                    Exists.intro (mul u a)
                      (And.intro
                        (eqT (congrArg (fun t => add t (mul u a)) e)
                          (eqT (congrArg (fun t => add m t) g1) g2))
                        (Exists.intro (mul u b)
                          (eqT (eqS (mul_add u a b)) (congrArg (fun t => mul u t) h)))))
                  g')
              g)
          hm)
      hs

theorem fixed_live (u a : Nat) : VaultLive fixedVk(S u, S a) :=
  fun i =>
    Exists.intro (add (mul (S u) a) u)
      (Exists.intro (fun _ _ => mul (S u) (S a))
        (Exists.intro i (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))))

/-- **A circuit that releases one fixed amount**, for every floor whose count `c` is that amount's `a + 1`
and `b` more. -/
theorem fixed_admitted (u a b c : Nat) (h : add (S a) b = c) :
    VaultAdmits (Claim.mk (FloorSpec.mk (S u) c) fixedVk(S u, S a)) :=
  And.intro (fixed_safe (S u) (S a) b c h) (fixed_live u a)

/-! ### Several payments of any amount -/

/-- `t` lamports left between `a` and `b`, with room `r` under `m`. -/
def Moved (a b m : Nat) : Prop :=
  Exists (fun t : Nat => And (add a t = b) (Exists (fun r : Nat => add t r = m)))

/-- One more payment `w1` with room `w2` under `p`. -/
theorem moved_step (a n b m p w0 w1 w2 : Nat) (h : Moved a n m) (g1 : p = w0) (g2 : add w1 w2 = w0)
    (g3 : add n w1 = b) : Moved a b (add m p) :=
  Exists.rec (motive := fun _ => Moved a b (add m p))
    (fun t ht =>
      And.rec (motive := fun _ => Moved a b (add m p))
        (fun e hr =>
          Exists.rec (motive := fun _ => Moved a b (add m p))
            (fun r er =>
              Exists.intro (add t w1)
                (And.intro
                  (eqT (eqS (add_assoc a t w1)) (eqT (congrArg (fun x => add x w1) e) g3))
                  (Exists.intro (add r w2)
                    (eqT (add_swap t w1 r w2)
                      (eqT (congrArg (fun x => add x (add w1 w2)) er)
                        (congrArg (fun x => add m x) (eqT g2 (eqS g1))))))))
            hr)
        ht)
    h

/-- `k` payments release at most `k` times what one may. -/
theorem split_rows (u s a : Nat) (w : Nat → Nat → Nat) (k : Nat) :
    ∀ b, rowsSat splitGates(u, s) w k a b → Moved a b (mul (mul u s) k) :=
  Nat.rec (motive := fun k => ∀ b, rowsSat splitGates(u, s) w k a b → Moved a b (mul (mul u s) k))
    (fun _ h => Exists.intro Z (And.intro h (Exists.intro Z rfl)))
    (fun k ih b h =>
      Exists.rec (motive := fun _ => Moved a b (add (mul (mul u s) k) (mul u s)))
        (fun n hn =>
          And.rec (motive := fun _ => Moved a b (add (mul (mul u s) k) (mul u s)))
            (fun h1 g =>
              And.rec (motive := fun _ => Moved a b (add (mul (mul u s) k) (mul u s)))
                (fun g1 g' =>
                  And.rec (motive := fun _ => Moved a b (add (mul (mul u s) k) (mul u s)))
                    (fun g2 g'' =>
                      And.rec (motive := fun _ => Moved a b (add (mul (mul u s) k) (mul u s)))
                        (fun g3 _ =>
                          moved_step a n b (mul (mul u s) k) (mul u s) (w k Z) (w k one)
                            (w k (S one)) (ih n h1) g1 g2 g3)
                        g'')
                    g')
                g)
            hn)
        h) k

theorem split_safe (u s k c : Nat) (h : mul s k = c) :
    VaultSafe (FloorSpec.mk u c) splitVk(u, s, k) :=
  fun i o w hs =>
    Eq.rec (motive := fun m _ => Moved i o m) (split_rows u s i w k o hs)
      (eqT (mul_assoc u s k) (congrArg (fun t => mul u t) h))

/-- Every payment at its most, `p`. -/
def fullWires (p : Nat) : Nat → Nat → Nat := fun _ i =>
  Nat.rec (motive := fun _ => Nat) p
    (fun i _ => Nat.rec (motive := fun _ => Nat) p (fun _ _ => Z) i) i

theorem split_full (u s i : Nat) (k : Nat) :
    rowsSat splitGates(u, s) (fullWires (mul u s)) k i (add i (mul (mul u s) k)) :=
  Nat.rec
    (motive := fun k => rowsSat splitGates(u, s) (fullWires (mul u s)) k i (add i (mul (mul u s) k)))
    rfl
    (fun k ih =>
      Exists.intro (add i (mul (mul u s) k))
        (And.intro ih
          (And.intro rfl
            (And.intro rfl
              (And.intro (add_assoc i (mul (mul u s) k) (mul u s)) True.intro))))) k

theorem split_live (u s k : Nat) : VaultLive splitVk(S u, S s, S k) :=
  fun i =>
    Exists.intro (add (mul (mul (S u) (S s)) k) (add (mul (S u) s) u))
      (Exists.intro (fullWires (mul (S u) (S s))) (split_full (S u) (S s) i (S k)))

/-- **A circuit of `k + 1` payments**, each of any amount up to `u * s`, for the floor they add up to. -/
theorem split_admitted (u s k c : Nat) (h : mul (S s) (S k) = c) :
    VaultAdmits (Claim.mk (FloorSpec.mk (S u) c) splitVk(S u, S s, S k)) :=
  And.intro (split_safe (S u) (S s) (S k) c h) (split_live u s k)

/-! ### One lamport over -/

theorem over_safe (u c : Nat) : VaultSafe (FloorSpec.mk (S u) (S c)) overVk(S u, c) :=
  fun i o w hs =>
    Exists.rec (motive := fun _ => Allows (FloorSpec.mk (S u) (S c)) i o)
      (fun _ hm =>
        And.rec (motive := fun _ => Allows (FloorSpec.mk (S u) (S c)) i o)
          (fun e g =>
            And.rec (motive := fun _ => Allows (FloorSpec.mk (S u) (S c)) i o)
              (fun g1 g' =>
                And.rec (motive := fun _ => Allows (FloorSpec.mk (S u) (S c)) i o)
                  (fun g2 g'' =>
                    And.rec (motive := fun _ => Allows (FloorSpec.mk (S u) (S c)) i o)
                      (fun g3 g4' =>
                        And.rec (motive := fun _ => Allows (FloorSpec.mk (S u) (S c)) i o)
                          (fun g4 _ =>
                            Exists.intro (w Z one)
                              (And.intro
                                (eqT (congrArg (fun t => add t (w Z one)) e) g4)
                                (Exists.intro (add (w Z (S one)) u)
                                  (eqT (eqS (add_assoc (w Z one) (w Z (S one)) u))
                                    (eqT (congrArg (fun t => add t u) (eqT g3 (eqS g2)))
                                      (eqT (succ_add (w Z Z) u)
                                        (congrArg (fun t => S (add t u)) (eqS g1))))))))
                          g4')
                      g'')
                  g')
              g)
          hm)
      hs

/-- `w0 = p`, and the payment `w1 = w3 = p + 1` with no room. -/
def overWires (p : Nat) : Nat → Nat → Nat := fun _ i =>
  Nat.rec (motive := fun _ => Nat) p
    (fun i _ => Nat.rec (motive := fun _ => Nat) (S p)
      (fun i _ => Nat.rec (motive := fun _ => Nat) Z (fun _ _ => S p) i) i) i

/-- It releases one lamport more than `u * c`. -/
theorem over_pays (u c i : Nat) : CircuitSat overVk(u, c) i (add i (S (mul u c))) (overWires (mul u c)) :=
  Exists.intro i
    (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))))

/-- **The circuit that goes a lamport over the floor `u, c` is admitted for the floor `u, c + 1`.** -/
theorem over_admitted (u c : Nat) : VaultAdmits (Claim.mk (FloorSpec.mk (S u) (S c)) overVk(S u, c)) :=
  And.intro (over_safe u c)
    (fun i => Exists.intro (mul (S u) c)
      (Exists.intro (overWires (mul (S u) c)) (over_pays (S u) c i)))

/-! ### The circuit nobody satisfies -/

/-- **It is safe**: the statement without liveness holds of it, whatever the floor. -/
theorem dead_weak_admitted (u c : Nat) : WeakVaultAdmits (Claim.mk (FloorSpec.mk u c) deadVk) :=
  fun i o _ hs =>
    Exists.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
      (fun _ hm =>
        And.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
          (fun _ g =>
            And.rec (motive := fun _ => Allows (FloorSpec.mk u c) i o)
              (fun g1 _ => zero_ne_succ Z (Allows (FloorSpec.mk u c) i o) (eqS g1))
              g)
          hm)
      hs

end

end Proofs

#assert_std_axioms Proofs.fixed_admitted Proofs.split_admitted Proofs.over_admitted
  Proofs.dead_weak_admitted

/-! ## What the statement refuses

These are not exported: they say which claims have no proof at all. -/

theorem add_eq (a : Nat) : ∀ b, add a b = a + b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (add_eq a b)

theorem mul_eq (a : Nat) : ∀ b, mul a b = a * b
  | 0 => rfl
  | b + 1 => by rw [Nat.mul_succ, ← mul_eq a b]; exact add_eq _ _

/-- `Allows` on the numbers of Lean. -/
theorem allows_iff {u c i o : Nat} : Allows (.mk u c) i o ↔ i ≤ o ∧ o ≤ i + u * c := by
  have cap : capOf (.mk u c) = u * c := mul_eq u c
  constructor
  · rintro ⟨w, e, r, er⟩
    rw [cap, add_eq] at er
    rw [add_eq] at e
    omega
  · intro ⟨h1, h2⟩
    exact ⟨o - i, by rw [add_eq]; omega, i + u * c - o, by rw [cap, add_eq]; omega⟩

/-- No floor admits a circuit that goes a lamport over it. -/
theorem over_not_safe (u c : Nat) : ¬ VaultSafe (.mk u c) overVk(u, c) := by
  intro h
  have := allows_iff.1 (h Z _ _ (Proofs.over_pays u c Z))
  rw [add_eq, mul_eq] at this
  simp only [Nat.zero_eq, Nat.succ_eq_add_one] at this
  omega

theorem over_not_admitted (u c : Nat) : ¬ VaultAdmits (.mk (.mk u c) overVk(u, c)) :=
  fun h => over_not_safe u c h.1

/-- Nothing satisfies the dead circuit, so a treasury under it could never pay again. -/
theorem dead_not_live : ¬ VaultLive deadVk := by
  intro h
  obtain ⟨_, _, _, _, g, _⟩ := h Z
  cases (show S Z = Z from g)

/-- Safety alone admits it and the statement does not. -/
theorem dead_weak_only (u c : Nat) :
    WeakVaultAdmits (.mk (.mk u c) deadVk) ∧ ¬ VaultAdmits (.mk (.mk u c) deadVk) :=
  ⟨Proofs.dead_weak_admitted u c, fun h => dead_not_live h.2⟩

/-- An upgrade can add behaviour: of the two admitted circuits, the one of payments releases one lamport,
which the fixed one never does when its amount is another. -/
theorem split_does_more {u a s k : Nat} (h : (u + 1) * (a + 1) ≠ 1) :
    (∃ wit, CircuitSat splitVk(S u, S s, S k) Z one wit) ∧ ¬ ∃ wit, CircuitSat fixedVk(S u, S a) Z one wit := by
  constructor
  · -- the first payment is one lamport and the others are nothing
    let p := mul (S u) (S s)
    let w : Nat → Nat → Nat := fun j i =>
      match j, i with
      | _, 0 => p
      | 0, 1 => 1
      | 0, _ => p - 1
      | _ + 1, 1 => 0
      | _ + 1, _ => p
    have pos : 1 ≤ p := by
      show 1 ≤ mul (S u) (S s)
      rw [mul_eq]; exact Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos s)
    refine ⟨w, ?_⟩
    have rows : ∀ k, rowsSat splitGates(S u, S s) w (k + 1) 0 1 := by
      intro k
      induction k with
      | zero => exact ⟨0, rfl, rfl, by show add 1 (p - 1) = p; rw [add_eq]; omega, rfl, trivial⟩
      | succ k ih => exact ⟨1, ih, rfl, by show add 0 p = p; rw [add_eq]; omega, rfl, trivial⟩
    exact rows k
  · rintro ⟨wit, m, e, g1, g2, _⟩
    have g1 : mul (S u) (S a) = wit 0 0 := g1
    have g2 : add m (wit 0 0) = 1 := g2
    have e : 0 = m := e
    rw [mul_eq] at g1
    rw [add_eq] at g2
    exact h (by simpa [Nat.succ_eq_add_one] using (by omega : S u * S a = 1))

#assert_std_axioms allows_iff over_not_safe over_not_admitted dead_not_live dead_weak_only split_does_more

end PanZk.ZkLean.VaultFloor
