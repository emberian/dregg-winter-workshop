-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloor

/-!
# PanZk.ZkLean.ParetoRatchetFloor — an upgrade admitted because it does the same for less

`VaultAdmits` (`PanZk.ZkLean.VaultFloor`) admits a circuit that keeps a floor and can always pay. It says nothing of what the
circuit costs: one with ten times the rows is as admissible. The public statement here is about a circuit and its successor:

    Ratchets (Step.mk old new) := Same old new ∧ cost new < cost old ∧ steps new ≤ steps old ∧ reads new ≤ reads old

* `Same`: the two accept the same updates. The private wires are left out of the comparison, each side has its own: with them in
  it no circuit with fewer wires could be the same as another.
* `cost` is the constraint rows a prover commits for the gates, one for a product and two for a sum (`vk_refine::VkCost`; the
  row that fixes each distinct constant is not counted). `steps` is the gates evaluated over all rows, `reads` the private wires
  they read. All three are folds over the `CircuitDesc` whose satisfaction `Same` is about, so nothing can be claimed of one
  term and run on another.

`ratchet_chain_preserves_floor_and_drops_cost`: through any number of such upgrades a circuit admitted for a floor stays
admitted, accepts exactly the updates of the first one, never evaluates more gates or reads more wires, and costs at least one
row less for each upgrade. So there are at most `cost b₀` of them (`chain_length`). An admitted circuit is a verifier admitted for the
treasury's identity (`AgileVerifier.vault_admits_agile`), and its successor is one for every identity it was (`AgileVerifier.same_admits_agile`).

* `steps_ratchets`: a fixed amount paid in `k ≥ 2` rows becomes one row (`payVk u s k` to `payVk u (s * k) 1`); `fold_ratchets`: or
  any fewer rows. `pay_admitted`: the circuit with `k` rows is admitted for the floor of what it pays.
* `regress_weak`: the way back is the same circuit for more. It has a genuine proof of `WeakRatchets`, the statement without the
  costs, and none of `Ratchets` (`regress_not_ratchets`).
* `exit_lost_not_ratchets`: a successor that cannot pay from some count is refused whatever it costs; `dead_not_ratchets` is the
  cheapest such circuit.

As in `VaultFloor`, what is exported applies recursors directly, numbers of the statement are written by their bits, and the
lemmas of the namespace `Proofs` stay private.
-/

namespace PanZk.ZkLean.ParetoRatchetFloor

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement PanZk.ZkLean.VaultFloor

/-- A circuit and the one offered in its place. -/
inductive Step where
  | mk (old new : CircuitDesc)

noncomputable section

/-! ## The statement (public) -/

/-- The private wires a gate reads. -/
def wireReads (x : Wire) : Nat :=
  Wire.rec (motive := fun _ => Nat) Nat.zero Nat.zero (fun _ => Nat.succ Nat.zero) (fun _ => Nat.zero) x

def gateReads (g : Gate) : Nat :=
  Gate.rec (motive := fun _ => Nat) (fun a b c => add (add (wireReads a) (wireReads b)) (wireReads c))
    (fun a b c => add (add (wireReads a) (wireReads b)) (wireReads c)) g

/-- The constraint rows of a gate: one for a product, two for a sum. -/
def gateRows (g : Gate) : Nat :=
  Gate.rec (motive := fun _ => Nat) (fun _ _ _ => Nat.succ Nat.zero) (fun _ _ _ => Nat.succ (Nat.succ Nat.zero)) g

def gateSteps (g : Gate) : Nat :=
  Gate.rec (motive := fun _ => Nat) (fun _ _ _ => Nat.succ Nat.zero) (fun _ _ _ => Nat.succ Nat.zero) g

/-- The sum of `w` over the gates of a row. -/
def perRow (w : Gate → Nat) (gs : Gates) : Nat :=
  Gates.rec (motive := fun _ => Nat) Nat.zero (fun g _ r => add r (w g)) gs

/-- The sum of `w` over the gates of all rows. -/
def total (w : Gate → Nat) (vk : CircuitDesc) : Nat :=
  CircuitDesc.rec (motive := fun _ => Nat) (fun rows gs => mul (perRow w gs) rows) vk

def cost (vk : CircuitDesc) : Nat := total gateRows vk
def steps (vk : CircuitDesc) : Nat := total gateSteps vk
def reads (vk : CircuitDesc) : Nat := total gateReads vk

def Le (a b : Nat) : Prop := Exists (fun d : Nat => add a d = b)
def Lt (a b : Nat) : Prop := Exists (fun d : Nat => add a (Nat.succ d) = b)

/-- Every update of `a` is one of `b`. -/
def Within (a b : CircuitDesc) : Prop :=
  ∀ (i o : Nat) (w : Nat → Nat → Nat), CircuitSat a i o w → Exists (fun v : Nat → Nat → Nat => CircuitSat b i o v)

def Same (old new : CircuitDesc) : Prop := And (Within old new) (Within new old)

/-- **The public statement about a circuit and its successor.** -/
def Ratchets (s : Step) : Prop :=
  Step.rec (motive := fun _ => Prop)
    (fun old new => And (Same old new)
      (And (Lt (cost new) (cost old)) (And (Le (steps new) (steps old)) (Le (reads new) (reads old))))) s

/-- The statement without the costs. -/
def WeakRatchets (s : Step) : Prop := Step.rec (motive := fun _ => Prop) (fun old new => Same old new) s

end

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "uno" => num (Bits.b1 Bits.nil)

/-! ## The circuits (closed terms) -/

/-- One payment of exactly `u * s`: `u * s = w0`, `inp + w0 = out`. -/
local notation "payGates(" u ", " s ")" =>
  Gates.cons (Gate.mul (Wire.lit u) (Wire.lit s) (Wire.wit Z)) (Gates.cons (Gate.add Wire.inp (Wire.wit Z) Wire.out) Gates.nil)
/-- `k` payments of exactly `u * s`. -/
local notation "payVk(" u ", " s ", " k ")" => CircuitDesc.mk k payGates(u, s)

/-! ## The proofs (private) -/

namespace Proofs

open PanZk.ZkLean.VkRefinement.Proofs hiding trans symm
open PanZk.ZkLean.VaultFloor.Proofs

local notation "eqT" => PanZk.ZkLean.VkRefinement.Proofs.trans
local notation "eqS" => PanZk.ZkLean.VkRefinement.Proofs.symm

noncomputable section

/-- `k` payments of `u * s` release `u * s * k`. -/
theorem pay_total (u s i : Nat) (w : Nat → Nat → Nat) (k : Nat) :
    ∀ b, rowsSat payGates(u, s) w k i b → add i (mul (mul u s) k) = b :=
  Nat.rec (motive := fun k => ∀ b, rowsSat payGates(u, s) w k i b → add i (mul (mul u s) k) = b)
    (fun _ h => h)
    (fun k ih b h =>
      Exists.rec (motive := fun _ => add i (add (mul (mul u s) k) (mul u s)) = b)
        (fun n hn =>
          And.rec (motive := fun _ => add i (add (mul (mul u s) k) (mul u s)) = b)
            (fun h1 g =>
              And.rec (motive := fun _ => add i (add (mul (mul u s) k) (mul u s)) = b)
                (fun g1 g' =>
                  And.rec (motive := fun _ => add i (add (mul (mul u s) k) (mul u s)) = b)
                    (fun g2 _ =>
                      eqT (eqS (add_assoc i (mul (mul u s) k) (mul u s)))
                        (eqT (congrArg (fun t => add t (mul u s)) (ih n h1))
                          (eqT (congrArg (fun t => add n t) g1) g2)))
                    g')
                g)
            hn)
        h) k

/-- And they can. -/
theorem pay_runs (u s i : Nat) (k : Nat) :
    rowsSat payGates(u, s) (fun _ _ => mul u s) k i (add i (mul (mul u s) k)) :=
  Nat.rec (motive := fun k => rowsSat payGates(u, s) (fun _ _ => mul u s) k i (add i (mul (mul u s) k)))
    rfl
    (fun k ih =>
      Exists.intro (add i (mul (mul u s) k))
        (And.intro ih (And.intro rfl (And.intro (add_assoc i (mul (mul u s) k) (mul u s)) True.intro)))) k

/-- Payments of one total are the same updates. -/
theorem pay_within (u s k t l : Nat) (h : mul (mul u s) k = mul (mul u t) l) : Within payVk(u, s, k) payVk(u, t, l) :=
  fun i o w hs =>
    Exists.intro (fun _ _ => mul u t)
      (Eq.rec (motive := fun x _ => rowsSat payGates(u, t) (fun _ _ => mul u t) l i x) (pay_runs u t i l)
        (eqT (congrArg (fun x => add i x) (eqS h)) (pay_total u s i w k o hs)))

/-- `u * (s * k)`, once, is `u * s`, `k` times. -/
theorem one_row (u s k a : Nat) (h : mul s k = a) : mul (mul u s) k = mul (mul u a) uno :=
  eqT (mul_assoc u s k) (eqT (congrArg (fun t => mul u t) h) (eqS (zero_add (mul u a))))

/-- One row's worth and `j + 1` rows' worth are `j + 2` rows' worth. -/
theorem rows_split (g j : Nat) : add (mul g uno) (mul g (S j)) = mul g (S (S j)) :=
  eqT (congrArg (fun t => add t (mul g (S j))) (zero_add g)) (add_comm g (mul g (S j)))

theorem rows_le (g j k : Nat) (h : S (S j) = k) : Le (mul g uno) (mul g k) :=
  Exists.intro (mul g (S j)) (eqT (rows_split g j) (congrArg (fun t => mul g t) h))

/-- Strictly less when a row costs something. -/
theorem rows_lt (g j k : Nat) (h : S (S j) = k) : Lt (mul (S g) uno) (mul (S g) k) :=
  Exists.intro (add (mul (S g) j) g) (eqT (rows_split (S g) j) (congrArg (fun t => mul (S g) t) h))

/-- **A fixed amount paid in `k = j + 2` rows, paid in one.** -/
theorem steps_ratchets (u s j k a : Nat) (hk : S (S j) = k) (h : mul s k = a) :
    Ratchets (Step.mk payVk(u, s, k) payVk(u, a, uno)) :=
  And.intro
    (And.intro (pay_within u s k a uno (one_row u s k a h)) (pay_within u a uno s k (eqS (one_row u s k a h))))
    (And.intro (rows_lt (S (S Z)) j k hk) (And.intro (rows_le (S (S Z)) j k hk) (rows_le (S (S Z)) j k hk)))

/-- `l` rows' worth and `j + 1` more are `l + j + 1` rows' worth. -/
theorem more_rows (g l j k : Nat) (h : add l (S j) = k) : add (mul g l) (mul g (S j)) = mul g k :=
  eqT (eqS (mul_add g l (S j))) (congrArg (fun t => mul g t) h)

/-- **An amount paid in `k = l + j + 1` rows, paid in `l`.** -/
theorem fold_ratchets (u s k t l j a : Nat) (hk : add l (S j) = k) (hs : mul s k = a) (ht : mul t l = a) :
    Ratchets (Step.mk payVk(u, s, k) payVk(u, t, l)) :=
  have e : mul (mul u s) k = mul (mul u t) l :=
    eqT (mul_assoc u s k) (eqT (congrArg (fun x => mul u x) (eqT hs (eqS ht))) (eqS (mul_assoc u t l)))
  And.intro (And.intro (pay_within u s k t l e) (pay_within u t l s k (eqS e)))
    (And.intro (Exists.intro (add (mul (S (S (S Z))) j) (S (S Z))) (more_rows (S (S (S Z))) l j k hk))
      (And.intro (Exists.intro (mul (S (S Z)) (S j)) (more_rows (S (S Z)) l j k hk))
        (Exists.intro (mul (S (S Z)) (S j)) (more_rows (S (S Z)) l j k hk))))

/-- **Payments of one amount are admitted** for the floor of what they come to: what is paid is the cap, and it can be. -/
theorem pay_admitted (u s k c : Nat) (hu : Pos u) (hs : Pos s) (hk : Pos k) (h : mul s k = c) :
    VaultAdmits (Claim.mk (FloorSpec.mk u c) payVk(u, s, k)) :=
  have e : mul (mul u s) k = mul u c := eqT (mul_assoc u s k) (congrArg (fun x => mul u x) h)
  And.intro
    (fun i o w sat =>
      Exists.intro (mul (mul u s) k) (And.intro (pay_total u s i w k o sat) (Exists.intro Z e)))
    (fun i =>
      Exists.rec (motive := fun _ => Exists (fun w : Nat =>
          Exists (fun wit : Nat → Nat → Nat => CircuitSat payVk(u, s, k) i (add i (S w)) wit)))
        (fun m q => Exists.intro m (Exists.intro (fun _ _ => mul u s)
          (Eq.rec (motive := fun t _ => rowsSat payGates(u, s) (fun _ _ => mul u s) k i (add i t)) (pay_runs u s i k) (eqS q))))
        (pos_mul (mul u s) k (pos_mul u s hu hs) hk))

/-- **The way back** does the same. -/
theorem regress_weak (u s k a : Nat) (h : mul s k = a) : WeakRatchets (Step.mk payVk(u, a, uno) payVk(u, s, k)) :=
  And.intro (pay_within u a uno s k (eqS (one_row u s k a h))) (pay_within u s k a uno (one_row u s k a h))

end

end Proofs

#assert_std_axioms Proofs.steps_ratchets Proofs.fold_ratchets Proofs.pay_admitted Proofs.regress_weak

/-! ## What it means

Nothing from here on is exported. -/

/-- The updates a circuit accepts. -/
def Accepts (vk : CircuitDesc) (i o : Nat) : Prop := ∃ w, CircuitSat vk i o w

theorem same_iff {a b : CircuitDesc} : Same a b ↔ ∀ i o, Accepts a i o ↔ Accepts b i o :=
  ⟨fun h i o => ⟨fun ⟨w, hw⟩ => h.1 i o w hw, fun ⟨w, hw⟩ => h.2 i o w hw⟩,
    fun h => ⟨fun i o w hw => (h i o).1 ⟨w, hw⟩, fun i o w hw => (h i o).2 ⟨w, hw⟩⟩⟩

theorem le_iff {a b : Nat} : Le a b ↔ a ≤ b :=
  ⟨fun ⟨d, h⟩ => by rw [add_eq] at h; omega, fun h => ⟨b - a, by rw [add_eq]; omega⟩⟩

theorem lt_iff {a b : Nat} : Lt a b ↔ a < b :=
  ⟨fun ⟨d, h⟩ => by rw [add_eq] at h; omega, fun h => ⟨b - a - 1, by rw [add_eq]; omega⟩⟩

theorem ratchets_iff {old new : CircuitDesc} : Ratchets (.mk old new) ↔
    (∀ i o, Accepts old i o ↔ Accepts new i o) ∧ cost new < cost old ∧ steps new ≤ steps old ∧ reads new ≤ reads old := by
  show (Same old new ∧ Lt _ _ ∧ Le _ _ ∧ Le _ _) ↔ _
  rw [same_iff, lt_iff, le_iff, le_iff]

/-- `n` upgrades, each on a proof of `Ratchets`. -/
inductive Chain : Nat → CircuitDesc → CircuitDesc → Prop where
  | refl (b : CircuitDesc) : Chain 0 b b
  | step {n : Nat} {a b c : CircuitDesc} : Chain n a b → Ratchets (.mk b c) → Chain (n + 1) a c

/-- What a floor asks of a circuit it asks of the updates it accepts. -/
theorem admits_iff (f : FloorSpec) (vk : CircuitDesc) : VaultAdmits (.mk f vk) ↔
    (∀ i o, Accepts vk i o → Allows f i o) ∧ ∀ i, ∃ w, Accepts vk i (add i (Nat.succ w)) :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun i o ⟨w, hw⟩ => h1 i o w hw, h2⟩, fun ⟨h1, h2⟩ => ⟨fun i o w hw => h1 i o ⟨w, hw⟩, h2⟩⟩

/-- **Any run of ratchet upgrades** from a circuit admitted for a floor ends with one that is: it accepts the same updates, so it
releases no more than the floor allows and can pay from every count. It costs at least one row less for each upgrade, and
evaluates no more gates and reads no more wires than the first. -/
theorem ratchet_chain_preserves_floor_and_drops_cost {f : FloorSpec} {n : Nat} {b₀ bₖ : CircuitDesc}
    (h₀ : VaultAdmits (.mk f b₀)) (c : Chain n b₀ bₖ) :
    VaultAdmits (.mk f bₖ) ∧ (∀ i o, Accepts bₖ i o ↔ Accepts b₀ i o) ∧
      cost bₖ + n ≤ cost b₀ ∧ steps bₖ ≤ steps b₀ ∧ reads bₖ ≤ reads b₀ := by
  have key : (∀ i o, Accepts bₖ i o ↔ Accepts b₀ i o) ∧ cost bₖ + n ≤ cost b₀ ∧ steps bₖ ≤ steps b₀ ∧ reads bₖ ≤ reads b₀ := by
    clear h₀
    induction c with
    | refl => exact ⟨fun _ _ => Iff.rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | step _ h ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ratchets_iff.1 h
      obtain ⟨i1, i2, i3, i4⟩ := ih
      exact ⟨fun i o => (h1 i o).symm.trans (i1 i o), by omega, by omega, by omega⟩
  refine ⟨?_, key⟩
  rw [admits_iff] at h₀ ⊢
  exact ⟨fun i o h => h₀.1 i o ((key.1 i o).1 h), fun i => (h₀.2 i).imp fun w h => (key.1 i _).2 h⟩

/-- A circuit can be upgraded at most as many times as it has rows of cost. -/
theorem chain_length {n : Nat} {b₀ bₖ : CircuitDesc} (c : Chain n b₀ bₖ) : n ≤ cost b₀ := by
  suffices cost bₖ + n ≤ cost b₀ by omega
  induction c with
  | refl => exact Nat.le_refl _
  | step _ h ih => have := (ratchets_iff.1 h).2.1; omega

/-! ## What the statement refuses -/

theorem not_ratchets_of_cost {old new : CircuitDesc} (h : cost old ≤ cost new) : ¬ Ratchets (.mk old new) :=
  fun r => Nat.not_lt.2 h (ratchets_iff.1 r).2.1

theorem cost_pay (u s k : Nat) : cost payVk(u, s, k) = 3 * k := mul_eq 3 k

/-- Going back to more rows is refused, though the two do the same. -/
theorem regress_not_ratchets (u s a j : Nat) : ¬ Ratchets (.mk payVk(u, a, uno) payVk(u, s, j + 1)) :=
  not_ratchets_of_cost (by rw [cost_pay, cost_pay, show uno = 1 from rfl]; omega)

/-- A successor of a circuit that can always pay can always pay. -/
theorem exit_lost_not_ratchets {old new : CircuitDesc} (h : VaultLive old) (hn : ¬ VaultLive new) : ¬ Ratchets (.mk old new) :=
  fun r => hn fun i => (h i).imp fun _ hw => ((ratchets_iff.1 r).1 i _).1 hw

/-- `1 + 0 = 0`: two rows, and nothing satisfies them. -/
theorem dead_not_ratchets {old : CircuitDesc} (h : VaultLive old) :
    ¬ Ratchets (.mk old (.mk uno (.cons (.add (.lit uno) (.lit (num .nil)) (.lit (num .nil))) .nil))) :=
  exit_lost_not_ratchets h dead_not_live

/-- One that may release an amount the old one does not is refused, cheaper or not. -/
theorem more_not_ratchets {old new : CircuitDesc} {i o : Nat} (h : Accepts new i o) (hn : ¬ Accepts old i o) :
    ¬ Ratchets (.mk old new) := fun r => hn (((ratchets_iff.1 r).1 i o).2 h)

/-- Eight rows of payments become one, which is admitted for the floor of the eight. -/
example (u : Nat) : VaultAdmits (.mk (.mk (u + 1) 8) payVk(u + 1, 8, uno)) ∧ cost payVk(u + 1, 8, uno) + 1 ≤ cost payVk(u + 1, 1, 8) := by
  have c : Chain 1 payVk(u + 1, 1, 8) payVk(u + 1, 8, uno) :=
    .step (.refl _) (Proofs.steps_ratchets (u + 1) 1 6 8 8 rfl rfl)
  have h₀ : VaultAdmits (.mk (.mk (u + 1) 8) payVk(u + 1, 1, 8)) := by
    rw [admits_iff]
    refine ⟨fun i o ⟨w, hw⟩ => ?_, fun i => ⟨(u + 1) * 8 - 1, fun _ _ => mul (u + 1) 1, ?_⟩⟩
    · have := Proofs.pay_total (u + 1) 1 i w 8 o hw
      rw [add_eq, mul_eq, mul_eq] at this
      exact allows_iff.2 (by omega)
    · have := Proofs.pay_runs (u + 1) 1 i 8
      rw [show mul (mul (u + 1) 1) 8 = Nat.succ ((u + 1) * 8 - 1) by rw [mul_eq, mul_eq]; omega] at this
      exact this
  exact ⟨(ratchet_chain_preserves_floor_and_drops_cost h₀ c).1, (ratchet_chain_preserves_floor_and_drops_cost h₀ c).2.2.1⟩

#assert_std_axioms ratchets_iff ratchet_chain_preserves_floor_and_drops_cost chain_length regress_not_ratchets
  exit_lost_not_ratchets dead_not_ratchets more_not_ratchets

end PanZk.ZkLean.ParetoRatchetFloor
