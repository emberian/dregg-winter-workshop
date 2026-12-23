-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelReps
import PanZk.ZkLean.VaultFloorEnv

/-!
# PanZk.ZkLean.VaultFloorValues — what the constants of `VaultAdmits`' environment stand for in a set model

The inductive types of the statement (`FloorSpec`, `Wire`, `Gate`,
`Gates`, `CircuitDesc`, `Claim`, `Bits` and `Nat`) are countable, so each is the set of numbers, by a code that every number is of one term
(`Rep`). A constructor denotes Lean's, a definition denotes the Lean definition it was exported from, and a recursor computes as Lean's does.
`FloorSpec`, `CircuitDesc` and `Claim` have projections (`Vals.fld`), and those of `And` are proofs. `PanZk.ZkLean.VaultFloorModel` proves that all this is what the declarations say.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelModel PanZk.ZkLean.VaultFloorEnv
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc add mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim Bits num capOf Allows VaultSafe VaultLive VaultAdmits)

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## Codes -/

/-- `2 ^ a * (2 * b + 1) - 1`: every number is of one pair. -/
def pr : Nat → Nat → Nat
  | 0, b => 2 * b
  | a + 1, b => 2 * pr a b + 1

def unpr (n : Nat) : Nat × Nat :=
  if h : n % 2 = 0 then (0, n / 2) else
    have : n / 2 < n := by omega
    ((unpr (n / 2)).1 + 1, (unpr (n / 2)).2)

theorem unpr_pr : ∀ a b, unpr (pr a b) = (a, b)
  | 0, b => by rw [pr, unpr]; simp
  | a + 1, b => by
    have h : (2 * pr a b + 1) / 2 = pr a b := by omega
    rw [pr, unpr, dite_eq_right (by omega), h, unpr_pr a b]

theorem pr_unpr (n : Nat) : pr (unpr n).1 (unpr n).2 = n := by
  rw [unpr]
  split
  · show 2 * (n / 2) = n; omega
  · have : n / 2 < n := by omega
    show 2 * pr (unpr (n / 2)).1 (unpr (n / 2)).2 + 1 = n
    rw [pr_unpr (n / 2)]; omega
termination_by n

theorem unpr_le (n : Nat) : (unpr n).2 ≤ n := by
  rw [unpr]
  split
  · show n / 2 ≤ n; omega
  · have : n / 2 < n := by omega
    have := unpr_le (n / 2)
    show (unpr (n / 2)).2 ≤ n
    omega
termination_by n

def wireCode : Wire → Nat
  | .inp => 0
  | .out => 1
  | .wit i => 2 * i + 2
  | .lit n => 2 * n + 3

def wireOf : Nat → Wire
  | 0 => .inp
  | 1 => .out
  | n + 2 => if n % 2 = 0 then .wit (n / 2) else .lit (n / 2)

theorem wireOf_code (x : Wire) : wireOf (wireCode x) = x := by
  cases x with
  | inp => rfl
  | out => rfl
  | wit i => show (if 2 * i % 2 = 0 then Wire.wit (2 * i / 2) else _) = _; rw [ite_eq_left (by omega)]; congr 1; omega
  | lit n => show (if (2 * n + 1) % 2 = 0 then _ else Wire.lit ((2 * n + 1) / 2)) = _; rw [ite_eq_right (by omega)]; congr 1; omega

theorem wireCode_of : ∀ n, wireCode (wireOf n) = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [wireOf]; split
    · show 2 * (n / 2) + 2 = _; omega
    · show 2 * (n / 2) + 3 = _; omega

def gateCode : Gate → Nat
  | .mul a b c => 2 * pr (wireCode a) (pr (wireCode b) (wireCode c))
  | .add a b c => 2 * pr (wireCode a) (pr (wireCode b) (wireCode c)) + 1

/-- The gate of kind `k` on the coded wires. -/
def gateAt (k : Nat) (q : Nat × Nat) : Gate :=
  match k with
  | 0 => .mul (wireOf q.1) (wireOf (unpr q.2).1) (wireOf (unpr q.2).2)
  | _ => .add (wireOf q.1) (wireOf (unpr q.2).1) (wireOf (unpr q.2).2)

def gateOf (n : Nat) : Gate := gateAt (n % 2) (unpr (n / 2))

theorem gateOf_even (x : Nat) : gateOf (2 * x) = gateAt 0 (unpr x) := by
  rw [gateOf, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega]

theorem gateOf_odd (x : Nat) : gateOf (2 * x + 1) = gateAt 1 (unpr x) := by
  rw [gateOf, show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega]

theorem gateOf_code (g : Gate) : gateOf (gateCode g) = g := by
  cases g with
  | mul a b c => rw [gateCode, gateOf_even]; simp only [gateAt, unpr_pr, wireOf_code]
  | add a b c => rw [gateCode, gateOf_odd]; simp only [gateAt, unpr_pr, wireOf_code]

theorem gateCode_of (n : Nat) : gateCode (gateOf n) = n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨x, rfl⟩ : ∃ x, n = 2 * x := ⟨n / 2, by omega⟩
    rw [gateOf_even]; simp only [gateAt, gateCode, wireCode_of, pr_unpr]
  · obtain ⟨x, rfl⟩ : ∃ x, n = 2 * x + 1 := ⟨n / 2, by omega⟩
    rw [gateOf_odd]; simp only [gateAt, gateCode, wireCode_of, pr_unpr]

def bitsCode : Bits → Nat
  | .nil => 0
  | .b0 b => 2 * bitsCode b + 1
  | .b1 b => 2 * bitsCode b + 2

def bitsAt : Nat → Bits
  | 0 => .nil
  | n + 1 => if n % 2 = 0 then .b0 (bitsAt (n / 2)) else .b1 (bitsAt (n / 2))

theorem bitsAt_code : ∀ b, bitsAt (bitsCode b) = b
  | .nil => by rw [bitsCode, bitsAt]
  | .b0 b => by
    rw [bitsCode, bitsAt, ite_eq_left (by omega), show 2 * bitsCode b / 2 = bitsCode b by omega, bitsAt_code b]
  | .b1 b => by
    rw [bitsCode, show 2 * bitsCode b + 2 = (2 * bitsCode b + 1) + 1 from rfl, bitsAt, ite_eq_right (by omega),
      show (2 * bitsCode b + 1) / 2 = bitsCode b by omega, bitsAt_code b]

theorem bitsCode_at (n : Nat) : bitsCode (bitsAt n) = n := by
  match n with
  | 0 => rw [bitsAt, bitsCode]
  | n + 1 =>
    have ih := bitsCode_at (n / 2)
    rw [bitsAt]
    split
    · rw [bitsCode, ih]; omega
    · rw [bitsCode, ih]; omega
termination_by n

def gatesCode : Gates → Nat
  | .nil => 0
  | .cons g gs => pr (gateCode g) (gatesCode gs) + 1

def gatesOf : Nat → Gates
  | 0 => .nil
  | n + 1 =>
    have : (unpr n).2 < n + 1 := Nat.lt_succ_of_le (unpr_le n)
    .cons (gateOf (unpr n).1) (gatesOf (unpr n).2)

theorem gatesOf_code : ∀ gs, gatesOf (gatesCode gs) = gs
  | .nil => by rw [gatesCode, gatesOf]
  | .cons g gs => by rw [gatesCode, gatesOf, unpr_pr, gateOf_code, gatesOf_code gs]

theorem gatesCode_of (n : Nat) : gatesCode (gatesOf n) = n := by
  match n with
  | 0 => rw [gatesOf, gatesCode]
  | n + 1 =>
    have : (unpr n).2 < n + 1 := Nat.lt_succ_of_le (unpr_le n)
    rw [gatesOf, gatesCode, gateCode_of, gatesCode_of (unpr n).2, pr_unpr]
termination_by n

noncomputable instance : Rep M Wire := .coded wireCode wireOf wireOf_code wireCode_of
noncomputable instance : Rep M Gate := .coded gateCode gateOf gateOf_code gateCode_of
noncomputable instance : Rep M Gates := .coded gatesCode gatesOf gatesOf_code gatesCode_of
noncomputable instance : Rep M Bits := .coded bitsCode bitsAt bitsAt_code bitsCode_at

/-- `T` is the pairs of an `A` and a `B`. -/
class Pair (A B : outParam Type) (T : Type) where
  pair : A → B → T
  fst : T → A
  snd : T → B
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  eta : ∀ t, pair (fst t) (snd t) = t

instance : Pair Nat Nat FloorSpec := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩
instance : Pair Nat Gates CircuitDesc := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩
instance : Pair FloorSpec CircuitDesc Claim := ⟨.mk, fun | .mk a _ => a, fun | .mk _ b => b, fun _ _ => rfl, fun _ _ => rfl, fun | .mk _ _ => rfl⟩

/-- A pair of coded types is coded. -/
@[reducible] noncomputable def pairRep {A B T : Type} [Pair A B T] (ea : A → Nat) (da : Nat → A) (eb : B → Nat) (db : Nat → B)
    (h1 : ∀ a, da (ea a) = a) (h2 : ∀ n, ea (da n) = n) (h3 : ∀ b, db (eb b) = b) (h4 : ∀ n, eb (db n) = n) : Rep M T :=
  .coded (fun t => pr (ea (Pair.fst t)) (eb (Pair.snd t))) (fun n => Pair.pair (da (unpr n).1) (db (unpr n).2))
    (fun t => by simp only [unpr_pr, h1, h3, Pair.eta]) (fun n => by simp only [Pair.fst_pair, Pair.snd_pair, h2, h4, pr_unpr])

def floorCode : FloorSpec → Nat := fun t => pr (id (Pair.fst t)) (id (Pair.snd t))
def floorOf (n : Nat) : FloorSpec := Pair.pair (id (unpr n).1) (id (unpr n).2)
def circuitCode : CircuitDesc → Nat := fun t => pr (id (Pair.fst t)) (gatesCode (Pair.snd t))
def circuitOf (n : Nat) : CircuitDesc := Pair.pair (id (unpr n).1) (gatesOf (unpr n).2)

noncomputable instance : Rep M FloorSpec := pairRep id id id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
noncomputable instance : Rep M CircuitDesc := pairRep id id gatesCode gatesOf (fun _ => rfl) (fun _ => rfl) gatesOf_code gatesCode_of
noncomputable instance : Rep M Claim := pairRep floorCode floorOf circuitCode circuitOf
  (fun t => by simp only [floorOf, floorCode, unpr_pr, id, Pair.eta]) (fun n => by simp only [floorOf, floorCode, id, Pair.fst_pair, Pair.snd_pair, pr_unpr])
  (fun t => by simp only [circuitOf, circuitCode, unpr_pr, id, gatesOf_code, Pair.eta])
  (fun n => by simp only [circuitOf, circuitCode, id, Pair.fst_pair, Pair.snd_pair, gatesCode_of, pr_unpr])

open Rep

/-! ## Recursors -/

section Rec
variable (M) (T : Type) [Rep M T]
/-- Motives into `Sort u`. -/
noncomputable abbrev Mot (u : Nat) : M.V := fam fun _ : T => M.U u
end Rec

/-- The motive `m` at `t`. -/
noncomputable abbrev at' {T : Type} [Rep M T] (m : M.V) (t : T) : M.V := M.app m (c t)

section Values
variable {A B T : Type} [Rep M A] [Rep M B] [Rep M T] [Pair A B T]

noncomputable abbrev pairMinor (T : Type) [Rep M T] [Pair A B T] (m : M.V) : M.V := fam fun a : A => fam fun b : B => at' m (Pair.pair a b : T)
noncomputable def pairRec (T : Type) [Rep M T] [Pair A B T] (u : Nat) : Pt M :=
  (M.lam (Mot M T u) fun m => M.lam (pairMinor T m) fun h => fn fun t : T => M.app (M.app h (c (Pair.fst t))) (c (Pair.snd t)),
   M.pi (Mot M T u) fun m => M.pi (pairMinor T m) fun _ => fam fun t : T => at' m t)

noncomputable abbrev succMinor (m : M.V) : M.V := fam fun n : Nat => M.pi (at' m n) fun _ => at' m (n + 1)
noncomputable def natR (z s : M.V) (t : Nat) : M.V := Nat.rec z (fun n ih => M.app (M.app s (c n)) ih) t
noncomputable def natRec (u : Nat) : Pt M :=
  (M.lam (Mot M Nat u) fun m => M.lam (at' m 0) fun z => M.lam (succMinor m) fun s => fn (natR z s),
   M.pi (Mot M Nat u) fun m => M.pi (at' m 0) fun _ => M.pi (succMinor m) fun _ => fam fun t : Nat => at' m t)

noncomputable abbrev bitMinor (mk : Bits → Bits) (m : M.V) : M.V := fam fun b : Bits => M.pi (at' m b) fun _ => at' m (mk b)
noncomputable def bitsR (z f g : M.V) (t : Bits) : M.V :=
  Bits.rec z (fun b ih => M.app (M.app f (c b)) ih) (fun b ih => M.app (M.app g (c b)) ih) t
noncomputable def bitsRec (u : Nat) : Pt M :=
  (M.lam (Mot M Bits u) fun m => M.lam (at' m Bits.nil) fun z => M.lam (bitMinor .b0 m) fun f => M.lam (bitMinor .b1 m) fun g => fn (bitsR z f g),
   M.pi (Mot M Bits u) fun m => M.pi (at' m Bits.nil) fun _ => M.pi (bitMinor .b0 m) fun _ => M.pi (bitMinor .b1 m) fun _ => fam fun t : Bits => at' m t)

noncomputable abbrev consMinor (m : M.V) : M.V := fam fun g : Gate => fam fun gs : Gates => M.pi (at' m gs) fun _ => at' m (Gates.cons g gs)
noncomputable def gatesR (z s : M.V) (t : Gates) : M.V := Gates.rec z (fun g gs ih => M.app (M.app (M.app s (c g)) (c gs)) ih) t
noncomputable def gatesRec (u : Nat) : Pt M :=
  (M.lam (Mot M Gates u) fun m => M.lam (at' m Gates.nil) fun z => M.lam (consMinor m) fun s => fn (gatesR z s),
   M.pi (Mot M Gates u) fun m => M.pi (at' m Gates.nil) fun _ => M.pi (consMinor m) fun _ => fam fun t : Gates => at' m t)

noncomputable abbrev gateMinor (mk : Wire → Wire → Wire → Gate) (m : M.V) : M.V :=
  fam fun a : Wire => fam fun b : Wire => fam fun d : Wire => at' m (mk a b d)
noncomputable def gateR (f g : M.V) (t : Gate) : M.V :=
  Gate.rec (fun a b d => M.app (M.app (M.app f (c a)) (c b)) (c d)) (fun a b d => M.app (M.app (M.app g (c a)) (c b)) (c d)) t
noncomputable def gateRec (u : Nat) : Pt M :=
  (M.lam (Mot M Gate u) fun m => M.lam (gateMinor .mul m) fun f => M.lam (gateMinor .add m) fun g => fn (gateR f g),
   M.pi (Mot M Gate u) fun m => M.pi (gateMinor .mul m) fun _ => M.pi (gateMinor .add m) fun _ => fam fun t : Gate => at' m t)

noncomputable abbrev wireMinor (mk : Nat → Wire) (m : M.V) : M.V := fam fun n : Nat => at' m (mk n)
noncomputable def wireR (i o f g : M.V) (t : Wire) : M.V := Wire.rec i o (fun n => M.app f (c n)) (fun n => M.app g (c n)) t
noncomputable def wireRec (u : Nat) : Pt M :=
  (M.lam (Mot M Wire u) fun m => M.lam (at' m Wire.inp) fun i => M.lam (at' m Wire.out) fun o => M.lam (wireMinor .wit m) fun f =>
      M.lam (wireMinor .lit m) fun g => fn (wireR i o f g),
   M.pi (Mot M Wire u) fun m => M.pi (at' m Wire.inp) fun _ => M.pi (at' m Wire.out) fun _ => M.pi (wireMinor .wit m) fun _ =>
      M.pi (wireMinor .lit m) fun _ => fam fun t : Wire => at' m t)

/-- `And` of any two elements of `U 0`. -/
noncomputable def andv (p q : M.V) : M.V := c (p = M.tr ∧ q = M.tr)
noncomputable def andRec (u : Nat) : Pt M :=
  (M.lam (M.U 0) fun p => M.lam (M.U 0) fun q => M.lam (M.pi (andv p q) fun _ => M.U u) fun m =>
      M.lam (M.pi p fun _ => M.pi q fun _ => M.app m M.pt) fun h => M.lam (andv p q) fun _ => M.app (M.app h M.pt) M.pt,
   M.pi (M.U 0) fun p => M.pi (M.U 0) fun q => M.pi (M.pi (andv p q) fun _ => M.U u) fun m =>
      M.pi (M.pi p fun _ => M.pi q fun _ => M.app m M.pt) fun _ => M.pi (andv p q) fun t => M.app m t)
noncomputable def trueRec (u : Nat) : Pt M :=
  (M.lam (M.pi M.tr fun _ => M.U u) fun m => M.lam (M.app m M.pt) fun h => M.lam M.tr fun _ => h,
   M.pi (M.pi M.tr fun _ => M.U u) fun m => M.pi (M.app m M.pt) fun _ => M.pi M.tr fun t => M.app m t)
end Values

/-! ## The constants -/

variable (M) in
/-- An element of a type, as the value of a constant. -/
noncomputable abbrev lean {T : Type} [Rep M T] (t : T) : Pt M := (c t, D T)

variable (M) in
noncomputable def constVal (i : Nat) (ns : List Nat) : Pt M :=
  match i with
  | iEq => KernelModel.constVal M 10 ns
  | iEqRec => KernelModel.constVal M 12 ns
  | iExists => KernelModel.constVal M 30 ns
  | iAnd => (M.lam (M.U 0) fun p => M.lam (M.U 0) fun q => andv p q, M.pi (M.U 0) fun _ => M.pi (M.U 0) fun _ => M.U 0)
  | iAndRec => andRec (ns.getD 0 0)
  | iTrue => lean M True
  | iTrueRec => trueRec (ns.getD 0 0)
  | iNat | iBits | iClaim | iFloorSpec | iCircuitDesc | iGates | iGate | iWire => (M.nat, M.U 1)
  | iNatZero => lean M 0
  | iNatSucc => lean M Nat.succ
  | iNatRec => natRec (ns.getD 0 0)
  | iBitsNil => lean M Bits.nil
  | iBitsB0 => lean M Bits.b0
  | iBitsB1 => lean M Bits.b1
  | iBitsRec => bitsRec (ns.getD 0 0)
  | iNum => lean M num
  | iClaimMk => lean M Claim.mk
  | iClaimRec => pairRec Claim (ns.getD 0 0)
  | iFloorSpecMk => lean M FloorSpec.mk
  | iFloorSpecRec => pairRec FloorSpec (ns.getD 0 0)
  | iCircuitDescMk => lean M CircuitDesc.mk
  | iCircuitDescRec => pairRec CircuitDesc (ns.getD 0 0)
  | iGatesNil => lean M Gates.nil
  | iGatesCons => lean M Gates.cons
  | iGatesRec => gatesRec (ns.getD 0 0)
  | iGateMul => lean M Gate.mul
  | iGateAdd => lean M Gate.add
  | iGateRec => gateRec (ns.getD 0 0)
  | iWireInp => lean M Wire.inp
  | iWireOut => lean M Wire.out
  | iWireWit => lean M Wire.wit
  | iWireLit => lean M Wire.lit
  | iWireRec => wireRec (ns.getD 0 0)
  | iAdd => lean M add
  | iMul => lean M mul
  | iWireVal => lean M wireVal
  | iGateSat => lean M gateSat
  | iGatesSat => lean M gatesSat
  | iRowsSat => lean M rowsSat
  | iCircuitSat => lean M CircuitSat
  | iCapOf => lean M capOf
  | iAllows => lean M Allows
  | iVaultSafe => lean M VaultSafe
  | iVaultLive => lean M VaultLive
  | iVaultAdmits => lean M VaultAdmits
  | _ => (M.pt, M.tr)

/-- A field of a structure of the statement. -/
noncomputable def field (s i : Nat) (x : M.V) : M.V :=
  match s, i with
  | iFloorSpec, 0 => c (Pair.fst (r x : FloorSpec))
  | iFloorSpec, _ => c (Pair.snd (r x : FloorSpec))
  | iCircuitDesc, 0 => c (Pair.fst (r x : CircuitDesc))
  | iCircuitDesc, _ => c (Pair.snd (r x : CircuitDesc))
  | iClaim, 0 => c (Pair.fst (r x : Claim))
  | iClaim, _ => c (Pair.snd (r x : Claim))
  | _, _ => x

variable (M) in
noncomputable def val : Vals M where
  const := constVal M
  dom := fun s => if s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim then M.nat else M.fa
  fld := field
  fty := fun _ _ => M.nat

end PanZk.ZkLean.VaultFloorModel
