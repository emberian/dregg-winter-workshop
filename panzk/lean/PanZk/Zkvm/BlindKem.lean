-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotWraps

/-! Threshold leaf path of blind_seq (pqtr-sched, envelope.rs and sharing.rs).
One ML-KEM-768 ciphertext and 16 masked GF(2^16) elements per seat. Key
generation is upstream: the public and private polynomial vectors are inputs.
G, the rejection hash, coin expansion and the digest-bound XOF are arbitrary
deterministic functions. The numerical hypothesis concerns the K-PKE error
including both rounding errors. No decapsulation equation is assumed. -/

namespace PanZk.Zkvm.BlindSequencing.Kem
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.SmallWood.Field16 (F word)
open PanZk.Zkvm.SlotEncryption.Wraps
open PanZk.Zkvm.SlotEncryption (cnt_eq_filter)
open PanZk.Bushel.SuccinctOpening (compress1 compress1_exact_recovery)
open PanZk.WitnessedCall (Bytes)
set_option autoImplicit false
open scoped Classical
noncomputable section

abbrev Seed := Fin 256 → Bool
abbrev Key := Row 16
abbrev Ct := Vec 3 × (Fin 256 → Nat)

structure Pair where
  matrix : Mat 3
  pk : Vec 3
  sk : Vec 3
  derive : Seed → Seed × Seed
  sample : Seed → Vec 3 × Vec 3 × (Fin 256 → Int)
  reject : Ct → Seed

namespace Pair
variable (p : Pair)

/-- ML-KEM rounds halves up, whereas slot_encrypt uses ties-to-even. -/
def liftSymbol (scale v : Nat) : Int := ((3329 * v + scale / 2) / scale : Nat)
def message (b : Bool) : Int := if b then 1665 else 0

def encrypt (m : Seed) : Ct :=
  let (r,e₁,e₂) := p.sample (p.derive m).2
  let u := first 3329 1024 (fun j l => p.matrix l j) r e₁
  let v := fun h : Fin 256 => compress 3329 16 (dot p.pk r h + e₂ h + message (m h))
  (u,v)

def phase (c : Ct) (h : Fin 256) : Int :=
  liftSymbol 16 (c.2 h) - dot (fun j l => liftSymbol 1024 (c.1 j l).toNat) p.sk h

def decrypt (c : Ct) : Seed := fun h => decide (compress1 3329 (p.phase c h) = 1)

def decap (c : Ct) : Seed :=
  let m := p.decrypt c
  if p.encrypt m = c then (p.derive m).1 else p.reject c

def inside (m : Seed) : Bool :=
  let c := p.encrypt m
  (List.finRange 256).all fun h =>
    let e := center 3329 (p.phase c h - message (m h))
    decide (-831 ≤ e ∧ e ≤ 831)

theorem read_symbol (b : Bool) (x : Int)
    (lo : -831 ≤ center 3329 (x - message b)) (hi : center 3329 (x - message b) ≤ 831) :
    decide (compress1 3329 x = 1) = b := by
  let e := center 3329 (x - message b)
  have hb : b.toNat = 0 ∨ b.toNat = 1 := by cases b <;> simp
  have r := compress1_exact_recovery (M := 832) (err := e + ↑b.toNat) (by decide) hb
    (by unfold e; omega) (by unfold e; omega)
  have eq : ((2 * 832 * b.toNat : Nat) : Int) + (e + ↑b.toNat) = message b + e := by
    cases b <;> simp [message] <;> omega
  rw [eq] at r
  change compress1 3329 (message b + center 3329 (x - message b)) = b.toNat at r
  unfold compress1 at r ⊢
  rw [center_mod] at r
  rw [r]
  cases b <;> rfl

theorem decap_encrypt (m : Seed) (ok : p.inside m = true) :
    p.decap (p.encrypt m) = (p.derive m).1 := by
  have he : p.decrypt (p.encrypt m) = m :=
    funext fun h => by
      have ⟨lo, hi⟩ := of_decide_eq_true (List.all_eq_true.mp ok h (List.mem_finRange h))
      exact read_symbol _ _ lo hi
  rw [decap, he, ite_eq_left rfl]

open PanZk.Zkvm.SlotEncryption.Wraps.Coeff

/-- The 4-bit rounding contribution at q = 3329, including the wrap at symbol 16. -/
theorem round16 (x : Int) :
    (center 3329 (liftSymbol 16 (compress 3329 16 x) - x)).natAbs ≤ 104 := by
  have t := Int.emod_nonneg x (by decide : (3329 : Int) ≠ 0)
  have u := Int.emod_lt_of_pos x (by decide : (0 : Int) < 3329)
  have reduce (v : Int) : center 3329 (v - x) = center 3329 (v - x % 3329) := by
    unfold center
    rw [Int.add_emod, Int.add_emod (v - x % _)]
    simp only [show ((3329 : Nat) : Int) = 3329 by rfl, Int.sub_emod_emod]
  rw [reduce]
  unfold center liftSymbol compress
  generalize he : x % (3329 : Int) = y at *
  generalize hz : (y.toNat * 16 + 3329 / 2) / 3329 = z
  have hz' : z ≤ 16 := by omega
  have cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def randomness (m : Seed) := p.sample (p.derive m).2
def firstLift (m : Seed) : Vec 3 := fun j l => liftSymbol 1024 ((p.encrypt m).1 j l).toNat
def keyErr := err 3329 p.pk (mv p.matrix p.sk)
def firstErr (m : Seed) := err 3329 (p.firstLift m) (mv (tr p.matrix) (p.randomness m).1)

/-- The two short products and e₂ have 727 units left after the 4-bit rounding.
The 10-bit rounding is already included in firstErr. -/
def shortProduct (m : Seed) (h : Fin 256) : Int :=
  dot p.keyErr (p.randomness m).1 h - dot (p.firstErr m) p.sk h + (p.randomness m).2.2 h

theorem inside_of_products (m : Seed) (small : ∀ h, (p.shortProduct m h).natAbs ≤ 727) :
    p.inside m = true := by
  simp only [inside, List.all_eq_true]
  intro h _
  let r := (p.randomness m).1
  let e := (p.randomness m).2.2 h
  let x := dot p.pk r h + e + message (m h)
  let v := liftSymbol 16 (compress 3329 16 x)
  let d := center 3329 (v - x)
  have hd : d.natAbs ≤ 104 := round16 x
  have a := small h
  have eq : (p.phase (p.encrypt m) h - message (m h)) % 3329 =
      (p.shortProduct m h + d) % 3329 := by
    have hv : v % 3329 = (x + d) % 3329 := (center_mod 3329 v x).symm
    change (v - dot (p.firstLift m) p.sk h - message (m h)) % 3329 = _
    rw [show v - dot (p.firstLift m) p.sk h - message (m h) =
        v - (dot (p.firstLift m) p.sk h + message (m h)) by omega, Int.sub_emod, hv, ← Int.sub_emod]
    rw [show x + d - (dot (p.firstLift m) p.sk h + message (m h)) =
        dot p.pk r h - dot (p.firstLift m) p.sk h + (e + d) by unfold x; omega]
    have split := Coeff.cancel 3329 (tr p.matrix) r p.sk p.pk (p.firstLift m) h
    change (dot p.pk r h - dot (p.firstLift m) p.sk h) % 3329 =
      (dot p.keyErr r h - dot (p.firstErr m) p.sk h) % 3329 at split
    rw [Int.add_emod, split, ← Int.add_emod, ← Int.add_assoc]
    rfl
  apply decide_eq_true
  rw [center_small (q := 3329) eq (by omega) (by omega)]
  omega

/-- A more conservative sufficient condition using only ℓ₁ norms and the CBD₂ key bounds.
Neither condition is a sampler theorem. FIPS 203, §3.2, Table 1 reports 2^(-164.8)
for ML-KEM-768 under its random-function heuristic. -/
theorem inside_of_short (m : Seed) (sk : ∀ j h, (p.sk j h).natAbs ≤ 2)
    (pk : ∀ j h, (p.keyErr j h).natAbs ≤ 2)
    (short : ∀ h, 2 * (norm (p.randomness m).1 + norm (p.firstErr m)) +
      ((p.randomness m).2.2 h).natAbs ≤ 727) : p.inside m = true := by
  apply p.inside_of_products
  intro h
  have h₁ := dot_bound (p.randomness m).1 p.keyErr 2 pk h
  rw [commute _ p.keyErr] at h₁
  have h₂ := dot_bound (p.firstErr m) p.sk 2 sk h
  have h₃ := short h
  unfold shortProduct
  omega

/-- Both message symbols and a nonzero second error at the full rank. -/
def fixture : Pair where
  matrix := fun _ _ _ => 0
  pk := fun _ _ => 0
  sk := fun _ _ => 0
  derive m := (m,m)
  sample _ := (fun _ _ => 0, fun _ _ => 0, fun _ => 2)
  reject _ := fun _ => false

theorem fixture_products (m : Seed) (h : Fin 256) : fixture.shortProduct m h = 2 := by
  have hz (v : Vec 3) : dot v (fun _ _ => 0) h = 0 :=
    (commute v _ h).trans (dot_zero _ h)
  change dot fixture.keyErr (fun _ _ => 0) h - dot (fixture.firstErr m) (fun _ _ => 0) h + 2 = _
  rw [hz, hz]; rfl

theorem fixture_recovers (m : Seed) : fixture.inside m = true ∧
    fixture.decap (fixture.encrypt m) = m := by
  have ok := fixture.inside_of_products m fun h => by rw [fixture_products]; decide
  exact ⟨ok, fixture.decap_encrypt m ok⟩

/-- At exact halves the slot codec rounds to even and ML-KEM rounds up. -/
theorem half_symbols : expand 33550337 4 2 = 16775168 ∧ liftSymbol 16 8 = 1665 := by decide

#assert_std_axioms half_symbols round16 inside_of_products inside_of_short fixture_products fixture_recovers
end Pair

variable {n t : Nat}

structure Roster (n t : Nat) where
  positive : 0 < t
  enough : t ≤ n
  fits : n < 65536
  keys : Nat → Pair
  coefficients : Key → Fin (t - 1) → Key
  coins : Key → Nat → Seed
  mask : Nat → Seed → Key
  body : Key → Bytes → Option Bytes

namespace Roster
variable (R : Roster n t)

def poly (K : Key) (j : Fin 16) : UniPoly F :=
  ⟨K j :: List.ofFn fun l => R.coefficients K l j⟩

def wrap (K : Key) (i : Nat) : Ct × Key :=
  let m := R.coins K i
  let p := R.keys i
  (p.encrypt m, fun j => sub ((R.poly K j).eval (word (i+1))) (R.mask i (p.derive m).1 j))

def unwrap (i : Nat) (w : Ct × Key) : Key :=
  fun j => add (w.2 j) (R.mask i ((R.keys i).decap w.1) j)

theorem unwrap_wrap (K : Key) (i : Nat) (ok : (R.keys i).inside (R.coins K i) = true) :
    R.unwrap i (R.wrap K i) = fun j => (R.poly K j).eval (word (i+1)) := by
  funext j
  simp only [unwrap, wrap, Pair.decap_encrypt _ _ ok, sub_add_cancel]

def envelope : Envelope Key (Ct × Key) Bytes Bytes where
  wrap := R.wrap
  recombine w :=
    let seats := (List.range n).filter fun i => (w i).isSome
    if t ≤ seats.length then some fun j =>
      interpAt (fun i => word (seats.getD i 0 + 1)) (fun i =>
        let u := seats.getD i 0
        ((w u).map (fun v => R.unwrap u v j)).getD zero) t zero
    else none
  body := R.body

/-- For a particular opening it suffices to check the disclosed seats. -/
theorem recombine_key (K : Key) (A : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A)
    (bound : ∀ i, i < n → A i = true → (R.keys i).inside (R.coins K i) = true) :
    R.envelope.recombine (seen n (R.envelope.wrap K) A) = some K := by
  rw [cnt_eq_filter] at ha
  let seats := (List.range n).filter A
  have eq : ((List.range n).filter fun i => (seen n (R.wrap K) A i).isSome) = seats := by
    refine List.filter_congr fun i hi => ?_
    cases h : A i <;> simp [seen, List.mem_range.mp hi, h]
  have nd : seats.Nodup := List.nodup_range.filter _
  have mem (i : Nat) (hi : i < t) : seats.getD i 0 ∈ seats := by
    have il : i < seats.length := Nat.lt_of_lt_of_le hi ha
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il, Option.getD_some]
    exact List.getElem_mem il
  have lt (i : Nat) (hi : i < t) : seats.getD i 0 < n :=
    List.mem_range.mp (List.mem_filter.mp (mem i hi)).1
  have distinct : NodesDistinct (fun i => word (seats.getD i 0 + 1)) t := by
    intro i j hi hj he
    have fit := R.fits
    have := lt i hi
    have := lt j hj
    have he' : seats.getD i 0 = seats.getD j 0 := Nat.succ.inj (word_inj (by omega) (by omega) he)
    have il : i < seats.length := Nat.lt_of_lt_of_le hi ha
    have jl : j < seats.length := Nat.lt_of_lt_of_le hj ha
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il,
      List.getElem?_eq_getElem jl, Option.getD_some] at he'
    exact (List.Nodup.idxOf_getElem nd i il).symm.trans
      ((congrArg (fun a => seats.idxOf a) he').trans (List.Nodup.idxOf_getElem nd j jl))
  change t ≤ seats.length at ha
  simp only [envelope, eq, ite_eq_left ha]
  apply congrArg some
  funext j
  have pl : (R.poly K j).coeffs.length ≤ t := by
    have := R.positive
    simp only [poly, List.length_cons, List.length_ofFn]
    omega
  rw [← eval_eq_interpAt _ _ t R.positive distinct (R.poly K j) pl]
  · simp only [poly, UniPoly.eval, UniPoly.evalCoeffs, zero_mul, add_zero]
  · intro i hi
    rw [seen, ite_eq_left ⟨lt i hi, (List.mem_filter.mp (mem i hi)).2⟩]
    simp only [Option.map_some, Option.getD_some, R.unwrap_wrap _ _ (bound _ (lt i hi) (List.mem_filter.mp (mem i hi)).2)]

theorem recombines (bound : ∀ K i, i < n → (R.keys i).inside (R.coins K i) = true) :
    Recombines R.envelope n t :=
  fun K A h => R.recombine_key K A h fun i hi _ => bound K i hi

theorem same_opening (bound : ∀ K i, i < n → (R.keys i).inside (R.coins K i) = true)
    (w : Nat → Ct × Key) (b : Bytes) (A A' : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A)
    (hb : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A') :
    openWith R.envelope n w b A = openWith R.envelope n w b A' :=
  opening_is_everyones (R.recombines bound) w b ha hb

#assert_std_axioms Pair.read_symbol Pair.decap_encrypt unwrap_wrap recombine_key recombines same_opening
end Roster
end
end PanZk.Zkvm.BlindSequencing.Kem
