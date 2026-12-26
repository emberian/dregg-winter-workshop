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
