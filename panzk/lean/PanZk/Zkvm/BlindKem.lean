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

/-- Exact 10-bit rounding bound at q = 3329 (including wraparound at symbol 1024). -/
theorem round10 (x : Int) :
    (center 3329 (liftSymbol 1024 (compress 3329 1024 x) - x)).natAbs ≤ 2 := by
  have reduce (v : Int) : center 3329 (v - x) = center 3329 (v - x % 3329) := by
    unfold center
    rw [Int.add_emod, Int.add_emod (v - x % _)]
    simp only [show ((3329 : Nat) : Int) = 3329 by rfl, Int.sub_emod_emod]
  rw [reduce]
  have hlo : 0 ≤ x % (3329 : Int) := Int.emod_nonneg x (by decide)
  have hhi : x % (3329 : Int) < 3329 := Int.emod_lt_of_pos x (by decide)
  unfold compress
  generalize hy : x % (3329 : Int) = y at hlo hhi ⊢
  generalize hyn : y.toNat = yn
  have hyn_eq : (yn : Int) = y := hyn ▸ Int.toNat_of_nonneg hlo
  have hyn_lt : yn < 3329 := by omega
  generalize hz : (yn * 1024 + 3329 / 2) / 3329 = z
  have hz_le : z ≤ 1024 := by omega
  have hz_mul : z * 3329 ≤ yn * 1024 + 1664 ∧ yn * 1024 + 1664 < (z + 1) * 3329 := by omega
  by_cases hlt : z < 1024
  · rw [Nat.mod_eq_of_lt hlt]
    unfold liftSymbol
    generalize hu : (3329 * z + 1024 / 2) / 1024 = u
    have hu_dm : 1024 * u + (3329 * z + 512) % 1024 = 3329 * z + 512 := hu ▸ Nat.div_add_mod _ _
    have hu_mod : (3329 * z + 512) % 1024 < 1024 := Nat.mod_lt _ (by decide)
    have hdiff : -2 ≤ (u : Int) - y ∧ (u : Int) - y ≤ 2 := by
      have : 1024 * (u : Int) ≤ 3329 * (z : Int) + 512 := by omega
      have : 3329 * (z : Int) + 512 < 1024 * (u : Int) + 1024 := by omega
      have : 3329 * (z : Int) ≤ 1024 * y + 1664 := by omega
      have : 1024 * y + 1664 < 3329 * (z : Int) + 3329 := by omega
      omega
    rw [center_small (q := 3329) (y := (u : Int) - y) rfl (by omega) (by omega)]
    omega
  · have hzeq : z = 1024 := by omega
    rw [hzeq, Nat.mod_self]
    have h0 : liftSymbol 1024 0 = 0 := by decide
    rw [h0]
    have hmod : ((0 : Int) - y) % (3329 : Int) = ((3329 : Int) - y) % (3329 : Int) := by
      have : (0 : Int) - y = ((3329 : Int) - y) - 3329 := by omega
      rw [this, Int.sub_emod_right]
    rw [center_small (q := 3329) (y := (3329 : Int) - y) hmod (by omega) (by omega)]
    omega

/-- Deterministic per-coordinate bound on the effective first error `firstErr = e₁ + c_u`
from `round10`: `|firstErr m j l| ≤ |e₁ j l| + 2` for every matrix and coins with `|e₁| ≤ 2`. -/
theorem firstErr_le (m : Seed) (he1 : ∀ j l, ((p.randomness m).2.1 j l).natAbs ≤ 2)
    (j : Fin 3) (l : Fin 256) :
    (p.firstErr m j l).natAbs ≤ ((p.randomness m).2.1 j l).natAbs + 2 := by
  let r := (p.randomness m).1
  let e1 := (p.randomness m).2.1
  let y := mv (tr p.matrix) r j l + e1 j l
  let cu := center 3329 (liftSymbol 1024 (compress 3329 1024 y) - y)
  have hcu : cu.natAbs ≤ 2 := round10 y
  have he1b : (e1 j l).natAbs ≤ 2 := he1 j l
  have hlift : p.firstLift m j l = liftSymbol 1024 (compress 3329 1024 y) := by
    unfold firstLift encrypt first
    change liftSymbol 1024 ((compress 3329 1024 y : Int).toNat) = _
    rw [Int.toNat_natCast]
  have hmod : (p.firstLift m j l - mv (tr p.matrix) r j l) % (3329 : Int) =
      (e1 j l + cu) % (3329 : Int) := by
    rw [hlift]
    have hcm : liftSymbol 1024 (compress 3329 1024 y) % (3329 : Int) = (y + cu) % (3329 : Int) :=
      (center_mod 3329 _ y).symm
    rw [Int.sub_emod, hcm, ← Int.sub_emod]
    congr 1; unfold y; omega
  have hfe : p.firstErr m j l = e1 j l + cu := by
    unfold firstErr err
    exact center_small (q := 3329) hmod (by omega) (by omega)
  change (p.firstErr m j l).natAbs ≤ (e1 j l).natAbs + 2
  rw [hfe]; omega

/-- A concrete valid `CBD₂` key/coin draw (`|sk|, |keyErr|, |r|, |e₁|, |e₂| ≤ 2` everywhere)
whose inner product hits `1024 > 831`, causing `inside = false` and bit-0 decryption failure.
This shows ML-KEM-768 recombination cannot hold unconditionally over all `CBD₂` draws and must
be stated on good draws together with a failure-probability bound. -/
def badCbd2Pair : Pair where
  matrix := fun _ _ _ => 0
  pk := fun j _ => if j.val = 0 then 2 else 0
  sk := fun _ _ => 0
  derive m := (m, m)
  sample _ := (fun j l => if j.val = 0 then (if l.val = 0 then 2 else -2) else 0,
    fun _ _ => 0, fun _ => 0)
  reject _ := fun _ => true

private theorem decrypt_eq_true_of_phase (p : Pair) (c : Ct) (h : Fin 256) (v : Int)
    (hv : p.phase c h = v) (hc : compress1 3329 v = 1) :
    p.decrypt c h = true := by
  unfold decrypt; rw [hv, hc]; rfl

private theorem badCbd2Pair_dot0 :
    dot badCbd2Pair.pk (badCbd2Pair.randomness (fun _ => false)).1 0 = 1024 := by
  have hconst : ∀ (m : Nat) (c : Int), (List.ofFn fun _ : Fin m => c).sum = (m : Int) * c := by
    intro m c
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.sum_cons, ih, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul, Int.add_comm]
  have hrow : ∀ j : Fin 3,
      (List.ofFn fun i : Fin 256 =>
        badCbd2Pair.pk j i *
          if i.val ≤ 0 then (badCbd2Pair.randomness (fun _ => false)).1 j ⟨(0 - i.val) % 256, by omega⟩
          else -(badCbd2Pair.randomness (fun _ => false)).1 j ⟨(256 + 0 - i.val) % 256, by omega⟩).sum =
      if j.val = 0 then 1024 else 0 := by
    intro j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      have heq : (List.ofFn fun i : Fin 256 =>
          badCbd2Pair.pk j i *
            if i.val ≤ 0 then (badCbd2Pair.randomness (fun _ => false)).1 j ⟨(0 - i.val) % 256, by omega⟩
            else -(badCbd2Pair.randomness (fun _ => false)).1 j ⟨(256 + 0 - i.val) % 256, by omega⟩) =
          List.ofFn (fun _ : Fin 256 => (4 : Int)) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro i hi _; rw [List.length_ofFn] at hi
          rw [List.getElem_ofFn, List.getElem_ofFn]
          unfold badCbd2Pair randomness
          dsimp only
          by_cases hi0 : i = 0
          · subst hi0; simp [hj]
          · have h1 : ¬ i ≤ 0 := by omega
            have h2 : ¬ (256 + 0 - i) % 256 = 0 := by omega
            simp [hj, h1, h2]
      rw [heq, hconst]; decide
    · simp only [hj, ↓reduceIte]
      have heq : (List.ofFn fun i : Fin 256 =>
          badCbd2Pair.pk j i *
            if i.val ≤ 0 then (badCbd2Pair.randomness (fun _ => false)).1 j ⟨(0 - i.val) % 256, by omega⟩
            else -(badCbd2Pair.randomness (fun _ => false)).1 j ⟨(256 + 0 - i.val) % 256, by omega⟩) =
          List.ofFn (fun _ : Fin 256 => (0 : Int)) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro i hi _; rw [List.length_ofFn] at hi
          rw [List.getElem_ofFn, List.getElem_ofFn]
          have hpk0 : badCbd2Pair.pk j ⟨i, hi⟩ = 0 := by
            unfold badCbd2Pair; dsimp only; simp [hj]
          rw [hpk0, Int.zero_mul]
      rw [heq, hconst]; decide
  unfold dot
  rw [List.ofFn_succ, List.sum_cons, hrow, List.ofFn_succ, List.sum_cons, hrow,
    List.ofFn_succ, List.sum_cons, hrow, List.ofFn_zero, List.sum_nil]
  decide

/-- The first coefficient of the second part of what `badCbd2Pair` makes of a seed. Its sample does not read the seed. -/
private theorem badCbd2Pair_v0 (m : Seed) :
    (badCbd2Pair.encrypt m).2 ⟨0, by decide⟩ = compress 3329 16 (1024 + 0 + message (m ⟨0, by decide⟩)) := by
  have hdot := badCbd2Pair_dot0
  unfold encrypt; dsimp only
  have hr : (badCbd2Pair.sample (badCbd2Pair.derive m).2).1 = (badCbd2Pair.randomness (fun _ => false)).1 := rfl
  have he2 : (badCbd2Pair.sample (badCbd2Pair.derive m).2).2.2 ⟨0, by decide⟩ = 0 := rfl
  rw [hr, he2, hdot]

theorem badCbd2Pair_decap_rejects :
    badCbd2Pair.decap (badCbd2Pair.encrypt (fun _ => false)) = fun _ => true := by
  have hm0 : badCbd2Pair.decrypt (badCbd2Pair.encrypt (fun _ => false)) ⟨0, by decide⟩ = true := by
    have hdot := badCbd2Pair_dot0
    have hv : (badCbd2Pair.encrypt (fun _ => false)).2 ⟨0, by decide⟩ = compress 3329 16 1024 := by
      unfold encrypt; dsimp only
      have hr : (badCbd2Pair.sample (badCbd2Pair.derive (fun _ => false)).2).1 =
          (badCbd2Pair.randomness (fun _ => false)).1 := rfl
      have he2 : (badCbd2Pair.sample (badCbd2Pair.derive (fun _ => false)).2).2.2 ⟨0, by decide⟩ = 0 := rfl
      rw [hr, he2, hdot]; rfl
    have hph : badCbd2Pair.phase (badCbd2Pair.encrypt (fun _ => false)) ⟨0, by decide⟩ =
        liftSymbol 16 (compress 3329 16 1024) := by
      unfold phase; rw [hv]
      have hz : dot (fun j l => liftSymbol 1024 ((badCbd2Pair.encrypt (fun _ => false)).1 j l).toNat)
          badCbd2Pair.sk (⟨0, by decide⟩ : Fin 256) = 0 :=
        (commute _ badCbd2Pair.sk _).trans (dot_zero _ _)
      rw [hz, Int.sub_zero]
    have hval : liftSymbol 16 (compress 3329 16 1024) = 1040 := by decide +kernel
    exact decrypt_eq_true_of_phase badCbd2Pair _ ⟨0, by decide⟩ 1040 (hph.trans hval) (by decide +kernel)
  have hne : badCbd2Pair.encrypt (badCbd2Pair.decrypt (badCbd2Pair.encrypt (fun _ => false))) ≠
      badCbd2Pair.encrypt (fun _ => false) := by
    intro heq
    have h2 := congrFun (congrArg Prod.snd heq) ⟨0, by decide⟩
    have hlhs := badCbd2Pair_v0 (badCbd2Pair.decrypt (badCbd2Pair.encrypt (fun _ => false)))
    rw [hm0] at hlhs
    have hrhs := badCbd2Pair_v0 (fun _ => false)
    rw [hlhs, hrhs] at h2
    exact absurd h2 (by decide +kernel)
  unfold decap
  exact ite_eq_right hne

#tooth tooth_cbd2_worst_case_fails_inside :
    (∀ j l, (badCbd2Pair.sk j l).natAbs ≤ 2 ∧ (badCbd2Pair.keyErr j l).natAbs ≤ 2 ∧
      ((badCbd2Pair.randomness (fun _ => false)).1 j l).natAbs ≤ 2 ∧
      ((badCbd2Pair.randomness (fun _ => false)).2.1 j l).natAbs ≤ 2) ∧
    badCbd2Pair.inside (fun _ => false) = false ∧
    badCbd2Pair.decrypt (badCbd2Pair.encrypt (fun _ => false)) ⟨0, by decide⟩ = true := by
  have hbd : ∀ j l, (badCbd2Pair.sk j l).natAbs ≤ 2 ∧ (badCbd2Pair.keyErr j l).natAbs ≤ 2 ∧
      ((badCbd2Pair.randomness (fun _ => false)).1 j l).natAbs ≤ 2 ∧
      ((badCbd2Pair.randomness (fun _ => false)).2.1 j l).natAbs ≤ 2 := by
    intro j l
    have hke : badCbd2Pair.keyErr j l = if j.val = 0 then 2 else 0 := by
      unfold keyErr err badCbd2Pair mv
      dsimp only
      have hz : dot (k := 3) (fun _ _ => 0) (fun _ _ => 0) l = 0 := dot_zero _ l
      rw [hz]
      split <;> decide
    rw [hke]
    refine ⟨by simp [badCbd2Pair], ?_, ?_, by simp [randomness, badCbd2Pair]⟩
    · split <;> decide
    · unfold randomness badCbd2Pair; dsimp only; split <;> (try split) <;> decide
  have hdot : dot badCbd2Pair.pk (badCbd2Pair.randomness (fun _ => false)).1 0 = 1024 := badCbd2Pair_dot0
  have hph : badCbd2Pair.phase (badCbd2Pair.encrypt (fun _ => false)) ⟨0, by decide⟩ =
      liftSymbol 16 (compress 3329 16 1024) := by
    have hv : (badCbd2Pair.encrypt (fun _ => false)).2 ⟨0, by decide⟩ = compress 3329 16 1024 := by
      unfold encrypt
      have hr : (badCbd2Pair.sample (badCbd2Pair.derive (fun _ => false)).2).1 =
          (badCbd2Pair.randomness (fun _ => false)).1 := rfl
      have he2 : (badCbd2Pair.sample (badCbd2Pair.derive (fun _ => false)).2).2.2 ⟨0, by decide⟩ = 0 := rfl
      dsimp only
      rw [hr, he2, hdot]; rfl
    unfold phase
    rw [hv]
    have hsk : badCbd2Pair.sk = fun _ _ => 0 := rfl
    rw [hsk]
    have hz : dot (fun j l => liftSymbol 1024 ((badCbd2Pair.encrypt (fun _ => false)).1 j l).toNat)
        (fun _ _ => 0) (⟨0, by decide⟩ : Fin 256) = 0 :=
      (commute _ (fun _ _ => 0) _).trans (dot_zero _ _)
    rw [hz, Int.sub_zero]
  have hins : badCbd2Pair.inside (fun _ => false) = false := by
    have h0 : decide (-831 ≤ center 3329 (liftSymbol 16 (compress 3329 16 1024) - message false) ∧
        center 3329 (liftSymbol 16 (compress 3329 16 1024) - message false) ≤ 831) = false := by
      decide +kernel
    unfold inside
    rw [List.all_eq_false]
    refine ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩
    dsimp only
    rw [hph, h0]; decide
  have hdec : badCbd2Pair.decrypt (badCbd2Pair.encrypt (fun _ => false)) ⟨0, by decide⟩ = true := by
    have hval : liftSymbol 16 (compress 3329 16 1024) = 1040 := by decide +kernel
    exact decrypt_eq_true_of_phase badCbd2Pair _ ⟨0, by decide⟩ 1040 (hph.trans hval) (by decide +kernel)
  exact ⟨hbd, hins, hdec⟩

#assert_std_axioms half_symbols round16 round10 firstErr_le inside_of_products inside_of_short
  fixture_products fixture_recovers tooth_cbd2_worst_case_fails_inside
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

/-- A key draw is good for `R` when every seat's ML-KEM-768 encryption stays inside the
decryption radius (`Pair.inside = true`). -/
def GoodKey (K : Key) : Prop :=
  ∀ i, i < n → (R.keys i).inside (R.coins K i) = true

/-- The ML-KEM-768 envelope restricted to good keys: `Recombines` holds unconditionally here,
while `KemTail` bounds the failure probability over deployed `CBD₂` draws. -/
def goodEnvelope : Envelope { K : Key // R.GoodKey K } (Ct × Key) Bytes Bytes where
  wrap K i := R.wrap K.val i
  recombine w :=
    match R.envelope.recombine w with
    | none => none
    | some K => if h : R.GoodKey K then some ⟨K, h⟩ else none
  body K b := R.body K.val b

theorem goodEnvelope_recombines : Recombines R.goodEnvelope n t := by
  intro K A ha
  have hr : R.envelope.recombine (seen n (R.envelope.wrap K.val) A) = some K.val :=
    R.recombine_key K.val A ha fun i hi _ => K.property i hi
  change (match R.envelope.recombine (seen n (R.envelope.wrap K.val) A) with
    | none => none | some K' => if h : R.GoodKey K' then some ⟨K', h⟩ else none) = some K
  simp only [hr, K.property, ↓reduceDIte]

theorem goodEnvelope_same_opening (w : Nat → Ct × Key) (b : Bytes) (A A' : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A)
    (hb : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A') :
    openWith R.goodEnvelope n w b A = openWith R.goodEnvelope n w b A' :=
  opening_is_everyones R.goodEnvelope_recombines w b ha hb

theorem recombine_of_good (K : Key) (good : R.GoodKey K) (A : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A) :
    R.envelope.recombine (seen n (R.envelope.wrap K) A) = some K :=
  R.recombine_key K A ha fun i hi _ => good i hi

theorem openWith_good (K : Key) (good : R.GoodKey K) (b : Bytes) (A : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A) :
    openWith R.envelope n (R.envelope.wrap K) b A = R.body K b := by
  unfold openWith
  rw [R.recombine_of_good K good A ha]
  exact ite_eq_left fun _ _ => rfl

theorem same_opening_of_good (K : Key) (good : R.GoodKey K) (b : Bytes) (A A' : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A)
    (hb : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A') :
    openWith R.envelope n (R.envelope.wrap K) b A = openWith R.envelope n (R.envelope.wrap K) b A' := by
  rw [R.openWith_good K good b A ha, R.openWith_good K good b A' hb]

/-- For any wraps `w` and any two sets of `t` seats: both read the same, or `w` is the wraps of a key `K` that is not
`R.GoodKey`. For one fixed `K`, over independent `CBD₂` draws of every seat's key and coins,
`KemTail.mlkem768_roster_goodKey_failure_le` counts at most `n · 2⁻⁴⁵` such draws on the actual `Pair.inside` (`2⁻³⁸` at
`n = 128`), and `KemTail.mlkem768_fips203_roster_n2048_failure_le` at most `2⁻¹⁴²` for `n ≤ 2048` on the product criterion with
the 10-bit rounding error of `u` drawn independently (`round10Dist`, a model of that rounding). Neither count is a bound for a
sender that chooses `K` after trying many: such a sender is under the disjunction and under neither count. -/
theorem openWith_eq_or_bad_preimage (w : Nat → Ct × Key) (b : Bytes) (A A' : Nat → Bool)
    (ha : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A)
    (hb : t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A') :
    openWith R.envelope n w b A = openWith R.envelope n w b A' ∨
      ∃ K, ¬ R.GoodKey K ∧ ∀ i, i < n → R.envelope.wrap K i = w i := by
  by_cases h : ∃ K, ∀ i, i < n → R.envelope.wrap K i = w i
  · obtain ⟨K, hK⟩ := h
    by_cases hg : R.GoodKey K
    · left
      have r : ∀ C, t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n C →
          openWith R.envelope n w b C = R.body K b := fun C hC => by
        have e : R.envelope.recombine (seen n w C) = some K := by
          rw [← seen_congr hK C]; exact R.recombine_of_good K hg C hC
        unfold openWith
        rw [e]
        exact ite_eq_left hK
      rw [r A ha, r A' hb]
    · exact .inr ⟨K, hg, hK⟩
  · left
    have r : ∀ C, openWith R.envelope n w b C = none := fun C => by
      unfold openWith
      split
      · rfl
      · rename_i K _
        exact ite_eq_right fun hK => h ⟨K, hK⟩
    rw [r A, r A']

/-- Concrete 2-of-3 ML-KEM-768 roster establishing `GoodKey` on a non-trivial instance. -/
def fixtureRoster : Roster 3 2 where
  positive := by decide
  enough := by decide
  fits := by decide
  keys _ := Pair.fixture
  coefficients _ _ _ := zero
  coins _ _ _ := false
  mask _ _ _ := zero
  body _ b := some b

theorem fixtureRoster_goodKey (K : Key) : fixtureRoster.GoodKey K :=
  fun _ _ => (Pair.fixture_recovers _).1

/-- A 2-of-3 ML-KEM-768 roster whose seat 0 is `Pair.badCbd2Pair`, every coefficient of which is in `CBD₂`'s range `[−2, 2]`
(a point of the product distribution; not shown to be the expansion of a seed), and whose seats 1 and 2 are `Pair.fixture`. On
`badRoster.envelope` a key that is not `GoodKey` splits two sets of `t` seats: `{1, 2}` opens to `some []`, `{0, 1}` to `none`. -/
def badRoster : Roster 3 2 where
  positive := by decide
  enough := by decide
  fits := by decide
  keys i := if i = 0 then Pair.badCbd2Pair else Pair.fixture
  coefficients _ _ _ := zero
  coins _ _ _ := false
  mask _ s _ := if s ⟨0, by decide⟩ then one else zero
  body _ b := some b

#tooth tooth_bad_cbd2_splits_unrestricted_envelope :
    let K0 : Key := fun _ => zero
    let A12 : Nat → Bool := fun i => decide (i = 1 ∨ i = 2)
    let A01 : Nat → Bool := fun i => decide (i = 0 ∨ i = 1)
    ¬ badRoster.GoodKey K0 ∧
    openWith badRoster.envelope 3 (badRoster.wrap K0) [] A12 = some [] ∧
    openWith badRoster.envelope 3 (badRoster.wrap K0) [] A01 = none := by
  intro K0 A12 A01
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have h0 : Pair.badCbd2Pair.inside (fun _ => false) = true := hg 0 (by decide)
    rw [Pair.tooth_cbd2_worst_case_fails_inside.2.1] at h0
    cases h0
  · have hr : badRoster.envelope.recombine (seen 3 (badRoster.wrap K0) A12) = some K0 :=
      badRoster.recombine_key K0 A12 (by decide) fun i hi hA => by
        have h12 : i = 1 ∨ i = 2 := of_decide_eq_true hA
        rcases h12 with rfl | rfl <;> exact (Pair.fixture_recovers _).1
    unfold openWith
    rw [hr]
    exact ite_eq_left fun _ _ => rfl
  · have hseats : ((List.range 3).filter fun i => (seen 3 (badRoster.wrap K0) A01 i).isSome) = [0, 1] := by
      have h0 : (seen 3 (badRoster.wrap K0) A01 0).isSome = true := by simp [seen, A01]
      have h1 : (seen 3 (badRoster.wrap K0) A01 1).isSome = true := by simp [seen, A01]
      have h2 : (seen 3 (badRoster.wrap K0) A01 2).isSome = false := by simp [seen, A01]
      change ([0, 1, 2].filter fun i => (seen 3 (badRoster.wrap K0) A01 i).isSome) = [0, 1]
      simp [h0, h1, h2]
    have hwrap_val : ∀ (K : Key) (i : Nat) (j : Fin 16), (badRoster.wrap K i).2 j = K j := by
      intro K i j
      have hpoly : (badRoster.poly K j).eval (word (i + 1)) = K j := by
        simp only [poly, UniPoly.eval, UniPoly.evalCoeffs, badRoster, List.ofFn_succ, List.ofFn_zero,
          mul_zero, add_zero]
      have hmask : badRoster.mask i ((badRoster.keys i).derive (badRoster.coins K i)).1 j = zero := by
        unfold badRoster
        by_cases hi : i = 0
        · subst hi; simp [Pair.badCbd2Pair]
        · simp [hi, Pair.fixture]
      show sub ((badRoster.poly K j).eval (word (i + 1)))
        (badRoster.mask i ((badRoster.keys i).derive (badRoster.coins K i)).1 j) = K j
      rw [hpoly, hmask, sub_zero]
    have hu0 : badRoster.unwrap 0 (badRoster.wrap K0 0) ⟨0, by decide⟩ = one := by
      unfold unwrap
      rw [hwrap_val K0 0 ⟨0, by decide⟩]
      change add zero (badRoster.mask 0 (Pair.badCbd2Pair.decap (Pair.badCbd2Pair.encrypt (fun _ => false))) ⟨0, by decide⟩) = one
      rw [Pair.badCbd2Pair_decap_rejects]
      simp only [badRoster, ↓reduceIte, zero_add]
    have hu1 : badRoster.unwrap 1 (badRoster.wrap K0 1) ⟨0, by decide⟩ = zero := by
      have hok : (badRoster.keys 1).inside (badRoster.coins K0 1) = true := (Pair.fixture_recovers _).1
      rw [badRoster.unwrap_wrap K0 1 hok]
      simp only [poly, UniPoly.eval, UniPoly.evalCoeffs, badRoster, K0, List.ofFn_succ, List.ofFn_zero,
        mul_zero, add_zero]
    let K' : Key := fun j =>
      interpAt (fun i => word (([0, 1] : List Nat).getD i 0 + 1))
        (fun i =>
          let u := ([0, 1] : List Nat).getD i 0
          ((seen 3 (badRoster.wrap K0) A01 u).map (fun v => badRoster.unwrap u v j)).getD zero) 2 zero
    have hrec : badRoster.envelope.recombine (seen 3 (badRoster.wrap K0) A01) = some K' := by
      unfold envelope
      dsimp only
      rw [hseats]
      simp [K']
    have hK'0_ne : K' ⟨0, by decide⟩ ≠ zero := by
      have hs0 : seen 3 (badRoster.wrap K0) A01 0 = some (badRoster.wrap K0 0) := by simp [seen, A01]
      have hs1 : seen 3 (badRoster.wrap K0) A01 1 = some (badRoster.wrap K0 1) := by simp [seen, A01]
      have hy0 : ((seen 3 (badRoster.wrap K0) A01 0).map (fun v => badRoster.unwrap 0 v ⟨0, by decide⟩)).getD zero = one := by
        rw [hs0]; exact hu0
      have hy1 : ((seen 3 (badRoster.wrap K0) A01 1).map (fun v => badRoster.unwrap 1 v ⟨0, by decide⟩)).getD zero = zero := by
        rw [hs1]; exact hu1
      have hcalc : K' ⟨0, by decide⟩ =
          mul (sub zero (word 2)) (LawfulField.inv (sub (word 1) (word 2))) := by
        unfold K' interpAt
        simp only [sumTo, prodSkip, List.getD_cons_zero, List.getD_cons_succ, hy0, hy1,
          zero_mul, add_zero, zero_add, one_mul, mul_one, ↓reduceIte,
          show ¬ (0 = 1) by decide, show ¬ (1 = 0) by decide]
      rw [hcalc]
      have ha : sub (zero : F) (word 2) ≠ zero := by
        intro h
        have hw0 : (word 0 : F) = zero := by decide +kernel
        have heq : (word 2 : F) = word 0 := by
          have := congrArg (add (word 2)) h
          rw [add_zero] at this
          have hsub : add (word 2) (sub (zero : F) (word 2)) = zero := by
            rw [add_comm, sub_add_cancel]
          rw [hsub] at this
          exact this.symm.trans hw0.symm
        exact absurd (word_inj (by decide) (by decide) heq) (by decide)
      have hb : sub (word 1) (word 2) ≠ zero := by
        intro h
        have heq : (word 1 : F) = word 2 := by
          have := congrArg (add · (word 2)) h
          rw [sub_add_cancel, zero_add] at this
          exact this
        exact absurd (word_inj (by decide) (by decide) heq) (by decide)
      intro hmul
      have h1 := congrArg (fun x => mul x (sub (word 1) (word 2))) hmul
      rw [mul_assoc, mul_comm (LawfulField.inv _) _, LawfulField.mul_inv_cancel _ hb, mul_one, zero_mul] at h1
      exact ha h1
    unfold openWith
    rw [hrec]
    refine ite_eq_right fun hall => ?_
    have h1 : (badRoster.wrap K' 1).2 ⟨0, by decide⟩ = (badRoster.wrap K0 1).2 ⟨0, by decide⟩ :=
      congrFun (congrArg Prod.snd (hall 1 (by decide))) ⟨0, by decide⟩
    rw [hwrap_val K' 1 ⟨0, by decide⟩, hwrap_val K0 1 ⟨0, by decide⟩] at h1
    exact hK'0_ne h1

#assert_std_axioms Pair.read_symbol Pair.decap_encrypt Pair.badCbd2Pair_decap_rejects unwrap_wrap
  recombine_key recombines same_opening goodEnvelope_recombines goodEnvelope_same_opening
  recombine_of_good openWith_good same_opening_of_good openWith_eq_or_bad_preimage
  fixtureRoster_goodKey tooth_bad_cbd2_splits_unrestricted_envelope
end Roster

/-! ## Deployed ML-KEM-768 `CBD₂` decryption-failure probability bounds

Two certified finite-distribution bounds over FIPS 203 `SamplePolyCBD₂`:
1. **Zero-heuristic bound (`mlkem768_seat_inside_failure_unconditional`,
   `mlkem768_roster_bad_draw_unconditional`)**: directly on the actual `Pair.inside` / `Pair.encrypt`
   (with actual `compress 3329 1024`, `liftSymbol 1024`, `compress 3329 16`, `liftSymbol 16`,
   arbitrary matrix `A : Mat 3`, and arbitrary `|e₂| ≤ 2`), using ONLY `round10` and `round16`
   with ZERO independent-rounding assumption: failure `≤ 2⁻⁴⁵` per seat (`≤ n · 2⁻⁴⁵` across `n` seats).
2. **FIPS 203 independent-rounding bound (`mlkem768_fips203_seat_failure_le`,
   `mlkem768_fips203_roster_failure_le`)**: over the exact `ℤ₃₃₂₉` 10-bit compression rounding
   distribution `round10Dist` and worst-case `|c_v| ≤ 104`: failure `≤ 2⁻¹⁵³` per seat
   (`≤ 2⁻¹⁴²` across all `n ≤ 2048` seats). -/

namespace KemTail
open PanZk.Zkvm.SlotEncryption.Wraps.Coeff
open PanZk.Zkvm.SlotEncryption.Wraps.Tail
open PanZk.Zkvm.SlotEncryption.Wraps.WrapTail

/-- FIPS 203 `SamplePolyCBD₂`: `(b₀ + b₁) - (b₂ + b₃)` over all 16 equiprobable 4-bit tuples. -/
def cbd2Val (b : Fin 16) : Int :=
  ((b.val % 2 + (b.val / 2) % 2 : Nat) : Int) - (((b.val / 4) % 2 + (b.val / 8) % 2 : Nat) : Int)

def cbd2Space : List Int := (List.finRange 16).map cbd2Val

theorem cbd2Space_length : cbd2Space.length = 16 := by decide

theorem cbd2Space_bound : ∀ x ∈ cbd2Space, x.natAbs ≤ 2 := by
  decide

theorem cbd2Space_symm : Symm cbd2Space :=
  symm_of_rev _ (by decide)

theorem sumOver_cbd2Space (g : Int → Nat) :
    sumOver cbd2Space g = g (-2) + 4 * g (-1) + 6 * g 0 + 4 * g 1 + g 2 := by
  have h : cbd2Space = [0, 1, 1, 2, -1, 0, 0, 1, -1, 0, 0, 1, -2, -1, -1, 0] := by decide
  rw [h]
  simp only [sumOver_cons, sumOver_nil]
  omega

private theorem mul_pow_eq (x y m : Nat) : x ^ m * y ^ m = (x * y) ^ m :=
  (Nat.mul_pow x y m).symm

private theorem idx_lt_768 (j : Fin 3) (l : Fin 256) : j.val * 256 + l.val < 3 * 256 := by
  have hj := j.isLt; have hl := l.isLt; omega

/-- Involution on `Fin (3 * 256)` induced by the negacyclic convolution index `idx h`. -/
def permIdx (h : Fin 256) (m : Fin (3 * 256)) : Fin (3 * 256) :=
  let j := m.val / 256
  let i := m.val % 256
  let i' := if i ≤ h.val then h.val - i else 256 + h.val - i
  ⟨j * 256 + i', by
    have hj : j < 3 := by unfold j; omega
    have hi' : i' < 256 := by unfold i' i; split <;> omega
    omega⟩

theorem permIdx_twice (h : Fin 256) (m : Fin (3 * 256)) : permIdx h (permIdx h m) = m := by
  apply Fin.ext
  unfold permIdx
  dsimp only
  have hm := m.isLt
  by_cases hc : m.val % 256 ≤ h.val
  · simp only [hc, ↓reduceIte]
    have h1 : (m.val / 256 * 256 + (h.val - m.val % 256)) / 256 = m.val / 256 := by omega
    have h2 : (m.val / 256 * 256 + (h.val - m.val % 256)) % 256 = h.val - m.val % 256 := by omega
    rw [h1, h2]
    have h3 : h.val - m.val % 256 ≤ h.val := by omega
    simp only [h3, ↓reduceIte]; omega
  · simp only [hc, ↓reduceIte]
    have h1 : (m.val / 256 * 256 + (256 + h.val - m.val % 256)) / 256 = m.val / 256 := by omega
    have h2 : (m.val / 256 * 256 + (256 + h.val - m.val % 256)) % 256 = 256 + h.val - m.val % 256 := by omega
    rw [h1, h2]
    have h3 : ¬ (256 + h.val - m.val % 256 ≤ h.val) := by omega
    simp only [h3, ↓reduceIte]; omega

theorem dotCoeff_natAbs_eq_perm (a : Vec 3) (h : Fin 256) (m : Fin (3 * 256)) :
    (dotCoeff a h m).natAbs =
      (a ⟨(permIdx h m).val / 256, by have := (permIdx h m).isLt; omega⟩
         ⟨(permIdx h m).val % 256, Nat.mod_lt _ (by decide)⟩).natAbs := by
  unfold dotCoeff permIdx
  dsimp only
  have hm := m.isLt
  by_cases hc : m.val % 256 ≤ h.val
  · simp only [hc, ↓reduceIte]
    have h1 : (m.val / 256 * 256 + (h.val - m.val % 256)) / 256 = m.val / 256 := by omega
    have h2 : (m.val / 256 * 256 + (h.val - m.val % 256)) % 256 = (h.val - m.val % 256) % 256 := by omega
    congr 1; congr 1
    · apply Fin.ext; simp [h1]
    · apply Fin.ext; simp [h2]
  · simp only [hc, ↓reduceIte, Int.natAbs_neg]
    have h1 : (m.val / 256 * 256 + (256 + h.val - m.val % 256)) / 256 = m.val / 256 := by omega
    have h2 : (m.val / 256 * 256 + (256 + h.val - m.val % 256)) % 256 = (256 + h.val - m.val % 256) % 256 := by omega
    congr 1; congr 1
    · apply Fin.ext; simp [h1]
    · apply Fin.ext; simp [h2]

theorem sumOver_seqs_prod {α : Type} (U : List α) (g : α → Nat) (d : α) :
    ∀ m : Nat, sumOver (seqs U m) (fun xs => (List.ofFn fun i : Fin m => g (xs.getD i.val d)).prod) =
      (sumOver U g) ^ m
  | 0 => by simp [seqs]
  | m + 1 => by
    rw [sumOver_seqs_succ, Nat.pow_succ, Nat.mul_comm]
    have hstep : ∀ x ∈ U,
        sumOver (seqs U m) (fun xs => (List.ofFn fun i : Fin (m + 1) => g ((x :: xs).getD i.val d)).prod) =
          g x * (sumOver U g) ^ m := fun x _ => by
      have heq : sumOver (seqs U m) (fun xs => (List.ofFn fun i : Fin (m + 1) => g ((x :: xs).getD i.val d)).prod) =
          sumOver (seqs U m) (fun xs => g x * (List.ofFn fun i : Fin m => g (xs.getD i.val d)).prod) := by
        apply sumOver_congr
        intro xs _
        rw [List.ofFn_succ, List.prod_cons]; rfl
      rw [heq, sumOver_mul_left, sumOver_seqs_prod U g d m]
    rw [sumOver_congr hstep, sumOver_mul_right]

/-! ### Model A: Zero-heuristic failure bound on actual `Pair.inside` (`≤ 2⁻⁴⁵` per seat) -/

abbrev KemSeatDraw := (List Int × List Int) × (List Int × List Int)

def kemSeatDrawSpace : List KemSeatDraw :=
  pairSpace
    (pairSpace (seqs cbd2Space (3 * 256)) (seqs cbd2Space (3 * 256)))
    (pairSpace (seqs cbd2Space (3 * 256)) (seqs cbd2Space (3 * 256)))

def pairOfDraw (A : Mat 3) (derive : Seed → Seed × Seed) (reject : Ct → Seed)
    (e₂ : Fin 256 → Int) (ω : KemSeatDraw) : Pair where
  matrix := A
  sk := vecOfList 3 ω.2.1
  pk := fun j l => mv A (vecOfList 3 ω.2.1) j l + vecOfList 3 ω.2.2 j l
  derive := derive
  sample _ := (vecOfList 3 ω.1.1, vecOfList 3 ω.1.2, e₂)
  reject := reject

private def cbd2Weighted (g : Int → Nat) : Nat :=
  g (-2) + 4 * g (-1) + 6 * g 0 + 4 * g 1 + g 2

private def sumErA : Nat := cbd2Weighted fun r => cbd2Weighted fun e => expW 10 9 4 (r * e)
private def sumAdvA : Nat := cbd2Weighted fun e1 => cbd2Weighted fun s => expW 10 9 8 (((e1.natAbs + 2 : Nat) : Int) * s)
private def baseErA : Nat := ceilDiv (sumErA * S64) (256 * (10 ^ 4 * 9 ^ 4))
private def baseAdvA : Nat := ceilDiv (sumAdvA * S64) (256 * (10 ^ 8 * 9 ^ 8))
private def mgfA768 : Nat := fpPowHi S64 (mulHi S64 baseErA baseAdvA) 10 (3 * 256)

private theorem sumErA_eq :
    sumOver (pairSpace cbd2Space cbd2Space) (fun p => expW 10 9 4 (p.1 * p.2)) = sumErA := by
  unfold pairSpace sumErA cbd2Weighted
  rw [sumOver_flatMap, sumOver_congr (fun r _ => by rw [sumOver_map, sumOver_cbd2Space]), sumOver_cbd2Space]

private theorem sumAdvA_eq :
    sumOver (pairSpace cbd2Space cbd2Space) (fun p => expW 10 9 8 (((p.1.natAbs + 2 : Nat) : Int) * p.2)) = sumAdvA := by
  unfold pairSpace sumAdvA cbd2Weighted
  rw [sumOver_flatMap, sumOver_congr (fun e1 _ => by rw [sumOver_map, sumOver_cbd2Space]), sumOver_cbd2Space]

private theorem len_four_seqs {α : Type} (U : List α) (m : Nat) :
    (pairSpace (pairSpace (seqs U m) (seqs U m)) (pairSpace (seqs U m) (seqs U m))).length =
      (U.length * U.length) ^ m * (U.length * U.length) ^ m := by
  rw [length_pairSpace, length_pairSpace, length_seqs, mul_pow_eq]

private theorem pos_four_seqs {α : Type} (U : List α) (m : Nat) (hU : 0 < U.length) :
    0 < (pairSpace (pairSpace (seqs U m) (seqs U m)) (pairSpace (seqs U m) (seqs U m))).length := by
  rw [len_four_seqs]
  exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hU hU)) (Nat.pow_pos (Nat.mul_pos hU hU))

private theorem len_fips_base5 {α β : Type} (U : List α) (V : List β) (m : Nat) :
    (pairSpace
      (pairSpace (pairSpace (seqs U m) (seqs U m)) (seqs V m))
      (pairSpace (seqs U m) (seqs U m))).length =
      (U.length * U.length) ^ m * (V.length * (U.length * U.length)) ^ m := by
  rw [length_pairSpace, length_pairSpace, length_pairSpace, length_seqs, length_seqs]
  have h1 : U.length ^ m * U.length ^ m = (U.length * U.length) ^ m := mul_pow_eq _ _ m
  rw [h1, Nat.mul_assoc ((U.length * U.length) ^ m), mul_pow_eq]

private theorem pos_fips_seat {α β : Type} (U : List α) (V : List β) (m k : Nat)
    (hU : 0 < U.length) (hV : 0 < V.length) :
    0 < (pairSpace
      (pairSpace
        (pairSpace (pairSpace (seqs U m) (seqs U m)) (seqs V m))
        (pairSpace (seqs U m) (seqs U m)))
      (seqs U k)).length := by
  rw [length_pairSpace, len_fips_base5, length_seqs]
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hU hU)) (Nat.pow_pos (Nat.mul_pos hV (Nat.mul_pos hU hU))))
    (Nat.pow_pos hU)

private theorem pow_factor_eq (a b c d m : Nat) :
    (a * (c ^ 4 * d ^ 4) * (b * (c ^ 8 * d ^ 8))) ^ m =
      (a ^ m * b ^ m) * (c ^ (m * 4 + m * 8) * d ^ (m * 4 + m * 8)) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_comm 4 m, Nat.mul_comm 8 m]
  ac_rfl

private theorem mgf_of_four_sum {α β : Type} {U : List α} {P Q S sum1 sum2 b1 b2 mgfHi m fuel : Nat}
    {Ω : List β} {f : β → Int}
    (hS : 0 < S) (hfm : m < 2 ^ fuel)
    (hlen : Ω.length = (U.length * U.length) ^ m * (U.length * U.length) ^ m)
    (hsum : sumOver Ω (fun ω => expW P Q (m * 4 + m * 8) (f ω)) ≤ sum1 ^ m * sum2 ^ m)
    (hb1 : sum1 * S ≤ b1 * (U.length * U.length * (P ^ 4 * Q ^ 4)))
    (hb2 : sum2 * S ≤ b2 * (U.length * U.length * (P ^ 8 * Q ^ 8)))
    (hmgf : fpPowHi S (mulHi S b1 b2) fuel m = mgfHi) :
    MgfBound P Q (m * 4 + m * 8) Ω f mgfHi S := by
  unfold MgfBound
  have hpair := mulHi_rat hS hb1 hb2
  have hpow := fpPowHi_sound hS hpair fuel m hfm
  rw [hmgf, Nat.mul_pow, pow_factor_eq, ← hlen] at hpow
  exact Nat.le_trans (Nat.mul_le_mul_right S hsum) hpow

private theorem mgf_of_fips_base5 {α β : Type} {U : List α} {V : List β}
    {P Q S sum1 sum2 b1 b2 mgfHi m fuel : Nat} {Ω : List ((((List Int × List Int) × List Int) × (List Int × List Int)))}
    {f : (((List Int × List Int) × List Int) × (List Int × List Int)) → Int}
    (hS : 0 < S) (hfm : m < 2 ^ fuel)
    (hlen : Ω.length = (U.length * U.length) ^ m * (V.length * (U.length * U.length)) ^ m)
    (hsum : sumOver Ω (fun ω => expW P Q (m * 4 + m * 8) (f ω)) = sum1 ^ m * sum2 ^ m)
    (hb1 : sum1 * S ≤ b1 * (U.length * U.length * (P ^ 4 * Q ^ 4)))
    (hb2 : sum2 * S ≤ b2 * (V.length * (U.length * U.length) * (P ^ 8 * Q ^ 8)))
    (hmgf : fpPowHi S (mulHi S b1 b2) fuel m = mgfHi) :
    MgfBound P Q (m * 4 + m * 8) Ω f mgfHi S := by
  unfold MgfBound
  rw [hsum]
  have hpair := mulHi_rat hS hb1 hb2
  have hpow := fpPowHi_sound hS hpair fuel m hfm
  rw [hmgf, Nat.mul_pow, pow_factor_eq, ← hlen] at hpow
  exact hpow

private theorem sum_pair_seqs_prod (U V : List Int) (g : Int → Nat) :
    ∀ m : Nat,
      sumOver (pairSpace (seqs U m) (seqs V m))
        (fun p => (List.ofFn fun idx : Fin m => g (p.1.getD idx.val 0 + p.2.getD idx.val 0)).prod) =
      (sumOver (pairSpace U V) (fun hd => g (hd.1 + hd.2))) ^ m
  | 0 => by change (1 : Nat) + 0 = 1; rfl
  | m + 1 => by
    have hcomm : ∀ {γ δ : Type} (l₁ : List γ) (l₂ : List δ) (F : γ → δ → Nat),
        sumOver l₁ (fun a => sumOver l₂ (fun b => F a b)) =
        sumOver l₂ (fun b => sumOver l₁ (fun a => F a b)) := by
      intro γ δ l₁ l₂ F
      induction l₁ with
      | nil => simp [sumOver_const]
      | cons a as iha => simp only [sumOver_cons, iha, sumOver_add]
    have h1 : sumOver (pairSpace (seqs U (m + 1)) (seqs V (m + 1)))
        (fun p => (List.ofFn fun idx : Fin (m + 1) => g (p.1.getD idx.val 0 + p.2.getD idx.val 0)).prod) =
        sumOver (pairSpace U V) (fun hd =>
          g (hd.1 + hd.2) *
          sumOver (pairSpace (seqs U m) (seqs V m))
            (fun tl => (List.ofFn fun idx : Fin m => g (tl.1.getD idx.val 0 + tl.2.getD idx.val 0)).prod)) := by
      unfold pairSpace
      rw [sumOver_flatMap, sumOver_flatMap, sumOver_seqs_succ]
      apply sumOver_congr; intro x _
      rw [sumOver_map]
      have hstep1 : sumOver (seqs U m) (fun xs => sumOver ((seqs V (m + 1)).map (x :: xs, ·))
          (fun p => (List.ofFn fun idx : Fin (m + 1) => g (p.1.getD idx.val 0 + p.2.getD idx.val 0)).prod)) =
          sumOver (seqs U m) (fun xs => sumOver V (fun y => sumOver (seqs V m) (fun ys =>
            g (x + y) * (List.ofFn fun idx : Fin m => g (xs.getD idx.val 0 + ys.getD idx.val 0)).prod))) := by
        apply sumOver_congr; intro xs _
        rw [sumOver_map, sumOver_seqs_succ]
        apply sumOver_congr; intro y _
        apply sumOver_congr; intro ys _
        rw [List.ofFn_succ, List.prod_cons]; rfl
      rw [hstep1, hcomm (seqs U m) V]
      apply sumOver_congr; intro y _
      rw [sumOver_congr (fun xs _ => sumOver_mul_left (g (x + y)) _ _), sumOver_mul_left]
      congr 1
      rw [sumOver_flatMap]
      apply sumOver_congr; intro xs _
      rw [sumOver_map]
    rw [h1, sumOver_congr (fun _ _ => by rw [sum_pair_seqs_prod U V g m]),
      sumOver_mul_right, Nat.pow_succ, Nat.mul_comm]

private theorem sum_fips_base5_exact (U V : List Int) (P Q : Nat) (h : Fin 256) (sgn : Bool)
    (hU_sym : Symm U) (hU_bd : ∀ x ∈ U, x.natAbs ≤ 2) (hV_bd : ∀ x ∈ V, x.natAbs ≤ 2) :
    let base5 := pairSpace
      (pairSpace (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))) (seqs V (3 * 256)))
      (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256)))
    let f5 (b : (((List Int × List Int) × List Int) × (List Int × List Int))) : Int :=
      dot (vecOfList 3 b.2.2) (vecOfList 3 b.1.1.1) h -
      dot (fun j l => vecOfList 3 b.1.1.2 j l + vecOfList 3 b.1.2 j l) (vecOfList 3 b.2.1) h
    sumOver base5 (fun b => expW P Q ((3 * 256) * 4 + (3 * 256) * 8) (if sgn then f5 b else -f5 b)) =
      (sumOver (pairSpace U U) (fun p => expW P Q 4 (p.1 * p.2))) ^ (3 * 256) *
      (sumOver (pairSpace U V) (fun hd => sumOver U (fun s => expW P Q 8 ((hd.1 + hd.2) * s)))) ^ (3 * 256) := by
  intro base5 f5
  let gEr (rVal : Int) : Nat := sumOver U (fun e => expW P Q 4 (rVal * e))
  let gUs (v : Int) : Nat := sumOver U (fun s => expW P Q 8 (v * s))
  have hsym_gEr : ∀ x : Int, gEr (-x) = gEr x := fun x => by
    unfold gEr; rw [hU_sym (fun e => expW P Q 4 (-x * e))]
    apply sumOver_congr; intro e _; congr 1; rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hsym_gUs : ∀ x : Int, gUs (-x) = gUs x := fun x => by
    unfold gUs; rw [hU_sym (fun s => expW P Q 8 (-x * s))]
    apply sumOver_congr; intro s _; congr 1; rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hsum_er_eq : sumOver U gEr = sumOver (pairSpace U U) (fun p => expW P Q 4 (p.1 * p.2)) := by
    unfold gEr pairSpace; rw [sumOver_flatMap]
    apply sumOver_congr; intro r _; rw [sumOver_map]
  let pSpace := pairSpace (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))) (seqs V (3 * 256))
  let qSpace := pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))
  have hinner : ∀ p ∈ pSpace,
      sumOver qSpace (fun q => expW P Q ((3 * 256) * 4 + (3 * 256) * 8) (if sgn then f5 (p, q) else -f5 (p, q))) =
      ((List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.1.getD idx.val 0)).prod) *
      ((List.ofFn fun idx : Fin (3 * 256) => gUs (p.1.2.getD idx.val 0 + p.2.getD idx.val 0)).prod) := by
    intro p hp
    have h11 := mem_pairSpace.mp hp
    have h111 := mem_pairSpace.mp h11.1
    obtain ⟨hlr, hmr⟩ := mem_seqs h111.1
    obtain ⟨hle1, hme1⟩ := mem_seqs h111.2
    obtain ⟨hlcu, hmcu⟩ := mem_seqs h11.2
    let fe : Vec 3 := fun j l => vecOfList 3 p.1.2 j l + vecOfList 3 p.2 j l
    have hrb : ∀ j l, (vecOfList 3 p.1.1 j l).natAbs ≤ 2 := fun j l => by
      have hi : j.val * 256 + l.val < p.1.1.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hlr.symm
      unfold vecOfList; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hU_bd _ (hmr _ (List.getElem_mem hi))
    have hfeb : ∀ j l, (fe j l).natAbs ≤ 4 := fun j l => by
      have hi1 : j.val * 256 + l.val < p.1.2.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hle1.symm
      have hi2 : j.val * 256 + l.val < p.2.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hlcu.symm
      unfold fe vecOfList
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      have := hU_bd _ (hme1 _ (List.getElem_mem hi1))
      have := hV_bd _ (hmcu _ (List.getElem_mem hi2))
      omega
    let cR : Fin (3 * 256) → Int := fun idx => if sgn then dotCoeff (vecOfList 3 p.1.1) h idx else -dotCoeff (vecOfList 3 p.1.1) h idx
    let cF : Fin (3 * 256) → Int := fun idx => if sgn then -dotCoeff fe h idx else dotCoeff fe h idx
    have hcR_bd : ∀ idx, ∀ x ∈ U, (cR idx * x).natAbs ≤ 4 := fun idx x hx => by
      rw [Int.natAbs_mul]
      have h1 : (cR idx).natAbs ≤ 2 := by
        cases sgn
        · simp only [cR, Bool.false_eq_true, ↓reduceIte]; rw [Int.natAbs_neg]; exact dotCoeff_natAbs_le hrb h idx
        · exact dotCoeff_natAbs_le hrb h idx
      exact Nat.mul_le_mul h1 (hU_bd x hx)
    have hcF_bd : ∀ idx, ∀ x ∈ U, (cF idx * x).natAbs ≤ 8 := fun idx x hx => by
      rw [Int.natAbs_mul]
      have h1 : (cF idx).natAbs ≤ 4 := by
        cases sgn
        · exact dotCoeff_natAbs_le hfeb h idx
        · simp only [cF, ↓reduceIte]; rw [Int.natAbs_neg]; exact dotCoeff_natAbs_le hfeb h idx
      exact Nat.mul_le_mul h1 (hU_bd x hx)
    have hsplit : sumOver qSpace
        (fun q => expW P Q ((3 * 256) * 4 + (3 * 256) * 8) (if sgn then f5 (p, q) else -f5 (p, q))) =
        sumOver (seqs U (3 * 256)) (fun skL => expW P Q ((3 * 256) * 8) (linComb (3 * 256) cF skL)) *
        sumOver (seqs U (3 * 256)) (fun keL => expW P Q ((3 * 256) * 4) (linComb (3 * 256) cR keL)) := by
      unfold qSpace
      rw [← sumOver_pairSpace]
      apply sumOver_congr
      intro q hq
      obtain ⟨hsk, hke⟩ := mem_pairSpace.mp hq
      have heq_f : (if sgn then f5 (p, q) else -f5 (p, q)) =
          linComb (3 * 256) cR q.2 + linComb (3 * 256) cF q.1 := by
        unfold f5
        rw [dot_vecOfList_eq_linComb q.2 (vecOfList 3 p.1.1) h, dot_left_vecOfList_eq_linComb fe q.1 h]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, cR, cF]
          have e1 : linComb (3 * 256) (fun idx => -dotCoeff (vecOfList 3 p.1.1) h idx) q.2 =
              -linComb (3 * 256) (dotCoeff (vecOfList 3 p.1.1) h) q.2 :=
            (linComb_neg (3 * 256) (dotCoeff (vecOfList 3 p.1.1) h) q.2).symm
          change -(linComb (3 * 256) (dotCoeff (vecOfList 3 p.1.1) h) q.2 -
            linComb (3 * 256) (dotCoeff fe h) q.1) =
            linComb (3 * 256) (fun idx => -dotCoeff (vecOfList 3 p.1.1) h idx) q.2 +
            linComb (3 * 256) (dotCoeff fe h) q.1
          rw [e1]; omega
        · simp only [↓reduceIte, cR, cF]
          have e2 : linComb (3 * 256) (fun idx => -dotCoeff fe h idx) q.1 =
              -linComb (3 * 256) (dotCoeff fe h) q.1 :=
            (linComb_neg (3 * 256) (dotCoeff fe h) q.1).symm
          change linComb (3 * 256) (dotCoeff (vecOfList 3 p.1.1) h) q.2 -
            linComb (3 * 256) (dotCoeff fe h) q.1 =
            linComb (3 * 256) (dotCoeff (vecOfList 3 p.1.1) h) q.2 +
            linComb (3 * 256) (fun idx => -dotCoeff fe h idx) q.1
          rw [e2]; omega
      rw [heq_f, expW_add, Nat.mul_comm]
      · exact linComb_natAbs_le _ 4 cR q.2 fun idx => by
          obtain ⟨hl, hm⟩ := mem_seqs hke
          have hi : idx.val < q.2.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hcR_bd idx _ (hm _ (List.getElem_mem hi))
      · exact linComb_natAbs_le _ 8 cF q.1 fun idx => by
          obtain ⟨hl, hm⟩ := mem_seqs hsk
          have hi : idx.val < q.1.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hcF_bd idx _ (hm _ (List.getElem_mem hi))
    rw [hsplit, sumOver_seqs_linComb P Q 8 U (3 * 256) cF hcF_bd,
      sumOver_seqs_linComb P Q 4 U (3 * 256) cR hcR_bd, Nat.mul_comm]
    have hfac1 : (List.ofFn fun idx : Fin (3 * 256) => sumOver U (fun e => expW P Q 4 (cR idx * e))).prod =
        (List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.1.getD idx.val 0)).prod := by
      rw [← prod_ofFn_inv (fun idx : Fin (3 * 256) => gEr (p.1.1.getD idx.val 0)) (permIdx h) (permIdx_twice h)]
      apply congrArg List.prod
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn]
      · intro i hi _; rw [List.length_ofFn] at hi
        rw [List.getElem_ofFn, List.getElem_ofFn]
        let idx : Fin (3 * 256) := ⟨i, hi⟩
        have hpm : cR idx = p.1.1.getD (permIdx h idx).val 0 ∨ cR idx = -(p.1.1.getD (permIdx h idx).val 0) := by
          have hna : (cR idx).natAbs = (p.1.1.getD (permIdx h idx).val 0).natAbs := by
            have h1 : (cR idx).natAbs = (dotCoeff (vecOfList 3 p.1.1) h idx).natAbs := by
              cases sgn
              · simp only [cR, Bool.false_eq_true, ↓reduceIte]; exact Int.natAbs_neg _
              · rfl
            rw [h1, dotCoeff_natAbs_eq_perm]; unfold vecOfList
            have he : (permIdx h idx).val / 256 * 256 + (permIdx h idx).val % 256 = (permIdx h idx).val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
            rw [he]
          exact Int.natAbs_eq_natAbs_iff.mp hna
        rcases hpm with heq | heq
        · rw [heq]
        · rw [heq]; exact hsym_gEr _
    have hfac2 : (List.ofFn fun idx : Fin (3 * 256) => sumOver U (fun s => expW P Q 8 (cF idx * s))).prod =
        (List.ofFn fun idx : Fin (3 * 256) => gUs (p.1.2.getD idx.val 0 + p.2.getD idx.val 0)).prod := by
      rw [← prod_ofFn_inv (fun idx : Fin (3 * 256) => gUs (p.1.2.getD idx.val 0 + p.2.getD idx.val 0)) (permIdx h) (permIdx_twice h)]
      apply congrArg List.prod
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn]
      · intro i hi _; rw [List.length_ofFn] at hi
        rw [List.getElem_ofFn, List.getElem_ofFn]
        let idx : Fin (3 * 256) := ⟨i, hi⟩
        have hpm : cF idx = p.1.2.getD (permIdx h idx).val 0 + p.2.getD (permIdx h idx).val 0 ∨
            cF idx = -(p.1.2.getD (permIdx h idx).val 0 + p.2.getD (permIdx h idx).val 0) := by
          have hna : (cF idx).natAbs = (p.1.2.getD (permIdx h idx).val 0 + p.2.getD (permIdx h idx).val 0).natAbs := by
            have h1 : (cF idx).natAbs = (dotCoeff fe h idx).natAbs := by
              cases sgn
              · rfl
              · simp only [cF, ↓reduceIte]; exact Int.natAbs_neg _
            rw [h1, dotCoeff_natAbs_eq_perm]; unfold fe vecOfList
            have he : (permIdx h idx).val / 256 * 256 + (permIdx h idx).val % 256 = (permIdx h idx).val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
            rw [he]
          exact Int.natAbs_eq_natAbs_iff.mp hna
        rcases hpm with heq | heq
        · rw [heq]
        · rw [heq]; exact hsym_gUs _
    rw [hfac1, hfac2]
  have heq_outer :
      sumOver pSpace
        (fun p => ((List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.1.getD idx.val 0)).prod) *
          ((List.ofFn fun idx : Fin (3 * 256) => gUs (p.1.2.getD idx.val 0 + p.2.getD idx.val 0)).prod)) =
      sumOver (seqs U (3 * 256)) (fun rL => (List.ofFn fun idx : Fin (3 * 256) => gEr (rL.getD idx.val 0)).prod) *
      sumOver (pairSpace (seqs U (3 * 256)) (seqs V (3 * 256)))
        (fun q => (List.ofFn fun idx : Fin (3 * 256) => gUs (q.1.getD idx.val 0 + q.2.getD idx.val 0)).prod) := by
    have hL : sumOver pSpace
        (fun p => ((List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.1.getD idx.val 0)).prod) *
          ((List.ofFn fun idx : Fin (3 * 256) => gUs (p.1.2.getD idx.val 0 + p.2.getD idx.val 0)).prod)) =
        sumOver (seqs U (3 * 256)) (fun rL =>
          (List.ofFn fun idx : Fin (3 * 256) => gEr (rL.getD idx.val 0)).prod *
          sumOver (seqs U (3 * 256)) (fun e1L =>
            sumOver (seqs V (3 * 256)) (fun cuL =>
              (List.ofFn fun idx : Fin (3 * 256) => gUs (e1L.getD idx.val 0 + cuL.getD idx.val 0)).prod))) := by
      unfold pSpace pairSpace
      rw [sumOver_flatMap, sumOver_flatMap]
      apply sumOver_congr; intro rL _
      rw [sumOver_map, ← sumOver_mul_left]
      apply sumOver_congr; intro e1L _
      rw [sumOver_map]; dsimp only; rw [sumOver_mul_left]
    have hR : sumOver (pairSpace (seqs U (3 * 256)) (seqs V (3 * 256)))
        (fun q => (List.ofFn fun idx : Fin (3 * 256) => gUs (q.1.getD idx.val 0 + q.2.getD idx.val 0)).prod) =
        sumOver (seqs U (3 * 256)) (fun e1L =>
          sumOver (seqs V (3 * 256)) (fun cuL =>
            (List.ofFn fun idx : Fin (3 * 256) => gUs (e1L.getD idx.val 0 + cuL.getD idx.val 0)).prod)) := by
      unfold pairSpace
      rw [sumOver_flatMap]
      apply sumOver_congr; intro e1L _
      rw [sumOver_map]
    rw [hL, hR, sumOver_mul_right]
  change sumOver (pairSpace pSpace qSpace) _ = _
  rw [pairSpace, sumOver_flatMap]
  have hstep : sumOver pSpace (fun p => sumOver (qSpace.map (p, ·)) (fun b =>
        expW P Q ((3 * 256) * 4 + (3 * 256) * 8) (if sgn then f5 b else -f5 b))) =
      sumOver pSpace (fun p => ((List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.1.getD idx.val 0)).prod) *
        ((List.ofFn fun idx : Fin (3 * 256) => gUs (p.1.2.getD idx.val 0 + p.2.getD idx.val 0)).prod)) := by
    apply sumOver_congr; intro p hp
    rw [sumOver_map]; exact hinner p hp
  rw [hstep, heq_outer, sumOver_seqs_prod U gEr 0 (3 * 256), hsum_er_eq,
    sum_pair_seqs_prod U V gUs (3 * 256)]


private theorem kemCertA_ok :
    2 * 2 ^ 53 * mgfA768 ≤ fpPowLo S64 ((10 * S64) / 9) 10 726 := by
  decide +kernel

private theorem pair_firstErr_congr (p₁ p₂ : Pair) (m : Seed)
    (hm : p₁.matrix = p₂.matrix) (hd : p₁.derive = p₂.derive) (hs : p₁.sample = p₂.sample) :
    p₁.firstErr m = p₂.firstErr m := by
  unfold Pair.firstErr Pair.firstLift Pair.encrypt Pair.randomness
  rw [hm, hd, hs]

/-- Polymorphic Model A per-coordinate failure bound (keeping `U` opaque so the kernel never
unfolds `seqs cbd2Space 768`). -/
private theorem seat_coord_failure_poly (U : List Int)
    (A : Mat 3) (derive : Seed → Seed × Seed) (reject : Ct → Seed)
    (e₂ : Fin 256 → Int) (m : Seed) (h : Fin 256)
    (hU_sym : Symm U) (hU_bd : ∀ x ∈ U, x.natAbs ≤ 2) (hU_len : U.length = 16)
    (hEr : sumOver (pairSpace U U) (fun p => expW 10 9 4 (p.1 * p.2)) = sumErA)
    (hAdv : sumOver (pairSpace U U) (fun p => expW 10 9 8 (((p.1.natAbs + 2 : Nat) : Int) * p.2)) = sumAdvA) :
    let space := pairSpace (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256)))
      (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256)))
    let fCoord (ω : KemSeatDraw) : Int :=
      dot (vecOfList 3 ω.2.2) (vecOfList 3 ω.1.1) h -
      dot ((pairOfDraw A derive reject e₂ ω).firstErr m) (vecOfList 3 ω.2.1) h
    space.countP (fun ω => decide (726 ≤ (fCoord ω).natAbs)) * 2 ^ 53 ≤ space.length := by
  intro space fCoord
  have hS : 0 < S64 := by decide
  have hQ : 0 < 9 := by decide
  have hQP : 9 ≤ 10 := by decide
  have hbd : ∀ ω ∈ space, (fCoord ω).natAbs ≤ (3 * 256) * 4 + (3 * 256) * 8 := by
    intro ω hω
    have houter := mem_pairSpace.mp hω
    have h1 := mem_pairSpace.mp houter.1
    have h2 := mem_pairSpace.mp houter.2
    have hrb : ∀ j l, (vecOfList 3 ω.1.1 j l).natAbs ≤ 2 := fun j l => by
      obtain ⟨hl, hm⟩ := mem_seqs h1.1
      have hi : j.val * 256 + l.val < ω.1.1.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hl.symm
      unfold vecOfList; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hU_bd _ (hm _ (List.getElem_mem hi))
    have he1b : ∀ j l, (vecOfList 3 ω.1.2 j l).natAbs ≤ 2 := fun j l => by
      obtain ⟨hl, hm⟩ := mem_seqs h1.2
      have hi : j.val * 256 + l.val < ω.1.2.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hl.symm
      unfold vecOfList; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hU_bd _ (hm _ (List.getElem_mem hi))
    have hfe_bd : ∀ j l, ((pairOfDraw A derive reject e₂ ω).firstErr m j l).natAbs ≤ 4 := fun j l =>
      Nat.le_trans (Pair.firstErr_le (pairOfDraw A derive reject e₂ ω) m he1b j l)
        (Nat.add_le_add_right (he1b j l) 2)
    have hd1 : (dot (vecOfList 3 ω.2.2) (vecOfList 3 ω.1.1) h).natAbs ≤ (3 * 256) * 4 := by
      rw [dot_vecOfList_eq_linComb]
      exact linComb_natAbs_le _ 4 _ _ fun idx => by
        obtain ⟨hl, hm⟩ := mem_seqs h2.2
        have hi : idx.val < ω.2.2.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Int.natAbs_mul]
        exact Nat.mul_le_mul (dotCoeff_natAbs_le hrb h idx) (hU_bd _ (hm _ (List.getElem_mem hi)))
    have hd2 : (dot ((pairOfDraw A derive reject e₂ ω).firstErr m) (vecOfList 3 ω.2.1) h).natAbs ≤ (3 * 256) * 8 := by
      rw [dot_left_vecOfList_eq_linComb]
      exact linComb_natAbs_le _ 8 _ _ fun idx => by
        obtain ⟨hl, hm⟩ := mem_seqs h2.1
        have hi : idx.val < ω.2.1.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Int.natAbs_mul]
        exact Nat.mul_le_mul (dotCoeff_natAbs_le hfe_bd h idx) (hU_bd _ (hm _ (List.getElem_mem hi)))
    have htri : ∀ x y : Int, (x - y).natAbs ≤ x.natAbs + y.natAbs := fun x y => by omega
    exact Nat.le_trans (htri _ _) (Nat.add_le_add hd1 hd2)
  have hmgf_sgn : ∀ sgn : Bool,
      MgfBound 10 9 ((3 * 256) * 4 + (3 * 256) * 8) space
        (fun ω => if sgn then fCoord ω else -fCoord ω) mgfA768 S64 := by
    intro sgn
    let gEr (rVal : Int) : Nat := sumOver U (fun e => expW 10 9 4 ((rVal.natAbs : Int) * e))
    let gAdv (e1Val : Int) : Nat := sumOver U (fun s => expW 10 9 8 (((e1Val.natAbs + 2 : Nat) : Int) * s))
    have hsum_er_eq : sumOver U gEr = sumErA := by
      rw [← hEr]
      unfold gEr pairSpace
      rw [sumOver_flatMap]
      apply sumOver_congr
      intro r _
      rw [sumOver_map]
      by_cases hr0 : 0 ≤ r
      · have heq : (r.natAbs : Int) = r := by omega
        rw [heq]
      · have heq : (r.natAbs : Int) = -r := by omega
        rw [heq]
        have hsym := hU_sym (fun e => expW 10 9 4 (r * e))
        rw [hsym]
        apply sumOver_congr; intro e _
        congr 1; rw [Int.neg_mul, Int.mul_neg]
    have hsum_adv_eq : sumOver U gAdv = sumAdvA := by
      rw [← hAdv]
      unfold gAdv pairSpace
      rw [sumOver_flatMap]
      apply sumOver_congr; intro e1 _; rw [sumOver_map]
    let half := pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))
    have hinner : ∀ p ∈ half,
        sumOver half
          (fun q => expW 10 9 ((3 * 256) * 4 + (3 * 256) * 8)
            (if sgn then fCoord (p, q) else -fCoord (p, q))) ≤
        ((List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.getD idx.val 0)).prod) *
        ((List.ofFn fun idx : Fin (3 * 256) => gAdv (p.2.getD idx.val 0)).prod) := by
      intro p hp
      obtain ⟨hrp, he1p⟩ := mem_pairSpace.mp hp
      obtain ⟨hlr, hmr⟩ := mem_seqs hrp
      obtain ⟨hle1, hme1⟩ := mem_seqs he1p
      have hrb : ∀ j l, (vecOfList 3 p.1 j l).natAbs ≤ 2 := fun j l => by
        have hi : j.val * 256 + l.val < p.1.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hlr.symm
        unfold vecOfList; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hU_bd _ (hmr _ (List.getElem_mem hi))
      have he1b : ∀ j l, (vecOfList 3 p.2 j l).natAbs ≤ 2 := fun j l => by
        have hi : j.val * 256 + l.val < p.2.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hle1.symm
        unfold vecOfList; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hU_bd _ (hme1 _ (List.getElem_mem hi))
      let pRef := pairOfDraw A derive reject e₂ (p, ([], []))
      let fe : Vec 3 := pRef.firstErr m
      have hfe_indep : ∀ q, (pairOfDraw A derive reject e₂ (p, q)).firstErr m = fe :=
        fun q => pair_firstErr_congr _ _ m rfl rfl rfl
      have hfe_le : ∀ j l, (fe j l).natAbs ≤ (vecOfList 3 p.2 j l).natAbs + 2 :=
        fun j l => Pair.firstErr_le pRef m he1b j l
      have hfe_bd : ∀ j l, (fe j l).natAbs ≤ 4 := fun j l =>
        Nat.le_trans (hfe_le j l) (Nat.add_le_add_right (he1b j l) 2)
      let cR : Fin (3 * 256) → Int := fun idx => if sgn then dotCoeff (vecOfList 3 p.1) h idx else -dotCoeff (vecOfList 3 p.1) h idx
      let cF : Fin (3 * 256) → Int := fun idx => if sgn then -dotCoeff fe h idx else dotCoeff fe h idx
      have hcR_bd : ∀ idx, ∀ x ∈ U, (cR idx * x).natAbs ≤ 4 := fun idx x hx => by
        rw [Int.natAbs_mul]
        have h1 : (cR idx).natAbs ≤ 2 := by
          cases sgn
          · simp only [cR, Bool.false_eq_true, ↓reduceIte]; rw [Int.natAbs_neg]; exact dotCoeff_natAbs_le hrb h idx
          · exact dotCoeff_natAbs_le hrb h idx
        exact Nat.mul_le_mul h1 (hU_bd x hx)
      have hcF_bd : ∀ idx, ∀ x ∈ U, (cF idx * x).natAbs ≤ 8 := fun idx x hx => by
        rw [Int.natAbs_mul]
        have h1 : (cF idx).natAbs ≤ 4 := by
          cases sgn
          · exact dotCoeff_natAbs_le hfe_bd h idx
          · simp only [cF, ↓reduceIte]; rw [Int.natAbs_neg]; exact dotCoeff_natAbs_le hfe_bd h idx
        exact Nat.mul_le_mul h1 (hU_bd x hx)
      have hsplit : sumOver half
          (fun q => expW 10 9 ((3 * 256) * 4 + (3 * 256) * 8)
            (if sgn then fCoord (p, q) else -fCoord (p, q))) =
          sumOver (seqs U (3 * 256)) (fun skL => expW 10 9 ((3 * 256) * 8) (linComb (3 * 256) cF skL)) *
          sumOver (seqs U (3 * 256)) (fun keL => expW 10 9 ((3 * 256) * 4) (linComb (3 * 256) cR keL)) := by
        unfold half
        rw [← sumOver_pairSpace]
        apply sumOver_congr
        intro q hq
        obtain ⟨hsk, hke⟩ := mem_pairSpace.mp hq
        have heq_f : (if sgn then fCoord (p, q) else -fCoord (p, q)) =
            linComb (3 * 256) cR q.2 + linComb (3 * 256) cF q.1 := by
          unfold fCoord; dsimp only
          rw [hfe_indep q, dot_vecOfList_eq_linComb q.2 (vecOfList 3 p.1) h,
            dot_left_vecOfList_eq_linComb fe q.1 h]
          cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte, cR, cF]
            have e1 : linComb (3 * 256) (fun idx => -dotCoeff (vecOfList 3 p.1) h idx) q.2 =
                -linComb (3 * 256) (dotCoeff (vecOfList 3 p.1) h) q.2 :=
              (linComb_neg (3 * 256) (dotCoeff (vecOfList 3 p.1) h) q.2).symm
            change -(linComb (3 * 256) (dotCoeff (vecOfList 3 p.1) h) q.2 -
              linComb (3 * 256) (dotCoeff fe h) q.1) =
              linComb (3 * 256) (fun idx => -dotCoeff (vecOfList 3 p.1) h idx) q.2 +
              linComb (3 * 256) (dotCoeff fe h) q.1
            rw [e1]; omega
          · simp only [↓reduceIte, cR, cF]
            have e2 : linComb (3 * 256) (fun idx => -dotCoeff fe h idx) q.1 =
                -linComb (3 * 256) (dotCoeff fe h) q.1 :=
              (linComb_neg (3 * 256) (dotCoeff fe h) q.1).symm
            change linComb (3 * 256) (dotCoeff (vecOfList 3 p.1) h) q.2 -
              linComb (3 * 256) (dotCoeff fe h) q.1 =
              linComb (3 * 256) (dotCoeff (vecOfList 3 p.1) h) q.2 +
              linComb (3 * 256) (fun idx => -dotCoeff fe h idx) q.1
            rw [e2]; omega
        rw [heq_f, expW_add, Nat.mul_comm]
        · exact linComb_natAbs_le _ 4 cR q.2 fun idx => by
            obtain ⟨hl, hm⟩ := mem_seqs hke
            have hi : idx.val < q.2.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hcR_bd idx _ (hm _ (List.getElem_mem hi))
        · exact linComb_natAbs_le _ 8 cF q.1 fun idx => by
            obtain ⟨hl, hm⟩ := mem_seqs hsk
            have hi : idx.val < q.1.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hcF_bd idx _ (hm _ (List.getElem_mem hi))
      rw [hsplit, sumOver_seqs_linComb 10 9 8 U (3 * 256) cF hcF_bd,
        sumOver_seqs_linComb 10 9 4 U (3 * 256) cR hcR_bd, Nat.mul_comm]
      have hprod_le : ∀ (m' : Nat) (u v : Fin m' → Nat), (∀ i, u i ≤ v i) →
          (List.ofFn u).prod ≤ (List.ofFn v).prod := by
        intro m' u v huv
        induction m' with
        | zero => simp
        | succ m' ih =>
          rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
          exact Nat.mul_le_mul (huv 0) (ih (fun i => u i.succ) (fun i => v i.succ) (fun i => huv i.succ))
      have hfac1 : (List.ofFn fun idx : Fin (3 * 256) => sumOver U (fun e => expW 10 9 4 (cR idx * e))).prod ≤
          (List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.getD idx.val 0)).prod := by
        rw [← prod_ofFn_inv (fun idx : Fin (3 * 256) => gEr (p.1.getD idx.val 0)) (permIdx h) (permIdx_twice h)]
        apply hprod_le
        intro idx
        have ha : (cR idx).natAbs ≤ (p.1.getD (permIdx h idx).val 0).natAbs := by
          have h1 : (cR idx).natAbs = (dotCoeff (vecOfList 3 p.1) h idx).natAbs := by
            cases sgn
            · simp only [cR, Bool.false_eq_true, ↓reduceIte]; exact Int.natAbs_neg _
            · rfl
          rw [h1, dotCoeff_natAbs_eq_perm]; unfold vecOfList
          have he : (permIdx h idx).val / 256 * 256 + (permIdx h idx).val % 256 = (permIdx h idx).val := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          rw [he]; exact Nat.le_refl _
        have h2 : (p.1.getD (permIdx h idx).val 0).natAbs ≤ 2 := by
          have hi : (permIdx h idx).val < p.1.length := Nat.lt_of_lt_of_eq (permIdx h idx).isLt hlr.symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hU_bd _ (hmr _ (List.getElem_mem hi))
        exact hU_sym.scale_le hQP hU_bd ha (by omega)
      have hfac2 : (List.ofFn fun idx : Fin (3 * 256) => sumOver U (fun s => expW 10 9 8 (cF idx * s))).prod ≤
          (List.ofFn fun idx : Fin (3 * 256) => gAdv (p.2.getD idx.val 0)).prod := by
        rw [← prod_ofFn_inv (fun idx : Fin (3 * 256) => gAdv (p.2.getD idx.val 0)) (permIdx h) (permIdx_twice h)]
        apply hprod_le
        intro idx
        have ha : (cF idx).natAbs ≤ (p.2.getD (permIdx h idx).val 0).natAbs + 2 := by
          have h1 : (cF idx).natAbs = (dotCoeff fe h idx).natAbs := by
            cases sgn
            · rfl
            · simp only [cF, ↓reduceIte]; exact Int.natAbs_neg _
          rw [h1, dotCoeff_natAbs_eq_perm]
          have hle := hfe_le ⟨(permIdx h idx).val / 256, by have := (permIdx h idx).isLt; omega⟩
            ⟨(permIdx h idx).val % 256, Nat.mod_lt _ (by decide)⟩
          unfold vecOfList at hle
          have he : (permIdx h idx).val / 256 * 256 + (permIdx h idx).val % 256 = (permIdx h idx).val := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          rwa [he] at hle
        have h2 : (p.2.getD (permIdx h idx).val 0).natAbs ≤ 2 := by
          have hi : (permIdx h idx).val < p.2.length := Nat.lt_of_lt_of_eq (permIdx h idx).isLt hle1.symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hU_bd _ (hme1 _ (List.getElem_mem hi))
        exact hU_sym.scale_le hQP hU_bd ha (by omega)
      exact Nat.mul_le_mul hfac1 hfac2
    have htotal_sum :
        sumOver space (fun ω => expW 10 9 ((3 * 256) * 4 + (3 * 256) * 8)
          (if sgn then fCoord ω else -fCoord ω)) ≤ sumErA ^ (3 * 256) * sumAdvA ^ (3 * 256) := by
      change sumOver (pairSpace half half) _ ≤ _
      rw [pairSpace, sumOver_flatMap]
      have h1 : sumOver half (fun p => sumOver (half.map (p, ·)) (fun ω =>
            expW 10 9 ((3 * 256) * 4 + (3 * 256) * 8) (if sgn then fCoord ω else -fCoord ω))) ≤
          sumOver half (fun p => ((List.ofFn fun idx : Fin (3 * 256) => gEr (p.1.getD idx.val 0)).prod) *
            ((List.ofFn fun idx : Fin (3 * 256) => gAdv (p.2.getD idx.val 0)).prod)) := by
        apply sumOver_le; intro p hp
        rw [sumOver_map]
        exact hinner p hp
      have h2 := sumOver_pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))
        (fun rL => (List.ofFn fun idx : Fin (3 * 256) => gEr (rL.getD idx.val 0)).prod)
        (fun e1L => (List.ofFn fun idx : Fin (3 * 256) => gAdv (e1L.getD idx.val 0)).prod)
      rw [h2, sumOver_seqs_prod U gEr 0 (3 * 256),
        sumOver_seqs_prod U gAdv 0 (3 * 256), hsum_er_eq, hsum_adv_eq] at h1
      exact h1
    have hlen_space : space.length =
        (U.length * U.length) ^ (3 * 256) * (U.length * U.length) ^ (3 * 256) :=
      len_four_seqs U (3 * 256)
    have hb1 : sumErA * S64 ≤ baseErA * (U.length * U.length * (10 ^ 4 * 9 ^ 4)) := by
      rw [hU_len]; exact ceilDiv_sound (by decide) _
    have hb2 : sumAdvA * S64 ≤ baseAdvA * (U.length * U.length * (10 ^ 8 * 9 ^ 8)) := by
      rw [hU_len]; exact ceilDiv_sound (by decide) _
    exact mgf_of_four_sum hS (by decide : 3 * 256 < 2 ^ 10) hlen_space htotal_sum hb1 hb2 rfl
  have hpos_m : MgfBound 10 9 ((3 * 256) * 4 + (3 * 256) * 8) space fCoord mgfA768 S64 := hmgf_sgn true
  have hneg_m : MgfBound 10 9 ((3 * 256) * 4 + (3 * 256) * 8) space (fun ω => -fCoord ω) mgfA768 S64 := hmgf_sgn false
  exact MgfBound.tail_of_fp hQ hQP hS (by decide) (by decide) hbd hpos_m hneg_m kemCertA_ok

/-- **Zero-heuristic ML-KEM-768 per-seat failure bound directly on actual `Pair.inside`**:
for ANY public matrix `A : Mat 3`, ANY `derive`, `reject`, ANY `m : Seed`, and ANY `|e₂| ≤ 2`,
the exact fraction of FIPS 203 `CBD₂` draws `(r, e₁, sk, keyErr)` on which `Pair.inside m = false`
is at most `2⁻⁴⁵` (with ZERO uniform-rounding or independent-rounding assumption). -/
theorem mlkem768_seat_inside_failure_unconditional
    (A : Mat 3) (derive : Seed → Seed × Seed) (reject : Ct → Seed)
    (e₂ : Fin 256 → Int) (he₂ : ∀ h : Fin 256, (e₂ h).natAbs ≤ 2) (m : Seed) :
    kemSeatDrawSpace.countP (fun ω => !(pairOfDraw A derive reject e₂ ω).inside m) * 2 ^ 45 ≤
      kemSeatDrawSpace.length := by
  let fCoord (h : Fin 256) (ω : KemSeatDraw) : Int :=
    dot (vecOfList 3 ω.2.2) (vecOfList 3 ω.1.1) h -
    dot ((pairOfDraw A derive reject e₂ ω).firstErr m) (vecOfList 3 ω.2.1) h
  have hcoord : ∀ h : Fin 256,
      kemSeatDrawSpace.countP (fun ω => decide (726 ≤ (fCoord h ω).natAbs)) * 2 ^ 53 ≤
        kemSeatDrawSpace.length := fun h =>
    seat_coord_failure_poly cbd2Space A derive reject e₂ m h
      cbd2Space_symm cbd2Space_bound cbd2Space_length sumErA_eq sumAdvA_eq
  -- Union bound over all 256 coordinates `h : Fin 256`, connecting directly to `Pair.inside_of_products`!
  let events : List (KemSeatDraw → Bool) :=
    (List.finRange 256).map fun h => fun ω => decide (726 ≤ (fCoord h ω).natAbs)
  have hsub : kemSeatDrawSpace.countP (fun ω => !(pairOfDraw A derive reject e₂ ω).inside m) ≤
      kemSeatDrawSpace.countP (fun ω => events.any (· ω)) := by
    apply countP_mono
    intro ω hω hbad
    rw [Bool.not_eq_true'] at hbad
    rw [List.any_eq_true]
    have hnot : ¬ ∀ h : Fin 256, (fCoord h ω).natAbs ≤ 725 := by
      intro hall
      have hinside : (pairOfDraw A derive reject e₂ ω).inside m = true := by
        apply Pair.inside_of_products
        intro h
        have hke_eq : (pairOfDraw A derive reject e₂ ω).keyErr = vecOfList 3 ω.2.2 := by
          funext j l
          have h2 := (mem_pairSpace.mp hω).2
          obtain ⟨hl, hm⟩ := mem_seqs (mem_pairSpace.mp h2).2
          have hi : j.val * 256 + l.val < ω.2.2.length := by omega
          have hkeb : (vecOfList 3 ω.2.2 j l).natAbs ≤ 2 := by
            unfold vecOfList; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact cbd2Space_bound _ (hm _ (List.getElem_mem hi))
          unfold Pair.keyErr err pairOfDraw
          dsimp only
          have hsub' : mv A (vecOfList 3 ω.2.1) j l + vecOfList 3 ω.2.2 j l -
              mv A (vecOfList 3 ω.2.1) j l = vecOfList 3 ω.2.2 j l := by omega
          rw [hsub', center_small (q := 3329) (y := vecOfList 3 ω.2.2 j l) rfl (by omega) (by omega)]
        have hsp : (pairOfDraw A derive reject e₂ ω).shortProduct m h = fCoord h ω + e₂ h := by
          unfold Pair.shortProduct fCoord
          rw [hke_eq]; rfl
        have h1 := hall h
        have h2 := he₂ h
        rw [hsp]; omega
      rw [hinside] at hbad; cases hbad
    have ⟨h, hgt⟩ : ∃ h : Fin 256, ¬ (fCoord h ω).natAbs ≤ 725 :=
      Classical.byContradiction fun hc => hnot fun h => Classical.byContradiction fun hn => hc ⟨h, hn⟩
    exact ⟨fun ω' => decide (726 ≤ (fCoord h ω').natAbs),
      List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩, decide_eq_true (Nat.lt_of_not_le hgt)⟩
  have hunion := countP_any_uniform_le (l := kemSeatDrawSpace) (bs := events) (N := 1) (D := 2 ^ 53)
    fun b hb => by
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp hb
      rw [Nat.one_mul]; exact hcoord h
  have hlen : events.length = 256 := by unfold events; rw [List.length_map, List.length_finRange]
  rw [hlen, Nat.mul_one] at hunion
  have hpow : 2 ^ 53 = 256 * 2 ^ 45 := by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
  calc 256 * (kemSeatDrawSpace.countP (fun ω => !(pairOfDraw A derive reject e₂ ω).inside m) * 2 ^ 45)
      = kemSeatDrawSpace.countP (fun ω => !(pairOfDraw A derive reject e₂ ω).inside m) * 2 ^ 53 := by
        rw [hpow, Nat.mul_comm 256, Nat.mul_assoc, Nat.mul_comm (2 ^ 45)]
    _ ≤ kemSeatDrawSpace.countP (fun ω => events.any (· ω)) * 2 ^ 53 := Nat.mul_le_mul_right _ hsub
    _ ≤ 256 * kemSeatDrawSpace.length := hunion

/-- **Zero-heuristic `n`-seat roster failure bound**: over `n` independent ML-KEM-768 seat draws,
the fraction of draws on which ANY seat fails `Pair.inside` (so `Roster.GoodKey` fails) is at most
`n · 2⁻⁴⁵` (for arbitrary seat matrices `As` and arbitrary `|e₂| ≤ 2`). -/
theorem mlkem768_roster_bad_draw_unconditional (n : Nat)
    (As : Nat → Mat 3) (derive : Nat → Seed → Seed × Seed) (reject : Nat → Ct → Seed)
    (e₂ : Nat → Fin 256 → Int) (he₂ : ∀ i < n, ∀ h : Fin 256, (e₂ i h).natAbs ≤ 2)
    (ms : Nat → Seed) :
    let d0 : KemSeatDraw := (([], []), ([], []))
    (seqs kemSeatDrawSpace n).countP
      (fun draws => !((List.range n).all fun i =>
        (pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i d0)).inside (ms i))) * 2 ^ 45 ≤
      n * (seqs kemSeatDrawSpace n).length := by
  intro d0
  let events : List (List KemSeatDraw → Bool) :=
    (List.range n).map fun i => fun draws =>
      !(pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i d0)).inside (ms i)
  have hsub : (seqs kemSeatDrawSpace n).countP
      (fun draws => !((List.range n).all fun i =>
        (pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i d0)).inside (ms i))) ≤
      (seqs kemSeatDrawSpace n).countP (fun draws => events.any (· draws)) := by
    apply countP_mono
    intro draws _ hbad
    rw [Bool.not_eq_true'] at hbad
    rw [List.any_eq_true]
    have hnot : ¬ ((List.range n).all fun i =>
        (pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i d0)).inside (ms i)) = true := by
      rw [hbad]; decide
    rw [List.all_eq_true] at hnot
    have ⟨i, hi, hni⟩ : ∃ i ∈ List.range n,
        ¬ (pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i d0)).inside (ms i) = true :=
      Classical.byContradiction fun hc => hnot fun i hi => Classical.byContradiction fun hn => hc ⟨i, hi, hn⟩
    refine ⟨fun ds => !(pairOfDraw (As i) (derive i) (reject i) (e₂ i) (ds.getD i d0)).inside (ms i),
      List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    dsimp only
    cases h : (pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i d0)).inside (ms i)
    · rfl
    · exact absurd h hni
  have hpos : 0 < kemSeatDrawSpace.length :=
    pos_four_seqs cbd2Space (3 * 256) (by rw [cbd2Space_length]; decide)
  have hunion := countP_any_uniform_le (l := seqs kemSeatDrawSpace n) (bs := events) (N := 1) (D := 2 ^ 45)
    fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      have hi' : i < n := List.mem_range.mp hi
      have hcoord := countP_seqs_coord kemSeatDrawSpace
        (fun ω => !(pairOfDraw (As i) (derive i) (reject i) (e₂ i) ω).inside (ms i)) d0 hi'
      have hseat := mlkem768_seat_inside_failure_unconditional (As i) (derive i) (reject i) (e₂ i) (he₂ i hi') (ms i)
      rw [Nat.one_mul]
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc (seqs kemSeatDrawSpace n).countP
            (fun ds => !(pairOfDraw (As i) (derive i) (reject i) (e₂ i) (ds.getD i d0)).inside (ms i)) *
            2 ^ 45 * kemSeatDrawSpace.length
          = (seqs kemSeatDrawSpace n).countP
              (fun ds => !(pairOfDraw (As i) (derive i) (reject i) (e₂ i) (ds.getD i d0)).inside (ms i)) *
              kemSeatDrawSpace.length * 2 ^ 45 := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 45), ← Nat.mul_assoc]
        _ = kemSeatDrawSpace.countP
              (fun ω => !(pairOfDraw (As i) (derive i) (reject i) (e₂ i) ω).inside (ms i)) * 2 ^ 45 *
              (seqs kemSeatDrawSpace n).length := by
            rw [hcoord, Nat.mul_assoc, Nat.mul_comm (seqs kemSeatDrawSpace n).length, ← Nat.mul_assoc]
        _ ≤ kemSeatDrawSpace.length * (seqs kemSeatDrawSpace n).length := Nat.mul_le_mul_right _ hseat
        _ = (seqs kemSeatDrawSpace n).length * kemSeatDrawSpace.length := Nat.mul_comm _ _
  have hlen : events.length = n := by unfold events; rw [List.length_map, List.length_range]
  rw [hlen, Nat.mul_one] at hunion
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hunion

/-! ### Model B: FIPS 203 independent `ℤ₃₃₂₉` 10-bit rounding bound (`≤ 2⁻¹⁵³`/seat, `≤ 2⁻¹⁴²` for `n ≤ 2048`) -/

def round10Val (x : Nat) : Int :=
  center 3329 (Pair.liftSymbol 1024 (compress 3329 1024 (x : Int)) - (x : Int))

def round10Dist : List Int := (List.range 3329).map round10Val

theorem round10Dist_bound : ∀ x ∈ round10Dist, x.natAbs ≤ 2 := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact Pair.round10 (y : Int)

theorem round10_counts :
    (List.range 3329).countP (fun x => decide (round10Val x = -2)) = 128 ∧
    (List.range 3329).countP (fun x => decide (round10Val x = -1)) = 1024 ∧
    (List.range 3329).countP (fun x => decide (round10Val x = 0)) = 1024 ∧
    (List.range 3329).countP (fun x => decide (round10Val x = 1)) = 1024 ∧
    (List.range 3329).countP (fun x => decide (round10Val x = 2)) = 129 := by
  decide +kernel

theorem sumOver_round10Dist (g : Int → Nat) :
    sumOver round10Dist g =
      128 * g (-2) + 1024 * g (-1) + 1024 * g 0 + 1024 * g 1 + 129 * g 2 := by
  have haux : ∀ (l : List Nat), (∀ x ∈ l, (round10Val x).natAbs ≤ 2) →
      sumOver (l.map round10Val) g =
        l.countP (fun x => decide (round10Val x = -2)) * g (-2) +
        l.countP (fun x => decide (round10Val x = -1)) * g (-1) +
        l.countP (fun x => decide (round10Val x = 0)) * g 0 +
        l.countP (fun x => decide (round10Val x = 1)) * g 1 +
        l.countP (fun x => decide (round10Val x = 2)) * g 2 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hb
      have hx := hb x (by simp)
      have hrest := ih fun y hy => hb y (by simp [hy])
      simp only [List.map_cons, sumOver_cons, List.countP_cons, hrest]
      have hcases : round10Val x = -2 ∨ round10Val x = -1 ∨ round10Val x = 0 ∨
          round10Val x = 1 ∨ round10Val x = 2 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] <;> simp [Nat.add_mul] <;> omega
  rw [round10Dist, haux (List.range 3329) (fun x _ => Pair.round10 (x : Int))]
  obtain ⟨c1, c2, c3, c4, c5⟩ := round10_counts
  rw [c1, c2, c3, c4, c5]

private def sumErB : Nat := cbd2Weighted fun r => cbd2Weighted fun e => expW 27 20 4 (r * e)
private def sumUsB : Nat :=
  128 * (cbd2Weighted fun e1 => cbd2Weighted fun s => expW 27 20 8 ((e1 + -2) * s)) +
  1024 * (cbd2Weighted fun e1 => cbd2Weighted fun s => expW 27 20 8 ((e1 + -1) * s)) +
  1024 * (cbd2Weighted fun e1 => cbd2Weighted fun s => expW 27 20 8 ((e1 + 0) * s)) +
  1024 * (cbd2Weighted fun e1 => cbd2Weighted fun s => expW 27 20 8 ((e1 + 1) * s)) +
  129 * (cbd2Weighted fun e1 => cbd2Weighted fun s => expW 27 20 8 ((e1 + 2) * s))
private def sumE2B : Nat := cbd2Weighted fun x => expW 27 20 2 x
private def baseErB : Nat := ceilDiv (sumErB * S64) (256 * (27 ^ 4 * 20 ^ 4))
private def baseUsB : Nat := ceilDiv (sumUsB * S64) (3329 * 256 * (27 ^ 8 * 20 ^ 8))
private def baseE2B : Nat := ceilDiv (sumE2B * S64) (16 * (27 ^ 2 * 20 ^ 2))
private def mgfB : Nat := mulHi S64 (fpPowHi S64 (mulHi S64 baseErB baseUsB) 10 (3 * 256)) baseE2B

private theorem sumErB_eq :
    sumOver (pairSpace cbd2Space cbd2Space) (fun p => expW 27 20 4 (p.1 * p.2)) = sumErB := by
  unfold pairSpace sumErB cbd2Weighted
  rw [sumOver_flatMap, sumOver_congr (fun r _ => by rw [sumOver_map, sumOver_cbd2Space]), sumOver_cbd2Space]

private theorem sumE2B_eq : sumOver cbd2Space (fun x => expW 27 20 2 x) = sumE2B :=
  sumOver_cbd2Space _

private theorem kemCertB_ok :
    2 * 2 ^ 161 * mgfB ≤ fpPowLo S64 ((27 * S64) / 20) 10 728 := by
  decide +kernel

/-- Joint FIPS 203 ML-KEM-768 seat draw space `(r, e₁, c_u, sk, keyErr, e₂)` with exact `ℤ₃₃₂₉`
10-bit compression rounding `round10Dist`. -/
abbrev FipsSeatDraw := (((List Int × List Int) × List Int) × (List Int × List Int)) × List Int

def fipsSeatDrawSpace : List FipsSeatDraw :=
  pairSpace
    (pairSpace
      (pairSpace (pairSpace (seqs cbd2Space (3 * 256)) (seqs cbd2Space (3 * 256)))
        (seqs round10Dist (3 * 256)))
      (pairSpace (seqs cbd2Space (3 * 256)) (seqs cbd2Space (3 * 256))))
    (seqs cbd2Space 256)

def fipsShortProduct (ω : FipsSeatDraw) (h : Fin 256) : Int :=
  let r := vecOfList 3 ω.1.1.1.1
  let e1 := vecOfList 3 ω.1.1.1.2
  let cu := vecOfList 3 ω.1.1.2
  let sk := vecOfList 3 ω.1.2.1
  let ke := vecOfList 3 ω.1.2.2
  let fe : Vec 3 := fun j l => e1 j l + cu j l
  dot ke r h - dot fe sk h + ω.2.getD h.val 0

/-- Polymorphic FIPS-203 per-coordinate failure bound (keeping `U`, `V` opaque to prevent
kernel reduction of `round10Dist` and `seqs ... 768`). -/
private theorem fips_coord_failure_poly (U V : List Int) (space : List FipsSeatDraw) (h : Fin 256)
    (hspace : space = pairSpace
      (pairSpace
        (pairSpace (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))) (seqs V (3 * 256)))
        (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))))
      (seqs U 256))
    (hU_sym : Symm U) (hU_bd : ∀ x ∈ U, x.natAbs ≤ 2) (hV_bd : ∀ x ∈ V, x.natAbs ≤ 2)
    (hU_len : U.length = 16) (hV_len : V.length = 3329)
    (hEr : sumOver (pairSpace U U) (fun p => expW 27 20 4 (p.1 * p.2)) = sumErB)
    (hUs : sumOver (pairSpace U V) (fun hd => sumOver U (fun s => expW 27 20 8 ((hd.1 + hd.2) * s))) = sumUsB)
    (hE2 : sumOver U (fun x => expW 27 20 2 x) = sumE2B) :
    space.countP (fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)) * 2 ^ 161 ≤ space.length := by
  subst hspace
  let space := pairSpace
    (pairSpace
      (pairSpace (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))) (seqs V (3 * 256)))
      (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))))
    (seqs U 256)
  change space.countP (fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)) * 2 ^ 161 ≤ space.length
  have hS : 0 < S64 := by decide
  have hQ : 0 < 20 := by decide
  have hQP : 20 ≤ 27 := by decide
  let base5 := pairSpace
    (pairSpace (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256))) (seqs V (3 * 256)))
    (pairSpace (seqs U (3 * 256)) (seqs U (3 * 256)))
  let marg := pairSpace base5 U
  let f5 (b : (((List Int × List Int) × List Int) × (List Int × List Int))) : Int :=
    dot (vecOfList 3 b.2.2) (vecOfList 3 b.1.1.1) h -
    dot (fun j l => vecOfList 3 b.1.1.2 j l + vecOfList 3 b.1.2 j l) (vecOfList 3 b.2.1) h
  let f6 (p : ((((List Int × List Int) × List Int) × (List Int × List Int))) × Int) : Int := f5 p.1 + p.2
  have hsp : space = pairSpace base5 (seqs U 256) := rfl
  have hproj :
      space.countP (fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)) * U.length =
      marg.countP (fun p => decide (728 ≤ (f6 p).natAbs)) * (seqs U 256).length := by
    rw [hsp]; unfold marg
    simp only [countP_eq_sumOver, pairSpace, sumOver_flatMap, sumOver_map]
    rw [← sumOver_mul_right, ← sumOver_mul_right]
    apply sumOver_congr
    intro b _
    have hc := countP_seqs_coord U (fun x => decide (728 ≤ (f5 b + x).natAbs)) 0 h.isLt
    rw [countP_eq_sumOver, countP_eq_sumOver] at hc
    exact hc
  have hbd_f5 : ∀ b ∈ base5, (f5 b).natAbs ≤ (3 * 256) * 4 + (3 * 256) * 8 := by
    intro b hb
    have h1 := mem_pairSpace.mp hb
    have h11 := mem_pairSpace.mp h1.1
    have h111 := mem_pairSpace.mp h11.1
    have h12 := mem_pairSpace.mp h1.2
    have hrb : ∀ j l, (vecOfList 3 b.1.1.1 j l).natAbs ≤ 2 := fun j l => by
      obtain ⟨hl, hm⟩ := mem_seqs h111.1
      have hi : j.val * 256 + l.val < b.1.1.1.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hl.symm
      unfold vecOfList; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hU_bd _ (hm _ (List.getElem_mem hi))
    have hfeb : ∀ j l, (vecOfList 3 b.1.1.2 j l + vecOfList 3 b.1.2 j l).natAbs ≤ 4 := fun j l => by
      obtain ⟨hl1, hm1⟩ := mem_seqs h111.2; obtain ⟨hl2, hm2⟩ := mem_seqs h11.2
      have hi1 : j.val * 256 + l.val < b.1.1.2.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hl1.symm
      have hi2 : j.val * 256 + l.val < b.1.2.length := Nat.lt_of_lt_of_eq (idx_lt_768 j l) hl2.symm
      unfold vecOfList
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      have := hU_bd _ (hm1 _ (List.getElem_mem hi1))
      have := hV_bd _ (hm2 _ (List.getElem_mem hi2))
      omega
    have hd1 : (dot (vecOfList 3 b.2.2) (vecOfList 3 b.1.1.1) h).natAbs ≤ (3 * 256) * 4 := by
      rw [dot_vecOfList_eq_linComb]
      exact linComb_natAbs_le _ 4 _ _ fun idx => by
        obtain ⟨hl, hm⟩ := mem_seqs h12.2
        have hi : idx.val < b.2.2.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (dotCoeff_natAbs_le hrb h idx) (hU_bd _ (hm _ (List.getElem_mem hi)))
    have hd2 : (dot (fun j l => vecOfList 3 b.1.1.2 j l + vecOfList 3 b.1.2 j l) (vecOfList 3 b.2.1) h).natAbs ≤ (3 * 256) * 8 := by
      rw [dot_left_vecOfList_eq_linComb]
      exact linComb_natAbs_le _ 8 _ _ fun idx => by
        obtain ⟨hl, hm⟩ := mem_seqs h12.1
        have hi : idx.val < b.2.1.length := Nat.lt_of_lt_of_eq idx.isLt hl.symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (dotCoeff_natAbs_le hfeb h idx) (hU_bd _ (hm _ (List.getElem_mem hi)))
    have htri : ∀ x y : Int, (x - y).natAbs ≤ x.natAbs + y.natAbs := fun x y => by omega
    exact Nat.le_trans (htri _ _) (Nat.add_le_add hd1 hd2)
  have hbd_f6 : ∀ p ∈ marg, (f6 p).natAbs ≤ ((3 * 256) * 4 + (3 * 256) * 8) + 2 := fun p hp => by
    have h1 := hbd_f5 p.1 (mem_pairSpace.mp hp).1
    have h2 := hU_bd p.2 (mem_pairSpace.mp hp).2
    unfold f6; omega
  have hmgf_sgn : ∀ sgn : Bool,
      MgfBound 27 20 (((3 * 256) * 4 + (3 * 256) * 8) + 2) marg
        (fun p => if sgn then f6 p else -f6 p) mgfB S64 := by
    intro sgn
    have hbase5_sum :
        sumOver base5 (fun b => expW 27 20 ((3 * 256) * 4 + (3 * 256) * 8)
          (if sgn then f5 b else -f5 b)) = sumErB ^ (3 * 256) * sumUsB ^ (3 * 256) := by
      have he := sum_fips_base5_exact U V 27 20 h sgn hU_sym hU_bd hV_bd
      rw [hEr, hUs] at he
      exact he
    have hlen5 : base5.length =
        (U.length * U.length) ^ (3 * 256) * (V.length * (U.length * U.length)) ^ (3 * 256) :=
      len_fips_base5 U V (3 * 256)
    have hb1 : sumErB * S64 ≤ baseErB * (U.length * U.length * (27 ^ 4 * 20 ^ 4)) := by
      rw [hU_len]; exact ceilDiv_sound (by decide) _
    have hb2 : sumUsB * S64 ≤ baseUsB * (V.length * (U.length * U.length) * (27 ^ 8 * 20 ^ 8)) := by
      rw [hV_len, hU_len]; exact ceilDiv_sound (by decide) _
    have hbase5_mgf : MgfBound 27 20 ((3 * 256) * 4 + (3 * 256) * 8) base5
        (fun b => if sgn then f5 b else -f5 b) (fpPowHi S64 (mulHi S64 baseErB baseUsB) 10 (3 * 256)) S64 :=
      mgf_of_fips_base5 hS (by decide : 3 * 256 < 2 ^ 10) hlen5 hbase5_sum hb1 hb2 rfl
    have he2_mgf : MgfBound 27 20 2 U (fun x => if sgn then x else -x) baseE2B S64 := by
      unfold MgfBound
      rw [hU_len]
      have h1 : sumOver U (fun x => expW 27 20 2 (if sgn then x else -x)) = sumE2B := by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hU_sym (fun x => expW 27 20 2 x), hE2]
        · exact hE2
      rw [h1]
      exact ceilDiv_sound (by decide) _
    have hcomb := hbase5_mgf.add
      (fun b hb => by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Int.natAbs_neg]; exact hbd_f5 b hb
        · exact hbd_f5 b hb)
      (fun x hx => by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Int.natAbs_neg]; exact hU_bd x hx
        · exact hU_bd x hx)
      he2_mgf
    have htot := mulHi_rat hS (Nat.le_refl (fpPowHi S64 (mulHi S64 baseErB baseUsB) 10 (3 * 256) * S64))
      (Nat.le_refl (baseE2B * S64))
    have hcomp := hcomb.of_rat (Nat.mul_pos hS hS) htot
    unfold MgfBound at hcomp ⊢
    refine (sumOver_congr fun p _ => ?_) ▸ hcomp
    congr 1
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, f6]; omega
    · rfl
  have hpos_m : MgfBound 27 20 (((3 * 256) * 4 + (3 * 256) * 8) + 2) marg f6 mgfB S64 := hmgf_sgn true
  have hneg_m : MgfBound 27 20 (((3 * 256) * 4 + (3 * 256) * 8) + 2) marg (fun p => -f6 p) mgfB S64 := hmgf_sgn false
  have hmarg_tail := MgfBound.tail_of_fp hQ hQP hS (by decide) (by decide) hbd_f6 hpos_m hneg_m kemCertB_ok
  apply Nat.le_of_mul_le_mul_right _ (by rw [hU_len]; decide : 0 < U.length)
  calc space.countP (fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)) * 2 ^ 161 * U.length
      = space.countP (fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)) * U.length * 2 ^ 161 := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 161), ← Nat.mul_assoc]
    _ = marg.countP (fun p => decide (728 ≤ (f6 p).natAbs)) * 2 ^ 161 * (seqs U 256).length := by
        rw [hproj, Nat.mul_assoc, Nat.mul_comm (seqs U 256).length, ← Nat.mul_assoc]
    _ ≤ marg.length * (seqs U 256).length := Nat.mul_le_mul_right _ hmarg_tail
    _ = space.length * U.length := by
        rw [hsp, length_pairSpace base5 U, length_pairSpace base5 (seqs U 256),
          Nat.mul_assoc base5.length, Nat.mul_comm U.length, ← Nat.mul_assoc]

private theorem fips_seat_union_poly (space : List FipsSeatDraw)
    (hcoord : ∀ h : Fin 256,
      space.countP (fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)) * 2 ^ 161 ≤ space.length) :
    space.countP
      (fun ω => !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))) * 2 ^ 153 ≤
      space.length := by
  let events : List (FipsSeatDraw → Bool) :=
    (List.finRange 256).map fun h => fun ω => decide (728 ≤ (fipsShortProduct ω h).natAbs)
  have hsub : space.countP
      (fun ω => !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))) ≤
      space.countP (fun ω => events.any (· ω)) := by
    apply countP_mono
    intro ω _ hbad
    rw [Bool.not_eq_true'] at hbad
    rw [List.any_eq_true]
    have hnot : ¬ ((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727)) = true := by
      rw [hbad]; decide
    rw [List.all_eq_true] at hnot
    have ⟨h, hh, hgt⟩ : ∃ h ∈ List.finRange 256, ¬ decide ((fipsShortProduct ω h).natAbs ≤ 727) = true :=
      Classical.byContradiction fun hc => hnot fun h hh => Classical.byContradiction fun hn => hc ⟨h, hh, hn⟩
    refine ⟨fun ω' => decide (728 ≤ (fipsShortProduct ω' h).natAbs),
      List.mem_map.mpr ⟨h, hh, rfl⟩, ?_⟩
    rw [decide_eq_true_eq] at hgt ⊢; exact Nat.lt_of_not_le hgt
  have hunion := countP_any_uniform_le (l := space) (bs := events) (N := 1) (D := 2 ^ 161)
    fun b hb => by
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp hb
      rw [Nat.one_mul]; exact hcoord h
  have hlen : events.length = 256 := by unfold events; rw [List.length_map, List.length_finRange]
  rw [hlen, Nat.mul_one] at hunion
  have hpow : 2 ^ 161 = 256 * 2 ^ 153 := by
    have : 256 = 2 ^ 8 := by decide
    rw [this, ← Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
  calc 256 * (space.countP
        (fun ω => !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))) * 2 ^ 153)
      = space.countP
          (fun ω => !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))) * 2 ^ 161 := by
        rw [hpow, Nat.mul_comm 256, Nat.mul_assoc, Nat.mul_comm (2 ^ 153)]
    _ ≤ space.countP (fun ω => events.any (· ω)) * 2 ^ 161 := Nat.mul_le_mul_right _ hsub
    _ ≤ 256 * space.length := hunion

private theorem fips_roster_union_poly (space : List FipsSeatDraw) (n : Nat)
    (hpos : 0 < space.length)
    (hseat : space.countP
      (fun ω => !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))) * 2 ^ 153 ≤
      space.length) :
    let d0 : FipsSeatDraw := (((([], []), []), ([], [])), [])
    (seqs space n).countP
      (fun draws => !((List.range n).all fun i =>
        (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))) * 2 ^ 153 ≤
      n * (seqs space n).length := by
  intro d0
  let seatBad (ω : FipsSeatDraw) : Bool :=
    !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))
  let events : List (List FipsSeatDraw → Bool) :=
    (List.range n).map fun i => fun draws => seatBad (draws.getD i d0)
  have hsub : (seqs space n).countP
      (fun draws => !((List.range n).all fun i =>
        (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))) ≤
      (seqs space n).countP (fun draws => events.any (· draws)) := by
    apply countP_mono
    intro draws _ hbad
    rw [Bool.not_eq_true'] at hbad
    rw [List.any_eq_true]
    have hnot : ¬ ((List.range n).all fun i =>
        (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727)) = true := by
      rw [hbad]; decide
    rw [List.all_eq_true] at hnot
    have ⟨i, hi, hni⟩ : ∃ i ∈ List.range n,
        ¬ ((List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727)) = true :=
      Classical.byContradiction fun hc => hnot fun i hi => Classical.byContradiction fun hn => hc ⟨i, hi, hn⟩
    refine ⟨fun ds => seatBad (ds.getD i d0), List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    dsimp only [seatBad]
    cases h : ((List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))
    · rfl
    · exact absurd h hni
  have hunion := countP_any_uniform_le (l := seqs space n) (bs := events) (N := 1) (D := 2 ^ 153)
    fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      have hi' : i < n := List.mem_range.mp hi
      have hcoord := countP_seqs_coord space seatBad d0 hi'
      rw [Nat.one_mul]
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc (seqs space n).countP (fun ds => seatBad (ds.getD i d0)) * 2 ^ 153 * space.length
          = (seqs space n).countP (fun ds => seatBad (ds.getD i d0)) * space.length * 2 ^ 153 := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 153), ← Nat.mul_assoc]
        _ = space.countP seatBad * 2 ^ 153 * (seqs space n).length := by
            rw [hcoord, Nat.mul_assoc, Nat.mul_comm (seqs space n).length, ← Nat.mul_assoc]
        _ ≤ space.length * (seqs space n).length := Nat.mul_le_mul_right _ hseat
        _ = (seqs space n).length * space.length := Nat.mul_comm _ _
  have hlen : events.length = n := by unfold events; rw [List.length_map, List.length_range]
  rw [hlen, Nat.mul_one] at hunion
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hunion

/-- **FIPS 203 ML-KEM-768 per-seat failure bound (`≤ 2⁻¹⁵³` across all 256 coordinates,
with shared `(r, e₁, c_u, sk, keyErr)` and worst-case 4-bit rounding `|c_v| ≤ 104`)**:
every draw outside this `≤ 2⁻¹⁵³` bad set satisfies `|shortProduct h| ≤ 727` at all 256
coordinates, hence `Pair.inside = true` via `Pair.inside_of_products`. -/
theorem mlkem768_fips203_seat_failure_le :
    fipsSeatDrawSpace.countP
      (fun ω => !((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727))) * 2 ^ 153 ≤
      fipsSeatDrawSpace.length := by
  have hsum_us_eq : sumOver (pairSpace cbd2Space round10Dist)
      (fun hd => sumOver cbd2Space (fun s => expW 27 20 8 ((hd.1 + hd.2) * s))) = sumUsB := by
    have hswap : sumOver (pairSpace cbd2Space round10Dist)
        (fun hd => sumOver cbd2Space (fun s => expW 27 20 8 ((hd.1 + hd.2) * s))) =
        sumOver round10Dist (fun cu => sumOver (pairSpace cbd2Space cbd2Space)
          (fun p => expW 27 20 8 ((p.1 + cu) * p.2))) := by
      unfold pairSpace
      rw [sumOver_flatMap]
      have h1 : sumOver cbd2Space (fun e1 => sumOver (round10Dist.map (e1, ·))
          (fun hd => sumOver cbd2Space (fun s => expW 27 20 8 ((hd.1 + hd.2) * s)))) =
          sumOver cbd2Space (fun e1 => sumOver round10Dist
            (fun cu => sumOver cbd2Space (fun s => expW 27 20 8 ((e1 + cu) * s)))) :=
        sumOver_congr fun e1 _ => sumOver_map _ _ _
      have hcomm : ∀ (l₁ l₂ : List Int) (F : Int → Int → Nat),
          sumOver l₁ (fun a => sumOver l₂ (fun b => F a b)) =
          sumOver l₂ (fun b => sumOver l₁ (fun a => F a b)) := by
        intro l₁ l₂ F
        induction l₁ with
        | nil => simp [sumOver_const]
        | cons a as ih => simp only [sumOver_cons, ih, sumOver_add]
      rw [h1, hcomm cbd2Space round10Dist]
      apply sumOver_congr; intro cu _
      rw [sumOver_flatMap]
      exact sumOver_congr fun e1 _ => (sumOver_map _ _ _).symm
    have hpair_cbd : ∀ cu : Int,
        sumOver (pairSpace cbd2Space cbd2Space) (fun p => expW 27 20 8 ((p.1 + cu) * p.2)) =
        cbd2Weighted (fun e1 => cbd2Weighted (fun s => expW 27 20 8 ((e1 + cu) * s))) := fun cu => by
      unfold pairSpace cbd2Weighted
      rw [sumOver_flatMap, sumOver_congr (fun e1 _ => by rw [sumOver_map, sumOver_cbd2Space]), sumOver_cbd2Space]
    rw [hswap, sumOver_round10Dist, hpair_cbd, hpair_cbd, hpair_cbd, hpair_cbd, hpair_cbd]; rfl
  have hr10_len : round10Dist.length = 3329 := by
    unfold round10Dist; rw [List.length_map, List.length_range]
  exact fips_seat_union_poly fipsSeatDrawSpace fun h =>
    fips_coord_failure_poly cbd2Space round10Dist fipsSeatDrawSpace h rfl cbd2Space_symm cbd2Space_bound round10Dist_bound
      cbd2Space_length hr10_len sumErB_eq hsum_us_eq sumE2B_eq

/-- **FIPS 203 `n`-seat roster failure bound (`≤ n · 2⁻¹⁵³`, hence `≤ 2⁻¹⁴²` for `n ≤ 2048`)**. -/
theorem mlkem768_fips203_roster_failure_le (n : Nat) :
    let d0 : FipsSeatDraw := (((([], []), []), ([], [])), [])
    (seqs fipsSeatDrawSpace n).countP
      (fun draws => !((List.range n).all fun i =>
        (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))) * 2 ^ 153 ≤
      n * (seqs fipsSeatDrawSpace n).length :=
  fips_roster_union_poly fipsSeatDrawSpace n
    (pos_fips_seat cbd2Space round10Dist (3 * 256) 256
      (by rw [cbd2Space_length]; decide)
      (by unfold round10Dist; rw [List.length_map, List.length_range]; decide))
    mlkem768_fips203_seat_failure_le

/-- At `n ≤ 2048` seats, FIPS 203 ML-KEM-768 roster decryption failure is `≤ 2⁻¹⁴²` (past 128-bit security). -/
theorem mlkem768_fips203_roster_n2048_failure_le (n : Nat) (hn : n ≤ 2048) :
    let d0 : FipsSeatDraw := (((([], []), []), ([], [])), [])
    (seqs fipsSeatDrawSpace n).countP
      (fun draws => !((List.range n).all fun i =>
        (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))) * 2 ^ 142 ≤
      (seqs fipsSeatDrawSpace n).length := by
  intro d0
  have h := mlkem768_fips203_roster_failure_le n
  have hpow : 2 ^ 153 = 2048 * 2 ^ 142 := by
    have : 2048 = 2 ^ 11 := by decide
    rw [this, ← Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2048)
  calc 2048 * ((seqs fipsSeatDrawSpace n).countP
        (fun draws => !((List.range n).all fun i =>
          (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))) * 2 ^ 142)
      = (seqs fipsSeatDrawSpace n).countP
          (fun draws => !((List.range n).all fun i =>
            (List.finRange 256).all fun h => decide ((fipsShortProduct (draws.getD i d0) h).natAbs ≤ 727))) * 2 ^ 153 := by
        rw [hpow, Nat.mul_comm 2048, Nat.mul_assoc, Nat.mul_comm (2 ^ 142)]
    _ ≤ n * (seqs fipsSeatDrawSpace n).length := h
    _ ≤ 2048 * (seqs fipsSeatDrawSpace n).length := Nat.mul_le_mul_right _ hn

/-- Construct a `Roster n t` whose `n` seat pairs come directly from `draws ∈ seqs kemSeatDrawSpace n`. -/
def rosterOfDraws {n t : Nat} (R : Roster n t)
    (As : Nat → Mat 3) (derive : Nat → Seed → Seed × Seed) (reject : Nat → Ct → Seed)
    (e₂ : Nat → Fin 256 → Int) (draws : List KemSeatDraw) : Roster n t :=
  { R with keys := fun i => pairOfDraw (As i) (derive i) (reject i) (e₂ i) (draws.getD i (([], []), ([], []))) }

/-- Exact equivalence between the decidable per-seat `inside` check and `Roster.GoodKey` on
`rosterOfDraws` (the exact same predicate used by `Roster.goodEnvelope_recombines`,
`Roster.recombine_of_good`, `Roster.openWith_good`, and `Roster.same_opening_of_good`). -/
theorem rosterOfDraws_goodKey_iff {n t : Nat} (R : Roster n t)
    (As : Nat → Mat 3) (derive : Nat → Seed → Seed × Seed) (reject : Nat → Ct → Seed)
    (e₂ : Nat → Fin 256 → Int) (draws : List KemSeatDraw) (K : Key) :
    ((List.range n).all fun i =>
      ((rosterOfDraws R As derive reject e₂ draws).keys i).inside
        ((rosterOfDraws R As derive reject e₂ draws).coins K i)) = true ↔
    (rosterOfDraws R As derive reject e₂ draws).GoodKey K := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi; exact h i (List.mem_range.mpr hi)
  · intro h i hi; exact h i (List.mem_range.mp hi)

/-- **Exact bridge on `Roster.GoodKey`**: over `n` independent FIPS 203 `CBD₂` seat draws
(`seqs kemSeatDrawSpace n`), the fraction of draws on which `Roster.GoodKey K` FAILS (excluding `K`
from `Roster.goodEnvelope` / `Roster.recombine_of_good`) is at most `n · 2⁻⁴⁵` with ZERO rounding
heuristic. -/
theorem mlkem768_roster_goodKey_failure_le {n t : Nat} (R : Roster n t)
    (As : Nat → Mat 3) (derive : Nat → Seed → Seed × Seed) (reject : Nat → Ct → Seed)
    (e₂ : Nat → Fin 256 → Int) (he₂ : ∀ i < n, ∀ h : Fin 256, (e₂ i h).natAbs ≤ 2) (K : Key) :
    (seqs kemSeatDrawSpace n).countP
      (fun draws => !((List.range n).all fun i =>
        ((rosterOfDraws R As derive reject e₂ draws).keys i).inside
          ((rosterOfDraws R As derive reject e₂ draws).coins K i))) * 2 ^ 45 ≤
      n * (seqs kemSeatDrawSpace n).length :=
  mlkem768_roster_bad_draw_unconditional n As derive reject e₂ he₂ (R.coins K)

/-- The vectors of the pair `p` at the seed `m` are those of `ω`: its key error, the encryption's randomness, the first error
with the rounding of `u` (`e₁ + c_u`), the secret key and the second error. An encoding: it does not ask `ω` to be in
`fipsSeatDrawSpace`. -/
def MatchesFipsDraw (p : Pair) (m : Seed) (ω : FipsSeatDraw) : Prop :=
  p.keyErr = vecOfList 3 ω.1.2.2 ∧
  (p.randomness m).1 = vecOfList 3 ω.1.1.1.1 ∧
  p.firstErr m = (fun j l => vecOfList 3 ω.1.1.1.2 j l + vecOfList 3 ω.1.1.2 j l) ∧
  p.sk = vecOfList 3 ω.1.2.1 ∧
  (∀ h : Fin 256, (p.randomness m).2.2 h = ω.2.getD h.val 0)

/-- A pair whose vectors are those of `ω` (`MatchesFipsDraw`) and whose products are at most 727 has `Pair.inside m = true`.
The set of `ω` that fail is the one counted in `mlkem768_fips203_seat_failure_le`, over a space whose `c_u` factor is a model of
the rounding of `u`, not something the scheme draws. -/
theorem pair_inside_of_fipsDraw (p : Pair) (m : Seed) (ω : FipsSeatDraw)
    (hmatch : MatchesFipsDraw p m ω)
    (hgood : ((List.finRange 256).all fun h => decide ((fipsShortProduct ω h).natAbs ≤ 727)) = true) :
    p.inside m = true := by
  apply Pair.inside_of_products
  intro h
  have hg := of_decide_eq_true (List.all_eq_true.mp hgood h (List.mem_finRange h))
  obtain ⟨hke, hr, hfe, hsk, he2⟩ := hmatch
  have hsp : p.shortProduct m h = fipsShortProduct ω h := by
    unfold Pair.shortProduct fipsShortProduct
    rw [hke, hr, hfe, hsk, he2 h]
  rwa [hsp]

/-- If every seat of `R` has the vectors of `draws[i]` at `R.coins K i`, and `draws` is outside the set counted in
`mlkem768_fips203_roster_failure_le` (at most `n · 2⁻¹⁵³` of `seqs fipsSeatDrawSpace n`, where the rounding error of `u` is an
independent factor), then `R.GoodKey K`, `R.envelope.recombine` gives `K` back from every set of `t` seats, and every two such
sets open `(R.envelope.wrap K, b)` to the same `R.body K b`. It does not say that a roster's vectors are distributed as that
space. -/
theorem roster_goodKey_and_openWith_of_fipsDraws {n t : Nat} (R : Roster n t) (K : Key)
    (draws : List FipsSeatDraw)
    (hmatch : ∀ i, i < n →
      MatchesFipsDraw (R.keys i) (R.coins K i) (draws.getD i (((([], []), []), ([], [])), [])))
    (hgood : ((List.range n).all fun i =>
      (List.finRange 256).all fun h =>
        decide ((fipsShortProduct (draws.getD i (((([], []), []), ([], [])), [])) h).natAbs ≤ 727)) = true) :
    R.GoodKey K ∧
    (∀ A, t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A →
      R.envelope.recombine (seen n (R.envelope.wrap K) A) = some K) ∧
    (∀ b A A', t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A →
      t ≤ PanZk.Zkvm.FractalSolanaSquared.cnt n A' →
      openWith R.envelope n (R.envelope.wrap K) b A = R.body K b ∧
      openWith R.envelope n (R.envelope.wrap K) b A = openWith R.envelope n (R.envelope.wrap K) b A') := by
  have hgk : R.GoodKey K := fun i hi =>
    pair_inside_of_fipsDraw (R.keys i) (R.coins K i) _ (hmatch i hi)
      (List.all_eq_true.mp hgood i (List.mem_range.mpr hi))
  exact ⟨hgk,
    fun A ha => R.recombine_of_good K hgk A ha,
    fun b A A' ha hb => ⟨R.openWith_good K hgk b A ha, R.same_opening_of_good K hgk b A A' ha hb⟩⟩

#assert_std_axioms cbd2Space_length cbd2Space_bound cbd2Space_symm permIdx_twice
  dotCoeff_natAbs_eq_perm sumOver_seqs_prod mlkem768_seat_inside_failure_unconditional
  mlkem768_roster_bad_draw_unconditional rosterOfDraws_goodKey_iff mlkem768_roster_goodKey_failure_le
  round10Dist_bound round10_counts sumOver_round10Dist
  mlkem768_fips203_seat_failure_le mlkem768_fips203_roster_failure_le mlkem768_fips203_roster_n2048_failure_le
  pair_inside_of_fipsDraw roster_goodKey_and_openWith_of_fipsDraws
end KemTail

end
end PanZk.Zkvm.BlindSequencing.Kem
