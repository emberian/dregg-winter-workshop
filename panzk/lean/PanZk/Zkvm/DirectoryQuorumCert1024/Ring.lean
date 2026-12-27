-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Algebra
import Dsig.Spine.PrimeField
import Dsig.BinField.Quot
import Dsig.Tooth

/-!
# The ring of the certificate, and the seats' points

* `qC = 72057560751931393` is prime (`qC_prime`, a Pocklington certificate with `F = 2^30` and base 5),
  `Rq q m` is `Z_q[X]/(X^(m+1) + 1)` (`Dsig.BinField.K`), and `RqC = Rq qC 255`.
* `seat_points_ok`: seats `i` in `1..N`, `N < q`, as the constants `i` of `Rq q m`, are `PointsOk` with
  `seatInv` (the inverse of a constant, `a^(q-2)` by Fermat), and none of them is `0`, the point whose
  value is the key. `seat_points_ok_1024` is the same for `qC` and `N ≤ 1024`. This is the one place
  where `q` prime and `N < q` are used.
* `cert_complete_seats`: `Algebra.cert_complete` for `RqC` and any `t` or more of up to 1,024 seats.
* `tooth_composite_modulus_no_lagrange`: modulo `1027 = 13 · 79` the seats `1` and `14` have no Lagrange
  coefficients at all.
* Witnesses: `witness_cert_complete` (three seats `1, 512, 1024` of a committee of 1,024, threshold 2),
  `witness_combine_ok` (their honest partials combine, and no `KernelHit`), `witness_combine_error`
  (over `Z_97`: a seat that adds one to its partial is the seat the combiner returns).
-/

namespace PanZk.Zkvm.QuorumCert

open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Piop.CommRingOps Dsig.Piop.LawfulCommRing
open Dsig.BinField Dsig.Spine.PrimeField Dsig.Sidecar.Prime

set_option autoImplicit false

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    have h := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inj_on f h.2 fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have hba : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    exact h.1 (by rw [← hba]; exact hb)

/-! ## `Z_q`: inverses -/

section Field

variable {q : Nat} [hq : PrimeModulus q]

/-- `a^(q-2)`. -/
def pinv (a : PField q) : PField q := PField.ofNat (a.val ^ (q - 2))

theorem mul_pinv (a : PField q) (ha : a ≠ zero) : mul a (pinv a) = one := by
  have h2 : 2 ≤ q := hq.prime.two_le
  have hav : a.val ≠ 0 := fun h0 => ha (PField.ext (h0.trans (Nat.zero_mod q).symm))
  have hnd : ¬ q ∣ a.val := fun hd => hav (Nat.eq_zero_of_dvd_of_lt hd a.isLt)
  have hf : a.val ^ (q - 1) % q = 1 := hq.prime.fermat hnd
  have he : q - 2 + 1 = q - 1 := by omega
  have hp : a.val * a.val ^ (q - 2) = a.val ^ (q - 1) := by
    rw [← he]
    exact Nat.pow_succ'.symm
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  apply PField.ext
  show (a.val * (a.val ^ (q - 2) % q)) % q = 1 % q
  rw [Nat.mul_mod_mod, hp, hf, h1]

/-- In `Z_q` any distinct points will do. -/
theorem field_points_ok {xs : List (PField q)} (h : xs.Nodup) : PointsOk pinv xs :=
  ⟨h, fun x _ y _ hne => mul_pinv (sub x y) fun e => hne (eq_of_sub_eq_zero e)⟩

end Field

/-! ## `Z_q[X]/(X^(m+1) + 1)` and its constants -/

/-- `X^(m+1) + 1`. -/
def cyclo (q m : Nat) [PrimeModulus q] : Modulus (PField q) :=
  ⟨(one : PField q) :: List.replicate m zero, Nat.succ_pos _⟩

abbrev Rq (q m : Nat) [PrimeModulus q] : Type := K (cyclo q m)

section Ring

variable {q : Nat} [hq : PrimeModulus q] {m : Nat}

/-- The constant polynomial `a`. -/
def constR (a : PField q) : Rq q m := red (cyclo q m) (Pol.C a)

theorem constR_mul (a b : PField q) :
    constR (m := m) (mul a b) = mul (constR a) (constR b) :=
  (congrArg (red (cyclo q m)) (Pol.C_mul a b)).trans (red_mul (cyclo q m) _ _)

theorem constR_sub (a b : PField q) :
    constR (m := m) (sub a b) = sub (constR a) (constR b) := by
  have h : Pol.C (sub a b) = sub (Pol.C a) (Pol.C b) := by
    show Pol.mk [sub a b] = Pol.mk [add a (neg b)]
    rw [sub_eq_add_neg]
  exact (congrArg (red (cyclo q m)) h).trans (red_sub (cyclo q m) _ _)

theorem constR_one : constR (m := m) (one : PField q) = one :=
  (congrArg (red (cyclo q m)) Pol.C_one).trans (red_one (cyclo q m))

theorem constR_val (a : PField q) :
    (constR (m := m) a).1 = a :: List.replicate m zero := by
  have hpe : Pol.mk [a] = Pol.mk (a :: List.replicate m (zero : PField q)) :=
    Pol.sound fun n => by
      cases n with
      | zero => rfl
      | succ k => rw [coeff_cons_succ, coeff_cons_succ, coeff_nil, coeff_replicate_zero]
  have hlen : (a :: List.replicate m (zero : PField q)).length = (cyclo q m).low.length := rfl
  have h : red (cyclo q m) (Pol.mk (a :: List.replicate m (zero : PField q))) =
      ⟨a :: List.replicate m zero, hlen⟩ :=
    red_mk_val (cyclo q m) ⟨a :: List.replicate m zero, hlen⟩
  show (red (cyclo q m) (Pol.mk [a])).1 = a :: List.replicate m zero
  rw [hpe, h]

theorem constR_head (a : PField q) : (constR (m := m) a).1.headD zero = a :=
  congrArg (fun l : List (PField q) => l.headD zero) (constR_val a)

theorem constR_inj {a b : PField q} (h : constR (m := m) a = constR b) : a = b :=
  (constR_head (m := m) a).symm.trans
    ((congrArg (fun t : Rq q m => t.1.headD zero) h).trans (constR_head b))

/-- Seat `i`'s point. -/
def seatPoint (i : Nat) : Rq q m := constR (PField.ofNat i)

/-- The inverse of a constant, by its constant coefficient. -/
def seatInv (a : Rq q m) : Rq q m := constR (pinv (a.1.headD zero))

theorem seatInv_const (d : PField q) : seatInv (constR (m := m) d) = constR (pinv d) :=
  congrArg (fun l : List (PField q) => constR (m := m) (pinv (l.headD zero))) (constR_val d)

theorem seat_mul_inv {a b : PField q} (hne : a ≠ b) :
    mul (sub (constR (m := m) a) (constR b)) (seatInv (sub (constR (m := m) a) (constR b))) =
      one := by
  have hd : sub a b ≠ zero := fun e => hne (eq_of_sub_eq_zero e)
  rw [← constR_sub, seatInv_const, ← constR_mul, mul_pinv _ hd]
  exact constR_one

/-- **The seats' points.** Seats `1..N` with `N < q` are points whose differences `seatInv` inverts,
and none is the point `0`. -/
theorem seat_points_ok (N : Nat) (hN : N < q) (S : List Nat) (hS : S.Nodup)
    (hmem : ∀ i ∈ S, 1 ≤ i ∧ i ≤ N) :
    PointsOk (seatInv (q := q) (m := m)) (S.map seatPoint) ∧
    ∀ x ∈ S.map (seatPoint (q := q) (m := m)), x ≠ zero := by
  have hmod : ∀ i ∈ S, i % q = i := fun i hi =>
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hmem i hi).2 hN)
  have hinj : ∀ i ∈ S, ∀ j ∈ S, seatPoint (q := q) (m := m) i = seatPoint j → i = j := by
    intro i hi j hj h
    have h1 : (PField.ofNat i : PField q) = PField.ofNat j := constR_inj h
    have h2 : i % q = j % q := (PField.ofNat_eq_iff i j).mp h1
    exact (hmod i hi).symm.trans (h2.trans (hmod j hj))
  refine ⟨⟨nodup_map_of_inj_on seatPoint hS hinj, ?_⟩, ?_⟩
  · intro x hx y hy hne
    obtain ⟨i, _, hxi⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hyj⟩ := List.mem_map.mp hy
    rw [← hxi, ← hyj] at hne ⊢
    have hab : (PField.ofNat i : PField q) ≠ PField.ofNat j := fun e => hne (congrArg (constR (m := m)) e)
    exact seat_mul_inv hab
  · intro x hx h0
    obtain ⟨i, hi, hxi⟩ := List.mem_map.mp hx
    rw [← hxi] at h0
    have ez : ((zero : Rq q m)).1.headD (zero : PField q) = zero := rfl
    have h2 : (PField.ofNat i : PField q) = zero :=
      (constR_head (m := m) (PField.ofNat i)).symm.trans
        ((congrArg (fun t : Rq q m => t.1.headD zero) h0).trans ez)
    have h3 : i % q = 0 % q := congrArg PField.val h2
    rw [hmod i hi, Nat.zero_mod] at h3
    have := (hmem i hi).1
    omega

end Ring

/-! ## The certificate's ring -/

def qC : Nat := 72057560751931393

theorem qC_form : qC = 2 ^ 56 - 2 ^ 35 + 2 ^ 30 + 1 := by decide

theorem qC_prime : IsPrime qC :=
  check_sound (c := ⟨qC, [.trial 2, .pock qC 5 [(2, 30)]]⟩) (by decide +kernel)

instance : PrimeModulus qC := ⟨qC_prime⟩

/-- `Z_qC[X]/(X^256 + 1)`. -/
abbrev RqC : Type := Rq qC 255

/-- **Up to 1,024 seats.** -/
theorem seat_points_ok_1024 (N : Nat) (hN : N ≤ 1024) (S : List Nat) (hS : S.Nodup)
    (hmem : ∀ i ∈ S, 1 ≤ i ∧ i ≤ N) :
    PointsOk (seatInv (q := qC) (m := 255)) (S.map seatPoint) ∧
    ∀ x ∈ S.map (seatPoint (q := qC) (m := 255)), x ≠ zero :=
  seat_points_ok N (Nat.lt_of_le_of_lt hN (by decide)) S hS hmem

/-- **Completeness for the certificate's committee**: `N ≤ 1024` seats, any `t` or more of them, a key
and a pool dealt with polynomials of `t` coefficients. -/
theorem cert_complete_seats (d : Deal RqC) (N t : Nat) (hN : N ≤ 1024) (S : List Nat)
    (hS : S.Nodup) (hmem : ∀ i ∈ S, 1 ≤ i ∧ i ≤ N) (ht : t ≤ S.length)
    (hf : d.f.length = t) (hg : d.g.length = t) (c : RqC) :
    (∀ j, combineZ (seatInv (q := qC) (m := 255)) (S.map seatPoint) (d.part c) j =
      add (d.y j) (mul c (d.s j))) ∧
    (∀ r, recoverZ' d c (combineZ (seatInv (q := qC) (m := 255)) (S.map seatPoint) (d.part c)) r =
      add (d.y' r) (mul c (d.e r))) ∧
    (∀ r, sub (add (mulVec d.L d.A
          (combineZ (seatInv (q := qC) (m := 255)) (S.map seatPoint) (d.part c)) r)
        (recoverZ' d c (combineZ (seatInv (q := qC) (m := 255)) (S.map seatPoint) (d.part c)) r))
      (mul c (d.b r)) = d.w r) := by
  have hl : (S.map (seatPoint (q := qC) (m := 255))).length = S.length := List.length_map _
  exact cert_complete d seatInv (seat_points_ok_1024 N hN S hS hmem).1
    (by rw [hl, hf]; exact ht) (by rw [hl, hg]; exact ht) c

/-- Modulo `1027 = 13 · 79`, seats `1` and `14` have no Lagrange coefficients: coefficients exact on
the constant `1` and on `X` would give `13 λ₂ ≡ -1`. -/
#tooth tooth_composite_modulus_no_lagrange :
    1027 = 13 * 79 ∧ ¬ ∃ l1 l2 : Nat, (l1 + l2) % 1027 = 1 ∧ (l1 * 1 + l2 * 14) % 1027 = 0 :=
  ⟨rfl, fun ⟨l1, l2, h1, h2⟩ => by omega⟩

/-! ## Witnesses -/

/-- A dealt key and pool over `RqC` with threshold 2. -/
def witDeal : Deal RqC where
  L := 11
  A := fun r j => seatPoint (r + 2 * j + 1)
  f := [fun j => seatPoint (j + 1), fun _ => seatPoint 5]
  e := fun r => seatPoint (r + 3)
  g := [fun j => seatPoint (2 * j + 7), fun j => seatPoint (j + 9)]
  y' := fun _ => one

/-- Seats `1`, `512` and `1024` of a committee of 1,024. -/
def witSeats : List Nat := [1, 512, 1024]

theorem witSeats_ok : witSeats.Nodup ∧ ∀ i ∈ witSeats, 1 ≤ i ∧ i ≤ 1024 :=
  ⟨by decide, by decide⟩

/-- The premises of `cert_complete_seats` hold together, for every challenge. -/
theorem witness_cert_complete (c : RqC) :
    (∀ j, combineZ (seatInv (q := qC) (m := 255)) (witSeats.map seatPoint) (witDeal.part c) j =
      add (witDeal.y j) (mul c (witDeal.s j))) ∧
    (∀ r, recoverZ' witDeal c
        (combineZ (seatInv (q := qC) (m := 255)) (witSeats.map seatPoint) (witDeal.part c)) r =
      add (witDeal.y' r) (mul c (witDeal.e r))) :=
  let h := cert_complete_seats witDeal 1024 2 (Nat.le_refl _) witSeats witSeats_ok.1 witSeats_ok.2
    (by decide) rfl rfl c
  ⟨h.1, h.2.1⟩

def witCk : CommitKey RqC where
  k0 := 9
  mr := 31
  B0 := fun i k => seatPoint (3 * i + k + 2)
  B1 := fun j k => seatPoint (j + 5 * k + 1)

def witRy (x : RqC) (k : Nat) : RqC := add x (seatPoint (k + 1))
def witRs (_ : RqC) (k : Nat) : RqC := seatPoint (2 * k + 3)

/-- The premises of `combine_ok_verifies` hold together: the honest partials of the three seats are
accepted, and what they combine to is the signature. -/
theorem witness_combine_ok (c : RqC) :
    ∃ z, combine witCk witDeal.L (dealAnchors witCk witDeal witRy witRs)
        (seatInv (q := qC) (m := 255)) c
        ((witSeats.map seatPoint).map (honestPartial witDeal witRy witRs c)) = .ok z ∧
      (∀ j, j < witDeal.L → z j = add (witDeal.y j) (mul c (witDeal.s j))) ∧
      ∀ r, recoverZ' witDeal c z r = add (witDeal.y' r) (mul c (witDeal.e r)) := by
  obtain ⟨z, hz⟩ := honest_combine_ok witCk witDeal witRy witRs
    (seatInv (q := qC) (m := 255)) c (witSeats.map seatPoint)
  have hpts := honest_points witDeal witRy witRs c (witSeats.map (seatPoint (q := qC) (m := 255)))
  have hok := (seat_points_ok_1024 1024 (Nat.le_refl _) witSeats witSeats_ok.1 witSeats_ok.2).1
  refine ⟨z, hz, ?_⟩
  rcases combine_ok_verifies witCk witDeal witRy witRs (seatInv (q := qC) (m := 255)) c
      ((witSeats.map seatPoint).map (honestPartial witDeal witRy witRs c)) z
      (by rw [hpts]; exact hok) (by simp only [List.length_map]; decide)
      (by simp only [List.length_map]; decide) hz with ⟨p, hp, hhit⟩ | hgood
  · obtain ⟨x, _, hx⟩ := List.mem_map.mp hp
    rw [← hx] at hhit
    exact absurd hhit (honest_no_hit witCk witDeal witRy witRs c x)
  · exact hgood

/-! ### A named seat, over `Z_97` -/

theorem p97_prime : IsPrime 97 := check_sound (c := ⟨97, [.trial 97]⟩) (by decide +kernel)

instance : PrimeModulus 97 := ⟨p97_prime⟩

def toyCk : CommitKey (PField 97) where
  k0 := 1
  mr := 2
  B0 := fun _ k => PField.ofNat (k + 2)
  B1 := fun _ k => PField.ofNat (3 * k + 1)

/-- A seat's anchors: its nonce share is `x²`, its key share `x + 1`. -/
def toyAnch (x : PField 97) : Anchor (PField 97) × Anchor (PField 97) :=
  (anchorOf toyCk (fun _ => mul x x) (fun k => PField.ofNat (k + 5)),
   anchorOf toyCk (fun _ => add x one) (fun k => PField.ofNat (2 * k + 1)))

def toyC : PField 97 := PField.ofNat 3

def toyGood (x : PField 97) : Partial (PField 97) :=
  ⟨x, fun _ => add (mul x x) (mul toyC (add x one)),
    fun k => add (PField.ofNat (k + 5)) (mul toyC (PField.ofNat (2 * k + 1)))⟩

/-- The same with one added to the partial. -/
def toyBad (x : PField 97) : Partial (PField 97) :=
  ⟨x, fun _ => add (add (mul x x) (mul toyC (add x one))) one,
    fun k => add (PField.ofNat (k + 5)) (mul toyC (PField.ofNat (2 * k + 1)))⟩

/-- The premise of `combine_error_named` holds: of three seats the second adds one to its partial,
and it is the second that the combiner returns. -/
theorem witness_combine_error :
    combine toyCk 1 toyAnch pinv toyC
      [toyGood (PField.ofNat 1), toyBad (PField.ofNat 2), toyGood (PField.ofNat 4)] =
      .error (PField.ofNat 2) :=
  combine_of_some (by decide +kernel)

/-- A good seat alone is not named. -/
#tooth tooth_good_seat_not_named :
    firstBad toyCk 1 toyAnch toyC [toyGood (PField.ofNat 1), toyGood (PField.ofNat 4)] = none :=
  by decide +kernel

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.seat_points_ok PanZk.Zkvm.QuorumCert.seat_points_ok_1024
  PanZk.Zkvm.QuorumCert.cert_complete_seats PanZk.Zkvm.QuorumCert.qC_prime
  PanZk.Zkvm.QuorumCert.tooth_composite_modulus_no_lagrange
  PanZk.Zkvm.QuorumCert.witness_cert_complete PanZk.Zkvm.QuorumCert.witness_combine_ok
  PanZk.Zkvm.QuorumCert.witness_combine_error
