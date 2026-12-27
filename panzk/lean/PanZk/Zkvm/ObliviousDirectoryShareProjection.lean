-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryShareOpens

/-!
# From the share circuit's one equation to the share's rows

A seat's share proof shows one equation over public words that the verifier derives itself
(`oblivious_naming::toprf::v4::share::SharePublic::derive`): for the challenge
`λ ∈ [0, 2^128)^3328`, `μ = Mᵀ λ` and `ρ = Σ_i λ_i (rhs_i + offset_i + 2^82) + 128 Σ_j μ_j`,
all modulo `2^192`,

  `Σ_i λ_i (XC_i + 2^64 TC_i) + Σ_j μ_j KC_j ≡ ρ (mod 2^192)`

for codes `KC`, `XC`, `TC` that the seat committed to before `λ` was drawn. `M` is the matrix of
`K ↦ (Aᵀ K, ⟨B, K⟩)`: 3,328 rows (twelve polynomials of the key rows, then the share's), 3,072
columns, entry `(256 p + c, 256 r + t)` congruent modulo `2^64` to `twist (A r p) t c` for a key row
and to `twist (B r) t c` for a share row. This module is the integer model of that derivation and of
what the equation gives, over `ObliviousDirectoryLookup.Request`, `ObliviousDirectoryShareSound` and
`ObliviousDirectoryShareOpens`.

* `projection_exchange`: for any `λ`, any matrix `m` and any codes, when `μ ≡ mᵀ λ` and `ρ` is as
  above, the left side of the equation is `Σ_i λ_i u_i` and `ρ` is `Σ_i λ_i c_i` modulo `2^192`,
  with `u_i = XC_i + 2^64 TC_i + Σ_j m_ij KC_j` and `c_i = rhs_i + offset_i + 2^82 + 128 Σ_j m_ij`:
  the rows `rowU`, `rowC` of `ObliviousDirectoryShareOpens.share_projection_mass_le`. It is an
  exchange of two finite sums (`exchange`, `exchange_one`), carried through the reduction
  modulo `2^192`.
* `flat_row`, `key_row`, `share_row`: row `i` of the codes holding modulo `2^64` (`RowHolds`) is
  the row of `share_rows_open` in the ring model, for a matrix and right-hand sides that are the
  committee's (`Derived`).
* `share_opens_or_challenge_is_rare`: for public values so derived and codes in range that
  satisfy the equation (`Decoded`: what `Dreggference.ToprfShare.toprfShareCircuit_sound` gives),
  either every one of the 3,328 rows holds modulo `2^64`, and then `share_rows_open` gives the key
  rows, `ShareOpens` and the kernel vector between the opened key and the dealt one (`Opens`); or
  some row fails and the challenge is one of those that satisfy the projection for these codes
  (`RareChallenge`).

The challenge space is `[0, 2^128)^3328`: `(2^128)^3328` vectors, 128 bits for each row. For codes
with a failing row, at most `(2^128)^3328 / 2^128` of them satisfy the projection (the last
conjunct of `RareChallenge`, by `share_projection_mass_le`): a fraction `2^-128` of the space. The
set is fixed by the codes and the statement, and the codes do not depend on `λ`.

`derived_zero`, `decoded_zero`, `rowHolds_zero` and `share_opens_zero` inhabit the premises
together.
`tooth_moved_row_does_not_open`: codes that open a share do not open the share moved by `2^63`.

Taken as given, and not proved here: that the challenge is drawn after the codes are fixed
(Fiat-Shamir over `TurboSHAKE256`: `λ` is the hash of the statement and of the commitment to the
codes, and a second opening of that commitment is a collision of the hash); the soundness of the
proof system that shows the circuit satisfied; and that the Rust computes `μ` and `ρ` as `Derived`
says.
-/

namespace PanZk.Zkvm.ObliviousDirectoryShareProjection

open PanZk.Zkvm.ObliviousDirectoryLookup
open PanZk.Zkvm.ObliviousDirectoryLookup.Request
open PanZk.Zkvm.ObliviousDirectoryShareSound
open PanZk.Zkvm.ObliviousDirectoryShareOpens

set_option autoImplicit false

/-! ## Sums over the naturals below a bound -/

/-- `Σ_{i < n} f i`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumN n (fun _ => 0) + 0 = 0
    omega

theorem sumN_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hlt := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    show sumN n f + f n = sumN n g + g n
    omega

theorem sumN_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumN n (fun i => f i + g i) + (f n + g n) = sumN n f + f n + (sumN n g + g n)
    omega

theorem sumN_mul_left (c n : Nat) (f : Nat → Nat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero =>
    show (0 : Nat) = c * 0
    rw [Nat.mul_zero]
  | succ n ih =>
    show sumN n (fun i => c * f i) + c * f n = c * (sumN n f + f n)
    rw [ih, Nat.mul_add]

theorem sumN_mul_right (c n : Nat) (f : Nat → Nat) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero =>
    show (0 : Nat) = 0 * c
    rw [Nat.zero_mul]
  | succ n ih =>
    show sumN n (fun i => f i * c) + f n * c = (sumN n f + f n) * c
    rw [ih, Nat.add_mul]

theorem sumN_swap (n d : Nat) (f : Nat → Nat → Nat) :
    sumN n (fun i => sumN d (fun j => f i j)) = sumN d (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero =>
    show (0 : Nat) = sumN d (fun _ => 0)
    rw [sumN_zero]
  | succ n ih =>
    show sumN n (fun i => sumN d (fun j => f i j)) + sumN d (fun j => f n j) =
      sumN d (fun j => sumN n (fun i => f i j) + f n j)
    rw [sumN_add d (fun j => sumN n (fun i => f i j)) (fun j => f n j), ih]

theorem sumN_mod_congr (M n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i % M = g i % M) :
    sumN n f % M = sumN n g % M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hlt := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    show (sumN n f + f n) % M = (sumN n g + g n) % M
    rw [Nat.add_mod (sumN n f) (f n) M, hlt, hn, ← Nat.add_mod (sumN n g) (g n) M]

theorem mul_mod_congr (M c : Nat) {a b : Nat} (h : a % M = b % M) : a * c % M = b * c % M := by
  rw [Nat.mul_mod a c M, h, ← Nat.mul_mod b c M]

/-! ## The exchange -/

/-- `Σ_j (Σ_i λ_i m_ij) k_j = Σ_i λ_i (Σ_j m_ij k_j)`. -/
theorem exchange (n d : Nat) (lam : Nat → Nat) (m : Nat → Nat → Nat) (k : Nat → Nat) :
    sumN d (fun j => sumN n (fun i => lam i * m i j) * k j) =
      sumN n (fun i => lam i * sumN d (fun j => m i j * k j)) := by
  have h1 : (fun j => sumN n (fun i => lam i * m i j) * k j) =
      fun j => sumN n (fun i => lam i * (m i j * k j)) := by
    funext j
    have a : sumN n (fun i => lam i * m i j * k j) = sumN n (fun i => lam i * m i j) * k j :=
      sumN_mul_right (k j) n (fun i => lam i * m i j)
    have b : sumN n (fun i => lam i * m i j * k j) = sumN n (fun i => lam i * (m i j * k j)) :=
      sumN_congr n _ _ (fun i _ => Nat.mul_assoc (lam i) (m i j) (k j))
    exact a.symm.trans b
  have h2 : (fun i => sumN d (fun j => lam i * (m i j * k j))) =
      fun i => lam i * sumN d (fun j => m i j * k j) := by
    funext i
    exact sumN_mul_left (lam i) d (fun j => m i j * k j)
  have h3 : sumN d (fun j => sumN n (fun i => lam i * (m i j * k j))) =
      sumN n (fun i => sumN d (fun j => lam i * (m i j * k j))) :=
    (sumN_swap n d (fun i j => lam i * (m i j * k j))).symm
  exact ((congrArg (sumN d) h1).trans h3).trans (congrArg (sumN n) h2)

/-- `Σ_j Σ_i λ_i m_ij = Σ_i λ_i (Σ_j m_ij)`. -/
theorem exchange_one (n d : Nat) (lam : Nat → Nat) (m : Nat → Nat → Nat) :
    sumN d (fun j => sumN n (fun i => lam i * m i j)) =
      sumN n (fun i => lam i * sumN d (fun j => m i j)) := by
  have h2 : (fun i => sumN d (fun j => lam i * m i j)) =
      fun i => lam i * sumN d (fun j => m i j) := by
    funext i
    exact sumN_mul_left (lam i) d (fun j => m i j)
  have h3 : sumN d (fun j => sumN n (fun i => lam i * m i j)) =
      sumN n (fun i => sumN d (fun j => lam i * m i j)) :=
    (sumN_swap n d (fun i j => lam i * m i j)).symm
  exact h3.trans (congrArg (sumN n) h2)

theorem dotNat_snoc : ∀ (as bs : List Nat) (a b : Nat), as.length = bs.length →
    dotNat (as ++ [a]) (bs ++ [b]) = dotNat as bs + a * b
  | [], [], a, b, _ => by
    show a * b + 0 = 0 + a * b
    omega
  | x :: as, y :: bs, a, b, h => by
    have ih := dotNat_snoc as bs a b (by simpa using h)
    show x * y + dotNat (as ++ [a]) (bs ++ [b]) = x * y + dotNat as bs + a * b
    omega
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- A projection of rows given by their index is a sum over the indices. -/
theorem dotNat_range (n : Nat) (f g : Nat → Nat) :
    dotNat ((List.range n).map f) ((List.range n).map g) = sumN n (fun i => f i * g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have sn := dotNat_snoc ((List.range n).map f) ((List.range n).map g) (f n) (g n) (by simp)
    have ef : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
      rw [List.range_succ, List.map_append]
      all_goals rfl
    have eg : (List.range (n + 1)).map g = (List.range n).map g ++ [g n] := by
      rw [List.range_succ, List.map_append]
      all_goals rfl
    show dotNat ((List.range (n + 1)).map f) ((List.range (n + 1)).map g) =
      sumN n (fun i => f i * g i) + f n * g n
    rw [ef, eg, sn, ih]

/-- `Σ_j m_ij KC_j`: row `i` of the matrix against the key codes. -/
def mkOf (d : Nat) (m : Nat → Nat → Nat) (kc : Nat → Nat) (i : Nat) : Nat :=
  sumN d (fun j => m i j * kc j)

/-- `128 Σ_j m_ij`: row `i` of the matrix against the offset of the key codes. -/
def msOf (d : Nat) (m : Nat → Nat → Nat) (i : Nat) : Nat := 128 * sumN d (fun j => m i j)

/-- **The sum exchange.** For `μ ≡ mᵀ λ` and `ρ ≡ Σ_i λ_i (rhs_i + off_i + 2^82) + 128 Σ_j μ_j`
modulo `2^192`, the circuit's sum `Σ_i λ_i (XC_i + 2^64 TC_i) + Σ_j μ_j KC_j` is the projection by
`λ` of the committed rows `rowU`, and `ρ` is the projection by `λ` of the statement's rows `rowC`,
both modulo `2^192`. -/
theorem projection_exchange (n d : Nat) (lam mu : Nat → Nat) (m : Nat → Nat → Nat)
    (kc xc tc rhs off : Nat → Nat) (rho : Nat)
    (hmu : ∀ j, j < d → mu j % 2 ^ 192 = sumN n (fun i => lam i * m i j) % 2 ^ 192)
    (hrho : rho % 2 ^ 192 =
      (sumN n (fun i => lam i * (rhs i + off i + 2 ^ 82)) + 128 * sumN d mu) % 2 ^ 192) :
    (sumN n (fun i => lam i * (xc i + 2 ^ 64 * tc i)) + sumN d (fun j => mu j * kc j)) % 2 ^ 192 =
        dotNat ((List.range n).map lam) ((List.range n).map (rowU xc tc (mkOf d m kc))) % 2 ^ 192 ∧
      rho % 2 ^ 192 =
        dotNat ((List.range n).map lam) ((List.range n).map (rowC rhs off (msOf d m))) % 2 ^ 192 := by
  have keys : sumN d (fun j => mu j * kc j) % 2 ^ 192 =
      sumN n (fun i => lam i * mkOf d m kc i) % 2 ^ 192 := by
    have c : sumN d (fun j => mu j * kc j) % 2 ^ 192 =
        sumN d (fun j => sumN n (fun i => lam i * m i j) * kc j) % 2 ^ 192 :=
      sumN_mod_congr (2 ^ 192) d _ _ (fun j hj => mul_mod_congr (2 ^ 192) (kc j) (hmu j hj))
    have x : sumN d (fun j => sumN n (fun i => lam i * m i j) * kc j) =
        sumN n (fun i => lam i * mkOf d m kc i) := exchange n d lam m kc
    exact c.trans (congrArg (fun t => t % 2 ^ 192) x)
  have ones : sumN d mu % 2 ^ 192 =
      sumN n (fun i => lam i * sumN d (fun j => m i j)) % 2 ^ 192 := by
    have c : sumN d mu % 2 ^ 192 = sumN d (fun j => sumN n (fun i => lam i * m i j)) % 2 ^ 192 :=
      sumN_mod_congr (2 ^ 192) d mu (fun j => sumN n (fun i => lam i * m i j)) hmu
    exact c.trans (congrArg (fun t => t % 2 ^ 192) (exchange_one n d lam m))
  have eU : dotNat ((List.range n).map lam) ((List.range n).map (rowU xc tc (mkOf d m kc))) =
      sumN n (fun i => lam i * (xc i + 2 ^ 64 * tc i)) + sumN n (fun i => lam i * mkOf d m kc i) := by
    have a := dotNat_range n lam (rowU xc tc (mkOf d m kc))
    have b : sumN n (fun i => lam i * rowU xc tc (mkOf d m kc) i) =
        sumN n (fun i => lam i * (xc i + 2 ^ 64 * tc i) + lam i * mkOf d m kc i) :=
      sumN_congr n _ _ (fun i _ => Nat.mul_add (lam i) (xc i + 2 ^ 64 * tc i) (mkOf d m kc i))
    have c := sumN_add n (fun i => lam i * (xc i + 2 ^ 64 * tc i)) (fun i => lam i * mkOf d m kc i)
    exact (a.trans b).trans c
  have eC : dotNat ((List.range n).map lam) ((List.range n).map (rowC rhs off (msOf d m))) =
      sumN n (fun i => lam i * (rhs i + off i + 2 ^ 82)) +
        128 * sumN n (fun i => lam i * sumN d (fun j => m i j)) := by
    have a := dotNat_range n lam (rowC rhs off (msOf d m))
    have b : sumN n (fun i => lam i * rowC rhs off (msOf d m) i) =
        sumN n (fun i => lam i * (rhs i + off i + 2 ^ 82) +
          128 * (lam i * sumN d (fun j => m i j))) :=
      sumN_congr n _ _ (fun i _ =>
        (Nat.mul_add (lam i) (rhs i + off i + 2 ^ 82) (msOf d m i)).trans
          (congrArg (fun t => lam i * (rhs i + off i + 2 ^ 82) + t)
            (Nat.mul_left_comm (lam i) 128 (sumN d (fun j => m i j)))))
    have c := sumN_add n (fun i => lam i * (rhs i + off i + 2 ^ 82))
      (fun i => 128 * (lam i * sumN d (fun j => m i j)))
    have e := sumN_mul_left 128 n (fun i => lam i * sumN d (fun j => m i j))
    exact ((a.trans b).trans c).trans
      (congrArg (fun t => sumN n (fun i => lam i * (rhs i + off i + 2 ^ 82)) + t) e)
  refine ⟨?_, ?_⟩
  · rw [eU]
    omega
  · rw [eC]
    omega

/-! ## The rows in the ring model -/

/-- Flat codes as twelve polynomials: coefficient `t` of polynomial `r` is code `256 r + t`. -/
def unflat (f : Nat → Nat) : Fin 12 → Coeff → Nat := fun r t => f (256 * r.val + t.val)

/-- The noise codes: the remainder codes of the 256 share rows. -/
def noiseCodes (xc : Nat → Nat) : Coeff → Nat := fun c => xc (3072 + c.val)

/-- The offset of a remainder code: 128 for a key error, `2^30` for a noise coefficient. -/
def shareOff (i : Nat) : Nat := if i < 3072 then 128 else 2 ^ 30

theorem shareOff_key (i : Nat) (h : i < 3072) : shareOff i = 128 := by
  unfold shareOff
  exact ite_eq_left h

theorem shareOff_noise (i : Nat) (h : ¬i < 3072) : shareOff i = 2 ^ 30 := by
  unfold shareOff
  exact ite_eq_right h

/-- Row `i` holds modulo `2^64` for the codes: `rhs_i ≡ Σ_j m_ij (KC_j - 128) + (XC_i - offset_i)`,
with the offsets moved to the other side. -/
def RowHolds (m : Nat → Nat → Nat) (rhs kc xc : Nat → Nat) (i : Nat) : Prop :=
  (xc i + mkOf 3072 m kc i) % 2 ^ 64 = (rhs i + shareOff i + msOf 3072 m i) % 2 ^ 64

theorem cast_sumN (n : Nat) (f : Nat → Nat) :
    ((sumN n f : Nat) : Int) = rsum n (fun j => (f j : Int)) := by
  induction n with
  | zero =>
    show ((0 : Nat) : Int) = 0
    omega
  | succ n ih =>
    show ((sumN n f + f n : Nat) : Int) = rsum n (fun j => (f j : Int)) + (f n : Int)
    omega

theorem rsum_append (n : Nat) (G : Nat → Int) :
    ∀ k, rsum (n + k) G = rsum n G + rsum k (fun t => G (n + t))
  | 0 => by
    show rsum n G = rsum n G + 0
    omega
  | k + 1 => by
    have ih := rsum_append n G k
    show rsum (n + k) G + G (n + k) = rsum n G + (rsum k (fun t => G (n + t)) + G (n + k))
    omega

/-- A sum over `a b` indices is a sum of `a` sums over `b` indices. -/
theorem rsum_block (b : Nat) (G : Nat → Int) :
    ∀ a, rsum (a * b) G = rsum a (fun r => rsum b (fun t => G (b * r + t)))
  | 0 => by
    have e : rsum (0 * b) G = rsum 0 G := congrArg (fun t => rsum t G) (Nat.zero_mul b)
    exact e
  | a + 1 => by
    have ih := rsum_block b G a
    have e : rsum ((a + 1) * b) G = rsum (a * b + b) G :=
      congrArg (fun t => rsum t G) (Nat.succ_mul a b)
    have sp := rsum_append (a * b) G b
    have cg : rsum b (fun t => G (a * b + t)) = rsum b (fun t => G (b * a + t)) :=
      rsum_congr b _ _ (fun t _ => congrArg G (congrArg (fun s => s + t) (Nat.mul_comm a b)))
    show rsum ((a + 1) * b) G =
      rsum a (fun r => rsum b (fun t => G (b * r + t))) + rsum b (fun t => G (b * a + t))
    omega

/-- A sum over the 3,072 flat indices as a sum over twelve polynomials of 256 coefficients. -/
theorem rsum_blocks (G : Nat → Int) :
    rsum 3072 G = sumQuorum (List.finRange 12) (fun r =>
      sumQuorum (List.finRange 256) (fun t => G (256 * r.val + t.val))) := by
  have blk : rsum (12 * 256) G = rsum 12 (fun r => rsum 256 (fun t => G (256 * r + t))) :=
    rsum_block 256 G 12
  have fin : sumQuorum (List.finRange 12) (fun r =>
      sumQuorum (List.finRange 256) (fun t => G (256 * r.val + t.val))) =
      rsum 12 (fun r => rsum 256 (fun t => G (256 * r + t))) :=
    sumQuorum_finRange 12
      (fun r => sumQuorum (List.finRange 256) (fun t => G (256 * r.val + t.val)))
      (fun r => rsum 256 (fun t => G (256 * r + t)))
      (fun r => (sumQuorum_finRange 256 (fun t => G (256 * r.val + t.val))
        (fun t => G (256 * r.val + t)) (fun _ => rfl)).symm)
  exact blk.trans fin.symm

theorem mul_emod_congr (M K : Int) {a t : Int} (h : a % M = t % M) :
    (a * K) % M = (K * t) % M := by
  rw [Int.mul_comm a K, Int.mul_emod K a M, h, ← Int.mul_emod K t M]

/-- **One row of the matrix.** When the entries of row `i` are, modulo `2^64`, the coefficients
that multiply the key in coefficient `c` of `⟨u, K⟩`, the row against the key codes is that
coefficient for the decoded key, plus the row against the codes' offset. -/
theorem flat_row (m : Nat → Nat → Nat) (kc : Nat → Nat) (i : Nat) (u : Vec) (c : Coeff)
    (hm : ∀ (r : Fin 12) (t : Coeff),
      (m i (256 * r.val + t.val) : Int) % (q : Int) = twist (u r) t c % (q : Int)) :
    ((mkOf 3072 m kc i : Nat) : Int) % (q : Int) =
      (flatRow u (keyOf (unflat kc)) c + ((msOf 3072 m i : Nat) : Int)) % (q : Int) := by
  have e1 : ((mkOf 3072 m kc i : Nat) : Int) =
      rsum 3072 (fun j => (m i j : Int) * (kc j : Int)) :=
    (cast_sumN 3072 (fun j => m i j * kc j)).trans
      (rsum_congr 3072 _ _ (fun j _ => Int.natCast_mul (m i j) (kc j)))
  have e2 : ((msOf 3072 m i : Nat) : Int) = 128 * rsum 3072 (fun j => (m i j : Int)) := by
    have a := cast_sumN 3072 (fun j => m i j)
    show ((128 * sumN 3072 (fun j => m i j) : Nat) : Int) = 128 * rsum 3072 (fun j => (m i j : Int))
    omega
  have e3 : rsum 3072 (fun j => (m i j : Int) * ((kc j : Int) - 128)) =
      rsum 3072 (fun j => (m i j : Int) * (kc j : Int)) +
        (-128) * rsum 3072 (fun j => (m i j : Int)) := by
    have a : rsum 3072 (fun j => (m i j : Int) * ((kc j : Int) - 128)) =
        rsum 3072 (fun j => (m i j : Int) * (kc j : Int) + (-128) * (m i j : Int)) :=
      rsum_congr 3072 _ _ (fun j _ => by
        have s := Int.mul_sub (m i j : Int) (kc j : Int) 128
        show (m i j : Int) * ((kc j : Int) - 128) =
          (m i j : Int) * (kc j : Int) + (-128) * (m i j : Int)
        omega)
    have b := rsum_add 3072 (fun j => (m i j : Int) * (kc j : Int))
      (fun j => (-128) * (m i j : Int))
    have s := rsum_mul_left (-128) 3072 (fun j => (m i j : Int))
    omega
  have e4 := rsum_blocks (fun j => (m i j : Int) * ((kc j : Int) - 128))
  have e5 : sumQuorum (List.finRange 12) (fun r => sumQuorum (List.finRange 256) (fun t =>
        (m i (256 * r.val + t.val) : Int) * ((kc (256 * r.val + t.val) : Int) - 128))) % (q : Int) =
      sumQuorum (List.finRange 12) (fun r => sumQuorum (List.finRange 256) (fun t =>
        keyOf (unflat kc) r t * twist (u r) t c)) % (q : Int) :=
    sumQuorum_emod_congr (q : Int) (List.finRange 12) _ _ (fun r _ =>
      sumQuorum_emod_congr (q : Int) (List.finRange 256) _ _ (fun t _ =>
        mul_emod_congr (q : Int) ((kc (256 * r.val + t.val) : Int) - 128) (hm r t)))
  have e6 : sumQuorum (List.finRange 12) (fun r => sumQuorum (List.finRange 256) (fun t =>
        (m i (256 * r.val + t.val) : Int) * ((kc (256 * r.val + t.val) : Int) - 128))) % (q : Int) =
      flatRow u (keyOf (unflat kc)) c % (q : Int) := e5
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at e5 e6 ⊢
  omega

/-- The public values of a share proof against the committee's: `m` is the matrix of
`K ↦ (Aᵀ K, ⟨B, K⟩)` modulo `2^64` in the order of the circuit (row `256 p + c` is coefficient `c`
of key row `p`, row `3072 + c` coefficient `c` of the share; column `256 r + t` is coefficient `t`
of key polynomial `r`), `rhs` is `(vk, y)` modulo `2^64` in that order, and `μ`, `ρ` are what
`SharePublic::derive` computes from the challenge `λ`. -/
structure Derived (A : Mat) (B vk : Vec) (y : Poly) (m : Nat → Nat → Nat) (rhs lam mu : Nat → Nat)
    (rho : Nat) : Prop where
  keyMatrix : ∀ (p r : Fin 12) (c t : Coeff),
    (m (256 * p.val + c.val) (256 * r.val + t.val) : Int) % (q : Int) =
      twist (A r p) t c % (q : Int)
  shareMatrix : ∀ (r : Fin 12) (c t : Coeff),
    (m (3072 + c.val) (256 * r.val + t.val) : Int) % (q : Int) = twist (B r) t c % (q : Int)
  keyTarget : ∀ (p : Fin 12) (c : Coeff),
    (rhs (256 * p.val + c.val) : Int) % (q : Int) = vk p c % (q : Int)
  shareTarget : ∀ c : Coeff, (rhs (3072 + c.val) : Int) % (q : Int) = y c % (q : Int)
  mu_eq : ∀ j, j < 3072 → mu j % 2 ^ 192 = sumN 3328 (fun i => lam i * m i j) % 2 ^ 192
  rho_eq : rho % 2 ^ 192 =
    (sumN 3328 (fun i => lam i * (rhs i + shareOff i + 2 ^ 82)) + 128 * sumN 3072 mu) % 2 ^ 192

/-- What a satisfying witness of the share circuit holds, as numbers: key codes and key-error
codes that are bytes, noise codes at most `2^31`, and the equation over the public `λ`, `μ`, `ρ`. -/
structure Decoded (lam mu : Nat → Nat) (rho : Nat) (kc xc tc : Nat → Nat) : Prop where
  key : ∀ j, j < 3072 → kc j < 256
  err : ∀ j, j < 3072 → xc j < 256
  noise : ∀ c, c < 256 → xc (3072 + c) ≤ 2 ^ 31
  sum : (sumN 3328 (fun i => lam i * (xc i + 2 ^ 64 * tc i)) +
    sumN 3072 (fun j => mu j * kc j)) % 2 ^ 192 = rho % 2 ^ 192

/-- A key row that holds for the codes is the key row of the ring model. -/
theorem key_row {A : Mat} {B vk : Vec} {y : Poly} {m : Nat → Nat → Nat} {rhs lam mu : Nat → Nat}
    {rho : Nat} (st : Derived A B vk y m rhs lam mu rho) (kc xc : Nat → Nat) (p : Fin 12)
    (c : Coeff) (holds : RowHolds m rhs kc xc (256 * p.val + c.val)) :
    vk p c % (q : Int) =
      (flatRow (col A p) (keyOf (unflat kc)) c + keyOf (unflat xc) p c) % (q : Int) := by
  have hp := p.isLt
  have hc := c.isLt
  have off := shareOff_key (256 * p.val + c.val) (by omega)
  have fr := flat_row m kc (256 * p.val + c.val) (col A p) c (fun r t => st.keyMatrix p r c t)
  have tg := st.keyTarget p c
  have hrow : (xc (256 * p.val + c.val) + mkOf 3072 m kc (256 * p.val + c.val)) % 2 ^ 64 =
      (rhs (256 * p.val + c.val) + shareOff (256 * p.val + c.val) +
        msOf 3072 m (256 * p.val + c.val)) % 2 ^ 64 := holds
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  show vk p c % (q : Int) =
    (flatRow (col A p) (keyOf (unflat kc)) c + ((xc (256 * p.val + c.val) : Int) - 128)) % (q : Int)
  rw [hq] at fr tg ⊢
  omega

/-- A share row that holds for the codes is the share row of the ring model. -/
theorem share_row {A : Mat} {B vk : Vec} {y : Poly} {m : Nat → Nat → Nat} {rhs lam mu : Nat → Nat}
    {rho : Nat} (st : Derived A B vk y m rhs lam mu rho) (kc xc : Nat → Nat) (c : Coeff)
    (holds : RowHolds m rhs kc xc (3072 + c.val)) :
    y c % (q : Int) =
      (flatRow B (keyOf (unflat kc)) c + noiseOf (noiseCodes xc) c) % (q : Int) := by
  have hc := c.isLt
  have off := shareOff_noise (3072 + c.val) (by omega)
  have fr := flat_row m kc (3072 + c.val) B c (fun r t => st.shareMatrix r c t)
  have tg := st.shareTarget c
  have hrow : (xc (3072 + c.val) + mkOf 3072 m kc (3072 + c.val)) % 2 ^ 64 =
      (rhs (3072 + c.val) + shareOff (3072 + c.val) + msOf 3072 m (3072 + c.val)) % 2 ^ 64 := holds
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  show y c % (q : Int) =
    (flatRow B (keyOf (unflat kc)) c + ((xc (3072 + c.val) : Int) - 2 ^ 30)) % (q : Int)
  rw [hq] at fr tg ⊢
  omega

/-! ## Either the share opens, or the challenge is one of few -/

/-- Every row holds modulo `2^64`, and what `share_rows_open` gives for the decoded key
`K = KC - 128`, key error `e = XC - 128` and noise `E = XC - 2^30`: the key rows, the share within
the seat's noise of `⟨B, K⟩`, and the kernel vector `(K - K_d, e - e_d)` to the dealt key with
every coefficient within 254. -/
structure Opens (A : Mat) (B vk : Vec) (y : Poly) (m : Nat → Nat → Nat) (rhs kc xc : Nat → Nat)
    (Kd ed : Vec) : Prop where
  rows : ∀ i, i < 3328 → RowHolds m rhs kc xc i
  keyRows : ∀ j a, vk j a % (q : Int) =
    row (col A j) (keyOf (unflat kc)) (keyOf (unflat xc) j) a % (q : Int)
  share : ShareOpens B (keyOf (unflat kc)) y
  kernel : Kernel A (fun i b => keyOf (unflat kc) i b - Kd i b)
    (fun j b => keyOf (unflat xc) j b - ed j b)
  keyShort : ∀ i, short (fun b => keyOf (unflat kc) i b - Kd i b) 254
  errShort : ∀ j, short (fun b => keyOf (unflat xc) j b - ed j b) 254

/-- The challenge `l` satisfies the projection of the committed rows against the statement's. -/
abbrev Passes (m : Nat → Nat → Nat) (rhs kc xc tc : Nat → Nat) (l : List Nat) : Prop :=
  dotNat l ((List.range 3328).map (rowU xc tc (mkOf 3072 m kc))) % 2 ^ 192 =
    dotNat l ((List.range 3328).map (rowC rhs shareOff (msOf 3072 m))) % 2 ^ 192

/-- Some row fails modulo `2^64`, the challenge `l` satisfies the projection all the same, and of
the `(2^128)^3328` challenges at most `(2^128)^3328 / 2^128` do. -/
def RareChallenge (m : Nat → Nat → Nat) (rhs kc xc tc : Nat → Nat) (l : List Nat) : Prop :=
  ∃ i, i < 3328 ∧ ¬RowHolds m rhs kc xc i ∧ Passes m rhs kc xc tc l ∧
    2 ^ 128 * vpirProbeMass (2 ^ 128) 3328
        (fun l' => if Passes m rhs kc xc tc l' then 1 else 0) ≤ (2 ^ 128) ^ 3328

theorem exists_failing (P : Nat → Prop) (n : Nat) (h : ¬∀ i, i < n → P i) :
    ∃ i, i < n ∧ ¬P i :=
  Classical.byContradiction fun no =>
    h fun i hi => Classical.byContradiction fun np => no ⟨i, hi, np⟩

/-- **The share proof, end to end.** For public values derived from the committee's matrix and
`(vk, y)` and from the challenge `λ`, and codes in range that satisfy the circuit's equation:
either every one of the 3,328 rows holds modulo `2^64` and the share opens, or a row fails and `λ`
is one of the at most `(2^128)^3328 / 2^128` challenges that satisfy the projection for these
codes. -/
theorem share_opens_or_challenge_is_rare {A : Mat} {B vk : Vec} {y : Poly}
    {m : Nat → Nat → Nat} {rhs lam mu : Nat → Nat} {rho : Nat} {kc xc tc : Nat → Nat}
    (st : Derived A B vk y m rhs lam mu rho) (op : Decoded lam mu rho kc xc tc)
    (Kd ed : Vec) (hKd : ∀ i, short (Kd i) 126) (hed : ∀ j, short (ed j) 126)
    (dealt : ∀ j a, vk j a % (q : Int) = row (col A j) Kd (ed j) a % (q : Int)) :
    Opens A B vk y m rhs kc xc Kd ed ∨
      RareChallenge m rhs kc xc tc ((List.range 3328).map lam) := by
  have ex := projection_exchange 3328 3072 lam mu m kc xc tc rhs shareOff rho st.mu_eq st.rho_eq
  have passes : Passes m rhs kc xc tc ((List.range 3328).map lam) := by
    have s := op.sum
    have e1 := ex.1
    have e2 := ex.2
    show dotNat ((List.range 3328).map lam)
        ((List.range 3328).map (rowU xc tc (mkOf 3072 m kc))) % 2 ^ 192 =
      dotNat ((List.range 3328).map lam)
        ((List.range 3328).map (rowC rhs shareOff (msOf 3072 m))) % 2 ^ 192
    omega
  by_cases hall : ∀ i, i < 3328 → RowHolds m rhs kc xc i
  · refine Or.inl ?_
    have keyRows : ∀ (j : Fin 12) (c : Coeff), vk j c % (q : Int) =
        (flatRow (col A j) (keyOf (unflat kc)) c + keyOf (unflat xc) j c) % (q : Int) :=
      fun j c => key_row st kc xc j c
        (hall (256 * j.val + c.val) (by have hj := j.isLt; have hc := c.isLt; omega))
    have shareRows : ∀ c : Coeff, y c % (q : Int) =
        (flatRow B (keyOf (unflat kc)) c + noiseOf (noiseCodes xc) c) % (q : Int) :=
      fun c => share_row st kc xc c (hall (3072 + c.val) (by have hc := c.isLt; omega))
    have opened := share_rows_open A B vk y (unflat kc) (unflat xc) (noiseCodes xc)
      (fun i t => op.key (256 * i.val + t.val) (by have hi := i.isLt; have ht := t.isLt; omega))
      (fun j c => op.err (256 * j.val + c.val) (by have hj := j.isLt; have hc := c.isLt; omega))
      (fun c => op.noise c.val c.isLt)
      keyRows shareRows Kd ed hKd hed dealt
    exact ⟨hall, opened.1, opened.2.1, opened.2.2.1, opened.2.2.2.1, opened.2.2.2.2⟩
  · refine Or.inr ?_
    obtain ⟨i, hi, fails⟩ := exists_failing (RowHolds m rhs kc xc) 3328 hall
    unfold RareChallenge
    exact ⟨i, hi, fails, passes,
      share_projection_mass_le 3328 xc tc (mkOf 3072 m kc) rhs shareOff (msOf 3072 m) i hi fails⟩

/-- Codes that open a share in row `i` do not open the share moved by `2^63`: for the moved
right-hand sides the row fails, so `Opens` is refused and what is left is `RareChallenge`. -/
#tooth tooth_moved_row_does_not_open : ∀ (A : Mat) (B vk : Vec) (y : Poly) (m : Nat → Nat → Nat)
    (rhs kc xc : Nat → Nat) (Kd ed : Vec) (i : Nat), i < 3328 → RowHolds m rhs kc xc i →
    ¬Opens A B vk y m (fun k => rhs k + 2 ^ 63) kc xc Kd ed := by
  intro A B vk y m rhs kc xc Kd ed i hi holds opens
  have moved : (xc i + mkOf 3072 m kc i) % 2 ^ 64 =
      (rhs i + 2 ^ 63 + shareOff i + msOf 3072 m i) % 2 ^ 64 := opens.rows i hi
  have was : (xc i + mkOf 3072 m kc i) % 2 ^ 64 =
      (rhs i + shareOff i + msOf 3072 m i) % 2 ^ 64 := holds
  omega

/-! ## One instance of the premises -/

theorem twist_zero (j i : Coeff) : twist (fun _ => 0) j i = 0 := by
  show (if j.val ≤ i.val then (0 : Int) else -0) = 0
  split <;> rfl

/-- `Derived` is inhabited: the zero matrix, request, public key and share, with the challenge
zero. -/
theorem derived_zero :
    Derived zeroMat zeroVec zeroVec (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) 0 where
  keyMatrix := fun _ _ c t => congrArg (fun z : Int => z % (q : Int)) (twist_zero t c).symm
  shareMatrix := fun _ c t => congrArg (fun z : Int => z % (q : Int)) (twist_zero t c).symm
  keyTarget := fun _ _ => rfl
  shareTarget := fun _ => rfl
  mu_eq := fun _ _ => by
    have z : sumN 3328 (fun _ => 0 * 0) = 0 :=
      (sumN_congr 3328 _ _ (fun _ _ => Nat.mul_zero 0)).trans (sumN_zero 3328)
    show (0 : Nat) % 2 ^ 192 = sumN 3328 (fun _ => 0 * 0) % 2 ^ 192
    omega
  rho_eq := by
    have z1 : sumN 3328 (fun i => 0 * (0 + shareOff i + 2 ^ 82)) = 0 :=
      (sumN_congr 3328 _ _ (fun i _ => Nat.zero_mul (0 + shareOff i + 2 ^ 82))).trans
        (sumN_zero 3328)
    have z2 : sumN 3072 (fun _ => 0) = 0 := sumN_zero 3072
    show (0 : Nat) % 2 ^ 192 =
      (sumN 3328 (fun i => 0 * (0 + shareOff i + 2 ^ 82)) + 128 * sumN 3072 (fun _ => 0)) % 2 ^ 192
    omega

/-- `Decoded` is inhabited for that statement: the codes of a zero key, key error and noise, with
carries of zero. -/
theorem decoded_zero :
    Decoded (fun _ => 0) (fun _ => 0) 0 (fun _ => 128) shareOff (fun _ => 2 ^ 18) where
  key := fun _ _ => by
    show (128 : Nat) < 256
    omega
  err := fun j hj => by
    have e := shareOff_key j hj
    omega
  noise := fun c _ => by
    have e := shareOff_noise (3072 + c) (by omega)
    omega
  sum := by
    have z1 : sumN 3328 (fun i => 0 * (shareOff i + 2 ^ 64 * 2 ^ 18)) = 0 :=
      (sumN_congr 3328 _ _ (fun i _ => Nat.zero_mul (shareOff i + 2 ^ 64 * 2 ^ 18))).trans
        (sumN_zero 3328)
    have z2 : sumN 3072 (fun _ => 0 * 128) = 0 :=
      (sumN_congr 3072 _ _ (fun _ _ => Nat.zero_mul 128)).trans (sumN_zero 3072)
    show (sumN 3328 (fun i => 0 * (shareOff i + 2 ^ 64 * 2 ^ 18)) +
      sumN 3072 (fun _ => 0 * 128)) % 2 ^ 192 = 0 % 2 ^ 192
    omega

/-- Every row of that instance holds. -/
theorem rowHolds_zero (i : Nat) :
    RowHolds (fun _ _ => 0) (fun _ => 0) (fun _ => 128) shareOff i := by
  have z1 : sumN 3072 (fun _ => 0 * 128) = 0 :=
    (sumN_congr 3072 _ _ (fun _ _ => Nat.zero_mul 128)).trans (sumN_zero 3072)
  have z2 : sumN 3072 (fun _ => 0) = 0 := sumN_zero 3072
  show (shareOff i + sumN 3072 (fun _ => 0 * 128)) % 2 ^ 64 =
    (0 + shareOff i + 128 * sumN 3072 (fun _ => 0)) % 2 ^ 64
  omega

theorem dealt_zero (j : Fin 12) (a : Coeff) :
    zeroVec j a % (q : Int) = row (col zeroMat j) zeroVec (zeroVec j) a % (q : Int) := by
  have h : row (col zeroMat j) zeroVec (zeroVec j) a = 0 := by
    show inner zeroVec zeroVec a + 0 = 0
    rw [← flatRow_eq_inner, flatRow_zero]
    all_goals rfl
  rw [h]
  all_goals rfl

/-- The premises of `share_opens_or_challenge_is_rare` hold together. -/
theorem share_opens_zero :
    Opens zeroMat zeroVec zeroVec (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 128) shareOff
        zeroVec zeroVec ∨
      RareChallenge (fun _ _ => 0) (fun _ => 0) (fun _ => 128) shareOff (fun _ => 2 ^ 18)
        ((List.range 3328).map fun _ => 0) :=
  share_opens_or_challenge_is_rare derived_zero decoded_zero zeroVec zeroVec
    (fun _ _ => by show (0 : Int).natAbs ≤ 126; decide)
    (fun _ _ => by show (0 : Int).natAbs ≤ 126; decide)
    dealt_zero

end PanZk.Zkvm.ObliviousDirectoryShareProjection

#assert_std_axioms
  PanZk.Zkvm.ObliviousDirectoryShareProjection.exchange
  PanZk.Zkvm.ObliviousDirectoryShareProjection.exchange_one
  PanZk.Zkvm.ObliviousDirectoryShareProjection.dotNat_range
  PanZk.Zkvm.ObliviousDirectoryShareProjection.projection_exchange
  PanZk.Zkvm.ObliviousDirectoryShareProjection.rsum_blocks
  PanZk.Zkvm.ObliviousDirectoryShareProjection.flat_row
  PanZk.Zkvm.ObliviousDirectoryShareProjection.key_row
  PanZk.Zkvm.ObliviousDirectoryShareProjection.share_row
  PanZk.Zkvm.ObliviousDirectoryShareProjection.share_opens_or_challenge_is_rare
  PanZk.Zkvm.ObliviousDirectoryShareProjection.tooth_moved_row_does_not_open
  PanZk.Zkvm.ObliviousDirectoryShareProjection.derived_zero
  PanZk.Zkvm.ObliviousDirectoryShareProjection.decoded_zero
  PanZk.Zkvm.ObliviousDirectoryShareProjection.rowHolds_zero
  PanZk.Zkvm.ObliviousDirectoryShareProjection.share_opens_zero
