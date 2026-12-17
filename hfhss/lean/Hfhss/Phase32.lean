import Hfhss.StreamReinsPire

/-!
# Decoding a checked StreamReinsPIRe reply with a 32-bit private phase

The client retains a quantized representative modulo C only for the final
decryption step. Verification still takes place modulo q. The hypothesis on
the reply is the honest phase congruence after that check. Bounds on the
message and the realized noise are separate hypotheses.

All divisions below are Euclidean. Adding half a tick then shifting right
rounds ties toward positive infinity, including for negative decoded values.
-/

namespace Hfhss.Phase32

open StreamReinsPire

def q : Int := 288230373735792641
def C : Int := 96076791245264213
def S : Int := 25165824
def Δ : Int := 67108864
def messageMax : Nat := 697866057
def capacity : Nat := 715827876
def noiseLimit : Nat := 20971516

theorem parameters :
    q = qStream58 ∧ q = 3 * C + 2 ∧ S = 3 * 2^23 ∧ Δ = 2^26 ∧
    messageMax = 511 * 1365687 ∧ (noiseLimit : Int) = Δ / 2 - S / 2 - 4 := by
  decide +kernel

def canonical (x : Int) : Prop := 0 ≤ x ∧ x < q

def index (a : Int) : Int := (a % C + S / 2) / S

def pack (a : Int) : UInt32 := UInt32.ofNat (index a).toNat

/-- Signed finalizer, as in the ordinary decrypt-round-shift operation. -/
def finish (modulus z : Int) : Int := (centerMod modulus z + Δ / 2) >>> 26

def decode (y : Int) (h : UInt32) : Int := finish C (y + (h.toNat : Int) * S)

def full (y a : Int) : Int := finish q (y + a)

theorem index_bounds (a : Int) : 0 ≤ index a ∧ index a ≤ 3817748676 := by
  unfold index C S
  omega

theorem pack_exact (a : Int) : ((pack a).toNat : Int) = index a := by
  have h := index_bounds a
  unfold pack
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h.1]

/-- The lower endpoint is open because a halfway remainder rounds up. -/
theorem quantization (a : Int) :
    -(S / 2) < index a * S - a % C ∧ index a * S - a % C ≤ S / 2 := by
  unfold index S
  omega

variable {a y m e t : Int}

/-- The wrap count follows from canonical representatives. It does not
have to be recovered by either the encoder or the decoder. -/
theorem wraps (ha : canonical a) (hy : canonical y)
    (hm : m.natAbs ≤ capacity) (he : e.natAbs < noiseLimit)
    (eqn : y + a = Δ * m + e + t * q) : t = 0 ∨ t = 1 ∨ t = 2 := by
  unfold canonical q at ha hy
  unfold Δ q at eqn
  unfold capacity at hm
  unfold noiseLimit at he
  omega

/-- Each wrap of q contributes exactly two units after folding modulo C. -/
theorem fold_eq (eqn : y + a = Δ * m + e + t * q) :
    (y + index a * S) % C =
      (Δ * m + (e + 2 * t + (index a * S - a % C))) % C := by
  have h : y + index a * S =
      Δ * m + (e + 2 * t + (index a * S - a % C)) + (3 * t - a / C) * C := by
    have hdiv := Int.emod_add_mul_ediv a C
    unfold q at eqn
    unfold C at hdiv ⊢
    omega
  rw [h, Int.add_mul_emod_self_right]

theorem folded_noise (he : e.natAbs < noiseLimit) (ht : t = 0 ∨ t = 1 ∨ t = 2) (a : Int) :
    (e + 2 * t + (index a * S - a % C)).natAbs < Δ / 2 := by
  have h := quantization a
  unfold S at h
  unfold Δ S
  unfold noiseLimit at he
  omega

private theorem finish_exact {modulus z err : Int}
    (hmod : C ≤ modulus) (hm : m.natAbs ≤ capacity) (he : err.natAbs < Δ / 2)
    (hz : z % modulus = (Δ * m + err) % modulus) : finish modulus z = m := by
  have hc : centerMod modulus z = centerMod modulus (Δ * m + err) := by
    unfold centerMod
    rw [hz]
  unfold finish
  rw [hc, Int.shiftRight_eq_div_pow]
  unfold Δ at he ⊢
  unfold C at hmod
  unfold capacity at hm
  exact decode_phase modulus 33554432 m err (by decide) (by omega)
    (by omega) (by omega) (by omega)

/-- Direct correctness for the integer phase equation, with t derived
from its canonical representatives. -/
theorem decode_exact (ha : canonical a) (hy : canonical y)
    (hm : m.natAbs ≤ capacity) (he : e.natAbs < noiseLimit)
    (eqn : y + a = Δ * m + e + t * q) : decode y (pack a) = m := by
  unfold decode
  rw [pack_exact]
  exact finish_exact (Int.le_refl _) hm (folded_noise he (wraps ha hy hm he eqn) a) (fold_eq eqn)

/-- The caller needs only the full-field congruence. Both finalizers
return the intended signed message on the same stated noise event. -/
theorem recover_up_to_capacity (ha : canonical a) (hy : canonical y)
    (hm : m.natAbs ≤ capacity) (he : e.natAbs < noiseLimit)
    (eqn : (y + a) % q = (Δ * m + e) % q) :
    decode y (pack a) = m ∧ full y a = m := by
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eqn)
  rw [Int.mul_comm q t] at ht
  refine ⟨decode_exact ha hy hm he (t := t) (by omega), ?_⟩
  exact finish_exact (by decide) hm (by unfold Δ; unfold noiseLimit at he; omega) eqn

/-- Specialization to the measured output bound. -/
theorem recover (ha : canonical a) (hy : canonical y)
    (hm : m.natAbs ≤ messageMax) (he : e.natAbs < noiseLimit)
    (eqn : (y + a) % q = (Δ * m + e) % q) :
    decode y (pack a) = m ∧ full y a = m :=
  recover_up_to_capacity ha hy (Nat.le_trans hm (by decide)) he eqn

/-- The concrete arithmetic on stored words. Multiplication widens the
phase first and centering precedes the signed arithmetic shift. -/
def packWord (a : UInt64) : UInt32 :=
  ((a % 96076791245264213 + 12582912) / 25165824).toUInt32

def decodeWord (y : UInt64) (h : UInt32) : Int64 :=
  let u := (y + h.toUInt64 * 25165824) % 96076791245264213
  let z := u.toInt64 - (if 48038395622632106 < u then 1 else 0) * 96076791245264213
  (z + 33554432) >>> 26

theorem packWord_eq (a : UInt64) : packWord a = pack a.toNat := by
  apply UInt32.toNat_inj.mp
  unfold packWord pack
  rw [UInt64.toNat_toUInt32, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mod,
    UInt32.toNat_ofNat']
  change (((a.toNat % 96076791245264213 + 12582912) % 2^64) / 25165824) % 2^32 =
    (index a.toNat).toNat % 2^32
  rw [Nat.mod_eq_of_lt (show a.toNat % 96076791245264213 + 12582912 < 2^64 by omega)]
  unfold index C S
  omega

private theorem word_remainder (y : UInt64) (h : UInt32) (hy : canonical y.toNat) :
    (((y + h.toUInt64 * 25165824) % 96076791245264213).toNat : Int) =
      ((y.toNat : Int) + (h.toNat : Int) * S) % C := by
  unfold canonical q at hy
  have hh := h.toNat_lt
  rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64]
  change (((y.toNat + h.toNat * 25165824 % 2^64) % 2^64 % 96076791245264213 : Nat) : Int) = _
  rw [Nat.mod_eq_of_lt (show h.toNat * 25165824 < 2^64 by omega),
    Nat.mod_eq_of_lt (show y.toNat + h.toNat * 25165824 < 2^64 by omega),
    Int.natCast_emod, Int.natCast_add, Int.natCast_mul]
  rfl

private theorem shift26 (x : Int64) : (x >>> 26).toInt = x.toInt >>> 26 := by
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight', Int64.toInt_toBitVec]
  rfl

private theorem centerWord (u : UInt64) (hu : u.toNat < 96076791245264213) :
    (u.toInt64 - (if 48038395622632106 < u then 1 else 0) * 96076791245264213 +
      33554432).toInt =
      (if 2 * (u.toNat : Int) > C then (u.toNat : Int) - C else (u.toNat : Int)) + Δ / 2 := by
  have hc : u.toInt64.toInt = (u.toNat : Int) := by
    calc u.toInt64.toInt = (UInt64.ofNat u.toNat).toInt64.toInt := by rw [UInt64.ofNat_toNat]
      _ = _ := Int64.toInt_ofNat_of_lt (by omega)
  simp only [UInt64.lt_iff_toNat_lt, show (48038395622632106 : UInt64).toNat = 48038395622632106 by rfl,
    Int64.toInt_add, show (33554432 : Int64).toInt = 33554432 by rfl]
  unfold C Δ
  split
  · rw [Int64.toInt_sub, hc, show ((1 : Int64) * 96076791245264213).toInt = 96076791245264213 by rfl,
      Int.bmod_eq_of_le (n := (u.toNat : Int) - 96076791245264213) (m := 2^64) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
    split <;> omega
  · rw [Int64.toInt_sub, hc, show ((0 : Int64) * 96076791245264213).toInt = 0 by rfl,
      Int.sub_zero, Int.bmod_eq_of_le (n := (u.toNat : Int)) (m := 2^64) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
    split <;> omega

theorem decodeWord_eq (y : UInt64) (h : UInt32) (hy : canonical y.toNat) :
    (decodeWord y h).toInt = decode y.toNat h := by
  have hr := word_remainder y h hy
  have hu : ((y + h.toUInt64 * 25165824) % 96076791245264213).toNat < 96076791245264213 := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  unfold decodeWord decode finish centerMod
  rw [shift26, centerWord _ hu, hr]

theorem recoverWord (a y : UInt64) (ha : canonical a.toNat) (hy : canonical y.toNat)
    (hm : m.natAbs ≤ messageMax) (he : e.natAbs < noiseLimit)
    (eqn : ((y.toNat : Int) + a.toNat) % q = (Δ * m + e) % q) :
    (decodeWord y (packWord a)).toInt = m := by
  rw [decodeWord_eq y _ hy, packWord_eq]
  exact (recover ha hy hm he eqn).1

private theorem range_abs (n B : Nat) (f g : Nat → Int)
    (hb : ∀ i, ((f i).natAbs : Int) ≤ B * g i) :
    ((rangeSum n f).natAbs : Int) ≤ B * rangeSum n g := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    have hi := hb n
    have ha := Int.natAbs_add_le (rangeSum n f) (f n)
    rw [rangeSum, rangeSum, Int.mul_add]
    omega

/-- A checked input bound and a per-column L1 certificate suffice for the
message bound. No assumptions about cancellation or quantization signs. -/
theorem column_bound {k B L : Nat} (x w : Fin k → Int)
    (hx : ∀ i, (x i).natAbs ≤ B) (hw : finSum (fun i => (w i).natAbs) ≤ (L : Int))
    (hcap : B * L ≤ messageMax) :
    (finSum (fun i => x i * w i)).natAbs ≤ messageMax := by
  have h : ((finSum (fun i => x i * w i)).natAbs : Int) ≤
      B * finSum (fun i => (w i).natAbs) := by
    unfold finSum
    apply range_abs
    intro j
    split
    · rename_i hj
      rw [Int.natAbs_mul, Int.natCast_mul]
      exact Int.mul_le_mul_of_nonneg_right (by have := hx ⟨j,hj⟩; omega) (by omega)
    · simp
  have hc := Int.mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg B)
  rw [← Int.natCast_mul] at hc
  omega

/-- Machine-word recovery for one signed dot product. -/
theorem recoverColumn {k B L : Nat} (x w : Fin k → Int)
    (hx : ∀ i, (x i).natAbs ≤ B) (hw : finSum (fun i => (w i).natAbs) ≤ (L : Int))
    (hcap : B * L ≤ messageMax)
    (a y : UInt64) (ha : canonical a.toNat) (hy : canonical y.toNat)
    (he : e.natAbs < noiseLimit)
    (eqn : ((y.toNat : Int) + a.toNat) % q = (Δ * finSum (fun i => x i * w i) + e) % q) :
    (decodeWord y (packWord a)).toInt = finSum (fun i => x i * w i) :=
  recoverWord a y ha hy (column_bound x w hx hw hcap) he eqn

/-- Integer admission inequality used by the 89-bit union-tail check with
CBD(512), 2^30 cells and ln 2 bounded by 694/1000. The probabilistic model
itself is separate from this numerical test and from deterministic decoding. -/
theorem eligible_norm {L2 : Nat} (h : L2 ≤ 17408 * 128^2) :
    120 * 694 * 512 * (L2 + 2048 * 9 * 64^2 * (8 * 4^2 + 4)) ≤ 1000 * noiseLimit^2 := by
  unfold noiseLimit
  omega

/-! ## Boundary controls -/

/-- All wrap counts occur. Exercise both message endpoints, a halfway
remainder, the largest stored index and the final safe noise unit. -/
theorem three_wraps :
    (46832998275874821 + 12582912 = Δ * messageMax - 20971515 ∧
      (decodeWord 46832998275874821 (packWord 12582912)).toInt = messageMax) ∧
    (145320584160127666 + 96076791245264212 = Δ * (-(messageMax : Int)) - 20971515 + q ∧
      (decodeWord 145320584160127666 (packWord 96076791245264212)).toInt = -(messageMax : Int)) ∧
    (288230373691053395 + 288230373734394538 = Δ * (-1) + 20971515 + 2 * q ∧
      packWord 288230373734394538 = 3817748676 ∧
      (decodeWord 288230373691053395 (packWord 288230373734394538)).toInt = -1) := by
  decide +kernel

/-- A single extra unit of positive noise makes the double wrap land on
the wrong side of a tie. The strict symmetric threshold is necessary. -/
theorem noise_endpoint_fails :
    let a : UInt64 := 288230373734394538
    let y : UInt64 := 288230373691053396
    a.toNat < q ∧ y.toNat < q ∧
    (y.toNat : Int) + a.toNat = Δ * (-1) + noiseLimit + 2 * q ∧
    full y.toNat a.toNat = -1 ∧ (decodeWord y (packWord a)).toInt = 0 := by
  decide +kernel

/-- The first integer past the general capacity can alias even at zero noise. -/
theorem capacity_endpoint_fails :
    let y : UInt64 := 48038395645001728
    (y.toNat : Int) < q ∧ (y.toNat : Int) = Δ * ((capacity : Int) + 1) ∧
    full y.toNat 0 = (capacity : Int) + 1 ∧
    (decodeWord y (packWord 0)).toInt = -(capacity : Int) := by
  decide +kernel

#assert_std_axioms parameters pack_exact quantization wraps fold_eq folded_noise decode_exact
  recover_up_to_capacity recover packWord_eq decodeWord_eq recoverWord column_bound recoverColumn
  eligible_norm three_wraps noise_endpoint_fails capacity_endpoint_fails

end Hfhss.Phase32
