-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedMem
import Dsig.Piop.TwistSharedField

/-!
# `Dsig.Piop.TwistSharedLanes` — the Rust lane weights are independent over `GF(2)`

The Rust packs a word's 64 lane bits as `Σ_u b_u X^u` with `X^u = from_gf64(GF2_64(1 << u))`
(`word_of_lanes`), and its lane weights are `X^(2^i) = GF2_64(1 << 2^i)`, `i < 6` (`lane_weight`).
`lwF F` are those weights in a challenge field `F` (the `GF(2^64)` constants embedded by `emb`).
`lanes_indep`: `phi (lwF F) b = 0` only for `b = 0`, because `laneVal` of the weights is `X^u`
(`laneVal_lwG`, by evaluation), `phi` of `b` is the constant `GF2_64` word with `b`'s bits, and the
embedding of `GF(2^64)` into `F` is injective. So `twist_shared_valid_field` is `twist_shared_valid`
at a challenge field with the Rust lane weights, no independence hypothesis left.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing
open Dsig.BinField

namespace Shared

/-- The Rust lane weights `X^(2^i)`, `i < 6`, in `GF(2^64)`. -/
def lwG : List GF2_64 := (List.range 6).map (fun i => GF2_64.ofNat (2 ^ (2 ^ i)))

/-- **`laneVal` of the weights is `X^u`**: the Rust's `GF2_64(1 << u)`. -/
theorem laneVal_lwG : ∀ u, u < 64 → laneVal lwG u = GF2_64.ofNat (2 ^ u) := by decide +kernel

theorem phiG_testBit (b : BitVec 64) : ∀ n, n ≤ 64 → ∀ t,
    (sumTo (fun u => mul (GF2_64.ofNat (2 ^ u)) (bitVal (b.getLsbD u))) n).val.testBit t = (decide (t < n) && b.getLsbD t)
  | 0, _, t => by simp only [Nat.not_lt_zero, decide_false, Bool.false_and]; exact Nat.zero_testBit t
  | n + 1, hn, t => by
    show (add (sumTo _ n) (mul (GF2_64.ofNat (2 ^ n)) (bitVal (b.getLsbD n)))).val.testBit t = _
    rw [GF2_64.add_val, Nat.testBit_xor, phiG_testBit b n (by omega) t]
    have hv : (mul (GF2_64.ofNat (2 ^ n)) (bitVal (b.getLsbD n) : GF2_64)).val.testBit t
        = (decide (t = n) && b.getLsbD n) := by
      cases hb : b.getLsbD n
      · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, LawfulCommRing.mul_zero, Bool.and_false]
        exact Nat.zero_testBit t
      · simp only [bitVal, ↓reduceIte, mul_one, Bool.and_true]
        show (2 ^ n % 2 ^ 64).testBit t = _
        rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.testBit_two_pow]
        by_cases h : t = n
        · simp [h]
        · simp [h, Ne.symm h]
    rw [hv]
    by_cases h : t = n
    · subst h; simp
    · by_cases h' : t < n
      · simp [h', h, show t < n + 1 by omega]
      · simp [h', h, show ¬ (t < n + 1) by omega]

/-- **The Rust lane weights are independent over `GF(2)`** in `GF(2^64)`. -/
theorem lanesG_indep (b : BitVec 64) (h : phi lwG b = zero) : b = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have h' : phi lwG b = sumTo (fun u => mul (GF2_64.ofNat (2 ^ u)) (bitVal (b.getLsbD u))) 64 :=
    sumTo_congr _ (fun u hu => by rw [laneVal_lwG u hu])
  have hz := phiG_testBit b 64 (Nat.le_refl _) t
  rw [← h', h] at hz
  simp only [show (zero : GF2_64).val = 0 from rfl, Nat.zero_testBit, ht, decide_true, Bool.true_and] at hz
  rw [BitVec.getLsbD_zero]
  exact hz.symm

/-! ## In a challenge field -/

variable (F : ChallengeField)

/-- `GF(2^64)` in `F`: the constant coefficient (`from_gf64`). -/
def emb (a : GF2_64) : F.E := red F.m (Pol.C a)

/-- The Rust lane weights in `F`. -/
def lwF : List F.E := lwG.map (emb F)

theorem emb_add (a b : GF2_64) : emb F (add a b) = add (emb F a) (emb F b) := by
  unfold emb; rw [Pol.C_add, red_add]
theorem emb_mul (a b : GF2_64) : emb F (mul a b) = mul (emb F a) (emb F b) := by
  unfold emb; rw [Pol.C_mul, red_mul]
theorem emb_one : emb F one = one := by unfold emb; rw [Pol.C_one, red_one]
theorem emb_zero : emb F zero = zero := by unfold emb; rw [Pol.C_zero, red_zero]

theorem emb_bitVal (c : Bool) : emb F (bitVal c) = bitVal c := by
  cases c
  · exact emb_zero F
  · exact emb_one F

theorem laneVal_map : ∀ (ws : List GF2_64) (u : Nat), laneVal (ws.map (emb F)) u = emb F (laneVal ws u)
  | [], _ => (emb_one F).symm
  | w :: ws, u => by
    show mul (if u % 2 = 1 then emb F w else one) (laneVal (ws.map (emb F)) (u / 2))
      = emb F (mul (if u % 2 = 1 then w else one) (laneVal ws (u / 2)))
    rw [emb_mul, laneVal_map ws]
    split
    · rfl
    · rw [emb_one]

theorem phi_lwF (b : BitVec 64) : phi (lwF F) b = emb F (phi lwG b) := by
  unfold phi lwF
  have : ∀ n, sumTo (fun u => mul (laneVal (lwG.map (emb F)) u) (bitVal (b.getLsbD u))) n
      = emb F (sumTo (fun u => mul (laneVal lwG u) (bitVal (b.getLsbD u))) n) := by
    intro n
    induction n with
    | zero => exact (emb_zero F).symm
    | succ n ih =>
      show add _ (mul (laneVal (List.map (emb F) lwG) n) (bitVal (b.getLsbD n)))
        = emb F (add _ (mul (laneVal lwG n) (bitVal (b.getLsbD n))))
      rw [ih, emb_add, emb_mul, laneVal_map, emb_bitVal]
  exact this 64

/-- The embedding of `GF(2^64)` is injective: its image's constant coefficient is the word. -/
theorem emb_eq_zero (a : GF2_64) (h : emb F a = zero) : a = zero := by
  obtain ⟨g0, gs, hg⟩ : ∃ g0 gs, F.m.low = g0 :: gs := by
    have := F.m.pos
    cases hl : F.m.low with
    | nil => rw [hl] at this; exact absurd this (by decide)
    | cons g0 gs => exact ⟨g0, gs, rfl⟩
  have h1 := congrArg (fun x : F.E => x.1.headD zero) h
  have hz : ((zero : F.E).1).headD zero = zero := by
    show (List.replicate F.m.low.length zero).headD zero = zero
    rw [hg]; rfl
  have hL : ∀ n, (List.replicate n (zero : GF2_64)).getLastD zero = zero := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => cases n with
      | zero => rfl
      | succ n => rw [List.replicate_succ, List.getLastD_cons]; exact ih
  have he : (emb F a).1.headD zero = add a (add zero (mul (neg zero) g0)) := by
    show (modg F.m.low [a]).headD zero = _
    rw [hg]
    show (addHead a (padd ((zero :: List.replicate (gs.length + 1) zero).dropLast)
      (psmul (neg ((List.replicate (gs.length + 1) zero).getLastD zero)) (g0 :: gs)))).headD zero = _
    rw [hL, List.replicate_succ, List.dropLast_cons_cons]
    rfl
  change (emb F a).1.headD zero = ((zero : F.E).1).headD zero at h1
  rw [he, hz] at h1
  have : add a (add zero (mul (neg zero) g0)) = a := by
    rw [show (neg zero : GF2_64) = zero from rfl, LawfulCommRing.zero_mul, zero_add, add_zero]
  rw [this] at h1
  exact h1

/-- **The Rust lane weights are independent over `GF(2)`** in a challenge field. -/
theorem lanes_indep (b : BitVec 64) (h : phi (lwF F) b = zero) : b = 0#64 :=
  lanesG_indep b (emb_eq_zero F _ (by rw [← phi_lwF]; exact h))

theorem lwF_length : (lwF F).length = 6 := rfl

open V in
/-- **Accepted shared Twist proofs are consistent memory, at a challenge field** with the Rust lane
weights: `twist_shared_valid` with the lanes' independence discharged. -/
theorem twist_shared_valid_field (I : SInst F.E) (hlw : I.lw = lwF F) (node : Nat → F.E) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver F.E) (m0 : Nat → BitVec 64)
    (hinit : ∀ k, I.init k = phi I.lw (m0 k)) (hRv : I.RvBits) (hinc : I.IncBits) (t0 : Nat)
    (hcount : sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * F.elems.length ^ I.a7
      < ((tuples F.elems I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * F.elems.length) :
    MemCheck.Valid (MemTwist.entries (List.range (2 ^ I.κ)) m0) (MemTwist.accs t0 I.ops)
      (MemTwist.entries (List.range (2 ^ I.κ)) (MemTwist.val m0 I.ops)) :=
  twist_shared_valid I F.char2 F.elems F.nodup_elems node h0 h1 hnd hd hw hn hrv hb P (by rw [hlw]; rfl) m0 hinit
    hRv hinc (fun b hb' => lanes_indep F b (by rw [← hlw]; exact hb')) t0 hcount

open V in
/-- `twist_shared_reads` at a challenge field with the Rust lane weights. -/
theorem twist_shared_reads_field (I : SInst F.E) (hlw : I.lw = lwF F) (node : Nat → F.E) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver F.E) (m0 : Nat → BitVec 64)
    (hinit : ∀ k, I.init k = phi I.lw (m0 k)) (hRv : I.RvBits) (hinc : I.IncBits)
    (hcount : sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * F.elems.length ^ I.a7
      < ((tuples F.elems I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * F.elems.length) :
    MemTwist.Reads m0 [] I.ops ∧ (∀ o ∈ I.ops, o.key < 2 ^ I.κ) ∧ I.Good :=
  twist_shared_reads I F.char2 F.elems F.nodup_elems node h0 h1 hnd hd hw hn hrv hb P (by rw [hlw]; rfl) m0 hinit
    hRv hinc (fun b hb' => lanes_indep F b (by rw [← hlw]; exact hb')) hcount

#assert_std_axioms laneVal_lwG lanesG_indep emb_eq_zero lanes_indep twist_shared_valid_field twist_shared_reads_field

end Shared

end Dsig.Piop.Twist
