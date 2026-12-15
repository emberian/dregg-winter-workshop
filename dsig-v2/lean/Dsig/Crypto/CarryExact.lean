import Dsig.Crypto.OuterWrap
import Dsig.ConcreteSecurity.BinZkPlan

/-! Private carry equations for the 320 parity tests in row_parity.rs.
    The rows are supplied as masks. The commitment must bind the data bits
    before row selection and the carry bits before the Ext5 challenge. -/
namespace Dsig.Crypto.CarryExact
open Dsig.Crypto.OuterWrap Dsig.Piop Dsig.Category Dsig.Spine CommRingOps
set_option autoImplicit false

abbrev Equation := Bool × BitVec 19

def rhs (e : Equation) : Nat := b2n e.1 + 2 * e.2.toNat

theorem rhs_lt (e : Equation) : rhs e < 1048576 := by
  have h := e.2.isLt
  unfold rhs
  cases e.1 <;> simp only [b2n] <;> omega

theorem rhs_parity (e : Equation) : decide (rhs e % 2 = 1) = e.1 := by
  unfold rhs
  cases e.1 <;> simp [b2n] <;> omega

/-- Includes the 32 × 456 lab and the 30 × 456 example. -/
theorem exact_iff (n : Nat) (hn : n ≤ 32 * 456 * 64) (e : Equation) :
    (castNat n : Ext5) = castNat (rhs e) ↔
      n % 2 = b2n e.1 ∧ e.2.toNat = n / 2 := by
  have hq : 1048576 < p61 := by decide
  have hr := rhs_lt e
  constructor
  · intro h
    have he := castNat_ext5_inj n (rhs e) (by omega) (by omega) h
    unfold rhs at he
    cases hb : e.1 <;> simp [hb, b2n] at he ⊢ <;> omega
  · intro h
    apply congrArg (castNat : Nat → Ext5)
    unfold rhs
    omega

def honest (n : Nat) : Equation := (decide (n % 2 = 1), BitVec.ofNat 19 (n / 2))

theorem honest_rhs (n : Nat) (hn : n ≤ 32 * 456 * 64) : rhs (honest n) = n := by
  have h : n / 2 < 2 ^ 19 := by omega
  simp only [rhs, honest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  by_cases ht : n % 2 = 1 <;> simp [ht, b2n] <;> omega

theorem complete (rows : List (List Bool)) (data : List Bool)
    (hr : ∀ r ∈ rows, r.length ≤ 32 * 456 * 64) (η : Ext5) :
    FormHolds η rows data (((trueCounts rows data).map honest).map rhs) := by
  have he : ((trueCounts rows data).map honest).map rhs = trueCounts rows data := by
    rw [List.map_map]
    apply List.map_congr_left (f := rhs ∘ honest) (g := id) _ |>.trans (List.map_id _)
    intro n hn
    obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hn
    exact honest_rhs _ (Nat.le_trans (natBitDot_le_length r data) (hr r hm))
  rw [he]
  exact form_eq_rlc η rows data

/-- Fix all equations (including private carries) before varying η.
    A single wrong parity leaves at most 319 accepting Ext5 points. -/
theorem late_batch (data : List Bool) (rows : List (List Bool))
    (hr : ∀ r ∈ rows, r.length ≤ 32 * 456 * 64) (hk : rows.length = 320)
    (eqs : List Equation) (he : eqs.length = rows.length)
    (bad : eqs.map Prod.fst ≠ rows.map (fun r => gf2BitDot r data))
    (S : List Ext5) (hs : S.Nodup) :
    (S.filter fun η => decide (FormHolds η rows data (eqs.map rhs))).length ≤ 319 := by
  have hq : 1048576 < p61 := by decide
  have ne : eqs.map rhs ≠ trueCounts rows data := by
    intro ht
    apply bad
    rw [← parities_of_trueCounts, ← ht, List.map_map]
    exact List.map_congr_left (fun e _ => (rhs_parity e).symm)
  have h := bridge_bad_challenges_le_ext5 rows data (eqs.map rhs)
    (by simp [he]) (fun r hm => by have := hr r hm; omega)
    (by
      intro n hn
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hn
      exact Nat.lt_trans (rhs_lt e) hq) ne S hs
  simpa [hk] using h

/-- Enough distinct challenges for 128 bits of statistical batching soundness.
    A single base-field challenge would be too small for this argument. -/
theorem standard128_budget :
    319 * 2 ^ 128 < 2 ^ 137 ∧ 2 ^ 137 < p61 ^ 5 := by decide

open Dsig.BinField Dsig.Piop.Ext5Field Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinZkPlan (qromEnvelopeAt)

private def unpack (v : K m5) : Ext5 :=
  match v.val with
  | [a,b,c,d,e] => ⟨a,b,c,d,e⟩
  | _ => Ext5.zero

private theorem pack_unpack (v : K m5) : toK (unpack v) = v := by
  obtain ⟨l,h⟩ := v
  change l.length = 5 at h
  apply K.ext
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;>
    first | rfl | simp at h

/-- Enumerate all five independent base-field coordinates once. -/
noncomputable def points : List Ext5 := (K.elems m5 Fp61Elems.elems).map unpack

theorem points_spec :
    points.Nodup ∧ points.length = p61 ^ 5 ∧ ∀ η : Ext5, η ∈ points := by
  unfold points
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply (K.nodup_elems m5 Fp61Elems.nodup_elems).imp
    intro x y ne he
    apply ne
    simpa only [pack_unpack] using congrArg toK he
  · rw [List.length_map, K.length_elems, Fp61Elems.length_elems]; rfl
  · intro η
    exact List.mem_map.mpr ⟨toK η, K.mem_elems m5 Fp61Elems.mem_elems _, rfl⟩

def batchError : Frac := ⟨319, p61 ^ 5, by decide⟩

private theorem fraction_bound (n : Nat) (h : n ≤ 319) :
    Frac.ofDiv n (p61 ^ 5) ≤ batchError := by
  rw [Frac.ofDiv, dite_eq_left (show 0 < p61 ^ 5 by decide), Frac.le_def]
  exact Nat.mul_le_mul_right (p61 ^ 5) h

theorem full_draw (data : List Bool) (rows : List (List Bool))
    (hr : ∀ r ∈ rows, r.length ≤ 32 * 456 * 64) (hk : rows.length = 320)
    (eqs : List Equation) (he : eqs.length = rows.length)
    (bad : eqs.map Prod.fst ≠ rows.map (fun r => gf2BitDot r data)) :
    Frac.ofDiv (points.filter fun η => decide (FormHolds η rows data (eqs.map rhs))).length
      points.length ≤ batchError := by
  rw [points_spec.2.1]
  exact fraction_bound _ (late_batch data rows hr hk eqs he bad points points_spec.1)

/-- Conditional on applicability of the round-by-round reduction. No grinding credit. -/
theorem qrom_headroom :
    Frac.twoNeg 297 < batchError ∧ batchError < Frac.twoNeg 296 ∧
    Frac.twoNeg 161 < qromEnvelopeAt 64 64 384 batchError ∧
    qromEnvelopeAt 64 64 384 batchError < Frac.twoNeg 160 ∧
    ((2^20 : Nat) : Frac) * qromEnvelopeAt 64 64 384 batchError < Frac.twoNeg 140 ∧
    ((2^32 : Nat) : Frac) * qromEnvelopeAt 64 64 384 batchError < Frac.twoNeg 128 := by
  decide +kernel

#assert_std_axioms exact_iff complete late_batch points_spec full_draw qrom_headroom

end Dsig.Crypto.CarryExact
