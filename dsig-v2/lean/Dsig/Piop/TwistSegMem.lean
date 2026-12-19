-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSegSound
import Dsig.Piop.TwistSharedField

/-!
# `Dsig.Piop.TwistSegMem` — what an accepted segment proves

`twist_seg_sound`: on `SInst.Good` and the final snapshot holding the memory after the last cycle
(`GInst.FGood`, `memS` at `2^τ`), the segment verifier's accepting tuples with true claims are
counted by `segErrorNumerator`; `twist_seg_sound_field` / `_bin320` / `_bin192` at the challenge
fields with the Rust node maps.

`twist_seg_valid`: above that count, the segment's accesses are `MemCheck.Valid` from `m0` and the
final snapshot's data word `k` is `phi (val m0 ops k)`, the virtual memory after every access. A
segment whose initial snapshot is the previous segment's final one (the same committed table, so
the same `m0` words) therefore continues it.

`honest_seg_good`: the honest instance of `Dsig.Piop.TwistSharedField` as a segment between
committed snapshots is good, by `decide`; `stale_fin_not_good`: with a final snapshot that kept a
word the trace changed, it is not.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.BinField

namespace Shared

namespace GInst

variable {R : Type} [LawfulCommRing R] (I : GInst R)

variable [DecidableEq R]

/-- **The final snapshot holds the memory after the last cycle.** -/
abbrev FGood : Prop := ∀ k, k < 2 ^ I.κ → I.dataW I.Mf k = I.memS (2 ^ I.τ) k

/-- The memory after the last cycle is the virtual memory after every access. -/
theorem valsF_final (h2 : Char2 R) (hlw : I.lw.length = 6) (m0 : Nat → BitVec 64)
    (hinit : ∀ k, I.init k = phi I.lw (m0 k)) (hinc : I.IncBits) (k : Nat) :
    I.valsF k (2 ^ I.τ) = phi I.lw (Dsig.Piop.MemTwist.val m0 I.ops k) := by
  have hnpos : 0 < I.n := Nat.two_pow_pos _
  unfold SInst.ops
  rw [phi_val h2 I.lw m0 I.opAt k, ← hinit]
  unfold SInst.valsF
  congr 1
  have hcongr : sumTo (fun e => if (I.opAt e).key = k then phi I.lw (I.opAt e).inc else zero) (2 ^ I.τ * I.n)
      = sumTo (fun e => (fun l j' => if I.base j' + l = k then phi I.lw (I.opAt (l + I.n * j')).inc else zero)
          (e % I.n) (e / I.n)) (I.n * 2 ^ I.τ) := by
    rw [Nat.mul_comm]
    apply sumTo_congr
    intro e _
    show _ = (if I.base (e / I.n) + e % I.n = k then phi I.lw (I.opAt (e % I.n + I.n * (e / I.n))).inc else zero)
    rw [SInst.opAt_key, Nat.mod_add_div]
  rw [hcongr, sumTo_pair (fun l j' => if I.base j' + l = k then phi I.lw (I.opAt (l + I.n * j')).inc else zero) I.n hnpos]
  symm
  apply sumTo_congr
  intro j hj
  apply sumTo_congr
  intro l hl
  rw [SInst.opAt_inc, Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt hl, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hl, SInst.phi_inc I.toSInst hlw hinc _ hj _ hl]
  by_cases hk : I.base j + l = k
  · simp [hk, bitVal, one_mul]
  · simp [hk, bitVal, Ne.symm hk, LawfulCommRing.zero_mul]

end GInst

section Sound

open G

/-- **Soundness of a segment of the one-address Twist.** As `twist_shared_sound`, for an instance
whose committed initial snapshot (when there is one) holds `init`: if the tables are not `Good` or
the final snapshot does not hold the memory after the last cycle, the accepting tuples on which
every claim holds number at most `segErrorNumerator κ τ ν d rv L · |S|^(n - 1)`. -/
theorem twist_seg_sound {R : Type} [LawfulField R] [DecidableEq R] (I : GInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (P : GProver R) (hbad : ¬ (I.Good ∧ I.FGood)) :
    ((tuples S I.c7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length
      ≤ segErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.c7 := by
  refine twist_seg_sound_tables I h2 S hS node h0 h1 hnd hd hw hn hrv hb hI P (fun ⟨hT, hF⟩ => hbad ?_)
  have hne : (one : R) ≠ zero := Ne.symm LawfulIntegralDomain.zero_ne_one
  have hG := I.good_of_tables hne hd hn hT
  refine ⟨hG, fun k hk => ?_⟩
  obtain ⟨hU, _, hfit, _⟩ := hG
  rw [hF k hk, I.Vals_eq hne hd hU hn hfit k hk _ (Nat.le_refl _),
    I.memS_eq hne hd hU hn hfit hT.2.2.2 _ (Nat.le_refl _) k hk]

/-- **Accepted segments are consistent memory, and their final snapshot is the memory after
them.** Above `segErrorNumerator · |S|^(n - 1)` accepting tuples with true claims, on `0/1` lanes
with independent lane weights and initial words `phi (m0 k)`: the accesses are `MemCheck.Valid`
from `m0`, and the final snapshot's data word `k` is `phi` of the virtual memory after every
access, for every word `k < 2^κ`. -/
theorem twist_seg_valid {R : Type} [LawfulField R] [DecidableEq R] (I : GInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (P : GProver R)
    (hlw : I.lw.length = 6) (m0 : Nat → BitVec 64) (hinit : ∀ k, I.init k = phi I.lw (m0 k))
    (hRv : I.RvBits) (hinc : I.IncBits) (hinj : ∀ b : BitVec 64, phi I.lw b = zero → b = 0#64) (t0 : Nat)
    (hcount : segErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.c7
      < ((tuples S I.c7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length) :
    MemCheck.Valid (MemTwist.entries (List.range (2 ^ I.κ)) m0) (MemTwist.accs t0 I.ops)
        (MemTwist.entries (List.range (2 ^ I.κ)) (MemTwist.val m0 I.ops))
      ∧ ∀ k, k < 2 ^ I.κ → I.dataW I.Mf k = phi I.lw (MemTwist.val m0 I.ops k) := by
  by_cases hG : I.Good ∧ I.FGood
  · obtain ⟨hGood, hF⟩ := hG
    refine ⟨?_, fun k hk => ?_⟩
    · refine MemTwist.valid_of_reads m0 I.ops _ t0 (I.good_reads h2 hlw m0 hinit hRv hinc hinj hGood) (fun o ho => ?_)
      obtain ⟨_, _, hfit, _⟩ := hGood
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      have hnpos : 0 < I.n := Nat.two_pow_pos _
      have hel : e < 2 ^ I.τ * I.n := List.mem_range.mp he
      have hj : e / I.n < 2 ^ I.τ := (Nat.div_lt_iff_lt_mul hnpos).2 hel
      have := hfit _ hj
      have := Nat.mod_lt e hnpos
      exact List.mem_range.mpr (by rw [SInst.opAt_key]; omega)
    · obtain ⟨hU, _, _, hR⟩ := hGood
      rw [hF k hk, I.memS_eq_good hU hR _ (Nat.le_refl _) k, I.valsF_final h2 hlw m0 hinit hinc k]
  · exact absurd (twist_seg_sound I h2 S hS node h0 h1 hnd hd hw hn hrv hb hI P hG) (Nat.not_le.mpr hcount)

/-- **A segment at a challenge field.** -/
theorem twist_seg_sound_field (F : ChallengeField) (I : GInst F.E) (node : Nat → F.E) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (P : GProver F.E) (hbad : ¬ (I.Good ∧ I.FGood)) :
    ((tuples F.elems I.c7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * 2 ^ F.bits
      ≤ segErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * (2 ^ F.bits) ^ I.c7 := by
  have h := twist_seg_sound I F.char2 F.elems F.nodup_elems node h0 h1 hnd hd hw hn hrv hb hI P hbad
  rwa [F.length_elems] at h

/-- **A segment over `GF(2^320)`** with the Rust node map. -/
theorem twist_seg_sound_bin320 (I : GInst bin320.E) (hdeg : I.redDeg + 1 ≤ 2 ^ 64) (hd : 0 < I.d)
    (hw : ∀ i, i < I.d → 0 < I.wd i) (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (P : GProver bin320.E) (hbad : ¬ (I.Good ∧ I.FGood)) :
    ((tuples bin320.elems I.c7).filter (fun t => decide (Accepts I P binNode t ∧ ClaimsHold I P t))).length * 2 ^ 320
      ≤ segErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * (2 ^ 320) ^ I.c7 :=
  twist_seg_sound_field bin320 I binNode binNode_zero binNode_one (binNode_distinct _ hdeg) hd hw hn hrv hb hI P hbad

attribute [local instance] k192Field

/-- **A segment over `GF(2^192)`** (Everyday80) with the Rust node map. -/
theorem twist_seg_sound_bin192 (I : GInst bin192.E) (hdeg : I.redDeg + 1 ≤ 2 ^ 64) (hd : 0 < I.d)
    (hw : ∀ i, i < I.d → 0 < I.wd i) (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (P : GProver bin192.E) (hbad : ¬ (I.Good ∧ I.FGood)) :
    ((tuples bin192.elems I.c7).filter (fun t => decide (Accepts I P k192Node t ∧ ClaimsHold I P t))).length * 2 ^ 192
      ≤ segErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * (2 ^ 192) ^ I.c7 :=
  twist_seg_sound_field bin192 I k192Node k192Node_zero k192Node_one (k192Node_distinct _ hdeg) hd hw hn hrv hb hI P hbad

end Sound

/-! ## An honest segment -/

section Honest

attribute [local instance] boolRing

/-- `honest` between committed snapshots: the initial memory is zero, and after the two cycles
(word 1 gets 1, then 1 again) it is zero again. Snapshot word `k` at `k`, its blinding word at
`4 + k`. -/
def honestSeg : GInst Bool :=
  { honest with ic := true, Mi := fun e => decide (e = 5), Mf := fun e => decide (e = 6) }

theorem honestSeg_hI : honestSeg.ic = true → ∀ k, k < 2 ^ honestSeg.κ → honestSeg.init k = honestSeg.dataW honestSeg.Mi k := by
  decide

theorem honest_seg_good : honestSeg.Good ∧ honestSeg.FGood := by decide

/-- A final snapshot that kept word 1 at `1`: not the memory after the segment. -/
def staleFin : GInst Bool := { honestSeg with Mf := fun e => decide (e = 1) }

theorem stale_fin_not_good : ¬ (staleFin.Good ∧ staleFin.FGood) := by decide

end Honest

#assert_std_axioms twist_seg_sound_tables twist_seg_sound twist_seg_valid twist_seg_sound_field
  twist_seg_sound_bin320 twist_seg_sound_bin192 honest_seg_good stale_fin_not_good

end Shared

end Dsig.Piop.Twist
