-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedGood
import Dsig.BinField.ChallengeField
import Dsig.Piop.TwistEndToEndBinExt

/-!
# `Dsig.Piop.TwistSharedField` — the one-address Twist at the challenge fields, and an honest instance

`twist_shared_sound_field`: `twist_shared_sound` at a challenge field `F` (`GF(2^320)` or
`GF(2^192)`), challenges drawn from all `2^bits` elements, characteristic 2 discharged. The Rust
node map is `domain_node(i) = from_gf64(GF2_64(i))`, the word `i` as the constant coefficient:
`binNode` at `bin320` (`Dsig.Piop.TwistEndToEndBinExt`) and `k192Node` at `bin192`;
`twist_shared_sound_bin320` and `twist_shared_sound_bin192` are the two instances.

`honest_good`: a small honest instance (one 2-bit digit, two cycles, two-word ports, one lane a
word) satisfies every instance hypothesis of the theorem and is `Good`, by `decide`; its
falsifier, the same trace with a stale read, is not `Good`.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing
open Dsig.BinField

namespace Shared

open V in
/-- **The one-address Twist at a challenge field.** -/
theorem twist_shared_sound_field (F : ChallengeField) (I : SInst F.E) (node : Nat → F.E) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver F.E) (hbad : ¬ I.Good) :
    ((tuples F.elems I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * 2 ^ F.bits
      ≤ sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * (2 ^ F.bits) ^ I.a7 := by
  have h := twist_shared_sound I F.char2 F.elems F.nodup_elems node h0 h1 hnd hd hw hn hrv hb P hbad
  rwa [F.length_elems] at h

/-- `domain_node(i)` at `GF(2^192)`: the word `i` as the constant coefficient. -/
def k192Node (i : Nat) : K192 := K192.ofWords i 0 0

theorem k192Node_zero : k192Node 0 = zero := by decide +kernel

theorem k192Node_one : k192Node 1 = one := by decide +kernel

theorem k192Node_inj {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : k192Node i = k192Node j) : i = j := by
  have h1 := congrArg (fun a : K192 => (a.1.headD zero).val) h
  simp only [k192Node, K192.ofWords, K192.mk3, List.headD_cons, GF2_64.ofNat] at h1
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1

theorem k192Node_distinct (n : Nat) (hn : n ≤ 2 ^ 64) : NodesDistinct k192Node n :=
  fun i j hi hj e => k192Node_inj (by omega) (by omega) e

open V in
/-- **The one-address Twist over `GF(2^320)`** with the Rust node map. -/
theorem twist_shared_sound_bin320 (I : SInst bin320.E) (hdeg : I.redDeg + 1 ≤ 2 ^ 64) (hd : 0 < I.d)
    (hw : ∀ i, i < I.d → 0 < I.wd i) (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (P : SProver bin320.E) (hbad : ¬ I.Good) :
    ((tuples bin320.elems I.a7).filter (fun t => decide (Accepts I P binNode t ∧ ClaimsHold I P t))).length * 2 ^ 320
      ≤ sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * (2 ^ 320) ^ I.a7 :=
  twist_shared_sound_field bin320 I binNode binNode_zero binNode_one (binNode_distinct _ hdeg) hd hw hn hrv hb P hbad

/-- `GF(2^192)` as the challenge field `bin192` makes it a field. -/
def k192Field : LawfulField K192 := ChallengeField.instLawfulField bin192

attribute [local instance] k192Field

open V in
/-- **The one-address Twist over `GF(2^192)`** (Everyday80) with the Rust node map. -/
theorem twist_shared_sound_bin192 (I : SInst bin192.E) (hdeg : I.redDeg + 1 ≤ 2 ^ 64) (hd : 0 < I.d)
    (hw : ∀ i, i < I.d → 0 < I.wd i) (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (P : SProver bin192.E) (hbad : ¬ I.Good) :
    ((tuples bin192.elems I.a7).filter (fun t => decide (Accepts I P k192Node t ∧ ClaimsHold I P t))).length * 2 ^ 192
      ≤ sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * (2 ^ 192) ^ I.a7 :=
  twist_shared_sound_field bin192 I k192Node k192Node_zero k192Node_one (k192Node_distinct _ hdeg) hd hw hn hrv hb P hbad

/-! ## An honest instance -/

section Honest

attribute [local instance] boolRing

/-- Four words, two cycles, ports of two words, one 2-bit digit, one lane a word (`GF(2)`
values). Cycle 0 reads words 1 and 2 (both 0) and adds 1 to word 1; cycle 1 reads words 0 and 1
(0 and 1) and adds 1 to word 1. Row of cycle `j`: the two increments, then the digit's stored
indicators of 1, 2, 3 (`e_0` implicit). -/
def honest : SInst Bool where
  cs := [2]
  τ := 1
  ν := 1
  rv := 3
  init := fun _ => false
  lw := []
  Rw := fun e => match e with
    | 0 => true | 2 => true    -- cycle 0: inc (1, 0), base 1
    | 9 => true                 -- cycle 1: inc (0, 1), base 0
    | _ => false
  Rv := fun e => decide (e = 3)
  RaBit := fun b j => decide (b = 0 ∧ j = 0)

theorem honest_hyps : 0 < honest.d ∧ (∀ i, i < honest.d → 0 < honest.wd i) ∧ honest.n ≤ 2 ^ honest.wd 0
    ∧ honest.rowUsed ≤ 2 ^ honest.rv ∧ honest.Bits ∧ Char2 Bool := by decide

theorem honest_good : honest.Good := by decide

/-- The same trace with a stale read: cycle 1 reads 0 from word 1 after cycle 0 wrote 1. -/
def stale : SInst Bool := { honest with Rv := fun _ => false }

theorem stale_not_good : ¬ stale.Good := by decide

end Honest

#assert_std_axioms twist_shared_sound_tables twist_shared_sound twist_shared_sound_field twist_shared_sound_bin320
  twist_shared_sound_bin192 mirror_zero_count weights_zero_count mle_chainEntry rustFold_eq honest_hyps honest_good
  stale_not_good

end Shared

end Dsig.Piop.Twist
