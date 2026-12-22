-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedGood
import Dsig.Piop.MemTwist
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.TwistSharedMem` — the one-address Twist's guarantee as consistent memory

The Twist statements are field-valued: a word is `Σ_u X^u b_u` over its 64 lane bits
(`wordOf`, `incOf`, with `X^u = laneVal lw u`), and the memory adds increments. `MemTwist` is
`BitVec 64`-valued with XOR increments. `phi` maps a `BitVec 64` to its field word; in
characteristic 2 it turns XOR into addition (`phi_xor`), and it is injective when the lane weights
are independent over `GF(2)` (the hypothesis `hinj`, true of the Rust weights `X^u` in `GF(2^64)`).

`ops` flattens the port trace: access `j n + l` is word `l` of cycle `j`, of key `A_j + l`, reads the
consumer's word, writes it XOR the increment. `good_reads`: on `0/1` lanes, `Good` tables make
those accesses `MemTwist.Reads`; `twist_shared_valid` composes it with `twist_shared_sound` and
`MemTwist.valid_of_reads`: if the accepting tuples with every claim true exceed the counted set,
the accesses are `MemCheck.Valid` from the initial memory to the final state on all `2^κ` words.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.Piop.MemTwist (TOp Reads)

namespace Shared

section Words

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

/-- A `BitVec 64` as its field word `Σ_u X^u b_u`. -/
def phi (lw : List R) (b : BitVec 64) : R := sumTo (fun u => mul (laneVal lw u) (bitVal (b.getLsbD u))) 64

/-- The `BitVec 64` with lanes `f u`. -/
def bvOf (f : Nat → Bool) : BitVec 64 := (BitVec.ofBoolListLE ((List.range 64).map f)).cast (by simp)

theorem getLsbD_bvOf (f : Nat → Bool) (u : Nat) (hu : u < 64) : (bvOf f).getLsbD u = f u := by
  unfold bvOf
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, hu]

theorem bitVal_xor (h2 : Char2 R) (p q : Bool) : (bitVal (p ^^ q) : R) = add (bitVal p) (bitVal q) := by
  cases p <;> cases q <;> simp [bitVal, add_zero, zero_add, h2]

theorem phi_xor (h2 : Char2 R) (lw : List R) (a b : BitVec 64) : phi lw (a ^^^ b) = add (phi lw a) (phi lw b) := by
  unfold phi
  rw [← sumTo_add]
  apply sumTo_congr
  intro u _
  rw [BitVec.getLsbD_xor, bitVal_xor h2, left_distrib]

theorem phi_inj (h2 : Char2 R) (lw : List R) (hinj : ∀ b : BitVec 64, phi lw b = zero → b = 0#64) (a b : BitVec 64)
    (h : phi lw a = phi lw b) : a = b := by
  have hz : a ^^^ b = 0#64 := hinj _ (by rw [phi_xor h2, h, add_self_char2 h2])
  have : a = a ^^^ (b ^^^ b) := by rw [BitVec.xor_self, BitVec.xor_zero]
  rw [this, ← BitVec.xor_assoc, hz, BitVec.zero_xor]

theorem bitVal_decide_one (x : R) (h : x = zero ∨ x = one) : bitVal (decide (x = one)) = x := by
  rcases h with rfl | rfl
  · by_cases h1 : (zero : R) = one
    · simp [bitVal, h1]
    · simp [bitVal, h1]
  · simp [bitVal]

/-- A word of `0/1` lanes is `phi` of its bits. -/
theorem lanes_phi (lw : List R) (hlw : lw.length = 6) (g : Nat → R) (h01 : ∀ u, u < 64 → g u = zero ∨ g u = one) :
    sumTo (fun u => mul (laneVal lw u) (g u)) (2 ^ lw.length) = phi lw (bvOf (fun u => decide (g u = one))) := by
  rw [hlw]
  unfold phi
  apply sumTo_congr
  intro u hu
  rw [getLsbD_bvOf _ u hu, bitVal_decide_one _ (h01 u hu)]

end Words

namespace SInst

variable {R : Type} [LawfulCommRing R] [DecidableEq R] (I : SInst R)

/-- The consumer's word `l` of cycle `j` as bits. -/
def rdBV (l j : Nat) : BitVec 64 := bvOf (fun u => decide (I.Rv (u + 2 ^ I.L * (l + I.n * j)) = one))
/-- Word `l`'s increment in cycle `j` as bits. -/
def incBV (l j : Nat) : BitVec 64 := bvOf (fun u => decide (I.row (I.W * l + u) j = one))

/-- Access `e = j n + l`. -/
def opAt (e : Nat) : TOp Nat 64 :=
  ⟨I.base (e / I.n) + e % I.n, I.rdBV (e % I.n) (e / I.n), I.rdBV (e % I.n) (e / I.n) ^^^ I.incBV (e % I.n) (e / I.n)⟩

/-- **The port trace as a vector of accesses**: cycle `j`, word `l` is access `j n + l`. -/
def ops : List (TOp Nat 64) := (List.range (2 ^ I.τ * I.n)).map I.opAt

theorem opAt_inc (e : Nat) : (I.opAt e).inc = I.incBV (e % I.n) (e / I.n) := by
  show I.rdBV _ _ ^^^ (I.rdBV _ _ ^^^ I.incBV _ _) = _
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The read lanes are bits. -/
abbrev RvBits : Prop := ∀ j, j < 2 ^ I.τ → ∀ l, l < I.n → ∀ u, u < 2 ^ I.L →
  I.Rv (u + 2 ^ I.L * (l + I.n * j)) = zero ∨ I.Rv (u + 2 ^ I.L * (l + I.n * j)) = one
/-- The increment lanes are bits. -/
abbrev IncBits : Prop := ∀ j, j < 2 ^ I.τ → ∀ l, l < I.n → ∀ u, u < I.W →
  I.row (I.W * l + u) j = zero ∨ I.row (I.W * l + u) j = one

theorem phi_rd (hlw : I.lw.length = 6) (hRv : I.RvBits) (j : Nat) (hj : j < 2 ^ I.τ) (l : Nat) (hl : l < I.n) :
    phi I.lw (I.rdBV l j) = I.rvW (l + I.n * j) := by
  unfold rvW wordOf rdBV
  have := lanes_phi I.lw hlw (fun u => I.Rv (u + 2 ^ I.lw.length * (l + I.n * j)))
    (fun u hu => hRv j hj l hl u (by unfold SInst.L; rw [hlw]; exact hu))
  show phi I.lw (bvOf fun u => decide (I.Rv (u + 2 ^ I.lw.length * (l + I.n * j)) = one)) = _
  rw [← this]

theorem phi_inc (hlw : I.lw.length = 6) (hinc : I.IncBits) (j : Nat) (hj : j < 2 ^ I.τ) (l : Nat) (hl : l < I.n) :
    phi I.lw (I.incBV l j) = I.incW l j := by
  unfold incW incOf incBV
  have := lanes_phi I.lw hlw (fun u => I.row (I.W * l + u) j) (fun u hu => hinc j hj l hl u (by unfold SInst.W SInst.L; rw [hlw]; exact hu))
  rw [← this]
  rfl

/-- The memory before each cycle is the increments' sum, from `Good`'s reads. -/
theorem memS_eq_good (hU : I.TU) (hR : ∀ j, j < 2 ^ I.τ → ∀ l, l < I.n → I.rvW (l + I.n * j) = I.memS j (I.base j + l)) :
    ∀ j, j ≤ 2 ^ I.τ → ∀ k, I.memS j k = I.valsF k j
  | 0, _, k => by unfold memS valsF; rw [show sumTo _ 0 = zero from rfl, add_zero]
  | j + 1, hj, k => by
    have hj' : j < 2 ^ I.τ := by omega
    have hsucc : I.valsF k (j + 1) = add (I.valsF k j)
        (sumTo (fun l => mul (bitVal (decide (k = I.base j + l))) (I.incW l j)) I.n) := by
      unfold valsF; rw [show ∀ g : Nat → R, sumTo g (j + 1) = add (sumTo g j) (g j) from fun _ => rfl, add_assoc]
    unfold memS
    rw [hsucc]
    by_cases hin : I.base j ≤ k ∧ k < I.base j + I.n
    · rw [if_pos hin]
      have hl : k - I.base j < I.n := by omega
      have hkb : k = I.base j + (k - I.base j) := by omega
      rw [hR j hj' _ hl, ← hkb, memS_eq_good hU hR j (Nat.le_of_lt hj') k,
        sumTo_single _ (k - I.base j) (fun l hl' => by simp [bitVal, show ¬ (k = I.base j + l) by omega,
          LawfulCommRing.zero_mul]) _ hl]
      simp [bitVal, ← hkb, one_mul]
    · rw [if_neg hin, memS_eq_good hU hR j (Nat.le_of_lt hj') k,
        sumTo_eq_zero _ (fun l hl => by simp [bitVal, show ¬ (k = I.base j + l) by omega, LawfulCommRing.zero_mul]),
        add_zero]

end SInst

section Reads

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

theorem reads_of_all (m0 : Nat → BitVec 64) : ∀ (rest pre : List (TOp Nat 64)),
    (∀ i (hi : i < rest.length), (rest[i]'hi).rd = Dsig.Piop.MemTwist.val m0 (pre ++ rest.take i) (rest[i]'hi).key) →
    Reads m0 pre rest
  | [], _, _ => trivial
  | o :: t, pre, h => by
    have h0 := h 0 (by simp)
    rw [List.take_zero, List.append_nil] at h0
    refine ⟨h0, ?_⟩
    apply reads_of_all m0 t (pre ++ [o])
    intro i hi
    have := h (i + 1) (by simp; omega)
    rw [List.take_succ_cons] at this
    simpa [List.append_assoc] using this

theorem phi_val (h2 : Char2 R) (lw : List R) (m0 : Nat → BitVec 64) (op : Nat → TOp Nat 64) (k : Nat) : ∀ i,
    phi lw (Dsig.Piop.MemTwist.val m0 ((List.range i).map op) k)
      = add (phi lw (m0 k)) (sumTo (fun e => if (op e).key = k then phi lw (op e).inc else zero) i)
  | 0 => by simp [Dsig.Piop.MemTwist.val]; exact (add_zero _).symm
  | i + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, Dsig.Piop.MemTwist.val_snoc]
    show _ = add _ (add (sumTo _ i) _)
    show _ = add _ (add _ (if (op i).key = k then phi lw (op i).inc else zero))
    by_cases hk : (op i).key = k
    · rw [if_pos hk, if_pos hk, phi_xor h2, phi_val h2 lw m0 op k i, add_assoc]
    · rw [if_neg hk, if_neg hk, phi_val h2 lw m0 op k i, add_zero]

end Reads

namespace SInst

variable {R : Type} [LawfulCommRing R] [DecidableEq R] (I : SInst R)

theorem opAt_key (e : Nat) : (I.opAt e).key = I.base (e / I.n) + e % I.n := rfl

/-- **Good tables are Twist's reads.** On `0/1` lanes with independent lane weights and the
initial words `phi (m0 k)`, every access of `ops` reads its key's virtual state. -/
theorem good_reads (h2 : Char2 R) (hlw : I.lw.length = 6) (m0 : Nat → BitVec 64)
    (hinit : ∀ k, I.init k = phi I.lw (m0 k)) (hRv : I.RvBits) (hinc : I.IncBits)
    (hinj : ∀ b : BitVec 64, phi I.lw b = zero → b = 0#64) (hG : I.Good) :
    Reads m0 [] I.ops := by
  obtain ⟨hU, _, hfit, hR⟩ := hG
  have hnpos : 0 < I.n := Nat.two_pow_pos _
  apply reads_of_all m0 I.ops []
  intro i hi
  have hil : i < 2 ^ I.τ * I.n := by unfold ops at hi; simpa using hi
  have hget : I.ops[i]'hi = I.opAt i := by simp only [SInst.ops, List.getElem_map, List.getElem_range]
  have htake : [] ++ I.ops.take i = (List.range i).map I.opAt := by
    unfold ops; rw [List.nil_append, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  rw [hget, htake]
  apply phi_inj h2 I.lw hinj
  have hj : i / I.n < 2 ^ I.τ := (Nat.div_lt_iff_lt_mul hnpos).2 hil
  have hl : i % I.n < I.n := Nat.mod_lt _ hnpos
  rw [phi_val h2 I.lw m0 I.opAt _ i, show (I.opAt i).rd = I.rdBV (i % I.n) (i / I.n) from rfl,
    phi_rd I hlw hRv _ hj _ hl, hR _ hj _ hl, I.memS_eq_good hU hR _ (Nat.le_of_lt hj), opAt_key, ← hinit]
  unfold valsF
  congr 1
  -- The earlier accesses: the earlier cycles' words, and the earlier words of this cycle (other keys).
  have hiq : i = I.n * (i / I.n) + i % I.n := (Nat.div_add_mod i I.n).symm
  generalize hq : i / I.n = q at hj hiq ⊢
  generalize hr : i % I.n = r at hl hiq ⊢
  subst hiq
  rw [sumTo_split, sumTo_eq_zero r (fun l hl' => by
    rw [opAt_key, Nat.mul_add_div hnpos, Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), if_neg (by omega)]), add_zero]
  have hpair := sumTo_pair (fun l j' =>
    if I.base j' + l = I.base q + r then phi I.lw (I.opAt (l + I.n * j')).inc else zero) I.n hnpos q
  have hcongr : sumTo (fun e => if (I.opAt e).key = I.base q + r then phi I.lw (I.opAt e).inc else zero) (I.n * q)
      = sumTo (fun e => (fun l j' => if I.base j' + l = I.base q + r then phi I.lw (I.opAt (l + I.n * j')).inc else zero)
          (e % I.n) (e / I.n)) (I.n * q) := by
    apply sumTo_congr
    intro e _
    show _ = (if I.base (e / I.n) + e % I.n = I.base q + r then phi I.lw (I.opAt (e % I.n + I.n * (e / I.n))).inc else zero)
    rw [opAt_key, Nat.mod_add_div]
  rw [hcongr, hpair]
  apply sumTo_congr
  intro j' hj'
  apply sumTo_congr
  intro l hl'
  have hj'' : j' < 2 ^ I.τ := by omega
  rw [opAt_inc, Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt hl', Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hl', phi_inc I hlw hinc _ hj'' _ hl']
  by_cases hk : I.base j' + l = I.base q + r
  · rw [if_pos hk]; simp [bitVal, hk.symm, one_mul]
  · rw [if_neg hk]; simp [bitVal, Ne.symm hk, LawfulCommRing.zero_mul]

end SInst

open V in
/-- **Accepted shared Twist proofs read the memory.** If the accepting challenge tuples on which
every claim holds exceed `sharedErrorNumerator · |S|^(n - 1)`, then, on `0/1` lanes with independent
lane weights and the initial words `phi (m0 k)`, every access of the port trace reads its key's
state after the accesses before it (`MemTwist.Reads`), at a key below `2^κ`; and the tables are
`Good`: every digit's vector is one-hot, and the consumer's address bits (with `links`) are the bits
of the keys' base. -/
theorem twist_shared_reads {R : Type} [LawfulField R] [DecidableEq R] (I : SInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver R)
    (hlw : I.lw.length = 6) (m0 : Nat → BitVec 64) (hinit : ∀ k, I.init k = phi I.lw (m0 k))
    (hRv : I.RvBits) (hinc : I.IncBits) (hinj : ∀ b : BitVec 64, phi I.lw b = zero → b = 0#64)
    (hcount : sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.a7
      < ((tuples S I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length) :
    Reads m0 [] I.ops ∧ (∀ o ∈ I.ops, o.key < 2 ^ I.κ) ∧ I.Good := by
  by_cases hG : I.Good
  · refine ⟨I.good_reads h2 hlw m0 hinit hRv hinc hinj hG, fun o ho => ?_, hG⟩
    obtain ⟨_, _, hfit, _⟩ := hG
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
    have hnpos : 0 < I.n := Nat.two_pow_pos _
    have hel : e < 2 ^ I.τ * I.n := List.mem_range.mp he
    have hj : e / I.n < 2 ^ I.τ := (Nat.div_lt_iff_lt_mul hnpos).2 hel
    have := hfit _ hj
    have := Nat.mod_lt e hnpos
    rw [SInst.opAt_key]; omega
  · exact absurd (twist_shared_sound I h2 S hS node h0 h1 hnd hd hw hn hrv hb P hG) (Nat.not_le.mpr hcount)

open V in
/-- **Accepted shared Twist proofs are consistent memory.** Under the hypotheses of
`twist_shared_reads`, the port trace's accesses (access `j n + l` at time `t0 + j n + l + 1`) are
`MemCheck.Valid` from `m0` to the final state on every word `k < 2^κ`. -/
theorem twist_shared_valid {R : Type} [LawfulField R] [DecidableEq R] (I : SInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver R)
    (hlw : I.lw.length = 6) (m0 : Nat → BitVec 64) (hinit : ∀ k, I.init k = phi I.lw (m0 k))
    (hRv : I.RvBits) (hinc : I.IncBits) (hinj : ∀ b : BitVec 64, phi I.lw b = zero → b = 0#64) (t0 : Nat)
    (hcount : sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.a7
      < ((tuples S I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length) :
    MemCheck.Valid (MemTwist.entries (List.range (2 ^ I.κ)) m0) (MemTwist.accs t0 I.ops)
      (MemTwist.entries (List.range (2 ^ I.κ)) (MemTwist.val m0 I.ops)) :=
  have h := twist_shared_reads I h2 S hS node h0 h1 hnd hd hw hn hrv hb P hlw m0 hinit hRv hinc hinj hcount
  MemTwist.valid_of_reads m0 I.ops _ t0 h.1 fun o ho => List.mem_range.mpr (h.2.1 o ho)

#assert_std_axioms SInst.good_reads twist_shared_reads twist_shared_valid

end Shared

end Dsig.Piop.Twist
