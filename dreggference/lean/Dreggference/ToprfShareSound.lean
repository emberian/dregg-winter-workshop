-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ToprfShareCircuit

/-!
# `Dreggference.ToprfShareSound`: what a satisfying witness of the share circuit holds

`circuit_sound_s`: a witness of `Dreggference.ToprfShare.shareCircuit d e` holds a salt, key codes
below 256, remainder codes (below 256 for the key errors, at most `2^31` for the noise) and carries
below `2^19`, whose commitment (`shareCommitN`: `TurboSHAKE256` of the tag, the salt and the packed
codes and carries) is the public `C`, and for which
`Σ_i λ_i (XC_i + 2^64 TC_i) + Σ_j μ_j KC_j ≡ ρ (mod 2^192)` over the public `λ`, `μ`, `ρ`.
`toprfShareCircuit_sound` is the instance that is emitted (`d = 3072`, `e = 256`).

The lemmas are the request circuit's, imported: the carry-save chain (`chain_sound`), the
multiplication rows, the byte row, the bank, the sponge (`sponge`, `sponge_succ`) and the final
addition (`fin_sound 0`, moved to this circuit's words by `SlabCall.renRow_sat`). New here: the
range of a carry (`tcRow_sound`) and of a noise code (`ncRow_sound`), the two templates of the sum
(`row_sound`, `key_sound`), the packing of the message (`msgLin_eval`) and the sponge as a uniform
block (`sponge_step`, `sponge_sound_s`).

Nothing is assumed of the hash or of the proof system here: the statement is about the rows.
-/

namespace Dreggference.ToprfShare

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabHashBank Dsig.Compiler.SlabGf64
open Dsig.Compiler.SlabCall
open Dreggference.ToprfRequest (lamAt muAt lamOf muOfN rhoOf valAt CsaStep chainRows chainSum chainLast
  chainIn chainOut chain_sound mulRow mulRow_sound tbRow tbRow_sound bit_zero bit_sr63 view_of_map sponge
  sponge_succ keccakP12_congr finRows fin_sound win lcBase toNat_lt_of_bits op_bit mul_expand
  foldl_range_congr)

set_option autoImplicit false

theorem mul_expand3 (m0 m1 m2 a : Nat) :
    (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2) * a = m0 * a + 2 ^ 64 * (m1 * a) + 2 ^ 128 * (m2 * a) := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]

theorem tcRow_sound {v : Nat → BitVec 64} {t : Nat} (h : (tcRow t).Sat v) : (v t).toNat < 2 ^ 19 := by
  rw [tcRow, eqLin_sat_iff, eval_shift, eval_zero] at h
  have hu8 : (UInt8.ofNat 19).toNat = 19 := u8_toNat_ofNat 19 (by omega)
  rw [eval_srl _ _ (by omega), hu8] at h
  have h0 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] at h0
  have := (v t).isLt
  omega

theorem lo31_src : ∀ i, i < 64 → lo31.src i = if i < 31 then some i else none := by decide +kernel
theorem hi32_src : ∀ i, i < 64 → hi32.src i = if 32 ≤ i then some i else none := by decide +kernel

theorem lo31_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (lo31.eval x).getLsbD i = (decide (i < 31) && x.getLsbD i) := by
  rw [op_bit lo31 x i hi _ (lo31_src i hi)]
  by_cases e : i < 31
  · rw [ite_eq_left e, decide_eq_true e]; rfl
  · rw [ite_eq_right e, decide_eq_false e]; rfl

theorem hi32_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (hi32.eval x).getLsbD i = (decide (32 ≤ i) && x.getLsbD i) := by
  rw [op_bit hi32 x i hi _ (hi32_src i hi)]
  by_cases e : 32 ≤ i
  · rw [ite_eq_left e, decide_eq_true e]; rfl
  · rw [ite_eq_right e, decide_eq_false e]; rfl

theorem top31_bit : ∀ i, i < 64 → (0x80000000#64).getLsbD i = decide (i = 31) := by decide +kernel

theorem ncRow_sound {v : Nat → BitVec 64} {x : Nat} (h : (ncRow x).Sat v) : (v x).toNat ≤ 2 ^ 31 := by
  have h' : ((spreadOp 31).eval (v x) &&& lo31.eval (v x)) ^^^ hi32.eval (v x) = 0#64 := by
    simpa only [ncRow, SlabAndRow.Sat, eval_shift] using h
  generalize v x = y at h' ⊢
  have hb : ∀ i, i < 64 →
      ((y.getLsbD 31 && (decide (i < 31) && y.getLsbD i)) ^^ (decide (32 ≤ i) && y.getLsbD i)) = false := by
    intro i hi
    have t := congrArg (fun z => z.getLsbD i) h'
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at t
    rw [spreadOp_bit 31 (by decide) y i hi, lo31_bit y i hi, hi32_bit y i hi] at t
    exact t
  have bhi : ∀ i, 32 ≤ i → i < 64 → y.getLsbD i = false := by
    intro i h32 hi
    have t := hb i hi
    rw [decide_eq_false (show ¬ i < 31 by omega), decide_eq_true h32] at t
    revert t
    cases y.getLsbD i <;> cases y.getLsbD 31 <;> decide
  by_cases h31 : y.getLsbD 31 = true
  · have blo : ∀ i, i < 31 → y.getLsbD i = false := by
      intro i hi
      have t := hb i (by omega)
      rw [h31, decide_eq_true hi, decide_eq_false (show ¬ 32 ≤ i by omega)] at t
      revert t
      cases y.getLsbD i <;> decide
    have ey : y = 0x80000000#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [top31_bit i hi]
      by_cases e31 : i = 31
      · subst e31
        exact h31.trans rfl
      · rw [decide_eq_false e31]
        by_cases hlt : i < 31
        · exact blo i hlt
        · exact bhi i (by omega) hi
    rw [ey]
    decide +kernel
  · have h31' : y.getLsbD 31 = false := Bool.of_not_eq_true h31
    have hlt := toNat_lt_of_bits y 31 (fun i h31i hi => by
      by_cases e31 : i = 31
      · rw [e31]; exact h31'
      · exact bhi i (by omega) hi)
    omega

/-- **One row.** With the four products of the row given, the template's rows check the carry word
and move the carry-save state by `λ (x + 2^64 t)`, modulo `2^192`. -/
theorem row_sound {v : Nat → BitVec 64} (hrows : ∀ r ∈ rowRows, r.Sat v) {l0 l1 x : Nat}
    (m1 : l0 * x = (v 7).toNat + 2 ^ 64 * (v 8).toNat)
    (m2 : l1 * x = (v 9).toNat + 2 ^ 64 * (v 10).toNat)
    (m3 : l0 * (v 0).toNat = (v 11).toNat + 2 ^ 64 * (v 12).toNat)
    (m4 : l1 * (v 0).toNat = (v 13).toNat + 2 ^ 64 * (v 14).toNat) :
    (v 0).toNat < 2 ^ 19 ∧
    valAt v 19 20 21 22 23 24 % 2 ^ 192 =
      (valAt v 1 2 3 4 5 6 + (l0 + 2 ^ 64 * l1) * (x + 2 ^ 64 * (v 0).toNat)) % 2 ^ 192 := by
  have hA : (tcRow 0).Sat v := hrows (tcRow 0) (List.mem_append_left _ (List.mem_singleton.2 rfl))
  have hC0 : ∀ r ∈ chainRows (SlabLin.word 4) 1 rLimb0, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_left _ hr))
  have hC1 : ∀ r ∈ chainRows (SlabLin.word 5) 2 rLimb1, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
  have hC2 : ∀ r ∈ chainRows (SlabLin.word 6) 3 rLimb2, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hr))))
  have hS : ∀ r ∈ [SlabAndRow.eqLin (SlabLin.word 22) (chainSum (SlabLin.word 4) 1 rLimb0),
      SlabAndRow.eqLin (SlabLin.word 23) (chainSum (SlabLin.word 5) 2 rLimb1),
      SlabAndRow.eqLin (SlabLin.word 24) (chainSum (SlabLin.word 6) 3 rLimb2)], r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hr))))
  have u0 : ∀ st ∈ rLimb0, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [rLimb0, List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact bit_zero v
  have u1 : ∀ st ∈ rLimb1, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [rLimb1, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · exact bit_sr63 v 1
    · exact bit_zero v
    · exact bit_zero v
  have u2 : ∀ st ∈ rLimb2, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [rLimb2, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · exact bit_sr63 v 2
    · exact bit_sr63 v 15
    · exact bit_sr63 v 16
  have e0 := chain_sound v rLimb0 (SlabLin.word 4) 1 hC0 u0
  have e1 := chain_sound v rLimb1 (SlabLin.word 5) 2 hC1 u1
  have e2 := chain_sound v rLimb2 (SlabLin.word 6) 3 hC2 u2
  have s22 : v 22 = (chainSum (SlabLin.word 4) 1 rLimb0).eval v := by
    have := (eqLin_sat_iff v _ _).1 (hS _ List.mem_cons_self)
    rwa [eval_word] at this
  have s23 : v 23 = (chainSum (SlabLin.word 5) 2 rLimb1).eval v := by
    have := (eqLin_sat_iff v _ _).1 (hS _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [eval_word] at this
  have s24 : v 24 = (chainSum (SlabLin.word 6) 3 rLimb2).eval v := by
    have := (eqLin_sat_iff v _ _).1
      (hS _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rwa [eval_word] at this
  rw [← s22] at e0
  rw [← s23] at e1
  rw [← s24] at e2
  simp only [rLimb0, chainIn, chainOut, chainLast, eval_word, eval_zero, BitVec.toNat_zero] at e0
  simp only [rLimb1, chainIn, chainOut, chainLast, eval_word, eval_zero, eval_sr63,
    BitVec.toNat_zero] at e1
  simp only [rLimb2, chainIn, chainOut, chainLast, eval_word, eval_sr63] at e2
  have hP := mul_expand (2 ^ 64) l0 l1 x (v 0).toNat
  rw [m1, m2, m3, m4] at hP
  refine ⟨tcRow_sound hA, ?_⟩
  have key : valAt v 19 20 21 22 23 24 + 2 ^ 192 * ((v 3 >>> 63).toNat + (v 17 >>> 63).toNat +
      (v 18 >>> 63).toNat + (v 14).toNat) =
      valAt v 1 2 3 4 5 6 + (l0 + 2 ^ 64 * l1) * (x + 2 ^ 64 * (v 0).toNat) := by
    unfold valAt
    omega
  rw [← key, Nat.add_mul_mod_self_left]

/-- **One key coordinate.** With the three products given, the template's rows check the code and
move the carry-save state by `μ a`, modulo `2^192`. -/
theorem key_sound {v : Nat → BitVec 64} (hrows : ∀ r ∈ keyRows, r.Sat v) {m0 m1 m2 : Nat}
    (p0 : m0 * (v 0).toNat = (v 7).toNat + 2 ^ 64 * (v 8).toNat)
    (p1 : m1 * (v 0).toNat = (v 9).toNat + 2 ^ 64 * (v 10).toNat)
    (p2 : m2 * (v 0).toNat = (v 11).toNat + 2 ^ 64 * (v 12).toNat) :
    (v 0).toNat < 256 ∧
    valAt v 15 16 17 18 19 20 % 2 ^ 192 =
      (valAt v 1 2 3 4 5 6 + (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2) * (v 0).toNat) % 2 ^ 192 := by
  have hA : (tbRow 0).Sat v := hrows (tbRow 0) (List.mem_append_left _ (List.mem_singleton.2 rfl))
  have hC0 : ∀ r ∈ chainRows (SlabLin.word 4) 1 kLimb0, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_left _ hr))
  have hC1 : ∀ r ∈ chainRows (SlabLin.word 5) 2 kLimb1, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
  have hC2 : ∀ r ∈ chainRows (SlabLin.word 6) 3 kLimb2, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hr))))
  have hS : ∀ r ∈ [SlabAndRow.eqLin (SlabLin.word 18) (chainSum (SlabLin.word 4) 1 kLimb0),
      SlabAndRow.eqLin (SlabLin.word 19) (chainSum (SlabLin.word 5) 2 kLimb1),
      SlabAndRow.eqLin (SlabLin.word 20) (chainSum (SlabLin.word 6) 3 kLimb2)], r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hr))))
  have u0 : ∀ st ∈ kLimb0, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [kLimb0, List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact bit_zero v
  have u1 : ∀ st ∈ kLimb1, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [kLimb1, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact bit_sr63 v 1
    · exact bit_zero v
  have u2 : ∀ st ∈ kLimb2, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [kLimb2, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact bit_sr63 v 2
    · exact bit_sr63 v 13
  have e0 := chain_sound v kLimb0 (SlabLin.word 4) 1 hC0 u0
  have e1 := chain_sound v kLimb1 (SlabLin.word 5) 2 hC1 u1
  have e2 := chain_sound v kLimb2 (SlabLin.word 6) 3 hC2 u2
  have s18 : v 18 = (chainSum (SlabLin.word 4) 1 kLimb0).eval v := by
    have := (eqLin_sat_iff v _ _).1 (hS _ List.mem_cons_self)
    rwa [eval_word] at this
  have s19 : v 19 = (chainSum (SlabLin.word 5) 2 kLimb1).eval v := by
    have := (eqLin_sat_iff v _ _).1 (hS _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [eval_word] at this
  have s20 : v 20 = (chainSum (SlabLin.word 6) 3 kLimb2).eval v := by
    have := (eqLin_sat_iff v _ _).1
      (hS _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rwa [eval_word] at this
  rw [← s18] at e0
  rw [← s19] at e1
  rw [← s20] at e2
  simp only [kLimb0, chainIn, chainOut, chainLast, eval_word, eval_zero, BitVec.toNat_zero] at e0
  simp only [kLimb1, chainIn, chainOut, chainLast, eval_word, eval_zero, eval_sr63,
    BitVec.toNat_zero] at e1
  simp only [kLimb2, chainIn, chainOut, chainLast, eval_word, eval_sr63] at e2
  have hP := mul_expand3 m0 m1 m2 (v 0).toNat
  rw [p0, p1, p2] at hP
  refine ⟨tbRow_sound hA, ?_⟩
  have key : valAt v 15 16 17 18 19 20 + 2 ^ 192 * ((v 3 >>> 63).toNat + (v 14 >>> 63).toNat +
      (v 12).toNat) =
      valAt v 1 2 3 4 5 6 + (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2) * (v 0).toNat := by
    unfold valAt
    omega
  rw [← key, Nat.add_mul_mod_self_left]

/-- **Row `i` in the circuit's words.** -/
theorem row_step (d e i : Nat) (hi : i < d + e) (w : Nat → BitVec 64) (hrow : (rowBlock d e).Sat [] w)
    (hmul : ∀ r ∈ rowMuls d e i, r.Sat w) :
    (w (tcAt d e i)).toNat < 2 ^ 19 ∧
    valAt w (rwAt d e i 18) (rwAt d e i 19) (rwAt d e i 20) (rwAt d e i 21) (rwAt d e i 22)
        (rwAt d e i 23) % 2 ^ 192 =
      (valAt w (rwAt d e i 0) (rwAt d e i 1) (rwAt d e i 2) (rwAt d e i 3) (rwAt d e i 4) (rwAt d e i 5) +
        ((w (lamAt i 0)).toNat + 2 ^ 64 * (w (lamAt i 1)).toNat) *
          ((w (xcAt d e i)).toNat + 2 ^ 64 * (w (tcAt d e i)).toNat)) % 2 ^ 192 := by
  have hvm : ∀ c, c < 25 → (rowBlock d e).view i w c = (rowRef d e c).value 0 i w :=
    fun c hc => view_of_map (rowBlock d e) 25 (rowRef d e) rfl i w c hc
  generalize hv : (rowBlock d e).view i w = v at hvm
  have hrows : ∀ r ∈ rowRows, r.Sat v := by
    rw [← hv]; exact (hrow i hi).1
  have x0 : v 0 = w (tcAt d e i) := by
    rw [hvm 0 (by decide)]
    show w (tcAt d e 0 + i * 1) = _
    congr 1 <;> (unfold tcAt; omega)
  have hq : ∀ q, q < 24 → v (1 + q) = w (rwAt d e i q) := by
    intro q hq
    rw [hvm (1 + q) (by omega)]
    unfold rowRef
    rw [ite_eq_right (by omega)]
    show w (rwAt d e 0 (1 + q - 1) + i * 18) = _
    congr 1 <;> (unfold rwAt; omega)
  have q0 : v 1 = w (rwAt d e i 0) := hq 0 (by decide)
  have q1 : v 2 = w (rwAt d e i 1) := hq 1 (by decide)
  have q2 : v 3 = w (rwAt d e i 2) := hq 2 (by decide)
  have q3 : v 4 = w (rwAt d e i 3) := hq 3 (by decide)
  have q4 : v 5 = w (rwAt d e i 4) := hq 4 (by decide)
  have q5 : v 6 = w (rwAt d e i 5) := hq 5 (by decide)
  have q6 : v 7 = w (rwAt d e i 6) := hq 6 (by decide)
  have q7 : v 8 = w (rwAt d e i 7) := hq 7 (by decide)
  have q8 : v 9 = w (rwAt d e i 8) := hq 8 (by decide)
  have q9 : v 10 = w (rwAt d e i 9) := hq 9 (by decide)
  have q10 : v 11 = w (rwAt d e i 10) := hq 10 (by decide)
  have q11 : v 12 = w (rwAt d e i 11) := hq 11 (by decide)
  have q12 : v 13 = w (rwAt d e i 12) := hq 12 (by decide)
  have q13 : v 14 = w (rwAt d e i 13) := hq 13 (by decide)
  have q18 : v 19 = w (rwAt d e i 18) := hq 18 (by decide)
  have q19 : v 20 = w (rwAt d e i 19) := hq 19 (by decide)
  have q20 : v 21 = w (rwAt d e i 20) := hq 20 (by decide)
  have q21 : v 22 = w (rwAt d e i 21) := hq 21 (by decide)
  have q22 : v 23 = w (rwAt d e i 22) := hq 22 (by decide)
  have q23 : v 24 = w (rwAt d e i 23) := hq 23 (by decide)
  have m1 : (w (lamAt i 0)).toNat * (w (xcAt d e i)).toNat = (v 7).toNat + 2 ^ 64 * (v 8).toNat := by
    rw [q6, q7]; exact mulRow_sound (hmul _ List.mem_cons_self)
  have m2 : (w (lamAt i 1)).toNat * (w (xcAt d e i)).toNat = (v 9).toNat + 2 ^ 64 * (v 10).toNat := by
    rw [q8, q9]; exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have m3 : (w (lamAt i 0)).toNat * (v 0).toNat = (v 11).toNat + 2 ^ 64 * (v 12).toNat := by
    rw [x0, q10, q11]
    exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have m4 : (w (lamAt i 1)).toNat * (v 0).toNat = (v 13).toNat + 2 ^ 64 * (v 14).toNat := by
    rw [x0, q12, q13]
    exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have C := row_sound hrows m1 m2 m3 m4
  simp only [valAt] at C
  rw [q18, q19, q20, q21, q22, q23, q0, q1, q2, q3, q4, q5, x0] at C
  simp only [valAt]
  exact C

/-- **Key coordinate `j` in the circuit's words.** -/
theorem key_step (d e j : Nat) (hj : j < d) (w : Nat → BitVec 64) (hkey : (keyBlock d e).Sat [] w)
    (hmul : ∀ r ∈ keyMuls d e j, r.Sat w) :
    (w (kcAt d e j)).toNat < 256 ∧
    valAt w (kwAt d e j 14) (kwAt d e j 15) (kwAt d e j 16) (kwAt d e j 17) (kwAt d e j 18)
        (kwAt d e j 19) % 2 ^ 192 =
      (valAt w (kwAt d e j 0) (kwAt d e j 1) (kwAt d e j 2) (kwAt d e j 3) (kwAt d e j 4) (kwAt d e j 5) +
        ((w (muAt (d + e) j 0)).toNat + 2 ^ 64 * (w (muAt (d + e) j 1)).toNat +
          2 ^ 128 * (w (muAt (d + e) j 2)).toNat) * (w (kcAt d e j)).toNat) % 2 ^ 192 := by
  have hvm : ∀ c, c < 21 → (keyBlock d e).view j w c = (keyRef d e c).value 0 j w :=
    fun c hc => view_of_map (keyBlock d e) 21 (keyRef d e) rfl j w c hc
  generalize hv : (keyBlock d e).view j w = v at hvm
  have hrows : ∀ r ∈ keyRows, r.Sat v := by
    rw [← hv]; exact (hkey j hj).1
  have x0 : v 0 = w (kcAt d e j) := by
    rw [hvm 0 (by decide)]
    show w (kcAt d e 0 + j * 1) = _
    congr 1 <;> (unfold kcAt; omega)
  have hq : ∀ q, q < 20 → v (1 + q) = w (kwAt d e j q) := by
    intro q hq
    rw [hvm (1 + q) (by omega)]
    unfold keyRef
    rw [ite_eq_right (by omega)]
    show w (kwAt d e 0 (1 + q - 1) + j * 14) = _
    congr 1 <;> (unfold kwAt; omega)
  have q0 : v 1 = w (kwAt d e j 0) := hq 0 (by decide)
  have q1 : v 2 = w (kwAt d e j 1) := hq 1 (by decide)
  have q2 : v 3 = w (kwAt d e j 2) := hq 2 (by decide)
  have q3 : v 4 = w (kwAt d e j 3) := hq 3 (by decide)
  have q4 : v 5 = w (kwAt d e j 4) := hq 4 (by decide)
  have q5 : v 6 = w (kwAt d e j 5) := hq 5 (by decide)
  have q6 : v 7 = w (kwAt d e j 6) := hq 6 (by decide)
  have q7 : v 8 = w (kwAt d e j 7) := hq 7 (by decide)
  have q8 : v 9 = w (kwAt d e j 8) := hq 8 (by decide)
  have q9 : v 10 = w (kwAt d e j 9) := hq 9 (by decide)
  have q10 : v 11 = w (kwAt d e j 10) := hq 10 (by decide)
  have q11 : v 12 = w (kwAt d e j 11) := hq 11 (by decide)
  have q14 : v 15 = w (kwAt d e j 14) := hq 14 (by decide)
  have q15 : v 16 = w (kwAt d e j 15) := hq 15 (by decide)
  have q16 : v 17 = w (kwAt d e j 16) := hq 16 (by decide)
  have q17 : v 18 = w (kwAt d e j 17) := hq 17 (by decide)
  have q18 : v 19 = w (kwAt d e j 18) := hq 18 (by decide)
  have q19 : v 20 = w (kwAt d e j 19) := hq 19 (by decide)
  have p0 : (w (muAt (d + e) j 0)).toNat * (v 0).toNat = (v 7).toNat + 2 ^ 64 * (v 8).toNat := by
    rw [x0, q6, q7]; exact mulRow_sound (hmul _ List.mem_cons_self)
  have p1 : (w (muAt (d + e) j 1)).toNat * (v 0).toNat = (v 9).toNat + 2 ^ 64 * (v 10).toNat := by
    rw [x0, q8, q9]; exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have p2 : (w (muAt (d + e) j 2)).toNat * (v 0).toNat = (v 11).toNat + 2 ^ 64 * (v 12).toNat := by
    rw [x0, q10, q11]
    exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have C := key_sound hrows p0 p1 p2
  simp only [valAt] at C
  rw [q14, q15, q16, q17, q18, q19, q0, q1, q2, q3, q4, q5, x0] at C
  simp only [valAt]
  exact C

theorem ec_step (d e j : Nat) (hj : j < d) (w : Nat → BitVec 64) (h : (ecBlock d e).Sat [] w) :
    (w (xcAt d e j)).toNat < 256 := by
  have hrow := (h j hj).1 (tbRow 0) (List.mem_singleton.2 rfl)
  generalize hv : (ecBlock d e).view j w = v at hrow
  have v0 : v 0 = w (xcAt d e j) := by
    rw [← hv]
    show w (xcAt d e 0 + j * 1) = _
    congr 1 <;> (unfold xcAt; omega)
  have hb := tbRow_sound hrow
  rw [v0] at hb
  exact hb

theorem nc_step (d e i : Nat) (hi : i < e) (w : Nat → BitVec 64) (h : (ncBlock d e).Sat [] w) :
    (w (xcAt d e (d + i))).toNat ≤ 2 ^ 31 := by
  have hrow := (h i hi).1 (ncRow 0) (List.mem_singleton.2 rfl)
  generalize hv : (ncBlock d e).view i w = v at hrow
  have v0 : v 0 = w (xcAt d e (d + i)) := by
    rw [← hv]
    show w (xcAt d e d + i * 1) = _
    congr 1 <;> (unfold xcAt; omega)
  have hb := ncRow_sound hrow
  rw [v0] at hb
  exact hb

theorem packLin_eval (w : Nat → BitVec 64) (base width count k : Nat)
    (hw : ∀ t, t < count → width * t < 64) :
    (packLin base width count k).eval w = packWord (fun i => w (base + i)) width count k := by
  show List.foldl (fun acc (t : Nat × SlabShiftOp) => acc ^^^ t.2.eval (w t.1)) 0#64
    ((List.range count).map fun t => (base + (count * k + t), shlOp (width * t))) = _
  rw [List.foldl_map]
  unfold packWord
  refine foldl_range_congr _ _ count (fun a t ht => ?_) _
  show a ^^^ (shlOp (width * t)).eval (w (base + (count * k + t))) =
    a ^^^ (w (base + (count * k + t)) <<< (width * t))
  rw [shlOp_eval _ (hw t ht)]

theorem kc_shift (d e : Nat) (w : Nat → BitVec 64) : (fun i => w (kcAt d e 0 + i)) = kcOf d e w := by
  funext i
  show w (kcAt d e 0 + i) = w (kcAt d e i)
  congr 1 <;> (unfold kcAt; omega)

theorem xc_shift (d e : Nat) (w : Nat → BitVec 64) : (fun i => w (xcAt d e 0 + i)) = xcOf d e w := by
  funext i
  show w (xcAt d e 0 + i) = w (xcAt d e i)
  congr 1 <;> (unfold xcAt; omega)

theorem nc_shift (d e : Nat) (w : Nat → BitVec 64) :
    (fun i => w (xcAt d e d + i)) = fun i => xcOf d e w (d + i) := by
  funext i
  show w (xcAt d e d + i) = w (xcAt d e (d + i))
  congr 1 <;> (unfold xcAt; omega)

theorem tc_shift (d e : Nat) (w : Nat → BitVec 64) : (fun i => w (tcAt d e 0 + i)) = tcOf d e w := by
  funext i
  show w (tcAt d e 0 + i) = w (tcAt d e i)
  congr 1 <;> (unfold tcAt; omega)

theorem msgLin_eval (d e : Nat) (w : Nat → BitVec 64) (L : Nat) : (msgLin d e L).eval w = msgOf d e w L := by
  show (msgLin d e L).eval w = shareMsg d e (saltOf d e w) (kcOf d e w) (xcOf d e w) (tcOf d e w) L
  unfold msgLin shareMsg
  by_cases h0 : L = 0
  · rw [ite_eq_left h0, ite_eq_left h0, eval_const]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : L = 1
  · rw [ite_eq_left h1, ite_eq_left h1, eval_const]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : L < 6
  · rw [ite_eq_left h2, ite_eq_left h2, eval_word]
    have hc : L - 2 = 0 ∨ L - 2 = 1 ∨ L - 2 = 2 ∨ L - 2 = 3 := by omega
    rcases hc with c | c | c | c <;> rw [c] <;> rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : L < 6 + d / 8
  · rw [ite_eq_left h3, ite_eq_left h3, packLin_eval w (kcAt d e 0) 8 8 _ (by intro t ht; omega), kc_shift]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : L < 6 + d / 8 + d / 8
  · rw [ite_eq_left h4, ite_eq_left h4, packLin_eval w (xcAt d e 0) 8 8 _ (by intro t ht; omega), xc_shift]
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : L < 6 + d / 8 + d / 8 + e / 2
  · rw [ite_eq_left h5, ite_eq_left h5, packLin_eval w (xcAt d e d) 32 2 _ (by intro t ht; omega), nc_shift]
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : L < mLen d e
  · rw [ite_eq_left h6, ite_eq_left h6, packLin_eval w (tcAt d e 0) 21 3 _ (by intro t ht; omega), tc_shift]
  rw [ite_eq_right h6, ite_eq_right h6, eval_const]

theorem msg_sound (d e : Nat) {w : Nat → BitVec 64} (h : ∀ r ∈ msgRows d e, r.Sat w) (L : Nat)
    (hL : L < 17 * nBlk d e) : w (msgAt d e L) = msgOf d e w L := by
  have hrow := (eqLin_sat_iff w _ _).1 (h _ (List.mem_map.2 ⟨L, List.mem_range.2 hL, rfl⟩))
  rw [eval_word, msgLin_eval] at hrow
  exact hrow

theorem sponge_step (d e m : Nat) (hm : m < nBlk d e) (w : Nat → BitVec 64)
    (hsp : (spongeBlock d e).Sat [] w) (l : Nat) (hl : l < 25) :
    w (slot (bank d e) m + l) =
      w (ivAt d e l + 325 * m) ^^^ (if l < 17 then w (msgAt d e (17 * m + l)) else 0#64) := by
  have hvm : ∀ c, c < 67 → (spongeBlock d e).view m w c = (spongeRef d e c).value 0 m w :=
    fun c hc => view_of_map (spongeBlock d e) 67 (spongeRef d e) rfl m w c hc
  have hrow : (spongeRow l).Sat ((spongeBlock d e).view m w) :=
    (hsp m hm).1 _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)
  generalize hv : (spongeBlock d e).view m w = v at hvm hrow
  have a0 : v l = w (slot (bank d e) m + l) := by
    rw [hvm l (by omega)]
    unfold spongeRef
    rw [ite_eq_left hl]
    show w (bank d e + l + m * 325) = _
    congr 1 <;> (unfold slot; omega)
  have a1 : v (25 + l) = w (ivAt d e l + 325 * m) := by
    rw [hvm (25 + l) (by omega)]
    unfold spongeRef
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    show w (ivAt d e (25 + l - 25) + m * 325) = _
    congr 1 <;> (unfold ivAt; omega)
  have hrow' : (SlabLin.word l).eval v =
      ((SlabLin.word (25 + l)).xor (if l < 17 then SlabLin.word (50 + l) else SlabLin.zero)).eval v :=
    (eqLin_sat_iff v _ _).1 hrow
  rw [eval_word, eval_xor, eval_word, a0, a1] at hrow'
  rw [hrow']
  by_cases h17 : l < 17
  · have a2 : v (50 + l) = w (msgAt d e (17 * m + l)) := by
      rw [hvm (50 + l) (by omega)]
      unfold spongeRef
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      show w (msgAt d e (50 + l - 50) + m * 17) = _
      congr 1 <;> (unfold msgAt; omega)
    rw [ite_eq_left h17, ite_eq_left h17, eval_word, a2]
  · rw [ite_eq_right h17, ite_eq_right h17, eval_zero]

/-- **The sponge.** After `m` blocks the state is the sponge's state over the witness's message. -/
theorem sponge_sound_s (d e : Nat) {w : Nat → BitVec 64} (hslot : SlotsOk d e w)
    (hsp : (spongeBlock d e).Sat [] w) (hiv : ∀ r ∈ ivRows d e, r.Sat w)
    (hmsg : ∀ r ∈ msgRows d e, r.Sat w) :
    ∀ m, m ≤ nBlk d e → ∀ j, j < 25 → w (ivAt d e j + 325 * m) = sponge (msgOf d e w) m j := by
  intro m
  induction m with
  | zero =>
    intro _ j hj
    have hrow := (eqLin_sat_iff w _ _).1 (hiv _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    rw [eval_word, eval_zero] at hrow
    have e0 : ivAt d e j + 325 * 0 = ivAt d e j := by omega
    rw [e0]
    exact hrow
  | succ m ih =>
    intro hm j hj
    have hs : m < nBlk d e := by omega
    have e1 : ivAt d e j + 325 * (m + 1) = slot (bank d e) m + 300 + j := by
      unfold bank slot ivAt; omega
    rw [e1, hslot m hs j hj, sponge_succ]
    refine keccakP12_congr (fun l hl => ?_) j hj
    show w (slot (bank d e) m + l) =
      sponge (msgOf d e w) m l ^^^ (if l < 17 then msgOf d e w (17 * m + l) else 0#64)
    rw [sponge_step d e m hs w hsp l hl, ih (by omega) l hl]
    by_cases h17 : l < 17
    · rw [ite_eq_left h17, ite_eq_left h17, msg_sound d e hmsg (17 * m + l) (by omega)]
    · rw [ite_eq_right h17, ite_eq_right h17]

/-- **The commitment.** The first four public words are the commitment to the witness's salt, codes
and carries. -/
theorem commit_sound_s (d e : Nat) {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hio : pub = (List.range (pubW d e)).map w) (hslot : SlotsOk d e w)
    (hsp : (spongeBlock d e).Sat [] w) (hiv : ∀ r ∈ ivRows d e, r.Sat w)
    (hmsg : ∀ r ∈ msgRows d e, r.Sat w) (hceq : ∀ r ∈ cEqRowsS d e, r.Sat w) :
    pub.take 4 = shareCommitN d e (saltOf d e w) (kcOf d e w) (xcOf d e w) (tcOf d e w) := by
  have hC : ∀ k, k < 4 → w k = sponge (msgOf d e w) (nBlk d e) k := by
    intro k hk
    have hrow := (eqLin_sat_iff w _ _).1 (hceq _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
    rw [eval_word, eval_word] at hrow
    rw [hrow]
    exact sponge_sound_s d e hslot hsp hiv hmsg (nBlk d e) (Nat.le_refl _) k (by omega)
  have hmin : min 4 (pubW d e) = 4 := by unfold pubW; omega
  rw [hio, ← List.map_take, List.take_range, hmin]
  unfold shareCommitN
  exact List.map_congr_left fun k hk => hC k (List.mem_range.1 hk)

theorem fin_sound_s (d e : Nat) {w : Nat → BitVec 64} (hfin : ∀ r ∈ finRowsS d e, r.Sat w) :
    valAt w (kwAt d e d 0) (kwAt d e d 1) (kwAt d e d 2) (kwAt d e d 3) (kwAt d e d 4)
        (kwAt d e d 5) % 2 ^ 192 =
      (w 4).toNat + 2 ^ 64 * (w 5).toNat + 2 ^ 128 * (w 6).toNat := by
  have h0 : ∀ r ∈ finRows 0, r.Sat (fun i => w (finMap (finAt d e) i)) :=
    fun r hr => (renRow_sat (finMap (finAt d e)) r w).1 (hfin _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  generalize hv : (fun i => w (finMap (finAt d e) i)) = v at h0
  have vk : ∀ k, v k = w (finMap (finAt d e) k) := fun k => congrFun hv.symm k
  have hL : lcBase 0 = 336 := by decide +kernel
  have st : ∀ q, q < 6 → v (win 0 0 q) = w (kwAt d e d q) := by
    intro q hq
    rw [vk]
    congr 1
    unfold finMap win
    rw [hL, ite_eq_right (by omega)]
    unfold finAt kwAt
    omega
  have pb : ∀ k, k < 7 → v k = w k := by
    intro k hk
    rw [vk]
    congr 1
    unfold finMap
    rw [ite_eq_left hk]
  have key := fin_sound 0 h0
  simp only [valAt] at key
  rw [st 0 (by decide), st 1 (by decide), st 2 (by decide), st 3 (by decide), st 4 (by decide),
    st 5 (by decide), pb 4 (by decide), pb 5 (by decide), pb 6 (by decide)] at key
  simp only [valAt]
  exact key

theorem rowSum_succ (pub : List (BitVec 64)) (xc tc : Nat → BitVec 64) (m : Nat) :
    rowSum pub xc tc (m + 1) =
      rowSum pub xc tc m + lamOf pub m * ((xc m).toNat + 2 ^ 64 * (tc m).toNat) := by
  unfold rowSum
  rw [List.range_succ, List.foldl_append]
  rfl

theorem keySum_succ (n : Nat) (pub : List (BitVec 64)) (kc : Nat → BitVec 64) (m : Nat) :
    keySum n pub kc (m + 1) = keySum n pub kc m + muOfN n pub m * (kc m).toNat := by
  unfold keySum
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **Soundness of the share circuit**, for every `d` and `e`. A satisfying witness holds a salt,
key codes, remainder codes and carries in their ranges whose commitment is the public `C` and whose
terms sum to the public `ρ` modulo `2^192`. -/
theorem circuit_sound_s (d e : Nat) {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (shareCircuit d e).Sat pub w) :
    ∃ (salt : List (BitVec 64)) (kc xc tc : Nat → BitVec 64),
      salt.length = 4 ∧ pub.length = pubW d e ∧
      (∀ j, j < d → (kc j).toNat < 256 ∧ (xc j).toNat < 256) ∧
      (∀ i, i < e → (xc (d + i)).toNat ≤ 2 ^ 31) ∧
      (∀ i, i < d + e → (tc i).toNat < 2 ^ 19) ∧
      pub.take 4 = shareCommitN d e salt kc xc tc ∧
      (rowSum pub xc tc (d + e) + keySum (d + e) pub kc d) % 2 ^ 192 = rhoOf pub := by
  obtain ⟨hio, hblk, hand, hmul, -⟩ := (sat_iff_blocks _ _ _).1 hsat
  have hio' : pub = (List.range (pubW d e)).map w := hio
  have hlen : pub.length = pubW d e := by rw [hio', List.length_map, List.length_range]
  have hpub : ∀ k, k < pubW d e → pub.getD k 0#64 = w k := by
    intro k hk
    rw [hio', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl
  -- the blocks
  have hbank : (bankBlock (bank d e) (nBlk d e)).Sat [] w := hblk _ List.mem_cons_self
  have hsp : (spongeBlock d e).Sat [] w := hblk _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrow : (rowBlock d e).Sat [] w :=
    hblk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hkey : (keyBlock d e).Sat [] w :=
    hblk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hec : (ecBlock d e).Sat [] w :=
    hblk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hnc : (ncBlock d e).Sat [] w :=
    hblk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hslot : SlotsOk d e w :=
    fun s hs m hm => turboShake12OneBlock_out _ w (bankBlock_slot hs hbank) m hm
  -- the flat rows
  have hmsg : ∀ r ∈ msgRows d e, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_left _ hr))
  have hiv : ∀ r ∈ ivRows d e, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
  have hceq : ∀ r ∈ cEqRowsS d e, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hr))))
  have hzero : ∀ r ∈ zeroRowsS d e, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hr)))))
  have hfin : ∀ r ∈ finRowsS d e, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hr)))))
  have hmulr : ∀ i, i < d + e → ∀ r ∈ rowMuls d e i, r.Sat w :=
    fun i hi r hr => hmul r (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩))
  have hmulk : ∀ j, j < d → ∀ r ∈ keyMuls d e j, r.Sat w :=
    fun j hj r hr => hmul r (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hr⟩))
  refine ⟨saltOf d e w, kcOf d e w, xcOf d e w, tcOf d e w, rfl, hlen, ?_, ?_, ?_,
    commit_sound_s d e hio' hslot hsp hiv hmsg hceq, ?_⟩
  · -- the key codes and the key errors
    intro j hj
    exact ⟨(key_step d e j hj w hkey (hmulk j hj)).1, ec_step d e j hj w hec⟩
  · -- the noise codes
    intro i hi
    exact nc_step d e i hi w hnc
  · -- the carries
    intro i hi
    exact (row_step d e i hi w hrow (hmulr i hi)).1
  · -- the sum: the rows, then the key coordinates, then the final addition
    have hr : ∀ m, m ≤ d + e →
        valAt w (rwAt d e m 0) (rwAt d e m 1) (rwAt d e m 2) (rwAt d e m 3) (rwAt d e m 4)
            (rwAt d e m 5) % 2 ^ 192 =
          rowSum pub (xcOf d e w) (tcOf d e w) m % 2 ^ 192 := by
      intro m
      induction m with
      | zero =>
        intro _
        have z : ∀ q, q < 6 → w (rwAt d e 0 q) = 0#64 := by
          intro q hq
          have hrow0 := (eqLin_sat_iff w _ _).1 (hzero _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩))
          rwa [eval_word, eval_zero] at hrow0
        unfold valAt
        rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide),
          z 5 (by decide)]
        rfl
      | succ m ih =>
        intro hm
        have hs := (row_step d e m (by omega) w hrow (hmulr m (by omega))).2
        have e0 : ∀ q, rwAt d e (m + 1) q = rwAt d e m (18 + q) := by
          intro q; unfold rwAt; omega
        rw [rowSum_succ, Nat.add_mod, ← ih (by omega), ← Nat.add_mod, e0 0, e0 1, e0 2, e0 3, e0 4, e0 5]
        unfold lamOf
        rw [hpub (lamAt m 0) (by unfold lamAt pubW; omega), hpub (lamAt m 1) (by unfold lamAt pubW; omega)]
        exact hs
    have hk : ∀ m, m ≤ d →
        valAt w (kwAt d e m 0) (kwAt d e m 1) (kwAt d e m 2) (kwAt d e m 3) (kwAt d e m 4)
            (kwAt d e m 5) % 2 ^ 192 =
          (rowSum pub (xcOf d e w) (tcOf d e w) (d + e) + keySum (d + e) pub (kcOf d e w) m) % 2 ^ 192 := by
      intro m
      induction m with
      | zero =>
        intro _
        have e0 : ∀ q, kwAt d e 0 q = rwAt d e (d + e) q := by
          intro q; unfold kwAt rwAt; omega
        have k0 : keySum (d + e) pub (kcOf d e w) 0 = 0 := rfl
        rw [e0 0, e0 1, e0 2, e0 3, e0 4, e0 5, hr (d + e) (Nat.le_refl _), k0, Nat.add_zero]
      | succ m ih =>
        intro hm
        have hs := (key_step d e m (by omega) w hkey (hmulk m (by omega))).2
        have e0 : ∀ q, kwAt d e (m + 1) q = kwAt d e m (14 + q) := by
          intro q; unfold kwAt; omega
        rw [keySum_succ, ← Nat.add_assoc, Nat.add_mod, ← ih (by omega), ← Nat.add_mod, e0 0, e0 1, e0 2,
          e0 3, e0 4, e0 5]
        unfold muOfN
        rw [hpub (muAt (d + e) m 0) (by unfold muAt pubW; omega),
          hpub (muAt (d + e) m 1) (by unfold muAt pubW; omega),
          hpub (muAt (d + e) m 2) (by unfold muAt pubW; omega)]
        exact hs
    have hfinal := fin_sound_s d e hfin
    rw [hk d (Nat.le_refl _)] at hfinal
    rw [hfinal]
    unfold rhoOf
    rw [hpub 4 (by unfold pubW; omega), hpub 5 (by unfold pubW; omega), hpub 6 (by unfold pubW; omega)]

/-- **Soundness of the share circuit.** -/
theorem toprfShareCircuit_sound {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : toprfShareCircuit.Sat pub w) :
    ∃ (salt : List (BitVec 64)) (kc xc tc : Nat → BitVec 64),
      salt.length = 4 ∧ pub.length = 15879 ∧
      (∀ j, j < 3072 → (kc j).toNat < 256 ∧ (xc j).toNat < 256) ∧
      (∀ i, i < 256 → (xc (3072 + i)).toNat ≤ 2 ^ 31) ∧
      (∀ i, i < 3328 → (tc i).toNat < 2 ^ 19) ∧
      pub.take 4 = shareCommit salt kc xc tc ∧
      shareTermSum pub kc xc tc % 2 ^ 192 = rhoOf pub :=
  circuit_sound_s 3072 256 hsat

#assert_std_axioms mul_expand3 tcRow_sound lo31_bit hi32_bit ncRow_sound row_sound key_sound row_step
  key_step ec_step nc_step packLin_eval msgLin_eval msg_sound sponge_step sponge_sound_s commit_sound_s
  fin_sound_s circuit_sound_s toprfShareCircuit_sound

end Dreggference.ToprfShare
