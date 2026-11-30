import DsigReal.WhirUD
import DsigReal.WhirJohnson
import Dsig.ConcreteSecurity.Audit

/-!
# Audit of the Reed-Solomon results

The same `#concrete_security_audit` as `Dsig.ConcreteSecurity.Audit`, pinned with `#guard_msgs`.
-/

/--
info: RS: codewords agreeing on k points are equal
  theorem: DsigReal.ReedSolomon.eq_of_card_agree
  for all: (F : Type u_1) (inst✝¹ : Field F) (n : ℕ) (inst✝ : DecidableEq F) (dom : Fin n ↪ F) (k : ℕ) (c : Fin n → F) (c' : Fin n → F)
  given: DsigReal.ReedSolomon.IsCodeword dom k c
  given: DsigReal.ReedSolomon.IsCodeword dom k c'
  given: k ≤ (agreeSet c c').card
  proved: c = c'
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
RS: unique decoding
  theorem: DsigReal.ReedSolomon.eq_of_close
  for all: (F : Type u_1) (inst✝¹ : Field F) (n : ℕ) (inst✝ : DecidableEq F) (dom : Fin n ↪ F) (k : ℕ) (e : ℕ) (w : Fin n → F) (c : Fin n → F) (c' : Fin n → F)
  given: 2 * e + k ≤ n
  given: DsigReal.ReedSolomon.IsCodeword dom k c
  given: DsigReal.ReedSolomon.IsCodeword dom k c'
  given: n - e ≤ (agreeSet w c).card
  given: n - e ≤ (agreeSet w c').card
  proved: c = c'
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
RS tooth: one error past the unique-decoding radius
  theorem: DsigReal.ReedSolomon.eq_of_close_fails_one_past
  proved: ∃ dom w c c', 2 * 1 + 1 = 2 + 1 ∧ DsigReal.ReedSolomon.IsCodeword dom 1 c ∧ DsigReal.ReedSolomon.IsCodeword dom 1 c' ∧ 2 - 1 ≤ (agreeSet w c).card ∧ 2 - 1 ≤ (agreeSet w c').card ∧ c ≠ c'
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
RS: Johnson bound
  theorem: DsigReal.ReedSolomon.johnson
  for all: (F : Type u_1) (inst✝¹ : Field F) (n : ℕ) (inst✝ : DecidableEq F) (dom : Fin n ↪ F) (k : ℕ) (t : ℕ) (w : Fin n → F) (cs : Finset (Fin n → F))
  given: ∀ c ∈ cs, DsigReal.ReedSolomon.IsCodeword dom k c ∧ t ≤ (agreeSet w c).card
  proved: cs.card * t ^ 2 ≤ n * t + cs.card * n * (k - 1)
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
RS tooth: the Johnson bound is attained
  theorem: DsigReal.ReedSolomon.johnson_attained
  proved: ∃ dom w cs, (∀ c ∈ cs, DsigReal.ReedSolomon.IsCodeword dom 1 c ∧ 1 ≤ (agreeSet w c).card) ∧ cs.card * 1 ^ 2 = 2 * 1 + cs.card * 2 * (1 - 1)
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
RS: mutual correlated agreement on lines
  theorem: DsigReal.ReedSolomon.badChallenges_card_le
  for all: (F : Type) (inst✝¹ : Field F) (inst✝ : Fintype F) (n : ℕ) (dom : Fin n ↪ F) (k : ℕ) (e : ℕ) (a : ℕ) (u₀ : Fin n → F) (u₁ : Fin n → F)
  given: BCIKS20_Thm4_1
  given: 2 * e + k ≤ n
  given: n - e ≤ a
  proved: (badChallenges dom k a u₀ u₁).card ≤ n
  named hypotheses: DsigReal.ReedSolomon.BCIKS20_Thm4_1
  axioms: Classical.choice, Quot.sound, propext
E: p is prime
  theorem: DsigReal.WhirUD.fieldP_prime
  proved: Nat.Prime fieldP
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
E: the field has p^5 elements
  theorem: DsigReal.WhirUD.card_E
  proved: Fintype.card E = fieldE
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
WHIR, unique decoding: list size of the round codes
  theorem: DsigReal.WhirUD.rsList_ud
  for all: (d : ℕ) (rho : Frac)
  given: rho.num < rho.den
  proved: rsList d rho (udTheta rho) ≤ 1
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
WHIR, unique decoding: mutual correlated agreement of the round codes
  theorem: DsigReal.WhirUD.rsMca_ud
  for all: (d : ℕ) (k : ℕ) (rho : Frac)
  given: BCIKS20_Thm4_1
  given: rho.num < rho.den
  given: k * rho.den ≤ rho.num * 2 ^ d
  proved: rsMca d k (udTheta rho) ≤ udMca d
  named hypotheses: DsigReal.ReedSolomon.BCIKS20_Thm4_1
  axioms: Classical.choice, Quot.sound, propext
WHIR, unique decoding: the proximity hypothesis for Reed-Solomon codes
  theorem: DsigReal.WhirUD.ud_of_BCIKS20_Thm4_1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac)
  given: BCIKS20_Thm4_1
  proved: BCIKS20_Thm1_4_UniqueDecoding (rsModel rbr qrom rom)
  named hypotheses: DsigReal.ReedSolomon.BCIKS20_Thm4_1
  axioms: Classical.choice, Quot.sound, propext
WHIR, unique decoding: round-by-round soundness error
  theorem: DsigReal.WhirUD.shippedUD_rbr_rs
  parameter sets (46): default n=7 zk=0, default n=8 zk=0, default n=8 zk=1, default n=9 zk=0, default n=9 zk=1, default n=10 zk=0, default n=10 zk=1, default n=11 zk=1, default n=12 zk=0, default n=12 zk=1, default n=13 zk=0, default n=13 zk=1, default n=14 zk=0, default n=14 zk=1, default n=15 zk=0, default n=15 zk=1, default n=16 zk=0, default n=16 zk=1, default n=17 zk=0, default n=17 zk=1, default n=18 zk=0, default n=18 zk=1, default n=19 zk=0, default n=19 zk=1, default n=20 zk=0, default n=20 zk=1, default n=21 zk=0, default n=21 zk=1, default n=22 zk=0, default n=22 zk=1, default n=23 zk=0, default n=23 zk=1, default n=24 zk=0, default n=24 zk=1, default n=25 zk=0, default n=25 zk=1, default n=26 zk=0, default n=26 zk=1, default n=27 zk=0, default n=27 zk=1, default n=28 zk=0, default n=28 zk=1, default n=29 zk=0, default n=29 zk=1, default n=30 zk=0, default n=30 zk=1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: BCIKS20_Thm4_1
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: p ∈ shippedUD
  proved: rbr p.2 ≤ Frac.twoNeg 264
  named hypotheses: DsigReal.ReedSolomon.BCIKS20_Thm4_1, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms
  axioms: Classical.choice, Quot.sound, propext
WHIR, unique decoding: 2^64 quantum queries
  theorem: DsigReal.WhirUD.shippedUD_qrom_rs
  parameter sets (46): default n=7 zk=0, default n=8 zk=0, default n=8 zk=1, default n=9 zk=0, default n=9 zk=1, default n=10 zk=0, default n=10 zk=1, default n=11 zk=1, default n=12 zk=0, default n=12 zk=1, default n=13 zk=0, default n=13 zk=1, default n=14 zk=0, default n=14 zk=1, default n=15 zk=0, default n=15 zk=1, default n=16 zk=0, default n=16 zk=1, default n=17 zk=0, default n=17 zk=1, default n=18 zk=0, default n=18 zk=1, default n=19 zk=0, default n=19 zk=1, default n=20 zk=0, default n=20 zk=1, default n=21 zk=0, default n=21 zk=1, default n=22 zk=0, default n=22 zk=1, default n=23 zk=0, default n=23 zk=1, default n=24 zk=0, default n=24 zk=1, default n=25 zk=0, default n=25 zk=1, default n=26 zk=0, default n=26 zk=1, default n=27 zk=0, default n=27 zk=1, default n=28 zk=0, default n=28 zk=1, default n=29 zk=0, default n=29 zk=1, default n=30 zk=0, default n=30 zk=1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: BCIKS20_Thm4_1
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: CDHZ25_QromEnvelope (rsModel rbr qrom rom)
  given: p ∈ shippedUD
  proved: qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: DsigReal.ReedSolomon.BCIKS20_Thm4_1, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.CDHZ25_QromEnvelope
  axioms: Classical.choice, Quot.sound, propext
WHIR, unique decoding: 2^64 classical queries
  theorem: DsigReal.WhirUD.shippedUD_rom_rs
  parameter sets (46): default n=7 zk=0, default n=8 zk=0, default n=8 zk=1, default n=9 zk=0, default n=9 zk=1, default n=10 zk=0, default n=10 zk=1, default n=11 zk=1, default n=12 zk=0, default n=12 zk=1, default n=13 zk=0, default n=13 zk=1, default n=14 zk=0, default n=14 zk=1, default n=15 zk=0, default n=15 zk=1, default n=16 zk=0, default n=16 zk=1, default n=17 zk=0, default n=17 zk=1, default n=18 zk=0, default n=18 zk=1, default n=19 zk=0, default n=19 zk=1, default n=20 zk=0, default n=20 zk=1, default n=21 zk=0, default n=21 zk=1, default n=22 zk=0, default n=22 zk=1, default n=23 zk=0, default n=23 zk=1, default n=24 zk=0, default n=24 zk=1, default n=25 zk=0, default n=25 zk=1, default n=26 zk=0, default n=26 zk=1, default n=27 zk=0, default n=27 zk=1, default n=28 zk=0, default n=28 zk=1, default n=29 zk=0, default n=29 zk=1, default n=30 zk=0, default n=30 zk=1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: BCIKS20_Thm4_1
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: RomEnvelope_AsStated (rsModel rbr qrom rom)
  given: p ∈ shippedUD
  proved: rom p.2 logQueryBudget ≤ Frac.twoNeg 200
  named hypotheses: DsigReal.ReedSolomon.BCIKS20_Thm4_1, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.RomEnvelope_AsStated
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson: list size of the round codes
  theorem: DsigReal.WhirJohnson.rsList_johnson
  for all: (d : ℕ) (rho : Frac) (sHi : Frac) (j : ℕ)
  given: 0 < rho.num
  given: rho ≤ sHi * sHi
  given: 1 ≤ j
  proved: rsList d rho (johnsonTheta sHi j) ≤ johnsonList rho j
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson: the proximity hypothesis for Reed-Solomon codes
  theorem: DsigReal.WhirJohnson.johnson_of_BCGM25
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac)
  given: BCGM25_L9_3_JohnsonMca
  proved: BCIKS20_Thm1_5_Johnson (rsModel rbr qrom rom)
  named hypotheses: DsigReal.WhirJohnson.BCGM25_L9_3_JohnsonMca
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson-linear: the proximity hypothesis for Reed-Solomon codes
  theorem: DsigReal.WhirJohnson.johnsonLinear_of_DKT26
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac)
  given: DKT26_Thm5_12_JohnsonLinearMca_Preprint
  proved: DKT26_Thm5_12_JohnsonLinear_Preprint (rsModel rbr qrom rom)
  named hypotheses: DsigReal.WhirJohnson.DKT26_Thm5_12_JohnsonLinearMca_Preprint
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson: round-by-round soundness error
  theorem: DsigReal.WhirJohnson.shippedJ_rbr_rs
  parameter sets (1): default n=11 zk=0
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: BCGM25_L9_3_JohnsonMca
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: p ∈ shippedJ
  proved: rbr p.2 ≤ Frac.twoNeg 264
  named hypotheses: DsigReal.WhirJohnson.BCGM25_L9_3_JohnsonMca, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson: 2^64 quantum queries
  theorem: DsigReal.WhirJohnson.shippedJ_qrom_rs
  parameter sets (1): default n=11 zk=0
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: BCGM25_L9_3_JohnsonMca
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: CDHZ25_QromEnvelope (rsModel rbr qrom rom)
  given: p ∈ shippedJ
  proved: qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: DsigReal.WhirJohnson.BCGM25_L9_3_JohnsonMca, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.CDHZ25_QromEnvelope
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson: 2^64 classical queries
  theorem: DsigReal.WhirJohnson.shippedJ_rom_rs
  parameter sets (1): default n=11 zk=0
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: BCGM25_L9_3_JohnsonMca
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: RomEnvelope_AsStated (rsModel rbr qrom rom)
  given: p ∈ shippedJ
  proved: rom p.2 logQueryBudget ≤ Frac.twoNeg 200
  named hypotheses: DsigReal.WhirJohnson.BCGM25_L9_3_JohnsonMca, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.RomEnvelope_AsStated
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson-linear: round-by-round soundness error
  theorem: DsigReal.WhirJohnson.shippedJL_rbr_rs
  parameter sets (33): regime n=8 zk=1, regime n=9 zk=1, regime n=10 zk=1, regime n=11 zk=1, regime n=12 zk=1, regime n=13 zk=1, regime n=14 zk=1, regime n=15 zk=1, regime n=16 zk=1, regime n=17 zk=1, regime n=18 zk=1, regime n=19 zk=1, regime n=20 zk=1, regime n=21 zk=1, regime n=22 zk=1, regime n=23 zk=1, optimized n=11 zk=1, optimized n=12 zk=1, optimized n=13 zk=1, optimized n=14 zk=1, optimized n=15 zk=1, optimized n=16 zk=1, optimized n=17 zk=1, optimized n=18 zk=1, optimized n=19 zk=1, optimized n=20 zk=1, optimized n=21 zk=1, optimized n=22 zk=1, optimized n=23 zk=1, optimized n=24 zk=1, optimized n=25 zk=1, optimized n=26 zk=1, optimized n=27 zk=1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: DKT26_Thm5_12_JohnsonLinearMca_Preprint
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: p ∈ shippedJL
  proved: rbr p.2 ≤ Frac.twoNeg 264
  named hypotheses: DsigReal.WhirJohnson.DKT26_Thm5_12_JohnsonLinearMca_Preprint, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson-linear: 2^64 quantum queries
  theorem: DsigReal.WhirJohnson.shippedJL_qrom_rs
  parameter sets (33): regime n=8 zk=1, regime n=9 zk=1, regime n=10 zk=1, regime n=11 zk=1, regime n=12 zk=1, regime n=13 zk=1, regime n=14 zk=1, regime n=15 zk=1, regime n=16 zk=1, regime n=17 zk=1, regime n=18 zk=1, regime n=19 zk=1, regime n=20 zk=1, regime n=21 zk=1, regime n=22 zk=1, regime n=23 zk=1, optimized n=11 zk=1, optimized n=12 zk=1, optimized n=13 zk=1, optimized n=14 zk=1, optimized n=15 zk=1, optimized n=16 zk=1, optimized n=17 zk=1, optimized n=18 zk=1, optimized n=19 zk=1, optimized n=20 zk=1, optimized n=21 zk=1, optimized n=22 zk=1, optimized n=23 zk=1, optimized n=24 zk=1, optimized n=25 zk=1, optimized n=26 zk=1, optimized n=27 zk=1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: DKT26_Thm5_12_JohnsonLinearMca_Preprint
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: CDHZ25_QromEnvelope (rsModel rbr qrom rom)
  given: p ∈ shippedJL
  proved: qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: DsigReal.WhirJohnson.DKT26_Thm5_12_JohnsonLinearMca_Preprint, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.CDHZ25_QromEnvelope
  axioms: Classical.choice, Quot.sound, propext
WHIR, Johnson-linear: 2^64 classical queries
  theorem: DsigReal.WhirJohnson.shippedJL_rom_rs
  parameter sets (33): regime n=8 zk=1, regime n=9 zk=1, regime n=10 zk=1, regime n=11 zk=1, regime n=12 zk=1, regime n=13 zk=1, regime n=14 zk=1, regime n=15 zk=1, regime n=16 zk=1, regime n=17 zk=1, regime n=18 zk=1, regime n=19 zk=1, regime n=20 zk=1, regime n=21 zk=1, regime n=22 zk=1, regime n=23 zk=1, optimized n=11 zk=1, optimized n=12 zk=1, optimized n=13 zk=1, optimized n=14 zk=1, optimized n=15 zk=1, optimized n=16 zk=1, optimized n=17 zk=1, optimized n=18 zk=1, optimized n=19 zk=1, optimized n=20 zk=1, optimized n=21 zk=1, optimized n=22 zk=1, optimized n=23 zk=1, optimized n=24 zk=1, optimized n=25 zk=1, optimized n=26 zk=1, optimized n=27 zk=1
  for all: (rbr : Schedule → Frac) (qrom : Schedule → ℕ → Frac) (rom : Schedule → ℕ → Frac) (p : String × Schedule)
  given: DKT26_Thm5_12_JohnsonLinearMca_Preprint
  given: ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)
  given: RomEnvelope_AsStated (rsModel rbr qrom rom)
  given: p ∈ shippedJL
  proved: rom p.2 logQueryBudget ≤ Frac.twoNeg 200
  named hypotheses: DsigReal.WhirJohnson.DKT26_Thm5_12_JohnsonLinearMca_Preprint, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.RomEnvelope_AsStated
  axioms: Classical.choice, Quot.sound, propext
-/
#guard_msgs in
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir DsigReal.ReedSolomon DsigReal.WhirUD DsigReal.WhirJohnson in
#concrete_security_audit
  "RS: codewords agreeing on k points are equal" eq_of_card_agree
  "RS: unique decoding" eq_of_close
  "RS tooth: one error past the unique-decoding radius" eq_of_close_fails_one_past
  "RS: Johnson bound" johnson
  "RS tooth: the Johnson bound is attained" johnson_attained
  "RS: mutual correlated agreement on lines" badChallenges_card_le
  "E: p is prime" fieldP_prime
  "E: the field has p^5 elements" card_E
  "WHIR, unique decoding: list size of the round codes" rsList_ud
  "WHIR, unique decoding: mutual correlated agreement of the round codes" rsMca_ud
  "WHIR, unique decoding: the proximity hypothesis for Reed-Solomon codes" ud_of_BCIKS20_Thm4_1
  "WHIR, unique decoding: round-by-round soundness error" shippedUD_rbr_rs with_sets (setNames shippedUD)
  "WHIR, unique decoding: 2^64 quantum queries" shippedUD_qrom_rs with_sets (setNames shippedUD)
  "WHIR, unique decoding: 2^64 classical queries" shippedUD_rom_rs with_sets (setNames shippedUD)
  "WHIR, Johnson: list size of the round codes" rsList_johnson
  "WHIR, Johnson: the proximity hypothesis for Reed-Solomon codes" johnson_of_BCGM25
  "WHIR, Johnson-linear: the proximity hypothesis for Reed-Solomon codes" johnsonLinear_of_DKT26
  "WHIR, Johnson: round-by-round soundness error" shippedJ_rbr_rs with_sets (setNames shippedJ)
  "WHIR, Johnson: 2^64 quantum queries" shippedJ_qrom_rs with_sets (setNames shippedJ)
  "WHIR, Johnson: 2^64 classical queries" shippedJ_rom_rs with_sets (setNames shippedJ)
  "WHIR, Johnson-linear: round-by-round soundness error" shippedJL_rbr_rs with_sets (setNames shippedJL)
  "WHIR, Johnson-linear: 2^64 quantum queries" shippedJL_qrom_rs with_sets (setNames shippedJL)
  "WHIR, Johnson-linear: 2^64 classical queries" shippedJL_rom_rs with_sets (setNames shippedJL)
