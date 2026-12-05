import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime
import DsigReal.ReedSolomon
import Dsig.ConcreteSecurity.WhirShipped

/-!
# The unique-decoding proximity hypothesis of the WHIR schedules, from Reed-Solomon codes

`Dsig.ConcreteSecurity.Whir.BCIKS20_Thm1_4_UniqueDecoding U` is a statement about the
uninterpreted list size `U.list` and mutual correlated agreement error `U.mca`. Here both are
defined, over the field `E = GF(p^5)` of the WHIR calculator:

* `rsList d rho theta`: the most codewords agreeing with one word on a `theta` fraction of the
  points, over all Reed-Solomon codes on `2^d` distinct points of `E` with rate at most `rho`;
* `rsMca d k theta`: the largest fraction of challenges `α ∈ E` that are bad
  (`ReedSolomon.badChallenges`) at agreement `theta`, over the Reed-Solomon codes of dimension
  exactly `k` on `2^d` distinct points of `E` and all pairs of words.

`ud_of_BCIKS20_Thm4_1` proves `BCIKS20_Thm1_4_UniqueDecoding` for every interpretation that uses
these two quantities, from `ReedSolomon.BCIKS20_Thm4_1`: the list-size half needs nothing
(unique decoding, `ReedSolomon.eq_of_close`), and the agreement half is the argument of WHIR
Lemma 4.10 (`ReedSolomon.badChallenges_card_le`). The unique-decoding schedules' bounds then
rest on `BCIKS20_Thm4_1`, a statement about defined objects, in place of a statement about
`U.list` and `U.mca`.
-/

open Finset Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir DsigReal.ReedSolomon

namespace DsigReal.WhirUD

/-! ## The field -/

/-- `p = 2^61 - 2^54 + 1` is prime: Lucas's test with witness `3`, `p - 1 = 2^54 * 127`. -/
theorem fieldP_prime : Nat.Prime fieldP :=
  Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3) (factorization := [(2, 54), (127, 1)])
    (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact Nat.prime_two
        · norm_num)
    (by decide +kernel)

instance : Fact (Nat.Prime fieldP) := ⟨fieldP_prime⟩

/-- `E = GF(p^5)`, the field the WHIR calculator's terms are over. -/
abbrev E : Type := GaloisField fieldP 5

noncomputable instance : Fintype E := Fintype.ofFinite E

theorem card_E : Fintype.card E = fieldE := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide)]; rfl

/-! ## List size and mutual correlated agreement of the codes a round meets -/

/-- `ceil (theta * n)`: the least agreement size at relative agreement `theta`. -/
def agreeSize (theta : Frac) (n : ℕ) : ℕ := (theta.num * n + theta.den - 1) / theta.den

theorem le_agreeSize_mul (theta : Frac) (n : ℕ) : theta.num * n ≤ agreeSize theta n * theta.den := by
  unfold agreeSize
  have h := Nat.div_add_mod (theta.num * n + theta.den - 1) theta.den
  have hm := Nat.mod_lt (theta.num * n + theta.den - 1) theta.pos
  have hp := theta.pos
  generalize (theta.num * n + theta.den - 1) / theta.den = q at *
  generalize (theta.num * n + theta.den - 1) % theta.den = r at *
  rw [Nat.mul_comm q]
  generalize theta.num * n = x at *
  omega

open Classical in
/-- The most codewords of a Reed-Solomon code on `2^d` points of `E` with rate at most `rho`
that agree with one word on at least a `theta` fraction of the points. -/
noncomputable def rsList (d : ℕ) (rho theta : Frac) : ℕ :=
  sSup {m | ∃ (dom : Fin (2 ^ d) ↪ E) (k : ℕ) (w : Fin (2 ^ d) → E), k * rho.den ≤ rho.num * 2 ^ d ∧
    m = #(univ.filter fun c => IsCodeword dom k c ∧ theta.num * 2 ^ d ≤ #(agreeSet w c) * theta.den)}

/-- The largest fraction of challenges in `E` that are bad (`badChallenges`) at agreement
`theta`, over the Reed-Solomon codes of dimension `k` on `2^d` points of `E` and all pairs of
words. -/
noncomputable def rsMca (d k : ℕ) (theta : Frac) : Frac :=
  overE (sSup {b | ∃ (dom : Fin (2 ^ d) ↪ E) (u₀ u₁ : Fin (2 ^ d) → E),
    b = #(badChallenges dom k (agreeSize theta (2 ^ d)) u₀ u₁)})

/-- At `theta = (1 + rho)/2` and rate at most `rho < 1`, an agreement size `a` and a dimension `k`
satisfy `2 e + k ≤ n` and `n - e ≤ a` for `e = (n - k)/2`. -/
theorem ud_sizes {rho : Frac} (h1 : rho.num < rho.den) {n k a : ℕ}
    (hk : k * rho.den ≤ rho.num * n) (ha : (udTheta rho).num * n ≤ a * (udTheta rho).den) :
    2 * ((n - k) / 2) + k ≤ n ∧ n - (n - k) / 2 ≤ a := by
  have hd := rho.pos
  simp only [udTheta] at ha
  have hkn : k ≤ n := by
    by_contra hc
    have hk0 : 0 < k := by omega
    have e1 : rho.num * n ≤ rho.num * k := Nat.mul_le_mul_left _ (by omega)
    have e2 : rho.num * k < rho.den * k := Nat.mul_lt_mul_of_pos_right h1 hk0
    rw [Nat.mul_comm k] at hk
    omega
  have h2 : (k + n) * rho.den ≤ 2 * a * rho.den := by
    calc (k + n) * rho.den = k * rho.den + rho.den * n := by rw [Nat.add_mul, Nat.mul_comm n]
      _ ≤ rho.num * n + rho.den * n := Nat.add_le_add_right hk _
      _ = (rho.num + rho.den) * n := (Nat.add_mul _ _ _).symm
      _ ≤ a * (2 * rho.den) := ha
      _ = 2 * a * rho.den := by ac_rfl
  have h3 := Nat.le_of_mul_le_mul_right h2 hd
  omega

/-- **Unique decoding, list size.** At agreement `(1 + rho)/2` a word has at most one codeword
of any Reed-Solomon code on `2^d` points with rate at most `rho < 1`. -/
theorem rsList_ud (d : ℕ) (rho : Frac) (h1 : rho.num < rho.den) : rsList d rho (udTheta rho) ≤ 1 := by
  classical
  apply csSup_le'
  rintro m ⟨dom, k, w, hk, rfl⟩
  apply card_le_one.mpr
  intro c hc c' hc'
  simp only [mem_filter, mem_univ, true_and] at hc hc'
  obtain ⟨hek, he⟩ := ud_sizes h1 hk hc.2
  obtain ⟨_, he'⟩ := ud_sizes h1 hk hc'.2
  exact eq_of_close hek hc.1 hc'.1 he he'

/-- **Unique decoding, mutual correlated agreement.** Under `BCIKS20_Thm4_1`, at agreement
`(1 + rho)/2` at most `2^d` challenges of `E` are bad for any pair of words and the
Reed-Solomon code of any dimension `k ≤ rho 2^d` on `2^d` points, `rho < 1`. -/
theorem rsMca_ud (hBC : BCIKS20_Thm4_1) (d k : ℕ) (rho : Frac) (h1 : rho.num < rho.den)
    (hk : k * rho.den ≤ rho.num * 2 ^ d) : rsMca d k (udTheta rho) ≤ udMca d := by
  have hb : sSup {b | ∃ (dom : Fin (2 ^ d) ↪ E) (u₀ u₁ : Fin (2 ^ d) → E),
        b = #(badChallenges dom k (agreeSize (udTheta rho) (2 ^ d)) u₀ u₁)} ≤ 2 ^ d := by
    apply csSup_le'
    rintro b ⟨dom, u₀, u₁, rfl⟩
    obtain ⟨hek, he⟩ := ud_sizes h1 hk (le_agreeSize_mul _ _)
    exact badChallenges_card_le hBC dom hek he u₀ u₁
  show _ * fieldE ≤ 2 ^ d * fieldE
  exact Nat.mul_le_mul_right _ hb

/-! ## The WHIR hypothesis -/

/-- The interpretation of `Unmodelled` whose list size and agreement error are those of
Reed-Solomon codes over `E`. `rbr`, `qrom` and `rom` stay free: the WHIR hypotheses are the
only constraints on them, and no model of the verifier defines them. -/
noncomputable def rsModel (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) : Unmodelled :=
  ⟨rsList, rsMca, rbr, qrom, rom⟩

theorem rsModel_rbr (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    (rsModel rbr qrom rom).rbr = rbr := rfl
theorem rsModel_qrom (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    (rsModel rbr qrom rom).qrom = qrom := rfl
theorem rsModel_rom (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    (rsModel rbr qrom rom).rom = rom := rfl

/-- `BCIKS20_Thm1_4_UniqueDecoding` holds for the Reed-Solomon interpretation, from
`BCIKS20_Thm4_1`. -/
theorem ud_of_BCIKS20_Thm4_1 (hBC : BCIKS20_Thm4_1) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    BCIKS20_Thm1_4_UniqueDecoding (rsModel rbr qrom rom) :=
  ⟨fun d rho _ h1 => rsList_ud d rho h1, fun d k rho _ h1 hk => rsMca_ud hBC d k rho h1 hk⟩

/-- **Unique-decoding schedules, round-by-round.** For the 7 unique-decoding schedules in
`shippedUD`, under `BCIKS20_Thm4_1` and the WHIR round-by-round claim for Reed-Solomon codes over
`E`, the round-by-round soundness error is at most `2^-264`. -/
theorem shippedUD_rbr_rs (hBC : BCIKS20_Thm4_1) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom))
    (hG : ProofOfWork_RbrTerms_AsAnalysed (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedUD, rbr p.2 ≤ Frac.twoNeg 264 := by
  have h := shippedUD_rbr _ (ud_of_BCIKS20_Thm4_1 hBC rbr qrom rom) hW hG
  rwa [rsModel_rbr] at h

/-- **Unique-decoding schedules, `2^64` quantum queries**: soundness error at most `2^-128`. -/
theorem shippedUD_qrom_rs (hBC : BCIKS20_Thm4_1) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom))
    (hG : ProofOfWork_RbrTerms_AsAnalysed (rsModel rbr qrom rom)) (hQ : CDHZ25_QromEnvelope (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedUD, qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  have h := shippedUD_qrom _ (ud_of_BCIKS20_Thm4_1 hBC rbr qrom rom) hW hG hQ
  rwa [rsModel_qrom] at h

/-- **Unique-decoding schedules, `2^64` classical queries**: soundness error at most `2^-200`. -/
theorem shippedUD_rom_rs (hBC : BCIKS20_Thm4_1) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom))
    (hG : ProofOfWork_RbrTerms_AsAnalysed (rsModel rbr qrom rom)) (hR : RomEnvelope_AsStated (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedUD, rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  have h := shippedUD_rom _ (ud_of_BCIKS20_Thm4_1 hBC rbr qrom rom) hW hG hR
  rwa [rsModel_rom] at h

end DsigReal.WhirUD
