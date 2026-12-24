import Dsig.ConcreteSecurity.Frac
import Dsig.ConcreteSecurity.TargetSum

/-!
# Hash-based signature parameters: leanXMSS, leanSPHINCS, the XMSS key and QUASI-OTS

The constants mirror `crates/dsig-agg/src/leanxmss.rs`, `crates/dsig-agg/src/sphincs/mod.rs`,
`crates/dsig-agg/src/xmss.rs` and `crates/dsig-agg/src/quasi.rs`; the lines pinned at the end of
this file are compared with the Rust constants by `crates/dsig-agg/tests/lean_concrete_security.rs`.

What is proved, per parameter set:

* the WOTS+C target-sum encoding has no comparable pair of codewords, and the WOTS checksum
  encoding of QUASI-OTS has none either;
* the exact number of digests the encoding accepts, hence the exact acceptance probability over a
  uniform 128-bit digest and the expected number of encoding attempts; for leanSPHINCS, the
  probability that all `2^32` counters fail;
* counting bounds in the *fresh-query model* (below) for hitting one of `T` hash targets with `q`
  queries and for a collision among `q` outputs;
* for FORS, the fraction of digests covered after `γ` signatures under one FORS key, the
  fraction of signature-index assignments that load some FORS key more than `γ` times, and the
  two combined (`fors_cover_le`): the probability that a uniform forgery position is covered,
  over uniform FORS keys for the signatures and any leaf selections; for leanSPHINCS at most
  `2^-129` within `2^24` signatures (`LeanSphincs.fors_forgery_covered_bits`).

## The fresh-query model

A hash with `b`-bit outputs is modelled as `q` independent uniform draws from `[0, 2^b)`: one per
query on a new input, the draw independent of the query. The sample space is `words (2^b) q`; an
event is a predicate on these words and its probability is its count over `2^(b q)`. The model
covers classical queries to an ideal hash. It says nothing about structure in Keccak, and nothing
about quantum queries: the quantum line is the named hypothesis `HRS16_Thm1_AvgSearch`.

A *tweaked* target is one hash value under one address: a query made under another address
cannot hit it, so each query faces `T = 1` target. The *untweaked* line lets every query hit any
of the `T` hash values under a key; the code under review does separate addresses, and the
untweaked line is stated to show what the separation is worth.

Reduction losses from the literature (the SPHINCS+ / WOTS+C security proofs) are not
transcribed: see `TweakableHashReduction`, whose loss is a parameter.
-/

-- OPEN: not covered by this file:
--  * Signature schemes, adversaries and Keccak are not modelled. No theorem bounds a forgery
--    probability except under `TweakableHashReduction`, whose loss is not instantiated.
--  * FORS: `fors_forgery_covered_bits` bounds one uniform forgery position. An adversary that
--    tries `Q` messages meets `Q` positions; the union bound over them, and the sum over loads
--    of the SPHINCS+ submission's average-case formula, are not mechanised.
--  * The budget of `2^24` signatures a leanSPHINCS key (`logMaxSignatures`, `MAX_SIGNATURES_PER_KEY`
--    in `crates/dsig-agg/src/sphincs`) is the caller's to keep: signing has no state. It is the
--    largest power of two at which `fors_cover_le` gives 128 bits (`fors_cover_bound_fails_at_2_25`).
--  * The quantum line is `HRS16_Thm1_AvgSearch`, a hypothesis.
--  * The randomised message hashes, the PRFs, and multi-key attacks across public parameters.
--  * QUASI: the coverage condition and the assignment error of `quasi.rs`.

namespace Dsig.ConcreteSecurity

/-! ## Generic counting levels -/

/-- **Search level.** With `b`-bit outputs, `q` fresh queries and a target set that `q` queries
meet at most `2^k` query-target pairs, the words that hit a target are at most a `2^-(b-k)`
fraction of all words. -/
theorem hit_bits (b k q : Nat) (target : Nat → Bool) (hk : k ≤ b)
    (hq : q * (List.range (2 ^ b)).countP target ≤ 2 ^ k) :
    hitCount (2 ^ b) q target * 2 ^ (b - k) ≤ (2 ^ b) ^ q := by
  have h := hit_words_le (2 ^ b) q target
  have h2 : hitCount (2 ^ b) q target * 2 ^ b ≤ 2 ^ k * (2 ^ b) ^ q :=
    Nat.le_trans h (Nat.mul_le_mul_right _ hq)
  have e : 2 ^ (b - k) * 2 ^ k = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  have h3 : hitCount (2 ^ b) q target * 2 ^ (b - k) * 2 ^ k ≤ (2 ^ b) ^ q * 2 ^ k := by
    rw [Nat.mul_assoc, e, Nat.mul_comm ((2 ^ b) ^ q)]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide : 0 < 2))

/-- One tweaked target `v`: `q ≤ 2^k` fresh queries hit it in at most a `2^-(b-k)` fraction of
the words. -/
theorem single_target_bits (b k q v : Nat) (hv : v < 2 ^ b) (hk : k ≤ b) (hq : q ≤ 2 ^ k) :
    hitCount (2 ^ b) q (fun x => x == v) * 2 ^ (b - k) ≤ (2 ^ b) ^ q :=
  hit_bits b k q _ hk (by rw [countP_beq_range hv, Nat.mul_one]; exact hq)

/-- **Collision level.** With `q (q - 1) ≤ 2^k`, the words with two equal outputs are at most a
`2^-(b+1-k)` fraction of all words. -/
theorem dup_bits (b k q : Nat) (hk : k ≤ b + 1) (hq : q * (q - 1) ≤ 2 ^ k) :
    dupCount (2 ^ b) q * 2 ^ (b + 1 - k) ≤ (2 ^ b) ^ q := by
  have h := dup_words_le (2 ^ b) q
  have h2 : 2 * dupCount (2 ^ b) q * 2 ^ b ≤ 2 ^ k * (2 ^ b) ^ q :=
    Nat.le_trans h (Nat.mul_le_mul_right _ hq)
  have e : 2 * dupCount (2 ^ b) q * 2 ^ b = dupCount (2 ^ b) q * 2 ^ (b + 1 - k) * 2 ^ k := by
    have : 2 ^ (b + 1) = 2 ^ (b + 1 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_assoc _ (2 ^ (b + 1 - k)), ← this, Nat.pow_succ]; ac_rfl
  rw [e, Nat.mul_comm (2 ^ k)] at h2
  exact Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (by decide : 0 < 2))

/-- **Named hypothesis (quantum search; not proved here, no instance constructed).**
Hülsing, Rijneveld and Song, "Mitigating Multi-Target Attacks in Hash-based Signatures"
(PKC 2016, ePrint 2015/1256), Section 3.1. Their Definition 1 draws a predicate
`f : {0,1}^m → {0,1}` that marks every input independently with probability `λ`; *Avg-Search_λ*
asks for a marked input given oracle access to `f`. Their Theorem 1:
`Succ^q_λ(A) ≤ 8 λ (q + 1)^2` for every quantum algorithm `A` making `q` queries. The proof
there applies Zhandry's bound on distinguishing `D_λ` from `D_0` (their Lemma 2, cited as
Theorem 7.2 of their reference [31]) with degree `2 (q + 1)`.

Here `λ = T / D` and `succ q` stands for the largest success probability of a `q`-query quantum
algorithm on Avg-Search_λ. Quantum query algorithms are not modelled in this development, so
`succ` is uninterpreted. Applying the bound to a hash attack needs the paper's reductions: one
target among `D = 2^b` outputs is `λ = 2^-b`; their Proposition 2 spends `2q` Avg-Search queries
per `q` attack queries for second preimages (`16 (q + 1)^2 / 2^n` for mm-spr), and those
reductions are not mechanised here. -/
def HRS16_Thm1_AvgSearch (D T : Nat) (hD : 0 < D) (succ : Nat → Frac) : Prop :=
  ∀ q, succ q ≤ ⟨8 * T * (q + 1) ^ 2, D, hD⟩

/-- Under `HRS16_Thm1_AvgSearch` at `λ = 2^-b` (one marked value among `2^b`), `q + 1 ≤ 2^k`
quantum queries succeed with probability at most `2^-(b - 3 - 2k)`. -/
theorem quantum_single_target_bits (b k : Nat) (succ : Nat → Frac) (hk : 3 + 2 * k ≤ b)
    (h : HRS16_Thm1_AvgSearch (2 ^ b) 1 (Nat.pow_pos (by decide)) succ) (q : Nat) (hq : q + 1 ≤ 2 ^ k) :
    succ q ≤ Frac.twoNeg (b - 3 - 2 * k) := by
  refine Frac.le_trans (h q) ?_
  rw [Frac.le_def]
  show 8 * 1 * (q + 1) ^ 2 * 2 ^ (b - 3 - 2 * k) ≤ 1 * 2 ^ b
  have h1 : (q + 1) ^ 2 ≤ 2 ^ (2 * k) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hq 2
  have e : 2 ^ b = 2 ^ 3 * 2 ^ (2 * k) * 2 ^ (b - 3 - 2 * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.one_mul, Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)

/-! ## Failure of `2^k` encoding attempts -/

/-- If `k` upward-rounded squarings of `A` end at a mantissa below `2^c` and an exponent `s` with
`s + c + K ≤ b 2^k`, then `(A / 2^b)^(2^k) ≤ 2^-K`. -/
theorem pow_two_pow_mul_le (A b k c K : Nat)
    (h : (iterSq sqUp k (A, 0)).1 ≤ 2 ^ c ∧ (iterSq sqUp k (A, 0)).2 + c + K ≤ b * 2 ^ k) :
    A ^ 2 ^ k * 2 ^ K ≤ (2 ^ b) ^ 2 ^ k := by
  have h0 := pow_pow_two_le k (X := A) (ms := (A, 0)) (by simp)
  obtain ⟨hm, hs⟩ := h
  generalize iterSq sqUp k (A, 0) = r at *
  calc A ^ 2 ^ k * 2 ^ K ≤ r.1 * 2 ^ r.2 * 2 ^ K := Nat.mul_le_mul_right _ h0
    _ ≤ 2 ^ c * 2 ^ r.2 * 2 ^ K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    _ = 2 ^ (r.2 + c + K) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ (b * 2 ^ k) := Nat.pow_le_pow_right (by decide) hs
    _ = (2 ^ b) ^ 2 ^ k := Nat.pow_mul ..

/-- The converse certificate: if `k` downward-rounded squarings end at a mantissa above `2^c`
and an exponent `s` with `b 2^k ≤ s + c + K`, then `(A / 2^b)^(2^k) > 2^-K`. -/
theorem lt_pow_two_pow_mul (A b k c K : Nat)
    (h : 2 ^ c < (iterSq sqDown k (A, 0)).1 ∧ b * 2 ^ k ≤ (iterSq sqDown k (A, 0)).2 + c + K) :
    (2 ^ b) ^ 2 ^ k < A ^ 2 ^ k * 2 ^ K := by
  have h0 := le_pow_pow_two k (X := A) (ms := (A, 0)) (by simp)
  obtain ⟨hm, hs⟩ := h
  generalize iterSq sqDown k (A, 0) = r at *
  calc (2 ^ b) ^ 2 ^ k = 2 ^ (b * 2 ^ k) := (Nat.pow_mul ..).symm
    _ ≤ 2 ^ (r.2 + c + K) := Nat.pow_le_pow_right (by decide) hs
    _ = 2 ^ c * 2 ^ r.2 * 2 ^ K := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    _ < r.1 * 2 ^ r.2 * 2 ^ K :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by decide)))
          (Nat.pow_pos (by decide))
    _ ≤ A ^ 2 ^ k * 2 ^ K := Nat.mul_le_mul_right _ h0

/-! ## The WOTS checksum encoding (QUASI-OTS) -/

/-- Big-endian value of a digit list. -/
def valBE (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * base + d) 0

theorem foldl_val_eq_of_dominated {base : Nat} (hb : 0 < base) {x y : List Nat} (h : Dominated x y) :
    ∀ {a a' : Nat}, a ≤ a' →
      y.foldl (fun acc d => acc * base + d) a' ≤ x.foldl (fun acc d => acc * base + d) a →
      a = a' ∧ x = y := by
  induction h with
  | nil => intro a a' ha hle; simp only [List.foldl_nil] at hle; exact ⟨by omega, rfl⟩
  | @cons d e x y hde _ ih =>
    intro a a' ha hle
    simp only [List.foldl_cons] at hle
    have hm : a * base ≤ a' * base := Nat.mul_le_mul_right _ ha
    obtain ⟨h1, h2⟩ := ih (a := a * base + d) (a' := a' * base + e) (by omega) hle
    have hab : a * base = a' * base := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_right hb hab, by rw [h2, show d = e by omega]⟩

/-- A dominated digit list of at least the same big-endian value is the same list. -/
theorem eq_of_dominated_of_valBE_ge {base : Nat} (hb : 0 < base) {x y : List Nat} (h : Dominated x y)
    (hv : valBE base y ≤ valBE base x) : x = y :=
  (foldl_val_eq_of_dominated hb h (Nat.le_refl 0) hv).2

/-- `sum_i (top - m[i])`, the Winternitz checksum of the digits `m`. -/
def checksum (top : Nat) (m : List Nat) : Nat := (m.map fun d => top - d).sum

theorem checksum_anti {top : Nat} {m m' : List Nat} (h : Dominated m m') :
    checksum top m' ≤ checksum top m := by
  induction h with
  | nil => simp [checksum]
  | cons hab _ ih => simp only [checksum, List.map_cons, List.sum_cons] at *; omega

theorem checksum_add_sum {top : Nat} {m : List Nat} (h : ∀ d ∈ m, d ≤ top) :
    checksum top m + m.sum = m.length * top := by
  induction m with
  | nil => simp [checksum]
  | cons d m ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h d (by simp)
    simp only [checksum, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

/-- A codeword of the checksum code: message digits `m` at most `top`, followed by digits `c`
whose big-endian value is the checksum of `m`. -/
structure IsChecksumCodeword (base top : Nat) (m c : List Nat) : Prop where
  le : ∀ d ∈ m, d ≤ top
  value : valBE base c = checksum top m

/-- **Incomparability of the checksum code.** If the message digits and the checksum digits of
one codeword are both dominated by those of another, the two codewords are equal. -/
theorem checksum_incomparable {base top : Nat} (hb : 0 < base) {m c m' c' : List Nat}
    (hx : IsChecksumCodeword base top m c) (hy : IsChecksumCodeword base top m' c')
    (hm : Dominated m m') (hc : Dominated c c') : m = m' ∧ c = c' := by
  have h1 := checksum_anti (top := top) hm
  have hcc : c = c' := eq_of_dominated_of_valBE_ge hb hc (by rw [hx.value, hy.value]; exact h1)
  refine ⟨?_, hcc⟩
  have e : checksum top m = checksum top m' := by rw [← hx.value, ← hy.value, hcc]
  have s1 := checksum_add_sum hx.le
  have s2 := checksum_add_sum hy.le
  have hl := hm.length_eq
  exact eq_of_dominated_of_sum_eq hm (by rw [hl] at s1; omega)

/-- A Boolean test for `Dominated`. -/
def dominatedB : List Nat → List Nat → Bool
  | [], [] => true
  | a :: x, b :: y => decide (a ≤ b) && dominatedB x y
  | _, _ => false

theorem dominated_of_dominatedB : ∀ {x y : List Nat}, dominatedB x y = true → Dominated x y
  | [], [], _ => .nil
  | a :: x, b :: y, h => by
    simp only [dominatedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (dominated_of_dominatedB h.2)
  | [], _ :: _, h => by simp [dominatedB] at h
  | _ :: _, [], h => by simp [dominatedB] at h

/-- **Named hypothesis (reduction loss; not proved here, no instance constructed).**
`forge q` stands for the largest probability with which a classical adversary making `q` hash
queries, and signing queries within the key's budget, forges a signature when every tweakable
hash is an ideal hash with `b`-bit outputs. The security proofs of SPHINCS+ (Hülsing and Kudinov,
"Recovering the tight security proof of SPHINCS+", ePrint 2022/346) and of WOTS+C / SPHINCS+C
(Hülsing, Kudinov, Ronen and Yogev, ePrint 2022/778) bound the forgery advantage by a sum of
advantages against single-function multi-target properties of the tweakable hashes; for an ideal
hash each of those is a constant times `q / 2^b`. `loss` is the sum of the constants. It is a
parameter: the constants are not transcribed from the papers here, and the PRF and FORS terms of
those proofs are not part of this statement. Signature schemes and adversaries are not modelled,
so `forge` is uninterpreted. -/
def TweakableHashReduction (b loss : Nat) (forge : Nat → Frac) : Prop :=
  ∀ q, forge q ≤ ⟨loss * q, 2 ^ b, Nat.pow_pos (by decide)⟩

/-- Under `TweakableHashReduction` with loss at most `2^l`, `q ≤ 2^k` hash queries forge with
probability at most `2^-(b - k - l)`. -/
theorem forge_bits_of_reduction (b loss l k : Nat) (forge : Nat → Frac)
    (h : TweakableHashReduction b loss forge) (hl : loss ≤ 2 ^ l) (hb : k + l ≤ b) (q : Nat) (hq : q ≤ 2 ^ k) :
    forge q ≤ Frac.twoNeg (b - k - l) := by
  refine Frac.le_trans (h q) ?_
  rw [Frac.le_def]
  show loss * q * 2 ^ (b - k - l) ≤ 1 * 2 ^ b
  have e : 2 ^ b = 2 ^ l * 2 ^ k * 2 ^ (b - k - l) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.one_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hq)

/-- From `L A F ≤ P X` and `P K ≤ A F` with `A F > 0`: `L K ≤ X`. -/
theorem cancel_scaled (L X A F P K : Nat) (h1 : L * A * F ≤ P * X) (h3 : P * K ≤ A * F) (hpos : 0 < A * F) :
    L * K ≤ X := by
  have h4 : L * K * (A * F) ≤ X * (A * F) := by
    calc L * K * (A * F) = L * A * F * K := by ac_rfl
      _ ≤ P * X * K := Nat.mul_le_mul_right _ h1
      _ = P * K * X := by ac_rfl
      _ ≤ A * F * X := Nat.mul_le_mul_right _ h3
      _ = X * (A * F) := Nat.mul_comm ..
  exact Nat.le_of_mul_le_mul_right h4 hpos

/-! ## leanXMSS (`crates/dsig-agg/src/leanxmss.rs`) -/

namespace LeanXmss

/-- `N`: bytes of a hash value. -/
def n : Nat := 16
def hashBits : Nat := 8 * n
/-- `W`, `CHAIN_LEN`, `DIGITS`, `ZERO_DIGITS`, `V`, `TARGET_SUM`. -/
def w : Nat := 2
def chainLen : Nat := 2 ^ w
def digits : Nat := hashBits / w
def zeroDigits : Nat := 6
def v : Nat := digits - zeroDigits
def targetSum : Nat := 106
/-- `LAYER_HEIGHT`, `LAYERS`. -/
def layerHeight : Nat := 16
def layers : Nat := 2

/-- Leaf indices a key can sign at. -/
def leaves : Nat := 2 ^ (layers * layerHeight)

/-- Digests the encoding accepts. -/
def accepted : Nat := 323504418562481994618807509487594

/-- Tweakable-hash values under one public key: per one-time key `v (CHAIN_LEN - 1)` chain steps
and one leaf, over the `2^16` top and `2^32` bottom one-time keys, and the inner nodes of the
`1 + 2^16` trees. -/
def hashValues : Nat :=
  (2 ^ layerHeight + 2 ^ (2 * layerHeight)) * (v * (chainLen - 1) + 1)
    + (1 + 2 ^ layerHeight) * (2 ^ layerHeight - 1)

/-- No codeword of the leanXMSS encoding is dominated by another. -/
theorem incomparable {x y : List Nat} (hx : IsCodeword chainLen v targetSum x)
    (hy : IsCodeword chainLen v targetSum y) (h : Dominated x y) : x = y :=
  targetSum_incomparable hx hy h

/-- A digest is a word of 64 base-4 digits; there are `2^128` of them. -/
theorem digest_space : (words chainLen (v + zeroDigits)).length = 2 ^ hashBits := by
  rw [length_words]; decide

/-- Exactly `accepted` digests have their last six digits zero and the first 58 summing to 106. -/
theorem accept_count : acceptCount chainLen v zeroDigits targetSum = accepted := by
  rw [acceptCount_eq _ _ _ _ (by decide)]; decide +kernel

/-- The expected number of digests tried per codeword, `2^128 / accepted`, has integer part
`1051863` (between `2^20` and `2^21`). -/
theorem expected_attempts : accepted * 1051863 ≤ 2 ^ hashBits ∧ 2 ^ hashBits < accepted * 1051864 := by
  decide

/-- `q ≤ 2^k` fresh queries hit one tweaked 128-bit target in at most a `2^-(128-k)` fraction of
the transcripts. -/
theorem tweaked_target_bits (k q t : Nat) (ht : t < 2 ^ hashBits) (hk : k ≤ hashBits) (hq : q ≤ 2 ^ k) :
    hitCount (2 ^ hashBits) q (fun x => x == t) * 2 ^ (hashBits - k) ≤ (2 ^ hashBits) ^ q :=
  single_target_bits hashBits k q t ht hk hq

theorem hashValues_le : hashValues ≤ 2 ^ 40 := by decide

/-- Without address separation, where each query may hit any of the at most `hashValues` targets
of a key, `q ≤ 2^k` fresh queries hit one in at most a `2^-(88-k)` fraction of the transcripts. -/
theorem untweaked_target_bits (k q : Nat) (target : Nat → Bool)
    (ht : (List.range (2 ^ hashBits)).countP target ≤ hashValues) (hk : k + 40 ≤ hashBits) (hq : q ≤ 2 ^ k) :
    hitCount (2 ^ hashBits) q target * 2 ^ (hashBits - (k + 40)) ≤ (2 ^ hashBits) ^ q :=
  hit_bits hashBits (k + 40) q target hk (by
    rw [Nat.pow_add]; exact Nat.mul_le_mul hq (Nat.le_trans ht hashValues_le))

/-- `q` outputs with `q (q - 1) ≤ 2^k` contain a collision in at most a `2^-(129-k)` fraction of
the transcripts. -/
theorem collision_bits (k q : Nat) (hk : k ≤ hashBits + 1) (hq : q * (q - 1) ≤ 2 ^ k) :
    dupCount (2 ^ hashBits) q * 2 ^ (hashBits + 1 - k) ≤ (2 ^ hashBits) ^ q :=
  dup_bits hashBits k q hk hq

/-- Target sum off by one, as a code: accepting sums 106 and 107 admits two distinct words, one
dominated by the other, so `advance_verifies` turns a signature of the first into one of the
second. -/
theorem targetSum_or_next_is_comparable :
    ∃ x y : List Nat, x.length = v ∧ y.length = v ∧ (∀ d ∈ x, d < chainLen) ∧ (∀ d ∈ y, d < chainLen)
      ∧ x.sum = targetSum ∧ y.sum = targetSum + 1 ∧ Dominated x y ∧ x ≠ y :=
  ⟨List.replicate 35 3 ++ 1 :: List.replicate 22 0, List.replicate 35 3 ++ 2 :: List.replicate 22 0,
    by decide, by decide, by decide, by decide, by decide, by decide,
    dominated_of_dominatedB (by decide), by decide⟩

/-- Target sum 105 accepts a different number of digests: the attempt count above fails for it. -/
theorem expected_attempts_fails_at_105 :
    acceptCount chainLen v zeroDigits (targetSum - 1) = 418268936678330289015786440197164
      ∧ ¬ (418268936678330289015786440197164 * 1051863 ≤ 2 ^ hashBits
            ∧ 2 ^ hashBits < 418268936678330289015786440197164 * 1051864) :=
  ⟨by rw [acceptCount_eq _ _ _ _ (by decide)]; decide +kernel, by decide⟩

/-- One fewer forced-zero digit (59 chains summing to 106): the attempt count above fails. -/
theorem expected_attempts_fails_with_five_zero_digits :
    acceptCount chainLen (v + 1) (zeroDigits - 1) targetSum = 1944614155039269814297165466749404
      ∧ ¬ (1944614155039269814297165466749404 * 1051863 ≤ 2 ^ hashBits
            ∧ 2 ^ hashBits < 1944614155039269814297165466749404 * 1051864) :=
  ⟨by rw [acceptCount_eq _ _ _ _ (by decide)]; decide +kernel, by decide⟩

/-- The untweaked target count is not below `2^39`. -/
theorem hashValues_not_le_2_39 : ¬ hashValues ≤ 2 ^ 39 := by decide

end LeanXmss

/-! ## FORS forgery positions

A FORS key has `t` trees of `L` leaves; a signature under it reveals one leaf per tree. A forgery
needs a *position*, a FORS key and one leaf per tree, all of whose leaves are revealed. Over
uniform FORS keys for the signatures and a uniform position, `fors_cover_le` bounds the covered
fraction by splitting on how often the position's key was used. -/

/-- Whether `leaf` of tree `j` is revealed under FORS key `κ` by the signatures `sigs`, each a
FORS key and a leaf selection (one leaf per tree). -/
def forsRevealed (κ j : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], _ => false
  | (k, s) :: rest, leaf => (k == κ && s[j]? == some leaf) || forsRevealed κ j rest leaf

/-- A tree reveals at most one leaf per signature under its key. -/
theorem countP_forsRevealed_le (L κ j : Nat) (sigs : List (Nat × List Nat)) :
    (List.range L).countP (forsRevealed κ j sigs) ≤ (sigs.map Prod.fst).count κ := by
  induction sigs with
  | nil => simp [forsRevealed]
  | cons p rest ih =>
    obtain ⟨k, s⟩ := p
    have hor := countP_or_le (List.range L) (fun leaf => k == κ && s[j]? == some leaf) (forsRevealed κ j rest)
    have hfirst : (List.range L).countP (fun leaf => k == κ && s[j]? == some leaf) ≤ if k == κ then 1 else 0 := by
      by_cases hk : k = κ
      · subst hk
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
        cases hs : s[j]? with
        | none => simp
        | some v =>
          by_cases hv : v < L
          · have := countP_beq_range hv
            refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_of_eq this)
            congr 1; funext x
            by_cases h : x = v
            · subst h; simp
            · have h1 : (x == v) = false := by simpa using h
              have h2 : (some v == some x) = false := beq_eq_false_iff_ne.mpr fun e => h (Option.some.inj e).symm
              rw [h1, h2]
          · refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr ?_)) (Nat.zero_le _)
            intro x hx; have := List.mem_range.mp hx; simp; omega
      · have : (k == κ) = false := by simpa using hk
        simp [this]
    have e : forsRevealed κ j ((k, s) :: rest)
        = fun leaf => (k == κ && s[j]? == some leaf) || forsRevealed κ j rest leaf := rfl
    rw [e]
    refine Nat.le_trans hor ?_
    simp only [List.map_cons, List.count_cons]
    by_cases hk : k = κ
    · subst hk; simp at hfirst ⊢; omega
    · have : (k == κ) = false := by simpa using hk
      simp only [this] at hfirst ⊢; simp at hfirst ⊢; omega

/-- The signatures as pairs: FORS key `ks[i]` and leaf selection `sel ks i`. The selections may
depend on all the keys. -/
def forsSigs (ks : List Nat) (sel : List Nat → Nat → List Nat) : List (Nat × List Nat) :=
  ks.zip ((List.range ks.length).map (sel ks))

theorem forsSigs_keys (ks : List Nat) (sel : List Nat → Nat → List Nat) :
    (forsSigs ks sel).map Prod.fst = ks :=
  List.map_fst_zip (by simp)

/-- A forgery position, FORS key `κ` and one leaf `s[j]` for each of the `t` trees, is
*covered* when every selected leaf is revealed under `κ`. -/
def forsCovered (t : Nat) (sigs : List (Nat × List Nat)) (κ : Nat) (s : List Nat) : Bool :=
  satAll ((List.range t).map fun j => forsRevealed κ j sigs) s

/-- Covered positions over the whole experiment: `q` signatures with FORS keys `ks` among `K`,
and a forgery position with key `κ` among `K` and leaves among `L` in each of `t` trees. The
sample space has `K^q * K * L^t` points. -/
def forsCoverCount (K L t q : Nat) (sel : List Nat → Nat → List Nat) : Nat :=
  ((words K q).map fun ks => sumRange K fun κ => (words L t).countP (forsCovered t (forsSigs ks sel) κ)).sum

theorem sum_map_le_map {α} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun v hv => h v (by simp [hv]))

theorem sum_map_mul_const {α} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sumMap_add {α} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sumMap_const {α} (l : List α) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem sumMap_ite_zero {α} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map fun a => if p a then c else 0).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases p a <;> simp [Nat.add_mul, Nat.add_comm]

theorem sum_map_sumRange_comm {α} (l : List α) (K : Nat) (f : α → Nat → Nat) :
    (l.map fun a => sumRange K (f a)).sum = sumRange K fun κ => (l.map fun a => f a κ).sum := by
  induction l with
  | nil => simp [sumRange, sum_map_const]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, ← sumRange_add]

/-- Leaf selections covered at a key used `c` times: at most `c^t`. -/
theorem countP_forsCovered_le (L t : Nat) (sigs : List (Nat × List Nat)) (κ : Nat) :
    (words L t).countP (forsCovered t sigs κ) ≤ ((sigs.map Prod.fst).count κ) ^ t := by
  have h : ∀ ps : List (Nat → Bool), ps.length = t → (∀ p ∈ ps, (List.range L).countP p ≤ (sigs.map Prod.fst).count κ) →
      (words L t).countP (satAll ps) ≤ ((sigs.map Prod.fst).count κ) ^ t := by
    intro ps hl hp; subst hl; exact countP_sat_words_le L _ ps hp
  refine h _ (by simp) ?_
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨j, _, rfl⟩ := hp
  exact countP_forsRevealed_le L κ j sigs

/-- **Covered FORS forgery positions.** Let `q` signatures use FORS keys drawn independently and
uniformly from `K`, with any leaf selections (even chosen after seeing all the keys), and let a
forgery position be a uniform key among `K` with a uniform leaf among `L` in each of `t` trees.
For every threshold `γ`, the position is covered with probability at most
`C(q, γ+1) / K^(γ+1) + (γ / L)^t`: either its key was used more than `γ` times, or at most `γ`
leaves of each tree are revealed under it. -/
theorem fors_cover_le (K L t q γ : Nat) (sel : List Nat → Nat → List Nat) :
    forsCoverCount K L t q sel * K ^ (γ + 1)
      ≤ K ^ (q + 1) * (choose q (γ + 1) * L ^ t + γ ^ t * K ^ (γ + 1)) := by
  have hin : ∀ ks : List Nat, ∀ κ, (words L t).countP (forsCovered t (forsSigs ks sel) κ)
      ≤ (if decide (γ + 1 ≤ ks.count κ) then L ^ t else 0) + γ ^ t := by
    intro ks κ
    have h1 := countP_forsCovered_le L t (forsSigs ks sel) κ
    rw [forsSigs_keys] at h1
    by_cases hc : γ + 1 ≤ ks.count κ
    · simp only [hc, decide_true, ↓reduceIte]
      exact Nat.le_trans (countP_le_words L t _) (Nat.le_add_right _ _)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.le_trans h1 (Nat.pow_le_pow_left (by omega) t)
  have hsum : forsCoverCount K L t q sel
      ≤ sumRange K (fun κ => occCount K q κ (γ + 1)) * L ^ t + K ^ q * (K * γ ^ t) := by
    unfold forsCoverCount
    refine Nat.le_trans (sum_map_le_map (g := fun ks => sumRange K fun κ =>
      (if decide (γ + 1 ≤ ks.count κ) then L ^ t else 0) + γ ^ t) fun ks _ => sumRange_le fun κ _ => hin ks κ) ?_
    have e1 : ∀ ks : List Nat, (sumRange K fun κ => (if decide (γ + 1 ≤ ks.count κ) then L ^ t else 0) + γ ^ t)
        = (sumRange K fun κ => if decide (γ + 1 ≤ ks.count κ) then L ^ t else 0) + K * γ ^ t := by
      intro ks; rw [sumRange_add, sumRange_const]
    simp only [e1]
    rw [sumMap_add, sumMap_const, length_words]
    refine Nat.add_le_add (Nat.le_of_eq ?_) (Nat.le_refl _)
    rw [sum_map_sumRange_comm]
    unfold sumRange
    rw [← sum_map_mul_const]
    congr 1
    refine List.map_congr_left fun κ _ => ?_
    rw [sumMap_ite_zero]
    rfl
  have hocc : sumRange K (fun κ => occCount K q κ (γ + 1)) * K ^ (γ + 1) ≤ K * (choose q (γ + 1) * K ^ q) := by
    have h3 : sumRange K (fun κ => occCount K q κ (γ + 1) * K ^ (γ + 1))
        = sumRange K (fun κ => occCount K q κ (γ + 1)) * K ^ (γ + 1) := by
      unfold sumRange; rw [sum_map_mul_const]
    rw [← h3]
    exact sumRange_le_mul fun κ hκ => occCount_le K q κ (γ + 1) hκ
  calc forsCoverCount K L t q sel * K ^ (γ + 1)
      ≤ (sumRange K (fun κ => occCount K q κ (γ + 1)) * L ^ t + K ^ q * (K * γ ^ t)) * K ^ (γ + 1) :=
        Nat.mul_le_mul_right _ hsum
    _ = sumRange K (fun κ => occCount K q κ (γ + 1)) * K ^ (γ + 1) * L ^ t
          + K ^ q * (K * γ ^ t) * K ^ (γ + 1) := by rw [Nat.add_mul]; congr 1; ac_rfl
    _ ≤ K * (choose q (γ + 1) * K ^ q) * L ^ t + K ^ q * (K * γ ^ t) * K ^ (γ + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hocc) _
    _ = K ^ (q + 1) * (choose q (γ + 1) * L ^ t + γ ^ t * K ^ (γ + 1)) := by
        rw [show K ^ (q + 1) = K ^ q * K from Nat.pow_succ .., Nat.mul_add]; congr 1 <;> ac_rfl

/-! ## leanSPHINCS (`crates/dsig-agg/src/sphincs/mod.rs`) and the XMSS key (`xmss.rs`) -/

namespace LeanSphincs

def n : Nat := 16
def hashBits : Nat := 8 * n
/-- `W`, `CHAIN_LEN`, `V`, `TARGET_SUM`. -/
def w : Nat := 2
def chainLen : Nat := 2 ^ w
def v : Nat := 64
def targetSum : Nat := 128
/-- `log2 MAX_ENCODING_ATTEMPTS`. -/
def logMaxAttempts : Nat := 32
/-- `log2 MAX_SIGNATURES_PER_KEY`: the signatures one key may make at the stated level
(`fors_forgery_covered_bits`). -/
def logMaxSignatures : Nat := 24
/-- `LAYER_HEIGHTS` (bottom first) and `H`. -/
def layerHeights : List Nat := [8, 8, 10]
def h : Nat := layerHeights.sum
/-- `FORS_TREES`, `FORS_HEIGHT`. -/
def forsTrees : Nat := 24
def forsHeight : Nat := 10
/-- `XMSS_HEIGHT` of `xmss.rs`: the bottom layer. -/
def xmssHeight : Nat := 8

/-- FORS keys, one per bottom leaf. -/
def forsKeys : Nat := 2 ^ h

/-- Digests the encoding accepts. -/
def accepted : Nat := 23195210617839120199658819909693679

/-- Tweakable-hash values under one public key: per FORS key `24` trees of `2^10` leaves and
`2^10 - 1` inner nodes and one root compression; per one-time key `v (CHAIN_LEN - 1)` chain
steps and one leaf, over the `2^26 + 2^18 + 2^10` one-time keys; and the hypertree's inner
nodes. -/
def hashValues : Nat :=
  2 ^ 26 * (forsTrees * (2 ^ forsHeight + 2 ^ forsHeight - 1) + 1)
    + (2 ^ 26 + 2 ^ 18 + 2 ^ 10) * (v * (chainLen - 1) + 1)
    + (2 ^ 18 * (2 ^ 8 - 1) + 2 ^ 10 * (2 ^ 8 - 1) + (2 ^ 10 - 1))

/-- No codeword of the leanSPHINCS encoding (also the XMSS key's) is dominated by another. -/
theorem incomparable {x y : List Nat} (hx : IsCodeword chainLen v targetSum x)
    (hy : IsCodeword chainLen v targetSum y) (hd : Dominated x y) : x = y :=
  targetSum_incomparable hx hy hd

theorem digest_space : (words chainLen v).length = 2 ^ hashBits := by
  rw [length_words]; decide

/-- Exactly `accepted` of the `2^128` digests have digit sum 128. -/
theorem accept_count : codewordCount chainLen v targetSum = accepted := by
  rw [← coeff_sumPoly]; decide +kernel

/-- The expected number of counters tried per codeword, `2^128 / accepted`, has integer part
`14670`. -/
theorem expected_attempts : accepted * 14670 ≤ 2 ^ hashBits ∧ 2 ^ hashBits < accepted * 14671 := by
  decide

/-- **All `2^32` counters fail** with probability `((2^128 - accepted) / 2^128)^(2^32)`, under
independent uniform digests; this is at most `2^-422384`. -/
theorem encoding_failure :
    (2 ^ hashBits - accepted) ^ 2 ^ logMaxAttempts * 2 ^ 422384 ≤ (2 ^ hashBits) ^ 2 ^ logMaxAttempts :=
  pow_two_pow_mul_le _ hashBits logMaxAttempts 257 422384 (by decide +kernel)

/-- The bound `2^-378193` stated at `sign_with` in `sphincs/scheme.rs` follows. -/
theorem encoding_failure_as_documented :
    (2 ^ hashBits - accepted) ^ 2 ^ logMaxAttempts * 2 ^ 378193 ≤ (2 ^ hashBits) ^ 2 ^ logMaxAttempts :=
  pow_two_pow_mul_le _ hashBits logMaxAttempts 257 378193 (by decide +kernel)

/-- The exponent is tight to one bit: the failure probability exceeds `2^-422385`. -/
theorem encoding_failure_not_below_2_422385 :
    (2 ^ hashBits) ^ 2 ^ logMaxAttempts < (2 ^ hashBits - accepted) ^ 2 ^ logMaxAttempts * 2 ^ 422385 :=
  lt_pow_two_pow_mul _ hashBits logMaxAttempts 256 422385 (by decide +kernel)

/-- Half the counters: with `2^31` attempts the documented `2^-378193` fails. -/
theorem encoding_failure_fails_at_half_the_attempts :
    (2 ^ hashBits) ^ 2 ^ (logMaxAttempts - 1)
      < (2 ^ hashBits - accepted) ^ 2 ^ (logMaxAttempts - 1) * 2 ^ 378193 :=
  lt_pow_two_pow_mul _ hashBits (logMaxAttempts - 1) 256 378193 (by decide +kernel)

theorem tweaked_target_bits (k q t : Nat) (ht : t < 2 ^ hashBits) (hk : k ≤ hashBits) (hq : q ≤ 2 ^ k) :
    hitCount (2 ^ hashBits) q (fun x => x == t) * 2 ^ (hashBits - k) ≤ (2 ^ hashBits) ^ q :=
  single_target_bits hashBits k q t ht hk hq

theorem hashValues_le : hashValues ≤ 2 ^ 42 := by decide

/-- Without address separation: `q ≤ 2^k` fresh queries hit one of the at most `hashValues`
targets in at most a `2^-(86-k)` fraction of the transcripts. -/
theorem untweaked_target_bits (k q : Nat) (target : Nat → Bool)
    (ht : (List.range (2 ^ hashBits)).countP target ≤ hashValues) (hk : k + 42 ≤ hashBits) (hq : q ≤ 2 ^ k) :
    hitCount (2 ^ hashBits) q target * 2 ^ (hashBits - (k + 42)) ≤ (2 ^ hashBits) ^ q :=
  hit_bits hashBits (k + 42) q target hk (by
    rw [Nat.pow_add]; exact Nat.mul_le_mul hq (Nat.le_trans ht hashValues_le))

theorem hashValues_not_le_2_41 : ¬ hashValues ≤ 2 ^ 41 := by decide

/-! ### FORS few-time levels

A FORS key has `forsTrees = 24` trees of `2^forsHeight = 1024` leaves. A signature reveals one
leaf per tree, so after `γ` signatures under one FORS key at most `γ` leaves of each tree are
revealed. A digest selects one leaf per tree; it is *covered* when every selected leaf is
revealed. -/

/-- **FORS coverage.** If at most `γ` leaves of each of the 24 trees are revealed, at most
`γ^24` of the `1024^24` leaf selections are covered. -/
theorem fors_covered_le (γ : Nat) (revealed : List (Nat → Bool)) (hl : revealed.length = forsTrees)
    (hr : ∀ p ∈ revealed, (List.range (2 ^ forsHeight)).countP p ≤ γ) :
    (words (2 ^ forsHeight) forsTrees).countP (satAll revealed) ≤ γ ^ forsTrees := by
  rw [← hl]; exact countP_sat_words_le _ γ revealed hr

/-- The few-time budget at the 128-bit level: `25` signatures under one FORS key. -/
def forsBudget : Nat := 25

/-- After at most 25 signatures under one FORS key, a uniform leaf selection is covered with
probability at most `2^-128`. -/
theorem fors_covered_bits (revealed : List (Nat → Bool)) (hl : revealed.length = forsTrees)
    (hr : ∀ p ∈ revealed, (List.range (2 ^ forsHeight)).countP p ≤ forsBudget) :
    (words (2 ^ forsHeight) forsTrees).countP (satAll revealed) * 2 ^ 128 ≤ (2 ^ forsHeight) ^ forsTrees :=
  Nat.le_trans (Nat.mul_le_mul_right _ (fors_covered_le forsBudget revealed hl hr)) (by decide)

/-- One more signature than the budget: 26 revealed leaves per tree cover more than a `2^-128`
fraction of the leaf selections. -/
theorem fors_covered_bits_fails_at_26 :
    (2 ^ forsHeight) ^ forsTrees
      < (words (2 ^ forsHeight) forsTrees).countP
          (satAll (List.replicate forsTrees fun x => decide (x < forsBudget + 1))) * 2 ^ 128 := by
  have h := countP_sat_words (2 ^ forsHeight) (List.replicate forsTrees fun x => decide (x < forsBudget + 1))
  rw [List.length_replicate] at h
  rw [h]; decide +kernel

/-- **FORS key load.** With the `q` signatures' FORS keys uniform and independent among the
`2^26`, and `q ≤ 2^23`, some FORS key is used more than 25 times in at most a `2^-128` fraction
of the assignments. -/
theorem fors_overload_bits (q : Nat) (hq : q ≤ 2 ^ 23) :
    loadedCount forsKeys q (forsBudget + 1) * 2 ^ 128 ≤ forsKeys ^ q := by
  have h1 := loaded_words_le_pow forsKeys q forsBudget
  have h2 : q ^ (forsBudget + 1) ≤ (2 ^ 23) ^ (forsBudget + 1) := Nat.pow_le_pow_left hq _
  exact cancel_scaled _ _ _ _ _ _ (Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)) (by decide +kernel)
    (by decide +kernel)

/-- At `2^24` signatures the sufficient condition used by `fors_overload_bits` fails. This is a
statement about that condition, not a lower bound on the overload probability. -/
theorem fors_overload_condition_fails_at_2_24 :
    ¬ (2 ^ 24) ^ (forsBudget + 1) * 2 ^ 128 ≤ forsKeys ^ forsBudget * factorial (forsBudget + 1) := by
  decide +kernel


/-- **FORS forgery positions within `2^24` signatures.** With at most `2^24` signatures, their
FORS keys uniform and independent among the `2^26`, and any leaf selections, a uniform forgery
position (key and one leaf in each of the 24 trees) is covered with probability at most
`2^-129`. This is `fors_cover_le` at threshold `24`: the key of the position was used more than
24 times with probability at most `C(q, 25) / 2^650`, and otherwise at most `(24/1024)^24` of
its leaf selections are covered. -/
theorem fors_forgery_covered_bits (q : Nat) (hq : q ≤ 2 ^ logMaxSignatures) (sel : List Nat → Nat → List Nat) :
    forsCoverCount forsKeys (2 ^ forsHeight) forsTrees q sel * 2 ^ 129
      ≤ forsKeys ^ (q + 1) * (2 ^ forsHeight) ^ forsTrees := by
  have h1 := fors_cover_le forsKeys (2 ^ forsHeight) forsTrees q 24 sel
  have hC : choose q 25 * factorial 25 ≤ (2 ^ 24) ^ 25 :=
    Nat.le_trans (choose_mul_factorial_le q 25) (Nat.pow_le_pow_left hq 25)
  have hnum : ((2 ^ 24) ^ 25 * (2 ^ forsHeight) ^ forsTrees + 24 ^ forsTrees * forsKeys ^ 25 * factorial 25) * 2 ^ 129
      ≤ forsKeys ^ 25 * (2 ^ forsHeight) ^ forsTrees * factorial 25 := by decide +kernel
  have hA : 0 < forsKeys ^ 25 * factorial 25 := by decide +kernel
  generalize forsCoverCount forsKeys (2 ^ forsHeight) forsTrees q sel = X at *
  generalize choose q 25 = C at *
  generalize factorial 25 = F at *
  generalize forsKeys ^ 25 = A at *
  generalize (2 ^ forsHeight) ^ forsTrees = B at *
  generalize forsKeys ^ (q + 1) = M at *
  change X * A ≤ M * (C * B + 24 ^ forsTrees * A) at h1
  generalize 24 ^ forsTrees = G at *
  have h2 : X * 2 ^ 129 * (A * F) ≤ M * B * (A * F) :=
    calc X * 2 ^ 129 * (A * F) = X * A * (F * 2 ^ 129) := by ac_rfl
      _ ≤ M * (C * B + G * A) * (F * 2 ^ 129) := Nat.mul_le_mul_right _ h1
      _ = M * ((C * F * B + G * A * F) * 2 ^ 129) := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
      _ ≤ M * (((2 ^ 24) ^ 25 * B + G * A * F) * 2 ^ 129) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right B hC) _))
      _ ≤ M * (A * B * F) := Nat.mul_le_mul_left _ hnum
      _ = M * B * (A * F) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h2 hA

/-- At `2^25` signatures the bound of `fors_cover_le` exceeds `2^-128` at every threshold `γ`.
This is a statement about that bound, not a lower bound on the coverage probability. -/
theorem fors_cover_bound_fails_at_2_25 :
    ∀ γ, ¬ (choose (2 ^ 25) (γ + 1) * (2 ^ forsHeight) ^ forsTrees + γ ^ forsTrees * forsKeys ^ (γ + 1)) * 2 ^ 128
        ≤ forsKeys ^ (γ + 1) * (2 ^ forsHeight) ^ forsTrees := by
  intro γ
  by_cases hγ : γ < 27
  · have h : ∀ g, g < 27 → ¬ (descFactorial (2 ^ 25) (g + 1) / factorial (g + 1) * (2 ^ forsHeight) ^ forsTrees
        + g ^ forsTrees * forsKeys ^ (g + 1)) * 2 ^ 128 ≤ forsKeys ^ (g + 1) * (2 ^ forsHeight) ^ forsTrees := by
      decide +kernel
    rw [choose_eq_div]; exact h γ hγ
  · intro hle
    have hg : 27 ^ forsTrees ≤ γ ^ forsTrees := Nat.pow_le_pow_left (by omega) _
    have hK : 0 < forsKeys ^ (γ + 1) := Nat.pow_pos (by decide)
    have h27 : (2 ^ forsHeight) ^ forsTrees < 27 ^ forsTrees * 2 ^ 128 := by decide
    have : forsKeys ^ (γ + 1) * (2 ^ forsHeight) ^ forsTrees < forsKeys ^ (γ + 1) * (γ ^ forsTrees * 2 ^ 128) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h27 (Nat.mul_le_mul_right _ hg)) hK
    have h2 : forsKeys ^ (γ + 1) * (γ ^ forsTrees * 2 ^ 128)
        ≤ (choose (2 ^ 25) (γ + 1) * (2 ^ forsHeight) ^ forsTrees + γ ^ forsTrees * forsKeys ^ (γ + 1)) * 2 ^ 128 := by
      rw [Nat.add_mul]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_add_left _ _)
    omega

/-- The stated level is within one bit of what `fors_cover_le` gives: at `2^24` signatures its
bound exceeds `2^-130` at every threshold `γ`. -/
theorem fors_forgery_bound_not_130 :
    ∀ γ, ¬ (choose (2 ^ 24) (γ + 1) * (2 ^ forsHeight) ^ forsTrees + γ ^ forsTrees * forsKeys ^ (γ + 1)) * 2 ^ 130
        ≤ forsKeys ^ (γ + 1) * (2 ^ forsHeight) ^ forsTrees := by
  intro γ
  by_cases hγ : γ < 24
  · have h : ∀ g, g < 24 → ¬ (descFactorial (2 ^ 24) (g + 1) / factorial (g + 1) * (2 ^ forsHeight) ^ forsTrees
        + g ^ forsTrees * forsKeys ^ (g + 1)) * 2 ^ 130 ≤ forsKeys ^ (g + 1) * (2 ^ forsHeight) ^ forsTrees := by
      decide +kernel
    rw [choose_eq_div]; exact h γ hγ
  · intro hle
    have hg : 24 ^ forsTrees ≤ γ ^ forsTrees := Nat.pow_le_pow_left (by omega) _
    have hK : 0 < forsKeys ^ (γ + 1) := Nat.pow_pos (by decide)
    have h24 : (2 ^ forsHeight) ^ forsTrees < 24 ^ forsTrees * 2 ^ 130 := by decide
    have : forsKeys ^ (γ + 1) * (2 ^ forsHeight) ^ forsTrees < forsKeys ^ (γ + 1) * (γ ^ forsTrees * 2 ^ 130) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h24 (Nat.mul_le_mul_right _ hg)) hK
    have h2 : forsKeys ^ (γ + 1) * (γ ^ forsTrees * 2 ^ 130)
        ≤ (choose (2 ^ 24) (γ + 1) * (2 ^ forsHeight) ^ forsTrees + γ ^ forsTrees * forsKeys ^ (γ + 1)) * 2 ^ 130 := by
      rw [Nat.add_mul]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_add_left _ _)
    omega

end LeanSphincs

/-! ## QUASI-OTS (`crates/dsig-agg/src/quasi.rs`)

Plain Winternitz at `w = 2`: the base-4 digits of the word, then the base-4 digits (most
significant first) of the checksum `sum (3 - digit)`. -/

namespace Quasi

def chainLen : Nat := 4

/-- No QUASI-OTS codeword is dominated by another, whatever the number of digits. -/
theorem incomparable {m c m' c' : List Nat}
    (hx : IsChecksumCodeword chainLen (chainLen - 1) m c)
    (hy : IsChecksumCodeword chainLen (chainLen - 1) m' c')
    (hm : Dominated m m') (hc : Dominated c c') : m = m' ∧ c = c' :=
  checksum_incomparable (by decide) hx hy hm hc

/-- Without the checksum digits the word digits alone admit a comparable pair. -/
theorem without_checksum_is_comparable :
    ∃ m m' : List Nat, (∀ d ∈ m, d ≤ chainLen - 1) ∧ (∀ d ∈ m', d ≤ chainLen - 1) ∧ Dominated m m' ∧ m ≠ m' :=
  by
    refine ⟨[0, 1, 2, 3], [1, 1, 2, 3], ?_, ?_, dominated_of_dominatedB rfl, ?_⟩
    · decide
    · decide
    · decide

end Quasi

/-- The parameter lines compared with the Rust constants. -/
def hashSigLines : List String :=
  [s!"hashsig leanxmss n={LeanXmss.n} w={LeanXmss.w} digits={LeanXmss.digits} zero={LeanXmss.zeroDigits} v={LeanXmss.v} target={LeanXmss.targetSum} height={LeanXmss.layerHeight} layers={LeanXmss.layers} accepted={LeanXmss.accepted}",
   s!"hashsig leansphincs n={LeanSphincs.n} w={LeanSphincs.w} v={LeanSphincs.v} target={LeanSphincs.targetSum} heights={LeanSphincs.layerHeights} h={LeanSphincs.h} fors={LeanSphincs.forsTrees}x{LeanSphincs.forsHeight} log_attempts={LeanSphincs.logMaxAttempts} log_signatures={LeanSphincs.logMaxSignatures} xmss_height={LeanSphincs.xmssHeight} accepted={LeanSphincs.accepted}"]

/--
info: hashsig leanxmss n=16 w=2 digits=64 zero=6 v=58 target=106 height=16 layers=2 accepted=323504418562481994618807509487594
hashsig leansphincs n=16 w=2 v=64 target=128 heights=[8, 8, 10] h=26 fors=24x10 log_attempts=32 log_signatures=24 xmss_height=8 accepted=23195210617839120199658819909693679
-/
#guard_msgs in
#eval IO.println ("\n".intercalate hashSigLines)

end Dsig.ConcreteSecurity
