import Dsig.Spine.Batch

/-!
# `Dsig.Spine.BinPcsBridge` — the round-by-round error of `BinPcs`, grinding, and the bridge to the verifier

1. **The accounting's terms (`binPcsRbrErrorPow`, `binPcsSoundnessErrorPow`).** Over a challenge
   field of `bits` bits, for a committed word with `l` list members, `K` claims and `credit`
   grinding bits credited, the round-by-round error
   `max(l (K - 1)/q, (bits - 1) l/q, 2 l/q, theta^t 2^-credit + mca_bits/q^2)` (`accounting::rbr`)
   and the interactive error `l (K - 1 + (bits - 1) + 2 w)/q + mca_bits/q^2 + theta^t 2^-credit`
   (`accounting::soundness_error`), `q = 2^bits`, `theta = agreement / 2^20`, `mca_bits` the folds'
   MCA numerator at `q` (`BinPcsShape.mcaNumAt`): `bits = 320` for `GF(2^320)`, `192` for
   `GF(2^192)`.
2. **Bridge (`binPcsSoundnessErrorPow_le_rounds_mul_rbr`).** The interactive error is at most
   `3 + wordVars` times the round-by-round error: the batching round, the ring-switch round,
   `wordVars` sum-check rounds, and the query round, which carries the folds' MCA error.
3. **`[HKKTW26]` pre-query PoW (`binPcs_pow_opening_sound`).** `powBits` bits of grinding multiply
   the interactive error by `2^-powBits` over the joint grinding words and verifier coins
   (`pow_pass_count`: exactly a `2^-b` fraction of words pass; `pow_query_product_count`: the PoW
   word and the coins are independent oracle outputs), so the accepting fraction is at most
   `binPcsSoundnessErrorPow F.bits p credit l K` for any `credit ≤ powBits` (the QROM credits
   `⌊powBits / 2⌋`, Grover).
4. **External "Prove-Your-Parent" PoW (`external_pow_zero_bits_replay`,
   `external_pow_fixed_rejects_zero_bits`, `external_pow_fixed_binds_header`).** If `ext` is
   absorbed only when `powBits > 0`, a `powBits = 0` proof's challenges do not depend on the
   header, so one proof verifies under every header; the deployed verifier rejects
   `external_pow.is_some() && powBits = 0` and otherwise binds the header injectively.
-/

namespace Dsig.Spine

set_option autoImplicit false

open Dsig.ConcreteSecurity

section Bridge

set_option exponentiation.threshold 1024
set_option maxRecDepth 200000

/-- Per-round round-by-round error over a challenge field of `bits` bits with the query round
credited `credit` bits of grinding, for a committed word with `l` list members and `numClaims`
claims (`accounting::rbr`): `max(l (K - 1)/q, (bits - 1) l/q, 2 l/q, theta^t 2^-credit + mca_bits/q^2)`,
`q = 2^bits`. -/
def binPcsRbrErrorPow (bits : Nat) (p : BinPcsShape) (credit l numClaims : Nat) : Frac :=
  let tBatch : Frac := ⟨l * (numClaims - 1), binPcsFieldSize bits, binPcsFieldSize_pos bits⟩
  let tAlpha : Frac := ⟨(bits - 1) * l, binPcsFieldSize bits, binPcsFieldSize_pos bits⟩
  let tSc : Frac := ⟨2 * l, binPcsFieldSize bits, binPcsFieldSize_pos bits⟩
  let tQueryMca : Frac := binPcsQueryTerm p * Frac.twoNeg credit +
    ⟨p.mcaNumAt bits, 2 ^ (2 * bits), Nat.two_pow_pos (2 * bits)⟩
  Frac.max (Frac.max tBatch tAlpha) (Frac.max tSc tQueryMca)

/-- The interactive error over a challenge field of `bits` bits with `credit` bits of grinding
(`accounting::soundness_error`): `l (K - 1 + (bits - 1) + 2 w)/q + mca_bits/q^2 + theta^t 2^-credit`. -/
def binPcsSoundnessErrorPow (bits : Nat) (p : BinPcsShape) (credit l numClaims : Nat) : Frac :=
  ⟨l * (numClaims - 1 + (bits - 1) + 2 * p.wordVars), 2 ^ bits, Nat.two_pow_pos bits⟩ +
    ⟨p.mcaNumAt bits, 2 ^ (2 * bits), Nat.two_pow_pos (2 * bits)⟩ + binPcsQueryTerm p * Frac.twoNeg credit

private theorem frac_same_den_le {a b d : Nat} (hd : 0 < d) (h : a ≤ b) :
    (⟨a, d, hd⟩ : Frac) ≤ ⟨b, d, hd⟩ :=
  Nat.mul_le_mul_right d h

/-- `binPcsRbrErrorPow` is monotone in the list size and the number of claims. -/
theorem binPcsRbrErrorPow_mono (bits : Nat) (p : BinPcsShape) (credit : Nat) {l₁ l₂ K₁ K₂ : Nat}
    (hl : l₁ ≤ l₂) (hK : K₁ ≤ K₂) :
    binPcsRbrErrorPow bits p credit l₁ K₁ ≤ binPcsRbrErrorPow bits p credit l₂ K₂ := by
  refine Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr
    ⟨Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨?_, ?_⟩,
     Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact Frac.le_trans (frac_same_den_le _ (Nat.mul_le_mul hl (Nat.sub_le_sub_right hK 1)))
      (Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _))
  · exact Frac.le_trans (frac_same_den_le _ (Nat.mul_le_mul_left (bits - 1) hl))
      (Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _))
  · exact Frac.le_trans (frac_same_den_le _ (Nat.mul_le_mul_left 2 hl))
      (Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_right _ _))
  · exact Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _)

/-- **Bridge (`binPcsSoundnessErrorPow_le_rounds_mul_rbr`).** The interactive error is at most
`3 + wordVars` times the round-by-round error: one batching round, one ring-switch round,
`wordVars` sum-check rounds, and the query round with the folds' MCA error. -/
theorem binPcsSoundnessErrorPow_le_rounds_mul_rbr (bits : Nat) (p : BinPcsShape) (credit l K : Nat) :
    binPcsSoundnessErrorPow bits p credit l K ≤
      (⟨3 + p.wordVars, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow bits p credit l K := by
  have h1 : (⟨l * (K - 1), binPcsFieldSize bits, binPcsFieldSize_pos bits⟩ : Frac) ≤
      binPcsRbrErrorPow bits p credit l K :=
    Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _)
  have h2 : (⟨(bits - 1) * l, binPcsFieldSize bits, binPcsFieldSize_pos bits⟩ : Frac) ≤
      binPcsRbrErrorPow bits p credit l K :=
    Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)
  have h3 : (⟨2 * l, binPcsFieldSize bits, binPcsFieldSize_pos bits⟩ : Frac) ≤
      binPcsRbrErrorPow bits p credit l K :=
    Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_right _ _)
  have h4 : binPcsQueryTerm p * Frac.twoNeg credit +
      ⟨p.mcaNumAt bits, 2 ^ (2 * bits), Nat.two_pow_pos (2 * bits)⟩ ≤ binPcsRbrErrorPow bits p credit l K :=
    Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _)
  generalize binPcsRbrErrorPow bits p credit l K = e at h1 h2 h3 h4 ⊢
  have hdef : binPcsSoundnessErrorPow bits p credit l K =
      (⟨l * (K - 1 + (bits - 1) + 2 * p.wordVars), 2 ^ bits, Nat.two_pow_pos bits⟩ : Frac) +
        ⟨p.mcaNumAt bits, 2 ^ (2 * bits), Nat.two_pow_pos (2 * bits)⟩ +
        binPcsQueryTerm p * Frac.twoNeg credit := rfl
  rw [hdef]
  generalize binPcsQueryTerm p * Frac.twoNeg credit = a at h4 ⊢
  obtain ⟨en, ed, hed⟩ := e
  obtain ⟨an, ad, had⟩ := a
  rw [Frac.le_def] at h1 h2 h3 h4 ⊢
  simp only [binPcsFieldSize] at h1 h2 h3
  show ((l * (K - 1 + (bits - 1) + 2 * p.wordVars) * 2 ^ (2 * bits) + p.mcaNumAt bits * 2 ^ bits) * ad +
      an * (2 ^ bits * 2 ^ (2 * bits))) * (1 * ed) ≤
    (3 + p.wordVars) * en * (2 ^ bits * 2 ^ (2 * bits) * ad)
  change (an * 2 ^ (2 * bits) + p.mcaNumAt bits * ad) * ed ≤ en * (ad * 2 ^ (2 * bits)) at h4
  generalize (2 : Nat) ^ (2 * bits) = Q2 at h4 ⊢
  generalize (2 : Nat) ^ bits = Q at h1 h2 h3 h4 ⊢
  generalize p.wordVars = w
  generalize p.mcaNumAt bits = mca at h4 ⊢
  generalize bits - 1 = b1 at h2 ⊢
  have k1 := Nat.mul_le_mul_right (Q2 * ad) h1
  have k2 := Nat.mul_le_mul_right (Q2 * ad) h2
  have k3 := Nat.mul_le_mul_right (Q2 * ad) (Nat.mul_le_mul_left w h3)
  have k4 := Nat.mul_le_mul_left Q h4
  calc ((l * (K - 1 + b1 + 2 * w) * Q2 + mca * Q) * ad + an * (Q * Q2)) * (1 * ed)
      = l * (K - 1) * ed * (Q2 * ad) + b1 * l * ed * (Q2 * ad) + w * (2 * l * ed) * (Q2 * ad) +
          Q * ((an * Q2 + mca * ad) * ed) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; ac_rfl
    _ ≤ en * Q * (Q2 * ad) + en * Q * (Q2 * ad) + w * (en * Q) * (Q2 * ad) + Q * (en * (ad * Q2)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add k1 k2) k3) k4
    _ = (1 + 1 + 1 + w) * en * (Q * Q2 * ad) := by
        simp only [Nat.add_mul, Nat.one_mul]; ac_rfl

/-- At most `256` rounds of error `≤ 2^-(k + 8)` each sum to at most `2^-k`. -/
theorem rounds_mul_twoNeg (c k : Nat) (hc : c ≤ 256) (e : Frac) (he : e ≤ Frac.twoNeg (k + 8)) :
    (⟨c, 1, Nat.one_pos⟩ : Frac) * e ≤ Frac.twoNeg k := by
  obtain ⟨en, ed, hed⟩ := e
  rw [Frac.le_def] at he ⊢
  simp only [Frac.twoNeg] at he ⊢
  show c * en * 2 ^ k ≤ 1 * (1 * ed)
  have : en * 2 ^ (k + 8) ≤ ed := by simpa using he
  rw [Nat.pow_add] at this
  have hc' : c * en * 2 ^ k ≤ 2 ^ 8 * en * 2 ^ k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using hc))
  grind

end Bridge

/-! ## `[HKKTW26]` pre-query proof-of-work grinding -/

section Pow

set_option exponentiation.threshold 1024
set_option maxRecDepth 200000

/-! ### Exact counting: a `2^-b` fraction of oracle words pass, independently of the queries -/

theorem range_mul_succ (N M : Nat) :
    List.range ((N + 1) * M) = List.range (N * M) ++ (List.range M).map (N * M + ·) := by
  rw [Nat.succ_mul, List.range_add]

theorem filter_offset_count (N M : Nat) (hM : 0 < M) :
    (((List.range M).map (N * M + ·)).filter fun w => w % M == 0).length = 1 := by
  rw [List.filter_map, List.length_map]
  have hp : ((fun w => w % M == 0) ∘ (N * M + ·)) = fun i => i % M == 0 := by
    funext i; simp [Function.comp, Nat.mul_comm N M, Nat.add_mul_mod_self_left]
  rw [hp]
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [List.range_succ_eq_map, List.filter_cons]
  simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte, List.length_cons, List.filter_map,
    List.length_map]
  have : ((List.range M').filter ((fun i => i % (M' + 1) == 0) ∘ Nat.succ)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Function.comp, beq_iff_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [this]; rfl

/-- **`pow_pass_count`.** Among the `N · 2^b` words `w`, exactly `N` satisfy `w mod 2^b = 0`
(`(w & (2^b - 1)) == 0` in `pcs.rs`): a uniformly random oracle word passes with probability
exactly `2^-b`. -/
theorem pow_pass_count (N b : Nat) :
    ((List.range (N * 2 ^ b)).filter fun w => w % 2 ^ b == 0).length = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range_mul_succ, List.filter_append, List.length_append, ih,
      filter_offset_count N (2 ^ b) (Nat.two_pow_pos b)]

/-- **`pow_query_product_count`.** The PoW word and the query coins are independent oracle
outputs: the coin pairs on which BOTH the PoW check passes AND the query phase accepts number
exactly `#powPass · #queryAccept`, so the query-round error is multiplied by the PoW pass rate. -/
theorem pow_query_product_count {A B : Type} (Sw : List A) (Sq : List B) (powOk : A → Bool)
    (qAcc : B → Bool) :
    ((coinPairs Sw Sq).filter fun c => powOk c.1 && qAcc c.2).length =
      (Sw.filter powOk).length * (Sq.filter qAcc).length := by
  unfold coinPairs
  induction Sw with
  | nil => simp
  | cons a Sw ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
    rw [List.filter_map, List.length_map]
    cases h : powOk a
    · have e : (Sq.filter ((fun c : A × B => powOk c.1 && qAcc c.2) ∘ fun b => (a, b))) = [] :=
        List.filter_eq_nil_iff.mpr fun b _ => by simp [Function.comp, h]
      rw [e]; simp [h]
    · have e : (Sq.filter ((fun c : A × B => powOk c.1 && qAcc c.2) ∘ fun b => (a, b))) =
          Sq.filter qAcc := List.filter_congr fun b _ => by simp [Function.comp, h]
      rw [e]; simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, Nat.succ_mul]; omega

/-! ### The opening with grinding, tied to the verifier -/

section PowOpening

open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

private theorem frac_ofDiv_pow_scale (N P m L : Nat) (hN : 0 < N) (hP : 0 < P) (hL : 0 < L) :
    Frac.ofDiv (N * m) ((N * P) * L) ≤ ⟨1, P, hP⟩ * Frac.ofDiv m L := by
  have hTotPos : 0 < (N * P) * L := Nat.mul_pos (Nat.mul_pos hN hP) hL
  have hdiv1 : Frac.ofDiv (N * m) ((N * P) * L) = ⟨N * m, (N * P) * L, hTotPos⟩ := by
    unfold Frac.ofDiv; split
    · rfl
    · next h => exact absurd hTotPos h
  have hdiv2 : Frac.ofDiv m L = ⟨m, L, hL⟩ := by
    unfold Frac.ofDiv; split
    · rfl
    · next h => exact absurd hL h
  rw [hdiv1, hdiv2, Frac.le_def]
  show (N * m) * (P * L) ≤ (1 * m) * ((N * P) * L)
  rw [Nat.one_mul]
  exact Nat.le_of_eq (by ac_rfl)

/-- Grinding of `b` bits scales the whole interactive error by `2^-b`; crediting only `c ≤ b` of
them to the query term is weaker. -/
private theorem twoNeg_mul_binPcsSoundnessError_le (bits : Nat) (p : BinPcsShape) {b c : Nat}
    (hcb : c ≤ b) (l K : Nat) :
    Frac.twoNeg b * binPcsSoundnessError bits p l K ≤ binPcsSoundnessErrorPow bits p c l K := by
  unfold binPcsSoundnessError binPcsSoundnessErrorPow
  let poly : Frac := (⟨l * (K - 1 + (bits - 1) + 2 * p.wordVars), 2 ^ bits, Nat.two_pow_pos bits⟩ : Frac) +
    ⟨p.mcaNumAt bits, 2 ^ (2 * bits), Nat.two_pow_pos (2 * bits)⟩
  let qterm : Frac := binPcsQueryTerm p
  change Frac.twoNeg b * (poly + qterm) ≤ poly + qterm * Frac.twoNeg c
  obtain ⟨pn, pd, hpd⟩ := poly
  obtain ⟨qn, qd, hqd⟩ := qterm
  rw [Frac.le_def]
  simp only [Frac.twoNeg]
  change (1 * (pn * qd + qn * pd)) * (pd * (qd * 2 ^ c)) ≤
    (pn * (qd * 2 ^ c) + (qn * 1) * pd) * (2 ^ b * (pd * qd))
  have hCB : 2 ^ c ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hcb
  have hB : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize (2 : Nat) ^ b = B at hCB hB ⊢
  generalize (2 : Nat) ^ c = C at hCB ⊢
  have hC : C ≤ C * B := by simpa using Nat.mul_le_mul_left C hB
  calc (1 * (pn * qd + qn * pd)) * (pd * (qd * C))
      = (pn * qd * pd * qd) * C + (qn * pd * pd * qd) * C := by
        simp only [Nat.one_mul, Nat.add_mul]; ac_rfl
    _ ≤ (pn * qd * pd * qd) * (C * B) + (qn * pd * pd * qd) * B :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hC) (Nat.mul_le_mul_left _ hCB)
    _ = (pn * (qd * C) + (qn * 1) * pd) * (B * (pd * qd)) := by
        simp only [Nat.mul_one, Nat.add_mul]; ac_rfl

/-- **`binPcs_pow_opening_sound`.** `binPcs_opening_sound` with `powBits` bits of pre-query
grinding, over any challenge field `F`, at any shape `p` and list `members`: over the joint space of
`N · 2^powBits` oracle words (`0 < N`) and the verifier's coins, the words that pass the grinding
check (`pow_pass_count`) and the coins on which `binPcsVerifyAt` accepts are independent
(`pow_query_product_count`), so the accepting fraction is at most
`binPcsSoundnessErrorPow F.bits p credit members.length K` for any `credit ≤ powBits`. -/
theorem binPcs_pow_opening_sound (F : ChallengeField) (p : BinPcsShape) (powBits credit : Nat)
    (hcredit : credit ≤ powBits) (N : Nat) (hN : 0 < N) (claims : List (Claim F.E))
    (wc : Option (WordClaimOn F.E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) →
      UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E →
      List Nat → Bool)
    (merkleCollision : Prop) (members : List (BinPcsMember F))
    (hhonest : ∀ m ∈ members, m.Honest p claims wc finalEval wEval)
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound F p (baseFoldAccepts η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (hfalse : ∀ m ∈ members, (∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) ∨
      ∃ w ∈ wc, w.2 ≠ wordTrue m.wTable w.1)
    (hnocoll : ¬ merkleCollision) :
    let S := F.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let Sw := List.range (N * 2 ^ powBits)
    let AllCoinsPow := coinPairs Sw AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ powBits == 0) &&
      binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤
      binPcsSoundnessErrorPow F.bits p credit members.length (claims.length + wordCount wc) := by
  intro S AllCoins Sw AllCoinsPow accPow
  have hsound := binPcs_opening_sound F p claims wc hclLen laneEvals ringP finalOf finalEval wEval
    baseFoldAccepts merkleCollision members hhonest hbf hfalse hnocoll
  let qAcc := fun c : (F.E × F.E) × (List (F.E × F.E) × List Nat) =>
    binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
      c.1.1 c.1.2 c.2.1 c.2.2
  have hprod : accPow.length = N * (AllCoins.filter qAcc).length := by
    have h1 := pow_query_product_count Sw AllCoins (fun w => w % 2 ^ powBits == 0) qAcc
    have h2 := pow_pass_count N powBits
    simpa [accPow, AllCoinsPow, Sw, h2] using h1
  have hlen : AllCoinsPow.length = (N * 2 ^ powBits) * AllCoins.length := by
    simp [AllCoinsPow, Sw, length_coinPairs]
  have hApos : 0 < AllCoins.length := by
    change 0 < (coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))).length
    rw [length_coinPairs, length_coinPairs, length_coinPairs, length_tuples_eq, length_words,
      length_coinPairs]
    have hSlen : S.length = 2 ^ F.bits := F.length_elems
    rw [hSlen]
    have hQpos : 0 < 2 ^ F.bits := Nat.two_pow_pos F.bits
    have hfib : 0 < p.numFibers ^ p.queries := Nat.pow_pos (Nat.two_pow_pos _)
    exact Nat.mul_pos (Nat.mul_pos hQpos hQpos)
      (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hQpos hQpos)) hfib)
  have hfrac : Frac.ofDiv accPow.length AllCoinsPow.length ≤
      Frac.twoNeg powBits * Frac.ofDiv (AllCoins.filter qAcc).length AllCoins.length := by
    rw [hprod, hlen]
    exact frac_ofDiv_pow_scale N (2 ^ powBits) (AllCoins.filter qAcc).length AllCoins.length
      hN (Nat.two_pow_pos _) hApos
  have hstep1 : Frac.twoNeg powBits * Frac.ofDiv (AllCoins.filter qAcc).length AllCoins.length ≤
      Frac.twoNeg powBits * binPcsSoundnessError F.bits p members.length (claims.length + wordCount wc) :=
    frac_mul_le_mul (Frac.le_refl _) hsound
  exact Frac.le_trans hfrac (Frac.le_trans hstep1
    (twoNeg_mul_binPcsSoundnessError_le F.bits p hcredit members.length (claims.length + wordCount wc)))

end PowOpening

/-! ### External ("Prove-Your-Parent") PoW header binding -/

/-- Transcript state after the PoW phase (`pcs.rs` `verify_inner`) for a transcript `st` and an
optional external PoW header `ext`. `fixed = true` is the deployed verifier
(`external_pow.is_some() && pow_bits == 0` is rejected, otherwise `ext` is absorbed);
`fixed = false` is the pre-fix verifier, which absorbed `ext` only when `pow_bits > 0`.
`none` means rejection. Query challenges are a function of this state. -/
def extPowState (fixed : Bool) (powBits : Nat) (st : List Nat) : Option (List Nat) → Option (List Nat)
  | none => some st
  | some e => if powBits = 0 then (if fixed then none else some st) else some (st ++ e)

/-- **Cross-header replay without the fix (`external_pow_zero_bits_replay`).** With
`powBits = 0`, the pre-fix verifier's state, hence every query challenge and the accept decision,
is identical for any two headers: a proof made for one parent header verifies under every other. -/
theorem external_pow_zero_bits_replay (st e₁ e₂ : List Nat) :
    extPowState false 0 st (some e₁) = extPowState false 0 st (some e₂) ∧
      (e₁ ≠ e₂ → ∃ s, extPowState false 0 st (some e₁) = some s ∧
        extPowState false 0 st (some e₂) = some s) := by
  refine ⟨rfl, fun _ => ⟨st, rfl, rfl⟩⟩

/-- The deployed verifier rejects an external header when `powBits = 0`. -/
theorem external_pow_fixed_rejects_zero_bits (st e : List Nat) :
    extPowState true 0 st (some e) = none := rfl

/-- **Header binding (`external_pow_fixed_binds_header`).** With `powBits > 0` the deployed
verifier's post-PoW state determines the header: two headers giving the same state are equal, so
(for an injective oracle) distinct headers get distinct challenges. -/
theorem external_pow_fixed_binds_header (powBits : Nat) (hb : 0 < powBits) (st e₁ e₂ : List Nat)
    (h : extPowState true powBits st (some e₁) = extPowState true powBits st (some e₂)) :
    e₁ = e₂ := by
  simp only [extPowState, Nat.pos_iff_ne_zero.mp hb, ↓reduceIte, Option.some.injEq] at h
  exact List.append_cancel_left h

end Pow

/--
info: [IACR-AUDIT PASS] Dsig.Spine.binPcsSoundnessErrorPow_le_rounds_mul_rbr | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.binPcsRbrErrorPow_mono | axioms: std | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_pow_opening_sound | axioms: std | vacuity: clean | prop_hyps: 7 | pred_hyps: [Dsig.BinField.Irreducible, Dsig.Compiler.SlabSum.order, Dsig.Spine.BinPcsMember.Honest, Dsig.Spine.BinPcsMember.trueFinal, Dsig.Spine.BinPcsMember.wTable, Dsig.Spine.BinPcsShape.wordVars, Dsig.Spine.CWYZ26_AffineBaseFoldSound, Dsig.Spine.Claim.Holds, Dsig.Spine.IntMulExponent.HasOrder, Dsig.Spine.committedBitTable, Dsig.Spine.wordTrue, param:baseFoldAccepts, param:merkleCollision, struct:Dsig.BinField.ChallengeField, struct:Dsig.BinField.Modulus]
[IACR-AUDIT PASS] Dsig.Spine.pow_pass_count | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.pow_query_product_count | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.external_pow_zero_bits_replay | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.external_pow_fixed_binds_header | axioms: std | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Spine.extPowState]
-/
#guard_msgs in
#audit_iacr_theorems [
  binPcsSoundnessErrorPow_le_rounds_mul_rbr,
  binPcsRbrErrorPow_mono,
  binPcs_pow_opening_sound,
  pow_pass_count,
  pow_query_product_count,
  external_pow_zero_bits_replay,
  external_pow_fixed_binds_header
]

end Dsig.Spine
