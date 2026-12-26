-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirRbr
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Crypto.WhirProtocolSound` — the WHIR protocol's round-by-round error is the calculator's

`Dsig.Crypto.WhirRbr` gives the protocol of `Dsig.Crypto.WhirProtocol` (`whirVerifyAt`) a
round-by-round state function whose count of challenges per phase is `bad`. This module compares
those counts with the terms `Dsig.ConcreteSecurity.Whir.termsWith` charges, phase by phase:

* `AtMost b n t`: `b` of `n` challenges is at most the fraction `t`. `query_atMost`, `fold_atMost`,
  `gamma0_atMost`, `gamma_atMost`, `ood_atMost`, `mask_atMost`: each kind of phase against its term.
* `Linked s P an`: the calculator's schedule `s` describes the protocol's parameters `P`, round `i`
  held to `an.Dk i · 2^fold` coefficients (the dimensions the verifier enforces).
  `Fits s rs an`: the code bounds of the analysis are at most the proximity parameters `rs`.
* `bad_le_terms`: under `Prox`, `Linked` and `Fits`, when every term of `termsWith s rs` is at most
  `eps`, every phase of the protocol has at most an `eps` fraction of challenges that can make a
  run live. `whir_rbr_le`: the same as the error `rbrRoundError` of the state function `whirRbr`.
  This is what `ACFY24_Thm5_2_RbrTerms` and `ProofOfWork_RbrTerms_AsAnalysed` assume of the
  uninterpreted `Unmodelled.rbr`, proved of the protocol, with and without proof of work.
* `whir_rbr_checked`: for a schedule that passes `check`, every phase's count times `2^264` is at
  most its number of challenges. `protocolRbr`, the largest of the phases' fractions, is at most
  `budget (kBound s)` (`protocolRbr_le_budget`).
* `protocol_qrom_le` bounds the frequency of false acceptance or hash failure in a measured
  experiment. It uses the explicit external transform hypothesis on hash failures and state
  transitions. `protocol_qrom_envelope_le` and `protocol_rom_le` are separate accounting
  corollaries for external error functions dominated as specified.
* `anOf s rs`: the analysis the calculator's parameters name (agreement above `theta n`, list size
  `list`, at most `err* |E|` excluded challenges); `fits_anOf`.

The round-by-round analysis assumes `Prox`'s statements about Reed–Solomon codes: a list bound per round
(`ListBound`), a bound on the challenges without mutual agreement of two words per folded code
(`LineMcaBound`), and for the zero-knowledge mask the pair list bound and the mask line's bound.
-/

namespace Dsig.Crypto.Whir

open Dsig.Piop
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir
open Dsig.Crypto.LiftWhir (tuples length_tuples)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Counts against fractions -/

/-- `b` of `n` challenges is at most the fraction `t`. -/
def AtMost (b n : Nat) (t : Frac) : Prop := b * t.den ≤ t.num * n

/-- Queries and final queries: `(A - 1)^t` of `2^g N^t`, against `theta^t 2^-g`. -/
theorem query_atMost (A N t g : Nat) (theta : Frac) (h : (A - 1) * theta.den ≤ theta.num * N) :
    AtMost ((A - 1) ^ t) (2 ^ g * N ^ t) (theta ^ t * Frac.twoNeg g) := by
  show (A - 1) ^ t * (theta.den ^ t * 2 ^ g) ≤ theta.num ^ t * 1 * (2 ^ g * N ^ t)
  have hp := Nat.pow_le_pow_left h t
  rw [Nat.mul_pow, Nat.mul_pow] at hp
  calc (A - 1) ^ t * (theta.den ^ t * 2 ^ g) = (A - 1) ^ t * theta.den ^ t * 2 ^ g := by ac_rfl
    _ ≤ theta.num ^ t * N ^ t * 2 ^ g := Nat.mul_le_mul_right _ hp
    _ = theta.num ^ t * 1 * (2 ^ g * N ^ t) := by rw [Nat.mul_one]; ac_rfl

/-- A sum-check variable: `e + 2 l` of `|E|`, against `3 l / |E| + err*`. -/
theorem fold_atMost (e l : Nat) (mca : Frac) (he : e * mca.den ≤ mca.num * fieldE) :
    AtMost (e + 2 * l) fieldE (overE (3 * l) + mca) := by
  show (e + 2 * l) * (fieldE * mca.den) ≤ (3 * l * mca.den + mca.num * fieldE) * fieldE
  have h1 : e * (fieldE * mca.den) ≤ mca.num * fieldE * fieldE := by
    calc e * (fieldE * mca.den) = e * mca.den * fieldE := by ac_rfl
      _ ≤ mca.num * fieldE * fieldE := Nat.mul_le_mul_right _ he
  have h2 : 2 * l * (fieldE * mca.den) ≤ 3 * l * mca.den * fieldE := by
    calc 2 * l * (fieldE * mca.den) = 2 * l * mca.den * fieldE := by ac_rfl
      _ ≤ 3 * l * mca.den * fieldE :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- The claims' combination: `l (maxClaims + ood0)` of `|E|` is the combination term. -/
theorem gamma0_atMost (l ood0 : Nat) : AtMost (l * (maxClaims + ood0)) fieldE (combineTerm l ood0) :=
  Nat.le_refl _

/-- The new constraints' combination: `l' (s + t)` of `|E|`, against the shift term. -/
theorem gamma_atMost (l s t : Nat) (query : Frac) :
    AtMost (l * (s + t)) fieldE (query + overE (l * (t + s + 1))) := by
  show l * (s + t) * (query.den * fieldE) ≤ (query.num * fieldE + l * (t + s + 1) * query.den) * fieldE
  have h : l * (s + t) * (query.den * fieldE) ≤ l * (t + s + 1) * query.den * fieldE := by
    calc l * (s + t) * (query.den * fieldE) = l * (s + t) * query.den * fieldE := by ac_rfl
      _ ≤ l * (t + s + 1) * query.den * fieldE :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  rw [Nat.add_mul]
  omega

/-- Out-of-domain points: `l (l - 1) / 2 · (D - 1)^s` of `|E|^s`, against `l^2 / 2 · (D / |E|)^s`. -/
theorem ood_atMost (l D s : Nat) : AtMost (l * (l - 1) / 2 * (D - 1) ^ s) (fieldE ^ s) (oodTerm l D s) := by
  unfold oodTerm
  split
  · rename_i hl
    have hz : l * (l - 1) / 2 = 0 := by
      have : l * (l - 1) = 0 := by
        rcases Nat.lt_or_ge l 1 with h | h
        · have : l = 0 := by omega
          rw [this]
        · have : l = 1 := by omega
          rw [this]
      rw [this]
    show l * (l - 1) / 2 * (D - 1) ^ s * 1 ≤ 0 * fieldE ^ s
    rw [hz]; simp
  · show l * (l - 1) / 2 * (D - 1) ^ s * (2 * fieldE ^ s) ≤ l ^ 2 * D ^ s * fieldE ^ s
    have h1 : l * (l - 1) / 2 * 2 ≤ l ^ 2 := by
      have : l * (l - 1) ≤ l ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have h2 : (D - 1) ^ s ≤ D ^ s := Nat.pow_le_pow_left (Nat.sub_le _ _) s
    calc l * (l - 1) / 2 * (D - 1) ^ s * (2 * fieldE ^ s)
        = (l * (l - 1) / 2 * 2) * (D - 1) ^ s * fieldE ^ s := by ac_rfl
      _ ≤ l ^ 2 * D ^ s * fieldE ^ s := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

/-- The mask line: `e + l_pairs` of `|E|`, against `err* + (l + 1) / |E|`, when the pairs' list is
at most the round's list and one. -/
theorem mask_atMost (e lP l : Nat) (mca : Frac) (he : e * mca.den ≤ mca.num * fieldE) (hl : lP ≤ l + 1) :
    AtMost (e + lP) fieldE (mca + overE (l + 1)) := by
  show (e + lP) * (mca.den * fieldE) ≤ (mca.num * fieldE + (l + 1) * mca.den) * fieldE
  have h1 : e * (mca.den * fieldE) ≤ mca.num * fieldE * fieldE := by
    calc e * (mca.den * fieldE) = e * mca.den * fieldE := by ac_rfl
      _ ≤ mca.num * fieldE * fieldE := Nat.mul_le_mul_right _ he
  have h2 : lP * (mca.den * fieldE) ≤ (l + 1) * mca.den * fieldE := by
    calc lP * (mca.den * fieldE) = lP * mca.den * fieldE := by ac_rfl
      _ ≤ (l + 1) * mca.den * fieldE := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
  rw [Nat.add_mul, Nat.add_mul]
  omega


theorem AtMost.mono {b n : Nat} {t u : Frac} (h : AtMost b n t) (htu : t ≤ u) : AtMost b n u := by
  unfold AtMost at *
  rw [Frac.le_def] at htu
  apply Nat.le_of_mul_le_mul_right _ t.pos
  calc b * u.den * t.den = b * t.den * u.den := by ac_rfl
    _ ≤ t.num * n * u.den := Nat.mul_le_mul_right _ h
    _ = t.num * u.den * n := by ac_rfl
    _ ≤ u.num * t.den * n := Nat.mul_le_mul_right _ htu
    _ = u.num * n * t.den := by ac_rfl

theorem AtMost.of_le {b b' n : Nat} {t : Frac} (h : AtMost b n t) (hb : b' ≤ b) : AtMost b' n t :=
  Nat.le_trans (Nat.mul_le_mul_right _ hb) h

theorem AtMost.zero (n : Nat) (t : Frac) : AtMost 0 n t := by
  unfold AtMost; rw [Nat.zero_mul]; exact Nat.zero_le _

theorem frac_le_add_right (a c : Frac) : a ≤ a + c := by
  rw [Frac.le_def]
  show a.num * (a.den * c.den) ≤ (a.num * c.den + c.num * a.den) * a.den
  rw [Nat.add_mul]
  calc a.num * (a.den * c.den) = a.num * c.den * a.den := by ac_rfl
    _ ≤ _ := Nat.le_add_right _ _

/-! ## The calculator's terms, by round -/

/-- A round of the calculator's schedule. -/
abbrev CRound := Dsig.ConcreteSecurity.Whir.Round

/-- The terms of round `i` are among `roundsTerms`: a fold term when the round folds, the mask
term in the first round of a zero-knowledge schedule, the out-of-domain and shift terms before the
last round, the final term in the last. -/
theorem mem_roundsTerms (zk : Bool) (g : Nat) :
    ∀ (l : List (CRound × Rad)) (first : Bool) (i : Nat) (p : CRound × Rad), l[i]? = some p →
      (1 ≤ p.1.fold → foldTerm p.2 ∈ roundsTerms zk g first l)
      ∧ (zk = true → first = true → i = 0 → maskTerm p.2 ∈ roundsTerms zk g first l)
      ∧ (∀ q, l[i + 1]? = some q →
          oodTerm q.2.list q.1.dim p.1.oodNext ∈ roundsTerms zk g first l
            ∧ shiftTerm p.2 p.1 q.2.list g ∈ roundsTerms zk g first l)
      ∧ (l[i + 1]? = none → finalTerm p.2 p.1 g ∈ roundsTerms zk g first l)
  | [], _, _, _, h => by simp at h
  | [p0], first, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [roundsTerms]
    refine ⟨fun hk => ?_, fun hz hf _ => ?_, fun q hq => by simp at hq, fun _ => ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (by simp [hz, hf]))
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | [p0], first, i + 1, p, h => by simp at h
  | p0 :: q0 :: rest, first, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [roundsTerms]
    refine ⟨fun hk => ?_, fun hz hf _ => ?_, fun q hq => ?_, fun hn => by simp at hn⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_replicate.mpr ⟨by omega, rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp [hz, hf])))
    · simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (by simp)),
        List.mem_append_left _ (List.mem_append_right _ (by simp))⟩
  | p0 :: q0 :: rest, first, i + 1, p, h => by
    have ih := mem_roundsTerms zk g (q0 :: rest) false i p (by simpa using h)
    rw [roundsTerms]
    refine ⟨fun hk => List.mem_append_right _ (ih.1 hk), fun _ _ hi => absurd hi (by omega),
      fun q hq => ?_, fun hn => List.mem_append_right _ (ih.2.2.2 (by simpa using hn))⟩
    have h2 := ih.2.2.1 q (by simpa using hq)
    exact ⟨List.mem_append_right _ h2.1, List.mem_append_right _ h2.2⟩

/-- The terms of a schedule with a first round: the committed word's out-of-domain term, the
claims' combination, then the rounds'. -/
theorem termsWith_cons (s : Schedule) (rs : List Rad) (p : CRound × Rad) (rest : List (CRound × Rad))
    (h : s.rounds.zip rs = p :: rest) :
    termsWith s rs = [oodTerm p.2.list p.1.dim s.ood0, combineTerm p.2.list s.ood0]
      ++ roundsTerms s.zk s.grind true (p :: rest) := by
  simp only [termsWith, h]

/-! ## The protocol's phases, by round -/

theorem mem_roundScript {zk : Bool} {last i k : Nat} {ph : Phase} (h : ph ∈ roundScript zk last i k) :
    (ph = .fold i ∧ 1 ≤ k) ∨ (ph = .mask ∧ zk = true ∧ i = 0)
      ∨ (i < last ∧ (ph = .ood i ∨ ph = .query i ∨ ph = .gamma i)) ∨ (¬ i < last ∧ ph = .final i) := by
  unfold roundScript at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hk, rfl⟩ := List.mem_replicate.mp h
      exact Or.inl ⟨rfl, by omega⟩
    · by_cases hc : (zk && i == 0) = true
      · simp only [hc, ↓reduceIte, List.mem_singleton] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact Or.inr (Or.inl ⟨h, hc.1, hc.2⟩)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h
  · by_cases hl : i < last
    · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inr (Or.inl ⟨hl, h⟩))
    · simp only [hl, ↓reduceIte, List.mem_singleton] at h
      exact Or.inr (Or.inr (Or.inr ⟨hl, h⟩))

theorem mem_roundsScript (zk : Bool) (last : Nat) : ∀ (ks : List Nat) (i0 : Nat) (ph : Phase),
    ph ∈ roundsScript zk last i0 ks → ∃ j k, ks[j]? = some k ∧ ph ∈ roundScript zk last (i0 + j) k
  | [], _, _, h => by simp [roundsScript] at h
  | k :: ks, i0, ph, h => by
    rw [roundsScript] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨0, k, rfl, h⟩
    · obtain ⟨j, k', hk, hm⟩ := mem_roundsScript zk last ks (i0 + 1) ph h
      refine ⟨j + 1, k', by simpa using hk, ?_⟩
      have e : i0 + (j + 1) = i0 + 1 + j := by omega
      rw [e]; exact hm

section Link

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem rd_of_map (P : Params F) (j k : Nat) (h : (P.rounds.map (·.k))[j]? = some k) :
    j < P.rounds.length ∧ (P.rd j).k = k := by
  rw [List.getElem?_map] at h
  cases hr : P.rounds[j]? with
  | none => rw [hr] at h; simp at h
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hj : j < P.rounds.length := by
      rcases Nat.lt_or_ge j P.rounds.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hr; cases hr
    refine ⟨hj, ?_⟩
    unfold Params.rd
    rw [List.getD_eq_getElem?_getD, hr]
    exact h

/-- The challenges of each phase, counted. -/
theorem length_chal (S : List F) (P : Params F) :
    (chal S P .gamma0).length = S.length ∧ (∀ i, (chal S P (.fold i)).length = S.length)
      ∧ (chal S P .mask).length = S.length ∧ (∀ i, (chal S P (.gamma i)).length = S.length)
      ∧ (chal S P .ood0).length = S.length ^ P.ood0
      ∧ (∀ i, (chal S P (.ood i)).length = S.length ^ (P.rd i).s)
      ∧ (∀ i, (chal S P (.query i)).length = 2 ^ P.grind * P.fibers i ^ (P.rd i).t)
      ∧ (∀ i, (chal S P (.final i)).length = 2 ^ P.grind * P.fibers i ^ (P.rd i).t) := by
  refine ⟨?_, fun _ => ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [chal, length_tuples, groundChallenges_length, length_words]

/-- Every phase has a challenge. -/
theorem chal_pos (S : List F) (hS : 0 < S.length) (P : Params F) (ph : Phase) : 0 < (chal S P ph).length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := length_chal S P
  have hf : ∀ i, 0 < P.fibers i := fun i => Nat.two_pow_pos _
  cases ph with
  | ood0 => rw [h5]; exact Nat.pow_pos hS
  | gamma0 => rw [h1]; exact hS
  | fold i => rw [h2]; exact hS
  | mask => rw [h3]; exact hS
  | ood i => rw [h6]; exact Nat.pow_pos hS
  | query i => rw [h7]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (hf i))
  | gamma i => rw [h4]; exact hS
  | final i => rw [h8]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (hf i))

/-- **The calculator's schedule `s` describes the parameters `P`**, with round `i` held to
`an.Dk i · 2^fold` coefficients: the dimensions the verifier enforces are the schedule's. -/
structure Linked (s : Schedule) (P : Params F) (an : Ana) : Prop where
  len : P.rounds.length = s.rounds.length
  ood0 : P.ood0 = s.ood0
  zk : P.zk = s.zk
  grind : P.grind = s.grind
  claims : P.maxClaims ≤ maxClaims
  round : ∀ i r, s.rounds[i]? = some r →
    (P.rd i).k = r.fold ∧ (P.rd i).d = r.logDomain ∧ (P.rd i).t = r.queries ∧ (P.rd i).s = r.oodNext
      ∧ an.Dk i * 2 ^ r.fold = r.dim

/-- **The code bounds of the analysis are at most the calculator's proximity parameters `rs`**:
per round the list size, the excluded fold challenges as a fraction of the field, and the
agreement on the folded domain as a fraction of its points; for the mask line of a zero-knowledge
schedule the excluded challenges and the pair list. -/
structure Fits (s : Schedule) (rs : List Rad) (an : Ana) : Prop where
  round : ∀ i r x, s.rounds[i]? = some r → rs[i]? = some x →
    an.ell i ≤ x.list ∧ an.e i * x.mca.den ≤ x.mca.num * fieldE
      ∧ (an.A i - 1) * x.theta.den ≤ x.theta.num * 2 ^ (r.logDomain - r.fold)
  mask : s.zk = true → ∀ x, rs[0]? = some x →
    an.eMask * x.mcaFolded.den ≤ x.mcaFolded.num * fieldE ∧ an.ellP ≤ x.list + 1

/-- **Every phase against the calculator's terms.** Over a field of `|E|` elements, for a schedule
that describes the protocol's parameters and proximity parameters the analysis fits: when every
term of `termsWith s rs` is at most `eps`, at most an `eps` fraction of each phase's challenges can
make a run live. -/
theorem bad_le_terms (S : List F) (hS : S.length = fieldE) (s : Schedule) (rs : List Rad) (P : Params F)
    (an : Ana) (hX : Prox S P an) (hL : Linked s P an) (hF : Fits s rs an) (hlen : rs.length = s.rounds.length)
    (eps : Frac) (hterms : ∀ t ∈ termsWith s rs, t ≤ eps) :
    ∀ ph ∈ script P, AtMost (bad P an ph) (chal S P ph).length eps := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := length_chal S P
  have hget : ∀ i, i < s.rounds.length → ∃ r x, s.rounds[i]? = some r ∧ rs[i]? = some x
      ∧ (s.rounds.zip rs)[i]? = some (r, x) := by
    intro i hi
    have hi' : i < rs.length := by omega
    refine ⟨s.rounds[i], rs[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', ?_⟩
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp
  have hn : 0 < s.rounds.length := by rw [← hL.len]; exact hX.rounds
  obtain ⟨r0, x0, hr0, hx0, hz0⟩ := hget 0 hn
  obtain ⟨rest, hzip⟩ : ∃ rest, s.rounds.zip rs = (r0, x0) :: rest := by
    cases hl : s.rounds.zip rs with
    | nil => rw [hl] at hz0; simp at hz0
    | cons p rest =>
      rw [hl] at hz0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hz0
      exact ⟨rest, by rw [hz0]⟩
  have htw := termsWith_cons s rs (r0, x0) rest hzip
  have hround : ∀ t ∈ roundsTerms s.zk s.grind true (s.rounds.zip rs), t ≤ eps := by
    intro t ht
    apply hterms t
    rw [htw, ← hzip]
    exact List.mem_append_right _ ht
  intro ph hph
  unfold script at hph
  rcases List.mem_append.mp hph with hph | hph
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hph
    rcases hph with rfl | rfl
    · exact AtMost.zero _ _
    · -- the claims' combination
      rw [c1, hS]
      obtain ⟨hell, _, _⟩ := hF.round 0 r0 x0 hr0 hx0
      refine ((gamma0_atMost x0.list s.ood0).mono ?_).of_le ?_
      · apply hterms; rw [htw]; simp
      · show an.ell 0 * (P.maxClaims + P.ood0) ≤ x0.list * (maxClaims + s.ood0)
        rw [hL.ood0]
        exact Nat.mul_le_mul hell (Nat.add_le_add_right hL.claims _)
  · obtain ⟨j, k, hk, hm⟩ := mem_roundsScript _ _ _ _ _ hph
    rw [Nat.zero_add] at hm
    obtain ⟨hj, hkj⟩ := rd_of_map P j k hk
    have hjs : j < s.rounds.length := by rw [← hL.len]; exact hj
    obtain ⟨r, x, hr, hx, hz⟩ := hget j hjs
    obtain ⟨lk, ld, lt, ls, ldim⟩ := hL.round j r hr
    obtain ⟨hell, he, hA⟩ := hF.round j r x hr hx
    obtain ⟨m1, m2, m3, m4⟩ := mem_roundsTerms s.zk s.grind (s.rounds.zip rs) true j (r, x) hz
    have hfib : P.fibers j = 2 ^ (r.logDomain - r.fold) := by unfold Params.fibers; rw [ld, lk]
    rcases mem_roundScript hm with ⟨rfl, hk1⟩ | ⟨rfl, hzk, hj0⟩ | ⟨hlast, hph'⟩ | ⟨hlast, rfl⟩
    · -- a sum-check variable
      rw [c2, hS]
      refine ((fold_atMost (an.e j) x.list x.mca he).mono (hround _ (m1 (by rw [← lk, hkj]; exact hk1)))).of_le ?_
      show an.e j + 2 * an.ell j ≤ an.e j + 2 * x.list
      omega
    · -- the mask line
      subst hj0
      rw [c3, hS]
      have hzk' : s.zk = true := by rw [← hL.zk]; exact hzk
      obtain ⟨hem, hlp⟩ := hF.mask hzk' x hx
      exact (mask_atMost an.eMask an.ellP x.list x.mcaFolded hem hlp).mono (hround _ (m2 hzk' rfl rfl))
    · -- before the last round
      have hj1 : j + 1 < s.rounds.length := by rw [← hL.len]; omega
      obtain ⟨r', x', hr', hx', hz'⟩ := hget (j + 1) hj1
      obtain ⟨lk', _, _, _, ldim'⟩ := hL.round (j + 1) r' hr'
      obtain ⟨hell', _, _⟩ := hF.round (j + 1) r' x' hr' hx'
      obtain ⟨mo, msh⟩ := m3 (r', x') hz'
      rcases hph' with rfl | rfl | rfl
      · -- the next word's out-of-domain points
        rw [c6, hS, ls]
        have hD : an.Dk j = r'.dim := by
          rw [hX.link j (by rw [hL.len]; exact hj1), lk']; exact ldim'
        refine ((ood_atMost x'.list r'.dim r.oodNext).mono (hround _ mo)).of_le ?_
        show an.ell (j + 1) * (an.ell (j + 1) - 1) / 2 * (an.Dk j - 1) ^ (P.rd j).s ≤ _
        rw [hD, ls]
        exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul hell' (Nat.sub_le_sub_right hell' 1)))
      · -- the queries
        show AtMost ((an.A j - 1) ^ (P.rd j).t) (chal S P (.query j)).length eps
        rw [c7, hL.grind, hfib, lt]
        refine (query_atMost (an.A j) _ r.queries s.grind x.theta hA).mono ?_
        exact Frac.le_trans (frac_le_add_right _ _) (hround _ msh)
      · -- the new constraints' combination
        rw [c4, hS]
        refine ((gamma_atMost x'.list r.oodNext r.queries (x.theta ^ r.queries * Frac.twoNeg s.grind)).mono
          (hround _ msh)).of_le ?_
        show an.ell (j + 1) * ((P.rd j).s + (P.rd j).t) ≤ x'.list * (r.oodNext + r.queries)
        rw [ls, lt]
        exact Nat.mul_le_mul_right _ hell'
    · -- the last round's queries
      show AtMost ((an.A j - 1) ^ (P.rd j).t) (chal S P (.final j)).length eps
      rw [c8, hL.grind, hfib, lt]
      have hnone : (s.rounds.zip rs)[j + 1]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_zip]
        have h1 := hL.len
        omega
      exact (query_atMost (an.A j) _ r.queries s.grind x.theta hA).mono (hround _ (m4 hnone))

open Classical in
/-- **The protocol's round-by-round error is at most the calculator's largest term.** The state
function `whirRbr` of the protocol has error at most `eps` in every round when every term of
`termsWith s rs` is at most `eps`: what `ACFY24_Thm5_2_RbrTerms` (without proof of work) and
`ProofOfWork_RbrTerms_AsAnalysed` (with it) assume of `Unmodelled.rbr`. -/
theorem whir_rbr_le (S : List F) (hS : S.length = fieldE) (s : Schedule) (rs : List Rad) (P : Params F)
    (an : Ana) (hX : Prox S P an) (hL : Linked s P an) (hF : Fits s rs an) (hlen : rs.length = s.rounds.length)
    (hforms : formsOk P = true) (eps : Frac) (hterms : ∀ t ∈ termsWith s rs, t ≤ eps)
    (r : Fin (script P).length) :
    (rbrRoundError (whirRbr S P an hX hforms
      (fun ph _ => chal_pos S (by rw [hS]; exact fieldE_pos) P ph)) r).le ⟨eps.num, eps.den, eps.pos⟩ :=
  bad_le_terms S hS s rs P an hX hL hF hlen eps hterms _ (List.get_mem _ _)

set_option exponentiation.threshold 512 in
open Classical in
/-- **A checked schedule.** For a schedule that passes `check`, with the calculator's own
proximity parameters, every round of the protocol's state function has at most a `2^-264`
fraction of challenges that can make a run live. -/
theorem whir_rbr_checked (S : List F) (hS : S.length = fieldE) (s : Schedule) (hc : check s = true)
    (P : Params F) (an : Ana) (hX : Prox S P an) (hL : Linked s P an) (hF : Fits s (rads s) an)
    (hforms : formsOk P = true) (r : Fin (script P).length) :
    (whirRbr S P an hX hforms (fun ph _ => chal_pos S (by rw [hS]; exact fieldE_pos) P ph)).badCard r * 2 ^ 264
      ≤ (whirIop S P an (fun ph _ => chal_pos S (by rw [hS]; exact fieldE_pos) P ph)).challengeCard r := by
  have h := bad_le_terms S hS s (rads s) P an hX hL hF (by simp [rads]) (budget (kBound s))
    (terms_le_budget hc) _ (List.get_mem (script P) r)
  have h264 : bad P an ((script P).get r) * 2 ^ 264 ≤ 1 * (chal S P ((script P).get r)).length :=
    h.mono (checked_of_check hc).budget264
  rw [Nat.one_mul] at h264
  exact h264

/-! ## The protocol's error as a fraction, and the envelopes -/

theorem maxList_le {l : List Frac} {b : Frac} (h : ∀ a ∈ l, a ≤ b) : maxList l ≤ b := by
  induction l with
  | nil => exact Frac.zero_le b
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    show Frac.max a (maxList l) ≤ b
    unfold Frac.max
    split
    · exact hl
    · exact ha

/-- **The protocol's round-by-round error** at the analysis `an`: the largest, over its phases, of
the challenges that can make a run live as a fraction of the phase's challenges. -/
def protocolRbr (S : List F) (P : Params F) (an : Ana) : Frac :=
  maxList ((script P).map fun ph => Frac.ofDiv (bad P an ph) (chal S P ph).length)

/-- The protocol's round-by-round error is at most the calculator's largest term. -/
theorem protocolRbr_le (S : List F) (hS : S.length = fieldE) (s : Schedule) (rs : List Rad) (P : Params F)
    (an : Ana) (hX : Prox S P an) (hL : Linked s P an) (hF : Fits s rs an) (hlen : rs.length = s.rounds.length)
    (eps : Frac) (hterms : ∀ t ∈ termsWith s rs, t ≤ eps) : protocolRbr S P an ≤ eps := by
  apply maxList_le
  intro a ha
  obtain ⟨ph, hph, rfl⟩ := List.mem_map.mp ha
  have hpos : 0 < (chal S P ph).length := chal_pos S (by rw [hS]; exact fieldE_pos) P ph
  have h := bad_le_terms S hS s rs P an hX hL hF hlen eps hterms ph hph
  unfold Frac.ofDiv
  simp only [hpos, ↓reduceDIte]
  exact h

/-- **A checked schedule's protocol**: round-by-round error at most `budget (kBound s)`, with the
calculator's own proximity parameters. `rbr_le_budget` states this of `Unmodelled.rbr` under
`ACFY24_Thm5_2_RbrTerms` and `ProofOfWork_RbrTerms_AsAnalysed`; here it is of the protocol. -/
theorem protocolRbr_le_budget (S : List F) (hS : S.length = fieldE) (s : Schedule) (hc : check s = true)
    (P : Params F) (an : Ana) (hX : Prox S P an) (hL : Linked s P an) (hF : Fits s (rads s) an) :
    protocolRbr S P an ≤ budget (kBound s) :=
  protocolRbr_le S hS s (rads s) P an hX hL hF (by simp [rads]) _ (terms_le_budget hc)

/-- The round-by-round error of a checked schedule's protocol is at most `2^-264`. -/
theorem protocolRbr_le_264 (S : List F) (hS : S.length = fieldE) (s : Schedule) (hc : check s = true)
    (P : Params F) (an : Ana) (hX : Prox S P an) (hL : Linked s P an) (hF : Fits s (rads s) an) :
    protocolRbr S P an ≤ Frac.twoNeg 264 :=
  Frac.le_trans (protocolRbr_le_budget S hS s hc P an hX hL hF) (checked_of_check hc).budget264

/-! ## Interpreting the transform on verifier executions -/

/-- A finite experiment after measurement. Repeated outcomes retain their multiplicity.
The transcript contains actual messages and challenge values. The compilation layer
specifies what counts as a hash failure for those outcomes. -/
structure MeasuredRuns (F Ω : Type) where
  outcomes : List Ω
  positive : 0 < outcomes.length
  queries : Ω → Nat
  statement : Ω → Stmt F
  transcript : Ω → List (Msg F × Coin F)
  broken : Ω → Prop

variable {Ω : Type}

open Classical in
noncomputable def MeasuredRuns.frequency (E : MeasuredRuns F Ω) (event : Ω → Prop) : Frac :=
  ⟨E.outcomes.countP (fun ω => decide (event ω)), E.outcomes.length, E.positive⟩

theorem MeasuredRuns.frequency_mono (E : MeasuredRuns F Ω) {A B : Ω → Prop}
    (h : ∀ ω ∈ E.outcomes, A ω → B ω) : E.frequency A ≤ E.frequency B := by
  classical
  rw [Frac.le_def]
  exact Nat.mul_le_mul_right _ (List.countP_mono_left fun ω hω ha =>
    decide_eq_true (h ω hω (of_decide_eq_true ha)))

/-- Each phase gets exactly one message and an actual member of its challenge space. -/
def LegalDraws (S : List F) (P : Params F) : List Phase → List (Msg F × Coin F) → Prop
  | [], [] => True
  | ph :: phs, (_, c) :: tr => c ∈ chal S P ph ∧ LegalDraws S P phs tr
  | _, _ => False

/-- No index can use the out-of-range default of `coinAt`. -/
def InRange (S : List F) (P : Params F) : List Phase → List (Msg F × Nat) → Prop
  | [], [] => True
  | ph :: phs, (_, i) :: tr => i < (chal S P ph).length ∧ InRange S P phs tr
  | _, _ => False

omit [DecidableEq F] in
theorem number_draws (S : List F) (P : Params F) :
    ∀ phs tr, LegalDraws S P phs tr →
      ∃ numbered, InRange S P phs numbered ∧ numbered.length = phs.length ∧
        decode S P phs numbered = tr
  | [], [], _ => ⟨[], trivial, rfl, rfl⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | ph :: phs, (m, c) :: tr, h => by
    obtain ⟨hc, htr⟩ := h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨ns, hn, hl, hd⟩ := number_draws S P phs tr htr
    refine ⟨(m, i) :: ns, ⟨hi, hn⟩, congrArg Nat.succ hl, ?_⟩
    rw [decode, hd, coinAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]
    rfl

/-- A change from a dead prefix to a live one along the given transcript. -/
def HasFlip {α : Type} (live : List α → Prop) (tr : List α) : Prop :=
  ∃ pre m post, tr = pre ++ m :: post ∧ ¬ live pre ∧ live (pre ++ [m])

theorem hasFlip_of_live {α : Type} (live : List α → Prop) (tr : List α)
    (start : ¬ live []) (finish : live tr) : HasFlip live tr := by
  have aux : ∀ (post pre : List α), ¬ live pre → live (pre ++ post) → HasFlip live (pre ++ post) := by
    intro post
    induction post with
    | nil => intro pre h₁ h₂; exact absurd (by simpa using h₂) h₁
    | cons m post ih =>
      intro pre h₁ h₂
      by_cases h : live (pre ++ [m])
      · exact ⟨pre, m, post, rfl, h₁, h⟩
      · simpa using ih (pre ++ [m]) h (by simpa using h₂)
  exact aux tr [] start finish

/-- This event inspects hash failures and state transitions, without an
acceptance test or an error function supplied by the caller. -/
def MeasuredRuns.flipOrCollision (E : MeasuredRuns F Ω) (S : List F) (P : Params F) (an : Ana)
    (live : Stmt F → List (Msg F × Nat) → Prop) (ω : Ω) : Prop :=
  ¬ InLang P an (E.statement ω) ∧ (E.broken ω ∨
    ∃ ns, InRange S P (script P) ns ∧ decode S P (script P) ns = E.transcript ω ∧
      HasFlip (live (E.statement ω)) ns)

/-- External QROM transform hypothesis for this measured experiment. For every
round-by-round state function, bound the fraction of outcomes hitting a flip
or a hash failure by the CDHZ25 envelope at its per-round error bound.
Quantum query analysis and the distribution of measured outputs remain external. -/
def QromTransform (E : MeasuredRuns F Ω) (S : List F) (s : Schedule) (P : Params F) (an : Ana) : Prop :=
  ∀ logT, 24 ≤ logT → (∀ ω ∈ E.outcomes, E.queries ω ≤ 2 ^ logT) → sideOk s = true →
    ∀ (hpos : ∀ ph ∈ script P, 0 < (chal S P ph).length)
      (sf : RbrStateFunction (whirIop S P an hpos)) (eps : Frac),
      (∀ r, AtMost (sf.badCard r) ((whirIop S P an hpos).challengeCard r) eps) →
      E.frequency (E.flipOrCollision S P an sf.Live) ≤ qromEnvelope logT (challengeRounds s) eps

/-- The observed event that the protocol accepts a false statement or that
a hash failure is named for that statement. -/
def MeasuredRuns.falseAcceptOrCollision (E : MeasuredRuns F Ω) (P : Params F) (an : Ana) (ω : Ω) : Prop :=
  ¬ InLang P an (E.statement ω) ∧ (E.broken ω ∨
    whirVerifyAt P (E.statement ω) (E.transcript ω) = true)

/-- The transform is assumed for transitions. False acceptance is reduced to a
transition by numbering the verifier's actual challenges and using the two
endpoint laws of its proved state function. -/
theorem protocol_qrom_le (S : List F) (hS : S.length = fieldE) (s : Schedule) (hc : check s = true)
    (P : Params F) (an : Ana) (hX : Prox S P an) (hL : Linked s P an)
    (hF : Fits s (rads s) an) (hforms : formsOk P = true)
    (E : MeasuredRuns F Ω) (hQ : QromTransform E S s P an)
    (hT : ∀ ω ∈ E.outcomes, E.queries ω ≤ 2 ^ logQueryBudget)
    (hDraw : ∀ ω ∈ E.outcomes, whirVerifyAt P (E.statement ω) (E.transcript ω) = true →
      LegalDraws S P (script P) (E.transcript ω)) :
    E.frequency (E.falseAcceptOrCollision P an) ≤ Frac.twoNeg targetBits := by
  classical
  let pos := fun ph (_ : ph ∈ script P) => chal_pos S (by rw [hS]; exact fieldE_pos) P ph
  let sf := whirRbr S P an hX hforms pos
  have rates : ∀ r, AtMost (sf.badCard r) ((whirIop S P an pos).challengeCard r) (budget (kBound s)) :=
    fun r => whir_rbr_le S hS s (rads s) P an hX hL hF (by simp [rads]) hforms _
      (terms_le_budget hc) r
  have bound := hQ logQueryBudget (by decide) hT (checked_of_check hc).side pos sf _ rates
  refine Frac.le_trans (E.frequency_mono ?_) (Frac.le_trans bound (checked_of_check hc).qrom)
  intro ω hω h
  obtain ⟨badStmt, hbad | hv⟩ := h
  · exact ⟨badStmt, Or.inl hbad⟩
  obtain ⟨ns, hn, hl, hd⟩ := number_draws S P (script P) (E.transcript ω) (hDraw ω hω hv)
  refine ⟨badStmt, Or.inr ⟨ns, hn, hd, hasFlip_of_live _ _ (sf.doomed_init _ badStmt)
    (sf.accept_implies_live _ ns hl ?_)⟩⟩
  change whirVerifyAt P (E.statement ω) (decode S P (script P) ns) = true
  rw [hd]
  exact hv

/-- An index equal to the challenge cardinality produces a default coin in
the decoder, yet is forbidden by the counted replay predicate. -/
#tooth tooth_qrom_default_index :
    ∀ (S : List F) (P : Params F) (ph : Phase) (m : Msg F),
      let ns := [(m, (chal S P ph).length)]
      decode S P [ph] ns = [(m, default)] ∧ ¬ InRange S P [ph] ns := by
  intro S P ph m ns
  constructor
  · simp [ns, decode, coinAt, List.getD_eq_getElem?_getD]
  · exact fun h => Nat.lt_irrefl _ h.1

/-- Accounting corollary for the external `Unmodelled.qrom` projection. -/
theorem protocol_qrom_envelope_le (U : Unmodelled) (hQ : CDHZ25_QromEnvelope U) (S : List F) (hS : S.length = fieldE)
    (s : Schedule) (hc : check s = true) (P : Params F) (an : Ana) (hX : Prox S P an) (hL : Linked s P an)
    (hF : Fits s (rads s) an) (hU : U.rbr s ≤ protocolRbr S P an) :
    U.qrom s logQueryBudget ≤ Frac.twoNeg targetBits :=
  Frac.le_trans
    (hQ s _ logQueryBudget (by decide)
      (Frac.le_trans hU (protocolRbr_le_budget S hS s hc P an hX hL hF)) (checked_of_check hc).side)
    (checked_of_check hc).qrom

/-- **Classical level from the protocol**: at most `2^-200` against `2^64` classical queries, under
`RomEnvelope_AsStated` and the displayed comparison on `U.rbr`. -/
theorem protocol_rom_le (U : Unmodelled) (hR : RomEnvelope_AsStated U) (S : List F) (hS : S.length = fieldE)
    (s : Schedule) (hc : check s = true) (P : Params F) (an : Ana) (hX : Prox S P an) (hL : Linked s P an)
    (hF : Fits s (rads s) an) (hU : U.rbr s ≤ protocolRbr S P an) :
    U.rom s logQueryBudget ≤ Frac.twoNeg 200 :=
  Frac.le_trans
    (hR s _ logQueryBudget (Frac.le_trans hU (protocolRbr_le_budget S hS s hc P an hX hL hF)))
    (checked_of_check hc).rom

/-! ## The analysis the calculator's parameters name -/

/-- The agreement of the analysis at the fraction `theta` of `n` points: more than `theta n`. -/
def agreeOf (theta : Frac) (n : Nat) : Nat := theta.num * n / theta.den + 1

/-- **The analysis the calculator's parameters `rs` name for the schedule `s`**: per round the
agreement above `theta` on the folded domain, the coefficients after the round's folds, the list
size, and `err* |E|` excluded challenges; for the mask line the round's list size and one, and
`err*(folded) |E|`. -/
def anOf (s : Schedule) (rs : List Rad) : Ana where
  A i := match s.rounds[i]?, rs[i]? with
    | some r, some x => agreeOf x.theta (2 ^ (r.logDomain - r.fold))
    | _, _ => 0
  Dk i := match s.rounds[i]? with
    | some r => r.dim / 2 ^ r.fold
    | none => 0
  ell i := match rs[i]? with
    | some x => x.list
    | none => 0
  e i := match rs[i]? with
    | some x => x.mca.num * fieldE / x.mca.den
    | none => 0
  ellP := match rs[0]? with
    | some x => x.list + 1
    | none => 0
  eMask := match rs[0]? with
    | some x => x.mcaFolded.num * fieldE / x.mcaFolded.den
    | none => 0

theorem fits_anOf (s : Schedule) (rs : List Rad) : Fits s rs (anOf s rs) where
  round := by
    intro i r x hr hx
    simp only [anOf, hr, hx, agreeOf, Nat.add_sub_cancel]
    exact ⟨Nat.le_refl _, Nat.div_mul_le_self _ _, Nat.div_mul_le_self _ _⟩
  mask := by
    intro _ x hx
    simp only [anOf, hx]
    exact ⟨Nat.div_mul_le_self _ _, Nat.le_refl _⟩

end Link

#assert_std_axioms bad_le_terms whir_rbr_le whir_rbr_checked protocolRbr_le protocolRbr_le_264
  number_draws hasFlip_of_live tooth_qrom_default_index protocol_qrom_le
  protocol_qrom_envelope_le protocol_rom_le fits_anOf

end Dsig.Crypto.Whir
