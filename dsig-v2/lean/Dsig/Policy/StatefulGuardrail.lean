import Dsig.Piop.Core

/-! # `Dsig.Policy.StatefulGuardrail` — stateful capability and risk envelope, specification level

An agent carries a hidden state `(epoch, spend, ewmaFast, ewmaSlow, capMask, slashBase)`. Each turn
the provider supplies a risk score and a cost, and the agent moves to the next state.

1. `step` is the executable integer specification of one turn: two exponentially weighted moving
   averages in Q16 fixed point, their thresholds, the spend cap, the capability bit and the 40-bit
   epoch range.
2. `TurnRel` is the same turn written as equations over `Fp61` with bit decompositions, in the
   shape of the emitted transition gates. `turnRel_sound` shows that these equations force the
   integer specification (no reduction modulo `p61` can occur), and `turnRel_complete` that every
   successful `step` has a witness.
3. `slashTag base slope x = base + slope * x` is the per-turn rollback tag. Two tags under one
   slope at distinct points give the base (`extract_slash_secret_of_rollback`). At a nonzero point
   and under a uniform slope the tag is uniform whatever the base
   (`single_use_tag_distribution_independent_of_base`).
4. The envelope: salted commitment, per-epoch nullifier and slope as values of a hash `H`, the
   nonzero call point, the public `TurnView`, and the provider's `judge`.
   `commitment_binding` and `nullifier_binding` hold up to a collision of `H`.
   `rollback_reveals_committed_secret` and `judge_slash_is_committed_secret` tie the extracted
   secret to the `slashBase` of the committed state. `view_explained_by_any_state` says the view
   carries the tier bit and three hash answers and nothing else of the state.
   `token_authenticates_one_state` is the issuer token.

Not modelled: the proof system (a verified proof is the hypothesis `Opens`), the accumulator
(membership is the predicate `issued`), and the hash beyond collisions. In the implementation the
slope is a hash of the secret and the epoch, so the uniform-slope statement applies to it only
under a pseudorandomness assumption on that hash.
-/

namespace Dsig.Policy.StatefulGuardrail

open Dsig.Piop
open CommRingOps

set_option autoImplicit false

/-! ## 1. Integer specification -/

/-- Provider policy: EWMA weights and thresholds in Q16, the tier boundary and the spend cap. -/
structure Policy where
  alphaF : Nat
  alphaS : Nat
  tauF : Nat
  tauS : Nat
  tierCut : Nat
  spendCap : Nat
  deriving DecidableEq, Repr

def Policy.WF (P : Policy) : Prop :=
  0 < P.alphaF ∧ P.alphaF < 2 ^ 16 ∧ 0 < P.alphaS ∧ P.alphaS < 2 ^ 16 ∧
  P.tauF ≤ 2 ^ 16 ∧ P.tauS ≤ 2 ^ 16 ∧ P.tierCut ≤ 2 ^ 16 ∧ P.spendCap < 2 ^ 40

/-- Four field limbs: a slashing secret, a digest, or a limbwise tag. -/
structure Limbs4 where
  l0 : Fp61
  l1 : Fp61
  l2 : Fp61
  l3 : Fp61
  deriving DecidableEq, Repr

/-- The agent state: five counters and the slashing secret the deposit is registered under. -/
structure State where
  epoch : Nat
  spend : Nat
  ewmaFast : Nat
  ewmaSlow : Nat
  capMask : Nat
  slashBase : Limbs4
  deriving DecidableEq, Repr

def State.Inv (S : State) : Prop :=
  S.ewmaFast < 2 ^ 16 ∧ S.ewmaSlow < 2 ^ 16 ∧ S.spend < 2 ^ 40 ∧ S.capMask < 2 ^ 32 ∧
  S.epoch < 2 ^ 40

/-- `((2^16 - alpha) * ewma + alpha * score) >> 16`. -/
def ewmaNext (alpha ewma score : Nat) : Nat :=
  ((65536 - alpha) * ewma + alpha * score) / 65536

/-- One turn. `none` when a threshold, the spend cap or the capability check fails, or when the
    successor epoch would leave the 40-bit range. The slashing secret is carried unchanged. -/
def step (P : Policy) (S : State) (score cost tool : Nat) : Option State :=
  if ewmaNext P.alphaF S.ewmaFast score < P.tauF ∧
      ewmaNext P.alphaS S.ewmaSlow score < P.tauS ∧
      S.spend + cost ≤ P.spendCap ∧ tool < 32 ∧ S.capMask.testBit tool = true ∧
      S.epoch + 1 < 2 ^ 40 then
    some
      { epoch := S.epoch + 1
        spend := S.spend + cost
        ewmaFast := ewmaNext P.alphaF S.ewmaFast score
        ewmaSlow := ewmaNext P.alphaS S.ewmaSlow score
        capMask := S.capMask
        slashBase := S.slashBase }
  else none

/-- The coarse tier revealed to the provider. -/
def tierOf (P : Policy) (ewmaFast : Nat) : Nat :=
  if P.tierCut ≤ ewmaFast then 1 else 0

/-! ## 2. `Fp61` helpers -/

theorem one_eq_ofNat : (one : Fp61) = Fp61.ofNat 1 := by decide

theorem zero_eq_ofNat : (zero : Fp61) = Fp61.ofNat 0 := by decide

theorem ofNat_mul (x y : Nat) : Fp61.ofNat (x * y) = mul (Fp61.ofNat x) (Fp61.ofNat y) := by
  apply Fp61.ext
  change (x * y) % p61 = ((x % p61) * (y % p61)) % p61
  exact Nat.mul_mod x y p61

theorem ofNat_inj {a b : Nat} (ha : a < p61) (hb : b < p61)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b := by
  have hv : a % p61 = b % p61 := congrArg Fp61.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv

theorem sub_eq_iff {a b c : Fp61} : sub a b = c ↔ a = add c b := by
  constructor
  · intro h; rw [← h, LawfulCommRing.sub_add_cancel]
  · intro h
    apply LawfulCommRing.add_right_cancel (c := b)
    rw [LawfulCommRing.sub_add_cancel, h]

private theorem p61_val : p61 = 2287828610704211969 := rfl

/-- Little-endian bit packing. -/
def bitsVal : List Fp61 → Fp61
  | [] => zero
  | b :: bs => add b (mul (Fp61.ofNat 2) (bitsVal bs))

def IsBits (bs : List Fp61) : Prop :=
  ∀ b ∈ bs, b = Fp61.ofNat 0 ∨ b = Fp61.ofNat 1

/-- A boolean list of length at most 60 packs to a natural number below `2^length`, whose
    binary digits are the list entries. -/
theorem bitsVal_ofNat :
    ∀ (bs : List Fp61), IsBits bs → bs.length ≤ 60 →
      ∃ n : Nat, n < 2 ^ bs.length ∧ bitsVal bs = Fp61.ofNat n ∧
        ∀ i : Nat, bs[i]? = some (Fp61.ofNat 1) → n.testBit i = true
  | [], _, _ => ⟨0, by decide, zero_eq_ofNat, fun i h => by simp at h⟩
  | b :: bs, hb, hlen => by
    have hlen' : bs.length ≤ 60 := by simp only [List.length_cons] at hlen; omega
    obtain ⟨n, hn, hval, hbit⟩ :=
      bitsVal_ofNat bs (fun x hx => hb x (List.mem_cons_of_mem b hx)) hlen'
    have hcase : ∃ c : Nat, c ≤ 1 ∧ b = Fp61.ofNat c ∧ (b = Fp61.ofNat 1 → c = 1) := by
      rcases hb b List.mem_cons_self with h0 | h1
      · exact ⟨0, by omega, h0, fun h => absurd (h0.symm.trans h) (by decide)⟩
      · exact ⟨1, by omega, h1, fun _ => rfl⟩
    obtain ⟨c, hc, hbc, hc1⟩ := hcase
    refine ⟨c + 2 * n, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.pow_succ]; omega
    · simp only [bitsVal]
      rw [hval, hbc, ← ofNat_mul, ← Fp61.ofNat_add_ring]
    · intro i hi
      cases i with
      | zero =>
        have hb1 : b = Fp61.ofNat 1 := by simpa using hi
        have := hc1 hb1
        rw [Nat.testBit_zero]
        exact decide_eq_true (by omega)
      | succ j =>
        have hj : bs[j]? = some (Fp61.ofNat 1) := by simpa using hi
        rw [Nat.testBit_succ, show (c + 2 * n) / 2 = n by omega]
        exact hbit j hj

/-- The `W` low binary digits of `s`, least significant first. -/
def natBits : Nat → Nat → List Fp61
  | 0, _ => []
  | W + 1, s => Fp61.ofNat (s % 2) :: natBits W (s / 2)

theorem natBits_length : ∀ (W s : Nat), (natBits W s).length = W
  | 0, _ => rfl
  | W + 1, s => by simp [natBits, natBits_length W]

theorem natBits_isBits : ∀ (W s : Nat), IsBits (natBits W s)
  | 0, _ => fun _ h => by simp [natBits] at h
  | W + 1, s => by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | ht
    · rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h]
      · exact .inl rfl
      · exact .inr rfl
    · exact natBits_isBits W (s / 2) b ht

theorem bitsVal_natBits : ∀ (W s : Nat), s < 2 ^ W → bitsVal (natBits W s) = Fp61.ofNat s
  | 0, s, hs => by
    have hs0 : s = 0 := by simpa using hs
    subst hs0; exact zero_eq_ofNat
  | W + 1, s, hs => by
    simp only [Nat.pow_succ] at hs
    simp only [natBits, bitsVal]
    rw [bitsVal_natBits W (s / 2) (by omega), ← ofNat_mul, ← Fp61.ofNat_add_ring]
    congr 1; omega

theorem natBits_getElem_of_testBit :
    ∀ (W s i : Nat), i < W → s.testBit i = true → (natBits W s)[i]? = some (Fp61.ofNat 1)
  | 0, _, _, hi, _ => by omega
  | W + 1, s, 0, _, hbit => by
    rw [Nat.testBit_zero] at hbit
    have h1 : s % 2 = 1 := of_decide_eq_true hbit
    simp [natBits, h1]
  | W + 1, s, i + 1, hi, hbit => by
    rw [Nat.testBit_succ] at hbit
    simpa [natBits] using natBits_getElem_of_testBit W (s / 2) i (by omega) hbit

/-! ## 3. Field-level transition relation -/

/-- Prover-side values of one turn: the new averages, remainders, spend and epoch, and the bit
    decompositions that range-check them. -/
structure TurnWitness where
  efN : Fp61
  remF : Fp61
  esN : Fp61
  remS : Fp61
  spendN : Fp61
  epochN : Fp61
  efBits : List Fp61
  remFBits : List Fp61
  gapFBits : List Fp61
  esBits : List Fp61
  remSBits : List Fp61
  gapSBits : List Fp61
  spendBits : List Fp61
  slackBits : List Fp61
  capBits : List Fp61
  tierBits : List Fp61
  epochBits : List Fp61

/-- The turn equations over `Fp61`. Natural-number inputs enter through `Fp61.ofNat`. -/
structure TurnRel (P : Policy) (S : State) (score cost tool tier : Nat) (w : TurnWitness) :
    Prop where
  fast_update :
    add (mul (Fp61.ofNat (65536 - P.alphaF)) (Fp61.ofNat S.ewmaFast))
        (mul (Fp61.ofNat P.alphaF) (Fp61.ofNat score)) =
      add (mul w.efN (Fp61.ofNat 65536)) w.remF
  fast_val : w.efN = bitsVal w.efBits
  fast_rem : w.remF = bitsVal w.remFBits
  fast_gap : sub (sub (Fp61.ofNat P.tauF) one) w.efN = bitsVal w.gapFBits
  slow_update :
    add (mul (Fp61.ofNat (65536 - P.alphaS)) (Fp61.ofNat S.ewmaSlow))
        (mul (Fp61.ofNat P.alphaS) (Fp61.ofNat score)) =
      add (mul w.esN (Fp61.ofNat 65536)) w.remS
  slow_val : w.esN = bitsVal w.esBits
  slow_rem : w.remS = bitsVal w.remSBits
  slow_gap : sub (sub (Fp61.ofNat P.tauS) one) w.esN = bitsVal w.gapSBits
  spend_update : w.spendN = add (Fp61.ofNat S.spend) (Fp61.ofNat cost)
  spend_val : w.spendN = bitsVal w.spendBits
  spend_slack : sub (Fp61.ofNat P.spendCap) w.spendN = bitsVal w.slackBits
  cap_val : Fp61.ofNat S.capMask = bitsVal w.capBits
  cap_bit : w.capBits[tool]? = some (Fp61.ofNat 1)
  tier_bool : tier = 0 ∨ tier = 1
  tier_gap :
    add (mul (sub one (Fp61.ofNat tier)) (sub (sub (Fp61.ofNat P.tierCut) one) w.efN))
        (mul (Fp61.ofNat tier) (sub w.efN (Fp61.ofNat P.tierCut))) =
      bitsVal w.tierBits
  epoch_update : w.epochN = add (Fp61.ofNat S.epoch) one
  epoch_val : w.epochN = bitsVal w.epochBits
  efBits_len : w.efBits.length = 16
  remFBits_len : w.remFBits.length = 16
  gapFBits_len : w.gapFBits.length = 16
  esBits_len : w.esBits.length = 16
  remSBits_len : w.remSBits.length = 16
  gapSBits_len : w.gapSBits.length = 16
  spendBits_len : w.spendBits.length = 40
  slackBits_len : w.slackBits.length = 40
  capBits_len : w.capBits.length = 32
  tierBits_len : w.tierBits.length = 16
  epochBits_len : w.epochBits.length = 40
  efBits_bool : IsBits w.efBits
  remFBits_bool : IsBits w.remFBits
  gapFBits_bool : IsBits w.gapFBits
  esBits_bool : IsBits w.esBits
  remSBits_bool : IsBits w.remSBits
  gapSBits_bool : IsBits w.gapSBits
  spendBits_bool : IsBits w.spendBits
  slackBits_bool : IsBits w.slackBits
  capBits_bool : IsBits w.capBits
  tierBits_bool : IsBits w.tierBits
  epochBits_bool : IsBits w.epochBits

/-- One average: the update equation with a 16-bit quotient and remainder and a 16-bit gap to the
    threshold forces the integer EWMA and the strict threshold. -/
theorem ewma_sound {alpha ewma score tau : Nat} {eN rem : Fp61}
    {eBits remBits gapBits : List Fp61}
    (hα : alpha < 2 ^ 16) (he : ewma < 2 ^ 16) (hs : score < 2 ^ 16) (hτ : tau ≤ 2 ^ 16)
    (hupd : add (mul (Fp61.ofNat (65536 - alpha)) (Fp61.ofNat ewma))
        (mul (Fp61.ofNat alpha) (Fp61.ofNat score)) = add (mul eN (Fp61.ofNat 65536)) rem)
    (hval : eN = bitsVal eBits) (hrem : rem = bitsVal remBits)
    (hgap : sub (sub (Fp61.ofNat tau) one) eN = bitsVal gapBits)
    (l1 : eBits.length = 16) (l2 : remBits.length = 16) (l3 : gapBits.length = 16)
    (b1 : IsBits eBits) (b2 : IsBits remBits) (b3 : IsBits gapBits) :
    eN = Fp61.ofNat (ewmaNext alpha ewma score) ∧ ewmaNext alpha ewma score < tau := by
  obtain ⟨n, hn, hnv, _⟩ := bitsVal_ofNat eBits b1 (by omega)
  obtain ⟨r, hr, hrv, _⟩ := bitsVal_ofNat remBits b2 (by omega)
  obtain ⟨g, hg, hgv, _⟩ := bitsVal_ofNat gapBits b3 (by omega)
  rw [l1] at hn; rw [l2] at hr; rw [l3] at hg
  have hp := p61_val
  have hA : (65536 - alpha) * ewma ≤ 65536 * 65536 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hB : alpha * score ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  rw [hval, hrem, hnv, hrv, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← Fp61.ofNat_add_ring,
    ← Fp61.ofNat_add_ring] at hupd
  have hX : (65536 - alpha) * ewma + alpha * score = n * 65536 + r :=
    ofNat_inj (by omega) (by omega) hupd
  have hnext : ewmaNext alpha ewma score = n := by
    unfold ewmaNext; rw [hX]; omega
  rw [hval, hnv, one_eq_ofNat, sub_eq_iff, sub_eq_iff, hgv, ← Fp61.ofNat_add_ring,
    ← Fp61.ofNat_add_ring] at hgap
  have hT : tau = g + n + 1 := ofNat_inj (by omega) (by omega) hgap
  rw [hnext]
  exact ⟨by rw [hval, hnv], by omega⟩

/-- **Soundness of the transition equations.** Under a well-formed policy, a state satisfying the
    invariant and a provider score and cost in range, any witness of `TurnRel` computes the turn
    of the integer specification: the step succeeds, the witness values are the new averages,
    spend and epoch, the invariant is preserved, and the public tier is the specified one. -/
theorem turnRel_sound (P : Policy) (S : State) (score cost tool tier : Nat) (w : TurnWitness)
    (hP : P.WF) (hS : S.Inv) (hscore : score < 2 ^ 16) (hcost : cost < 2 ^ 40)
    (h : TurnRel P S score cost tool tier w) :
    ∃ S' : State, step P S score cost tool = some S' ∧
      w.efN = Fp61.ofNat S'.ewmaFast ∧ w.esN = Fp61.ofNat S'.ewmaSlow ∧
      w.spendN = Fp61.ofNat S'.spend ∧ w.epochN = Fp61.ofNat S'.epoch ∧
      S'.Inv ∧ tier = tierOf P S'.ewmaFast := by
  obtain ⟨_, hαF, _, hαS, hτF, hτS, hcut, hcap⟩ := hP
  obtain ⟨hef, hes, hsp, hmask, hep⟩ := hS
  have hp := p61_val
  obtain ⟨hfv, hflt⟩ := ewma_sound hαF hef hscore hτF h.fast_update h.fast_val h.fast_rem
    h.fast_gap h.efBits_len h.remFBits_len h.gapFBits_len h.efBits_bool h.remFBits_bool
    h.gapFBits_bool
  obtain ⟨hsv, hslt⟩ := ewma_sound hαS hes hscore hτS h.slow_update h.slow_val h.slow_rem
    h.slow_gap h.esBits_len h.remSBits_len h.gapSBits_len h.esBits_bool h.remSBits_bool
    h.gapSBits_bool
  -- spend
  obtain ⟨m, hm, hmv, _⟩ := bitsVal_ofNat w.spendBits h.spendBits_bool (by rw [h.spendBits_len]; omega)
  obtain ⟨sl, hsl, hslv, _⟩ :=
    bitsVal_ofNat w.slackBits h.slackBits_bool (by rw [h.slackBits_len]; omega)
  rw [h.spendBits_len] at hm; rw [h.slackBits_len] at hsl
  have hspendN : w.spendN = Fp61.ofNat (S.spend + cost) := by
    rw [h.spend_update, Fp61.ofNat_add_ring]
  have hsum : S.spend + cost = m :=
    ofNat_inj (by omega) (by omega) (hspendN.symm.trans (h.spend_val.trans hmv))
  have hslack := h.spend_slack
  rw [hspendN, hsum, sub_eq_iff, hslv, ← Fp61.ofNat_add_ring] at hslack
  have hcapEq : P.spendCap = sl + m := ofNat_inj (by omega) (by omega) hslack
  -- capability
  obtain ⟨c, hc, hcv, hcbit⟩ :=
    bitsVal_ofNat w.capBits h.capBits_bool (by rw [h.capBits_len]; omega)
  rw [h.capBits_len] at hc
  have hmaskEq : S.capMask = c := ofNat_inj (by omega) (by omega) (h.cap_val.trans hcv)
  have htool : tool < 32 := by
    rcases Nat.lt_or_ge tool 32 with hlt | hge
    · exact hlt
    · have hnone : w.capBits[tool]? = none :=
        List.getElem?_eq_none (by rw [h.capBits_len]; exact hge)
      rw [h.cap_bit] at hnone
      exact absurd hnone (by simp)
  have hbit : S.capMask.testBit tool = true := by rw [hmaskEq]; exact hcbit tool h.cap_bit
  -- tier
  obtain ⟨t, ht, htv, _⟩ := bitsVal_ofNat w.tierBits h.tierBits_bool (by rw [h.tierBits_len]; omega)
  rw [h.tierBits_len] at ht
  have htier : tier = tierOf P (ewmaNext P.alphaF S.ewmaFast score) := by
    have hg := h.tier_gap
    rw [htv, hfv] at hg
    unfold tierOf
    rcases h.tier_bool with h0 | h1
    · subst h0
      rw [show sub (one : Fp61) (Fp61.ofNat 0) = one by decide, LawfulCommRing.one_mul,
        ← zero_eq_ofNat, LawfulCommRing.zero_mul, LawfulCommRing.add_zero, one_eq_ofNat,
        sub_eq_iff, sub_eq_iff, ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring] at hg
      have := ofNat_inj (by omega) (by omega) hg
      have hlt : ¬ P.tierCut ≤ ewmaNext P.alphaF S.ewmaFast score := by omega
      simp only [hlt, ↓reduceIte]
    · subst h1
      rw [show sub (one : Fp61) (Fp61.ofNat 1) = zero by decide, LawfulCommRing.zero_mul,
        LawfulCommRing.zero_add, ← one_eq_ofNat, LawfulCommRing.one_mul, sub_eq_iff,
        ← Fp61.ofNat_add_ring] at hg
      have := ofNat_inj (by omega) (by omega) hg
      have hle : P.tierCut ≤ ewmaNext P.alphaF S.ewmaFast score := by omega
      simp only [hle, ↓reduceIte]
  -- epoch
  obtain ⟨e, he, hev, _⟩ :=
    bitsVal_ofNat w.epochBits h.epochBits_bool (by rw [h.epochBits_len]; omega)
  rw [h.epochBits_len] at he
  have hepochN : w.epochN = Fp61.ofNat (S.epoch + 1) := by
    rw [h.epoch_update, one_eq_ofNat, ← Fp61.ofNat_add_ring]
  have hepochEq : S.epoch + 1 = e :=
    ofNat_inj (by omega) (by omega) (hepochN.symm.trans (h.epoch_val.trans hev))
  refine ⟨{ epoch := S.epoch + 1, spend := S.spend + cost,
            ewmaFast := ewmaNext P.alphaF S.ewmaFast score,
            ewmaSlow := ewmaNext P.alphaS S.ewmaSlow score, capMask := S.capMask,
            slashBase := S.slashBase },
    ?_, hfv, hsv, hspendN, hepochN,
    ⟨Nat.lt_of_lt_of_le hflt hτF, Nat.lt_of_lt_of_le hslt hτS,
      by show S.spend + cost < 2 ^ 40; omega, hmask, by show S.epoch + 1 < 2 ^ 40; omega⟩,
    htier⟩
  have hc : ewmaNext P.alphaF S.ewmaFast score < P.tauF ∧
      ewmaNext P.alphaS S.ewmaSlow score < P.tauS ∧
      S.spend + cost ≤ P.spendCap ∧ tool < 32 ∧ S.capMask.testBit tool = true ∧
      S.epoch + 1 < 2 ^ 40 :=
    ⟨hflt, hslt, by omega, htool, hbit, by omega⟩
  simp only [step, hc, and_self, ↓reduceIte]

/-- The witness of a successful turn. -/
def turnWitness (P : Policy) (S S' : State) (score : Nat) : TurnWitness where
  efN := Fp61.ofNat S'.ewmaFast
  remF := Fp61.ofNat (((65536 - P.alphaF) * S.ewmaFast + P.alphaF * score) % 65536)
  esN := Fp61.ofNat S'.ewmaSlow
  remS := Fp61.ofNat (((65536 - P.alphaS) * S.ewmaSlow + P.alphaS * score) % 65536)
  spendN := Fp61.ofNat S'.spend
  epochN := Fp61.ofNat S'.epoch
  efBits := natBits 16 S'.ewmaFast
  remFBits := natBits 16 (((65536 - P.alphaF) * S.ewmaFast + P.alphaF * score) % 65536)
  gapFBits := natBits 16 (P.tauF - 1 - S'.ewmaFast)
  esBits := natBits 16 S'.ewmaSlow
  remSBits := natBits 16 (((65536 - P.alphaS) * S.ewmaSlow + P.alphaS * score) % 65536)
  gapSBits := natBits 16 (P.tauS - 1 - S'.ewmaSlow)
  spendBits := natBits 40 S'.spend
  slackBits := natBits 40 (P.spendCap - S'.spend)
  capBits := natBits 32 S.capMask
  tierBits := natBits 16
    (if P.tierCut ≤ S'.ewmaFast then S'.ewmaFast - P.tierCut else P.tierCut - 1 - S'.ewmaFast)
  epochBits := natBits 40 S'.epoch

private theorem ewma_update_eq (alpha ewma score : Nat) :
    add (mul (Fp61.ofNat (65536 - alpha)) (Fp61.ofNat ewma))
        (mul (Fp61.ofNat alpha) (Fp61.ofNat score)) =
      add (mul (Fp61.ofNat (ewmaNext alpha ewma score)) (Fp61.ofNat 65536))
        (Fp61.ofNat (((65536 - alpha) * ewma + alpha * score) % 65536)) := by
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring]
  congr 1
  unfold ewmaNext
  omega

private theorem gap_eq {tau n : Nat} (h : n < tau) :
    sub (sub (Fp61.ofNat tau) one) (Fp61.ofNat n) = Fp61.ofNat (tau - 1 - n) := by
  rw [one_eq_ofNat, sub_eq_iff, sub_eq_iff, ← Fp61.ofNat_add_ring, ← Fp61.ofNat_add_ring]
  congr 1; omega

/-- **Completeness.** Every successful turn of the integer specification satisfies the transition
    equations with `turnWitness` and the specified tier. -/
theorem turnRel_complete (P : Policy) (S S' : State) (score cost tool : Nat)
    (hP : P.WF) (hS : S.Inv)
    (hstep : step P S score cost tool = some S') :
    TurnRel P S score cost tool (tierOf P S'.ewmaFast) (turnWitness P S S' score) := by
  obtain ⟨_, hαF, _, hαS, hτF, hτS, hcut, hcap⟩ := hP
  obtain ⟨hef, hes, hsp, hmask, _⟩ := hS
  unfold step at hstep
  split at hstep
  case isFalse => exact absurd hstep (by simp)
  case isTrue hc =>
  obtain ⟨hflt, hslt, hle, htool, hbit, hep⟩ := hc
  have hS' := (Option.some.inj hstep).symm
  subst hS'
  have hmodF := Nat.mod_lt ((65536 - P.alphaF) * S.ewmaFast + P.alphaF * score)
    (show 0 < 65536 by decide)
  have hmodS := Nat.mod_lt ((65536 - P.alphaS) * S.ewmaSlow + P.alphaS * score)
    (show 0 < 65536 by decide)
  refine
    { fast_update := ewma_update_eq _ _ _
      fast_val := (bitsVal_natBits 16 _ (Nat.lt_of_lt_of_le hflt hτF)).symm
      fast_rem := (bitsVal_natBits 16 _ (by omega)).symm
      fast_gap := ?_
      slow_update := ewma_update_eq _ _ _
      slow_val := (bitsVal_natBits 16 _ (Nat.lt_of_lt_of_le hslt hτS)).symm
      slow_rem := (bitsVal_natBits 16 _ (by omega)).symm
      slow_gap := ?_
      spend_update := Fp61.ofNat_add_ring _ _
      spend_val := (bitsVal_natBits 40 _ (by show S.spend + cost < 2 ^ 40; omega)).symm
      spend_slack := ?_
      cap_val := (bitsVal_natBits 32 _ hmask).symm
      cap_bit := natBits_getElem_of_testBit 32 _ tool htool hbit
      tier_bool := ?_
      tier_gap := ?_
      epoch_update := by
        show Fp61.ofNat (S.epoch + 1) = _
        rw [one_eq_ofNat, Fp61.ofNat_add_ring]
      epoch_val := (bitsVal_natBits 40 _ hep).symm
      efBits_len := natBits_length _ _
      remFBits_len := natBits_length _ _
      gapFBits_len := natBits_length _ _
      esBits_len := natBits_length _ _
      remSBits_len := natBits_length _ _
      gapSBits_len := natBits_length _ _
      spendBits_len := natBits_length _ _
      slackBits_len := natBits_length _ _
      capBits_len := natBits_length _ _
      tierBits_len := natBits_length _ _
      epochBits_len := natBits_length _ _
      efBits_bool := natBits_isBits _ _
      remFBits_bool := natBits_isBits _ _
      gapFBits_bool := natBits_isBits _ _
      esBits_bool := natBits_isBits _ _
      remSBits_bool := natBits_isBits _ _
      gapSBits_bool := natBits_isBits _ _
      spendBits_bool := natBits_isBits _ _
      slackBits_bool := natBits_isBits _ _
      capBits_bool := natBits_isBits _ _
      tierBits_bool := natBits_isBits _ _
      epochBits_bool := natBits_isBits _ _ }
  · show sub (sub (Fp61.ofNat P.tauF) one) (Fp61.ofNat (ewmaNext P.alphaF S.ewmaFast score)) =
      bitsVal (natBits 16 (P.tauF - 1 - ewmaNext P.alphaF S.ewmaFast score))
    rw [bitsVal_natBits 16 _ (by omega), gap_eq hflt]
  · show sub (sub (Fp61.ofNat P.tauS) one) (Fp61.ofNat (ewmaNext P.alphaS S.ewmaSlow score)) =
      bitsVal (natBits 16 (P.tauS - 1 - ewmaNext P.alphaS S.ewmaSlow score))
    rw [bitsVal_natBits 16 _ (by omega), gap_eq hslt]
  · show sub (Fp61.ofNat P.spendCap) (Fp61.ofNat (S.spend + cost)) =
      bitsVal (natBits 40 (P.spendCap - (S.spend + cost)))
    rw [bitsVal_natBits 40 _ (by omega), sub_eq_iff, ← Fp61.ofNat_add_ring]
    congr 1; omega
  · unfold tierOf; split
    · exact .inr rfl
    · exact .inl rfl
  · show add (mul (sub one (Fp61.ofNat (tierOf P (ewmaNext P.alphaF S.ewmaFast score))))
          (sub (sub (Fp61.ofNat P.tierCut) one)
            (Fp61.ofNat (ewmaNext P.alphaF S.ewmaFast score))))
        (mul (Fp61.ofNat (tierOf P (ewmaNext P.alphaF S.ewmaFast score)))
          (sub (Fp61.ofNat (ewmaNext P.alphaF S.ewmaFast score)) (Fp61.ofNat P.tierCut))) =
      bitsVal (natBits 16
        (if P.tierCut ≤ ewmaNext P.alphaF S.ewmaFast score then
          ewmaNext P.alphaF S.ewmaFast score - P.tierCut
        else P.tierCut - 1 - ewmaNext P.alphaF S.ewmaFast score))
    unfold tierOf
    by_cases hc : P.tierCut ≤ ewmaNext P.alphaF S.ewmaFast score
    · simp only [hc, ↓reduceIte]
      rw [bitsVal_natBits 16 _ (by omega),
        show sub (one : Fp61) (Fp61.ofNat 1) = zero by decide, LawfulCommRing.zero_mul,
        LawfulCommRing.zero_add, ← one_eq_ofNat, LawfulCommRing.one_mul, sub_eq_iff,
        ← Fp61.ofNat_add_ring]
      congr 1; omega
    · simp only [hc, ↓reduceIte]
      rw [bitsVal_natBits 16 _ (by omega),
        show sub (one : Fp61) (Fp61.ofNat 0) = one by decide, LawfulCommRing.one_mul,
        ← zero_eq_ofNat, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
      exact gap_eq (by omega)

/-! ## 4. Rollback slashing -/

/-- The rollback tag of one use of a state: the line `base + slope * x` at the call point `x`. -/
def slashTag (base slope x : Fp61) : Fp61 := add base (mul slope x)

/-- The intercept of the line through `(x1, t1)` and `(x2, t2)`. -/
def extractSlashSecret (x1 t1 x2 t2 : Fp61) : Fp61 :=
  mul (sub (mul t1 x2) (mul t2 x1)) (Fp61.inv (sub x2 x1))

/-- The slope of the line through `(x1, t1)` and `(x2, t2)`. -/
def extractSlashSlope (x1 t1 x2 t2 : Fp61) : Fp61 :=
  mul (sub t2 t1) (Fp61.inv (sub x2 x1))

private theorem mul_inv_cancel' {a : Fp61} (h : a ≠ zero) : mul a (Fp61.inv a) = one :=
  Fp61.mul_inv_cancel a h

private theorem sub_ne_zero {x1 x2 : Fp61} (h : x1 ≠ x2) : sub x2 x1 ≠ zero :=
  fun hz => h (LawfulCommRing.eq_of_sub_eq_zero hz).symm

/-- **Two uses of one state reveal the slashing secret.** Tags at two distinct call points under
    the same base and slope give back the base. -/
theorem extract_slash_secret_of_rollback (b k x1 x2 : Fp61) (hne : x1 ≠ x2) :
    extractSlashSecret x1 (slashTag b k x1) x2 (slashTag b k x2) = b := by
  have hnum : sub (mul (slashTag b k x1) x2) (mul (slashTag b k x2) x1) = mul b (sub x2 x1) := by
    rw [sub_eq_iff]
    unfold slashTag
    rw [LawfulCommRing.right_distrib, LawfulCommRing.right_distrib, LawfulCommRing.mul_sub,
      ← LawfulCommRing.add_assoc, LawfulCommRing.sub_add_cancel,
      LawfulCommRing.mul_assoc k x1 x2, LawfulCommRing.mul_assoc k x2 x1,
      LawfulCommRing.mul_comm x1 x2]
  unfold extractSlashSecret
  rw [hnum, LawfulCommRing.mul_assoc, mul_inv_cancel' (sub_ne_zero hne), LawfulCommRing.mul_one]

/-- Two uses also reveal the per-epoch slope. -/
theorem extract_slash_slope_of_rollback (b k x1 x2 : Fp61) (hne : x1 ≠ x2) :
    extractSlashSlope x1 (slashTag b k x1) x2 (slashTag b k x2) = k := by
  have hnum : sub (slashTag b k x2) (slashTag b k x1) = mul k (sub x2 x1) := by
    rw [sub_eq_iff]
    unfold slashTag
    rw [LawfulCommRing.mul_sub, LawfulCommRing.add_comm b (mul k x1),
      ← LawfulCommRing.add_assoc, LawfulCommRing.sub_add_cancel, LawfulCommRing.add_comm]
  unfold extractSlashSlope
  rw [hnum, LawfulCommRing.mul_assoc, mul_inv_cancel' (sub_ne_zero hne), LawfulCommRing.mul_one]

/-- Limbwise tags of a multi-limb secret. -/
def slashTags (bs ks : List Fp61) (x : Fp61) : List Fp61 :=
  List.zipWith (fun b k => slashTag b k x) bs ks

/-- Limbwise extraction. -/
def extractSlashSecrets (x1 : Fp61) (ts1 : List Fp61) (x2 : Fp61) (ts2 : List Fp61) : List Fp61 :=
  List.zipWith (fun t1 t2 => extractSlashSecret x1 t1 x2 t2) ts1 ts2

/-- Two uses reveal every limb of the slashing secret. -/
theorem extract_slash_secrets_of_rollback (x1 x2 : Fp61) (hne : x1 ≠ x2) :
    ∀ (bs ks : List Fp61), bs.length = ks.length →
      extractSlashSecrets x1 (slashTags bs ks x1) x2 (slashTags bs ks x2) = bs
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | b :: bs, k :: ks, h => by
    have ih := extract_slash_secrets_of_rollback x1 x2 hne bs ks (by simpa using h)
    unfold extractSlashSecrets slashTags at ih ⊢
    simp only [List.zipWith_cons_cons]
    rw [extract_slash_secret_of_rollback b k x1 x2 hne, ih]

/-- With equal call points the extractor returns zero, whatever the tags. -/
theorem extractSlashSecret_same_point (x t1 t2 : Fp61) :
    extractSlashSecret x t1 x t2 = zero := by
  unfold extractSlashSecret
  rw [LawfulCommRing.sub_self]
  change mul _ (Fp61.inv Fp61.zero) = zero
  rw [show Fp61.inv Fp61.zero = (zero : Fp61) from rfl, LawfulCommRing.mul_zero]

/-- **A single use hides the base.** At a nonzero call point, for every candidate base `b` and
    every observed tag `t` exactly one slope explains the observation, namely `(t - b) / x`. A
    uniformly random slope therefore gives the same tag distribution for every base. -/
theorem rollback_slope_uniform_single_use (x : Fp61) (hx : x ≠ zero) (b t : Fp61) :
    slashTag b (mul (sub t b) (Fp61.inv x)) x = t ∧
      ∀ k : Fp61, slashTag b k x = t → k = mul (sub t b) (Fp61.inv x) := by
  have hexists : slashTag b (mul (sub t b) (Fp61.inv x)) x = t := by
    unfold slashTag
    rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (Fp61.inv x) x, mul_inv_cancel' hx,
      LawfulCommRing.mul_one, LawfulCommRing.add_sub_cancel_left]
  refine ⟨hexists, fun k hk => ?_⟩
  have h2 : add b (mul k x) = add b (mul (mul (sub t b) (Fp61.inv x)) x) := hk.trans hexists.symm
  exact LawfulIntegralDomain.mul_right_cancel hx (LawfulCommRing.add_left_cancel h2)

/-- One observation `(x, t)` with `x ≠ 0` does not separate two bases: each is explained by
    exactly one slope. -/
theorem single_use_consistent_with_every_base (x : Fp61) (hx : x ≠ zero) (b b' t : Fp61) :
    (∃ k : Fp61, slashTag b k x = t ∧ ∀ k₂ : Fp61, slashTag b k₂ x = t → k₂ = k) ∧
    (∃ k' : Fp61, slashTag b' k' x = t ∧ ∀ k₂ : Fp61, slashTag b' k₂ x = t → k₂ = k') :=
  ⟨⟨_, rollback_slope_uniform_single_use x hx b t⟩,
   ⟨_, rollback_slope_uniform_single_use x hx b' t⟩⟩

/-- **A single use hides the base, as a statement about distributions.** `tagCount b x t` is the
    number of slopes, among all `p61` of them, whose tag at `x` is `t`. -/
def tagCount (b x t : Fp61) : Nat :=
  (List.range p61).countP fun i => decide (slashTag b (Fp61.ofNat i) x = t)

private theorem countP_range_unique (p : Nat → Bool) (j : Nat) :
    ∀ n : Nat, (∀ i, i < n → (p i = true ↔ i = j)) →
      (List.range n).countP p = if j < n then 1 else 0
  | 0, _ => by simp
  | n + 1, h => by
    have ih := countP_range_unique p j n (fun i hi => h i (by omega))
    rw [List.range_succ, List.countP_append, ih]
    by_cases hj : j = n
    · subst hj
      have hp : p j = true := (h j (by omega)).2 rfl
      simp [hp]
    · have hp : p n = false := by
        cases hpn : p n with
        | false => rfl
        | true => exact absurd ((h n (by omega)).1 hpn) (fun e => hj e.symm)
      by_cases hlt : j < n
      · have hlt' : j < n + 1 := by omega
        simp [hp, hlt, hlt']
      · have hlt' : ¬ j < n + 1 := by omega
        simp [hp, hlt, hlt']

/-- At a nonzero call point every tag value is produced by exactly one of the `p61` slopes,
    whatever the base: under a uniformly random slope the tag is uniform on the field. -/
theorem tagCount_eq_one (x : Fp61) (hx : x ≠ zero) (b t : Fp61) : tagCount b x t = 1 := by
  obtain ⟨hex, huniq⟩ := rollback_slope_uniform_single_use x hx b t
  have hk : (mul (sub t b) (Fp61.inv x)).val < p61 := (mul (sub t b) (Fp61.inv x)).isLt
  have hc := countP_range_unique (fun i => decide (slashTag b (Fp61.ofNat i) x = t))
    (mul (sub t b) (Fp61.inv x)).val p61 (fun i hi => by
      rw [decide_eq_true_iff]
      constructor
      · intro h
        rw [← huniq _ h]
        exact (Nat.mod_eq_of_lt hi).symm
      · intro h
        subst h
        have hof : Fp61.ofNat (mul (sub t b) (Fp61.inv x)).val = mul (sub t b) (Fp61.inv x) :=
          Fp61.ext (Nat.mod_eq_of_lt hk)
        rw [hof]
        exact hex)
  unfold tagCount
  rw [hc]
  simp only [hk, ↓reduceIte]

/-- **Single-use hiding.** For a uniformly random slope the distribution of the tag at a nonzero
    call point is the same function of `t` for every two bases. -/
theorem single_use_tag_distribution_independent_of_base (x : Fp61) (hx : x ≠ zero)
    (b b' : Fp61) : tagCount b x = tagCount b' x :=
  funext fun t => (tagCount_eq_one x hx b t).trans (tagCount_eq_one x hx b' t).symm

/-- At the call point zero the tag is the base. -/
theorem slashTag_zero_point (b k : Fp61) : slashTag b k zero = b := by
  unfold slashTag
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

/-! ## 5. Envelope: commitment, nullifier, call point and public view

The hash is a parameter; its only property used is the absence of a collision among the inputs a
statement names, the alternative `CollisionIn H qs` in each conclusion. The proof system is not modelled: `Opens` is the
statement a verified turn proof establishes. Accumulator membership is the predicate `issued`. -/

/-- Twelve rate inputs to four limbs. -/
abbrev Hash := List Fp61 → Limbs4

/-- Two distinct inputs among `qs` with one digest. That some two inputs collide is true of every
hash by counting; `qs` are the inputs the statement at hand hashed, so a collision here is one its
prover found. -/
def CollisionIn (H : Hash) (qs : List (List Fp61)) : Prop :=
  ∃ a ∈ qs, ∃ b ∈ qs, a ≠ b ∧ H a = H b

theorem CollisionIn.mono {H : Hash} {qs qs' : List (List Fp61)} (h : CollisionIn H qs)
    (hs : ∀ q ∈ qs, q ∈ qs') : CollisionIn H qs' := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, hs a ha, b, hs b hb, hab⟩

theorem CollisionIn.pair {H : Hash} {a b : List Fp61} (hne : a ≠ b) (h : H a = H b) :
    CollisionIn H [a, b] :=
  ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, hne, h⟩

abbrev Salt := Fp61 × Fp61

/-- Inputs of the state commitment: `(1, epoch, spend, ewmaFast, ewmaSlow, capMask, base, salt)`. -/
def commitInput (S : State) (salt : Salt) : List Fp61 :=
  [Fp61.ofNat 1, Fp61.ofNat S.epoch, Fp61.ofNat S.spend, Fp61.ofNat S.ewmaFast,
   Fp61.ofNat S.ewmaSlow, Fp61.ofNat S.capMask, S.slashBase.l0, S.slashBase.l1, S.slashBase.l2,
   S.slashBase.l3, salt.1, salt.2]

/-- Inputs of a derivation keyed by the secret: `(dom, epoch, base, 0, 0, 0, 0, 0, 0)`. -/
def keyedInput (dom : Nat) (base : Limbs4) (epoch : Nat) : List Fp61 :=
  [Fp61.ofNat dom, Fp61.ofNat epoch, base.l0, base.l1, base.l2, base.l3,
   zero, zero, zero, zero, zero, zero]

def commitment (H : Hash) (S : State) (salt : Salt) : Limbs4 := H (commitInput S salt)

/-- The nullifier of the state with secret `base` at `epoch`. -/
def nullifier (H : Hash) (base : Limbs4) (epoch : Nat) : Limbs4 := H (keyedInput 2 base epoch)

/-- The slope of the slash line of the state with secret `base` at `epoch`. -/
def slope (H : Hash) (base : Limbs4) (epoch : Nat) : Limbs4 := H (keyedInput 3 base epoch)

/-- Under the invariant the commitment input determines the state and the salt: no two epochs,
    spends, averages or masks in range share a field encoding. -/
theorem commitInput_inj {S S' : State} {salt salt' : Salt} (hS : S.Inv) (hS' : S'.Inv)
    (h : commitInput S salt = commitInput S' salt') : S = S' ∧ salt = salt' := by
  obtain ⟨hf, hs, hsp, hm, he⟩ := hS
  obtain ⟨hf', hs', hsp', hm', he'⟩ := hS'
  have hp := p61_val
  have g : ∀ i : Nat, (commitInput S salt).getD i zero = (commitInput S' salt').getD i zero :=
    fun i => by rw [h]
  have h1 : Fp61.ofNat S.epoch = Fp61.ofNat S'.epoch := g 1
  have h2 : Fp61.ofNat S.spend = Fp61.ofNat S'.spend := g 2
  have h3 : Fp61.ofNat S.ewmaFast = Fp61.ofNat S'.ewmaFast := g 3
  have h4 : Fp61.ofNat S.ewmaSlow = Fp61.ofNat S'.ewmaSlow := g 4
  have h5 : Fp61.ofNat S.capMask = Fp61.ofNat S'.capMask := g 5
  have b0 : S.slashBase.l0 = S'.slashBase.l0 := g 6
  have b1 : S.slashBase.l1 = S'.slashBase.l1 := g 7
  have b2 : S.slashBase.l2 = S'.slashBase.l2 := g 8
  have b3 : S.slashBase.l3 = S'.slashBase.l3 := g 9
  have s0 : salt.1 = salt'.1 := g 10
  have s1 : salt.2 = salt'.2 := g 11
  have e1 := ofNat_inj (by omega) (by omega) h1
  have e2 := ofNat_inj (by omega) (by omega) h2
  have e3 := ofNat_inj (by omega) (by omega) h3
  have e4 := ofNat_inj (by omega) (by omega) h4
  have e5 := ofNat_inj (by omega) (by omega) h5
  obtain ⟨e, sp, f, sl, c, ⟨a0, a1, a2, a3⟩⟩ := S
  obtain ⟨e', sp', f', sl', c', ⟨a0', a1', a2', a3'⟩⟩ := S'
  obtain ⟨t0, t1⟩ := salt
  obtain ⟨t0', t1'⟩ := salt'
  dsimp only at e1 e2 e3 e4 e5 b0 b1 b2 b3 s0 s1
  subst e1 e2 e3 e4 e5 b0 b1 b2 b3 s0 s1
  exact ⟨rfl, rfl⟩

/-- For epochs in range the keyed input determines the secret and the epoch. -/
theorem keyedInput_inj {dom : Nat} {b b' : Limbs4} {e e' : Nat} (he : e < 2 ^ 40)
    (he' : e' < 2 ^ 40) (h : keyedInput dom b e = keyedInput dom b' e') : b = b' ∧ e = e' := by
  have hp := p61_val
  have g : ∀ i : Nat, (keyedInput dom b e).getD i zero = (keyedInput dom b' e').getD i zero :=
    fun i => by rw [h]
  have h1 : Fp61.ofNat e = Fp61.ofNat e' := g 1
  have b0 : b.l0 = b'.l0 := g 2
  have b1 : b.l1 = b'.l1 := g 3
  have b2 : b.l2 = b'.l2 := g 4
  have b3 : b.l3 = b'.l3 := g 5
  have e1 := ofNat_inj (by omega) (by omega) h1
  obtain ⟨a0, a1, a2, a3⟩ := b
  obtain ⟨a0', a1', a2', a3'⟩ := b'
  dsimp only at b0 b1 b2 b3
  subst e1 b0 b1 b2 b3
  exact ⟨rfl, rfl⟩

/-- Inputs under different domain tags differ. -/
theorem keyedInput_dom_ne {d d' : Nat} (hd : Fp61.ofNat d ≠ Fp61.ofNat d') (b b' : Limbs4)
    (e e' : Nat) : keyedInput d b e ≠ keyedInput d' b' e' :=
  fun h => hd (List.head_eq_of_cons_eq h)

/-- **The commitment binds the whole state.** Two openings of one commitment are the same state
    and salt, or their two inputs collide. -/
theorem commitment_binding (H : Hash) {S S' : State} {salt salt' : Salt} (hS : S.Inv)
    (hS' : S'.Inv) (h : commitment H S salt = commitment H S' salt') :
    CollisionIn H [commitInput S salt, commitInput S' salt'] ∨ (S = S' ∧ salt = salt') := by
  by_cases hq : commitInput S salt = commitInput S' salt'
  · exact .inr (commitInput_inj hS hS' hq)
  · exact .inl (.pair hq h)

/-- **The nullifier binds the secret and the epoch.** -/
theorem nullifier_binding (H : Hash) {b b' : Limbs4} {e e' : Nat} (he : e < 2 ^ 40)
    (he' : e' < 2 ^ 40) (h : nullifier H b e = nullifier H b' e') :
    CollisionIn H [keyedInput 2 b e, keyedInput 2 b' e'] ∨ (b = b' ∧ e = e') := by
  by_cases hq : keyedInput 2 b e = keyedInput 2 b' e'
  · exact .inr (keyedInput_inj he he' hq)
  · exact .inl (.pair hq h)

/-- The call point of a challenge: the challenge itself, with zero replaced by one. -/
def callPoint (c : Fp61) : Fp61 := if c = zero then one else c

theorem callPoint_ne_zero (c : Fp61) : callPoint c ≠ zero := by
  unfold callPoint
  split
  · decide
  · assumption

/-- The slash tag of a four-limb secret, limb by limb. -/
def slashTag4 (base k : Limbs4) (x : Fp61) : Limbs4 :=
  ⟨slashTag base.l0 k.l0 x, slashTag base.l1 k.l1 x, slashTag base.l2 k.l2 x,
   slashTag base.l3 k.l3 x⟩

def extractSlashSecret4 (x1 : Fp61) (t1 : Limbs4) (x2 : Fp61) (t2 : Limbs4) : Limbs4 :=
  ⟨extractSlashSecret x1 t1.l0 x2 t2.l0, extractSlashSecret x1 t1.l1 x2 t2.l1,
   extractSlashSecret x1 t1.l2 x2 t2.l2, extractSlashSecret x1 t1.l3 x2 t2.l3⟩

theorem extract_slash_secret4_of_rollback (b k : Limbs4) (x1 x2 : Fp61) (hne : x1 ≠ x2) :
    extractSlashSecret4 x1 (slashTag4 b k x1) x2 (slashTag4 b k x2) = b := by
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [extractSlashSecret4, slashTag4, extract_slash_secret_of_rollback _ _ _ _ hne]

/-- The slope that explains tag `t` at `x` for the base `b`. -/
def explainingSlope (b t : Limbs4) (x : Fp61) : Limbs4 :=
  ⟨mul (sub t.l0 b.l0) (Fp61.inv x), mul (sub t.l1 b.l1) (Fp61.inv x),
   mul (sub t.l2 b.l2) (Fp61.inv x), mul (sub t.l3 b.l3) (Fp61.inv x)⟩

theorem slashTag4_explainingSlope (x : Fp61) (hx : x ≠ zero) (b t : Limbs4) :
    slashTag4 b (explainingSlope b t x) x = t := by
  obtain ⟨t0, t1, t2, t3⟩ := t
  simp only [slashTag4, explainingSlope, (rollback_slope_uniform_single_use x hx _ _).1]

/-- What a turn shows the provider beyond the call terms the provider chose: the nullifier, the
    successor commitment, the tier bit, the call point and the slash tag. -/
structure TurnView where
  nul : Limbs4
  next : Limbs4
  tier : Nat
  point : Fp61
  tag : Limbs4
  deriving DecidableEq

/-- The view of the turn from `S` to `S'` re-blinded with `salt'`, for the call challenge `c`.
    The call point is `callPoint c`, never zero. -/
def turnView (H : Hash) (P : Policy) (S S' : State) (salt' : Salt) (c : Fp61) : TurnView where
  nul := nullifier H S.slashBase S.epoch
  next := commitment H S' salt'
  tier := tierOf P S'.ewmaFast
  point := callPoint c
  tag := slashTag4 S.slashBase (slope H S.slashBase S.epoch) (callPoint c)

theorem turnView_point_ne_zero (H : Hash) (P : Policy) (S S' : State) (salt' : Salt) (c : Fp61) :
    (turnView H P S S' salt' c).point ≠ zero :=
  callPoint_ne_zero c

/-- The statement a verified turn proof establishes about a view: an issued commitment opens to
    a state satisfying the invariant, the turn of the specification succeeds on it, and the view
    is the one that state, its successor and the challenge determine. -/
structure Opens (H : Hash) (P : Policy) (issued : Limbs4 → Prop) (score cost tool : Nat)
    (c : Fp61) (v : TurnView) (S : State) (salt : Salt) (S' : State) (salt' : Salt) : Prop where
  inv : S.Inv
  member : issued (commitment H S salt)
  turn : step P S score cost tool = some S'
  view : v = turnView H P S S' salt' c

/-- **Two uses of one state reveal the committed slashing secret.** Two opened views with the
    same nullifier at distinct call points come from states with the same secret and epoch, and
    the two tags give that secret; otherwise their two nullifier inputs collide. -/
theorem rollback_reveals_committed_secret (H : Hash) (P : Policy) (issued : Limbs4 → Prop)
    {sc₁ co₁ tl₁ sc₂ co₂ tl₂ : Nat} {c₁ c₂ : Fp61} {v₁ v₂ : TurnView}
    {S₁ S₁' S₂ S₂' : State} {s₁ s₁' s₂ s₂' : Salt}
    (h₁ : Opens H P issued sc₁ co₁ tl₁ c₁ v₁ S₁ s₁ S₁' s₁')
    (h₂ : Opens H P issued sc₂ co₂ tl₂ c₂ v₂ S₂ s₂ S₂' s₂')
    (hnul : v₁.nul = v₂.nul) (hpt : v₁.point ≠ v₂.point) :
    CollisionIn H [keyedInput 2 S₁.slashBase S₁.epoch, keyedInput 2 S₂.slashBase S₂.epoch] ∨
     (S₁.slashBase = S₂.slashBase ∧ S₁.epoch = S₂.epoch ∧
      extractSlashSecret4 v₁.point v₁.tag v₂.point v₂.tag = S₂.slashBase) := by
  rw [h₁.view, h₂.view] at hnul hpt ⊢
  simp only [turnView] at hnul hpt ⊢
  rcases nullifier_binding H h₁.inv.2.2.2.2 h₂.inv.2.2.2.2 hnul with hc | ⟨hb, he⟩
  · exact .inl hc
  · refine .inr ⟨hb, he, ?_⟩
    rw [hb, he]
    exact extract_slash_secret4_of_rollback _ _ _ _ hpt

/-- The provider's decision on a view given the views it has accepted. -/
inductive Verdict where
  | accept
  | replay
  | slash (secret : Limbs4)
  deriving DecidableEq

/-- A view whose nullifier is new is accepted. One whose nullifier was seen at the same call
    point is a replay; at a different call point the provider extracts a secret and slashes. -/
def judge (spent : List TurnView) (v : TurnView) : Verdict :=
  match spent.find? (fun f => decide (f.nul = v.nul)) with
  | none => .accept
  | some f =>
    if f.point = v.point then .replay
    else .slash (extractSlashSecret4 f.point f.tag v.point v.tag)

/-- A nullifier that was seen is never accepted again. -/
theorem judge_refuses_reuse {spent : List TurnView} {v f : TurnView} (hf : f ∈ spent)
    (hn : f.nul = v.nul) : judge spent v ≠ .accept := by
  unfold judge
  cases hfind : spent.find? (fun f => decide (f.nul = v.nul)) with
  | none =>
    have := List.find?_eq_none.mp hfind f hf
    exact absurd hn (by simpa using this)
  | some g =>
    dsimp only
    split <;> exact fun h => Verdict.noConfusion h

/-- **A slash takes the secret committed in the state.** If every accepted view and the new view
    are opened (`opened f` is the state behind the accepted view `f`), the secret in a `slash`
    verdict is the slashing secret of the state behind the new view, or two of those states'
    nullifier inputs collide. -/
theorem judge_slash_is_committed_secret (H : Hash) (P : Policy) (issued : Limbs4 → Prop)
    {spent : List TurnView} {v : TurnView} (opened : TurnView → State)
    (hspent : ∀ f ∈ spent, ∃ (sc co tl : Nat) (c : Fp61) (s : Salt) (S' : State)
      (s' : Salt), Opens H P issued sc co tl c f (opened f) s S' s')
    {sc co tl : Nat} {c : Fp61} {S S' : State} {s s' : Salt}
    (hv : Opens H P issued sc co tl c v S s S' s')
    {secret : Limbs4} (hj : judge spent v = .slash secret) :
    CollisionIn H (keyedInput 2 S.slashBase S.epoch ::
        spent.map fun f => keyedInput 2 (opened f).slashBase (opened f).epoch) ∨
      secret = S.slashBase := by
  unfold judge at hj
  cases hfind : spent.find? (fun f => decide (f.nul = v.nul)) with
  | none => rw [hfind] at hj; exact Verdict.noConfusion hj
  | some g =>
    rw [hfind] at hj
    dsimp only at hj
    have hg : g ∈ spent := List.mem_of_find?_eq_some hfind
    have hn : g.nul = v.nul := by simpa using List.find?_some hfind
    obtain ⟨sc', co', tl', c', t, T', t', hgo⟩ := hspent g hg
    by_cases hpt : g.point = v.point
    · simp only [hpt, ↓reduceIte] at hj
      exact Verdict.noConfusion hj
    · simp only [hpt, ↓reduceIte] at hj
      rcases rollback_reveals_committed_secret H P issued hgo hv hn hpt with hc | ⟨_, _, hx⟩
      · refine .inl (hc.mono fun q hq => ?_)
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
        · rw [List.mem_singleton.mp hq]; exact List.mem_cons_self
      · exact .inr ((Verdict.slash.inj hj).symm.trans hx)

/-! ### What the view exposes -/

/-- `H` with the answer at `q` replaced by `a`. -/
def reprogram (H : Hash) (q : List Fp61) (a : Limbs4) : Hash := fun r => if r = q then a else H r

theorem reprogram_self (H : Hash) (q : List Fp61) (a : Limbs4) : reprogram H q a q = a := by
  simp only [reprogram, ↓reduceIte]

theorem reprogram_of_ne (H : Hash) {q r : List Fp61} (a : Limbs4) (h : r ≠ q) :
    reprogram H q a r = H r := by
  simp only [reprogram, h, ↓reduceIte]

theorem commitInput_ne_keyedInput {d : Nat} (hd : Fp61.ofNat 1 ≠ Fp61.ofNat d) (S : State)
    (salt : Salt) (b : Limbs4) (e : Nat) : commitInput S salt ≠ keyedInput d b e :=
  fun h => hd (List.head_eq_of_cons_eq h)

/-- **The view exposes the tier and nothing else of the state.** Take the view of any turn, and
    any other state and successor whose tier bit is the same. Changing the hash at the three
    inputs the other state queries (its successor commitment, its nullifier, its slope) makes the
    other state produce exactly the same view. So the view is a function of the tier bit and of
    three hash answers; spend, averages, capabilities, epoch and secret enter only through those
    answers. This uses that the call point is nonzero. -/
theorem view_explained_by_any_state (H : Hash) (P : Policy) (S₁ S₁' : State) (salt₁ : Salt)
    (S₂ S₂' : State) (salt₂ : Salt) (c : Fp61)
    (htier : tierOf P S₂'.ewmaFast = tierOf P S₁'.ewmaFast) :
    ∃ H' : Hash,
      turnView H' P S₂ S₂' salt₂ c = turnView H P S₁ S₁' salt₁ c ∧
      ∀ q : List Fp61, q ≠ commitInput S₂' salt₂ → q ≠ keyedInput 2 S₂.slashBase S₂.epoch →
        q ≠ keyedInput 3 S₂.slashBase S₂.epoch → H' q = H q := by
  have h12 : Fp61.ofNat 1 ≠ Fp61.ofNat 2 := by decide
  have h13 : Fp61.ofNat 1 ≠ Fp61.ofNat 3 := by decide
  have h23 : Fp61.ofNat 2 ≠ Fp61.ofNat 3 := by decide
  let v := turnView H P S₁ S₁' salt₁ c
  let qc := commitInput S₂' salt₂
  let qn := keyedInput 2 S₂.slashBase S₂.epoch
  let qs := keyedInput 3 S₂.slashBase S₂.epoch
  let k := explainingSlope S₂.slashBase v.tag (callPoint c)
  have hcn : qc ≠ qn := commitInput_ne_keyedInput h12 _ _ _ _
  have hcs : qc ≠ qs := commitInput_ne_keyedInput h13 _ _ _ _
  have hns : qn ≠ qs := keyedInput_dom_ne h23 _ _ _ _
  refine ⟨reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k, ?_, ?_⟩
  · have e1 : reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k qn = v.nul := by
      rw [reprogram_of_ne _ _ hns, reprogram_self]
    have e2 : reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k qc = v.next := by
      rw [reprogram_of_ne _ _ hcs, reprogram_of_ne _ _ hcn, reprogram_self]
    have e3 : reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k qs = k :=
      reprogram_self _ _ _
    show (⟨_, _, _, _, _⟩ : TurnView) = v
    simp only [nullifier, commitment, slope]
    rw [e1, e2, e3, htier, slashTag4_explainingSlope _ (callPoint_ne_zero c)]
    rfl
  · intro q h1 h2 h3
    rw [reprogram_of_ne _ _ h3, reprogram_of_ne _ _ h2, reprogram_of_ne _ _ h1]

/-! ### Issuer token -/

/-- The message of an issuer token: commitment `C` admitted at issuer epoch `e`. -/
def tokenMessage (C : Limbs4) (e : Nat) : List Fp61 :=
  [Fp61.ofNat 6, C.l0, C.l1, C.l2, C.l3, Fp61.ofNat e]

theorem tokenMessage_inj {C C' : Limbs4} {e e' : Nat} (he : e < 2 ^ 40) (he' : e' < 2 ^ 40)
    (h : tokenMessage C e = tokenMessage C' e') : C = C' ∧ e = e' := by
  have hp := p61_val
  have g : ∀ i : Nat, (tokenMessage C e).getD i zero = (tokenMessage C' e').getD i zero :=
    fun i => by rw [h]
  have b0 : C.l0 = C'.l0 := g 1
  have b1 : C.l1 = C'.l1 := g 2
  have b2 : C.l2 = C'.l2 := g 3
  have b3 : C.l3 = C'.l3 := g 4
  have h5 : Fp61.ofNat e = Fp61.ofNat e' := g 5
  have e1 := ofNat_inj (by omega) (by omega) h5
  obtain ⟨a0, a1, a2, a3⟩ := C
  obtain ⟨a0', a1', a2', a3'⟩ := C'
  dsimp only at b0 b1 b2 b3
  subst e1 b0 b1 b2 b3
  exact ⟨rfl, rfl⟩

/-- A signature scheme under one issuer key, with the issuer's log of admissions. In the
    implementation a token is a signed accumulator root with an inclusion path; `verify` is the
    statement those two establish. -/
structure TokenScheme (Sig : Type) where
  verify : List Fp61 → Sig → Prop
  admitted : Limbs4 → Nat → Prop

/-- Unforgeability with an honest log: an accepted message is the token message of a logged
    admission at an epoch in range. -/
def TokenScheme.Unforgeable {Sig : Type} (T : TokenScheme Sig) : Prop :=
  ∀ (m : List Fp61) (σ : Sig), T.verify m σ →
    ∃ (C : Limbs4) (e : Nat), e < 2 ^ 40 ∧ T.admitted C e ∧ m = tokenMessage C e

/-- **A token binds its commitment and epoch.** A token that verifies for `(C, e)` was issued
    for exactly that pair. -/
theorem token_binds_commitment_and_epoch {Sig : Type} (T : TokenScheme Sig)
    (hT : T.Unforgeable) {C : Limbs4} {e : Nat} {σ : Sig} (he : e < 2 ^ 40)
    (hv : T.verify (tokenMessage C e) σ) : T.admitted C e := by
  obtain ⟨C', e', he', hadm, hm⟩ := hT _ _ hv
  obtain ⟨hC, hE⟩ := tokenMessage_inj he he' hm
  rw [hC, hE]
  exact hadm

/-- **A token authenticates one state.** A verified token on a commitment was issued for it, and
    every opening of that commitment under the invariant is the same state, epoch and secret
    included, with the same salt; otherwise the two openings' inputs collide. -/
theorem token_authenticates_one_state {Sig : Type} (T : TokenScheme Sig) (hT : T.Unforgeable)
    (H : Hash) {S S' : State} {salt salt' : Salt} {e : Nat} {σ : Sig} (he : e < 2 ^ 40)
    (hS : S.Inv) (hS' : S'.Inv) (hv : T.verify (tokenMessage (commitment H S salt) e) σ)
    (hopen : commitment H S' salt' = commitment H S salt) :
    T.admitted (commitment H S salt) e ∧
      (CollisionIn H [commitInput S' salt', commitInput S salt] ∨ (S' = S ∧ salt' = salt)) :=
  ⟨token_binds_commitment_and_epoch T hT he hv, commitment_binding H hS' hS hopen⟩

/-- The source state of an opened view was admitted by the issuer, when membership is carried by
    verified tokens. -/
theorem opened_source_was_admitted {Sig : Type} (T : TokenScheme Sig) (hT : T.Unforgeable)
    (H : Hash) (P : Policy) {sc co tl : Nat} {c : Fp61} {v : TurnView} {S S' : State}
    {s s' : Salt}
    (h : Opens H P (fun C => ∃ (e : Nat) (σ : Sig), e < 2 ^ 40 ∧ T.verify (tokenMessage C e) σ)
      sc co tl c v S s S' s') :
    ∃ e : Nat, e < 2 ^ 40 ∧ T.admitted (commitment H S s) e := by
  obtain ⟨e, σ, he, hv⟩ := h.member
  exact ⟨e, he, token_binds_commitment_and_epoch T hT he hv⟩

/-! ## 6. Falsifiers -/

def zeroLimbs : Limbs4 := ⟨zero, zero, zero, zero⟩

/-- Base `1234567`, slope `7654321`: the tags at `x = 5` and `x = 9` give the base back, and the
    same tag presented twice at `x = 5` does not. -/
theorem falsifier_rollback_two_uses_leak_secret :
    (extractSlashSecret (Fp61.ofNat 5) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 5))
        (Fp61.ofNat 9) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 9)) =
      Fp61.ofNat 1234567) ∧
    (extractSlashSecret (Fp61.ofNat 5) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 5))
        (Fp61.ofNat 5) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 5)) ≠
      Fp61.ofNat 1234567) :=
  ⟨extract_slash_secret_of_rollback _ _ _ _ (by decide),
   by rw [extractSlashSecret_same_point]; decide⟩

/-- One state used for two calls: the first view is accepted, the same view again is a replay,
    and a view of the same state at another call point is refused with the state's own secret
    extracted. A provider that kept no nullifier set (`judge []`) accepts the second use. -/
theorem falsifier_second_use_of_a_state_is_slashed :
    ∀ (H : Hash) (P : Policy) (S S₁' S₂' : State) (s₁ s₂ : Salt) (c₁ c₂ : Fp61),
      callPoint c₁ ≠ callPoint c₂ →
      judge [] (turnView H P S S₁' s₁ c₁) = .accept ∧
      judge [turnView H P S S₁' s₁ c₁] (turnView H P S S₁' s₁ c₁) = .replay ∧
      judge [turnView H P S S₁' s₁ c₁] (turnView H P S S₂' s₂ c₂) = .slash S.slashBase ∧
      judge [] (turnView H P S S₂' s₂ c₂) = .accept :=
  fun H P S S₁' S₂' s₁ s₂ c₁ c₂ hne => by
    refine ⟨rfl, ?_, ?_, rfl⟩
    · simp [judge, turnView]
    · simp [judge, turnView, hne, extract_slash_secret4_of_rollback _ _ _ _ hne]

/-- At the call point zero the tag is the secret itself, so two states with different secrets
    have different tags under every pair of slopes: no choice of hash answers hides the secret.
    `callPoint` never returns zero. -/
theorem falsifier_zero_call_point_leaks_secret :
    (∀ b k : Limbs4, slashTag4 b k zero = b) ∧
    (∀ b b' k k' : Limbs4, b ≠ b' → slashTag4 b k zero ≠ slashTag4 b' k' zero) ∧
    callPoint zero = one :=
  have h : ∀ b k : Limbs4, slashTag4 b k zero = b := fun b k => by
    obtain ⟨b0, b1, b2, b3⟩ := b
    simp only [slashTag4, slashTag_zero_point]
  ⟨h, fun b b' k k' hne heq => hne (by rw [← h b k, ← h b' k', heq]), rfl⟩

/-- A view that also carried the spend total would separate two states of the same tier, and
    views of different tiers differ under every pair of hashes. -/
theorem falsifier_view_with_another_field_separates_states :
    (∀ (H H' : Hash) (P : Policy) (S₁ S₁' S₂ S₂' : State) (s₁ s₂ : Salt) (c : Fp61),
      S₁'.spend ≠ S₂'.spend →
      (turnView H P S₁ S₁' s₁ c, S₁'.spend) ≠ (turnView H' P S₂ S₂' s₂ c, S₂'.spend)) ∧
    (∀ (H H' : Hash) (P : Policy) (S₁ S₁' S₂ S₂' : State) (s₁ s₂ : Salt) (c : Fp61),
      tierOf P S₁'.ewmaFast ≠ tierOf P S₂'.ewmaFast →
      turnView H P S₁ S₁' s₁ c ≠ turnView H' P S₂ S₂' s₂ c) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hne heq => hne (congrArg Prod.snd heq),
   fun _ _ _ _ _ _ _ _ _ _ hne heq => hne (congrArg TurnView.tier heq)⟩

/-- Without the 40-bit epoch range the encodings alias: epoch `p61` has the nullifier input and
    the token message of epoch `0`. -/
theorem falsifier_epoch_out_of_range_aliases :
    (∀ b : Limbs4, keyedInput 2 b p61 = keyedInput 2 b 0) ∧
    (∀ C : Limbs4, tokenMessage C p61 = tokenMessage C 0) ∧
    ¬ (p61 < 2 ^ 40) ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨2 ^ 40 - 1, 0, 0, 0, 1, zeroLimbs⟩ 0 1 0 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨2 ^ 40 - 2, 0, 0, 0, 1, zeroLimbs⟩ 0 1 0 =
      some ⟨2 ^ 40 - 1, 1, 0, 0, 1, zeroLimbs⟩ :=
  have h : Fp61.ofNat p61 = Fp61.ofNat 0 := by decide
  ⟨fun b => by simp only [keyedInput, h], fun C => by simp only [tokenMessage, h], by decide,
   by decide, by decide⟩

/-- Weight `1/2`, old average `0`, score `65535`: the true new average is `32767`. Without the
    16-bit bound on the remainder the update equation also accepts the new average `0` with
    remainder `2147450880`. The full relation refuses every witness with that average and accepts
    the honest one. -/
theorem falsifier_ewma_overflow_without_range_check :
    (add (mul (Fp61.ofNat (65536 - 32768)) (Fp61.ofNat 0))
        (mul (Fp61.ofNat 32768) (Fp61.ofNat 65535)) =
      add (mul (Fp61.ofNat 0) (Fp61.ofNat 65536)) (Fp61.ofNat 2147450880)) ∧
    ewmaNext 32768 0 65535 = 32767 ∧
    Fp61.ofNat 0 ≠ Fp61.ofNat (ewmaNext 32768 0 65535) ∧
    ¬ (2147450880 < 2 ^ 16) ∧
    (∀ (w : TurnWitness) (tier : Nat), w.efN = Fp61.ofNat 0 →
      ¬ TurnRel ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 0, 0, 0, 1, zeroLimbs⟩
        65535 1 0 tier w) ∧
    TurnRel ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 0, 0, 0, 1, zeroLimbs⟩ 65535 1 0
      (tierOf ⟨32768, 4096, 65536, 65536, 32768, 200⟩ 32767)
      (turnWitness ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 0, 0, 0, 1, zeroLimbs⟩
        ⟨1, 1, 32767, 4095, 1, zeroLimbs⟩ 65535) :=
  have hP : Policy.WF ⟨32768, 4096, 65536, 65536, 32768, 200⟩ := by unfold Policy.WF; decide
  have hS : State.Inv ⟨0, 0, 0, 0, 1, zeroLimbs⟩ := by unfold State.Inv; decide
  have hstep : step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 0, 0, 0, 1, zeroLimbs⟩ 65535 1 0 =
      some ⟨1, 1, 32767, 4095, 1, zeroLimbs⟩ := by decide
  ⟨by decide, by decide, by decide, by decide,
   fun w tier h0 hrel => by
     obtain ⟨S', hs, hef, _⟩ := turnRel_sound _ _ _ _ _ tier w hP hS (by decide) (by decide) hrel
     rw [hstep] at hs
     rw [← Option.some.inj hs, h0] at hef
     exact absurd hef (by decide),
   turnRel_complete _ _ _ _ _ _ hP hS hstep⟩

/-- Spend `10`, cost `100`, cap `50`: the field difference `cap - (spend + cost)` exists (it is
    `p61 - 60`), so the equations without the 40-bit slack decomposition accept a turn that the
    specification rejects. -/
theorem falsifier_overspend_without_slack_range :
    (sub (Fp61.ofNat 50) (add (Fp61.ofNat 10) (Fp61.ofNat 100)) = Fp61.ofNat (p61 - 60)) ∧
    ¬ (p61 - 60 < 2 ^ 40) ∧
    ¬ (10 + 100 ≤ 50) ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 50⟩ ⟨0, 10, 0, 0, 1, zeroLimbs⟩ 0 100 0 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 10, 0, 0, 1, zeroLimbs⟩ 0 100 0 =
      some ⟨1, 110, 0, 0, 1, zeroLimbs⟩ := by
  decide

/-- Capability mask `0b0101`: tool `2` is granted, tool `1` and the out-of-range tool `32` are
    refused. -/
theorem falsifier_missing_capability_bit_rejected :
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5, zeroLimbs⟩ 0 1 1 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5, zeroLimbs⟩ 0 1 32 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5, zeroLimbs⟩ 0 1 2 =
      some ⟨8, 11, 0, 0, 5, zeroLimbs⟩ := by
  decide

/-- A score that pushes the fast average to its threshold is refused: weight `1/2`, average
    `30000`, score `40000`, threshold `35000` gives exactly `35000`. -/
theorem falsifier_threshold_reached_rejected :
    ewmaNext 32768 30000 40000 = 35000 ∧
    step ⟨32768, 4096, 35000, 65536, 32768, 200⟩ ⟨0, 0, 30000, 0, 1, zeroLimbs⟩ 40000 1 0 = none ∧
    step ⟨32768, 4096, 35001, 65536, 32768, 200⟩ ⟨0, 0, 30000, 0, 1, zeroLimbs⟩ 40000 1 0 =
      some ⟨1, 1, 35000, 2500, 1, zeroLimbs⟩ := by
  decide

end Dsig.Policy.StatefulGuardrail
