import Dsig.Piop.Core
import Dsig.Tooth

/-! # `Dsig.Policy.StatefulGuardrail` — stateful capability and risk envelope, specification level

An agent carries a hidden state `(epoch, spend, ewmaFast, ewmaSlow, capMask)` together with a
slashing secret. Each turn the provider supplies a risk score and a cost, and the agent moves to
the next state.

1. `step` is the executable integer specification of one turn: two exponentially weighted moving
   averages in Q16 fixed point, their thresholds, the spend cap and the capability bit.
2. `TurnRel` is the same turn written as equations over `Fp61` with bit decompositions, in the
   shape of the emitted transition gates. `turnRel_sound` shows that these equations force the
   integer specification (no reduction modulo `p61` can occur), and `turnRel_complete` that every
   successful `step` has a witness.
3. `slashTag base slope x = base + slope * x` is the per-turn rollback tag. Two tags under one
   slope at distinct points give the base (`extract_slash_secret_of_rollback`); one tag is
   consistent with every base through exactly one slope (`rollback_slope_uniform_single_use`).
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

/-- The arithmetic part of the agent state. -/
structure State where
  epoch : Nat
  spend : Nat
  ewmaFast : Nat
  ewmaSlow : Nat
  capMask : Nat
  deriving DecidableEq, Repr

def State.Inv (S : State) : Prop :=
  S.ewmaFast < 2 ^ 16 ∧ S.ewmaSlow < 2 ^ 16 ∧ S.spend < 2 ^ 40 ∧ S.capMask < 2 ^ 32

/-- `((2^16 - alpha) * ewma + alpha * score) >> 16`. -/
def ewmaNext (alpha ewma score : Nat) : Nat :=
  ((65536 - alpha) * ewma + alpha * score) / 65536

/-- One turn. `none` when a threshold, the spend cap or the capability check fails. -/
def step (P : Policy) (S : State) (score cost tool : Nat) : Option State :=
  if ewmaNext P.alphaF S.ewmaFast score < P.tauF ∧
      ewmaNext P.alphaS S.ewmaSlow score < P.tauS ∧
      S.spend + cost ≤ P.spendCap ∧ tool < 32 ∧ S.capMask.testBit tool = true then
    some
      { epoch := S.epoch + 1
        spend := S.spend + cost
        ewmaFast := ewmaNext P.alphaF S.ewmaFast score
        ewmaSlow := ewmaNext P.alphaS S.ewmaSlow score
        capMask := S.capMask }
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
  obtain ⟨hef, hes, hsp, hmask⟩ := hS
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
  refine ⟨{ epoch := S.epoch + 1, spend := S.spend + cost,
            ewmaFast := ewmaNext P.alphaF S.ewmaFast score,
            ewmaSlow := ewmaNext P.alphaS S.ewmaSlow score, capMask := S.capMask },
    ?_, hfv, hsv, hspendN, ?_,
    ⟨Nat.lt_of_lt_of_le hflt hτF, Nat.lt_of_lt_of_le hslt hτS,
      by show S.spend + cost < 2 ^ 40; omega, hmask⟩, htier⟩
  · have hc : ewmaNext P.alphaF S.ewmaFast score < P.tauF ∧
        ewmaNext P.alphaS S.ewmaSlow score < P.tauS ∧
        S.spend + cost ≤ P.spendCap ∧ tool < 32 ∧ S.capMask.testBit tool = true :=
      ⟨hflt, hslt, by omega, htool, hbit⟩
    simp only [step, hc, and_self, ↓reduceIte]
  · rw [h.epoch_update, one_eq_ofNat, ← Fp61.ofNat_add_ring]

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
  obtain ⟨hef, hes, hsp, hmask⟩ := hS
  unfold step at hstep
  split at hstep
  case isFalse => exact absurd hstep (by simp)
  case isTrue hc =>
  obtain ⟨hflt, hslt, hle, htool, hbit⟩ := hc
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
      efBits_bool := natBits_isBits _ _
      remFBits_bool := natBits_isBits _ _
      gapFBits_bool := natBits_isBits _ _
      esBits_bool := natBits_isBits _ _
      remSBits_bool := natBits_isBits _ _
      gapSBits_bool := natBits_isBits _ _
      spendBits_bool := natBits_isBits _ _
      slackBits_bool := natBits_isBits _ _
      capBits_bool := natBits_isBits _ _
      tierBits_bool := natBits_isBits _ _ }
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

/-! ## 5. Falsifiers -/

/-- Base `1234567`, slope `7654321`: the tags at `x = 5` and `x = 9` give the base back, and the
    same tag presented twice at `x = 5` does not. -/
#tooth tooth_rollback_two_uses_leak_secret :
    (extractSlashSecret (Fp61.ofNat 5) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 5))
        (Fp61.ofNat 9) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 9)) =
      Fp61.ofNat 1234567) ∧
    (extractSlashSecret (Fp61.ofNat 5) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 5))
        (Fp61.ofNat 5) (slashTag (Fp61.ofNat 1234567) (Fp61.ofNat 7654321) (Fp61.ofNat 5)) ≠
      Fp61.ofNat 1234567) :=
  ⟨extract_slash_secret_of_rollback _ _ _ _ (by decide),
   by rw [extractSlashSecret_same_point]; decide⟩

/-- Weight `1/2`, old average `0`, score `65535`: the true new average is `32767`. Without the
    16-bit bound on the remainder the update equation also accepts the new average `0` with
    remainder `2147450880`. -/
#tooth tooth_ewma_overflow_without_range_check :
    (add (mul (Fp61.ofNat (65536 - 32768)) (Fp61.ofNat 0))
        (mul (Fp61.ofNat 32768) (Fp61.ofNat 65535)) =
      add (mul (Fp61.ofNat 0) (Fp61.ofNat 65536)) (Fp61.ofNat 2147450880)) ∧
    ewmaNext 32768 0 65535 = 32767 ∧
    Fp61.ofNat 0 ≠ Fp61.ofNat (ewmaNext 32768 0 65535) ∧
    ¬ (2147450880 < 2 ^ 16) := by
  decide

/-- Spend `10`, cost `100`, cap `50`: the field difference `cap - (spend + cost)` exists (it is
    `p61 - 60`), so the equations without the 40-bit slack decomposition accept a turn that the
    specification rejects. -/
#tooth tooth_overspend_without_slack_range :
    (sub (Fp61.ofNat 50) (add (Fp61.ofNat 10) (Fp61.ofNat 100)) = Fp61.ofNat (p61 - 60)) ∧
    ¬ (p61 - 60 < 2 ^ 40) ∧
    ¬ (10 + 100 ≤ 50) ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 50⟩ ⟨0, 10, 0, 0, 1⟩ 0 100 0 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 10, 0, 0, 1⟩ 0 100 0 =
      some ⟨1, 110, 0, 0, 1⟩ := by
  decide

/-- Capability mask `0b0101`: tool `2` is granted, tool `1` and the out-of-range tool `32` are
    refused. -/
#tooth tooth_missing_capability_bit_rejected :
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5⟩ 0 1 1 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5⟩ 0 1 32 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5⟩ 0 1 2 =
      some ⟨8, 11, 0, 0, 5⟩ := by
  decide

/-- A score that pushes the fast average to its threshold is refused: weight `1/2`, average
    `30000`, score `40000`, threshold `35000` gives exactly `35000`. -/
#tooth tooth_threshold_reached_rejected :
    ewmaNext 32768 30000 40000 = 35000 ∧
    step ⟨32768, 4096, 35000, 65536, 32768, 200⟩ ⟨0, 0, 30000, 0, 1⟩ 40000 1 0 = none ∧
    step ⟨32768, 4096, 35001, 65536, 32768, 200⟩ ⟨0, 0, 30000, 0, 1⟩ 40000 1 0 =
      some ⟨1, 1, 35000, 2500, 1⟩ := by
  decide

end Dsig.Policy.StatefulGuardrail
