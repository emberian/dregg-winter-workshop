-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.K192Field
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Policy.StatefulGuardrail` — stateful capability and risk envelope, specification level

An agent carries a hidden state `(epoch, spend, ewmaFast, ewmaSlow, capMask, base)`. Each turn the
provider supplies a risk score and a cost, and the agent moves to the next state.

1. `step` is the executable integer specification of one turn: two exponentially weighted moving
   averages in Q16 fixed point, their thresholds, the spend cap, the capability bit and the 40-bit
   epoch range.
2. `slashTag base slope x = base + slope * x` over `GF(2^192)` is the per-turn rollback tag. Two tags
   under one slope at distinct points give the base (`extract_slash_secret_of_rollback`). At a nonzero
   point every tag is explained, for every base, by exactly one slope
   (`rollback_slope_uniform_single_use`), so under a uniform slope the tag is uniform whatever the base.
3. The envelope: salted commitment, per-epoch nullifier and slope as values of a hash `H` on tagged
   word strings, the nonzero call point, the public `TurnView`, and the provider's `judge`.
   `commitment_binding` and `nullifier_binding` hold up to a collision among the inputs they name.
   `rollback_reveals_committed_secret` and `judge_slash_is_committed_secret` tie the extracted
   secret to the committed state's. `view_explained_by_any_state` says the view carries the tier bit
   and three hash answers and nothing else of the state. `token_authenticates_one_state` is the issuer
   token.

Not modelled: the proof system (a verified proof is the hypothesis `Opens`), the accumulator
(membership is the predicate `issued`), and the hash beyond collisions. `Dsig.Emit.GuardrailSlab` is
the circuit, with `TurboSHAKE256` for `H`.
-/

namespace Dsig.Policy.StatefulGuardrail

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps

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

/-- The slashing secret the deposit is registered under: 192 bits, an element of `GF(2^192)`. -/
structure Secret where
  b0 : BitVec 64
  b1 : BitVec 64
  b2 : BitVec 64
  deriving DecidableEq, Repr

def Secret.words (b : Secret) : List (BitVec 64) := [b.b0, b.b1, b.b2]

def Secret.elt (b : Secret) : K192 := K192.ofW3 b.b0 b.b1 b.b2

theorem Secret.elt_inj {b b' : Secret} (h : b.elt = b'.elt) : b = b' := by
  obtain ⟨h0, h1, h2⟩ := K192.ofW3_inj h
  cases b; cases b'; simp_all

/-- The agent state: five counters and the slashing secret. -/
structure State where
  epoch : Nat
  spend : Nat
  ewmaFast : Nat
  ewmaSlow : Nat
  capMask : Nat
  slashBase : Secret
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

/-- The policy gate in `guardrail_envelope::Policy::is_well_formed`.
Weights exclude both endpoints. Thresholds may equal the Q16 upper endpoint. -/
def Policy.isWellFormed (P : Policy) : Bool :=
  let alpha := fun a : Nat => decide (1 ≤ a) && decide (a < 65536)
  alpha P.alphaF && alpha P.alphaS && decide (P.tauF ≤ 65536) && decide (P.tauS ≤ 65536) &&
    decide (P.tierCut ≤ 65536) && decide (P.spendCap < 2 ^ 40)

theorem Policy.wf_of_check {P : Policy} (h : P.isWellFormed = true) : P.WF := by
  simp only [Policy.isWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨af, bf⟩, as', bs⟩, tf⟩, ts⟩, tc⟩, cap⟩ := h
  exact ⟨af, bf, as', bs, tf, ts, tc, cap⟩

/-- The policy and call-range checks of the provider's step precede the integer turn. -/
def providerStep (P : Policy) (S : State) (score cost tool : Nat) : Option State :=
  if P.isWellFormed && decide (score < 2 ^ 16) && decide (cost < 2 ^ 40) && decide (tool < 32)
  then step P S score cost tool else none

/-- The next commitment can use the same widths. The copied mask needs the old
invariant. The new averages, spend and epoch follow from the accepted turn. -/
theorem providerStep_inv {P : Policy} {S S' : State} {score cost tool : Nat} (inv : S.Inv)
    (h : providerStep P S score cost tool = some S') :
    step P S score cost tool = some S' ∧ S'.Inv := by
  unfold providerStep at h
  split at h
  case isFalse => cases h
  rename_i checks
  simp only [Bool.and_eq_true] at checks
  have wf := Policy.wf_of_check checks.1.1.1
  refine ⟨h, ?_⟩
  unfold step at h
  split at h
  case isFalse => cases h
  rename_i turn
  cases Option.some.inj h
  obtain ⟨_, _, _, _, fast, slow, _, cap⟩ := wf
  obtain ⟨hf, hs, spend, _, _, epoch⟩ := turn
  exact ⟨Nat.lt_of_lt_of_le hf fast, Nat.lt_of_lt_of_le hs slow, Nat.lt_of_le_of_lt spend cap,
    inv.2.2.2.1, epoch⟩

/-- The coarse tier revealed to the provider. -/
def tierOf (P : Policy) (ewmaFast : Nat) : Nat :=
  if P.tierCut ≤ ewmaFast then 1 else 0

/-! ## 2. Rollback slashing -/

/-- The rollback tag of one use of a state: the line `base + slope * x` at the call point `x`. -/
def slashTag (base slope x : K192) : K192 := add base (mul slope x)

/-- The intercept of the line through `(x1, t1)` and `(x2, t2)`. -/
def extractSlashSecret (x1 t1 x2 t2 : K192) : K192 :=
  mul (sub (mul t1 x2) (mul t2 x1)) (LawfulField.inv (sub x2 x1))

private theorem sub_ne_zero {x1 x2 : K192} (h : x1 ≠ x2) : sub x2 x1 ≠ zero :=
  fun hz => h (LawfulCommRing.eq_of_sub_eq_zero hz).symm

private theorem sub_eq_of_eq_add {a b c : K192} (h : a = add c b) : sub a b = c := by
  apply LawfulCommRing.add_right_cancel (c := b)
  rw [LawfulCommRing.sub_add_cancel, h]

/-- **Two uses of one state reveal the slashing secret.** Tags at two distinct call points under
    the same base and slope give back the base. -/
theorem extract_slash_secret_of_rollback (b k x1 x2 : K192) (hne : x1 ≠ x2) :
    extractSlashSecret x1 (slashTag b k x1) x2 (slashTag b k x2) = b := by
  have hnum : sub (mul (slashTag b k x1) x2) (mul (slashTag b k x2) x1) = mul b (sub x2 x1) := by
    apply sub_eq_of_eq_add
    unfold slashTag
    rw [LawfulCommRing.right_distrib, LawfulCommRing.right_distrib, LawfulCommRing.mul_sub,
      ← LawfulCommRing.add_assoc, LawfulCommRing.sub_add_cancel,
      LawfulCommRing.mul_assoc k x1 x2, LawfulCommRing.mul_assoc k x2 x1,
      LawfulCommRing.mul_comm x1 x2]
  unfold extractSlashSecret
  rw [hnum, LawfulCommRing.mul_assoc, LawfulField.mul_inv_cancel _ (sub_ne_zero hne), LawfulCommRing.mul_one]

/-- With equal call points the extractor returns zero, whatever the tags. -/
theorem extractSlashSecret_same_point (x t1 t2 : K192) : extractSlashSecret x t1 x t2 = zero := by
  unfold extractSlashSecret
  rw [LawfulCommRing.sub_self, LawfulField.inv_zero, LawfulCommRing.mul_zero]

/-- The slope that explains tag `t` at `x` for the base `b`. -/
def explainingSlope (b t x : K192) : K192 := mul (sub t b) (LawfulField.inv x)

/-- **A single use hides the base.** At a nonzero call point, for every candidate base `b` and
    every observed tag `t` exactly one slope explains the observation, namely `(t - b) / x`. A
    uniformly random slope therefore gives the same tag distribution for every base. -/
theorem rollback_slope_uniform_single_use (x : K192) (hx : x ≠ zero) (b t : K192) :
    slashTag b (explainingSlope b t x) x = t ∧
      ∀ k : K192, slashTag b k x = t → k = explainingSlope b t x := by
  have hexists : slashTag b (explainingSlope b t x) x = t := by
    unfold slashTag explainingSlope
    rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (LawfulField.inv x) x, LawfulField.mul_inv_cancel _ hx,
      LawfulCommRing.mul_one, LawfulCommRing.add_sub_cancel_left]
  refine ⟨hexists, fun k hk => ?_⟩
  exact LawfulIntegralDomain.mul_right_cancel hx (LawfulCommRing.add_left_cancel (hk.trans hexists.symm))

/-- At the call point zero the tag is the base. -/
theorem slashTag_zero_point (b k : K192) : slashTag b k zero = b := by
  unfold slashTag
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

/-! ## 3. Envelope: commitment, nullifier, call point and public view

The hash is a parameter; its only property used is the absence of a collision among the inputs a
statement names, the alternative `CollisionIn H qs` in each conclusion. The proof system is not
modelled: `Opens` is the statement a verified turn proof establishes. Accumulator membership is the
predicate `issued`. -/

/-- A hash input: a domain tag and the words after it. -/
abbrev Query := List UInt8 × List (BitVec 64)
abbrev Digest := List (BitVec 64)
abbrev Hash := Query → Digest
abbrev Salt := List (BitVec 64)

/-- `"GRDLST2"`, `"GRDLNU2"`, `"GRDLSL2"`: a state's commitment, its nullifier and its slope. -/
def stateTag : List UInt8 := [0x47, 0x52, 0x44, 0x4C, 0x53, 0x54, 0x32]
def nullifierTag : List UInt8 := [0x47, 0x52, 0x44, 0x4C, 0x4E, 0x55, 0x32]
def slopeTag : List UInt8 := [0x47, 0x52, 0x44, 0x4C, 0x53, 0x4C, 0x32]
/-- `"GRDLDK2"`, `"GRDLND2"`, `"GRDLTK2"`: a deposit key, an accumulator node and an issuer token. -/
def depositTag : List UInt8 := [0x47, 0x52, 0x44, 0x4C, 0x44, 0x4B, 0x32]
def nodeTag : List UInt8 := [0x47, 0x52, 0x44, 0x4C, 0x4E, 0x44, 0x32]
def tokenTag : List UInt8 := [0x47, 0x52, 0x44, 0x4C, 0x54, 0x4B, 0x32]

/-- `(epoch, spend, ewmaFast, ewmaSlow, capMask, base, salt)`. -/
def commitInput (S : State) (salt : Salt) : Query :=
  (stateTag, [BitVec.ofNat 64 S.epoch, BitVec.ofNat 64 S.spend, BitVec.ofNat 64 S.ewmaFast,
    BitVec.ofNat 64 S.ewmaSlow, BitVec.ofNat 64 S.capMask] ++ S.slashBase.words ++ salt)

/-- `(epoch, base)` under the tag of a derivation keyed by the secret. -/
def keyedInput (tag : List UInt8) (base : Secret) (epoch : Nat) : Query :=
  (tag, BitVec.ofNat 64 epoch :: base.words)

def commitment (H : Hash) (S : State) (salt : Salt) : Digest := H (commitInput S salt)

/-- The nullifier of the state with secret `base` at `epoch`. -/
def nullifier (H : Hash) (base : Secret) (epoch : Nat) : Digest := H (keyedInput nullifierTag base epoch)

/-- The element of the first three words of a digest. -/
def digestElt (d : Digest) : K192 := K192.ofW3 (d.getD 0 0#64) (d.getD 1 0#64) (d.getD 2 0#64)

/-- The slope of the slash line of the state with secret `base` at `epoch`. -/
def slope (H : Hash) (base : Secret) (epoch : Nat) : K192 := digestElt (H (keyedInput slopeTag base epoch))

theorem digestElt_surj (k : K192) : ∃ d : Digest, digestElt d = k := by
  obtain ⟨a, b, c, h⟩ := K192.ofW3_surj k
  exact ⟨[a, b, c], h⟩

theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Under the invariant the commitment input determines the state and the salt. -/
theorem commitInput_inj {S S' : State} {salt salt' : Salt} (hS : S.Inv) (hS' : S'.Inv)
    (h : commitInput S salt = commitInput S' salt') : S = S' ∧ salt = salt' := by
  obtain ⟨hf, hs, hsp, hm, he⟩ := hS
  obtain ⟨hf', hs', hsp', hm', he'⟩ := hS'
  have h' := congrArg Prod.snd h
  simp only [commitInput, Secret.words, List.cons_append, List.nil_append, List.cons.injEq] at h'
  obtain ⟨h1, h2, h3, h4, h5, b0, b1, b2, hsalt⟩ := h'
  have e1 := ofNat64_inj (by omega) (by omega) h1
  have e2 := ofNat64_inj (by omega) (by omega) h2
  have e3 := ofNat64_inj (by omega) (by omega) h3
  have e4 := ofNat64_inj (by omega) (by omega) h4
  have e5 := ofNat64_inj (by omega) (by omega) h5
  obtain ⟨e, sp, f, sl, c, ⟨a0, a1, a2⟩⟩ := S
  obtain ⟨e', sp', f', sl', c', ⟨a0', a1', a2'⟩⟩ := S'
  dsimp only at e1 e2 e3 e4 e5 b0 b1 b2
  subst e1 e2 e3 e4 e5 b0 b1 b2
  exact ⟨rfl, hsalt⟩

/-- For epochs in range the keyed input determines the secret and the epoch. -/
theorem keyedInput_inj {tag : List UInt8} {b b' : Secret} {e e' : Nat} (he : e < 2 ^ 40)
    (he' : e' < 2 ^ 40) (h : keyedInput tag b e = keyedInput tag b' e') : b = b' ∧ e = e' := by
  have h' := congrArg Prod.snd h
  simp only [keyedInput, Secret.words, List.cons.injEq, and_true] at h'
  obtain ⟨h1, b0, b1, b2⟩ := h'
  refine ⟨?_, ofNat64_inj (by omega) (by omega) h1⟩
  cases b; cases b'; simp_all

/-- **The commitment binds the whole state.** Two openings of one commitment are the same state
    and salt, or their two inputs collide. -/
theorem commitment_binding (H : Hash) {S S' : State} {salt salt' : Salt} (hS : S.Inv)
    (hS' : S'.Inv) (h : commitment H S salt = commitment H S' salt') :
    (S = S' ∧ salt = salt') ∨ CollisionIn H [commitInput S salt, commitInput S' salt'] :=
  (eq_or_collisionIn_pair h).imp_left (commitInput_inj hS hS')

/-- **The nullifier binds the secret and the epoch.** -/
theorem nullifier_binding (H : Hash) {b b' : Secret} {e e' : Nat} (he : e < 2 ^ 40)
    (he' : e' < 2 ^ 40) (h : nullifier H b e = nullifier H b' e') :
    (b = b' ∧ e = e') ∨ CollisionIn H [keyedInput nullifierTag b e, keyedInput nullifierTag b' e'] :=
  (eq_or_collisionIn_pair h).imp_left (keyedInput_inj he he')

/-- The call point of a challenge: the challenge itself, with zero replaced by one. -/
def callPoint (c : K192) : K192 := if c = zero then one else c

theorem callPoint_ne_zero (c : K192) : callPoint c ≠ zero := by
  unfold callPoint
  split
  · exact fun h => LawfulIntegralDomain.zero_ne_one h.symm
  · assumption

/-- What a turn shows the provider beyond the call terms the provider chose: the nullifier, the
    successor commitment, the tier bit, the call point and the slash tag. -/
structure TurnView where
  nul : Digest
  next : Digest
  tier : Nat
  point : K192
  tag : K192

/-- The view of the turn from `S` to `S'` re-blinded with `salt'`, for the call challenge `c`.
    The call point is `callPoint c`, never zero. -/
def turnView (H : Hash) (P : Policy) (S S' : State) (salt' : Salt) (c : K192) : TurnView where
  nul := nullifier H S.slashBase S.epoch
  next := commitment H S' salt'
  tier := tierOf P S'.ewmaFast
  point := callPoint c
  tag := slashTag S.slashBase.elt (slope H S.slashBase S.epoch) (callPoint c)

/-- The statement a verified turn proof establishes about a view: an issued commitment opens to
    a state satisfying the invariant, the turn of the specification succeeds on it, and the view
    is the one that state, its successor and the challenge determine. -/
structure Opens (H : Hash) (P : Policy) (issued : Digest → Prop) (score cost tool : Nat)
    (c : K192) (v : TurnView) (S : State) (salt : Salt) (S' : State) (salt' : Salt) : Prop where
  inv : S.Inv
  member : issued (commitment H S salt)
  turn : step P S score cost tool = some S'
  view : v = turnView H P S S' salt' c

/-- **Two uses of one state reveal the committed slashing secret.** Two opened views with the
    same nullifier at distinct call points come from states with the same secret and epoch, and
    the two tags give that secret; otherwise their two nullifier inputs collide. -/
theorem rollback_reveals_committed_secret (H : Hash) (P : Policy) (issued : Digest → Prop)
    {sc₁ co₁ tl₁ sc₂ co₂ tl₂ : Nat} {c₁ c₂ : K192} {v₁ v₂ : TurnView}
    {S₁ S₁' S₂ S₂' : State} {s₁ s₁' s₂ s₂' : Salt}
    (h₁ : Opens H P issued sc₁ co₁ tl₁ c₁ v₁ S₁ s₁ S₁' s₁')
    (h₂ : Opens H P issued sc₂ co₂ tl₂ c₂ v₂ S₂ s₂ S₂' s₂')
    (hnul : v₁.nul = v₂.nul) (hpt : v₁.point ≠ v₂.point) :
    (S₁.slashBase = S₂.slashBase ∧ S₁.epoch = S₂.epoch ∧
      extractSlashSecret v₁.point v₁.tag v₂.point v₂.tag = S₂.slashBase.elt) ∨
    CollisionIn H [keyedInput nullifierTag S₁.slashBase S₁.epoch,
      keyedInput nullifierTag S₂.slashBase S₂.epoch] := by
  rw [h₁.view, h₂.view] at hnul hpt ⊢
  simp only [turnView] at hnul hpt ⊢
  rcases nullifier_binding H h₁.inv.2.2.2.2 h₂.inv.2.2.2.2 hnul with ⟨hb, he⟩ | hc
  · refine .inl ⟨hb, he, ?_⟩
    rw [hb, he]
    exact extract_slash_secret_of_rollback _ _ _ _ hpt
  · exact .inr hc

/-- The provider's decision on a view given the views it has accepted. -/
inductive Verdict where
  | accept
  | replay
  | slash (secret : K192)

/-- A view whose nullifier is new is accepted. One whose nullifier was seen at the same call
    point is a replay; at a different call point the provider extracts a secret and slashes. -/
def judge (spent : List TurnView) (v : TurnView) : Verdict :=
  match spent.find? (fun f => decide (f.nul = v.nul)) with
  | none => .accept
  | some f =>
    if f.point = v.point then .replay
    else .slash (extractSlashSecret f.point f.tag v.point v.tag)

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
theorem judge_slash_is_committed_secret (H : Hash) (P : Policy) (issued : Digest → Prop)
    {spent : List TurnView} {v : TurnView} (opened : TurnView → State)
    (hspent : ∀ f ∈ spent, ∃ (sc co tl : Nat) (c : K192) (s : Salt) (S' : State)
      (s' : Salt), Opens H P issued sc co tl c f (opened f) s S' s')
    {sc co tl : Nat} {c : K192} {S S' : State} {s s' : Salt}
    (hv : Opens H P issued sc co tl c v S s S' s')
    {secret : K192} (hj : judge spent v = .slash secret) :
    secret = S.slashBase.elt ∨
    CollisionIn H (keyedInput nullifierTag S.slashBase S.epoch ::
        spent.map fun f => keyedInput nullifierTag (opened f).slashBase (opened f).epoch) := by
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
    · rw [ite_eq_left hpt] at hj; exact Verdict.noConfusion hj
    · rw [ite_eq_right hpt] at hj
      rcases rollback_reveals_committed_secret H P issued hgo hv hn hpt with ⟨_, _, hx⟩ | hc
      · exact .inl ((Verdict.slash.inj hj).symm.trans hx)
      · refine .inr (hc.mono fun q hq => ?_)
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
        · rw [List.mem_singleton.mp hq]; exact List.mem_cons_self

/-! ### What the view exposes -/

/-- `H` with the answer at `q` replaced by `a`. -/
def reprogram (H : Hash) (q : Query) (a : Digest) : Hash := fun r => if r = q then a else H r

theorem reprogram_self (H : Hash) (q : Query) (a : Digest) : reprogram H q a q = a := ite_eq_left rfl

theorem reprogram_of_ne (H : Hash) {q r : Query} (a : Digest) (h : r ≠ q) :
    reprogram H q a r = H r := ite_eq_right h

/-- Inputs under different tags differ. -/
theorem query_tag_ne {t t' : List UInt8} (h : t ≠ t') (l l' : List (BitVec 64)) : ((t, l) : Query) ≠ (t', l') :=
  fun e => h (congrArg Prod.fst e)

/-- **The view exposes the tier and nothing else of the state.** Take the view of any turn, and
    any other state and successor whose tier bit is the same. Changing the hash at the three
    inputs the other state queries (its successor commitment, its nullifier, its slope) makes the
    other state produce exactly the same view. So the view is a function of the tier bit and of
    three hash answers; spend, averages, capabilities, epoch and secret enter only through those
    answers. This uses that the call point is nonzero. -/
theorem view_explained_by_any_state (H : Hash) (P : Policy) (S₁ S₁' : State) (salt₁ : Salt)
    (S₂ S₂' : State) (salt₂ : Salt) (c : K192)
    (htier : tierOf P S₂'.ewmaFast = tierOf P S₁'.ewmaFast) :
    ∃ H' : Hash,
      turnView H' P S₂ S₂' salt₂ c = turnView H P S₁ S₁' salt₁ c ∧
      ∀ q : Query, q ≠ commitInput S₂' salt₂ → q ≠ keyedInput nullifierTag S₂.slashBase S₂.epoch →
        q ≠ keyedInput slopeTag S₂.slashBase S₂.epoch → H' q = H q := by
  let v := turnView H P S₁ S₁' salt₁ c
  let qc := commitInput S₂' salt₂
  let qn := keyedInput nullifierTag S₂.slashBase S₂.epoch
  let qs := keyedInput slopeTag S₂.slashBase S₂.epoch
  obtain ⟨k, hk⟩ := digestElt_surj (explainingSlope S₂.slashBase.elt v.tag (callPoint c))
  have hcn : qc ≠ qn := query_tag_ne (by decide) _ _
  have hcs : qc ≠ qs := query_tag_ne (by decide) _ _
  have hns : qn ≠ qs := query_tag_ne (by decide) _ _
  refine ⟨reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k, ?_, ?_⟩
  · have e1 : reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k qn = v.nul := by
      rw [reprogram_of_ne _ _ hns, reprogram_self]
    have e2 : reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k qc = v.next := by
      rw [reprogram_of_ne _ _ hcs, reprogram_of_ne _ _ hcn, reprogram_self]
    have e3 : reprogram (reprogram (reprogram H qc v.next) qn v.nul) qs k qs = k :=
      reprogram_self _ _ _
    show (⟨_, _, _, _, _⟩ : TurnView) = v
    simp only [nullifier, commitment, slope]
    rw [e1, e2, e3, htier, hk, (rollback_slope_uniform_single_use _ (callPoint_ne_zero c) _ _).1]
    rfl
  · intro q h1 h2 h3
    rw [reprogram_of_ne _ _ h3, reprogram_of_ne _ _ h2, reprogram_of_ne _ _ h1]

/-! ### Issuer token -/

/-- The message of an issuer token: commitment `C` admitted at issuer epoch `e`. -/
def tokenMessage (C : Digest) (e : Nat) : Query := (tokenTag, BitVec.ofNat 64 e :: C)

theorem tokenMessage_inj {C C' : Digest} {e e' : Nat} (he : e < 2 ^ 40) (he' : e' < 2 ^ 40)
    (h : tokenMessage C e = tokenMessage C' e') : C = C' ∧ e = e' := by
  have h' := congrArg Prod.snd h
  simp only [tokenMessage, List.cons.injEq] at h'
  exact ⟨h'.2, ofNat64_inj (by omega) (by omega) h'.1⟩

/-- A signature scheme under one issuer key, with the issuer's log of admissions. In the
    implementation a token is a signed accumulator root with an inclusion path; `verify` is the
    statement those two establish. -/
structure TokenScheme (Sig : Type) where
  verify : Query → Sig → Prop
  admitted : Digest → Nat → Prop

/-- Unforgeability of the tokens `shown`, with an honest log: an accepted one is the token message of
    a logged admission at an epoch in range. It is said of the tokens shown: of every signature that
    verifies it would be false, for a valid signature exists on every message whether or not the
    issuer made it. -/
def TokenScheme.Unforgeable {Sig : Type} (T : TokenScheme Sig) (shown : List (Query × Sig)) : Prop :=
  ∀ (m : Query) (σ : Sig), (m, σ) ∈ shown → T.verify m σ →
    ∃ (C : Digest) (e : Nat), e < 2 ^ 40 ∧ T.admitted C e ∧ m = tokenMessage C e

/-- **A token binds its commitment and epoch.** A token that verifies for `(C, e)` was issued
    for exactly that pair. -/
theorem token_binds_commitment_and_epoch {Sig : Type} (T : TokenScheme Sig) {shown : List (Query × Sig)}
    (hT : T.Unforgeable shown) {C : Digest} {e : Nat} {σ : Sig} (hs : (tokenMessage C e, σ) ∈ shown)
    (he : e < 2 ^ 40) (hv : T.verify (tokenMessage C e) σ) : T.admitted C e := by
  obtain ⟨C', e', he', hadm, hm⟩ := hT _ _ hs hv
  obtain ⟨hC, hE⟩ := tokenMessage_inj he he' hm
  rw [hC, hE]
  exact hadm

/-- **A token authenticates one state.** A verified token on a commitment was issued for it, and
    every opening of that commitment under the invariant is the same state, epoch and secret
    included, with the same salt; otherwise the two openings' inputs collide. -/
theorem token_authenticates_one_state {Sig : Type} (T : TokenScheme Sig) {shown : List (Query × Sig)}
    (hT : T.Unforgeable shown)
    (H : Hash) {S S' : State} {salt salt' : Salt} {e : Nat} {σ : Sig}
    (hs : (tokenMessage (commitment H S salt) e, σ) ∈ shown) (he : e < 2 ^ 40)
    (hS : S.Inv) (hS' : S'.Inv) (hv : T.verify (tokenMessage (commitment H S salt) e) σ)
    (hopen : commitment H S' salt' = commitment H S salt) :
    T.admitted (commitment H S salt) e ∧
      ((S' = S ∧ salt' = salt) ∨ CollisionIn H [commitInput S' salt', commitInput S salt]) :=
  ⟨token_binds_commitment_and_epoch T hT hs he hv, commitment_binding H hS' hS hopen⟩

/-- The source state of an opened view was admitted by the issuer, when membership is carried by
    verified tokens among those shown. -/
theorem opened_source_was_admitted {Sig : Type} (T : TokenScheme Sig) {shown : List (Query × Sig)}
    (hT : T.Unforgeable shown)
    (H : Hash) (P : Policy) {sc co tl : Nat} {c : K192} {v : TurnView} {S S' : State}
    {s s' : Salt}
    (h : Opens H P (fun C => ∃ (e : Nat) (σ : Sig), e < 2 ^ 40 ∧ (tokenMessage C e, σ) ∈ shown ∧
        T.verify (tokenMessage C e) σ)
      sc co tl c v S s S' s') :
    ∃ e : Nat, e < 2 ^ 40 ∧ T.admitted (commitment H S s) e := by
  obtain ⟨e, σ, he, hs, hv⟩ := h.member
  exact ⟨e, he, token_binds_commitment_and_epoch T hT hs he hv⟩

/-! ## 4. Examples that fix the meaning -/

def zeroSecret : Secret := ⟨0#64, 0#64, 0#64⟩

/-- One state used for two calls: the first view is accepted, the same view again is a replay,
    and a view of the same state at another call point is refused with the state's own secret
    extracted. A provider that kept no nullifier set (`judge []`) accepts the second use. -/
theorem second_use_of_a_state_is_slashed :
    ∀ (H : Hash) (P : Policy) (S S₁' S₂' : State) (s₁ s₂ : Salt) (c₁ c₂ : K192),
      callPoint c₁ ≠ callPoint c₂ →
      judge [] (turnView H P S S₁' s₁ c₁) = .accept ∧
      judge [turnView H P S S₁' s₁ c₁] (turnView H P S S₁' s₁ c₁) = .replay ∧
      judge [turnView H P S S₁' s₁ c₁] (turnView H P S S₂' s₂ c₂) = .slash S.slashBase.elt ∧
      judge [] (turnView H P S S₂' s₂ c₂) = .accept :=
  fun H P S S₁' S₂' s₁ s₂ c₁ c₂ hne => by
    refine ⟨rfl, ?_, ?_, rfl⟩
    · simp [judge, turnView]
    · simp [judge, turnView, hne, extract_slash_secret_of_rollback _ _ _ _ hne]

/-- At the call point zero the tag is the secret itself, so no hash answer hides it; `callPoint`
    never returns zero. -/
theorem zero_call_point_leaks_secret (H : Hash) (b b' : Secret) (e e' : Nat) (hne : b ≠ b') :
    slashTag b.elt (slope H b e) zero ≠ slashTag b'.elt (slope H b' e') zero := by
  rw [slashTag_zero_point, slashTag_zero_point]
  exact fun h => hne (Secret.elt_inj h)

/-- Without the 40-bit epoch range the encodings alias: epoch `2^64` has the nullifier input of
    epoch `0`. The last epoch with a successor is `2^40 - 2`. -/
theorem epoch_out_of_range_aliases :
    (∀ b : Secret, keyedInput nullifierTag b (2 ^ 64) = keyedInput nullifierTag b 0) ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨2 ^ 40 - 1, 0, 0, 0, 1, zeroSecret⟩ 0 1 0 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨2 ^ 40 - 2, 0, 0, 0, 1, zeroSecret⟩ 0 1 0 =
      some ⟨2 ^ 40 - 1, 1, 0, 0, 1, zeroSecret⟩ :=
  ⟨fun _ => rfl, by decide, by decide⟩

/-- Spend `10`, cost `100`: refused under a cap of `50`, admitted under `200`. Capability mask
    `0b0101`: tool `2` is granted, tool `1` and the out-of-range tool `32` are refused. A score that
    takes the fast average to its threshold is refused, one below it is not. -/
theorem step_refuses_exactly_at_its_limits :
    step ⟨32768, 4096, 65536, 65536, 32768, 50⟩ ⟨0, 10, 0, 0, 1, zeroSecret⟩ 0 100 0 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨0, 10, 0, 0, 1, zeroSecret⟩ 0 100 0 =
      some ⟨1, 110, 0, 0, 1, zeroSecret⟩ ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5, zeroSecret⟩ 0 1 1 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5, zeroSecret⟩ 0 1 32 = none ∧
    step ⟨32768, 4096, 65536, 65536, 32768, 200⟩ ⟨7, 10, 0, 0, 5, zeroSecret⟩ 0 1 2 =
      some ⟨8, 11, 0, 0, 5, zeroSecret⟩ ∧
    ewmaNext 32768 30000 40000 = 35000 ∧
    step ⟨32768, 4096, 35000, 65536, 32768, 200⟩ ⟨0, 0, 30000, 0, 1, zeroSecret⟩ 40000 1 0 = none ∧
    step ⟨32768, 4096, 35001, 65536, 32768, 200⟩ ⟨0, 0, 30000, 0, 1, zeroSecret⟩ 40000 1 0 =
      some ⟨1, 1, 35000, 2500, 1, zeroSecret⟩ := by
  decide

#assert_std_axioms Dsig.Policy.StatefulGuardrail.commitment_binding
  Dsig.Policy.StatefulGuardrail.rollback_reveals_committed_secret
  Dsig.Policy.StatefulGuardrail.judge_slash_is_committed_secret
  Dsig.Policy.StatefulGuardrail.view_explained_by_any_state
  Dsig.Policy.StatefulGuardrail.token_authenticates_one_state

end Dsig.Policy.StatefulGuardrail
