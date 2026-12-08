-- SPDX-License-Identifier: Apache-2.0 OR MIT

/-!
# Bond-direct slashing happens once per `(worker, receipt_digest)`

`SETTLE_BOND_SLASH` (`settle_bond_slash` in
`crates/dreggference-program/src/bond_dispute.rs`) derives the marker account
`[SEED_OPSLASH, worker, receipt_digest]`, refuses with `ReceiptAlreadySlashed`
unless that account is still empty and system-owned, and otherwise creates it
before moving any bond. The set of existing markers is modelled as a list of
statements `S` (a statement is the pair `(worker, receipt_digest)`); a slash
is refused when its statement is already in the list and prepends it otherwise.

The second half is the economics of the slash itself in a repeated game: proportional slashing
of a shrinking bond stops deterring, and the minimum-bond floor with freeze-until-top-up keeps
honest play a best response in every round.
-/

namespace Dreggference.BondSlash

set_option autoImplicit false

/-- One `SETTLE_BOND_SLASH`: refused when the marker exists, else the marker is created. -/
def slash {S : Type} [DecidableEq S] (markers : List S) (statement : S) :
    Option (List S) :=
  if statement ∈ markers then none else some (statement :: markers)

/-- Offer slashes in any order; refused ones leave the markers unchanged. -/
def slashAll {S : Type} [DecidableEq S] (markers : List S) : List S → List S
  | [] => markers
  | s :: rest => slashAll ((slash markers s).getD markers) rest

/-- Whatever is offered and however often, no statement is ever slashed twice. -/
theorem slashAll_nodup {S : Type} [DecidableEq S] (offers : List S) :
    ∀ {markers : List S}, markers.Nodup → (slashAll markers offers).Nodup := by
  induction offers with
  | nil => intro _ h; exact h
  | cons s rest ih =>
    intro markers h
    unfold slashAll slash
    by_cases seen : s ∈ markers
    · simpa [seen] using ih h
    · simpa [seen] using ih (List.nodup_cons.mpr ⟨seen, h⟩)

/-- A statement that was slashed is refused from then on. -/
theorem second_slash_refused {S : Type} [DecidableEq S] (markers next : List S)
    (statement : S) (first : slash markers statement = some next) :
    slash next statement = none := by
  unfold slash at first ⊢
  split at first
  · cases first
  · injection first with first
    subst first
    simp

/-- A marker, once created, survives every later slash attempt. -/
theorem slashAll_keeps_markers {S : Type} [DecidableEq S] (offers : List S) :
    ∀ {markers : List S} {statement : S},
      statement ∈ markers → statement ∈ slashAll markers offers := by
  induction offers with
  | nil => intro _ _ h; exact h
  | cons s rest ih =>
    intro markers statement h
    unfold slashAll slash
    by_cases seen : s ∈ markers
    · simpa [seen] using ih h
    · simpa [seen] using ih (List.mem_cons_of_mem s h)

/-! ## Repeated-game slashing: proportional decay versus the top-up floor

A worker with bond `b` saves `saving` per cheated round, is audited with probability
`audit / denom`, and on detection loses `slashAmt b = b * slashBps / denom`. Amounts are scaled by
`denom`, so the expected gain of cheating once at bond `b` is `stageGain b = saving·denom −
audit·slashAmt b`.

* **Proportional slashing decays.** Each detection leaves `b − slashAmt b`. However large the
  first penalty, after at most `b₀ + 1` detections the expected penalty is below the saving
  (`proportional_slash_decays_below_saving`), and from that bond a single deviation has positive
  value where honesty has value `0` (`proportional_slash_not_spic`).
  `proportional_slash_ic_then_gap_example`: at the deployed `50%` slash and full audit, a bond of
  `1000` deters a saving of `100`, and after three detections it no longer does.
* **The floor closes the gap.** `dreggference` refuses to serve below `min_operator_bond`
  (`processor.rs` deactivates a slashed bond under it; `OPEN_PQ_TAB` requires an active bond of
  at least `slash_penalty_floor`), so every served round has `b ≥ minBond`, whose penalty is at
  least `slashAmt minBond` (`floor_slash_at_least_floor_penalty`). `value` is the scaled
  expected discounted gain, over honest play, of any history-dependent strategy that chooses in
  each round whether to cheat and how much to top up while frozen. When
  `saving·denom ≤ audit·slashAmt minBond`, every strategy has value `≤ 0` from every bond, every
  history and every horizon, and honest play has value `0`
  (`min_bond_topup_blocks_decaying_slash_gap`): honesty is a best response in every subgame. -/

section RepeatedGame

/-- The parameters of the repeated audit game. -/
structure SlashGame where
  denom : Nat
  /-- Audit probability, in units of `1 / denom`. -/
  audit : Nat
  slashBps : Nat
  /-- What a cheated round saves. -/
  saving : Nat
  /-- Discount factor, in any unit. -/
  discount : Nat

/-- The slash of a detected deviation at bond `b`. -/
def slashAmt (G : SlashGame) (b : Nat) : Nat := b * G.slashBps / G.denom

/-- Expected gain of cheating once at bond `b`, scaled by `denom`. -/
def stageGain (G : SlashGame) (b : Nat) : Int :=
  ((G.saving * G.denom : Nat) : Int) - ((G.audit * slashAmt G b : Nat) : Int)

/-- The bond after `t` detected deviations under proportional slashing. -/
def decayed (G : SlashGame) : Nat → Nat → Nat
  | 0, b => b
  | t + 1, b => decayed G t b - slashAmt G (decayed G t b)

theorem decayed_progress (G : SlashGame) (b : Nat) :
    ∀ t, slashAmt G (decayed G t b) = 0 ∨ decayed G t b + t ≤ b
  | 0 => .inr (by simp [decayed])
  | t + 1 => by
    rcases decayed_progress G b t with h | h
    · left
      simp only [decayed, h, Nat.sub_zero]
    · by_cases h0 : slashAmt G (decayed G t b) = 0
      · left
        simp only [decayed, h0, Nat.sub_zero]
      · right
        have hpos : 0 < decayed G t b := by
          apply Nat.pos_of_ne_zero
          intro hz
          apply h0
          simp [slashAmt, hz]
        simp only [decayed]
        omega

/-- **Proportional slashing decays below the saving.** After at most `b₀ + 1` detections the
expected gain of cheating is positive. -/
theorem proportional_slash_decays_below_saving (G : SlashGame) (b₀ : Nat)
    (hsave : 0 < G.saving) (hden : 0 < G.denom) :
    ∃ t, t ≤ b₀ + 1 ∧ 0 < stageGain G (decayed G t b₀) := by
  refine ⟨b₀ + 1, Nat.le_refl _, ?_⟩
  rcases decayed_progress G b₀ (b₀ + 1) with h | h
  · unfold stageGain
    rw [h, Nat.mul_zero]
    have : 0 < G.saving * G.denom := Nat.mul_pos hsave hden
    omega
  · omega

/-- A strategy: whether to cheat, and how much to top up while frozen, given the history of
detections and the bond. -/
structure Strategy where
  cheat : List Bool → Nat → Bool
  topUp : List Bool → Nat → Nat

def honest : Strategy := ⟨fun _ _ => false, fun _ _ => 0⟩

theorem honest_cheat (h : List Bool) (b : Nat) : honest.cheat h b = false := rfl

/-- Scaled expected discounted gain over honest play of `σ` for `n` rounds from bond `b` after
history `h`, when serving needs a bond of at least `minBond` (`0`: no floor). A frozen bond
serves nothing until topped up. -/
def value (G : SlashGame) (minBond : Nat) (σ : Strategy) : Nat → Nat → List Bool → Int
  | 0, _, _ => 0
  | n + 1, b, h =>
    let b' := if b < minBond then b + σ.topUp h b else b
    if b' < minBond then
      ((G.discount * G.denom : Nat) : Int) * value G minBond σ n b' (false :: h)
    else if σ.cheat h b' then
      stageGain G b' + (G.discount : Int) *
        ((G.audit : Int) * value G minBond σ n (b' - slashAmt G b') (true :: h) +
          ((G.denom - G.audit : Nat) : Int) * value G minBond σ n b' (false :: h))
    else ((G.discount * G.denom : Nat) : Int) * value G minBond σ n b' (false :: h)

theorem value_honest (G : SlashGame) (minBond : Nat) :
    ∀ n b h, value G minBond honest n b h = 0
  | 0, _, _ => rfl
  | n + 1, b, h => by
    simp only [value, honest_cheat, Bool.false_eq_true, ↓reduceIte, ite_self,
      value_honest G minBond n, Int.mul_zero]

/-- Cheat at the first round only. -/
def cheatOnce : Strategy := ⟨fun h _ => h.isEmpty, fun _ _ => 0⟩

/-- **Proportional slashing is not subgame-perfect.** Without a floor, the bond reached after
at most `b₀ + 1` detected deviations is one from which a single further deviation has positive
value, while honest play has value `0`. -/
theorem proportional_slash_not_spic (G : SlashGame) (b₀ : Nat)
    (hsave : 0 < G.saving) (hden : 0 < G.denom) :
    ∃ t, t ≤ b₀ + 1 ∧ value G 0 honest 1 (decayed G t b₀) [] <
      value G 0 cheatOnce 1 (decayed G t b₀) [] := by
  obtain ⟨t, ht, hg⟩ := proportional_slash_decays_below_saving G b₀ hsave hden
  refine ⟨t, ht, ?_⟩
  rw [value_honest]
  simp only [value, Nat.not_lt_zero, ↓reduceIte, cheatOnce, List.isEmpty_nil, Int.mul_zero,
    Int.add_zero]
  exact hg

/-- At the deployed `50%` slash and full audit, a bond of `1000` deters a saving of `100`, and
three detections later a bond of `125` does not. -/
theorem proportional_slash_ic_then_gap_example :
    let G : SlashGame := ⟨10000, 10000, 5000, 100, 1⟩
    stageGain G 1000 < 0 ∧ decayed G 3 1000 = 125 ∧ 0 < stageGain G (decayed G 3 1000) := by
  decide

/-- A served bond pays at least the penalty of the floor. -/
theorem floor_slash_at_least_floor_penalty (G : SlashGame) {minBond b : Nat} (hb : minBond ≤ b) :
    slashAmt G minBond ≤ slashAmt G b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ hb)

private theorem natMul_nonpos (a : Nat) {x : Int} (hx : x ≤ 0) : (a : Int) * x ≤ 0 := by
  have := Int.mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg a)
  simpa using this

/-- **The top-up floor restores subgame-perfect incentive compatibility.** If one detection at
the floor bond costs more in expectation than a cheated round saves, then from every bond, after
every history, over every horizon, no strategy (cheating whenever it likes, topping up as it
likes) gains over honest play, and honest play gains `0`. -/
theorem min_bond_topup_blocks_decaying_slash_gap (G : SlashGame) (minBond : Nat)
    (hIC : G.saving * G.denom ≤ G.audit * slashAmt G minBond) (σ : Strategy) :
    ∀ n b h, value G minBond σ n b h ≤ 0 ∧ value G minBond honest n b h = 0
  | 0, _, _ => ⟨Int.le_refl 0, rfl⟩
  | n + 1, b, h => by
    refine ⟨?_, value_honest G minBond _ b h⟩
    have ih := fun b h => (min_bond_topup_blocks_decaying_slash_gap G minBond hIC σ n b h).1
    simp only [value]
    generalize (if b < minBond then b + σ.topUp h b else b) = b'
    by_cases hf : b' < minBond
    · simp only [hf, ↓reduceIte]
      exact natMul_nonpos _ (ih _ _)
    · by_cases hc : σ.cheat h b' = true
      · simp only [hf, hc, ↓reduceIte]
        have hpen := Nat.mul_le_mul_left G.audit
          (floor_slash_at_least_floor_penalty G (Nat.le_of_not_lt hf))
        have hstage : stageGain G b' ≤ 0 := by
          unfold stageGain; omega
        have h1 := natMul_nonpos G.audit (ih (b' - slashAmt G b') (true :: h))
        have h2 := natMul_nonpos (G.denom - G.audit) (ih b' (false :: h))
        have h3 := natMul_nonpos G.discount (Int.add_nonpos h1 h2)
        omega
      · simp only [hf, hc, Bool.false_eq_true, ↓reduceIte]
        exact natMul_nonpos _ (ih _ _)

/-- The deployed `50%` slash: the floor deters any saving up to `audit · ⌊minBond/2⌋ / denom`. -/
theorem deployed_floor_spic (audit saving discount minBond : Nat)
    (hIC : saving * 10000 ≤ audit * (minBond * 5000 / 10000)) (σ : Strategy) (n b : Nat)
    (h : List Bool) : value ⟨10000, audit, 5000, saving, discount⟩ minBond σ n b h ≤ 0 :=
  (min_bond_topup_blocks_decaying_slash_gap ⟨10000, audit, 5000, saving, discount⟩ minBond hIC σ
    n b h).1

end RepeatedGame

end Dreggference.BondSlash
