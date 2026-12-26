-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSecurityCapstone

/-!
# An honest seat of the safety game is the node log's guard

`safety_and_finality` runs an honest seat as `walWrite` at the seat's places. A node keeps its anchor
seals behind `Wal::record_witness_seal_once`: the decision there is the compiled
`HonestCoresC.decideSignsOnce` (`HonestCoresCSound.decideSignsOnce_eq_model`), and with the lookup
around it the answer is `NodeLogSigns.answer` (`HonestCoresCSound.recordOnce_is_answer`).

Here the two are shown to be one. On the log of an honest seat, the game grants a signature and
records the vote exactly when that guard answers `fresh`, grants it again without a new record
exactly when the guard answers `again` with the same vote, and refuses exactly when the guard does
(`honest_seat_is_nodeLog_guard`). So the honest seats of Theorem 1 are seats that run the compiled
decision (`honest_seat_is_compiled_guard`), and the corrupt seats are the ones that do not.
-/

namespace PanZk.Zkvm.SolanaSquaredSecurityCapstone

open Dsig.Prelude.OracleComp
open PanZk.Zkvm.SignsOnce (said One)
open PanZk.Zkvm.NodeLogSigns (Memory Answer answer Good)

set_option autoImplicit false

/-- The log of a seat as the node's memory holds it: no floor, each vote at its `(run, seq, round)`. -/
def seatMemory (r : List (SeatPlace × AnchorVote)) : Memory (Nat × Nat × Nat) AnchorVote :=
  ⟨0, r.map fun e => (e.1.1, e.2)⟩

/-- A vote is its place and its body. -/
theorem anchorVote_eq_of_place_body {a b : AnchorVote} (hp : a.place = b.place)
    (hb : AnchorVote.kind.body a = AnchorVote.kind.body b) : a = b := by
  cases a
  cases b
  simp only [AnchorVote.place, AnchorVote.kind, Prod.mk.injEq] at hp hb
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h4, h5⟩ := hb
  subst h1 h2 h3 h4 h5
  rfl

private theorem walLookup_some_mem' {Place Msg : Type} [DecidableEq Place] {p : Place} {w : Msg} :
    ∀ (r : List (Place × Msg)), walLookup r p = some w → (p, w) ∈ r
  | [], h => by simp [walLookup] at h
  | (k, v) :: tl, h => by
    unfold walLookup at h
    by_cases hk : k = p
    · rw [if_pos hk] at h
      cases h
      subst hk
      exact List.mem_cons_self
    · rw [if_neg hk] at h
      exact List.mem_cons_of_mem _ (walLookup_some_mem' tl h)

/-- On an honest seat's log, the game's lookup at a vote's place is the node log's lookup at its
`(run, seq, round)`. -/
theorem walLookup_honest {N_seats : Nat} {isCorrupt : Fin N_seats → Bool} {j : Fin N_seats}
    (hHon : isCorrupt j = false) (m : AnchorVote) :
    ∀ (r : List (SeatPlace × AnchorVote)), (∀ e ∈ r, e.1 = seatPlace isCorrupt j e.2) →
      walLookup r (seatPlace isCorrupt j m) = said (r.map fun e => (e.1.1, e.2)) m.place
  | [], _ => rfl
  | (k, v) :: tl, h => by
    have hk : k = (v.place, none) := by
      have h0 := h (k, v) List.mem_cons_self
      simpa [seatPlace, hHon] using h0
    have ih := walLookup_honest hHon m tl (fun e he => h e (List.mem_cons_of_mem _ he))
    have hm : seatPlace isCorrupt j m = (m.place, none) := by simp [seatPlace, hHon]
    subst hk
    rw [hm] at ih ⊢
    unfold walLookup
    by_cases hp : v.place = m.place
    · have hbeq : (v.place == m.place) = true := beq_iff_eq.mpr hp
      rw [if_pos (show ((v.place, (none : Option AnchorVote)) = (m.place, none)) by rw [hp])]
      simp [said, hbeq]
    · have hbeq : (v.place == m.place) = false := beq_eq_false_iff_ne.mpr hp
      rw [if_neg (fun hEq : (v.place, (none : Option AnchorVote)) = (m.place, none) =>
        hp (Prod.mk.inj hEq).1), ih]
      simp [said, hbeq]

/-- **An honest seat of the game is the node log's guard.** For the log `r` of an honest seat and a
vote `m`, exactly one of three holds, and in each the game and the guard agree: the guard answers
`fresh` and the game records `m` and signs; the guard answers `again m` and the game signs with the
log as it was; the guard refuses and so does the game. -/
theorem honest_seat_is_nodeLog_guard {N_seats : Nat} {isCorrupt : Fin N_seats → Bool}
    {j : Fin N_seats} (hHon : isCorrupt j = false) {r : List (SeatPlace × AnchorVote)}
    (hInv : WalOnePerPlace (seatPlace isCorrupt j) r) (m : AnchorVote) :
    (answer AnchorVote.kind (seatMemory r) m = .fresh ∧
      walWrite (seatPlace isCorrupt j) r m = ((seatPlace isCorrupt j m, m) :: r, true)) ∨
    (answer AnchorVote.kind (seatMemory r) m = .again m ∧
      walWrite (seatPlace isCorrupt j) r m = (r, true)) ∨
    (answer AnchorVote.kind (seatMemory r) m = .refuse ∧
      walWrite (seatPlace isCorrupt j) r m = (r, false)) := by
  have hSaid : said (seatMemory r).has (AnchorVote.kind.place m) =
      walLookup r (seatPlace isCorrupt j m) := (walLookup_honest hHon m r hInv.1).symm
  have hFloor : ¬ (AnchorVote.kind.number (AnchorVote.kind.place m) < (seatMemory r).floor.toNat) := by
    simp [seatMemory]
  cases hL : walLookup r (seatPlace isCorrupt j m) with
  | none =>
    refine .inl ⟨?_, ?_⟩
    · unfold answer
      rw [if_neg hFloor, hSaid]
      simp [hL]
    · simp [walWrite, hL]
  | some was =>
    have hMem : (seatPlace isCorrupt j m, was) ∈ r := walLookup_some_mem' r hL
    have hPl : was.place = m.place := by
      have h1 : seatPlace isCorrupt j m = seatPlace isCorrupt j was := hInv.1 _ hMem
      simpa [seatPlace, hHon] using h1.symm
    by_cases hEq : was = m
    · refine .inr (.inl ⟨?_, ?_⟩)
      · unfold answer
        rw [if_neg hFloor, hSaid]
        simp [hL, hEq]
      · simp [walWrite, hL, hEq]
    · have hBody : ¬ (AnchorVote.kind.body was = AnchorVote.kind.body m) :=
        fun hb => hEq (anchorVote_eq_of_place_body hPl hb)
      refine .inr (.inr ⟨?_, ?_⟩)
      · unfold answer
        rw [if_neg hFloor, hSaid]
        simp [hL, hBody]
      · simp [walWrite, hL, hEq]

/-- The log of an honest seat is a memory the node log's theorems are about: one vote a place, each
at its own. -/
theorem seatMemory_good {N_seats : Nat} {isCorrupt : Fin N_seats → Bool} {j : Fin N_seats}
    (hHon : isCorrupt j = false) {r : List (SeatPlace × AnchorVote)}
    (hInv : WalOnePerPlace (seatPlace isCorrupt j) r) : Good AnchorVote.kind (seatMemory r) := by
  have hShape : ∀ e ∈ r, e.1 = (e.2.place, (none : Option AnchorVote)) := by
    intro e he
    have h0 := hInv.1 e he
    simpa [seatPlace, hHon] using h0
  refine ⟨?_, ?_⟩
  · intro s a b ha hb
    obtain ⟨e₁, he₁, hp₁⟩ := List.mem_map.mp ha
    obtain ⟨e₂, he₂, hp₂⟩ := List.mem_map.mp hb
    obtain ⟨k₁, v₁⟩ := e₁
    obtain ⟨k₂, v₂⟩ := e₂
    have hk₁ := hShape _ he₁
    have hk₂ := hShape _ he₂
    simp only [Prod.mk.injEq] at hp₁ hp₂ hk₁ hk₂
    obtain ⟨hs₁, rfl⟩ := hp₁
    obtain ⟨hs₂, rfl⟩ := hp₂
    subst hk₁
    subst hk₂
    simp only at hs₁ hs₂
    have hSame : ((v₁.place, (none : Option AnchorVote)), v₂) ∈ r := by
      rw [hs₁, ← hs₂]
      exact he₂
    exact hInv.2 _ _ _ he₁ hSame
  · intro e he
    obtain ⟨e₀, he₀, hp⟩ := List.mem_map.mp he
    have hk := hShape _ he₀
    subst hp
    exact ⟨by rw [hk]; rfl, Nat.zero_le _⟩

/-- **An honest seat of the game runs the compiled decision.** The guard that
`Wal::record_witness_seal_once` builds around `HonestCoresC.decideSignsOnce`, on the words of an
anchor vote (its run, sequence number and round, and the two roots folded into one digest), answers
on an honest seat's log as `NodeLogSigns.answer` does, which by `honest_seat_is_nodeLog_guard` is
what the game grants and records. -/
theorem honest_seat_is_compiled_guard {N_seats : Nat} {isCorrupt : Fin N_seats → Bool}
    {j : Fin N_seats} (hHon : isCorrupt j = false) {r : List (SeatPlace × AnchorVote)}
    (hInv : WalOnePerPlace (seatPlace isCorrupt j) r) (m : AnchorVote) :
    PanZk.Zkvm.HonestCoresCSound.recordOnce AnchorVote.kind (fun p => p.1) (fun p => p.2.2)
        anchorDigest4 (seatMemory r) m =
      answer AnchorVote.kind (seatMemory r) m :=
  PanZk.Zkvm.HonestCoresCSound.recordOnce_is_answer AnchorVote.kind _ _ _
    (seatMemory_good hHon hInv) m

end PanZk.Zkvm.SolanaSquaredSecurityCapstone

#assert_std_axioms
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.anchorVote_eq_of_place_body
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.walLookup_honest
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.honest_seat_is_nodeLog_guard
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.seatMemory_good
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.honest_seat_is_compiled_guard
