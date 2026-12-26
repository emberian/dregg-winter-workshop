-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.NamedCrosschainInvoice
import Dreggference.Evm.SolanaSquaredEvmAccount
import Dreggference.Evm.BlockLog
import Dsig.Tooth

/-! # Mutations at the invoice, credential and withdrawal boundaries -/

set_option autoImplicit false

#assert_std_axioms Dreggference.Evm.RunPrefix.run_eq Dreggference.Evm.BlockLog.OpStmt.seen_eq

namespace Dreggference.NamedCrosschainInvoice

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.ShieldedIntentOnboarding
open Dreggference.Evm.OrderEscrow (orderId)
open PanZk.Zkvm.SolanaSquared (Book.Comp Book.Dg)

/-- Any invoice admits a different note with the same payer request and
directory digest. Keeping the funded order as well would require a
collision in the escrow terms. -/
#tooth tooth_request_alone_allows_note_replacement :
    ∀ x : NamedInvoice, ∃ y : NamedInvoice,
      y.request = x.request ∧ y.addressDigest = x.addressDigest ∧ y.noteCm ≠ x.noteCm ∧
      ∀ {H : Book.Comp} {pe : OrderEscrow.Params} {ctx ctx' : CallContext} {home : BoxState → Book.Dg},
        Compiled H pe ctx home x → Compiled H pe ctx' home y → orderId ctx = orderId ctx' →
          Clash [cdRange ctx 4 390] [cdRange ctx' 4 390] := by
  intro x
  obtain ⟨cm, changed⟩ : ∃ cm : Bytes32, cm ≠ x.noteCm := by
    by_cases zero : x.noteCm = Vector.replicate 32 0
    · refine ⟨Vector.replicate 32 1, ?_⟩
      rw [zero]
      decide
    · exact ⟨_, Ne.symm zero⟩
  refine ⟨{ x with noteCm := cm }, rfl, rfl, changed, ?_⟩
  intro H pe ctx ctx' home a b same
  rcases one_note_an_order same with ⟨e, _, _⟩ | clash
  · exact absurd (Dreggference.Tactics.vector_eq_of_toList_eq
      (b.note.trans (e.symm.trans a.note.symm))) changed
  · exact clash

#assert_std_axioms tooth_request_alone_allows_note_replacement

end Dreggference.NamedCrosschainInvoice

namespace Dreggference.Evm.SolanaSquaredEvmAccount

open PanZk.Zkvm.SolanaSquared (LegStatement)
open PanZk.Pool.Pool5Spend (ValidInput5)
open PanZk.Pool.Pool5Spend.SlabAt (wordsAt)
open PanZk.Pool.Pool5JoinSplitAndPoi (JsInputAt jsIn1Base jsFlatHash jsPub jsBodyEntry)
open PanZk.Pool.PoolSpend (TraceCollision)
open PanZk.Zkvm.ShieldedPublicLiquidity (noteAsset)
open PanZk.Zkvm.CredentialGate (nullifierCalls)

/-- Replacing the private key in the second slot of a JoinSplit that
names this presentation forces a collision for this particular input. -/
#tooth gate_wrong_second_key_collides :
    ∀ (_hG : Dsig.Curves.P256.GroupLaw) {Z : PoolTerms} {st : LegStatement} {x : PoolLeg} {G : Gate},
      PoolShown Z st x → Z.gate = some G →
      ∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) e),
        v.isDummy = false →
        ∀ (w : Nat → BitVec 64) (V : GateOpening Z x), JsInputAt w 47 V.in0 →
          JsInputAt w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) V.in1 →
          v.skSpend ≠ wordsAt w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry + 3) 4 →
          TraceCollision (nullifierCalls v V.in1) := by
  intro hG Z st x G h gate e v real w V first second wrong
  obtain ⟨_, _, _, _, _, _, _, _, _, compare⟩ :=
    gated_note_is_a_credential_holders hG h gate
  rcases (compare w V first second).2 e v with ⟨_, _, key⟩ | collision
  · exact absurd (key real).2.2.1 wrong
  · exact collision

#assert_std_axioms gate_wrong_second_key_collides

/-- A positive payment cannot hide both owners behind dummy masks.
At least one slot contains a contributing input, unless the nullifier
comparison fails at such an input. -/
#tooth two_dummy_masks_force_contributing_collision :
    ∀ (_hG : Dsig.Curves.P256.GroupLaw) {Z : PoolTerms} {st : LegStatement} {x : PoolLeg} {G : Gate},
      PoolShown Z st x → Z.gate = some G →
      ∀ (w : Nat → BitVec 64) (V : GateOpening Z x), JsInputAt w 47 V.in0 →
        JsInputAt w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) V.in1 →
        (∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₀ (noteAsset Z.asset) e),
          0 < e.toNat → v.isDummy = false → ¬ TraceCollision (nullifierCalls v V.in0)) →
        (∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) e),
          0 < e.toNat → v.isDummy = false → ¬ TraceCollision (nullifierCalls v V.in1)) →
        w 47 = 0#64 ∨ w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) = 0#64 := by
  intro hG Z st x G h gate w V a b left right
  obtain ⟨_, _, _, _, _, _, ⟨e₀, e₁, v₀, v₁, positive⟩, _, _, compare⟩ :=
    gated_note_is_a_credential_holders hG h gate
  rcases positive with ⟨pos, real⟩ | ⟨pos, real⟩
  · obtain ⟨_, _, linked⟩ := ((compare w V a b).1 e₀ v₀).resolve_right (left e₀ v₀ pos real)
    exact .inl (linked real).2.1
  · obtain ⟨_, _, linked⟩ := ((compare w V a b).2 e₁ v₁).resolve_right (right e₁ v₁ pos real)
    exact .inr (linked real).2.1

#assert_std_axioms two_dummy_masks_force_contributing_collision

/-- A deposit of dust cannot lock out a holder. A floor conversion
with a nonzero remainder still pays every available whole unit. -/
#tooth fractional_exit_keeps_whole_units :
    ∀ (K : Terms) (port : Nat) (F : Left) (x : Leaving),
      x.slot ∉ F.marks → F.paid + x.value / K.unit ≤ port → ¬ K.unit ∣ x.value →
      ∃ G, takes K port F x = some G ∧
        G.credit x.destination = F.credit x.destination + x.value / K.unit ∧
        K.unit * (G.credit x.destination - F.credit x.destination) < x.value := by
  intro K port F x fresh fits frac
  refine ⟨F.pay x (x.value / K.unit), by simp [takes, fresh, fits], by simp [Left.pay], ?_⟩
  simp only [Left.pay, if_true, Nat.add_sub_cancel_left]
  exact Nat.lt_of_le_of_ne (Nat.mul_div_le x.value K.unit) fun eq =>
    frac ⟨_, eq.symm⟩

#assert_std_axioms fractional_exit_keeps_whole_units

/-- An accepted withdrawal cannot be replayed or credited to a replacement address. -/
#tooth withdrawal_replay_and_redirect_refused :
    ∀ (K : Terms) (port : Nat) (F G : Left) (x : Leaving), takes K port F x = some G →
      takes K port G x = none ∧ ∀ other, other ≠ x.destination → G.credit other = F.credit other := by
  intro K port F G x paid
  unfold takes at paid
  split at paid
  · cases paid
    constructor
    · simp [takes, Left.pay]
    · intro other ne
      simp [Left.pay, ne]
  · contradiction

#assert_std_axioms withdrawal_replay_and_redirect_refused

end Dreggference.Evm.SolanaSquaredEvmAccount
