-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AccountableLivenessAndTakeover
import PanZk.Zkvm.FocilInclusionList
import PanZk.Zkvm.DoubleSealWatchtowerSound
import PanZk.Zkvm.QAxAnchorQuorum

/-!
# Consensus evidence from the posted shares, the leader's inbox and the signer log

The release rule is checked against the shares that verified. An honest leader need
only receive the lists seen by its honest signers. Both seal formats use the same
durable record, even if a cut in the next header makes the seat replay the first vote.
Signature provenance remains the assumption on the signature scheme.
-/

namespace PanZk.Zkvm.AccountableLiveness

/-- Audit exactly the silent complement. A submitted share can itself be invalid. -/
theorem withheld_from_record {n : Nat} {K B S : Type} (R : Rule n K B S)
    (r : Record n B S) (b : Bonds n) :
    let missing := fun i => !(present R r i)
    Withheld R missing r ∧
      (r.posted + R.keys < r.now → b.next ≤ epochOf R r → n < R.t + count missing →
        auditMissingShares R b r = some (audited R b r)) := by
  intro missing
  have absent : Withheld R missing r := fun i h => by simpa [missing] using h
  exact ⟨absent, fun late next big =>
    ite_eq_left (And.intro late (And.intro next (withheld_stalls big absent)))⟩

#assert_std_axioms withheld_from_record
end PanZk.Zkvm.AccountableLiveness

namespace PanZk.Zkvm.FocilInclusionList

/-- A leader can meet the inclusion obligations even if it did not hear from
non-signers. Corrupt signers impose no list delivery condition. -/
theorem signedByRule_of_delivered {N : Nat} (R : Rules N) (bad S : Fin N → Bool)
    (seen : Fin N → List (InclusionList N)) (lists : List (InclusionList N))
    (sent : ∀ v, S v = true → bad v = false → ∀ l ∈ seen v, l ∈ lists) :
    SignedByRule R bad S seen (leaderBatch R lists) := by
  intro v signed honest
  apply pack_accepted
  intro e he
  obtain ⟨⟨l, hl, a, m⟩, _⟩ := mem_observedUnion.1 he
  exact ⟨l.entries, List.mem_map.2 ⟨l, List.mem_filter.2 ⟨sent v signed honest l hl, a⟩, rfl⟩, m⟩

#assert_std_axioms signedByRule_of_delivered
end PanZk.Zkvm.FocilInclusionList

namespace PanZk.Zkvm.NodeLogSigns
open PanZk.Zkvm.NodeLog
open PanZk.Zkvm.DoubleSealWatchtower (Unforged Ruled)
open PanZk.Zkvm.QAxAnchorQuorum (UnforgedQAx RuledQAx)

/-- Reconstruct the actual crash and recovery steps. The only two emissions
are the same anchor. The attempted record in the torn frame never escapes. -/
theorem replayed_seal {C : Sum} {n : UInt64} {i r : B32} {w : Wire} {x : Said}
    (hm : (code.to (.said (.seal n i r w))).length ≤ most)
    (hx : (code.to (.said x)).length ≤ most)
    (other : kind.place x ≠ kind.place (.seal n i r w))
    {k : Nat} (short : k < 24) :
    ∃ d cut : Bytes, cut.length = d.length + k ∧
      Step C code kind d none cut ∧ Step C code kind cut (some (.seal n i r w)) d ∧
      Life C code kind [] [.seal n i r w, .seal n i r w] d := by
  obtain ⟨d, cut, _, _, len, _, _, fail, _, replay, life⟩ :=
    a_life (C := C) (E := code) (K := kind) hm hx other short
  exact ⟨d, cut, len, fail, replay, life⟩

variable {n : UInt64} {i r V : B32} {w : Wire} {x : Said}
    (hm : (code.to (.said (.seal n i r w))).length ≤ most)
    (hx : (code.to (.said x)).length ≤ most)
    (other : kind.place x ≠ kind.place (.seal n i r w))

open PanZk.Zkvm.DoubleSealWatchtower (sealed)
open PanZk.Zkvm.QAxAnchorQuorum (qaxAnchorMsg)

/-- A byte receipt for a seal determines the log number and both roots.
The two roots are independently length checked. -/
theorem sealed_identifies_event {j : UInt64} {a b : B32}
    (h : sealed V j a b = sealed V n i r) : j = n ∧ a = i ∧ b = r := by
  unfold sealed at h
  have rest := List.append_cancel_left (List.append_cancel_left h)
  obtain ⟨slot, roots⟩ := List.append_inj rest (by simp)
  obtain ⟨ea, eb⟩ := List.append_inj roots (by rw [a.2, i.2])
  have numbers := congrArg val slot
  rw [val_le 8 _ j.toNat_lt, val_le 8 _ n.toNat_lt] at numbers
  exact ⟨UInt64.toNat_inj.mp numbers, Subtype.ext ea, Subtype.ext eb⟩

/-- The signature assumption concerns issued bytes only. The conclusion
recovers a corresponding typed entry in the actual log. -/
theorem unforged_of_sealed_bytes {σ : Type} {ok : Bytes → σ → Bool} {out : List Said}
    (issued : ∀ j a b g, ok (sealed V j a b) g = true →
      ∃ k u v wire, Said.seal k u v wire ∈ out ∧ sealed V j a b = sealed V k u v) :
    Unforged V ok out := by
  intro j a b g yes
  obtain ⟨k, u, v, wire, mem, same⟩ := issued j a b g yes
  obtain ⟨rfl, rfl, rfl⟩ := sealed_identifies_event same
  exact ⟨wire, mem⟩

theorem qax_le32_val (z : Nat) (hz : z < 4294967296) :
    val (Solana.QAx.le32 z) = z := by
  simp [Solana.QAx.le32, val, Nat.toUInt8]
  omega

/-- Recover the complete 64-bit slot from the two little-endian halves of
a QAx vote. Equality of messages gives equality of payload bytes only. -/
theorem qax_message_fields {payload : B32 → B32 → B32 → Bytes} {j : UInt64} {a b : B32}
    (h : qaxAnchorMsg payload V j a b = qaxAnchorMsg payload V n i r) :
    j = n ∧ payload V a b = payload V i r := by
  unfold qaxAnchorMsg Solana.QAx.message at h
  obtain ⟨hdr, pay⟩ := List.append_inj h (by simp [Solana.QAx.le64, Solana.QAx.le32])
  have slots := List.append_cancel_left hdr
  unfold Solana.QAx.le64 at slots
  obtain ⟨lo, hi⟩ := List.append_inj slots (by simp [Solana.QAx.le32])
  have el := congrArg val lo
  have eh := congrArg val hi
  have hj : j.toNat < 18446744073709551616 := j.toNat_lt
  have hn : n.toNat < 18446744073709551616 := n.toNat_lt
  rw [qax_le32_val _ (by omega), qax_le32_val _ (by omega)] at el eh
  exact ⟨UInt64.toNat_inj.mp (by omega), pay⟩

/-- For compressed QAx payloads, recovering the roots additionally needs
binding between a verified vote and a logged vote at the same slot. This
assumption is scoped to those pairs. The byte receipt determines the slot. -/
theorem unforgedQAx_of_vote_bytes {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {payload : B32 → B32 → B32 → Bytes} {key : Bytes} {out : List Said}
    (issued : ∀ j a b g, Solana.QAx.verify p ks (qaxAnchorMsg payload V j a b) key g = true →
      ∃ k u v wire, Said.seal k u v wire ∈ out ∧
        qaxAnchorMsg payload V j a b = qaxAnchorMsg payload V k u v)
    (bound : ∀ j a b g, Solana.QAx.verify p ks (qaxAnchorMsg payload V j a b) key g = true →
      ∀ u v wire, Said.seal j u v wire ∈ out → payload V a b = payload V u v → a = u ∧ b = v) :
    UnforgedQAx p ks payload V key out := by
  intro j a b g yes
  obtain ⟨k, u, v, wire, mem, same⟩ := issued j a b g yes
  obtain ⟨rfl, fields⟩ := qax_message_fields same
  obtain ⟨rfl, rfl⟩ := bound j a b g yes u v wire mem fields
  exact ⟨wire, mem⟩

#assert_std_axioms sealed_identifies_event unforged_of_sealed_bytes qax_le32_val qax_message_fields unforgedQAx_of_vote_bytes

include hm hx other in
/-- The signature scheme need only account for the original emission. -/
theorem ruled_replay (C : Sum) {σ : Type} {ok : Bytes → σ → Bool}
    (auth : Unforged V ok [.seal n i r w]) : Ruled V ok := by
  obtain ⟨d, _, _, _, _, life⟩ :=
    replayed_seal (C := C) hm hx other (k := 23) (by decide)
  refine ⟨C, _, d, life, fun j a b g yes => ?_⟩
  obtain ⟨u, hu⟩ := auth j a b g yes
  exact ⟨u, List.mem_cons_of_mem _ hu⟩

include hm hx other in
/-- Replay is equally safe for a QAx vote under the pinned key. -/
theorem ruledQAx_replay (C : Sum) {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {payload : B32 → B32 → B32 → Bytes} {key : Bytes}
    (auth : UnforgedQAx p ks payload V key [.seal n i r w]) : RuledQAx p ks payload V key := by
  obtain ⟨d, _, _, _, _, life⟩ :=
    replayed_seal (C := C) hm hx other (k := 23) (by decide)
  refine ⟨C, _, d, life, fun j a b g yes => ?_⟩
  obtain ⟨u, hu⟩ := auth j a b g yes
  exact ⟨u, List.mem_cons_of_mem _ hu⟩

#assert_std_axioms replayed_seal ruled_replay ruledQAx_replay
end PanZk.Zkvm.NodeLogSigns
