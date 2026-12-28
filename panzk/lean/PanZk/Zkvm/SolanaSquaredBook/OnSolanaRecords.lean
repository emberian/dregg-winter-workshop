-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJoint
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaProof

/-!
# The records of a joint opening from the checked heap

The entry reads a single array at an aligned address. Its decoded payload
is the witness for the copy theorem. The caller supplies the results of
opening the two headers, running the two regions and checking the padding,
and compares the digest field with the final four sponge words.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (arrBytes spongeC)
open PanZk.WitnessedCall.Quorum (padWith)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {p n blocks out ret : Word}
    {s : Settled} {x : Opening} {a b d₀ r₀ c₀ m₀ : Dg}

/-- The checked loop supplies a decodable list. The length comes from
the record count in the program, independently of any proposed witness. -/
theorem decoded (even : p.toNat % 2 = 0) (updates : Keep.Updated H Q mem p n a b) :
    ∃ y, Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some y ∧ y.entries.length = n.toNat := by
  obtain ⟨es, size, _, puts, bytes⟩ := updates.run.stream even n.isLt
  rw [bytes, Keep.decode_keptBytes _ _ _ _ _ puts.six]
  exact ⟨_, rfl, size⟩

theorem records_of_runs (even : p.toNat % 2 = 0)
    (first : Keep.Header H Q s.pre a d₀ r₀ c₀ m₀)
    (last : Keep.Header H Q s.post b (recAt mem p) (recAt mem (p + 2#64)) (recAt mem (p + 4#64)) (recAt mem (p + 6#64)))
    (updates : Keep.Updated H Q mem p n a b) (hash : spongeC mem p blocks (Keep.carry out) ret)
    (size : (128 + 193 * n.toNat) / 136 + 1 = blocks.toNat)
    (padding : arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * n.toNat)))
    (digest : x.kept = Keep.dgOfBytes (arrBytes mem (out + w64 (11 * (blocks.toNat - 1))) 32))
    {y : Keep.Payload} (read : Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some y) :
    Records H Q s x y.entries y.done y.registry y.counts y.sums := by
  obtain ⟨es, d, r, c, m, _, shown, bytes, eq⟩ := Keep.shown_of_runs even first last updates hash size padding
  have six : ∀ e ∈ es, e.record.length = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, puts, _⟩ := shown
    exact puts.six
  rw [bytes, Keep.decode_keptBytes _ _ _ _ _ six] at read
  cases read
  exact ⟨shown, digest.trans eq⟩

/-- The declared record order is a consequence of the checked writes. -/
theorem Records.rising {es : List Keep.Entry} {d r c m : Dg} (h : Records H Q s x es d r c m) :
    Keep.Rising (es.map (Keep.Entry.rank H)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, order, _⟩ := h.1
  exact order

#assert_std_axioms decoded records_of_runs Records.rising

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
