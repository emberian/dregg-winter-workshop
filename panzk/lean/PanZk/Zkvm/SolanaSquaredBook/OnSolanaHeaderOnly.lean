-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaRecords

/-!
# A settlement that writes the four header blocks and no account cells

A change to the slot, fees or registry can move the state root without
changing a single account. The record loop is skipped. The sponge must
still run on one block and the receiver must install the new header.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (arrBytes spongeC)
open PanZk.WitnessedCall.Quorum (padWith)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {p out ret : Word}

/-- The least query relation opening the two state headers together.
Only the header compressions are needed here, even for a large ledger. -/
def Keep.headerQueries (H : Comp) (u v : L2State) : Asked :=
  fun a b => ∀ R, RootIn H R u → RootIn H R v → R a b

theorem Keep.both_headers (H : Comp) (u v : L2State) :
    RootIn H (headerQueries H u v) u ∧ RootIn H (headerQueries H u v) v := by
  have collect {xs : List Dg} {a : Dg}
      (h : ∀ R, RootIn H R u → RootIn H R v → ChainIn H R a xs) :
      ChainIn H (headerQueries H u v) a xs := by
    induction xs generalizing a with
    | nil => trivial
    | cons x xs ih => exact ⟨fun R l r => (h R l r).1, ih fun R l r => (h R l r).2⟩
  exact ⟨⟨collect fun _ h _ => h.1, collect fun _ h _ => h.2⟩,
    ⟨collect fun _ _ h => h.1, collect fun _ _ h => h.2⟩⟩

theorem Keep.Header.from_state {u : L2State} {root : Dg} (asked : RootIn H Q u)
    (eq : rootOf H u = root) :
    Keep.Header H Q root (mapRoot H (accLeaf H u.accounts)) (mapRoot H (setLeaf H u.done))
      (mapRoot H (setLeaf H u.registry)) ⟨w64 u.fees, w64 u.inbox, 0, 0⟩
      ⟨vaultW u.vault, w64 u.slot, w64 u.bondPool, 0⟩ := by
  subst root
  simp only [RootIn, rootOf, headerRoot, header, commit, nar_wide, Keep.Header] at asked ⊢
  exact ⟨asked.1, asked.2, rfl⟩

theorem Keep.Updated.skip (H : Comp) (Q : Asked) (mem : Heap) (p : Word) (a : Dg) :
    Keep.Updated H Q mem p 0#64 a a := by simp [Keep.Updated]

namespace SpanHistory.Joint
open Keep

/-- Derive both header openings and the zero-count branch together.
The start and finish may be different states. No empty ledger, empty
tree, preselected digest or cell hint is required. -/
theorem header_only {u v : L2State} {s : Settled} {x : Opening}
    (old : RootIn H Q u) (new : RootIn H Q v)
    (pre : rootOf H u = s.pre) (post : rootOf H v = s.post)
    (same : u.accounts = v.accounts) (even : p.toNat % 2 = 0)
    (done : recAt mem p = mapRoot H (setLeaf H v.done))
    (registry : recAt mem (p + 2#64) = mapRoot H (setLeaf H v.registry))
    (counts : recAt mem (p + 4#64) = ⟨w64 v.fees, w64 v.inbox, 0, 0⟩)
    (sums : recAt mem (p + 6#64) = ⟨vaultW v.vault, w64 v.slot, w64 v.bondPool, 0⟩)
    (hash : spongeC mem p 1#64 (carry out) ret)
    (padding : arrBytes mem p 136 = padWith 1 136 (arrBytes mem p 128))
    (digest : x.kept = dgOfBytes (arrBytes mem out 32)) :
    ∃ d r c m, arrBytes mem p 128 = keptBytes d r c m [] ∧
      Records H Q s x [] d r c m ∧
      ∀ t, receiveRecords (keccakDg (jointBytes s x)) s x t (arrBytes mem p 128) [] =
        some ⟨t.records, d, r, c, m⟩ := by
  have last : Keep.Header H Q s.post (mapRoot H (accLeaf H u.accounts)) (recAt mem p)
      (recAt mem (p + 2#64)) (recAt mem (p + 4#64)) (recAt mem (p + 6#64)) := by
    rw [same, done, registry, counts, sums]
    exact Keep.Header.from_state new post
  have unchanged := Updated.skip H Q mem p (mapRoot H (accLeaf H u.accounts))
  obtain ⟨es, d, r, c, m, size, _, bytes, _⟩ :=
    shown_of_runs even (Keep.Header.from_state old pre) last unchanged hash rfl padding
  have nil : es = [] := List.length_eq_zero_iff.mp size
  subst es
  have read : decodeKept (arrBytes mem p 128) = some ⟨d, r, c, m, []⟩ := by
    change arrBytes mem p 128 = _ at bytes
    rw [bytes, decode_keptBytes _ _ _ _ _ (by simp)]
  have value : x.kept = dgOfBytes (arrBytes mem (out + w64 (11 * ((1#64).toNat - 1))) 32) := by
    change x.kept = dgOfBytes (arrBytes mem (out + 0#64) 32)
    rw [BitVec.add_zero, digest]
  have records := records_of_runs (x := x) even (Keep.Header.from_state old pre) last unchanged hash rfl padding value read
  refine ⟨d, r, c, m, bytes, records, fun t => ?_⟩
  have eq : keccakDg (arrBytes mem p 128) = x.kept := by
    change arrBytes mem p 128 = _ at bytes
    rw [bytes]
    exact records.2.symm
  rw [receiveRecords, ite_eq_left rfl, receive, ite_eq_left eq, read]
  rfl

/-- One later slot gives an explicit pair for the no-record branch
with a changed state root. The argument works for any account ledger.
It concerns the header commitment, independently of batch admission. -/
theorem next_slot (H : Comp) (u : L2State) (fits : u.slot + 1 < 2^64) :
    let v := { u with slot := u.slot + 1 }
    let R := headerQueries H u v
    u.accounts = v.accounts ∧ RootIn H R u ∧ RootIn H R v ∧
      (Broken H R ∨ rootOf H u ≠ rootOf H v) := by
  let v := { u with slot := u.slot + 1 }
  obtain ⟨before, after⟩ := both_headers H u v
  refine ⟨rfl, before, after, ?_⟩
  by_cases nb : Broken H (headerQueries H u v)
  · exact .inl nb
  right
  intro eq
  have h := Keep.Header.from_state after rfl
  have sums := (root_is nb before h.1 h.2.1 (eq.trans h.2.2)).2.2.2.2
  have diff : (w64 (u.slot + 1)).toNat = (w64 u.slot).toNat :=
    congrArg (fun d : Dg => d.b.toNat) sums
  rw [w64_toNat fits, w64_toNat (by omega)] at diff
  omega

#assert_std_axioms next_slot Keep.both_headers Keep.Header.from_state Keep.Updated.skip header_only

end SpanHistory.Joint
end PanZk.Zkvm.SolanaSquared.Book
