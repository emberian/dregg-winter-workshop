-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Statement

/-! # From the shared quorum's output to the directory policy

The quorum reads a 408-byte message including its context. The directory
uses the remaining 387 bytes as the statement. Its additional checks are
the minimum of two signatures and an ordered time window. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked w64)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.WitnessedCall (Bytes ofU8 toU8)
open PanZk.WitnessedCall.Quorum (quorumContracts asciiBytes keccak256)

set_option autoImplicit false

def seat (arena : Heap) (i : Nat) := arrBytes arena (154#64 + w64 (2 * i)) 32

def arenaPolicy (arena : Heap) (n t lo hi : Word) : WebPolicy :=
  ⟨(List.range n.toNat).map (fun i => ofU8 (seat arena i)), t.toNat, lo.toNat, hi.toNat⟩

def arenaStatement (arena : Heap) := (arrBytes arena 128#64 408).drop 21

private theorem bytes_roundtrip (xs : List UInt8) : toU8 (ofU8 xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change UInt8.ofNat x.toNat :: toU8 (ofU8 xs) = x :: xs
    rw [ih, UInt8.ofNat_toNat]

private theorem distinct_ok {xs : List Bytes} (h : xs.Nodup) : distinct xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', ih ht, and_true]
    cases hc : xs.contains x with
    | false => rfl
    | true => exact False.elim (hx (List.contains_iff_mem.mp hc))

theorem policy_of_quorum {H : Comp} {Q : Asked} {arena : Heap} {n t lo hi r : Word}
    (ht : 2 ≤ t.toNat) (time : lo.toNat ≤ hi.toNat)
    (hq : quorumContracts H Q 0 arena n t [] r) :
    let pol := arenaPolicy arena n t lo hi
    let statement := arenaStatement arena
    pol.Ok ∧ statement.length = 387 ∧ Signed87 pol statement ∧
    signedMessage statement = arrBytes arena 128#64 408 ∧
    keccak256 (asciiBytes "pqtlsn/seat-keys" ++ (pol.pins.map toU8).flatten) =
      (statement.drop 254).take 32 := by
  obtain ⟨_, le, hi4, maj, _, unique, ⟨signers, nd, count, checked⟩, keys, head, _⟩ := hq
  have context : (arrBytes arena 128#64 408).take 21 =
      [0, 19] ++ asciiBytes "pqtlsn/statement/v2" := by
    have e := congrArg (List.take 21) head
    rw [List.take_take] at e
    exact e
  have msg : signedMessage (arenaStatement arena) = arrBytes arena 128#64 408 := by
    unfold signedMessage arenaStatement
    rw [← context, List.take_append_drop]
  have dis : ((List.range n.toNat).map (fun i => ofU8 (seat arena i))).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro i j _ hj lt eq
    have e := congrArg toU8 eq
    rw [bytes_roundtrip, bytes_roundtrip] at e
    exact unique j (List.mem_range.mp hj) i lt e.symm
  refine ⟨?_, by simp [arenaStatement, arrBytes_length], ⟨signers, nd, count, ?_⟩, msg, ?_⟩
  · simp only [WebPolicy.Ok, WebPolicy.check, arenaPolicy, Bool.and_eq_true,
      List.length_map, List.length_range]
    refine ⟨⟨⟨⟨⟨⟨decide_eq_true ht, decide_eq_true le⟩, decide_eq_true maj⟩,
      decide_eq_true hi4⟩, distinct_ok dis⟩, ?_⟩, decide_eq_true time⟩
    apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    rw [Bool.and_eq_true]
    refine ⟨by simp [ofU8, seat, arrBytes_length], ?_⟩
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
    exact decide_eq_true u.toNat_lt
  · intro i h
    obtain ⟨lt, pk, σ, hp, pin, sig⟩ := checked i h
    refine ⟨ofU8 (seat arena i), pk, σ, ?_, hp, ?_, ?_⟩
    · simp [arenaPolicy, lt]
    · rw [bytes_roundtrip]
      exact pin
    · rw [msg]
      exact sig
  · simp only [arenaPolicy, List.map_map, Function.comp_def, bytes_roundtrip, arenaStatement,
      List.drop_drop]
    exact keys

#assert_std_axioms policy_of_quorum
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
