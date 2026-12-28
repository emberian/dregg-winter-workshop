-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Policy

/-! # The signed statement is a relayed v2 session

Read the tag, kind and five trailing metadata bytes from the same
message on which the quorum checks signatures. The engine and
quorum checks then imply success of the wire parser. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length arrBytes_getD wordByte wd)
open PanZk.WitnessedCall.Quorum (quorumContracts asciiBytes)
open PqTlsn.Spec.Wire (parse Core tag version knownSplit quorumOk)
set_option autoImplicit false
set_option maxRecDepth 4096

private theorem arena_get (m : Heap) (i : Nat) (hi : 21 + i < 408) :
    ((arenaStatement m).getD i 0).toNat =
      ((wd m 128#64 ((21+i)/8)).toNat >>> (8*((21+i)%8))) % 256 := by
  have h : (arenaStatement m).getD i 0 = (arrBytes m 128#64 408).getD (21+i) 0 := by
    simp only [arenaStatement, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [h, arrBytes_getD _ _ _ _ hi, wordByte, UInt8.toNat_ofNat']

private theorem parsed {b : List UInt8} {n t : Nat} (hlen : b.length = 387)
    (hh : b.take 18 = tag ++ [2, 1])
    (he : (b.getD 318 0).toNat = 1)
    (hs : knownSplit (b.getD 320 0).toNat = true)
    (hn : (b.getD 321 0).toNat = n) (ht : (b.getD 322 0).toNat = t)
    (hq : quorumOk n t (b.getD 319 0).toNat = true) :
    parse b = some (.shared ⟨Core.parse b, 1, (b.getD 319 0).toNat, (b.getD 320 0).toNat,
      n, t, PqTlsn.Spec.Wire.slice b 323 32, .relayed (PqTlsn.Spec.Wire.slice b 355 32)⟩) := by
  have tagEq : b.take 16 = tag := by
    have eq := congrArg (List.take 16) hh
    rw [List.take_take] at eq
    exact eq
  have ver : (b.getD 16 0).toNat = version := by
    have eq := congrArg (fun x => (x.getD 16 0).toNat) hh
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 16 < 18 by decide)] at eq ⊢
    exact eq
  have kind : (b.getD 17 0).toNat = 1 := by
    have eq := congrArg (fun x => (x.getD 17 0).toNat) hh
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 17 < 18 by decide)] at eq ⊢
    exact eq
  simp only [parse, hlen, tagEq, ver, kind, he, hs, hn, ht, hq]
  simp

/-- Neither the parser result nor a well-formed statement is an input. -/
theorem parse_of_quorum {H : Comp} {Q : Asked} {m : Heap} {n t r : Word}
    (hq : quorumContracts H Q 0 m n t [] r) :
    let b := arenaStatement m
    parse b = some (.shared ⟨Core.parse b, 1, (b.getD 319 0).toNat, (b.getD 320 0).toNat,
      n.toNat, t.toNat, PqTlsn.Spec.Wire.slice b 323 32, .relayed (PqTlsn.Spec.Wire.slice b 355 32)⟩) := by
  obtain ⟨lo, le, hi, maj, _, _, _, _, head, _, engine, bind, splitCheck, seats, threshold, _⟩ := hq
  have hh : (arenaStatement m).take 18 = tag ++ [2, 1] := by
    have e := congrArg (List.drop 21) head
    rw [List.drop_take] at e
    exact e
  have hbind : ((arenaStatement m).getD 319 0).toNat ≤ n.toNat := by
    rw [arena_get _ _ (by decide)]
    exact bind
  apply parsed (by simp [arenaStatement, arrBytes_length]) hh
  · rw [arena_get _ _ (by decide)]
    exact engine
  · rw [arena_get _ _ (by decide)]
    change knownSplit (((wd m 128#64 42).toNat >>> 40) % 256) = true
    try dsimp only at splitCheck
    rcases splitCheck with h | h | h
    · simp only [knownSplit, Bool.or_eq_true, decide_eq_true_eq]
      omega
    · rw [h]; decide
    · rw [h]; decide
  · rw [arena_get _ _ (by decide)]
    exact seats
  · rw [arena_get _ _ (by decide)]
    change ((wd m 128#64 42).toNat >>> 56) % 256 = t.toNat
    rw [threshold, Nat.mod_eq_of_lt (by omega)]
  · simp only [quorumOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨lo, le⟩, maj⟩, hi⟩, hbind⟩

#assert_std_axioms parse_of_quorum
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
