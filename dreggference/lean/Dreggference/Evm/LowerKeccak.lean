-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerBase

/-!
# Keccak-256 of message words, as a 256-bit word

`keccakMsgW msg` hashes the bytes of the message words `msg` (each word's eight little-endian
bytes, in order) with `keccak256FlatW` and byte swaps the digest words back into the four
little-endian limbs of the digest read big-endian, which is how the EVM reads a `KECCAK256`
result. `keccakMsgW_sound`: for message words whose bytes are `bs`, the limbs hold Jaune's
`Bytes.keccak bs` (`KeccakBridge.keccak256Words_eq_jaune`).

The expression lowering (`LowerExpr`) builds the message words of a lifted byte string and
calls this gadget.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256 PanZk.Keccak.Keccak256Slab
set_option autoImplicit false

/-- The digest limbs of the message words `msg`. -/
def keccakMsgW (msg : List WWord) : SlabM (List SlabLin) := do
  let dg ← keccak256FlatW (n := msg.length) [] ⟨msg, rfl⟩
  let d0 ← bswap64W (dg.words.getD 3 default)
  let d1 ← bswap64W (dg.words.getD 2 default)
  let d2 ← bswap64W (dg.words.getD 1 default)
  let d3 ← bswap64W (dg.words.getD 0 default)
  return [d0.lin, d1.lin, d2.lin, d3.lin]

theorem keccakMsgW_noPub (msg : List WWord) : NoPub (keccakMsgW msg) := by
  unfold keccakMsgW
  refine NoPub.bind (NoPub.of (keccak256FlatW_pubIoRev _ _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  exact NoPub.pure _

theorem keccakMsgW_sound (w : Nat → BitVec 64) (msg : List WWord) (bs : Bytes)
    (hmsg : (msg.map (·.val w)).flatMap le8 = bs) :
    SlabSound w (keccakMsgW msg) (fun r => Holds w r bs.keccak) := by
  unfold keccakMsgW
  apply (keccak256FlatW_sound w [] ⟨msg, rfl⟩).step; intro dg hdg
  have hmsgv : (⟨msg, rfl⟩ : WVec msg.length).vals w = msg.map (·.val w) := rfl
  rw [hmsgv, List.nil_append, hmsg] at hdg
  have hk := KeccakBridge.keccak256Words_eq_jaune bs
  rw [← hdg] at hk
  have hl : dg.words.length = 4 := dg.len_eq
  obtain ⟨g0, g1, g2, g3, hg⟩ : ∃ g0 g1 g2 g3, dg.words = [g0, g1, g2, g3] := by
    match dg.words, hl with
    | [g0, g1, g2, g3], _ => exact ⟨g0, g1, g2, g3, rfl⟩
  have hv : dg.vals w = [g0.val w, g1.val w, g2.val w, g3.val w] := by
    simp [WVec.vals, hg]
  rw [hv] at hk
  generalize hK : bs.keccak = K at hk
  obtain ⟨⟨A, B⟩, ⟨C, D⟩⟩ := K
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, U256.toBytes, U128.toBytes,
    List.append_assoc] at hk
  have hlen : ∀ v : BitVec 64, (le8 v).length = 8 := fun _ => rfl
  have hlen' : ∀ u : UInt64, u.toBytes.length = 8 := fun _ => rfl
  obtain ⟨e0, hk⟩ := List.append_inj hk (by rw [hlen, hlen'])
  obtain ⟨e1, hk⟩ := List.append_inj hk (by rw [hlen, hlen'])
  obtain ⟨e2, e3⟩ := List.append_inj hk (by rw [hlen, hlen'])
  have q0 : g0.val w = bswap64 A.toBitVec := le8_inj (by rw [e0, le8_bswap])
  have q1 : g1.val w = bswap64 B.toBitVec := le8_inj (by rw [e1, le8_bswap])
  have q2 : g2.val w = bswap64 C.toBitVec := le8_inj (by rw [e2, le8_bswap])
  have q3 : g3.val w = bswap64 D.toBitVec := le8_inj (by rw [e3, le8_bswap])
  rw [hg]
  apply (bswap64W_sound w _).step; intro d0 h0
  apply (bswap64W_sound w _).step; intro d1 h1
  apply (bswap64W_sound w _).step; intro d2 h2
  apply (bswap64W_sound w _).step; intro d3 h3
  apply SlabSound.pure
  apply Holds.of_limbs
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h0 h1 h2 h3
  show _ = u256Limbs ⟨⟨A, B⟩, ⟨C, D⟩⟩
  simp only [List.map_cons, List.map_nil, WWord.eval_lin, h0, h1, h2, h3, q0, q1, q2, q3,
    bswap64_bswap64]
  rfl

end Dreggference.Evm.Sym
