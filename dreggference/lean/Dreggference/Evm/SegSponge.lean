-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockKeys
import Dsig.Emit.Keccak256

/-!
# Range requests as Keccak-f calls

A key per **block count**. Its public words are the four limbs of the published
EVM answer, then 17 limbs per rate block. The receiver computes those limbs
from the same aligned words as `reqsAt`, slicing at the published byte offset
and padding at the published length. No caller supplies padding, a sponge
state, a layout or a digest of the input in place of the input.

`spongeKey_sound` is for the compact key with Keccak-f calls. `checkReqs` also
replays these calls for a receiver with the table words. The solver
works on the full rows and the checker checks the compact trace. Neither route equates accepting an argument with having a trace.
-/

namespace Dreggference.Evm.Seg
open Jaune Sym TrieKeccak
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak PanZk.Keccak.Keccak256Slab

set_option autoImplicit false

/-- All the rate limbs, including the extra block for a multiple of 136 bytes. -/
def rateWords (msg : Bytes) : List (BitVec 64) :=
  (List.range (17 * k256Blocks msg.length)).map (limbOfBytes (k256Pad msg))

private def rateLin (pub : List WWord) (g : Nat) : SlabLin :=
  match (pub.drop 4)[g]? with
  | some x => x.lin
  | none => SlabLin.zero

private theorem rateLin_eval (w : Nat → BitVec 64) (pub : List WWord) (msg : Bytes)
    (h : (pub.map (·.val w)).drop 4 = rateWords msg) (g : Nat) :
    (rateLin pub g).eval w = limbOfBytes (k256Pad msg) g := by
  have e := congrArg (fun xs => xs[g]?) h
  simp only [← List.map_drop, rateWords, List.getElem?_map] at e
  by_cases hg : g < 17 * k256Blocks msg.length
  · rw [List.getElem?_eq_getElem (by simpa using hg : g < (List.range _).length),
      List.getElem_range] at e
    unfold rateLin
    split <;> rename_i hx <;> rw [hx] at e
    · simpa only [Option.map_some, Option.some.injEq, WWord.eval_lin] using e
    · cases e
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hg :
      (List.range _).length ≤ g)] at e
    have miss : (pub.drop 4)[g]? = none := by simpa using e
    rw [rateLin, miss, show SlabLin.zero = SlabLin.const 0#64 from rfl, eval_const]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [limbOfBytes_bit _ _ _ hi]
    unfold k256Blocks at hg
    simp [blockBit, k256Pad, padAt, k256Last, TrieKeccak.byteAt_eq_getD,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : msg.length ≤ (64*g+i)/8),
      show (64*g+i)/8 ≠ msg.length by omega,
      show (64*g+i)/8 ≠ 136 * (msg.length / 136) + 135 by omega]

private def spongeBody (n : Nat) (pub : WVec (4 + 17 * n)) : SlabM (WVec (4 + 17 * n)) := do
  let bases ← allocKeccakFSlots n
  let dg ← laySlotsW bases (rateLin pub.words)
  let limbs ← digestW dg
  assertLins limbs (chunk pub.words 0)
  return pub

private theorem body_noPub (n : Nat) (pub : WVec (4 + 17 * n)) : NoPub (spongeBody n pub) :=
  NoPub.bind (NoPub.of (allocKeccakFSlots_pubIoRev _)) fun _ =>
  NoPub.bind (NoPub.of (laySlotsW_pubIoRev _ _)) fun _ =>
  NoPub.bind (digestW_noPub _) fun _ =>
  NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => NoPub.pure _

def spongeM (n : Nat) : SlabM (WVec (4 + 17 * n)) :=
  allocPubVec (4 + 17 * n) >>= spongeBody n

private theorem sponge_spec (w : Nat → BitVec 64) (msg : Bytes) :
    SlabSoundPub w (spongeM (k256Blocks msg.length)) (fun pub => pub.vals w)
      (fun pub => (pub.vals w).drop 4 = rateWords msg →
        msg.keccak.toNat = pubNat (pub.vals w) 0) := by
  unfold spongeM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w _) (body_noPub _) (fun _ _ => rfl) ?_
  intro pub _
  refine ⟨fun s hsat h => ?_⟩
  have hr : (pub.vals w).drop 4 = rateWords msg := h
  have body : SlabSound w (spongeBody _ pub) (fun _ => msg.keccak.toNat = pubNat (pub.vals w) 0) := by
    unfold spongeBody
    apply (allocKeccakFSlots_sound w _).step
    intro bases hb
    apply (laySlotsW_sound w bases _ msg (rateLin_eval w _ msg hr) hb.1
      (fun b h => (hb.2 b h).out)).step
    intro dg hdg
    apply (digestW_sound w dg msg hdg).step
    intro limbs hl
    apply (assertLins_sound w limbs (chunk pub.words 0)
      (hl.1.trans (chunk_length _ _ (by rw [pub.len_eq]; omega)).symm)).step
    intro _ eq
    exact SlabSound.pure w _ (hl.2.symm.trans (eq.trans (linsVal_chunk w _ 0)))
  exact body.hold s hsat

def spongeKey (n : Nat) : Dsig.Compiler.SlabCall.Circuit :=
  keyOf (SlabM.build (spongeM n))

theorem spongeRows_sound {w : Nat → BitVec 64} {msg : Bytes} {ans : List (BitVec 64)}
    (len : ans.length = 4)
    (sat : (SlabM.build (spongeM (k256Blocks msg.length))).Sat (ans ++ rateWords msg) w) :
    msg.keccak.toNat = natLE ans := by
  obtain ⟨pub, h⟩ := SlabM.run_sound (sponge_spec w msg) sat
  rw [← pub, List.drop_left' len] at h
  simpa only [pubNat, Nat.mul_zero, List.drop_zero, List.take_left' len] using h rfl

/-- Sound after replacing each permutation slot by a call, eliminating
linear rows and compacting. The public answer is in EVM byte order. -/
theorem spongeKey_sound {w : Nat → BitVec 64} {msg : Bytes} {ans : List (BitVec 64)}
    (len : ans.length = 4)
    (sat : (spongeKey (k256Blocks msg.length)).Sat (ans ++ rateWords msg) w) :
    msg.keccak.toNat = natLE ans :=
  keyOf_carries _ _ _ (fun _ hs => spongeRows_sound len hs) w sat

/-- Solve only for the private trace. Always check the result against the
original public words, including the answer. -/
def replaySponge (msg : Bytes) (ans : List (BitVec 64)) : Bool :=
  let c := SlabM.build (spongeM (k256Blocks msg.length))
  let pub := ans ++ rateWords msg
  ans.length == 4 && match SlabSolve.solve c [] (c.pubIoWords.zip pub) with
    | .error _ => false
    | .ok ws =>
      match keyOfWith c with
      | none => false
      | some (key, f) => BlockKeys.checkCircuit key pub (fun i => ws.getD (f i) 0)

theorem replaySponge_calls {msg : Bytes} {ans : List (BitVec 64)}
    (ok : replaySponge msg ans = true) :
    ans.length = 4 ∧ ∃ w, (spongeKey (k256Blocks msg.length)).Sat (ans ++ rateWords msg) w := by
  simp only [replaySponge, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨len, h⟩ := ok
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i key f he
      rw [← keyOfWith_fst he] at h
      exact ⟨len, _, BlockKeys.checkCircuit_sat (keyOf_co _) h⟩

theorem replaySponge_sound {msg : Bytes} {ans : List (BitVec 64)}
    (ok : replaySponge msg ans = true) : msg.keccak.toNat = natLE ans := by
  obtain ⟨len, _, sat⟩ := replaySponge_calls ok
  exact spongeKey_sound len sat

def reqBytes (p : SegPlan) (pub : List (BitVec 64)) (rv : Nat → Nat → Nat) (j : Nat) : Bytes :=
  spanBytes (rv j) (pubNat pub (p.spec.nrb + j)) (pubNat pub (p.spec.nrb + p.spec.nr + j))

def reqAnswer (p : SegPlan) (pub : List (BitVec 64)) (j : Nat) : List (BitVec 64) :=
  (pub.drop (4 * (p.spec.nrb + 2 * p.spec.nr + j))).take 4

theorem keccakReqs_of_calls {p : SegPlan} {pub : List (BitVec 64)} {rv : Nat → Nat → Nat}
    (calls : ∀ j, j < p.spec.nr →
      let msg := reqBytes p pub rv j
      let ans := reqAnswer p pub j
      ans.length = 4 ∧ ∃ w, (spongeKey (k256Blocks msg.length)).Sat (ans ++ rateWords msg) w) :
    KeccakReqs p pub rv := by
  intro j h x l hj
  obtain ⟨len, w, sat⟩ := calls j (List.getElem?_eq_some_iff.mp hj).1
  exact spongeKey_sound len sat

def checkReqs (p : SegPlan) (pub : List (BitVec 64)) (rv : Nat → Nat → Nat) : Bool :=
  (List.range p.spec.nr).all fun j => replaySponge (reqBytes p pub rv j) (reqAnswer p pub j)

theorem checkReqs_sound {p : SegPlan} {pub : List (BitVec 64)} {rv : Nat → Nat → Nat}
    (ok : checkReqs p pub rv = true) : KeccakReqs p pub rv := by
  exact keccakReqs_of_calls fun j hj => replaySponge_calls (List.all_eq_true.mp ok j (List.mem_range.mpr hj))

/- Independent byte-sponge cross-check. Start at the last byte of a word.
At length 135 the padding bits share a byte, at 136 a new block is needed. -/
#guard [0, 1, 32, 135, 136, 137, 272].all fun len =>
  let msg := spanBytes (fun a => 257 + a) 31 len
  let ans := u256Limbs (Bytes.toU256 (Dsig.Emit.keccak256 msg))
  replaySponge msg ans && !replaySponge msg (ans.modify 1 (· ^^^ 1))

#assert_std_axioms spongeRows_sound spongeKey_sound replaySponge_calls replaySponge_sound
  keccakReqs_of_calls checkReqs_sound
end Dreggference.Evm.Seg
