-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Block
import Dsig.Compiler.SlabKey
import PanZk.Keccak.KeccakCall

/-!
# The WETH9 transfer's keys: one per storage shape, chosen by the instance

`Weth9Tx.txCircuit UA UB AU` serves every caller and recipient whose storage paths have the
shapes `UA`, `UB` and whose token account sits on the path `AU`. Which shape a transfer has is a
fact of the state it runs on, so the key its proof is checked under is chosen by data. `txCanon`
says this in the protocol's terms (`Dsig.Compiler.SlabKey.Canon`): the code is the shape, the
key is the transaction circuit of that shape with its Keccak permutations as calls, and the one
theorem for every shape is `Weth9Tx.tx_root`. A registry over `TxShape` then holds as many keys
as there are shapes in use, a receipt names the shape and the key's digest, and adding a shape
adds an entry.

`chain_of_tx` and `Chain.append`: one transfer's statement is a `Weth9Block.Chain` of one link,
and chains whose roots meet are one chain. So proofs under a block key
(`Weth9BlockCircuit.block_chain`) and proofs under single-transfer keys of any shapes are links
of the same chain: a sequence may mix them freely, and what a receiver learns of the two end
roots does not depend on how the transfers were grouped.

`transfer_called`: a `transfer` proved separately, as the callee of a call some other proof
named by a record of the callee's shape and its 28 public words (state root before and after,
call value, caller, amount, recipient, gas), establishes `Weth9Tx.TxRoot` of the record the
caller bound (`SlabKey.call_linked`). No lifted caller exists yet in this repository (the EVM
lifter refuses `CALL`); this is the callee's half and the receiver's check.
-/

namespace Dreggference.Evm.Weth9Keys
open Dsig Dsig.Compiler Dsig.Compiler.SlabCall PanZk.Keccak.KeccakCall
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit Dreggference.Evm.Weth9Tx
set_option autoImplicit false

/-- What a transfer's key depends on: the shapes of the two storage paths it writes and the
token's account path. -/
structure TxShape where
  a : TrieKey.UpdateK
  b : TrieKey.UpdateK
  acct : AcctUpdate

def TxShape.ok (s : TxShape) : Bool :=
  s.a.ok && s.b.ok && s.acct.ok && s.acct.key.length == 64 && s.acct.key.all (· < 16)

/-- The key of a shape: the transaction circuit with its Keccak permutations as coprocessor
calls; none when the shape does not check or the lift refuses. -/
def txKey (s : TxShape) : Option SlabKey.Key :=
  if s.ok then (liftKeccak (txCircuit s.a s.b s.acct)).map SlabKey.Circuit.key else none

/-- **The transfer's key as a function of its shape** (`SlabKey.Canon`): a proof under
`txKey s` establishes `Weth9Tx.TxRoot s.acct`. Who discharges `hR`: the node, whose prover for
the name `keccak-f1600` enforces the Keccak-f permutation (`Dsig.Compiler.SlabCall.keccakFCo.Rel`). -/
def txCanon (R : SlabKey.Rels)
    (hR : ∀ i o, R keccakFCo.tag keccakFCo.params i o ↔ keccakFCo.Rel i o) : SlabKey.Canon R TxShape where
  spec := fun s => TxRoot s.acct
  key := txKey
  sound := by
    intro s k hk
    unfold txKey at hk
    split at hk
    · next hs =>
      simp only [TxShape.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨⟨ha, hb⟩, hacct⟩, hlen⟩, hnib⟩ := hs
      cases hc : liftKeccak (txCircuit s.a s.b s.acct) with
      | none => simp [hc] at hk
      | some c =>
        simp only [hc, Option.map_some, Option.some.injEq] at hk
        subst hk
        exact SlabKey.refines_of_circuit R c
          (fun b hb' i o => by rw [liftKeccak_co _ c hc b hb']; exact hR i o) _
          (fun pubIo w hsat => liftKeccak_carries _ c hc pubIo _
            (fun _ h => tx_root s.a s.b s.acct ha hb hacct hlen hnib h) w hsat)
    · cases hk

#assert_std_axioms txCanon

open Dreggference.Evm.Weth9Block in
/-- A transfer's statement is a chain of one link, its call words and gas words the link's. -/
theorem chain_of_tx (AU : AcctUpdate) (pubIo : List (BitVec 64)) (h : TxRoot AU pubIo) :
    Chain AU (pubBytes pubIo 0) [pubIo.drop 8] (pubBytes pubIo 1) :=
  .cons ((txRoot_iff AU pubIo).1 h) (.nil _)

open Dreggference.Evm.Weth9Block in
/-- Chains whose roots meet are one chain. -/
theorem Chain.append {AU : AcctUpdate} {r mid r' : Dreggference.Finality.History.Raw}
    {c1 c2 : List (List (BitVec 64))} (h1 : Chain AU r c1 mid) (h2 : Chain AU mid c2 r') :
    Chain AU r (c1 ++ c2) r' := by
  induction h1 with
  | nil _ => exact h2
  | cons ht _ ih => exact .cons ht (ih h2)

#assert_std_axioms chain_of_tx Chain.append

/-- **A separately proved transfer is the call its caller named.** Who discharges the
hypotheses: `hreg` is the registry's invariant (`SlabKey.admit_sound`); `hacc` the receiver's
lookup of the callee claim's shape and key digest; `proved` the proof system's soundness for the
callee's proof; `hlink` the receiver's comparison of the record digest among the caller's
public words with the digest of the callee claim's shape and public words. -/
theorem transfer_called {R : SlabKey.Rels}
    (hR : ∀ i o, R keccakFCo.tag keccakFCo.params i o ↔ keccakFCo.Rel i o) [DecidableEq TxShape]
    {Hk : SlabKey.Key → Digest50} {Hr : SlabKey.Record TxShape → Digest50}
    {reg : SlabKey.Registry TxShape} {keys : List SlabKey.Key}
    (hreg : SlabKey.Registry.Sound (txCanon R hR) Hk reg keys)
    (callee : SlabKey.Claim TxShape) (hacc : reg.accepts callee = true)
    {k : SlabKey.Key} (hk : Hk k = callee.key) (hproves : k.proves R callee.pubIo)
    (rec : SlabKey.Record TxShape) (hlink : Hr rec = Hr ⟨callee.code, callee.pubIo⟩) :
    CollisionIn Hk (k :: keys) ∨ CollisionIn Hr [rec, ⟨callee.code, callee.pubIo⟩] ∨
      TxRoot rec.code.acct rec.pubIo :=
  SlabKey.call_linked hreg callee hacc hk hproves rec hlink

#assert_std_axioms transfer_called

end Dreggference.Evm.Weth9Keys
