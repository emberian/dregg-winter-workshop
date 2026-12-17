-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.PathKey
import Dreggference.Evm.TmplBlock
import Dsig.Compiler.SlabKey

/-!
# A block's keys: path templates run in lanes, named by their code

A block's execution is proved as members of one batch
(`dsig_slab::slab_circuit::verify_slab_circuit_batch`): each member is one template with a count,
the template written once (`TmplBlock.tmplCircuit`). In the protocol's terms
(`Dsig.Compiler.SlabKey`):

* `pathCanon` is the rewriting whose code is a contract's code and a path's shape and whose key
  is `pathKey` of them (Keccak-f permutations as `keccak-f1600` calls); the one theorem for every
  code and shape is `pathKey_sound`, whose conclusion is `PathStmt`, under node relations that
  give `keccak-f1600` the permutation's relation.
* `laneKey k n` is `n` lanes of a flat key `k` (its call families one instance each, each made a
  family over the lanes: `TmplBlock.tmplKey`), and `laneKey_proves` says a proof under it proves
  `k` of every lane's public words (`TmplBlock.tmplKey_sat`).
* `blockCanon` is `SlabKey.Canon.lanes` of the two: a member's code is a path's code and a count.
* `path_block` is what a receiver establishes of a block's members when it computes each member's
  wiring value from the member's code (`SlabKey.planned_block`): `PathStmt` of every lane of
  every member. The receiver holds no key it was sent and no registry.
-/

namespace Dreggference.Evm.BlockKeys
open Jaune
open Dsig.Compiler Dsig.Compiler.SlabCircuit
open Dreggference.Evm.Sym Dreggference.Evm.TmplBlock
set_option autoImplicit false

/-- What a path template's key depends on: the fork's extensions, the contract's code and the
path's shape. -/
structure PathCode where
  feats : List Feature
  code : ByteArray
  shape : Shape

/-- What a proof under a path template's key establishes of its public words: the conclusion of
`pathKey_sound`. -/
def PathStmt (c : PathCode) (pubIo : List (BitVec 64)) : Prop :=
  ∃ p, pathPlan c.feats c.code c.shape = some p ∧
    ∀ env : Env, env.ctx.code = c.code → (∀ f ∈ c.feats, f.get env.ctx.block.rules.opcodes = true) →
      KeyHyp p.spec pubIo env →
      (∀ j e, p.spec.outs[j]? = some e →
        pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval env).toNat) ∧
      ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
        env.store = storeOf env.ctx s →
        (Res.of (Frame.run ⟨0, env.ctx, s⟩)).Agrees (p.path.run env (strip s))

/-- The key of a path template. -/
def pathKeyOf (c : PathCode) : SlabKey.Key := SlabKey.Circuit.key (pathKey c.feats c.code c.shape)

/-- The node gives the name `keccak-f1600` the Keccak-f permutation's relation. -/
def KeccakRel (R : SlabKey.Rels) : Prop :=
  ∀ i o, R PanZk.Keccak.KeccakCall.keccakFCo.tag PanZk.Keccak.KeccakCall.keccakFCo.params i o ↔
    PanZk.Keccak.KeccakCall.keccakFCo.Rel i o

/-- **A path template's key as a function of its code and shape** (`SlabKey.Canon`). Who
discharges `hR`: the node, whose prover for the name `keccak-f1600` enforces the Keccak-f
permutation (as for `Weth9BlockCircuit.blockCanon`). -/
def pathCanon (R : SlabKey.Rels) (hR : KeccakRel R) : SlabKey.Canon R PathCode where
  spec := PathStmt
  key := fun c => some (pathKeyOf c)
  sound := by
    intro c k hk
    cases hk
    exact SlabKey.refines_of_circuit R _
      (fun b hb i o => by rw [pathKey_co b hb]; exact hR i o) _ (fun _ w hw => pathKey_sound hw)

/-- A key `tmplKey` repeats as it is: no blocks, no lookups, public words among its words, every
call family one instance on words of the key (`TmplBlock.OneCalls`). -/
def flat (k : SlabKey.Key) : Bool :=
  k.base.blocks.isEmpty && k.base.shoutReads.isEmpty &&
    (k.base.pubIoWords.all fun i => decide (i < k.base.numWords)) &&
    k.calls.all fun b => b.families.all fun f =>
      f.count == 1 && (f.ins ++ f.outs).all fun p => decide (p.1 < k.base.numWords)

/-- `n` lanes of a key: the template written once with the count `n` (`TmplBlock.tmplKey`); for a
key that is not `flat`, a key nothing satisfies. -/
def laneKey (k : SlabKey.Key) (n : Nat) : SlabKey.Key :=
  if flat k then tmplKey k n else ⟨noKey, []⟩

/-- Lane `r`'s public words. -/
def lanePub (k : SlabKey.Key) (r : Nat) (pub : List (BitVec 64)) : List (BitVec 64) :=
  instPub k.base pub r

/-- **A proof under `n` lanes of a key proves the key of every lane's public words.** -/
theorem laneKey_proves (R : SlabKey.Rels) (k : SlabKey.Key) (n : Nat) (pub : List (BitVec 64))
    (h : (laneKey k n).proves R pub) : ∀ r, r < n → k.proves R (lanePub k r pub) := by
  intro r hr
  obtain ⟨w, hk⟩ := h
  unfold laneKey at hk
  split at hk
  · next hf =>
    simp only [flat, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hf
    obtain ⟨⟨⟨hb, hrd⟩, hp⟩, hone⟩ := hf
    exact ⟨_, tmplKey_sat R k n hb hrd hp (fun b hb' f hf => hone b hb' f hf) hk r hr⟩
  · exact absurd hk.1 (noKey_unsat pub w)

/-- **A block member's key as a function of a path's code and a count**: `n` lanes of the path
template's key, and every lane's public words satisfy `PathStmt`. -/
def blockCanon (R : SlabKey.Rels) (hR : KeccakRel R) : SlabKey.Canon R (PathCode × Nat) :=
  (pathCanon R hR).lanes laneKey lanePub (laneKey_proves R)

theorem blockCanon_spec (R : SlabKey.Rels) (hR : KeccakRel R) (c : PathCode) (n : Nat)
    (pub : List (BitVec 64)) :
    (blockCanon R hR).spec (c, n) pub ↔ ∀ r, r < n → PathStmt c (lanePub (pathKeyOf c) r pub) := by
  simp [blockCanon, SlabKey.Canon.lanes, pathCanon]

/-- **What a receiver establishes of a block whose members it knows by their codes.** The claim is
a list of members, each a path's code, a count of lanes and the member's public words. The
receiver computes each member's wiring value at the member's point from the code
(`SlabKey.expand`: the key is `pathKey` of the code in `n` lanes, evaluated by `wiring`), runs the
batch verification with the values, and `PathStmt` then holds of every lane of every member.

Who discharges the hypotheses: `sound` is the batch proof system's soundness with each member's
key entering as one value (the verifier of `dsig_slab::slab_circuit::verify_slab_circuit_batch`);
`hlen`, `hval` and `hcheck` are the receiver's computation and check; `hR` the node's prover for
`keccak-f1600`. -/
theorem path_block {R : SlabKey.Rels} (hR : KeccakRel R) {Proof Pt Val : Type} {Bad : Prop}
    {wiring : SlabKey.Key → Pt → Val} {points : List (List (BitVec 64)) → Proof → List Pt}
    {check : List (List (BitVec 64)) → Proof → List Val → Prop}
    (sound : ∀ (items : List (SlabKey.Key × List (BitVec 64))) π,
      check (items.map (·.2)) π
        (List.zipWith (fun it x => wiring it.1 x) items (points (items.map (·.2)) π)) →
      Bad ∨ ∀ it ∈ items, it.1.proves R it.2)
    {cls : List ((PathCode × Nat) × List (BitVec 64))} {π : Proof} {vs : List Val}
    (hlen : (points (cls.map (·.2)) π).length = cls.length)
    (hval : List.zipWith (fun cl x => SlabKey.expand (blockCanon R hR) wiring cl.1 x) cls
      (points (cls.map (·.2)) π) = vs.map some)
    (hcheck : check (cls.map (·.2)) π vs) :
    Bad ∨ ∀ cl ∈ cls, ∀ r, r < cl.1.2 → PathStmt cl.1.1 (lanePub (pathKeyOf cl.1.1) r cl.2) := by
  refine (SlabKey.planned_block sound (SlabKey.expand_spec (blockCanon R hR) wiring) hlen hval
    hcheck).imp (fun b => b) fun h cl hcl => ?_
  exact (blockCanon_spec R hR cl.1.1 cl.1.2 cl.2).1 (h cl hcl)

#assert_std_axioms laneKey_proves
#assert_std_axioms path_block

end Dreggference.Evm.BlockKeys
