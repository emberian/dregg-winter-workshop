-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotChain
import PanZk.Zkvm.CycleVerified
import PanZk.Zkvm.CyclePool
import PanZk.Zkvm.CycleDegree

/-!
# A slot's verified leaf: what the recording of the flat verifier must supply

A slot leaf is a cycle Base key whose table carries the recorded verifier of one flat bank-step
proof under a fixed key `K`, and which states the fold's chain of one bank between the two hashes
of that proof's public words (`SlotChain.SlotStart`). `PanZk.Zkvm.CycleVerified.base_verified`
proves the `base` field of `CycleSound.Residual` for any rows and any start predicate the rows
give. This module states, in two structures, what remains for the slot leaf, and proves that it
suffices.

* `FlatSystem R`: the proof system's one assumption, named once: a proof the model verifier accepts
  on public words, with a key's wiring value at the proof's point, means a satisfying trace of the
  key exists, or the failure event `Bad` holds (knowledge soundness of the BinPcs opening and
  Fiat–Shamir for the transcript). It is the hypothesis `sound` that `SlabKey.committed_child`,
  `planned_child` and `BankKey.planned_bank` each take.
* `SlotRecording`: what the leaf key's rows must supply, each field with who owes it.
* `slot_base`: from a recording, the registration's map of `K`'s weight, the proof system's
  assumption outside its failure event, and the bank key's front-end theorem, `Residual.base`
  holds with the start predicate `SlotStart bc`: a leaf whose carried claim holds states a slot
  start.
* `slotExp`, `slot_residual`: the slot registration's experiment (verified slot leaves as Base
  shells, no Step shells, the bank fold's Join program under both Join keys) and all six fields of
  its `Residual`: `base` is `slot_base`, `step` holds because the Step digest names no key and
  the experiment has no Step shells (the step relation is empty, as `SlotChain.slots_reached`
  takes it), `join` and `shared` are `CycleJoin.join_field` and `shared_field` with the deferred
  maps' selector in front of the tree's two, `resolve` and `resolve2` are `CyclePool`'s.
  `SolanaLift.Consensus.ChainReceipt.slot_chain_is_execution` carries it to Svm's execution.
* `slot_failures`: the failure count of that registration's line folds at line degree 82, from
  each listed map's degree; the bank key's weight map enters with its own bound.

The bank key is a fixed key `K`, the same for every slot: the leaf does not evaluate `K`'s
weight (50.43 M of the flat verifier's 50.6 M products at slot 482,658,308), it carries the claim
that the value its rows used is `K`'s weight map at the proof's point, and that map is one map of
the registration's blend (`SlotRecording.flat`), which the final receiver evaluates once per
receipt. Claims on one map fold by lines, so `K` must be the same for every slot: the
slot-independent bank circuit that `bankstep` is building is a `BankCircuit` whose public words
also hold the shape's digest. The leaf key's layout is `Rows` and `pubOf`: with the weight carried
and the claims batched, the verifier of slot 482,658,308's bank step at the chain rows is 50.0 K
extension-field products and 8,149 Keccak-p12 permutations.
-/

namespace Solana.SlotLeaf

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase PanZk.Zkvm.CycleVerified
open PanZk.Zkvm.CycleKeyList (Selects)
open Dsig.Sheetpan (Seg)
open Dsig.Compiler
open SlotChain (BankCircuit OneBank SlotStart)

set_option autoImplicit false

/-- **The proof system's one assumption.** `check pub π v` is the model verifier's acceptance of
proof `π` on public words `pub` when it takes `v` as the key's weight at the proof's point
(`point pub π`, a point of the registration's coordinates). The verifier does not evaluate the
weight itself: a verified leaf carries the claim that `v` is the key's weight there. An accepted
proof with the key `k`'s true weight (`wiring k`) means `k.proves R pub` (a satisfying trace), or
the failure event `Bad`. Who discharges `sound`: nobody in Lean; it is knowledge soundness of the
BinPcs opening with Fiat–Shamir, the assumption every slab theorem leaves outside (the `sound`
of `SlabKey.committed_child` and `planned_child`), stated here once. -/
structure FlatSystem (R : SlabKey.Rels) where
  Proof : Type
  Bad : Prop
  wiring : SlabKey.Key → (PanZk.Zkvm.CycleBase.ι → E) → E
  point : List PanZk.Solana.Fold.Word → Proof → (PanZk.Zkvm.CycleBase.ι → E)
  check : List PanZk.Solana.Fold.Word → Proof → E → Prop
  sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub

/-- **What the slot leaf key's rows must supply**, for the Base key `b`, the registration's key
list `k`, the proof system `P`, the bank key `K` and the bank circuit `bc` it proves. The leaf's
carry is the claim the carry piece (`Dsig.Sheetpan.Carry.template` at `carryPs`) writes into the
statement's carry words (the key registers `Leaf.template` at line width 0): by
`CycleVerified.carry_claim` it is `carriedOf` of the receivers' segment.

* `Rows`, `pubOf`: the rows the leaf key adds beside `b`'s two pieces, and where on the table the
  flat proof's public words are. The layout is the leaf key's own.
* `flat`: the index in `k` of `K`'s weight map, the map the leaf's carry is a claim on.
* `carryPs`, `carryAt`, `mix`, `selects`: the carry piece's parameters, its statement position the
  leaf's carry position, the mix's source the constant zero, and the selector coordinates' sources
  constants holding `flat`'s bits (`selects_slot` for the slot registration's three selectors).
  The registration's definition of the piece's parameter table.
* `accepts`: on a table where `b`'s pieces and `Rows` hold, the carry piece holds over segments
  `segC` (the leaf key installs it, `segC 0` the receivers' segment), and some proof is accepted by
  the model verifier on `pubOf x` with the carried value as `K`'s weight, its point the carried
  point (the point's coordinates are the receivers' challenge slots the piece copies). It is the
  composition of the recorded receivers in sequence on one transcript, each owed by:
  - the wiring, word-rows and claim-batch receivers: `lv-record`
    (`Dsig.Verifier.LeafSound.wordKey_leaf` for the word-rows-only key; the claim batch's points
    laid on the wiring's and word rows' claim points is still open there);
  - the ArxCo receiver (BLAKE3 and SHA-256 compressions): `lv-arx` (its positions phase);
  - the BinPcs opening of the reduced claim the claim batch leaves: `lv-openc`;
  - the transcript: the leaf's Keccak rows make `LeafLay.TranscriptHolds` of each part
    (`chain_implies_transcript`): no owner;
  - the statement: the transcript absorbs `pubOf x` and `K`'s digest (the header and layout
    binding, Rust today): no owner;
  - the model verifier `check` and its `point` as Lean definitions whose acceptance is that
    sequence and whose point is the challenge slots the carry piece reads: no owner (`sf-bundle`'s
    slot receiver is the nearest).
* `start`: the stated start is the chain of one bank between `pubOf x`'s two hashes: the leaf's
  copy rows from the public words to the state words (`slotfold`, `sf-leaf`).
* `front`: `K`'s front-end theorem, a trace of `K` is a trace of the bank circuit `bc`: the bank
  circuit's emitter (`bankstep` for the slot-independent key). -/
structure SlotRecording (perm : List UInt64 → List UInt64) (b : BaseKey)
    (k : KeyList PanZk.Zkvm.CycleBase.ι) {R : SlabKey.Rels} (P : FlatSystem R) (K : SlabKey.Key)
    (bc : BankCircuit) where
  Rows : (Nat → Seg) → (Nat → UInt64) → Prop
  pubOf : (Nat → UInt64) → List PanZk.Solana.Fold.Word
  flat : Nat
  carryPs : List Nat
  carryAt : carryPs.getD 1 0 = PanZk.Zkvm.CycleBase.carryAt b.leaf
  mix : srcOf carryPs 222 = 0
  selects : ∀ w, Selects k.sel (carriedOf w carryPs).x flat
  accepts : ∀ seg segL x, b.Holds perm seg segL x → Rows seg x →
    ∃ (segC : Nat → Seg) (π : P.Proof), (Dsig.Sheetpan.Carry.template.piece carryPs).WordsHold ops segC ∧
      (Dsig.Sheetpan.Carry.template.piece carryPs).Published segC x ∧
      P.check (pubOf x) π (carriedOf (segC 0) carryPs).val ∧
      (carriedOf (segC 0) carryPs).x = P.point (pubOf x) π
  start : ∀ seg segL x, b.Holds perm seg segL x → Rows seg x →
    OneBank (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state
      (bc.parent (pubOf x)) (bc.child (pubOf x))
  front : SlabKey.Refines (K.proves R) bc.Proved

/-- **The selector bits of a deferred map, as carry constants.** For the slot registration's
three selectors `[z, hi, lo]` and a deferred map at index `f + 4` (`f < 4`): a carry piece whose
source for `z` is the constant one and whose sources for `hi` and `lo` are the two bits of `f`
(constants, `0` or `1`) carries a point that selects index `f + 4`, whatever the receivers'
segment holds. It discharges `SlotRecording.selects` from the piece's parameter table. -/
theorem selects_slot (z hi lo : PanZk.Zkvm.CycleBase.ι) (ps : List Nat) (f : Nat) (hf : f < 4)
    (hz : srcOf ps z.val = 1) (hh : srcOf ps hi.val = f / 2) (hl : srcOf ps lo.val = f % 2) (w : Seg) :
    Selects [z, hi, lo] (carriedOf w ps).x (f + 4) := by
  have v : ∀ s, s < 2 → srcVal w s = if s = 1 then 1 else 0 := fun s hs => by
    simp only [srcVal]; rw [ite_eq_right (by omega)]
  refine .inr ⟨?_, f, rfl, PanZk.Zkvm.CycleKeyList.selects_two _ lo hi f hf ?_ ?_⟩
  · show srcVal w (srcOf ps z.val) = 1
    rw [hz]; simp [srcVal]
  · show srcVal w (srcOf ps lo.val) = _
    rw [hl, v _ (Nat.mod_lt _ (by decide))]
  · show srcVal w (srcOf ps hi.val) = _
    rw [hh, v _ (by omega)]

/-- **The slot leaf's `base` field.** For a slot leaf key with a recording, outside the proof
system's failure event, every accepted Base shell states a start `s` with state `s`, leaf digest
and size zero, and when its carried claim holds of the blended maps (as the extraction makes it
hold at every leaf of an accepted tree), `s` is a start of `SlotStart bc`. The conclusion is the
type of `Residual.base`. Who discharges the hypotheses: `rec` as `SlotRecording` names; `hmap`
is the registration's definition of its key list (the map at `rec.flat` is `K`'s weight, so the
final receiver evaluates `P.wiring K` once per receipt); `good` is the proof system's assumption
(`FlatSystem.sound` holds without `Bad`); `hs` as in `base_field`. -/
theorem slot_base (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A PanZk.Zkvm.CycleBase.ι)
    (k : KeyList PanZk.Zkvm.CycleBase.ι) {deg : Nat} (p : Play PanZk.Zkvm.CycleBase.ι deg) (b : BaseKey)
    {R : SlabKey.Rels} {P : FlatSystem R} {K : SlabKey.Key} {bc : BankCircuit}
    (rec : SlotRecording perm b k P K bc) (hmap : (k.maps rec.flat).weight = P.wiring K)
    (good : ¬ P.Bad) (hs : 0 < b.p.stateOut.length) :
    ∀ tape a f n y, (registered e (k.digest .base) (SlotStart bc) (verifiedShell perm b rec.Rows)).shell tape
        (k.digest .base) a f n y →
      ∃ s, f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧
        (y.Holds k.blended → ¬Leak (budget deg) p k.blended tape →
          (registered e (k.digest .base) (SlotStart bc) (verifiedShell perm b rec.Rows)).start a s) :=
  base_verified perm e k p b rec.Rows (SlotStart bc) (fun seg segL x hold rows hy => by
    obtain ⟨segC, π, hW, hX, acc, hx⟩ := rec.accepts seg segL x hold rows
    rw [carry_claim rec.carryPs segC x _ rec.carryAt hW hX] at hy
    have hmix : (carriedOf (segC 0) rec.carryPs).mix = 0 := by
      show srcVal _ (srcOf rec.carryPs 222) = 0
      rw [rec.mix]; simp [srcVal]
    have hv : (carriedOf (segC 0) rec.carryPs).val = P.wiring K (P.point (rec.pubOf x) π) := by
      have h := (k.at_index _ rec.flat (rec.selects (segC 0))).mp hy
      unfold Claim.Holds at h
      rw [h, hmix, hmap, hx]
      grind
    rw [hv] at acc
    rcases P.sound K _ π acc with bad | proves
    · exact absurd bad good
    · exact ⟨rec.pubOf x, rec.front _ proves, rec.start seg segL x hold rows⟩) hs

/-! ## The slot registration -/

section Registration

open PanZk.Zkvm.CycleResolve (Extraction)
open PanZk.Zkvm.CyclePool (Pool Closes)
open PanZk.Zkvm.CycleUnified (Registered)
open PanZk.Zkvm.CycleJoin (Tree Distinct JoinKey treeExp)
open PanZk.Zkvm.CycleStep (treeSel)
open PanZk.Solana.FoldJoin (joinCircuit joinPorts)

/-- No shells: the Step shells of a registration whose Step digest names no key. -/
def noShell {A : Type} : List E → A → Frame → Counter → Carry PanZk.Zkvm.CycleBase.ι → Prop :=
  fun _ _ _ _ _ => False

/-- **The experiment of a slot registration.** `CycleJoin.treeExp` with the verified slot leaf's
tables (`verifiedShell perm b Rows`, admitting `SlotStart bc`) as Base shells, no Step shells, the
Join keys of `t` as Join and shared-opening Join shells, and the cycle child verifier of `P`
(`CyclePool.Pool.parts`) as its child equations and records. -/
abbrev slotExp (perm : List UInt64 → List UInt64) {A H O Pf : Type} (e : Experiment A PanZk.Zkvm.CycleBase.ι)
    (P : Pool A PanZk.Zkvm.CycleBase.ι H O Pf) (k : KeyList PanZk.Zkvm.CycleBase.ι) {deg : Nat}
    (play : Play PanZk.Zkvm.CycleBase.ι deg) (b : BaseKey) (Rows : (Nat → Seg) → (Nat → UInt64) → Prop)
    (bc : BankCircuit) (t : Tree) : Experiment A PanZk.Zkvm.CycleBase.ι :=
  treeExp perm (e.verifying P.parts.verifier) k play (SlotStart bc) (verifiedShell perm b Rows) noShell t
    P.parts.records

/-- A Join key registering the bank fold's Join program under its ports with no hash ports
registers the fold's Join relation. -/
theorem join_eq (perm : List UInt64 → List UInt64) (j : JoinKey) (hc : j.c = joinCircuit)
    (hp : j.p = joinPorts) (hh : j.hs = []) : j.J perm = JoinRelation joinCircuit joinPorts := by
  funext l r x t
  simp only [JoinKey.J, hc, hp, hh]
  exact propext (PanZk.Zkvm.CycleLanes.Hashed.relation_nil _ _ _ _ _ _)

/-- **The slot registration's `Residual`, all six fields.** For the experiment `slotExp` of a
registration whose key list has the deferred maps' selector `z` in front of the tree's two
(`hsel`), whose Base key is the verified slot leaf of the recording `rec`, whose Step digest names
no key, and whose two Join keys register the bank fold's Join program: `base` is `slot_base`,
`step` holds vacuously (no Step shells; the step relation is empty), `join` and `shared` are
`CycleJoin.join_field` and `shared_field`, `resolve` is `CycleResolve.resolve_field` through
`CycleUnified.split`, and `resolve2` is `CyclePool.resolve2_field` through `pool_extraction`
(`CyclePool.tree_residual`).

Who discharges each hypothesis:
* `rec`: as `SlotRecording` names (the recordings' lanes; the carry piece); `hmap`: the
  registration's definition of its key list (the map at `rec.flat` is `K`'s weight); `good`: the
  proof system's assumption (`FlatSystem.sound` outside `Bad`); `hs`: `work::base`.
* `hjc`, `hjp`, `hjh`, `hk2`, `hk4`, `h2`, `h4`, `hd`, `hsel`, `hnostep`: the registration's
  definition (the Join keys' program, ports, copies and arities; the four digests distinct, the
  Step digest one no key has; the selectors).
* `hp2`, `hp4`: `cycle.rs` `Form` places `z` in `[nq, taps)` of each Join key's geometry, where
  `Line.Bind` makes every fresh point zero (`CycleStep.zero_of_bind`).
* `hg`, `hgj`: `cycle.rs` `Form` and `prepare` (the Join key's geometry is the registration's).
* `hreg`: how the registration is built (`CycleUnified.Registered`: the maps at the Base and Join
  kinds are their child keys' static values); `hp`: the experiment records `P.pooled`.
* `ext`: knowledge soundness of the Slab proof under each child key and Fiat–Shamir
  (`CycleResolve.Extraction`), at the kinds whose digest names a key; at the Step kind it holds
  because no child is accepted under a digest that names no key.
* `closes`: the pool opening's part of the forest opening's knowledge soundness (`CyclePool.Closes`). -/
theorem slot_residual (perm : List UInt64 → List UInt64) {A H O Pf : Type} (e : Experiment A PanZk.Zkvm.CycleBase.ι)
    (P : Pool A PanZk.Zkvm.CycleBase.ι H O Pf) (k : KeyList PanZk.Zkvm.CycleBase.ι) {deg : Nat}
    (play : Play PanZk.Zkvm.CycleBase.ι deg) (b : BaseKey)
    {R : SlabKey.Rels} {FS : FlatSystem R} {K : SlabKey.Key} {bc : BankCircuit}
    (rec : SlotRecording perm b k FS K bc) (hmap : (k.maps rec.flat).weight = FS.wiring K)
    (good : ¬ FS.Bad) (hs : 0 < b.p.stateOut.length)
    (t : Tree) (hjc : t.j2.c = joinCircuit) (hjp : t.j2.p = joinPorts) (hjh : t.j2.hs = [])
    (hd : Distinct k) (z : PanZk.Zkvm.CycleBase.ι) (hsel : k.sel = [z] ++ treeSel)
    (hp2 : t.j2.geo.Below [z]) (hp4 : t.j4.geo.Below [z])
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan) (hg : P.g.Fits) (hgj : t.j2.geo = P.g)
    (hreg : Registered k P.parts) (hp : e.pooled = P.pooled) (hnostep : P.key (k.digest .step) = none)
    (ext : ∀ κ, κ ≠ .step → k.Has κ → ∀ tape a g n y π, P.parts.verifier.recorded tape (k.digest κ) a g n y π →
      P.parts.verifier.accepts (k.digest κ) π →
      e.openBad ∨ (slotExp perm e P k play b rec.Rows bc t).shell tape (k.digest κ) a g n y)
    (closes : Closes P)
    (hPoolBad : ∀ pf ms, P.pool pf ms → P.poolBad pf ms → e.openBad) :
    Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) (leafDigest perm) (stepDigest perm)
      (joinDigest perm) k play (slotExp perm e P k play b rec.Rows bc t) := by
  have res := PanZk.Zkvm.CyclePool.tree_residual (Rel := fun _ _ _ => False) perm e P k play (SlotStart bc)
    (verifiedShell perm b rec.Rows) noShell t hd (slot_base perm _ k play b rec hmap good hs)
    (fun _ _ _ _ _ _ h => by
      rcases h with ⟨-, h⟩ | ⟨hne, -⟩
      · exact h.elim
      · exact absurd rfl hne)
    [z] hsel hp2 hp4 (by rw [hjc]; rfl) (by rw [hjp]; simp [joinPorts, PanZk.Solana.Fold.stateWords_eq])
    (by rw [hjp]; simp [joinPorts]) (by rw [hjh]; simp) hk2 hk4 h2 h4 hg hgj hreg hp
    (fun κ has tape a g n y π hr acc => by
      by_cases hκ : κ = .step
      · subst hκ
        obtain ⟨sh, key, o, hk, -⟩ := acc
        have hn : P.parts.key (k.digest .step) = none := hnostep
        rw [hn] at hk
        cases hk
      · exact ext κ hκ has tape a g n y π hr acc)
    closes hPoolBad
  rwa [join_eq perm t.j2 hjc hjp hjh] at res

end Registration

set_option exponentiation.threshold 321 in
/-- **The failure count of the slot registration's line folds.** For a key list of three
selectors (the deferred maps' and the tree's two) checked by a play of quotient degree 80 (line
degree 82), the tapes of `rounds` coins on which some fold fails are at most `82 * rounds` in
`|S|^(rounds + 1)`, `S` the 2^320 elements of the challenge field: `CycleDegree.full_field_of_maps`.
Who discharges the degree premises:
* `hW`: the bank key's weight map `W` (the map the leaf carries a claim on, `hmap`: for the slot
  registration `FlatSystem.wiring K`) has degree at most 79 along every line of the
  registration's coordinates. This is a theorem owed by the slot-independent bank key's
  closed-form wiring evaluator (`bankstep`), in the form `KeyWeightDegree.key_degree` gives a
  registered key's maps.
* `hothers`: every other listed map's weight has degree at most 79: the Base and Join keys' maps
  by `CycleDegree.key_le` of `KeyDegree` (`Evaluated.degree`, for keys inside the envelope); the
  Step index and the unused deferred indices hold maps the registration defines (zero:
  `LineFold.const`).
* `hc`: every listed map's correction has degree at most 78, the same way; the flat map's
  correction is zero by the registration's definition. -/
theorem slot_failures (A : Type) (Rel : List PanZk.Solana.Fold.Word → List PanZk.Solana.Fold.Word →
      List PanZk.Solana.Fold.Word → Prop)
    (J : List PanZk.Solana.Fold.Word → List PanZk.Solana.Fold.Word → List PanZk.Solana.Fold.Word →
      List PanZk.Solana.Fold.Word → Prop) (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList PanZk.Zkvm.CycleBase.ι) (play : Play PanZk.Zkvm.CycleBase.ι 80) (κ : Kind) (count : Counter)
    (rounds : Nat) (hsel : k.sel.length = 3) (flat : Nat) {W : (PanZk.Zkvm.CycleBase.ι → E) → E}
    (hmap : (k.maps flat).weight = W) (hW : Bounded 79 W)
    (hothers : ∀ i < 8, i ≠ flat → Bounded 79 (k.maps i).weight)
    (hc : ∀ i < 8, Bounded 78 (k.maps i).correction) :
    failures A Rel J L H G k play κ count rounds Dsig.BinField.BinExt320.elems * 2^320 ≤
      82 * rounds * (2^320)^rounds :=
  PanZk.Zkvm.CycleDegree.full_field_of_maps A Rel J L H G k play κ count rounds (by omega)
    (fun i hi => by
      by_cases hf : i = flat
      · subst hf; rw [hmap]; exact hW
      · exact hothers i (by rw [hsel] at hi; exact hi) hf)
    (fun i hi => hc i (by rw [hsel] at hi; exact hi))

#assert_std_axioms selects_slot slot_base join_eq slot_residual slot_failures

end Solana.SlotLeaf
