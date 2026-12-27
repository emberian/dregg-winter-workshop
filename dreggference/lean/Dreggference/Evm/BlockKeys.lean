-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTree
import Dreggference.Evm.SlabSolve
import Dreggference.Evm.TmplBlock
import Dsig.Compiler.SlabKey

/-!
# A block's keys, computed from code: templates run in lanes

A block's execution is proved as members of one batch
(`dsig_slab::slab_circuit::verify_slab_circuit_batch`): each member is one template with a count,
the template written once (`TmplBlock.tmplKey`). A receiver that holds the contracts' code (by
their hashes in the state it follows) is sent no key and keeps no registry: every member names
its template by code, and the receiver computes the key. In the protocol's terms
(`Dsig.Compiler.SlabKey`):

* A template is a whole path (`PathCode`: the code and the path's shape; key `pathKey`) or a
  region of the code (`SegCode`: the code, the region's start pc, extent and shape, nothing else; key
  `Seg.segKey`).
  `pathCanon` and `segCanon` are their rewritings; the specification of each is that the code's
  circuit, with Keccak-f as the permutation, has a witness on the public words, which is what
  `pathKey_sound`, `Seg.segKey_sound` and `Seg.segKey_inst` start from. `tmplCanon` is the two
  side by side (`SlabKey.Canon.sum`).
* `laneKey k n` is `n` lanes of a flat key `k` (its call families one instance each, each made a
  family over the lanes: `TmplBlock.tmplKey`), and `laneKey_proves` says a proof under it proves
  `k` of every lane's public words (`TmplBlock.tmplKey_sat`). `blockCanon` is
  `SlabKey.Canon.lanes` of `tmplCanon`: a member's code is a template's code and a count.
* `block_members` is what the receiver establishes of a block's members when it computes each
  member's wiring value from the member's code (`SlabKey.planned_block`): every lane of every
  member has a witness of its template's circuit.
* `block_trees` reads that as the zkEVM's acceptance: a call tree of frames (`CallTree.KeyTree`)
  each of whose circuits is a lane of a member (`TreeIn`: a path frame's public words, or every
  executed basic block's, found among the members' lanes) is `KeyTree.Accepted`, so
  `CallTree.keyTree_sound`, `CallTreeAcc.keyTree_acc_run` and `TxTreeStmt.treeStmt` apply to it;
  `block_trees_sound` is the first of them composed.

What the receiver computes per block is one key per distinct template, whatever the lane counts
(`Dsig.Verifier.WordRowsBlocks.WordSys.weight_eq_items`: a block of lanes is summed in closed
form). What it checks beside the batch, outside this module: each frame's hand-offs between its
basic blocks (`Seg.Link`: the handed words through the code-determined route map, as copies of
the batch's wiring) and the read/write table over the frame's memory records
(`Seg.chain_mems`).
-/

namespace Dreggference.Evm.BlockKeys
open Jaune
open Dsig.Compiler Dsig.Compiler.SlabCircuit
open Dreggference.Evm.Sym Dreggference.Evm.TmplBlock
set_option autoImplicit false

/-! ## Templates -/

/-- What a path template's key depends on: the fork's extensions, the contract's code and the
path's shape. -/
structure PathCode where
  feats : List Feature
  code : ByteArray
  shape : Shape

/-- What a region's key depends on: the fork's extensions, the contract's code, the region's start pc and
its extent. -/
structure SegCode where
  feats : List Feature
  code : ByteArray
  start : Nat
  /-- How far the template goes from `start` (`Seg.Extent`). -/
  ext : Seg.Extent
  /-- The template's variant for its computed memory bases (`MemShape`). -/
  shape : MemShape := []

/-- The key of a path template. -/
def pathKeyOf (c : PathCode) : SlabKey.Key := SlabKey.Circuit.key (pathKey c.feats c.code c.shape)

/-- The key of a region's template. -/
def segKeyOf (c : SegCode) : SlabKey.Key := SlabKey.Circuit.key (Seg.segKey c.feats c.code c.start c.ext c.shape)

/-- The node gives the name `keccak-f1600` the Keccak-f permutation's relation. -/
def KeccakRel (R : SlabKey.Rels) : Prop :=
  ∀ i o, R Dsig.Compiler.SlabCall.keccakFCo.tag Dsig.Compiler.SlabCall.keccakFCo.params i o ↔
    Dsig.Compiler.SlabCall.keccakFCo.Rel i o

theorem segKey_co {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Seg.Extent} {sp : MemShape} :
    ∀ b ∈ (Seg.segKey feats code start ex sp).calls, b.co = Dsig.Compiler.SlabCall.keccakFCo := by
  intro b hb
  unfold Seg.segKey at hb
  split at hb
  · exact keyOf_co _ b hb
  · cases hb

/-- **A path template's key as a function of its code and shape** (`SlabKey.Canon`): a proof
under it gives a witness of `pathKey` of the code and shape on the public words (the hypothesis
of `pathKey_sound`). Who discharges `hR`: the node, whose prover for the name `keccak-f1600`
enforces the Keccak-f permutation (as for `Weth9Keys.txCanon`). -/
def pathCanon (R : SlabKey.Rels) (hR : KeccakRel R) : SlabKey.Canon R PathCode where
  spec := fun c pub => ∃ w, (pathKey c.feats c.code c.shape).Sat pub w
  key := fun c => some (pathKeyOf c)
  sound := by
    intro c k hk
    cases hk
    exact SlabKey.refines_of_circuit R _
      (fun b hb i o => by rw [pathKey_co b hb]; exact hR i o) _ (fun _ w hw => ⟨w, hw⟩)

/-- **A region's key as a function of its code, start pc and extent** (`SlabKey.Canon`): a proof
under it gives a witness of `Seg.segKey` of the code and start on the public words (the
hypothesis of `Seg.segKey_sound` and `Seg.segKey_inst`, and what `Seg.Accepted` asks of every
stage). Who discharges `hR`: as for `pathCanon`. -/
def segCanon (R : SlabKey.Rels) (hR : KeccakRel R) : SlabKey.Canon R SegCode where
  spec := fun c pub => ∃ w, (Seg.segKey c.feats c.code c.start c.ext c.shape).Sat pub w
  key := fun c => some (segKeyOf c)
  sound := by
    intro c k hk
    cases hk
    exact SlabKey.refines_of_circuit R _
      (fun b hb i o => by rw [segKey_co b hb]; exact hR i o) _ (fun _ w hw => ⟨w, hw⟩)

/-- A template's code: a whole path or a basic block. -/
abbrev Tmpl := PathCode ⊕ SegCode

/-- The two kinds of template side by side. -/
def tmplCanon (R : SlabKey.Rels) (hR : KeccakRel R) : SlabKey.Canon R Tmpl :=
  (pathCanon R hR).sum (segCanon R hR)

/-- The key of a template. -/
def tmplKeyOf : Tmpl → SlabKey.Key
  | .inl c => pathKeyOf c
  | .inr c => segKeyOf c

theorem tmplCanon_key (R : SlabKey.Rels) (hR : KeccakRel R) (t : Tmpl) :
    (tmplCanon R hR).key t = some (tmplKeyOf t) := by
  cases t <;> rfl

/-! ## Lanes -/

/-- A key `tmplKey` repeats as it is: no blocks, no lookups, public words among its words, every
call family one instance on words of the key (`TmplBlock.OneCalls`). -/
def flat (k : SlabKey.Key) : Bool :=
  k.base.blocks.isEmpty && k.base.shoutReads.isEmpty &&
    (k.base.pubIoWords.all fun i => decide (i < k.base.numWords)) &&
    k.calls.all fun b => b.families.all fun f =>
      f.count == 1 && (f.ins ++ f.outs).all fun p => decide (p.1 < k.base.numWords)

/-- Invert all four shape checks before interpreting any lane. -/
theorem flat_sound {k : SlabKey.Key} (hf : flat k = true) :
    k.base.blocks = [] ∧ k.base.shoutReads = [] ∧
    (∀ i ∈ k.base.pubIoWords, i < k.base.numWords) ∧ OneCalls k := by
  simp only [flat, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hf
  obtain ⟨⟨⟨hb, hr⟩, hp⟩, hone⟩ := hf
  exact ⟨hb, hr, hp, fun b hb' f hf => hone b hb' f hf⟩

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
    obtain ⟨hb, hrd, hp, hone⟩ := flat_sound hf
    exact ⟨_, tmplKey_sat R k n hb hrd hp hone hk r hr⟩
  · exact absurd hk.1 (noKey_unsat pub w)

/-- **A block member's key as a function of a template's code and a count**: `n` lanes of the
template's key. -/
def blockCanon (R : SlabKey.Rels) (hR : KeccakRel R) : SlabKey.Canon R (Tmpl × Nat) :=
  (tmplCanon R hR).lanes laneKey lanePub (laneKey_proves R)

/-- A block's members as the receiver is given them: each a template's code, a count of lanes
and the member's public words. -/
abbrev Members := List ((Tmpl × Nat) × List (BitVec 64))

/-- The public words `pub` are a lane of a member with the template `t`. -/
def Lane (cls : Members) (t : Tmpl) (pub : List (BitVec 64)) : Prop :=
  ∃ cl ∈ cls, cl.1.1 = t ∧ ∃ r, r < cl.1.2 ∧ lanePub (tmplKeyOf t) r cl.2 = pub

/-- Every lane of every member has a witness of its template's circuit. -/
def Proved (cls : Members) : Prop :=
  (∀ c pub, Lane cls (.inl c) pub → ∃ w, (pathKey c.feats c.code c.shape).Sat pub w) ∧
  ∀ c pub, Lane cls (.inr c) pub → ∃ w, (Seg.segKey c.feats c.code c.start c.ext c.shape).Sat pub w

/-- **What a receiver establishes of a block whose members it knows by their codes.** The
receiver computes each member's wiring value at the member's point from the code
(`SlabKey.expand`: the key is the template's key of the code, in `n` lanes, evaluated by
`wiring`), runs the batch verification with the values, and every lane of every member then has a
witness of its template's circuit.

Who discharges the hypotheses: `sound` is the batch proof system's soundness with each member's
key entering as one value (the verifier of `dsig_slab::slab_circuit::verify_slab_circuit_batch`);
`hlen`, `hval` and `hcheck` are the receiver's computation and check; `hR` the node's prover for
`keccak-f1600`. -/
theorem block_members {R : SlabKey.Rels} (hR : KeccakRel R) {Proof Pt Val : Type}
    {Bad : List (SlabKey.Key × List (BitVec 64)) → Proof → Prop}
    {wiring : SlabKey.Key → Pt → Val} {points : List (List (BitVec 64)) → Proof → List Pt}
    {check : List (List (BitVec 64)) → Proof → List Val → Prop}
    (sound : ∀ (items : List (SlabKey.Key × List (BitVec 64))) π,
      check (items.map (·.2)) π
        (List.zipWith (fun it x => wiring it.1 x) items (points (items.map (·.2)) π)) →
      Bad items π ∨ ∀ it ∈ items, it.1.proves R it.2)
    {cls : Members} {π : Proof} {vs : List Val}
    (hlen : (points (cls.map (·.2)) π).length = cls.length)
    (hval : List.zipWith (fun cl x => SlabKey.expand (blockCanon R hR) wiring cl.1 x) cls
      (points (cls.map (·.2)) π) = vs.map some)
    (hcheck : check (cls.map (·.2)) π vs) :
    (∃ items, SlabKey.KeysOf (blockCanon R hR) items cls ∧ Bad items π) ∨ Proved cls := by
  refine (SlabKey.planned_block sound (SlabKey.expand_spec (blockCanon R hR) wiring) hlen hval
    hcheck).imp (fun b => b) fun h => ⟨?_, ?_⟩
  · rintro c pub ⟨cl, hcl, ht, r, hr, rfl⟩
    have := h cl hcl (tmplKeyOf cl.1.1) (tmplCanon_key R hR _) r hr
    rw [ht] at this
    exact this
  · rintro c pub ⟨cl, hcl, ht, r, hr, rfl⟩
    have := h cl hcl (tmplKeyOf cl.1.1) (tmplCanon_key R hR _) r hr
    rw [ht] at this
    exact this

/-- Every member's lanes have witnesses outside the exceptional event for the
keys actually computed by the receiver. Backend soundness is still required,
but the exceptional event need only be excluded on this batch and proof. -/
theorem proved_of_verified {R : SlabKey.Rels} (hR : KeccakRel R) {Proof Pt Val : Type}
    {Bad : List (SlabKey.Key × List (BitVec 64)) → Proof → Prop}
    {wiring : SlabKey.Key → Pt → Val} {points : List (List (BitVec 64)) → Proof → List Pt}
    {check : List (List (BitVec 64)) → Proof → List Val → Prop}
    (sound : ∀ (items : List (SlabKey.Key × List (BitVec 64))) π,
      check (items.map (·.2)) π
        (List.zipWith (fun it x => wiring it.1 x) items (points (items.map (·.2)) π)) →
      Bad items π ∨ ∀ it ∈ items, it.1.proves R it.2)
    {cls : Members} {π : Proof} {vs : List Val}
    (hlen : (points (cls.map (·.2)) π).length = cls.length)
    (hval : List.zipWith (fun cl x => SlabKey.expand (blockCanon R hR) wiring cl.1 x) cls
      (points (cls.map (·.2)) π) = vs.map some)
    (hcheck : check (cls.map (·.2)) π vs)
    (good : ¬ ∃ items, SlabKey.KeysOf (blockCanon R hR) items cls ∧ Bad items π) :
    Proved cls :=
  (block_members hR sound hlen hval hcheck).resolve_left good

/-! ## Replay of the witnesses used by the path and segment emitters -/

open Dsig.Emit.MlDsa (laneBit laneBit_ofBits ofBits ofBits_laneBit ofBits_congr)
open SlabKeccak (stateBits)
open PanZk.Keccak.Keccak256Slab (keccakFArray_bridge)

private def packWords (xs : List (BitVec 64)) : Array UInt64 :=
  (xs.map fun x => x.toNat.toUInt64).toArray

private theorem packWords_eq {xs : List (BitVec 64)} (h : xs.length = 25) :
    packWords xs = ofBits (stateBits fun j => xs.getD j 0) := by
  refine (ofBits_laneBit _ (by simp [packWords, h])).symm.trans (ofBits_congr _ _ ?_)
  intro n hn
  have k : n / 64 < xs.length := by omega
  simp [laneBit, packWords, Array.getD, stateBits, List.getD_eq_getElem?_getD, k,
    BitVec.getLsbD]

/-- A table for replay. Only the named, parameterless permutation is available.
Its output is compared with the reference implementation on machine words. -/
def replayRels : SlabKey.Rels := fun tag params i o =>
  tag = "keccak-f1600" ∧ params = [] ∧ i.length = 25 ∧ o.length = 25 ∧
    packWords o = Dsig.Emit.MlDsa.keccakF (packWords i)

theorem replay_keccak : KeccakRel replayRels := by
  intro i o
  constructor
  · rintro ⟨_, _, hi, ho, eq⟩
    rw [packWords_eq hi, packWords_eq ho, keccakFArray_bridge] at eq
    refine ⟨hi, ho, fun k hk => ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hn : 64 * k + j < 1600 := by omega
    have bit := congrArg (fun a => laneBit a (64 * k + j)) eq
    simp only [laneBit_ofBits _ _ hn, stateBits, show (64 * k + j) / 64 = k by omega,
      show (64 * k + j) % 64 = j by omega] at bit
    exact bit
  · rintro ⟨hi, ho, eq⟩
    refine ⟨rfl, rfl, hi, ho, ?_⟩
    rw [packWords_eq hi, packWords_eq ho, keccakFArray_bridge]
    apply ofBits_congr
    intro n hn
    simp only [stateBits, eq (n / 64) (by omega)]

/-- Check the flat rows and public words, then all call instances as in
`TxKeys` and `TxSegs`. Check their arities before running the permutation. -/
def checkCircuit (c : SlabCall.Circuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  SlabSolve.checkB c.base pub w &&
    (c.calls.all fun b => b.families.all fun f => f.ins.length == 25 && f.outs.length == 25) &&
    callsOkB c w

theorem checkCircuit_sat {c : SlabCall.Circuit} {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (co : ∀ b ∈ c.calls, b.co = SlabCall.keccakFCo) (ok : checkCircuit c pub w = true) :
    c.Sat pub w := by
  simp only [checkCircuit, callsOkB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨base, widths⟩, calls⟩ := ok
  refine ⟨SlabSolve.checkB_sat _ _ _ base, fun b hb f hf r hr => ?_⟩
  rw [co b hb]
  apply (replay_keccak _ _).mp
  obtain ⟨hi, ho⟩ := widths b hb f hf
  refine ⟨rfl, rfl, by simp [SlabCall.Family.inWords, hi],
    by simp [SlabCall.Family.outWords, ho], ?_⟩
  simpa only [packWords, List.map_map, Function.comp_def, Array.toArray_toList] using
    congrArg List.toArray (calls b hb f hf r (List.mem_range.mpr hr))

/-- Recompute the template once per member. Witnesses are indexed by member and lane.
This checks supplied witnesses directly, independently of any succinct proof. -/
def tmplCircuit : Tmpl → SlabCall.Circuit
  | .inl c => pathKey c.feats c.code c.shape
  | .inr c => Seg.segKey c.feats c.code c.start c.ext c.shape

abbrev Replay := ((Tmpl × Nat) × List (BitVec 64)) → Nat → Nat → BitVec 64

def checkMembers (cls : Members) (w : Replay) : Bool :=
  cls.all fun cl =>
    let c := tmplCircuit cl.1.1
    let k := SlabKey.Circuit.key c
    cl.2.length == cl.1.2 * c.base.pubIoWords.length &&
    (List.range cl.1.2).all fun r => checkCircuit c (lanePub k r cl.2) (w cl r)

theorem proved_of_checkMembers {cls : Members} {w : Replay} (ok : checkMembers cls w = true) :
    Proved cls := by
  have sat : ∀ t pub, Lane cls t pub → ∃ v, (tmplCircuit t).Sat pub v := by
    rintro t pub ⟨cl, hcl, rfl, r, hr, rfl⟩
    have run := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok cl hcl)).2
    have key : SlabKey.Circuit.key (tmplCircuit cl.1.1) = tmplKeyOf cl.1.1 := by
      cases cl.1.1 <;> rfl
    have co : ∀ b ∈ (tmplCircuit cl.1.1).calls, b.co = SlabCall.keccakFCo := by
      cases cl.1.1
      · exact pathKey_co
      · exact segKey_co
    rw [← key]
    exact ⟨_, checkCircuit_sat co (List.all_eq_true.mp run r (List.mem_range.mpr hr))⟩
  exact ⟨fun c => sat (.inl c), fun c => sat (.inr c)⟩

/-! ## Frames and call trees -/

/-- A frame's circuits are lanes of the block's members: its path's public words, or each
executed basic block's. -/
def FrameIn (cls : Members) (k : KeyFrame) : Prop :=
  match k.key with
  | .path sh pub => Lane cls (.inl ⟨k.feats, k.code, sh⟩) pub
  | .segs stages => ∀ s ∈ stages, Lane cls (.inr ⟨k.feats, k.code, s.start, s.ext, s.shape⟩) s.pubIo

theorem frame_accepted {cls : Members} (hp : Proved cls) {k : KeyFrame} (h : FrameIn cls k) :
    k.Accepted := by
  obtain ⟨feats, code, key, obs, rd, mem, msize, words, mtab, gw, _⟩ := k
  cases key with
  | path sh pub => exact hp.1 ⟨feats, code, sh⟩ pub h
  | segs stages =>
    exact fun s hs => (hp.2 ⟨feats, code, s.start, s.ext, s.shape⟩ s.pubIo (h s hs)).elim fun _ hw => Seg.segPath_of_key hw

mutual
/-- Every frame of a call tree is among the block's members' lanes. -/
def TreeIn (cls : Members) : KeyTree → Prop
  | .node k kids => FrameIn cls k ∧ TreesIn cls kids
def TreesIn (cls : Members) : List KeyTree → Prop
  | [] => True
  | k :: ks => TreeIn cls k ∧ TreesIn cls ks
end

mutual
theorem tree_accepted {cls : Members} (hp : Proved cls) : ∀ T : KeyTree, TreeIn cls T → T.Accepted
  | .node k kids, h => by
    simp only [TreeIn] at h
    simp only [KeyTree.Accepted]
    exact ⟨frame_accepted hp h.1, trees_accepted hp kids h.2⟩
theorem trees_accepted {cls : Members} (hp : Proved cls) :
    ∀ ks : List KeyTree, TreesIn cls ks → KeyTree.AllAccepted ks
  | [], _ => by simp only [KeyTree.AllAccepted]
  | k :: ks, h => by
    simp only [TreesIn] at h
    simp only [KeyTree.AllAccepted]
    exact ⟨tree_accepted hp k h.1, trees_accepted hp ks h.2⟩
end

/-- **A block's batch, verified with keys computed from code, accepts every call tree made of its
lanes.** For the receiver's checks of `block_members`: every call tree each of whose frames is a
lane of a member (a path frame) or whose executed basic blocks are lanes of members is
`KeyTree.Accepted`. Who discharges `TreeIn`: the receiver's own reading of where each frame's
public words sit among the members (member index and lane index per frame or per stage). -/
theorem block_trees {R : SlabKey.Rels} (hR : KeccakRel R) {Proof Pt Val : Type}
    {Bad : List (SlabKey.Key × List (BitVec 64)) → Proof → Prop}
    {wiring : SlabKey.Key → Pt → Val} {points : List (List (BitVec 64)) → Proof → List Pt}
    {check : List (List (BitVec 64)) → Proof → List Val → Prop}
    (sound : ∀ (items : List (SlabKey.Key × List (BitVec 64))) π,
      check (items.map (·.2)) π
        (List.zipWith (fun it x => wiring it.1 x) items (points (items.map (·.2)) π)) →
      Bad items π ∨ ∀ it ∈ items, it.1.proves R it.2)
    {cls : Members} {π : Proof} {vs : List Val}
    (hlen : (points (cls.map (·.2)) π).length = cls.length)
    (hval : List.zipWith (fun cl x => SlabKey.expand (blockCanon R hR) wiring cl.1 x) cls
      (points (cls.map (·.2)) π) = vs.map some)
    (hcheck : check (cls.map (·.2)) π vs) :
    (∃ items, SlabKey.KeysOf (blockCanon R hR) items cls ∧ Bad items π) ∨ ∀ T : KeyTree, TreeIn cls T → T.Accepted := by
  by_cases bad : ∃ items, SlabKey.KeysOf (blockCanon R hR) items cls ∧ Bad items π
  · exact .inl bad
  · exact .inr fun T hT => tree_accepted (proved_of_verified hR sound hlen hval hcheck bad) T hT

/-- **And every such call tree's statements are sound for Jaune's run** (`CallTree.Sound`: each
frame's statement, where it applies, agrees with `Frame.run`). -/
theorem block_trees_sound {R : SlabKey.Rels} (hR : KeccakRel R) {Proof Pt Val : Type}
    {Bad : List (SlabKey.Key × List (BitVec 64)) → Proof → Prop}
    {wiring : SlabKey.Key → Pt → Val} {points : List (List (BitVec 64)) → Proof → List Pt}
    {check : List (List (BitVec 64)) → Proof → List Val → Prop}
    (sound : ∀ (items : List (SlabKey.Key × List (BitVec 64))) π,
      check (items.map (·.2)) π
        (List.zipWith (fun it x => wiring it.1 x) items (points (items.map (·.2)) π)) →
      Bad items π ∨ ∀ it ∈ items, it.1.proves R it.2)
    {cls : Members} {π : Proof} {vs : List Val}
    (hlen : (points (cls.map (·.2)) π).length = cls.length)
    (hval : List.zipWith (fun cl x => SlabKey.expand (blockCanon R hR) wiring cl.1 x) cls
      (points (cls.map (·.2)) π) = vs.map some)
    (hcheck : check (cls.map (·.2)) π vs) :
    (∃ items, SlabKey.KeysOf (blockCanon R hR) items cls ∧ Bad items π) ∨ ∀ T : KeyTree, TreeIn cls T → T.toCall.Sound :=
  (block_trees hR sound hlen hval hcheck).imp (fun b => b) fun h T hT => KeyTree.sound T (h T hT)

/-- From checked emitter witnesses to the Jaune run of every covered tree. -/
theorem replay_trees_sound {cls : Members} {w : Replay} (ok : checkMembers cls w = true)
    (T : KeyTree) (covered : TreeIn cls T) : T.toCall.Sound :=
  KeyTree.sound T (tree_accepted (proved_of_checkMembers ok) T covered)

/-- The STOP path needs no public words. A second lane is checked too.
Appending even one public word to that member is refused. -/
theorem replay_stop :
    let t : Tmpl := .inl ⟨[], ⟨#[0]⟩, ⟨1, [], [], []⟩⟩
    let w : Replay := fun _ _ _ => 0
    checkMembers [((t, 2), [])] w = true ∧
    checkMembers [((t, 2), [1])] w = false := by decide +kernel

#assert_std_axioms replay_stop replay_keccak checkCircuit_sat proved_of_checkMembers replay_trees_sound
#assert_std_axioms laneKey_proves
#assert_std_axioms block_members proved_of_verified
#assert_std_axioms block_trees
#assert_std_axioms block_trees_sound

end Dreggference.Evm.BlockKeys
