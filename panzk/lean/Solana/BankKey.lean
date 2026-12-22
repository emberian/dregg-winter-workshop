-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.FoldChain
import Dsig.Compiler.SlabKey
import Dsig.Compiler.SlabCallArx
import Solana.OpenStep
import PanZk.Solana.BankOpenKey

/-!
# A Solana bank under the key of its own block: two keys, and what each proves beside the fold

A bank transition is proved three ways in this repository.

* **The fold** (`PanZk.Solana.Fold`, `FoldChain.fold_sound`). One Step program and one Join
  program, both independent of any bank's shape, applied in a tree by the recursive cycle. Every
  node is checked under a key registered in advance. A reached chain state of `k` banks from `h0`
  to `h` means `FoldChain.BankInv h0 h k`, or a SHA-256 collision is exhibited.
* **The whole-image circuit** (`PanZk.Solana.BankStep.stepCircuit s`). One circuit for the whole
  bank, whose rows depend on the bank's change table: the number of changes and the byte length of
  each image (`Shape`). It hashes every changed image whole. `Step.stepCircuit_step`: every
  satisfying trace is a `Chain.Step`; `BankStep.stepCircuit_opens`: its parent vector opens from
  its parent bank hash.
* **The tree-opened circuit** (`PanZk.Solana.BankOpen.stepCircuit s`). The same public words and
  the same parent opening, but each changed image is hashed by a BLAKE3 tree opening: the changed
  chunks, the parents above them and the root, the rest given by chaining values (975
  compressions on the captured bank against 6,109). Its shape (`OpenShape`) also names the chunks
  each change opens. `OpenStep.stepCircuit_step`: every satisfying trace is a `Root.Step`, a step
  over root records (an account's address, its image's length and BLAKE3 root output, each bound
  by an opening), not over images.

Each circuit's key is a function of the block, so it cannot be registered before the block
exists. This module says what a node may conclude from a proof under either, in the terms of
`Dsig.Compiler.SlabKey`.

## The two keys as functions of the block

`bankCanon` is a `SlabKey.Canon` whose code is the `Shape`: `bankKey s` is the key of the circuit
`solana-consensus-emit` writes (`stepCircuit s`, a `SlabCall.Circuit`), for a shape that checks
(`shapeOk`: every change has a side, lengths within Agave's bounds, at most 65,536 changes), and
`Bank s.length` is its statement: a predicate on the 26 public words alone. `parentHash`,
`childHash`, `signatures` and `lastHash` read the two bank hashes and the block's header out of
the public words, and `Bank n p` says there are a parent vector that opens from the parent hash,
a child vector, and a change table of `n` changes that make a `Chain.Step` between the two
bank states under that header. Nothing in the statement names a witness word or a row.

`openCanon` is the same for the tree-opened circuit: `openKey s` for an `OpenShape` that checks on
its own (`openShapeOk 0`: every change has a side, lengths within Agave's bounds, the differing word of
a pair within the circuit's 24, the order lists every change once, no record of another step is read:
`PanZk.Solana.BankOpenKey`), and its statement `RootBank`: a parent vector that opens from the
parent hash, a child vector and a table of root records that make a `Root.Step` under the same
header. `RootBank` carries no change count: its table removes and adds records, a change with two
sides is a record on each, and the count is not a function of the table. The two circuits have
one list of public words (`bankPub`), read by the same lemmas (`inner_eq`, `childHash_eq`).

## The whole-image key beside the fold

* `bank_iff_fold`: for one bank the two statements are the same statement. `Bank n p` gives
  `BankInv (parentHash p) (childHash p) 1` (`bank_fold`), and `BankInv h0 h 1` gives public words
  `p` with `Bank n p`, `parentHash p = h0` and `childHash p = h` (`fold_bank`, by `words_reads`:
  the reading of public words is onto).
* `banks_fold`: a sequence of whole-image claims whose bank hashes meet (`Seams`: each child hash
  is the next parent hash, 32 bytes compared per seam) is `BankInv h0 h k` for the whole sequence,
  or a SHA-256 collision. The next parent's vector is the previous child's because both open from
  one hash (`Chain.open_binds`).
* `accepted_bank`: the same from a registry over shapes, an accepted claim and the proof
  system's statement for the claim's proof.
* `planned_bank`, `planned_banks`: the same with no registry and no key digest. A claim names its
  shape (24 bytes per account change) and its public words; the receiver computes the one value
  of the key its verification reads from the shape (`SlabKey.planned_child`). `planned_banks` is
  the receiver of a whole chain, every bank under its own block's key. A bank's key varies in
  structure with the block, so a commitment to it is not something a verifier can evaluate
  against; what varies is the shape, and the shape is the claim.

What is proved here for the whole-image key is refinement of the *statement* in both directions,
and of the *key* in one: a proof under `bankKey s` establishes the fold's statement. The other
direction of the key, that every bank the fold accepts has a satisfying trace of `stepCircuit` at
the shape of its table, is `Solana.BankComplete.stepCircuit_complete`, with `fold_iff_key` the two
directions together; it assumes `TermComplete.TreeFill` (every image's BLAKE3 compressions can be
filled in), which `ArxFill.treeFill_of_order` reduces to the run order of `termInsts`.

## The tree-opened key beside the whole-image statement

The relation is one-directional.

* `bank_root`: `Bank n p` gives `RootBank p`, or a BLAKE3 compression collision
  (`Root.step_of_step`: the root records of a step's images make a root-record step). With
  `fold_bank`, the fold's statement of one bank gives `RootBank` of public words holding its two
  hashes (`fold_root`).
* The converse needs the images. `RootBank` speaks of root records whose openings hold the opened
  chunks and chaining values for the rest, and nothing in it supplies bytes whose BLAKE3 subtrees
  are those chaining values. `bank_of_root` is the converse given them: a root-record step whose
  table is the root records of a table of images of `Chain`'s shape is a `Chain.Step`, so whoever
  holds the images behind a proved `RootBank` has `Bank`.
* `root_chain`: claims with `RootBank` whose hashes meet (`Seams`) are a `Root.Chain` of as many
  banks from a state that opens from the first parent hash, or a SHA-256 collision.
  `open_banks_bind` is what a receiver of such a chain learns beside a chain over images from the
  same checkpoint, of as many banks, ending at the same bank hash: every bank of the proved chain
  removes and adds exactly the root records of that chain's images, with the same signature count
  and last blockhash, or a SHA-256 collision, a lattice relation between root records or a BLAKE3
  compression collision is exhibited. It does not learn that images exist; it learns that if a
  history over images reaches that bank hash, the proved records are that history's.
* `planned_open`: as `planned_bank`, from the claimed `OpenShape`.
* `readings_chain`: steps of a span that read old sides from the records earlier steps of it added
  (`Seamed`: each read record is, word for word, the one its shape names) are such a chain too. A
  step's statement alone is not `RootBank` then; the span's is.
-/

namespace Solana.BankKey

open Dsig Dsig.Compiler Dsig.Compiler.SlabCall Dsig.Compiler.SlabArx
open PanZk.Solana.BankStep
open PanZk.Solana.BankSlab (Raw serialize bankHash rawOf innerOf digestOf innerMsg digestBase outerOut)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u)
open PanZk.Passkey.Sha256Words (stream stream_add stream_congr length_stream)
open Chain (State Block Chain Step Collision)
open FoldChain (Opened BankInv)
open PanZk.Solana.BankOpen (openShapeOk openShapeOk_ok openShapeOk_alone)

set_option autoImplicit false

abbrev Bytes := List UInt8
abbrev Word := BitVec 64

/-! ## The public words -/

/-- Public word `i`. -/
def pw (p : List Word) (i : Nat) : Word := p.getD i 0

/-- The 72-byte inner message: parent bank hash, signature count, last blockhash. -/
def inner (p : List Word) : Bytes := stream (fun j => u (pw p j)) 18

def parentHash (p : List Word) : Bytes := (inner p).take 32

def signatures (p : List Word) : UInt64 := UInt64.ofNat (lamportsOf ((inner p).drop 32))

def lastHash (p : List Word) : Bytes := (inner p).drop 40

/-- The child's bank hash: words 18 to 25. -/
def childHash (p : List Word) : Bytes :=
  digestBytes (Vector.ofFn fun i : Fin 8 => u (pw p (18 + i.val)))

/-- **The statement of one bank**, on public words: a parent vector that opens from the parent
bank hash, a child vector and a change table of `n` changes that make a step between the two
bank states under the block's signature count and last blockhash. -/
def Bank (n : Nat) : SlabKey.Statement := fun p =>
  ∃ (pr cr : Raw) (changes : List PanZk.Solana.Change), changes.length = n ∧
    Step ⟨parentHash p, pr⟩ ⟨signatures p, lastHash p, changes⟩ ⟨childHash p, cr⟩ ∧
    Opened (parentHash p) pr

/-! ## The circuit's public words are those -/

theorem pub_words {α : Type} (f d : Nat → α) :
    ((List.range 18).map f ++ (List.range 8).map d).length = 26 ∧
    (∀ j, j < 18 → ((List.range 18).map f ++ (List.range 8).map d)[j]? = some (f j)) ∧
    (∀ j, j < 8 → ((List.range 18).map f ++ (List.range 8).map d)[18 + j]? = some (d j)) := by
  refine ⟨by simp, fun j hj => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [hj]
  · rw [List.getElem?_append_right (by simp)]
    have e : 18 + j - ((List.range 18).map f).length = j := by simp
    rw [e]
    simp [hj]

/-- A satisfying trace holds public word `k` at the word the circuit names for it. -/
theorem sat_pub {c : SlabCircuit.SlabCircuit} {p : List Word} {w : Nat → Word} (h : c.Sat p w)
    {k x : Nat} (hx : c.pubIoWords[k]? = some x) : w x = pw p k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hp : k < p.length := h.1 ▸ hk
  rw [h.2.1 k hp hk]
  simp [pw, List.getD, List.getElem?_eq_getElem hp]

/-- The public words of both bank circuits: the 18 inner message words, then the 8 words of the
bank hash. -/
def bankPub : List Nat := (List.range 18).map (innerMsg 0) ++ (List.range 8).map (digestBase 0 + ·)

section Pub
variable {c : SlabCircuit.SlabCircuit} {p : List Word} {w : Nat → Word}
  (hc : c.pubIoWords = bankPub) (h : c.Sat p w)
include hc h

theorem inner_eq : innerOf w 0 = inner p := by
  have hw : ∀ j, j < 18 → w (innerMsg 0 j) = pw p j := fun j hj =>
    sat_pub h (by rw [hc]; exact (pub_words (innerMsg 0) (digestBase 0 + ·)).2.1 j hj)
  unfold innerOf PanZk.Passkey.Sha256ArxChain.msgBytes inner
  rw [show 16 * 2 = 18 + 14 from rfl, stream_add,
    List.take_append_of_le_length (by rw [length_stream]; omega),
    List.take_of_length_le (by rw [length_stream]; omega)]
  exact stream_congr 18 fun j hj => by rw [hw j hj]

theorem childHash_eq : digestBytes (digestOf 0 w) = childHash p := by
  unfold childHash digestOf PanZk.Passkey.Sha256ArxChain.outVec
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have := sat_pub h (by rw [hc]; exact (pub_words (innerMsg 0) (digestBase 0 + ·)).2.2 i hi)
  rw [show outerOut 0 + 8 * 32 + i = digestBase 0 + i from rfl, this]

end Pub

section Sat
variable {s : List Change} {p : List Word} {w : Nat → Word} (h : (stepCircuit s).Sat p w)
include h

/-- **One bank, on its public words.** A satisfying trace of the circuit of a well-formed shape
makes `Bank` of its public words, with the trace's vectors and change table. -/
theorem step_pub (hs : ∀ c ∈ s, c.WF) (hn : s.length ≤ 65536) : Bank s.length p := by
  have st := Step.stepCircuit_step s hs hn p w h
  obtain ⟨x, xl, hx⟩ := stepCircuit_opens s p w h
  refine ⟨laneRaw w parentAccA, laneRaw w (stepAcc s), Step.changesOf w s,
    by simp [Step.changesOf, Step.place_length], ?_, x, xl, ?_⟩
  · have e1 : Step.parentState w = ⟨parentHash p, laneRaw w parentAccA⟩ := by
      simp only [Step.parentState, parentHash, inner_eq rfl h.1]
    have e2 : Step.childState w s = ⟨childHash p, laneRaw w (stepAcc s)⟩ := by
      simp only [Step.childState, childHash_eq rfl h.1]
    have e3 : Step.blockOf w s = ⟨signatures p, lastHash p, Step.changesOf w s⟩ := by
      simp only [Step.blockOf, signatures, lastHash, inner_eq rfl h.1]
    rw [e1, e2, e3] at st
    exact st
  · rw [inner_eq rfl h.1] at hx
    exact hx

end Sat

/-! ## The key of a shape -/

/-- What the bank's key depends on: per change of its table, the byte length of the image on
each side and, for two images of one length, a word where they differ. -/
abbrev Shape := List Change

/-- The check of one change: it has a side, each image is 73 bytes to Agave's largest, and the
differing word of two images of one length is inside them. -/
def changeOk (c : Change) : Bool :=
  (c.old.isSome || c.new.isSome) &&
    (match c.old with | none => true | some l => decide (73 ≤ l ∧ l ≤ maxImage)) &&
    (match c.new with | none => true | some l => decide (73 ≤ l ∧ l ≤ maxImage)) &&
    (match c.old, c.new with
      | some l, some l' => l != l' || decide (4 * c.diff < l)
      | _, _ => true)

theorem changeOk_wf {c : Change} (h : changeOk c = true) : c.WF := by
  obtain ⟨o, n, d⟩ := c
  simp only [changeOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hp, ho⟩, hn⟩, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · left; intro e; simp [show o = none from e] at hp
    · right; intro e; simp [show n = none from e] at hp
  · intro l e
    simp only [show o = some l from e] at ho
    exact of_decide_eq_true ho
  · intro l e
    simp only [show n = some l from e] at hn
    exact of_decide_eq_true hn
  · intro l eo en
    simp only [show o = some l from eo, show n = some l from en, bne_self_eq_false, Bool.false_or,
      decide_eq_true_eq] at hd
    exact hd

def shapeOk (s : Shape) : Bool := s.all changeOk && decide (s.length ≤ 65536)

/-- **The key of a bank's shape**: the circuit the emitter writes, its BLAKE3 and SHA-256
compressions as calls of the coprocessors `arx` and `arx2` (the root compressions, packed); none for a
shape that does not check. -/
def bankKey (s : Shape) : Option SlabKey.Key :=
  if shapeOk s then some (SlabKey.Circuit.key (stepCircuit s)) else none

/-- The node's provers for the names `arx` and `arx2` enforce, under the parameter bytes of the
compression programs the bank circuits call, those programs: `arx` on the low halves of the port
words, `arx2` on the two values each port word packs. Who discharges it: the node, as the
soundness of `dsig_slab::arx` for a program decoded from its parameter bytes. -/
structure ArxRels (R : SlabKey.Rels) : Prop where
  blake3 : ∀ i o, R (arxCo 32 PanZk.Solana.Blake3Arx.prog).tag
    (arxCo 32 PanZk.Solana.Blake3Arx.prog).params i o ↔ (arxCo 32 PanZk.Solana.Blake3Arx.prog).Rel i o
  sha256 : ∀ i o, R (arxCo 32 Dsig.Curves.Sha256Arx.prog).tag
    (arxCo 32 Dsig.Curves.Sha256Arx.prog).params i o ↔ (arxCo 32 Dsig.Curves.Sha256Arx.prog).Rel i o
  blake3Packed : ∀ i o, R (arxCoPacked PanZk.Solana.Blake3Arx.prog).tag
    (arxCoPacked PanZk.Solana.Blake3Arx.prog).params i o ↔ (arxCoPacked PanZk.Solana.Blake3Arx.prog).Rel i o

/-- **The bank's key as a function of its shape** (`SlabKey.Canon`): a proof under `bankKey s`
establishes `Bank s.length` of its public words. -/
def bankCanon (R : SlabKey.Rels) (hR : ArxRels R) : SlabKey.Canon R Shape where
  spec := fun s => Bank s.length
  key := bankKey
  sound := by
    intro s k hk
    unfold bankKey at hk
    split at hk
    · next ok =>
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
      refine SlabKey.refines_of_circuit R _ ?_ _ fun p w hsat =>
        step_pub hsat (fun c hc => changeOk_wf (ok.1 c hc)) ok.2
      intro b hb i o
      simp only [stepCircuit, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact hR.blake3 i o
      · exact hR.sha256 i o
      · exact hR.blake3Packed i o
    · cases hk

/-! ## Beside the fold: one bank -/

/-- **A bank proved flat is the fold's chain of one bank.** -/
theorem bank_fold {n : Nat} {p : List Word} (h : Bank n p) :
    BankInv (parentHash p) (childHash p) 1 := by
  obtain ⟨pr, cr, cs, _, st, op⟩ := h
  exact ⟨⟨parentHash p, pr⟩, ⟨childHash p, cr⟩, [⟨signatures p, lastHash p, cs⟩], rfl, rfl,
    Chain.snoc (Chain.nil _) st, rfl, fun _ => op⟩

/-! ## Beside the fold: a sequence of banks -/

/-- Each claim's child bank hash is the next claim's parent bank hash. -/
def Seams : List (List Word) → Prop
  | p :: q :: rest => childHash p = parentHash q ∧ Seams (q :: rest)
  | _ => True

/-- The child bank hash of the last claim after `p`. -/
def lastHashOf : List Word → List (List Word) → Bytes
  | p, [] => childHash p
  | _, q :: rest => lastHashOf q rest

/-- A sequence of flat claims is a chain of as many banks from a state that opens from the first
parent hash, or a SHA-256 collision is exhibited. -/
theorem banks_chain : ∀ (p : List Word) (rest : List (List Word)),
    (∀ q ∈ p :: rest, ∃ n, Bank n q) → Seams (p :: rest) →
    (∃ (s0 t : State) (bs : List Block), bs.length = rest.length + 1 ∧ s0.hash = parentHash p ∧
      Opened (parentHash p) s0.raw ∧ Chain s0 bs t ∧ t.hash = lastHashOf p rest) ∨ Collision
  | p, [], hb, _ => by
    obtain ⟨n, pr, cr, cs, _, st, op⟩ := hb p List.mem_cons_self
    exact .inl ⟨⟨parentHash p, pr⟩, ⟨childHash p, cr⟩, [⟨signatures p, lastHash p, cs⟩], rfl, rfl,
      op, Chain.snoc (Chain.nil _) st, rfl⟩
  | p, q :: rest, hb, hs => by
    obtain ⟨n, pr, cr, cs, _, st, op⟩ := hb p List.mem_cons_self
    rcases banks_chain q rest (fun q' hq' => hb q' (List.mem_cons_of_mem _ hq')) hs.2 with
      ⟨s1, t, bs, len, h1, ⟨x, xl, hx⟩, ch, ht⟩ | col
    · have seam : childHash p = parentHash q := hs.1
      have hc : childHash p = sha256 (sha256 (parentHash p ++
          PanZk.Solana.BankSlab.le64 (signatures p) ++ lastHash p) ++ serialize cr) := st.hash
      have eq : sha256 (sha256 (parentHash p ++ PanZk.Solana.BankSlab.le64 (signatures p) ++
          lastHash p) ++ serialize cr) = sha256 (x ++ serialize s1.raw) := by
        rw [← hc, ← hx]; exact seam
      rcases Chain.open_binds (by rw [Chain.sha256_length, xl]) eq with ⟨_, raw⟩ | col
      · have meet : (⟨childHash p, cr⟩ : State) = s1 := by
          cases s1
          simp only at h1 raw
          rw [seam, raw, h1]
        refine .inl ⟨⟨parentHash p, pr⟩, t, [⟨signatures p, lastHash p, cs⟩] ++ bs, by simp [len],
          rfl, op, ?_, ht⟩
        exact Chain.chain_append (Chain.snoc (Chain.nil _) st) (meet ▸ ch)
      · exact .inr col
    · exact .inr col

/-- **A sequence of banks proved flat is the fold's chain of those banks.** Who discharges the
hypotheses: `hb` is each claim's acceptance (`accepted_bank` or `committed_bank` without their
last step, or `SlabKey.accepts_means`); `hs` is the node's comparison of 32 bytes per seam. -/
theorem banks_fold (p : List Word) (rest : List (List Word))
    (hb : ∀ q ∈ p :: rest, ∃ n, Bank n q) (hs : Seams (p :: rest)) :
    BankInv (parentHash p) (lastHashOf p rest) (rest.length + 1) ∨ Collision := by
  rcases banks_chain p rest hb hs with ⟨s0, t, bs, len, h0, op, ch, ht⟩ | col
  · exact .inl ⟨s0, t, bs, len, h0, ch, ht, fun _ => h0 ▸ op⟩
  · exact .inr col

/-! ## From what a node holds -/

/-- **An accepted flat claim is the fold's statement of its bank.** Who discharges the
hypotheses: `hreg` is the registry's invariant (`SlabKey.admit_sound` from the empty registry,
each entry admitted by recomputing `bankKey` of the claim's shape or by a checked certificate
against it); `hacc` the node's lookup; `proved` the proof system's statement for the claim's
proof. -/
theorem accepted_bank {R : SlabKey.Rels} (hR : ArxRels R) {Hk : SlabKey.Key → Digest50}
    {reg : SlabKey.Registry Shape} (hreg : SlabKey.Registry.Sound (bankCanon R hR) Hk reg)
    (cl : SlabKey.Claim Shape) (hacc : reg.accepts cl = true)
    (proved : ∃ k, Hk k = cl.key ∧ k.proves R cl.pubIo) :
    Nonempty (Digest50.Collision Hk) ∨ BankInv (parentHash cl.pubIo) (childHash cl.pubIo) 1 :=
  (SlabKey.accepts_means hreg hacc proved).imp id bank_fold

/-- What a bank claim carries when its key is named by its code: the shape and the public words.
There is no key digest and no registry: the shape is 24 bytes per account change, and the key is
`bankKey` (or `openKey`) of it. -/
structure Planned (Code : Type) where
  shape : Code
  pubIo : List Word

/-- **The same when the claim names the block's shape and the node computes the key's wiring
value from the shape.** Who discharges the hypotheses: as in `SlabKey.planned_child`; `weight`
is the function the node runs on the shape (`SlabKey.expand` recomputes `bankKey` and evaluates
it; an evaluator in closed form over the shape's repeated templates is the cheaper one). -/
theorem planned_bank {R : SlabKey.Rels} (hR : ArxRels R) {Proof Pt Val : Type} {Bad : Prop}
    {wiring : SlabKey.Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    {weight : Shape → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v → ∃ k, (bankCanon R hR).key c = some k ∧ wiring k x = v)
    {cl : Planned Shape} {π : Proof} {v : Val}
    (hval : weight cl.shape (point cl.pubIo π) = some v) (hcheck : check cl.pubIo π v) :
    Bad ∨ BankInv (parentHash cl.pubIo) (childHash cl.pubIo) 1 :=
  (SlabKey.planned_child sound hw hval hcheck).imp id bank_fold

/-- **A chain of banks, each under the key of its own block.** The receiver of `first :: rest`
computes each claim's wiring value from its shape, verifies each proof with it, and compares 32
bytes per seam. It concludes the fold's statement of the whole chain, or a SHA-256 collision, or
the failure event. Who discharges the hypotheses: as in `planned_bank`, for every claim; `hs`
the seam comparisons. -/
theorem planned_banks {R : SlabKey.Rels} (hR : ArxRels R) {Proof Pt Val : Type} {Bad : Prop}
    {wiring : SlabKey.Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    {weight : Shape → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v → ∃ k, (bankCanon R hR).key c = some k ∧ wiring k x = v)
    (first : Planned Shape) (rest : List (Planned Shape))
    (hver : ∀ cl ∈ first :: rest, ∃ (π : Proof) (v : Val),
      weight cl.shape (point cl.pubIo π) = some v ∧ check cl.pubIo π v)
    (hs : Seams (first.pubIo :: rest.map (·.pubIo))) :
    Bad ∨ Collision ∨ BankInv (parentHash first.pubIo)
      (lastHashOf first.pubIo (rest.map (·.pubIo))) (rest.length + 1) := by
  by_cases bad : Bad
  · exact .inl bad
  · have each : ∀ q ∈ first.pubIo :: rest.map (·.pubIo), ∃ n, Bank n q := by
      intro q hq
      have : ∃ cl ∈ first :: rest, cl.pubIo = q := by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨first, List.mem_cons_self, rfl⟩
        · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hq
          exact ⟨cl, List.mem_cons_of_mem _ hcl, rfl⟩
      obtain ⟨cl, hcl, rfl⟩ := this
      obtain ⟨π, v, hv, hc⟩ := hver cl hcl
      rcases SlabKey.planned_child sound hw hv hc with b | h
      · exact absurd b bad
      · exact ⟨_, h⟩
    rcases banks_fold first.pubIo (rest.map (·.pubIo)) each hs with inv | col
    · exact .inr (.inr (by simpa using inv))
    · exact .inr (.inl col)

/-! ## The converse: the fold's statement of one bank is a flat statement

The public words of the flat circuit can hold any two 32-byte bank hashes, any signature count
and any 32-byte last blockhash (`words`, `words_reads`). So the fold's statement of one bank is
`Bank` of some public words. -/

/-- Big-endian 32-bit word `j` of a byte string. -/
def wordOf (m : Bytes) (j : Nat) : UInt32 :=
  UInt32.ofNat ((((m.getD (4 * j) 0).toNat * 256 + (m.getD (4 * j + 1) 0).toNat) * 256 +
    (m.getD (4 * j + 2) 0).toNat) * 256 + (m.getD (4 * j + 3) 0).toNat)

open PanZk.Passkey.Sha256Words (beByte stream_getD list_ext_getD) in
theorem stream_wordOf (m : Bytes) (k : Nat) (hm : m.length = 4 * k) : stream (wordOf m) k = m := by
  apply list_ext_getD (by rw [length_stream, hm])
  intro q hq
  rw [length_stream] at hq
  rw [stream_getD _ _ _ hq]
  have a := (m.getD (4 * (q / 4)) 0).toNat_lt
  have b := (m.getD (4 * (q / 4) + 1) 0).toNat_lt
  have c := (m.getD (4 * (q / 4) + 2) 0).toNat_lt
  have d := (m.getD (4 * (q / 4) + 3) 0).toNat_lt
  have r : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  have e : ∀ i, i < 4 → q % 4 = i → m.getD q 0 = m.getD (4 * (q / 4) + i) 0 := by
    intro i _ hi; congr 1; omega
  rcases r with r | r | r | r <;> rw [r, e _ (by omega) r] <;> apply UInt8.toNat_inj.1 <;>
    simp only [beByte, wordOf, UInt8.toNat_ofNat', UInt32.toNat_ofNat', Nat.add_zero,
      Nat.reducePow] <;> omega

/-- Public words holding the given bank hashes and block header. -/
def words (ph : Bytes) (sig : UInt64) (last ch : Bytes) : List Word :=
  (List.range 18).map (fun j =>
      BitVec.ofNat 64 (wordOf (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last) j).toNat) ++
    (List.range 8).map (fun j => BitVec.ofNat 64 (wordOf ch j).toNat)

open PanZk.Passkey.Sha256Slab (u_ofNat) in
open PanZk.Passkey.Sha256Words (vget digestBytes_stream) in
/-- **The reading of public words is onto.** -/
theorem words_reads (ph : Bytes) (sig : UInt64) (last ch : Bytes)
    (hph : ph.length = 32) (hl : last.length = 32) (hch : ch.length = 32) :
    parentHash (words ph sig last ch) = ph ∧ childHash (words ph sig last ch) = ch ∧
    signatures (words ph sig last ch) = sig ∧ lastHash (words ph sig last ch) = last := by
  have pub := pub_words
    (fun j => BitVec.ofNat 64 (wordOf (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last) j).toNat)
    (fun j => BitVec.ofNat 64 (wordOf ch j).toNat)
  have get : ∀ {k : Nat} {x : Word}, (words ph sig last ch)[k]? = some x →
      pw (words ph sig last ch) k = x := fun hx => by simp [pw, List.getD, hx]
  have mlen : (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last).length = 4 * 18 := by
    simp [PanZk.Solana.BankSlab.le64, hph, hl]
  have hin : inner (words ph sig last ch) = ph ++ PanZk.Solana.BankSlab.le64 sig ++ last := by
    unfold inner
    rw [← stream_wordOf _ 18 mlen]
    exact stream_congr 18 fun j hj => by rw [get (pub.2.1 j hj), u_ofNat, UInt32.ofNat_toNat]
  have hc : childHash (words ph sig last ch) = ch := by
    unfold childHash
    rw [digestBytes_stream]
    refine (stream_congr 8 fun j hj => ?_).trans (stream_wordOf ch 8 (by rw [hch]))
    simp only [vget, hj, dite_true, Vector.getElem_ofFn]
    rw [get (pub.2.2 j hj), u_ofNat, UInt32.ofNat_toNat]
  have take : (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last).take 32 = ph := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have drop40 : (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last).drop 40 = last := by
    rw [List.drop_append_of_le_length (by simp [PanZk.Solana.BankSlab.le64, hph])]
    simp [PanZk.Solana.BankSlab.le64, hph]
  have hsig : signatures (words ph sig last ch) = sig := by
    unfold signatures
    rw [hin]
    have split := Step.inner_split (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last) mlen
    rw [take, drop40] at split
    have e := List.append_cancel_left (List.append_cancel_right split)
    apply UInt64.toNat_inj.1
    exact (PanZk.Solana.leBytes_injective 8 _ _ (UInt64.toNat_lt _) (UInt64.toNat_lt _) e).symm
  exact ⟨by rw [parentHash, hin, take], hc, hsig, by rw [lastHash, hin, drop40]⟩

/-- **The fold's chain of one bank is a bank proved flat.** -/
theorem fold_bank {h0 h : Bytes} (inv : BankInv h0 h 1) :
    ∃ (n : Nat) (p : List Word), Bank n p ∧ parentHash p = h0 ∧ childHash p = h := by
  obtain ⟨s0, s, bs, len, e0, chain, eh, op⟩ := inv
  cases chain with
  | nil => simp at len
  | snoc pre st =>
    rename_i m bs' b
    have nil : bs' = [] := by
      rw [List.length_append, List.length_singleton] at len
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst nil
    have := Chain.chain_nil pre
    subst this
    obtain ⟨x, xl, hx⟩ := op (by decide)
    have hph : s0.hash.length = 32 := by rw [e0, hx, Chain.sha256_length]
    have hch : s.hash.length = 32 := by rw [st.hash]; exact Chain.sha256_length _
    obtain ⟨rp, rc, rs, rl⟩ := words_reads s0.hash b.signatures b.last s.hash hph st.last hch
    refine ⟨b.changes.length, words s0.hash b.signatures b.last s.hash,
      ⟨s0.raw, s.raw, b.changes, rfl, ?_, x, xl, ?_⟩, rp.trans e0, rc.trans eh⟩
    · rw [rp, rc, rs, rl]; exact st
    · rw [rp, e0]; exact hx

/-- **For one bank the two statements are one statement.** -/
theorem bank_iff_fold (h0 h : Bytes) :
    BankInv h0 h 1 ↔ ∃ (n : Nat) (p : List Word), Bank n p ∧ parentHash p = h0 ∧ childHash p = h :=
  ⟨fold_bank, fun ⟨_, _, hb, e0, e1⟩ => e0 ▸ e1 ▸ bank_fold hb⟩

/-! ## The tree-opened key -/

/-- **The statement of one bank over root records**, on public words: a parent vector that opens
from the parent bank hash, a child vector and a table of root records (each an account's
address, its image's length and BLAKE3 root output, bound by an opening) that make a `Root.Step`
between the two bank states under the block's signature count and last blockhash. -/
def RootBank : SlabKey.Statement := fun p =>
  ∃ (pr cr : Raw) (d : SignedDifference.DeltaOn Root.Root),
    Root.Step ⟨parentHash p, pr⟩ ⟨signatures p, lastHash p, d⟩ ⟨childHash p, cr⟩ ∧
      Opened (parentHash p) pr

/-- What the tree-opened key depends on (`PanZk.Solana.BankOpen.Shape`): the changes by form (each
side's image length, the chunks a change opens and, for a pair of one length, a word where the two
differ), how many there are of each, and the order of their addresses. -/
abbrev OpenShape := PanZk.Solana.BankOpen.Shape

/-- **One tree-opened bank that reads old sides, on its public words.** A satisfying trace of the
tree-opened circuit of a shape that checks, whose read table is good (`Carried.Good`: every record
bound by an opening and holding its lattice hash), makes `RootBank` of its public words, with the
trace's vectors, the root records of its openings and the records it reads.

Who discharges the hypotheses: `hs` the shape's check; `g` the earlier steps' added tables
(`OpenStep.stepCircuit_added`) through the seam (`readings_good`), or `Carried.good_nil` for a step
that reads nothing (`open_pub`). -/
theorem read_pub {s : OpenShape} (hs : s.Ok) {p : List Word}
    {w : Nat → Word} (h : (PanZk.Solana.BankOpen.stepCircuit s).Sat p w)
    (g : Carried.Good (OpenStep.readRecs w s)) : RootBank p := by
  have st := OpenStep.stepCircuit_step s hs p w h g
  obtain ⟨x, xl, hx⟩ := PanZk.Solana.BankOpen.stepCircuit_opens s p w h
  have hi := inner_eq (c := (PanZk.Solana.BankOpen.stepCircuit s).base) rfl h.1
  have hch := childHash_eq (c := (PanZk.Solana.BankOpen.stepCircuit s).base) rfl h.1
  refine ⟨laneRaw w parentAccA, laneRaw w (PanZk.Solana.BankOpen.stepAcc s), OpenStep.deltaOf w s, ?_, x, xl, ?_⟩
  · have e1 : Step.parentState w = ⟨parentHash p, laneRaw w parentAccA⟩ := by
      simp only [Step.parentState, parentHash, hi]
    have e2 : OpenStep.childState w s = ⟨childHash p, laneRaw w (PanZk.Solana.BankOpen.stepAcc s)⟩ := by
      simp only [OpenStep.childState, hch]
    have e3 : OpenStep.blockOf w s = ⟨signatures p, lastHash p, OpenStep.deltaOf w s⟩ := by
      simp only [OpenStep.blockOf, signatures, lastHash, hi]
    rw [e1, e2, e3] at st
    exact st
  · rw [hi] at hx
    exact hx

/-- A step that reads nothing has a good read table. -/
theorem no_reads {s : OpenShape} (hr : s.reads = 0) (w : Nat → Word) : Carried.Good (OpenStep.readRecs w s) := by
  rw [OpenStep.readRecs, hr]; exact Carried.good_nil

/-- **One tree-opened bank, on its public words.** A satisfying trace of the tree-opened circuit
of a shape that checks and reads nothing makes `RootBank` of its public words, with the trace's
vectors and the root records of its openings. -/
theorem open_pub {s : OpenShape} (hs : s.Ok) (hr : s.reads = 0) {p : List Word}
    {w : Nat → Word} (h : (PanZk.Solana.BankOpen.stepCircuit s).Sat p w) : RootBank p :=
  read_pub hs h (no_reads hr w)

/-- **The tree-opened key of a shape**: the tree-opened circuit, its BLAKE3 and SHA-256
compressions as calls of the coprocessors `arx` and `arx2` (the root compressions, packed); none for a
shape that does not check on its own (`openShapeOk 0`: it reads no record of another step). -/
def openKey (s : OpenShape) : Option SlabKey.Key :=
  if openShapeOk 0 s then some (SlabKey.Circuit.key (PanZk.Solana.BankOpen.stepCircuit s))
  else none

/-- **The key of a step says its circuit holds**: a proof under it gives a satisfying trace on its
public words. Who discharges `hR`: as for `bankCanon`; the tree-opened circuit calls the same two
programs. -/
theorem step_refines (R : SlabKey.Rels) (hR : ArxRels R) (s : OpenShape) {st : SlabKey.Statement}
    (h : ∀ p w, (PanZk.Solana.BankOpen.stepCircuit s).Sat p w → st p) :
    SlabKey.Refines ((SlabKey.Circuit.key (PanZk.Solana.BankOpen.stepCircuit s)).proves R) st := by
  refine SlabKey.refines_of_circuit R _ ?_ _ h
  intro b hb i o
  simp only [PanZk.Solana.BankOpen.stepCircuit, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact hR.blake3 i o
  · exact hR.sha256 i o
  · exact hR.blake3Packed i o

/-- **The tree-opened key as a function of its shape** (`SlabKey.Canon`): a proof under
`openKey s` establishes `RootBank` of its public words. -/
def openCanon (R : SlabKey.Rels) (hR : ArxRels R) : SlabKey.Canon R OpenShape where
  spec := fun _ => RootBank
  key := openKey
  sound := by
    intro s k hk
    unfold openKey at hk
    split at hk
    · next ok =>
      simp only [Option.some.injEq] at hk
      subst hk
      exact step_refines R hR s fun p w hsat => open_pub (openShapeOk_ok ok) (openShapeOk_alone ok) hsat
    · cases hk

/-- **What a proof under a key computed from bytes says.** When `openKeyBytes` answers for `b` (which
`panzk-zkvm`'s receiver runs on the shape a receipt carries), the bytes are the encoding of one shape
`s` that checks, and the answer is the `SLCL` of its circuit `c`. For a step on its own
(`before = 0`), `openKey s` is `c`'s key and gives `RootBank` of a proof's public words; for a step
of a span, the key gives a satisfying trace, and `readings_chain` what the traces and the seam give.
What is left outside: that the Rust reads the `SLCL` as that circuit (`SlabCall.encode` has no
decoder here to be the inverse of). -/
theorem openKeyBytes_sound (R : SlabKey.Rels) (hR : ArxRels R) {limit before : Nat} {b k : ByteArray} {s : OpenShape}
    (h : PanZk.Solana.BankOpen.openKeyBytes limit before b = .ok (s, k)) :
    PanZk.Solana.BankOpen.decode b.toList = some s ∧ s.Ok ∧ k = SlabCall.encode (PanZk.Solana.BankOpen.stepCircuit s) ∧
      SlabKey.Refines ((SlabKey.Circuit.key (PanZk.Solana.BankOpen.stepCircuit s)).proves R)
        (fun p => ∃ w, (PanZk.Solana.BankOpen.stepCircuit s).Sat p w) ∧
      (before = 0 → openKey s = some (SlabKey.Circuit.key (PanZk.Solana.BankOpen.stepCircuit s)) ∧
        SlabKey.Refines ((SlabKey.Circuit.key (PanZk.Solana.BankOpen.stepCircuit s)).proves R) RootBank) := by
  obtain ⟨hs, ok, _, hk⟩ := PanZk.Solana.BankOpen.openKeyBytes_ok h
  refine ⟨hs, openShapeOk_ok ok, hk, step_refines R hR s fun p w sat => ⟨w, sat⟩, ?_⟩
  rintro rfl
  have e : openKey s = some (SlabKey.Circuit.key (PanZk.Solana.BankOpen.stepCircuit s)) := by rw [openKey, ite_eq_left ok]
  exact ⟨e, (openCanon R hR).sound s _ e⟩

/-! ## The tree-opened statement beside the whole-image one -/

/-- **The whole-image statement gives the root-record statement**, or a BLAKE3 compression
collision is exhibited (`Root.step_of_step`). -/
theorem bank_root {n : Nat} {p : List Word} (h : Bank n p) :
    RootBank p ∨ PanZk.Solana.Blake3.Collision := by
  obtain ⟨pr, cr, cs, _, st, op⟩ := h
  rcases Root.step_of_step st with st' | col
  · exact .inl ⟨pr, cr, _, st', op⟩
  · exact .inr col

/-- **The fold's statement of one bank gives the root-record statement** of public words holding
its two hashes, or a BLAKE3 compression collision is exhibited. -/
theorem fold_root {h0 h : Bytes} (inv : BankInv h0 h 1) :
    (∃ p, RootBank p ∧ parentHash p = h0 ∧ childHash p = h) ∨ PanZk.Solana.Blake3.Collision := by
  obtain ⟨_, p, hb, e0, e1⟩ := fold_bank inv
  exact (bank_root hb).imp (fun r => ⟨p, r, e0, e1⟩) id

/-- **The converse, given the images.** A root-record step whose table is the root records of a
table of images `cs` of `Chain`'s shape makes `Bank cs.length`. Who discharges the hypotheses: the
holder of the images (`st` is the step its proof established, with its own records; `sh` its
table's shape, a Boolean of the images). `RootBank` alone supplies no images: its openings give
chaining values for the chunks they do not open, and nothing gives bytes under them. -/
theorem bank_of_root {p : List Word} {pr cr : Raw} {cs : List PanZk.Solana.Change}
    (st : Root.Step ⟨parentHash p, pr⟩ (Root.block ⟨signatures p, lastHash p, cs⟩)
      ⟨childHash p, cr⟩)
    (sh : Solana.Bank.shape (Chain.delta cs) = true) (op : Opened (parentHash p) pr) :
    Bank cs.length p := by
  refine ⟨pr, cr, cs, rfl, ⟨sh, st.last, ?_, st.hash⟩, op⟩
  have r := st.raw
  simp only at r ⊢
  rw [r]
  funext i
  apply Fin.ext
  simp only [Chain.advance, Root.advance, Root.block, Root.advance_rdelta]

/-! ## A chain of tree-opened banks -/

theorem root_chain_append {s m : State} {bs : List Root.Block} (h1 : Root.Chain s bs m) :
    ∀ {bs' : List Root.Block} {t : State}, Root.Chain m bs' t → Root.Chain s (bs ++ bs') t := by
  intro bs' t h2
  induction h2 with
  | nil => simpa using h1
  | snoc _ st ih => rw [← List.append_assoc]; exact Root.Chain.snoc ih st

/-- **A sequence of tree-opened claims is a chain over root records** of as many banks from a
state that opens from the first parent hash, or a SHA-256 collision is exhibited. -/
theorem root_chain : ∀ (p : List Word) (rest : List (List Word)),
    (∀ q ∈ p :: rest, RootBank q) → Seams (p :: rest) →
    (∃ (s0 t : State) (bs : List Root.Block), bs.length = rest.length + 1 ∧
      s0.hash = parentHash p ∧ Opened (parentHash p) s0.raw ∧ Root.Chain s0 bs t ∧
      t.hash = lastHashOf p rest) ∨ Collision
  | p, [], hb, _ => by
    obtain ⟨pr, cr, d, st, op⟩ := hb p List.mem_cons_self
    exact .inl ⟨⟨parentHash p, pr⟩, ⟨childHash p, cr⟩, [⟨signatures p, lastHash p, d⟩], rfl, rfl,
      op, Root.Chain.snoc (Root.Chain.nil _) st, rfl⟩
  | p, q :: rest, hb, hs => by
    obtain ⟨pr, cr, d, st, op⟩ := hb p List.mem_cons_self
    rcases root_chain q rest (fun q' hq' => hb q' (List.mem_cons_of_mem _ hq')) hs.2 with
      ⟨s1, t, bs, len, h1, ⟨x, xl, hx⟩, ch, ht⟩ | col
    · have seam : childHash p = parentHash q := hs.1
      have hc : childHash p = sha256 (sha256 (parentHash p ++
          PanZk.Solana.BankSlab.le64 (signatures p) ++ lastHash p) ++ serialize cr) := st.hash
      have eq : sha256 (sha256 (parentHash p ++ PanZk.Solana.BankSlab.le64 (signatures p) ++
          lastHash p) ++ serialize cr) = sha256 (x ++ serialize s1.raw) := by
        rw [← hc, ← hx]; exact seam
      rcases Chain.open_binds (by rw [Chain.sha256_length, xl]) eq with ⟨_, raw⟩ | col
      · have meet : (⟨childHash p, cr⟩ : State) = s1 := by
          cases s1
          simp only at h1 raw
          rw [seam, raw, h1]
        refine .inl ⟨⟨parentHash p, pr⟩, t, [⟨signatures p, lastHash p, d⟩] ++ bs, by simp [len],
          rfl, op, ?_, ht⟩
        exact root_chain_append (Root.Chain.snoc (Root.Chain.nil _) st) (meet ▸ ch)
      · exact .inr col
    · exact .inr col

/-- **What a chain of tree-opened bank proofs binds.** Claims with `RootBank` whose hashes meet
are a chain over root records from a state that opens from the first parent hash to the last
child hash; and beside any chain over images from a checkpoint at that first parent hash, of as
many banks, ending at that last child hash, every bank of the proved chain removes and adds
exactly the root records of the images that chain removes and adds, with the same signature
count and last blockhash; or a SHA-256 collision, a lattice relation between the root records at
some bank or a BLAKE3 compression collision is exhibited.

In plain words: a receiver of a chain of tree-opened proofs does not learn that any images exist.
It learns that, if a history over images reaches the same bank hash from the same checkpoint in
as many banks, the records it was shown are that history's records, bank by bank. Who discharges
the hypotheses: `hb` each claim's acceptance (`planned_open`); `hs` the node's 32-byte comparison
per seam; `hcp` the receiver's choice of checkpoint; `o'`, `hc'`, `len`, `eq` describe the history
over images the receiver compares against (Agave's, for instance), which no proof here provides. -/
theorem open_banks_bind (cp : Chain.Checkpoint) (p : List Word) (rest : List (List Word))
    (hb : ∀ q ∈ p :: rest, RootBank q) (hs : Seams (p :: rest)) (hcp : cp.bank = parentHash p)
    {s0' s' : State} {bs' : List Block} (o' : Chain.Opens cp s0') (hc' : Chain s0' bs' s')
    (len : bs'.length = rest.length + 1) (eq : s'.hash = lastHashOf p rest) :
    Collision ∨ ∃ (s0 t : State) (bs : List Root.Block), Root.Chain s0 bs t ∧
      s0.hash = parentHash p ∧ t.hash = lastHashOf p rest ∧ bs.length = bs'.length ∧
      ((∀ (k : Nat) (b : Root.Block) (b' : Block), bs[k]? = some b → bs'[k]? = some b' →
          Root.Same b (Root.block b')) ∨
        Collision ∨
        (∃ k : Nat, ∃ b : Root.Block, ∃ b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧
          Root.Relation b.delta (Root.block b').delta) ∨
        PanZk.Solana.Blake3.Collision) := by
  rcases root_chain p rest hb hs with ⟨s0, t, bs, l, h0, ⟨x, xl, hx⟩, ch, ht⟩ | col
  · have o : Chain.Opens cp s0 := ⟨h0.trans hcp.symm, x, xl, hcp.trans hx⟩
    have l' : bs.length = bs'.length := l.trans len.symm
    exact .inr ⟨s0, t, bs, ch, h0, ht, l',
      Root.chain_binds_images o o' ch hc' l' (ht.trans eq.symm)⟩
  · exact .inl col

/-! ## Steps that read old sides, in a chain -/

/-- One bank's step with its trace. -/
structure Reading where
  shape : OpenShape
  pubIo : List Word
  w : Nat → Word

/-- The step's shape checks and its circuit holds on the trace. -/
structure Reading.Ok (x : Reading) : Prop where
  shape : x.shape.Ok
  sat : (PanZk.Solana.BankOpen.stepCircuit x.shape).Sat x.pubIo x.w

/-- Record `r` of the trace `w` holds the words of record `r'` of the trace `w'`. -/
def SameWords (w w' : Nat → Word) (r r' : PanZk.Solana.BankOpen.RecAt) : Prop :=
  (∀ i, i < PanZk.Solana.BankOpen.recordWords → w (r.head + i) = w' (r'.head + i)) ∧
    ∀ i, i < PanZk.Solana.BankOpen.latWords → w (r.lat + i) = w' (r'.lat + i)

/-- **The seam of a span.** Every record a step reads is the record its shape names (`Shape.picks`): the
record of that number an earlier step of the span added, word for word. -/
def Seamed (xs : List Reading) : Prop :=
  ∀ (t : Nat) (x : Reading), xs[t]? = some x → ∀ k, k < x.shape.reads →
    ∃ (back index : Nat) (y : Reading), x.shape.picks[k]? = some (back, index) ∧ 1 ≤ back ∧ back ≤ t ∧
      xs[t - back]? = some y ∧ index < y.shape.adds ∧
      SameWords x.w y.w ((PanZk.Solana.BankOpen.readRec x.shape).on k) ((PanZk.Solana.BankOpen.addRec y.shape).on index)

/-- **In a seamed span every step's read table is good.** Nothing is assumed of a read record beyond
the seam: the step that wrote it bound it, itself reading records bound before it. -/
theorem readings_good {xs : List Reading} (ok : ∀ x ∈ xs, x.Ok) (seam : Seamed xs) :
    ∀ (t : Nat) (x : Reading), xs[t]? = some x → Carried.Good (OpenStep.readRecs x.w x.shape) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro x hx
  refine OpenStep.read_of_added _ _ fun k hk => ?_
  obtain ⟨back, index, y, _, one, le, hy, lt, hh, hl⟩ := seam t x hx k hk
  have oky := ok y (List.mem_of_getElem? hy)
  exact ⟨y.w, y.shape, index, lt,
    OpenStep.stepCircuit_added _ oky.shape _ _ oky.sat (ih (t - back) (by omega) y hy), hh, hl⟩

/-- **The steps of a seamed span each make `RootBank`** of their public words.

Who discharges the hypotheses: `ok` each proof's statement for its circuit and the shape's check
(`openKeyBytes_sound`); `seam` the span's seam proof (`panzk-zkvm` `solana_slot::seam`), whose one
identity over all the steps' committed words is drawn after every commitment and whose claims are
opened with each step's own, up to its soundness error. -/
theorem readings_pub {xs : List Reading} (ok : ∀ x ∈ xs, x.Ok) (seam : Seamed xs) : ∀ x ∈ xs, RootBank x.pubIo := by
  intro x hx
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
  exact read_pub (ok x hx).shape (ok x hx).sat (readings_good ok seam t x ht)

/-- **A seamed span is a chain over root records** of as many banks from a state that opens from the
first parent hash, or a SHA-256 collision is exhibited.

Who discharges the hypotheses: `ok`, `seam` as in `readings_pub`; `hs` the 32-byte comparison of bank
hashes per seam. -/
theorem readings_chain (x : Reading) (rest : List Reading) (ok : ∀ y ∈ x :: rest, y.Ok) (seam : Seamed (x :: rest))
    (hs : Seams (x.pubIo :: rest.map (·.pubIo))) :
    (∃ (s0 t : State) (bs : List Root.Block), bs.length = rest.length + 1 ∧
      s0.hash = parentHash x.pubIo ∧ Opened (parentHash x.pubIo) s0.raw ∧ Root.Chain s0 bs t ∧
      t.hash = lastHashOf x.pubIo (rest.map (·.pubIo))) ∨ Collision := by
  have all := readings_pub ok seam
  have hb : ∀ q ∈ x.pubIo :: rest.map (·.pubIo), RootBank q := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact all x List.mem_cons_self
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
      exact all y (List.mem_cons_of_mem _ hy)
  simpa using root_chain x.pubIo (rest.map (·.pubIo)) hb hs

/-- **A tree-opened claim that names its shape.** As `planned_bank`, for `openCanon`: the receiver
computes the wiring value of `openKey` of the claimed shape and verifies the proof with it. Who
discharges the hypotheses: as in `SlabKey.planned_child`. -/
theorem planned_open {R : SlabKey.Rels} (hR : ArxRels R) {Proof Pt Val : Type} {Bad : Prop}
    {wiring : SlabKey.Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    {weight : OpenShape → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v → ∃ k, (openCanon R hR).key c = some k ∧ wiring k x = v)
    {cl : Planned OpenShape} {π : Proof} {v : Val}
    (hval : weight cl.shape (point cl.pubIo π) = some v) (hcheck : check cl.pubIo π v) :
    Bad ∨ RootBank cl.pubIo :=
  SlabKey.planned_child sound hw hval hcheck

#assert_std_axioms bankCanon bank_fold banks_fold accepted_bank planned_bank planned_banks fold_bank
  bank_iff_fold openCanon bank_root fold_root bank_of_root root_chain open_banks_bind planned_open
  read_pub readings_pub readings_chain

end Solana.BankKey
