-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.SolanaFold
import Dsig.Compiler.SlabKey
import Dsig.Compiler.SlabCallArx

/-!
# A Solana bank under the key of its own block, and what that proof says beside the fold's

A bank transition is proved two ways in this repository.

* **The fold** (`PanZk.Solana.Fold`, `SolanaFold.fold_sound`). One Step program and one Join
  program, both independent of any bank's shape, applied in a tree by the recursive cycle. Every
  node is checked under a key registered in advance. A reached chain state of `k` banks from `h0`
  to `h` means `SolanaFold.BankInv h0 h k`, or a SHA-256 collision is exhibited.
* **The flat circuit** (`PanZk.Solana.BankStep.stepCircuit s`). One circuit for the whole bank,
  whose rows depend on the bank's change table: the number of changes and the byte length of each
  image (`Shape`). `SolanaStep.stepCircuit_step`: every satisfying trace is a `SolanaChain.Step`.

The flat circuit's key is a function of the block, so it cannot be registered before the block
exists. This module says what a node may conclude from a proof under it, in the terms of
`Dsig.Compiler.SlabKey`.

## The key as a function of the block

`bankCanon` is a `SlabKey.Canon` whose code is the `Shape`: `bankKey s` is the key of the circuit
`solana-consensus-emit` writes (`SlabCall.ofSlabArx (stepCircuit s)`), for a shape that checks
(`shapeOk`: every change has a side, lengths within Agave's bounds, at most 65,536 changes), and
`Bank s.length` is its statement: a predicate on the 2,074 public words alone. `parent`, `child`,
`signatures` and `lastHash` read the two bank states and the block's header out of the public
words, and `Bank n p` says some change table of `n` changes makes
`SolanaChain.Step (parent p) ⟨signatures p, lastHash p, table⟩ (child p)`. Nothing in the
statement names a witness word or a row.

## Beside the fold

The fold's Join opens the parent's lattice vector from the parent's bank hash before it adds a
bank's changes. The flat circuit takes the parent's vector as public words and does not open it.
So the two statements differ by exactly that opening:

* `bank_fold`: `Bank n p`, and the parent's vector opened from the parent's hash, give
  `BankInv (parentHash p) (childHash p) 1`, the fold's statement of that one bank. `opens x p` is
  the check that discharges the opening: one SHA-256 of 2,080 bytes, by the node, given the
  32-byte inner hash `x` of the parent.
* `fold_bank`: conversely, `BankInv h0 h 1` gives public words `p` with `Bank n p`, the opening,
  `parentHash p = h0` and `childHash p = h`. So for one bank the two statements hold of the same
  pairs of bank hashes (`bank_iff_fold`).
* `banks_fold`: a sequence of flat claims whose bank hashes meet (`Seams`: each child hash is the
  next parent hash) and whose parents each open gives `BankInv h0 h k` for the whole sequence, or
  a SHA-256 collision. Only hashes are compared across a seam: the next parent's vector is the
  previous child's because both open from one hash (`SolanaChain.open_binds`).
* `accepted_bank`: the same from what a node holds: a sound registry over shapes, an accepted
  claim, and the proof system's statement for the claim's proof.

What is proved is refinement of the *statement* in both directions, and of the *key* in one: a
proof under `bankKey s` establishes the fold's statement. That every bank the fold accepts has a
satisfying trace of `stepCircuit` at its shape is the circuit's completeness, which no theorem in
`PanZk.Solana` states yet.
-/

namespace Dreggference.Finality.SolanaBankKey

open Dsig Dsig.Compiler Dsig.Compiler.SlabCall Dsig.Compiler.SlabArx
open PanZk.Solana.BankStep
open PanZk.Solana.BankSlab (Raw serialize bankHash rawOf innerOf digestOf innerMsg digestBase outerOut)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u)
open PanZk.Passkey.Sha256Words (stream stream_add stream_congr length_stream)
open SolanaChain (State Block Chain Step Collision)
open SolanaFold (Opened BankInv)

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

/-- The parent's lattice vector: the low 16 bits of words 18 to 1041. -/
def parentRaw (p : List Word) : Raw := fun i =>
  ⟨(pw p (18 + i.val)).toNat % 65536, Nat.mod_lt _ (by decide)⟩

/-- The child's lattice vector: the low 16 bits of words 1042 to 2065. -/
def childRaw (p : List Word) : Raw := fun i =>
  ⟨(pw p (1042 + i.val)).toNat % 65536, Nat.mod_lt _ (by decide)⟩

/-- The child's bank hash: words 2066 to 2073. -/
def childHash (p : List Word) : Bytes :=
  digestBytes (Vector.ofFn fun i : Fin 8 => u (pw p (2066 + i.val)))

def parent (p : List Word) : State := ⟨parentHash p, parentRaw p⟩

def child (p : List Word) : State := ⟨childHash p, childRaw p⟩

/-- **The statement of one bank**, on public words: some change table of `n` changes takes the
parent state to the child state under the block's signature count and last blockhash. -/
def Bank (n : Nat) : SlabKey.Statement := fun p =>
  ∃ changes : List PanZk.Solana.Change, changes.length = n ∧
    Step (parent p) ⟨signatures p, lastHash p, changes⟩ (child p)

/-! ## The circuit's public words are those -/

theorem pub_words {α : Type} (f : Nat → α) (g h : Fin 1024 → α) (d : Nat → α) :
    ((List.range 18).map f ++ (List.finRange 1024).map g ++ (List.finRange 1024).map h ++
        (List.range 8).map d).length = 2074 ∧
    (∀ j, j < 18 → ((List.range 18).map f ++ (List.finRange 1024).map g ++
        (List.finRange 1024).map h ++ (List.range 8).map d)[j]? = some (f j)) ∧
    (∀ i : Fin 1024, ((List.range 18).map f ++ (List.finRange 1024).map g ++
        (List.finRange 1024).map h ++ (List.range 8).map d)[18 + i.val]? = some (g i)) ∧
    (∀ i : Fin 1024, ((List.range 18).map f ++ (List.finRange 1024).map g ++
        (List.finRange 1024).map h ++ (List.range 8).map d)[1042 + i.val]? = some (h i)) ∧
    (∀ j, j < 8 → ((List.range 18).map f ++ (List.finRange 1024).map g ++
        (List.finRange 1024).map h ++ (List.range 8).map d)[2066 + j]? = some (d j)) := by
  refine ⟨by simp, fun j hj => ?_, fun i => ?_, fun i => ?_, fun j hj => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp [hj]
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp)]
    simp
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
    have e : 1042 + i.val - ((List.range 18).map f).length -
        ((List.finRange 1024).map g).length = i.val := by simp; omega
    rw [e]
    simp
  · rw [List.getElem?_append_right (by simp)]
    have e : 2066 + j - ((List.range 18).map f ++ (List.finRange 1024).map g ++
        (List.finRange 1024).map h).length = j := by simp
    rw [e]
    simp [hj]

/-- A satisfying trace holds public word `k` at the word the circuit names for it. -/
theorem sat_pub {c : SlabCircuit.SlabCircuit} {p : List Word} {w : Nat → Word} (h : c.Sat p w)
    {k x : Nat} (hx : c.pubIoWords[k]? = some x) : w x = pw p k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hp : k < p.length := h.1 ▸ hk
  rw [h.2.1 k hp hk]
  simp [pw, List.getD, List.getElem?_eq_getElem hp]

section Sat
variable {s : List Change} {p : List Word} {w : Nat → Word} (h : (stepCircuit s).Sat p w)
include h

theorem inner_eq : innerOf w 0 = inner p := by
  have hw : ∀ j, j < 18 → w (innerMsg 0 j) = pw p j := fun j hj =>
    sat_pub h.1 ((pub_words (innerMsg 0) parentAcc (stepCircuitRows s).2 (digestBase 0 + ·)).2.1 j hj)
  unfold innerOf PanZk.Passkey.Sha256ArxChain.msgBytes inner
  rw [show 16 * 2 = 18 + 14 from rfl, stream_add, List.take_append_of_le_length (by rw [length_stream]; omega),
    List.take_of_length_le (by rw [length_stream]; omega)]
  exact stream_congr 18 fun j hj => by rw [hw j hj]

theorem parentRaw_eq : rawOf w parentAcc = parentRaw p := by
  funext i
  apply Fin.ext
  show (w (parentAcc i)).toNat % 65536 = (pw p (18 + i.val)).toNat % 65536
  rw [sat_pub h.1 ((pub_words (innerMsg 0) parentAcc (stepCircuitRows s).2 (digestBase 0 + ·)).2.2.1 i)]

theorem childRaw_eq : rawOf w (stepCircuitRows s).2 = childRaw p := by
  funext i
  apply Fin.ext
  show (w ((stepCircuitRows s).2 i)).toNat % 65536 = (pw p (1042 + i.val)).toNat % 65536
  rw [sat_pub h.1 ((pub_words (innerMsg 0) parentAcc (stepCircuitRows s).2 (digestBase 0 + ·)).2.2.2.1 i)]

theorem childHash_eq : digestBytes (digestOf 0 w) = childHash p := by
  unfold childHash digestOf PanZk.Passkey.Sha256ArxChain.outVec
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have := sat_pub h.1
    ((pub_words (innerMsg 0) parentAcc (stepCircuitRows s).2 (digestBase 0 + ·)).2.2.2.2 i hi)
  rw [show outerOut 0 + 8 * 32 + i = digestBase 0 + i from rfl, this]

/-- **One bank, on its public words.** A satisfying trace of the circuit of a well-formed shape
makes `Bank` of its public words, with the trace's change table. -/
theorem step_pub (hs : ∀ c ∈ s, c.WF) (hn : s.length ≤ 65536) : Bank s.length p := by
  have st := SolanaStep.stepCircuit_step s hs hn p w h
  refine ⟨SolanaStep.changesOf w s, by simp [SolanaStep.changesOf, SolanaStep.place_length], ?_⟩
  have e1 : SolanaStep.parentState w = parent p := by
    simp only [SolanaStep.parentState, parent, parentHash, inner_eq h, parentRaw_eq h]
  have e2 : SolanaStep.childState w s = child p := by
    simp only [SolanaStep.childState, child, childHash_eq h, childRaw_eq h]
  have e3 : SolanaStep.blockOf w s = ⟨signatures p, lastHash p, SolanaStep.changesOf w s⟩ := by
    simp only [SolanaStep.blockOf, signatures, lastHash, inner_eq h]
  rw [e1, e2, e3] at st
  exact st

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
compressions as calls of the coprocessor `arx`; none for a shape that does not check. -/
def bankKey (s : Shape) : Option SlabKey.Key :=
  if shapeOk s then some (SlabKey.Circuit.key (ofSlabArx (stepCircuit s))) else none

/-- The node's prover for the name `arx` enforces, under the parameter bytes of the two
compression programs the bank circuit calls, those programs. Who discharges it: the node, as
the soundness of `dsig_slab::arx` for a program decoded from its parameter bytes. -/
structure ArxRels (R : SlabKey.Rels) : Prop where
  blake3 : ∀ i o, R (arxCo 32 PanZk.Solana.Blake3Arx.prog).tag
    (arxCo 32 PanZk.Solana.Blake3Arx.prog).params i o ↔ (arxCo 32 PanZk.Solana.Blake3Arx.prog).Rel i o
  sha256 : ∀ i o, R (arxCo 32 Dsig.Curves.Sha256Arx.prog).tag
    (arxCo 32 Dsig.Curves.Sha256Arx.prog).params i o ↔ (arxCo 32 Dsig.Curves.Sha256Arx.prog).Rel i o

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
        step_pub ((ofSlabArx_sat _ p w).1 hsat) (fun c hc => changeOk_wf (ok.1 c hc)) ok.2
      intro b hb i o
      simp only [ofSlabArx, stepCircuit, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hR.blake3 i o
      · exact hR.sha256 i o
    · cases hk

/-! ## Beside the fold: one bank -/

/-- The node's check that the parent's vector opens from the parent's bank hash behind the
32-byte inner hash `x`: one SHA-256 of 2,080 bytes. -/
def opens (x : Bytes) (p : List Word) : Bool :=
  x.length == 32 && parentHash p == sha256 (x ++ serialize (parentRaw p))

theorem opens_opened {x : Bytes} {p : List Word} (h : opens x p = true) :
    Opened (parentHash p) (parentRaw p) := by
  simp only [opens, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨x, h.1, h.2⟩

/-- **A bank proved flat is the fold's chain of one bank.** Who discharges `op`: the node, by
`opens`; or the previous bank of a sequence (`banks_fold`). -/
theorem bank_fold {n : Nat} {p : List Word} (h : Bank n p)
    (op : Opened (parentHash p) (parentRaw p)) : BankInv (parentHash p) (childHash p) 1 := by
  obtain ⟨cs, _, st⟩ := h
  exact ⟨parent p, child p, [⟨signatures p, lastHash p, cs⟩], rfl, rfl,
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

/-- A sequence of flat claims from the state `parent p` is a chain of as many banks, or a SHA-256
collision is exhibited. -/
theorem banks_chain : ∀ (p : List Word) (rest : List (List Word)),
    (∀ q ∈ p :: rest, ∃ n, Bank n q) → (∀ q ∈ rest, Opened (parentHash q) (parentRaw q)) →
    Seams (p :: rest) →
    (∃ (t : State) (bs : List Block), bs.length = rest.length + 1 ∧ Chain (parent p) bs t ∧
      t.hash = lastHashOf p rest) ∨ Collision
  | p, [], hb, _, _ => by
    obtain ⟨n, cs, _, st⟩ := hb p List.mem_cons_self
    exact .inl ⟨child p, [⟨signatures p, lastHash p, cs⟩], rfl, Chain.snoc (Chain.nil _) st, rfl⟩
  | p, q :: rest, hb, ho, hs => by
    obtain ⟨n, cs, _, st⟩ := hb p List.mem_cons_self
    obtain ⟨x, xl, hx⟩ := ho q List.mem_cons_self
    have seam : childHash p = parentHash q := hs.1
    have hc : (child p).hash = sha256 (sha256 (parentHash p ++ PanZk.Solana.BankSlab.le64 (signatures p) ++
        lastHash p) ++ serialize (childRaw p)) := st.hash
    have eq : sha256 (sha256 (parentHash p ++ PanZk.Solana.BankSlab.le64 (signatures p) ++ lastHash p) ++
        serialize (childRaw p)) = sha256 (x ++ serialize (parentRaw q)) := by
      rw [← hc, ← hx]; exact seam
    rcases SolanaChain.open_binds (by rw [SolanaChain.sha256_length, xl]) eq with ⟨_, raw⟩ | col
    · have meet : child p = parent q := by
        show (⟨childHash p, childRaw p⟩ : State) = ⟨parentHash q, parentRaw q⟩
        rw [seam, raw]
      rcases banks_chain q rest (fun q' hq' => hb q' (List.mem_cons_of_mem _ hq'))
        (fun q' hq' => ho q' (List.mem_cons_of_mem _ hq')) hs.2 with ⟨t, bs, len, ch, ht⟩ | col
      · refine .inl ⟨t, [⟨signatures p, lastHash p, cs⟩] ++ bs, by simp [len], ?_, ht⟩
        exact SolanaFold.chain_append (Chain.snoc (Chain.nil _) st) (meet ▸ ch)
      · exact .inr col
    · exact .inr col

/-- **A sequence of banks proved flat is the fold's chain of those banks.** Who discharges the
hypotheses: `hb` is each claim's acceptance (`accepted_bank`'s first two cases, or
`SlabKey.accepts_means`); `op` and `ho` are the node's `opens` of each claim, or the claim's own
circuit when it opens its parent; `hs` is the node's comparison of 32 bytes per seam. -/
theorem banks_fold (p : List Word) (rest : List (List Word))
    (hb : ∀ q ∈ p :: rest, ∃ n, Bank n q) (op : Opened (parentHash p) (parentRaw p))
    (ho : ∀ q ∈ rest, Opened (parentHash q) (parentRaw q)) (hs : Seams (p :: rest)) :
    BankInv (parentHash p) (lastHashOf p rest) (rest.length + 1) ∨ Collision := by
  rcases banks_chain p rest hb ho hs with ⟨t, bs, len, ch, ht⟩ | col
  · exact .inl ⟨parent p, t, bs, len, rfl, ch, ht, fun _ => op⟩
  · exact .inr col

/-! ## From what a node holds -/

/-- **An accepted flat claim is the fold's statement of its bank.** Who discharges the
hypotheses: `hreg` is the registry's invariant (`SlabKey.admit_sound` from the empty registry,
each entry admitted by recomputing `bankKey` of the claim's shape or by a checked certificate
against it); `hacc` the node's lookup; `proved` the proof system's statement for the claim's
proof; `hop` the node's hash of the parent's vector. -/
theorem accepted_bank {R : SlabKey.Rels} (hR : ArxRels R) {Hk : SlabKey.Key → Digest50}
    {reg : SlabKey.Registry Shape} (hreg : SlabKey.Registry.Sound (bankCanon R hR) Hk reg)
    (cl : SlabKey.Claim Shape) (hacc : reg.accepts cl = true)
    (proved : ∃ k, Hk k = cl.key ∧ k.proves R cl.pubIo) (x : Bytes) (hop : opens x cl.pubIo = true) :
    Nonempty (Digest50.Collision Hk) ∨ BankInv (parentHash cl.pubIo) (childHash cl.pubIo) 1 :=
  (SlabKey.accepts_means hreg hacc proved).imp id fun h => bank_fold h (opens_opened hop)

/-! ## The converse: the fold's statement of one bank is a flat statement

The public words of the flat circuit can hold any two bank states with 32-byte hashes, any
signature count and any 32-byte last blockhash (`words`, `words_reads`). So the fold's statement
of one bank is `Bank` of some public words, with the parent opened. -/

/-- Big-endian 32-bit word `j` of a byte string. -/
def wordOf (m : Bytes) (j : Nat) : UInt32 :=
  UInt32.ofNat ((((m.getD (4 * j) 0).toNat * 256 + (m.getD (4 * j + 1) 0).toNat) * 256 +
    (m.getD (4 * j + 2) 0).toNat) * 256 + (m.getD (4 * j + 3) 0).toNat)

open PanZk.Passkey.Sha256Words (beByte stream_getD list_ext_getD vget digestBytes_stream) in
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
    simp only [beByte, wordOf, UInt8.toNat_ofNat', UInt32.toNat_ofNat', Nat.add_zero, Nat.reducePow] <;> omega

/-- Public words holding the given bank states and block header. -/
def words (ph : Bytes) (sig : UInt64) (last : Bytes) (pr cr : Raw) (ch : Bytes) : List Word :=
  (List.range 18).map (fun j => BitVec.ofNat 64 (wordOf (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last) j).toNat) ++
    (List.finRange 1024).map (fun i => BitVec.ofNat 64 (pr i).val) ++
    (List.finRange 1024).map (fun i => BitVec.ofNat 64 (cr i).val) ++
    (List.range 8).map (fun j => BitVec.ofNat 64 (wordOf ch j).toNat)

open PanZk.Passkey.Sha256Slab (u_ofNat) in
open PanZk.Passkey.Sha256Words (vget digestBytes_stream) in
/-- **The reading of public words is onto.** -/
theorem words_reads (ph : Bytes) (sig : UInt64) (last : Bytes) (pr cr : Raw) (ch : Bytes)
    (hph : ph.length = 32) (hl : last.length = 32) (hch : ch.length = 32) :
    parent (words ph sig last pr cr ch) = ⟨ph, pr⟩ ∧ child (words ph sig last pr cr ch) = ⟨ch, cr⟩ ∧
    signatures (words ph sig last pr cr ch) = sig ∧ lastHash (words ph sig last pr cr ch) = last := by
  have pub := pub_words
    (fun j => BitVec.ofNat 64 (wordOf (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last) j).toNat)
    (fun i => BitVec.ofNat 64 (pr i).val) (fun i => BitVec.ofNat 64 (cr i).val)
    (fun j => BitVec.ofNat 64 (wordOf ch j).toNat)
  have get : ∀ {k : Nat} {x : Word}, (words ph sig last pr cr ch)[k]? = some x →
      pw (words ph sig last pr cr ch) k = x := fun hx => by simp [pw, List.getD, hx]
  have mlen : (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last).length = 4 * 18 := by
    simp [PanZk.Solana.BankSlab.le64, hph, hl]
  have hin : inner (words ph sig last pr cr ch) = ph ++ PanZk.Solana.BankSlab.le64 sig ++ last := by
    unfold inner
    rw [← stream_wordOf _ 18 mlen]
    exact stream_congr 18 fun j hj => by rw [get (pub.2.1 j hj), u_ofNat, UInt32.ofNat_toNat]
  have hpr : parentRaw (words ph sig last pr cr ch) = pr := by
    funext i
    apply Fin.ext
    show (pw _ (18 + i.val)).toNat % 65536 = (pr i).val
    rw [get (pub.2.2.1 i), BitVec.toNat_ofNat]
    have := (pr i).isLt
    omega
  have hcr : childRaw (words ph sig last pr cr ch) = cr := by
    funext i
    apply Fin.ext
    show (pw _ (1042 + i.val)).toNat % 65536 = (cr i).val
    rw [get (pub.2.2.2.1 i), BitVec.toNat_ofNat]
    have := (cr i).isLt
    omega
  have hc : childHash (words ph sig last pr cr ch) = ch := by
    unfold childHash
    rw [digestBytes_stream]
    refine (stream_congr 8 fun j hj => ?_).trans (stream_wordOf ch 8 (by rw [hch]))
    simp only [vget, hj, dite_true, Vector.getElem_ofFn]
    rw [get (pub.2.2.2.2 j hj), u_ofNat, UInt32.ofNat_toNat]
  have take : (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last).take 32 = ph := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have drop40 : (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last).drop 40 = last := by
    rw [List.drop_append_of_le_length (by simp [PanZk.Solana.BankSlab.le64, hph])]
    simp [PanZk.Solana.BankSlab.le64, hph]
  have hsig : signatures (words ph sig last pr cr ch) = sig := by
    unfold signatures
    rw [hin]
    have split := SolanaStep.inner_split (ph ++ PanZk.Solana.BankSlab.le64 sig ++ last) mlen
    rw [take, drop40] at split
    have e := List.append_cancel_left (List.append_cancel_right split)
    apply UInt64.toNat_inj.1
    exact (PanZk.Solana.leBytes_injective 8 _ _ (UInt64.toNat_lt _) (UInt64.toNat_lt _) e).symm
  refine ⟨?_, ?_, hsig, ?_⟩
  · show (⟨parentHash _, parentRaw _⟩ : State) = _
    rw [parentHash, hin, take, hpr]
  · show (⟨childHash _, childRaw _⟩ : State) = _
    rw [hc, hcr]
  · rw [lastHash, hin, drop40]

/-- **The fold's chain of one bank is a bank proved flat.** -/
theorem fold_bank {h0 h : Bytes} (inv : BankInv h0 h 1) :
    ∃ (n : Nat) (p : List Word), Bank n p ∧ Opened (parentHash p) (parentRaw p) ∧
      parentHash p = h0 ∧ childHash p = h := by
  obtain ⟨s0, s, bs, len, e0, chain, eh, op⟩ := inv
  cases chain with
  | nil => simp at len
  | snoc pre st =>
    rename_i m bs' b
    have nil : bs' = [] := by
      rw [List.length_append, List.length_singleton] at len
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst nil
    have := SolanaFold.chain_nil pre
    subst this
    obtain ⟨x, xl, hx⟩ := op (by decide)
    have hph : s0.hash.length = 32 := by rw [e0, hx, SolanaChain.sha256_length]
    have hch : s.hash.length = 32 := by rw [st.hash]; exact SolanaChain.sha256_length _
    obtain ⟨rp, rc, rs, rl⟩ := words_reads s0.hash b.signatures b.last s0.raw s.raw s.hash hph st.last hch
    refine ⟨b.changes.length, words s0.hash b.signatures b.last s0.raw s.raw s.hash,
      ⟨b.changes, rfl, ?_⟩, ?_, ?_, ?_⟩
    · rw [rp, rc, rs, rl]; exact st
    · have e1 : parentHash (words s0.hash b.signatures b.last s0.raw s.raw s.hash) = s0.hash :=
        congrArg State.hash rp
      have e2 : parentRaw (words s0.hash b.signatures b.last s0.raw s.raw s.hash) = s0.raw :=
        congrArg State.raw rp
      rw [e1, e2]; exact ⟨x, xl, e0 ▸ hx⟩
    · exact (congrArg State.hash rp).trans e0
    · exact (congrArg State.hash rc).trans eh

/-- **For one bank the two statements hold of the same pairs of bank hashes.** -/
theorem bank_iff_fold (h0 h : Bytes) :
    BankInv h0 h 1 ↔ ∃ (n : Nat) (p : List Word), Bank n p ∧ Opened (parentHash p) (parentRaw p) ∧
      parentHash p = h0 ∧ childHash p = h :=
  ⟨fold_bank, fun ⟨_, _, hb, op, e0, e1⟩ => e0 ▸ e1 ▸ bank_fold hb op⟩

#assert_std_axioms bankCanon bank_fold banks_fold accepted_bank fold_bank bank_iff_fold

end Dreggference.Finality.SolanaBankKey
