-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Chain
import PanZk.Solana.Blake3Tree

/-!
# Chains of Solana banks over BLAKE3 root outputs

A bank step that hashes an account image by a tree opening (`PanZk.Solana.Blake3.Tree`: the
changed chunks, the parents above them and the root, the rest given by chaining values) does not
hold the image. What it establishes about each live image is a `Root`: the account's address,
the image's length and its BLAKE3 root output, of which the lattice hash is a function
(`L`, `L_rootOf`), together with an opening that binds the record (`Bound`: the opening has the
image's shape, its last chunk is open, its output is the record's and its open chunks hold the
key). This module is `Chain` with root records in place of images.

* `out_inj`, `distinct_outs`: records bound by openings are determined by their root output, up to
  a BLAKE3 compression collision, across lengths too. So a lattice relation between the records
  of two tables (`Relation`) is one between distinct BLAKE3 extended outputs; without the binding
  openings, two records differing only in key or length would make a relation found trivially.
* `Step`, `Chain`: a bank and a chain of banks over root records; `Shape`: keys strictly increasing
  on each side, no record both removed and added, every record bound.
* `chain_binds`: two such chains of equal length from openings of one checkpoint ending at one
  bank hash agree at every bank on the records removed and added, the signature count and the
  last blockhash, or a SHA-256 collision or a lattice relation between root records is exhibited.
* `step_of_step`, `chain_of_chain`: a chain over images is one over their root records
  (`rootOf`, bound by full openings: `bound_rootOf`), or a BLAKE3 compression collision is
  exhibited.
* `chain_binds_images`: so a chain over root records ending where a chain over images ends removes
  and adds the root records of exactly that chain's images at every bank, up to a SHA-256
  collision, a lattice relation or a BLAKE3 compression collision; and `bound_opens`: each opening
  binding one of those records opens that image (its closed chaining values are the image's
  subtrees', its chunks the image's chunks), or a BLAKE3 compression collision is exhibited.
-/

namespace Solana.Root

open SignedDifference (LatticeOn DeltaOn Canonical)
open PanZk.Solana.BankSlab (Raw bankHash serialize le64)
open PanZk.Passkey (sha256)
open Chain (Bytes State Checkpoint Opens OpensWith rawInt open_binds inner_binds sha256_length)
open PanZk.Solana.Blake3 (Output CompIn compChain rootOutput rootOutputInputs Tree chunks pieces)

set_option autoImplicit false

/-- What a bank step with tree openings establishes about one live account image: its address,
its length and its BLAKE3 root output. -/
structure Root where
  key : Bytes
  len : Nat
  out : Output
  deriving DecidableEq

/-- The root record of an image. -/
def rootOf (img : Bytes) : Root := ⟨Bank.key img, img.length, rootOutput img⟩

/-- The Accounts Lattice Hash of a root record (SIMD-0215). -/
def L : LatticeOn Root := fun r i => r.out.lat i

theorem L_rootOf (img : Bytes) : L (rootOf img) = Chain.L img := rfl

/-! ## Records bound by openings -/

/-- `t` binds the record `r`: an opening of the shape of an image of `r.len` bytes whose
rightmost chunk is open, whose output is `r.out`, and whose open chunks hold `r.key` as the
image's last 32 bytes. -/
structure Bound (r : Root) (t : Tree) : Prop where
  fits : t.Fits r.len (chunks r.len) 0
  spine : t.Spine
  out : t.out (chunks r.len) 0 = some r.out
  keyLen : r.key.length = 32
  key : ∀ i, i < 32 → t.byteAt (chunks r.len) 0 (r.len - 32 + i) = r.key[i]?
  len : 32 ≤ r.len ∧ r.len < 2 ^ 64

/-- An image's record is bound by its full opening. -/
theorem bound_rootOf (img : Bytes) (h : 32 ≤ img.length ∧ img.length < 2 ^ 64) :
    Bound (rootOf img) (Tree.full (pieces 1023 img)) := by
  obtain ⟨o, f, s⟩ := Tree.full_root img
  have pl := Tree.pieces_length img
  refine ⟨?_, s, ?_, ?_, fun i hi => ?_, h⟩
  · simpa [rootOf, pl] using f
  · simpa [rootOf, pl] using o
  · simp [rootOf, Bank.key]; omega
  · simp only [rootOf, ← pl]
    rw [Tree.full_byteAt img _ (by omega)]
    simp only [Bank.key, List.getElem?_drop]

/-- **Records bound by openings are determined by their root output**, or two BLAKE3
compression inputs evaluated for the two openings collide: equal root outputs give equal lengths
(`Tree.spine_binds_out`) and then equal key bytes (`Tree.same_binds_out`). -/
theorem out_inj {r r' : Root} {t t' : Tree} (b : Bound r t) (b' : Bound r' t') (h : r.out = r'.out) :
    r = r' ∨ Dsig.CollisionIn compChain (t.outInputs (chunks r.len) 0 ++ t'.outInputs (chunks r'.len) 0) := by
  have cl := Tree.chunks_le r.len
  have cl' := Tree.chunks_le r'.len
  have bl := b.len
  have bl' := b'.len
  rcases Tree.spine_binds_out _ _ b.fits b'.fits b.spine b'.spine (by omega) (by omega)
    b.out (h ▸ b'.out) with ⟨n, x, hx, hx'⟩ | col
  · simp only [Nat.zero_add] at n hx hx'
    have len : r.len = r'.len := by
      rw [Tree.chunks_last r.len, Tree.chunks_last r'.len,
        ← Tree.Fits.chunkAt_length b.fits hx, ← Tree.Fits.chunkAt_length b'.fits hx', n]
    have f' := b'.fits
    rw [← len] at f'
    have o' := b'.out
    rw [← len] at o'
    rcases Tree.same_binds_out r.len b.fits f' b.out (h ▸ o') with all | col
    · left
      have key : r.key = r'.key := by
        apply List.ext_getElem? 
        intro i
        by_cases hi : i < 32
        · have k := b.key i hi
          have k' := b'.key i hi
          rw [← len] at k'
          obtain ⟨y, hy⟩ : ∃ y, r.key[i]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [b.keyLen]; exact hi)⟩
          obtain ⟨y', hy'⟩ : ∃ y', r'.key[i]? = some y' :=
            ⟨_, List.getElem?_eq_getElem (by rw [b'.keyLen]; exact hi)⟩
          rw [hy] at k; rw [hy'] at k'
          unfold Tree.byteAt at k k'
          rw [Option.bind_eq_some_iff] at k k'
          obtain ⟨z, hz, ez⟩ := k
          obtain ⟨z', hz', ez'⟩ := k'
          rw [all _ z z' hz hz'] at ez
          rw [hy, hy', ← Option.some.inj (ez.symm.trans ez')]
        · rw [List.getElem?_eq_none (by rw [b.keyLen]; omega),
            List.getElem?_eq_none (by rw [b'.keyLen]; omega)]
      cases r; cases r'
      simp_all
    · rw [← len]; exact .inr col
  · exact .inr col

/-- **An opening that binds an image's record opens that image**: its closed chaining values are
the image's subtrees' and its chunks are the image's chunks, or two BLAKE3 compression inputs
evaluated for the opening and the image collide. -/
theorem bound_opens {img : Bytes} {t : Tree} (b : Bound (rootOf img) t) :
    t.OpensImage img ∨
      Dsig.CollisionIn compChain (t.outInputs (chunks img.length) 0 ++ rootOutputInputs img) := by
  have pl := Tree.pieces_length img
  have f := b.fits
  have o := b.out
  simp only [rootOf] at f o
  rw [← pl] at f o
  simpa [pl] using Tree.root_binds f o

/-- Keys strictly increasing on each side, no record both removed and added, and every record
bound by an opening. -/
def Shape (d : DeltaOn Root) : Prop :=
  d.pre.Pairwise (fun a b => a.key < b.key) ∧ d.post.Pairwise (fun a b => a.key < b.key) ∧
    (∀ x ∈ d.post, x ∉ d.pre) ∧ ∀ x ∈ d.pre ++ d.post, ∃ t, Bound x t

theorem canonical {d : DeltaOn Root} (h : Shape d) : Canonical d (Bank.size d) := by
  have nd {xs : List Root} (o : xs.Pairwise (fun a b => a.key < b.key)) : xs.Nodup :=
    o.imp (by intro a b lt eq; subst b; exact List.lt_irrefl _ lt)
  exact ⟨nd h.2.1, nd h.1, h.2.2.1, Nat.le_max_right .., Nat.le_max_left ..⟩

/-- What one bank adds to its parent: the signature count, the last blockhash and the root
records it removes and adds. -/
structure Block where
  signatures : UInt64
  last : Bytes
  delta : DeltaOn Root

/-- Add the new records' lattice hashes and subtract the old ones', modulo `2^16`. -/
def advance (r : Raw) (d : DeltaOn Root) : Raw := fun i =>
  ⟨(SignedDifference.advance (rawInt r) d L i).toNat, by unfold SignedDifference.advance; omega⟩

theorem advance_int (r : Raw) (d : DeltaOn Root) :
    rawInt (advance r d) = SignedDifference.advance (rawInt r) d L := by
  funext i
  simp only [rawInt, advance]
  unfold SignedDifference.advance
  omega

structure Step (p : State) (b : Block) (c : State) : Prop where
  shape : Shape b.delta
  last : b.last.length = 32
  raw : c.raw = advance p.raw b.delta
  hash : c.hash = bankHash p.hash b.signatures b.last c.raw

/-- Banks in order; the last step is outermost. -/
inductive Chain : State → List Block → State → Prop
  | nil (s : State) : Chain s [] s
  | snoc {s m t : State} {bs : List Block} {b : Block} :
      Chain s bs m → Step m b t → Chain s (bs ++ [b]) t

def Same (b b' : Block) : Prop :=
  b.delta = b'.delta ∧ b.signatures = b'.signatures ∧ b.last = b'.last

/-- An explicit short lattice relation between the root records of two tables. Within tables of
`Shape`, distinct records have distinct root outputs (`distinct_outs`), so it is a relation
between distinct BLAKE3 extended outputs. -/
def Relation (d d' : DeltaOn Root) : Prop :=
  Bank.RelationFound L d d' (Bank.size d) (Bank.size d')

/-- Every BLAKE3 compression input evaluated across the binding openings of `d` given by `t`. -/
def tableBlake3Inputs (d : DeltaOn Root) (t : Root → Tree) : List CompIn :=
  (d.pre ++ d.post).flatMap fun x => (t x).outInputs (chunks x.len) 0

/-- **The records of two tables with binding openings have distinct root outputs**, or two BLAKE3
compression inputs evaluated for those openings collide. -/
theorem distinct_outs {d d' : DeltaOn Root} (t : Root → Tree)
    (ht : ∀ x ∈ d.pre ++ d.post ++ (d'.pre ++ d'.post), Bound x (t x)) :
    ∀ x ∈ d.pre ++ d.post ++ (d'.pre ++ d'.post), ∀ y ∈ d.pre ++ d.post ++ (d'.pre ++ d'.post),
      x.out = y.out →
      x = y ∨ Dsig.CollisionIn compChain (tableBlake3Inputs d t ++ tableBlake3Inputs d' t) := by
  intro x hx y hy e
  rcases out_inj (ht x hx) (ht y hy) e with rfl | col
  · exact .inl rfl
  · refine .inr (col.mono fun q hq => ?_)
    have lift : ∀ z ∈ d.pre ++ d.post ++ (d'.pre ++ d'.post),
        q ∈ (t z).outInputs (chunks z.len) 0 →
        q ∈ tableBlake3Inputs d t ++ tableBlake3Inputs d' t := by
      intro z hz hqz
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨z, hz, hqz⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨z, hz, hqz⟩)
    rcases List.mem_append.1 hq with hq | hq
    · exact lift x hx hq
    · exact lift y hy hq

/-- The deterministic child state of a root-record bank step. -/
def stepState (p : State) (b : Block) : State :=
  let r := advance p.raw b.delta
  ⟨bankHash p.hash b.signatures b.last r, r⟩

/-- The state reached from `s0` by applying root-record blocks `bs`. -/
def chainState : State → List Block → State
  | s0, [] => s0
  | s0, b :: bs => chainState (stepState s0 b) bs

theorem chainState_append (s0 : State) : ∀ (bs bs' : List Block),
    chainState s0 (bs ++ bs') = chainState (chainState s0 bs) bs'
  | [], _ => rfl
  | b :: bs, bs' => chainState_append (stepState s0 b) bs bs'

theorem step_eq_stepState {p c : State} {b : Block} (h : Step p b c) : c = stepState p b := by
  cases c
  obtain ⟨_, _, hr, hh⟩ := h
  simp only at hr hh
  subst hr
  simp only [stepState, hh]

theorem chain_eq_chainState {s0 t : State} {bs : List Block} (h : Chain s0 bs t) :
    t = chainState s0 bs := by
  induction h with
  | nil => rfl
  | snoc _ st ih => rw [chainState_append, ← ih, chainState, chainState, step_eq_stepState st]

/-- The two SHA-256 inputs (inner and outer) hashed by one root-record bank step. -/
def stepInputs (p : State) (b : Block) : List Bytes :=
  let inner := p.hash ++ le64 b.signatures ++ b.last
  [inner, sha256 inner ++ serialize (advance p.raw b.delta)]

/-- Every SHA-256 input hashed along a root-record bank chain from `s0` through `bs`. -/
def chainInputs : State → List Block → List Bytes
  | _, [] => []
  | p, b :: bs => stepInputs p b ++ chainInputs (stepState p b) bs

theorem chainInputs_append (s0 : State) : ∀ (bs bs' : List Block),
    chainInputs s0 (bs ++ bs') = chainInputs s0 bs ++ chainInputs (chainState s0 bs) bs'
  | [], _ => by simp [chainInputs, chainState]
  | b :: bs, bs' => by
    simp only [List.cons_append, chainInputs, chainState, List.append_assoc]
    rw [chainInputs_append (stepState s0 b) bs bs']

/-- Every SHA-256 input hashed by a root-record chain receipt opened with `inner` at `s0`. -/
def receiptInputs (inner : Bytes) (s0 : State) (bs : List Block) : List Bytes :=
  (inner ++ serialize s0.raw) :: chainInputs s0 bs

theorem step_hash_length {p c : State} {b : Block} (h : Step p b c) : c.hash.length = 32 := by
  rw [h.hash, bankHash, sha256_length]

theorem chain_hash_length {cp : Checkpoint} {s t : State} {bs : List Block} (h : Chain s bs t)
    (o : Opens cp s) : t.hash.length = 32 := by
  cases h with
  | nil => rw [o.1]; obtain ⟨_, i, _, hb⟩ := o; rw [hb, sha256_length]
  | snoc _ st => exact step_hash_length st

/-- **A chain receipt over root records binds every bank's records.** Two chains of equal length
from openings of the same checkpoint that end at the same bank hash agree on the final vector
and, at every bank, on the root records it removes and adds, its signature count and its last
blockhash, unless two SHA-256 inputs hashed along the two receipts collide or a lattice relation
between the two tables' root records at some bank is exhibited. -/
theorem chain_binds {cp : Checkpoint} {inner inner' : Bytes} {s0 s0' s s' : State}
    {bs bs' : List Block} (o : OpensWith cp inner s0) (o' : OpensWith cp inner' s0')
    (hc : Chain s0 bs s) (hc' : Chain s0' bs' s')
    (len : bs.length = bs'.length) (eq : s.hash = s'.hash) :
    (s.raw = s'.raw ∧ ∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' → Same b b') ∨
      Dsig.CollisionIn sha256 (receiptInputs inner s0 bs ++ receiptInputs inner' s0' bs') ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.delta b'.delta := by
  induction hc generalizing bs' s' with
  | nil =>
    cases hc' with
    | nil =>
      obtain ⟨_, il, hi⟩ := o
      obtain ⟨_, il', hi'⟩ := o'
      rcases open_binds (il.trans il'.symm) (hi.symm.trans hi') with ⟨_, r⟩ | c
      · exact .inl ⟨r, fun k b _ hb => by simp at hb⟩
      · refine .inr (.inl (c.mono fun q hq => ?_))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        simp only [receiptInputs]
        rcases hq with rfl | rfl
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ List.mem_cons_self
    | snoc _ _ => simp at len
  | @snoc m t bs b pre step ih =>
    cases hc' with
    | nil => simp at len
    | @snoc m' t' bs'' b' pre' step' =>
      have len' : bs.length = bs''.length := by simpa using len
      have hm : m = chainState s0 bs := chain_eq_chainState pre
      have hm' : m' = chainState s0' bs'' := chain_eq_chainState pre'
      have hri : receiptInputs inner s0 (bs ++ [b]) =
          receiptInputs inner s0 bs ++ stepInputs m b := by
        simp [receiptInputs, chainInputs_append, chainInputs, hm]
      have hri' : receiptInputs inner' s0' (bs'' ++ [b']) =
          receiptInputs inner' s0' bs'' ++ stepInputs m' b' := by
        simp [receiptInputs, chainInputs_append, chainInputs, hm']
      rw [step.hash, step'.hash, bankHash, bankHash] at eq
      rcases open_binds (by rw [sha256_length, sha256_length]) eq with ⟨hinner, raw⟩ | c
      · have mlen : m.hash.length = m'.hash.length := by
          rw [chain_hash_length pre o.opens, chain_hash_length pre' o'.opens]
        rcases inner_binds mlen hinner with ⟨hp, hsig, hlast⟩ | c
        · rcases ih pre' len' hp with ⟨mr, earlier⟩ | c | ⟨k, x, y, hx, hy, rel⟩
          · have adv : SignedDifference.advance (rawInt m.raw) b.delta L =
                SignedDifference.advance (rawInt m.raw) b'.delta L := by
              rw [← advance_int, ← advance_int, ← step.raw, mr, ← step'.raw, raw]
            rcases Bank.exact_or_relation_by Root.key (canonical step.shape) (canonical step'.shape)
              step.shape.1 step.shape.2.1 step'.shape.1 step'.shape.2.1 _ L adv with d | rel
            · refine .inl ⟨raw, fun k x y hx hy => ?_⟩
              by_cases last : k = bs.length
              · subst last
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hx
                rw [len'] at hy
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hy
                subst hx hy
                exact ⟨d, hsig, hlast⟩
              · have lt : k < bs.length := by
                  have := (List.getElem?_eq_some_iff.1 hx).1
                  simp at this; omega
                rw [List.getElem?_append_left lt] at hx
                rw [List.getElem?_append_left (len' ▸ lt)] at hy
                exact earlier k x y hx hy
            · exact .inr (.inr ⟨bs.length, b, b', by simp, by rw [len']; simp, rel⟩)
          · refine .inr (.inl (c.mono fun q hq => ?_))
            rw [hri, hri']
            rcases List.mem_append.1 hq with hq | hq
            · exact List.mem_append_left _ (List.mem_append_left _ hq)
            · exact List.mem_append_right _ (List.mem_append_left _ hq)
          · have lt : k < bs.length := by
              have := (List.getElem?_eq_some_iff.1 hx).1; omega
            refine .inr (.inr ⟨k, x, y, ?_, ?_, rel⟩)
            · rw [List.getElem?_append_left lt]; exact hx
            · rw [List.getElem?_append_left (len' ▸ lt)]; exact hy
        · refine .inr (.inl (c.mono fun q hq => ?_))
          rw [hri, hri']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_right _ (by simp [stepInputs]))
          · exact List.mem_append_right _ (List.mem_append_right _ (by simp [stepInputs]))
      · refine .inr (.inl (c.mono fun q hq => ?_))
        rw [hri, hri', step.raw, step'.raw] at *
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _ (by simp [stepInputs]))
        · exact List.mem_append_right _ (List.mem_append_right _ (by simp [stepInputs]))

/-! ## Chains over images are chains over their root records -/

/-- The root records of a table of images. -/
def rdelta (d : SignedDifference.Delta) : DeltaOn Root := ⟨d.post.map rootOf, d.pre.map rootOf⟩

def block (b : Chain.Block) : Block := ⟨b.signatures, b.last, rdelta (Chain.delta b.changes)⟩

theorem advance_rdelta (r : Raw) (d : SignedDifference.Delta) :
    SignedDifference.advance (rawInt r) (rdelta d) L = SignedDifference.advance (rawInt r) d Chain.L := by
  funext i
  simp only [SignedDifference.advance, SignedDifference.net, SignedDifference.sum, rdelta, List.map_map]
  rfl

theorem advance_block (r : Raw) (b : Chain.Block) : advance r (block b).delta = Chain.advance r b.changes := by
  funext i
  apply Fin.ext
  simp only [Chain.advance, advance, block, advance_rdelta]

theorem stepState_block (p : State) (b : Chain.Block) : stepState p (block b) = Chain.stepState p b := by
  simp only [stepState, Chain.stepState, advance_block]
  rfl

theorem stepInputs_block (p : State) (b : Chain.Block) : stepInputs p (block b) = Chain.stepInputs p b := by
  simp only [stepInputs, Chain.stepInputs, advance_block]
  rfl

theorem chainInputs_map_block : ∀ (s0 : State) (bs : List Chain.Block),
    chainInputs s0 (bs.map block) = Chain.chainInputs s0 bs
  | _, [] => rfl
  | s0, b :: bs => by
    simp only [List.map_cons, chainInputs, Chain.chainInputs, stepInputs_block, stepState_block]
    rw [chainInputs_map_block]

theorem receiptInputs_map_block (inner : Bytes) (s0 : State) (bs : List Chain.Block) :
    receiptInputs inner s0 (bs.map block) = Chain.receiptInputs inner s0 bs := by
  simp only [receiptInputs, Chain.receiptInputs, chainInputs_map_block]

/-- Every BLAKE3 compression input evaluated across the images of a block's change table. -/
def blockBlake3Inputs (b : Chain.Block) : List CompIn :=
  ((Chain.delta b.changes).pre ++ (Chain.delta b.changes).post).flatMap rootOutputInputs

/-- **A bank over images is a bank over their root records**, unless two BLAKE3 compression inputs
evaluated for its images collide. -/
theorem step_of_step {p c : State} {b : Chain.Block} (h : Chain.Step p b c) :
    Step p (block b) c ∨ Dsig.CollisionIn compChain (blockBlake3Inputs b) := by
  by_cases col : Dsig.CollisionIn compChain (blockBlake3Inputs b)
  · exact .inr col
  · obtain ⟨_, pre, post⟩ := Bank.canonical h.shape
    have cw := (Bank.canonical h.shape).1
    have valid : ∀ x ∈ (Chain.delta b.changes).pre ++ (Chain.delta b.changes).post,
        32 ≤ x.length ∧ x.length < 2 ^ 64 := by
      intro x hx
      have ok := h.shape
      simp only [Bank.shape, Bool.and_eq_true, List.all_eq_true] at ok
      have v : Bank.valid x = true := by
        rcases List.mem_append.1 hx with hx | hx
        · exact ok.1.1.1.2 x hx
        · exact ok.1.1.2 x hx
      simp only [Bank.valid, Bool.and_eq_true, decide_eq_true_eq] at v
      omega
    refine .inl ⟨⟨List.pairwise_map.2 pre, List.pairwise_map.2 post, ?_, ?_⟩, h.last, ?_, h.hash⟩
    · intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx'
      simp only [rootOf, Root.mk.injEq] at e
      have va := valid a (List.mem_append_right _ ha)
      have vy := valid y (List.mem_append_left _ hy)
      rcases PanZk.Solana.Blake3.rootOutput_binds vy.2 va.2 e.2.2 with same | c
      · subst same; exact cw.noCancellation y ha hy
      · exfalso
        apply col
        refine c.mono fun q hq => ?_
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_flatMap.2 ⟨y, List.mem_append_left _ hy, hq⟩
        · exact List.mem_flatMap.2 ⟨a, List.mem_append_right _ ha, hq⟩
    · intro x hx
      simp only [block, rdelta, ← List.map_append] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, bound_rootOf a (valid a ha)⟩
    · rw [h.raw, advance_block]

/-- A chain over images is a chain over their root records, or two BLAKE3 compression inputs
evaluated for its blocks' images collide. -/
theorem chain_of_chain {s t : State} {bs : List Chain.Block} (h : Chain.Chain s bs t) :
    Chain s (bs.map block) t ∨ Dsig.CollisionIn compChain (bs.flatMap blockBlake3Inputs) := by
  induction h with
  | nil => exact .inl (.nil _)
  | snoc _ st ih =>
    rcases ih with ch | c
    · rcases step_of_step st with st' | c
      · rw [List.map_append]; exact .inl (.snoc ch st')
      · refine .inr (c.mono fun q hq => ?_)
        exact List.mem_flatMap.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩
    · refine .inr (c.mono fun q hq => ?_)
      obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
      exact List.mem_flatMap.2 ⟨b, List.mem_append_left _ hb, hqb⟩

/-- **A chain over root records ending where a chain over images ends.** From openings of one
checkpoint, of equal length and ending at one bank hash: at every bank the records removed and
added are the root records of the images the chain over images removes and adds, with the same
signature count and last blockhash, or two SHA-256 inputs hashed along the two receipts collide,
or a lattice relation between root records at some bank is exhibited, or two BLAKE3 compression
inputs evaluated for the image chain collide. -/
theorem chain_binds_images {cp : Checkpoint} {inner inner' : Bytes} {s0 s0' s s' : State}
    {bs : List Block} {bs' : List Chain.Block}
    (o : OpensWith cp inner s0) (o' : OpensWith cp inner' s0')
    (hc : Chain s0 bs s) (hc' : Chain.Chain s0' bs' s') (len : bs.length = bs'.length) (eq : s.hash = s'.hash) :
    (∀ (k : Nat) (b : Block) (b' : Chain.Block), bs[k]? = some b → bs'[k]? = some b' →
        Same b (block b')) ∨
      Dsig.CollisionIn sha256 (receiptInputs inner s0 bs ++ Chain.receiptInputs inner' s0' bs') ∨
      (∃ k : Nat, ∃ b : Block, ∃ b' : Chain.Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧
        Relation b.delta (block b').delta) ∨
      Dsig.CollisionIn compChain (bs'.flatMap blockBlake3Inputs) := by
  rcases chain_of_chain hc' with ch | c
  · rcases chain_binds o o' hc ch (by simpa using len) eq with ⟨_, all⟩ | c | ⟨k, x, y, hx, hy, rel⟩
    · exact .inl fun k b b' hb hb' => all k b (block b') hb (by simp [hb'])
    · rw [receiptInputs_map_block] at c
      exact .inr (.inl c)
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact .inr (.inr (.inl ⟨k, x, y', hx, hy', rel⟩))
  · exact .inr (.inr (.inr c))

end Solana.Root
