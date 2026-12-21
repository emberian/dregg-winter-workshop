import PanZk.Solana.BankStep
import PanZk.Solana.Blake3Tree

/-!
# The lattice term of an image given by a BLAKE3 tree opening

`LatticeSlab.termRows` hashes an image whole. `sideRows` and `sideInsts` hash it by a tree opening
of a static shape (`Skel`): an open chunk is read from its own words and hashed as
`LatticeSlab.chunkEmit` does, a chunk given from block `k` (`Skel.part`) is hashed from eight words
holding its chaining value after `k` blocks and its bytes from `64 k` on, a closed subtree is eight
words holding its chaining value, and a parent compresses each open child once for its chaining
value. The root output is compressed 32 times for the 2048-byte extended output and its 1024
coordinates are added to (or subtracted from) an accumulator, as in `termRows`.

`emit` lays the opening out by kind (`Lay`: open chunk `k`'s image words at stride 256, its
blocks' outputs at stride 256, its counter word at stride 1; the chunks given from a block one
after another in a region of their own, each block 16 output words and 16 image words; open
parents' chaining compressions at stride 16) and its closed chaining values (and the claimed ones
of chunks given from a block) from the words `Ix.cv`; `Res.insts` lists the compressions as strided
families (block 0 of every open chunk; the other blocks, chunk by chunk; the open chunks' chaining
compressions; the parents', children first). Two sides emitted over one skeleton from one `Ix.cv`
read the same chaining value words: their openings are a pair (`emit_pair`, `Blake3.Tree.Pair`),
so a change hashes only its open chunks (each from its first changed block), the parents above
them and the root on each side.

`Skel.graft` closes the rightmost chunk of a skeleton: the opening a trace holds then has a closed
rightmost node of one chunk whose value its eight words hold (`side_lastClosed`), and
`Blake3.Tree.graft_spec` puts another opening's rightmost chunk in its place.

`sideRows_sound`: on every trace satisfying the rows and the compression instances, the opening
the trace holds (`Res.tree`: the open chunks' bytes, the closed values) has the image's shape
(`Tree.Fits`) and an output whose lattice hash the accumulator moved by, and the words `Res.tl`
hold its rightmost chunk's chaining value. What that output binds is `Blake3.Tree.root_binds` and
`Solana.Root`.
-/

namespace PanZk.Solana.TreeSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u u_ofNat wd)
open PanZk.Solana.Blake3
open PanZk.Solana.Blake3Arx (inst InstSat)
open PanZk.Solana.LatticeSlab
open PanZk.Solana.LatticePack (coordOf PInstSat)

set_option autoImplicit false

/-! ## Skeletons -/

/-- The shape of an opening: chunks, parents, closed subtrees and chunks given from block `k`. -/
inductive Skel where
  | chunk
  | join (l r : Skel)
  | closed
  | part (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The skeleton over `n` chunks from chunk `a` opening the chunks `isOpen` holds: a subtree with
no open chunk is closed, and an open chunk `j` with `pf j ≠ 0` is given from its block `pf j`. -/
def Skel.of (isOpen : Nat → Bool) (pf : Nat → Nat) (n a : Nat) : Skel :=
  if (List.range n).any (fun j => isOpen (a + j)) then
    if h : n ≤ 1 then (if pf a = 0 then .chunk else .part (pf a))
    else
      have := splitAt_lt (n := n) (by omega)
      have := splitAt_pos n
      .join (Skel.of isOpen pf (splitAt n) a) (Skel.of isOpen pf (n - splitAt n) (a + splitAt n))
  else .closed
termination_by n

/-- `Skel.of` from its leaves up: it asks once about each chunk, where `Skel.of` asks again at every
level above it. What runs (`Skel.of_eq_up`). -/
def Skel.up (isOpen : Nat → Bool) (pf : Nat → Nat) (n a : Nat) : Skel :=
  if h : n ≤ 1 then
    if n = 1 && isOpen a then (if pf a = 0 then .chunk else .part (pf a)) else .closed
  else
    have := splitAt_lt (n := n) (by omega)
    have := splitAt_pos n
    match Skel.up isOpen pf (splitAt n) a, Skel.up isOpen pf (n - splitAt n) (a + splitAt n) with
    | .closed, .closed => .closed
    | l, r => .join l r
termination_by n

theorem Skel.of_closed (isOpen : Nat → Bool) (pf : Nat → Nat) (n a : Nat) :
    Skel.of isOpen pf n a = .closed ↔ (List.range n).any (fun j => isOpen (a + j)) = false := by
  rw [Skel.of]
  split
  · next h =>
    simp only [h, Bool.true_eq_false, iff_false]
    split
    · split <;> exact Skel.noConfusion
    · exact Skel.noConfusion
  · next h => simpa using h

theorem Skel.of_up (isOpen : Nat → Bool) (pf : Nat → Nat) : ∀ n a, Skel.of isOpen pf n a = Skel.up isOpen pf n a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a
  rw [Skel.up]
  split
  · next h =>
    rw [Skel.of]
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp
    · cases ho : isOpen a <;> simp [ho]
  · next h =>
    have lt := splitAt_lt (n := n) (by omega)
    have pos := splitAt_pos n
    rw [← ih _ lt, ← ih _ (by omega)]
    split
    · next hl hr =>
      rw [Skel.of_closed] at hl hr ⊢
      simp only [List.any_eq_false, List.mem_range] at hl hr ⊢
      intro j hj
      by_cases c : j < splitAt n
      · exact hl j c
      · have := hr (j - splitAt n) (by omega)
        rwa [show a + splitAt n + (j - splitAt n) = a + j by omega] at this
    · next ne =>
      rw [Skel.of]
      split
      · rfl
      · next none =>
        exfalso
        simp only [Bool.not_eq_true, List.any_eq_false, List.mem_range] at none
        refine ne ((Skel.of_closed _ _ _ _).2 ?_) ((Skel.of_closed _ _ _ _).2 ?_)
        · simp only [List.any_eq_false, List.mem_range]
          exact fun j hj => by simp [none j (by omega)]
        · simp only [List.any_eq_false, List.mem_range]
          intro j hj
          simp [Nat.add_assoc, none (splitAt n + j) (by omega)]

@[csimp] theorem Skel.of_eq_up : @Skel.of = @Skel.up := by
  funext isOpen pf n a
  exact Skel.of_up isOpen pf n a

/-- A skeleton depends on what is asked of its own chunks. -/
theorem Skel.of_congr {isOpen isOpen' : Nat → Bool} {pf pf' : Nat → Nat} : ∀ n a,
    (∀ j, a ≤ j → j < a + n → isOpen j = isOpen' j ∧ pf j = pf' j) →
    Skel.of isOpen pf n a = Skel.of isOpen' pf' n a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a h
  rw [Skel.of_up, Skel.of_up]
  by_cases two : n ≤ 1
  · unfold Skel.up
    simp only [two, ↓reduceDIte]
    by_cases one : n = 1
    · subst one
      rw [(h a (by omega) (by omega)).1, (h a (by omega) (by omega)).2]
    · simp [one]
  · unfold Skel.up
    simp only [two, ↓reduceDIte]
    have lt := splitAt_lt (n := n) (by omega)
    have pos := splitAt_pos n
    simp only [← Skel.of_up]
    rw [ih _ lt a fun j lo hi => h j lo (by omega),
      ih _ (by omega) (a + splitAt n) fun j lo hi => h j (by omega) (by omega)]

/-- `S` splits `n` chunks from chunk `a` of an image of `len` bytes as `Blake3.node` does, and a
chunk given from block `k ≥ 1` has more than `k` blocks. -/
def Skel.Fits (len : Nat) : Skel → Nat → Nat → Prop
  | .chunk, n, _ => n = 1
  | .join l r, n, a => 2 ≤ n ∧ l.Fits len (splitAt n) a ∧ r.Fits len (n - splitAt n) (a + splitAt n)
  | .closed, n, _ => 1 ≤ n
  | .part k, n, a => n = 1 ∧ 1 ≤ k ∧ 64 * k < chunkSize len a

/-- The rightmost chunk is open from its first block. -/
def Skel.Spine : Skel → Prop
  | .chunk => True
  | .join _ r => r.Spine
  | .closed => False
  | .part _ => False

/-- The skeleton with its rightmost chunk closed. -/
def Skel.graft : Skel → Skel
  | .join l r => .join l r.graft
  | .chunk => .closed
  | s => s

theorem Skel.of_fits (isOpen : Nat → Bool) (pf : Nat → Nat) (len : Nat)
    (hpf : ∀ j, pf j ≠ 0 → 64 * pf j < chunkSize len j) :
    ∀ n a, 1 ≤ n → (Skel.of isOpen pf n a).Fits len n a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a hn
  rw [Skel.of]
  split
  · split
    · split
      · show n = 1; omega
      · rename_i h0
        exact ⟨by omega, by omega, hpf a h0⟩
    · have klt := splitAt_lt (n := n) (by omega)
      have kpos := splitAt_pos n
      exact ⟨by omega, ih _ klt _ kpos, ih _ (by omega) _ (by omega)⟩
  · exact hn

theorem Skel.of_spine (isOpen : Nat → Bool) (pf : Nat → Nat) : ∀ n a, 1 ≤ n → isOpen (a + n - 1) = true →
    pf (a + n - 1) = 0 → (Skel.of isOpen pf n a).Spine := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a hn last p0
  rw [Skel.of]
  have any : (List.range n).any (fun j => isOpen (a + j)) = true :=
    List.any_eq_true.2 ⟨n - 1, List.mem_range.2 (by omega), by rw [← Nat.add_sub_assoc hn]; exact last⟩
  simp only [any, ↓reduceIte]
  split
  · rw [show a = a + n - 1 by omega, p0]; trivial
  · have klt := splitAt_lt (n := n) (by omega)
    have e : a + splitAt n + (n - splitAt n) - 1 = a + n - 1 := by omega
    exact ih _ (by have := splitAt_pos n; omega) _ (by omega) (by rw [e]; exact last) (by rw [e]; exact p0)

theorem Skel.of_root (isOpen : Nat → Bool) (pf : Nat → Nat) (n : Nat) (hn : 1 ≤ n)
    (last : isOpen (n - 1) = true) (p0 : pf (n - 1) = 0) : Skel.of isOpen pf n 0 ≠ .closed := by
  have := Skel.of_spine isOpen pf n 0 hn (by simpa using last) (by simpa using p0)
  intro e; rw [e] at this; exact this

theorem Skel.graft_fits (len : Nat) : ∀ (S : Skel) (n a : Nat), S.Fits len n a → S.graft.Fits len n a
  | .join l r, n, a, f => ⟨f.1, f.2.1, Skel.graft_fits len r _ _ f.2.2⟩
  | .chunk, n, _, f => by show 1 ≤ n; simp only [Skel.Fits] at f; omega
  | .closed, _, _, f => f
  | .part _, _, _, f => f

theorem Skel.graft_join {S : Skel} {len n a : Nat} (f : S.Fits len n a) (two : 2 ≤ n) (s : S.Spine) :
    S.graft ≠ .closed := by
  cases S with
  | join l r => simp [Skel.graft]
  | chunk => simp only [Skel.Fits] at f; omega
  | closed => exact s.elim
  | part _ => exact s.elim

/-! ## Laying an opening out

An opening's compressions are placed by kind (`Lay`), so the compressions of one kind are strided
families: open chunk `k` (in chunk order) has its image words from `img + 256 k`, its counter word
at `ctr + k`, block `j`'s output at `out + 256 k + 16 j` and its chaining compression after its
blocks (`out + 256 k + 240` for a chunk of 1024 bytes); the chunks given from a block follow one
another from `pimg` and `pout`, block by block, with their counter words from `pctr`; open parent
`p` (children first) has its chaining compression at `par + 16 p`. Every node but the root of the
opening compresses its own output for its chaining value. `Res.insts` lists them by kind: block 0
of every open chunk, the other blocks chunk by chunk, the open chunks' chaining compressions, the
parents'. -/

/-- A node's words: a chaining value, or (the root of an opening) an output. -/
inductive Loc where
  | cv (c : Fin 8 → Nat)
  | out (o : OutLoc)

/-- The chaining value words of a node that is not the root. -/
def Loc.cvw : Loc → Fin 8 → Nat
  | .cv c => c
  | .out _ => fun _ => 0

/-- Where an opening's compressions and words go (module docs). -/
structure Lay where
  par : Nat
  out : Nat
  img : Nat
  ctr : Nat
  pout : Nat
  pimg : Nat
  pctr : Nat

/-- How far a laying out has come: open chunks `k`, chunks given from a block `m` and their blocks
`q`, open parents `p`, and the next chaining value word `cv`. -/
structure Ix where
  k : Nat
  m : Nat
  q : Nat
  p : Nat
  cv : Nat
  deriving DecidableEq, Repr

/-- What laying out a subtree gives: its words, AND rows, compressions by kind, how far the laying
out has come, every open chunk with its first word, every chunk given from a block with that block
and its first word, the first of the eight words holding its rightmost chunk's chaining value, and
the opening a trace holds there. -/
structure Res where
  loc : Loc
  rows : List SlabAndRow
  first : List (List Nat × List Nat)
  inner : List (List Nat × List Nat)
  finals : List (List Nat × List Nat)
  parents : List (List Nat × List Nat)
  next : Ix
  chunks : List (Nat × Nat)
  parts : List (Nat × Nat × Nat)
  tl : Nat
  tree : (Nat → BitVec 64) → Tree

/-- The compressions, in the order the circuit runs them. -/
def Res.insts (r : Res) : List (List Nat × List Nat) := r.first ++ r.inner ++ r.finals ++ r.parents

theorem mem_insts {r : Res} {x : List Nat × List Nat} :
    x ∈ r.insts ↔ x ∈ r.first ∨ x ∈ r.inner ∨ x ∈ r.finals ∨ x ∈ r.parents := by
  simp [Res.insts]

/-- The chaining value eight words hold. -/
def cvWords (c : Nat) (w : Nat → BitVec 64) : W8 := Vector.ofFn fun i => u (w (c + i.val))

/-- The parent over two children's chaining values. -/
def parentAt (cb : Nat) (l r : Fin 8 → Nat) : OutLoc :=
  ⟨ivCv cb, fun i => if h : i.val < 8 then l ⟨i.val, h⟩ else r ⟨i.val - 8, by omega⟩, cb, 64, parentFlag⟩

/-- The subtree of skeleton `S` over `n` chunks from chunk `a` of an image of `len` bytes, with
constants at `cb`, placed by `L` from `ix`; `top` for the root of the opening. -/
def emit (cb len : Nat) (L : Lay) : Skel → Bool → Nat → Nat → Ix → Res
  | .closed, _, _, _, ix =>
    ⟨.cv (fun i => ix.cv + i.val), [], [], [], [], [], { ix with cv := ix.cv + 8 }, [], [], ix.cv,
      fun w => .closed (cvWords ix.cv w)⟩
  | .chunk, top, _, a, ix =>
    let ib := L.img + 256 * ix.k
    let ob := L.out + 256 * ix.k
    let c := chunkEmit cb (L.ctr + ix.k) (ivCv cb) true (chunkShape cb ib (chunkSize len a) 0) ⟨[], ob⟩
    let cw := ob + compWords * (blockCount (chunkSize len a) - 1)
    ⟨if top then .out c.1 else .cv (fun i => cw + i.val),
      maskRows ib (chunkSize len a) ++ [SlabAndRow.eqLin (wd (L.ctr + ix.k)) (SlabLin.const (BitVec.ofNat 64 a))],
      c.2.insts.take 1, c.2.insts.drop 1, if top then [] else [chainInst cb c.1 cw], [],
      { ix with k := ix.k + 1 }, [(a, ib)], [], cw, fun w => .chunk (imageOf w ib (chunkSize len a))⟩
  | .part j, top, _, a, ix =>
    let sz := chunkSize len a - 64 * j
    let ib := L.pimg + compWords * ix.q
    let ob := L.pout + compWords * ix.q
    let c := chunkEmit cb (L.pctr + ix.m) (fun i => ix.cv + i.val) false (chunkShape cb ib sz 0) ⟨[], ob⟩
    let cw := ob + compWords * (blockCount sz - 1)
    ⟨if top then .out c.1 else .cv (fun i => cw + i.val),
      maskRows ib sz ++ [SlabAndRow.eqLin (wd (L.pctr + ix.m)) (SlabLin.const (BitVec.ofNat 64 a))],
      [], c.2.insts, if top then [] else [chainInst cb c.1 cw], [],
      { ix with m := ix.m + 1, q := ix.q + blockCount sz, cv := ix.cv + 8 }, [], [(a, j, ib)], cw,
      fun w => .part (cvWords ix.cv w) j (imageOf w ib sz)⟩
  | .join l r, top, n, a, ix =>
    let lr := emit cb len L l false (splitAt n) a ix
    let rr := emit cb len L r false (n - splitAt n) (a + splitAt n) lr.next
    let o := parentAt cb lr.loc.cvw rr.loc.cvw
    ⟨if top then .out o else .cv (fun i => L.par + compWords * rr.next.p + i.val), lr.rows ++ rr.rows,
      lr.first ++ rr.first, lr.inner ++ rr.inner, lr.finals ++ rr.finals,
      lr.parents ++ rr.parents ++ (if top then [] else [chainInst cb o (L.par + compWords * rr.next.p)]),
      if top then rr.next else { rr.next with p := rr.next.p + 1 }, lr.chunks ++ rr.chunks,
      lr.parts ++ rr.parts, rr.tl, fun w => .join (lr.tree w) (rr.tree w)⟩

theorem emit_cv (cb len : Nat) (L : Lay) (S : Skel) (n a : Nat) (ix : Ix) :
    (emit cb len L S false n a ix).loc = .cv (emit cb len L S false n a ix).loc.cvw := by
  cases S <;> rfl

/-! ## Two sides over one skeleton -/

/-- How far a laying out comes does not depend on where it lays its words. -/
theorem emit_next (cb cb' len : Nat) (L L' : Lay) : ∀ (S : Skel) (top : Bool) (n a : Nat) (ix : Ix),
    (emit cb len L S top n a ix).next = (emit cb' len L' S top n a ix).next
  | .closed, _, _, _, _ => rfl
  | .chunk, _, _, _, _ => rfl
  | .part _, _, _, _, _ => rfl
  | .join l r, top, n, a, ix => by
    simp only [emit]
    rw [emit_next cb cb' len L L' l false _ _ ix, emit_next cb cb' len L L' r false _ _ _]

/-- **Two sides over one skeleton from one `ix` are a pair opening**: they share every closed
chaining value and the claimed value of every chunk given from a block. -/
theorem emit_pair (w : Nat → BitVec 64) (cb cb' len : Nat) (L L' : Lay) :
    ∀ (S : Skel) (top : Bool) (n a : Nat) (ix : Ix),
    Tree.Pair ((emit cb len L S top n a ix).tree w) ((emit cb' len L' S top n a ix).tree w)
  | .closed, _, _, _, _ => rfl
  | .chunk, _, _, _, _ => trivial
  | .part _, _, _, _, _ => ⟨rfl, rfl, by simp [emit, imageOf_length]⟩
  | .join l r, top, n, a, ix => by
    simp only [emit]
    refine ⟨emit_pair w cb cb' len L L' l false _ _ ix, ?_⟩
    rw [emit_next cb cb' len L L' l false _ _ ix]
    exact emit_pair w cb cb' len L L' r false _ _ _

theorem emit_spine (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) :
    ∀ (S : Skel) (top : Bool) (n a : Nat) (ix : Ix), S.Spine → ((emit cb len L S top n a ix).tree w).Spine
  | .closed, _, _, _, _, h => h.elim
  | .part _, _, _, _, _, h => h.elim
  | .chunk, _, _, _, _, _ => trivial
  | .join _ r, _, _, _, _, h => emit_spine w cb len L r false _ _ _ h

/-- The opening laid out over a skeleton with its rightmost chunk closed has a closed rightmost
node of one chunk, whose value the words `Res.tl` hold. -/
theorem emit_lastClosed (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) :
    ∀ (S : Skel) (top : Bool) (n a : Nat) (ix : Ix), S.Spine → S.Fits len n a →
    ((emit cb len L S.graft top n a ix).tree w).lastClosed n = some (cvWords (emit cb len L S.graft top n a ix).tl w)
  | .closed, _, _, _, _, h, _ => h.elim
  | .part _, _, _, _, _, h, _ => h.elim
  | .chunk, _, n, _, _, _, f => by
    simp only [Skel.Fits] at f
    subst f
    simp [Skel.graft, emit, Tree.lastClosed]
  | .join _ r, _, n, a, ix, h, f => by
    simp only [Skel.graft, emit, Tree.lastClosed]
    exact emit_lastClosed w cb len L r false _ _ _ h f.2.2

/-! ## What a satisfying trace holds -/

/-- The words at `loc` carry the opening `t` of `n` chunks from chunk `a`: a chaining value, or
the root's output. -/
def LocInv (w : Nat → BitVec 64) : Loc → Tree → Nat → Nat → Prop
  | .cv c, t, n, a => CvInv w c (t.chain n a)
  | .out o, t, n, a => ∃ x, t.out n a = some x ∧ OutInv w o x

theorem chunkSize_pos {len a : Nat} (hl : 0 < len) (ha : a < chunks len) : 0 < chunkSize len a := by
  unfold chunkSize chunks at *; split at ha <;> omega

theorem chunkSize_le (len a : Nat) : chunkSize len a ≤ 1024 := Nat.min_le_left _ _

/-- One chunk's blocks from the words `cvl`: its words carry the output of the bytes its image words
hold, chained from the value `cvl` holds (from the chunk start when `first`). -/
theorem leaf_sound (w : Nat → BitVec 64) (cb ib ctr ob sz a : Nat) (k : Consts w cb) (cvl : Fin 8 → Nat)
    (cvs : W8) (hcv : CvInv w cvl cvs) (first : Bool) (pos : 0 < sz)
    (le : sz ≤ 1024) (ha : a < 2 ^ 32)
    (hmask : ∀ r ∈ maskRows ib sz, r.Sat w)
    (hctr : u (w ctr) = UInt32.ofNat a)
    (h : ∀ x ∈ (chunkEmit cb ctr cvl first (chunkShape cb ib sz 0) ⟨[], ob⟩).2.insts, InstSat w x) :
    OutInv w (chunkEmit cb ctr cvl first (chunkShape cb ib sz 0) ⟨[], ob⟩).1
      (chunkOut cvs first a (pieces 63 (imageOf w ib sz))) := by
  let chunk := imageOf w ib sz
  have clen : chunk.length = sz := imageOf_length w ib sz
  let blocks := (List.range (blockCount (chunkLen sz 0))).map fun j =>
    ((fun i : Fin 16 => wordLoc cb ib sz (16 * (16 * 0 + j) + i.val)),
      min 64 (sz - 64 * (16 * 0 + j)), (chunk.drop (64 * (16 * 0 + j))).take 64)
  have shape : chunkShape cb ib sz 0 = blocks.map fun x => (x.1, x.2.1) := by
    simp [chunkShape, blocks, List.map_map, Function.comp_def]
  have ok : ∀ x ∈ blocks, BlockOk w x := by
    intro x hx'
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx'
    exact blocks_ok w cb ib sz k hmask (16 * 0 + j)
  have pcs : blocks.map (fun x => x.2.2) = pieces 63 chunk := by
    rw [pieces_eq 63 chunk (by omega), clen]
    have cnt : blockCount (chunkLen sz 0) = (sz + 63) / (63 + 1) := by
      unfold blockCount chunkLen; rw [Nat.mul_zero, Nat.sub_zero, Nat.min_eq_right le]
    simp only [blocks, List.map_map, Function.comp_def, cnt]
    apply List.map_congr_left
    intro j _
    simp
  rw [shape] at h ⊢
  have hc := chunkEmit_sound w cb ctr a k hctr ha blocks ok cvl cvs hcv first ⟨[], ob⟩ h
  rw [pcs] at hc
  obtain ⟨hcv, hm, hl, hf, hctr', hloc, hle⟩ := hc
  obtain ⟨f, hff⟩ := chunkEmit_flags cb ctr cvl first (blocks.map fun x => (x.1, x.2.1)) ⟨[], ob⟩
  have fl := startFlag_lt f
  show OutInv w _ (chunkOut cvs first a (pieces 63 chunk))
  refine ⟨hcv, hm, by rw [hloc, hctr']; exact hctr, by rw [hctr']; exact ha, hl, hf, hle, ?_, ?_⟩
  · rw [hff]; exact fl.2.2
  · rw [hff]; exact fl.1

/-- A node's output carried at `o`, as the root's output or compressed at `m` for its chaining
value. -/
theorem locInv_of (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb) (top : Bool) (t : Tree) (n a : Nat)
    (o : OutLoc) (x : Output) (hx : t.out n a = some x) (inv : OutInv w o x) (m : Nat)
    (hc : top = false → InstSat w (chainInst cb o m)) :
    LocInv w (if top then .out o else .cv (fun i => m + i.val)) t n a := by
  cases top
  · have := chainInst_sound w cb k o x inv m (hc rfl)
    intro i
    rw [Tree.chain_of_out hx]
    exact this i
  · exact ⟨x, hx, inv⟩

/-- A leaf node's last-chunk value: the chaining value its words carry. -/
theorem leaf_last (w : Nat → BitVec 64) (t : Tree) (a m : Nat) (top : Bool) (o : OutLoc) (ht : top = false ∨ 2 ≤ 1)
    (li : LocInv w (if top then .out o else .cv (fun i => m + i.val)) t 1 a)
    (hleaf : ∀ v, t.lastCv 1 a = some v → v = t.chain 1 a) :
    ∀ v, t.lastCv 1 a = some v → CvInv w (fun i => m + i.val) v := by
  intro v hv
  have : top = false := ht.resolve_right (by omega)
  subst this
  rw [hleaf v hv]
  exact li

/-- **A laid-out subtree carries the opening the trace holds.** On every trace satisfying its rows
and compressions, the opening `Res.tree` has the image's shape, the subtree's words carry its
chaining value, or its output at the root of the opening, and (below the root, or over more than
one chunk) the words `Res.tl` carry its rightmost chunk's chaining value. -/
theorem emit_sound (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) (k : Consts w cb) (hl : 0 < len)
    (hc : chunks len ≤ 2 ^ 32) : ∀ (S : Skel) (top : Bool) (n a : Nat) (ix : Ix), S.Fits len n a →
    a + n ≤ chunks len →
    (∀ r ∈ (emit cb len L S top n a ix).rows, r.Sat w) →
    (∀ x ∈ (emit cb len L S top n a ix).insts, InstSat w x) →
    LocInv w (emit cb len L S top n a ix).loc ((emit cb len L S top n a ix).tree w) n a ∧
      ((emit cb len L S top n a ix).tree w).Fits len n a ∧
      ((top = false ∨ 2 ≤ n) → ∀ v, ((emit cb len L S top n a ix).tree w).lastCv n a = some v →
        CvInv w (fun i => (emit cb len L S top n a ix).tl + i.val) v)
  | .closed, _, n, a, ix, f, _, _, _ => by
    refine ⟨fun i => ?_, f, fun _ v hv => ?_⟩
    · simp [emit, Tree.chain, cvWords]
    · simp only [emit, Tree.lastCv, Tree.chain] at hv ⊢
      split at hv
      · simp only [Option.some.injEq] at hv
        subst hv
        intro i; simp [cvWords]
      · cases hv
  | .chunk, top, n, a, ix, f, ha, hr, hi => by
    simp only [Skel.Fits] at f
    subst f
    simp only [emit, List.mem_append, List.mem_singleton] at hr ⊢
    have ctr : u (w (L.ctr + ix.k)) = UInt32.ofNat a := by
      have := eq_u (hr _ (.inr rfl))
      rw [this, eval_const, u_ofNat]
    have leaf := leaf_sound w cb (L.img + 256 * ix.k) (L.ctr + ix.k) (L.out + 256 * ix.k) (chunkSize len a) a k
      (ivCv cb) iv (fun i => k.ivFull i) true
      (chunkSize_pos hl (by omega)) (chunkSize_le len a) (by omega) (fun r h => hr r (.inl h)) ctr
      (fun x hx => by
        rw [← List.take_append_drop 1 (chunkEmit _ _ _ _ _ _).2.insts, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hi x (mem_insts.2 (.inl hx))
        · exact hi x (mem_insts.2 (.inr (.inl hx))))
    have li := locInv_of w cb k top (.chunk (imageOf w (L.img + 256 * ix.k) (chunkSize len a))) 1 a _ _ rfl leaf
      (L.out + 256 * ix.k + compWords * (blockCount (chunkSize len a) - 1)) (fun e => hi _ (mem_insts.2 (.inr (.inr (.inl (by subst e; simp [emit]))))))
    exact ⟨li, ⟨rfl, imageOf_length _ _ _⟩, fun ht => leaf_last w _ a _ top _ ht li (fun v hv => by
      simp only [Tree.lastCv, ↓reduceIte, Option.some.injEq] at hv; exact hv.symm)⟩
  | .part j, top, n, a, ix, f, ha, hr, hi => by
    obtain ⟨n1, hj, hjs⟩ := f
    subst n1
    simp only [emit, List.mem_append, List.mem_singleton] at hr ⊢
    have ctr : u (w (L.pctr + ix.m)) = UInt32.ofNat a := by
      have := eq_u (hr _ (.inr rfl))
      rw [this, eval_const, u_ofNat]
    have leaf := leaf_sound w cb (L.pimg + compWords * ix.q) (L.pctr + ix.m) (L.pout + compWords * ix.q)
      (chunkSize len a - 64 * j) a k (fun i => ix.cv + i.val) (cvWords ix.cv w)
      (fun i => by simp [cvWords]) false (by omega) (by have := chunkSize_le len a; omega) (by omega)
      (fun r h => hr r (.inl h)) ctr
      (fun x hx => hi x (mem_insts.2 (.inr (.inl (by simpa [emit] using hx)))))
    have li := locInv_of w cb k top (.part (cvWords ix.cv w) j
        (imageOf w (L.pimg + compWords * ix.q) (chunkSize len a - 64 * j))) 1 a _ _ rfl leaf
      (L.pout + compWords * ix.q + compWords * (blockCount (chunkSize len a - 64 * j) - 1)) (fun e => hi _ (mem_insts.2 (.inr (.inr (.inl (by subst e; simp [emit]))))))
    exact ⟨li, ⟨rfl, hj, hjs, imageOf_length _ _ _⟩, fun ht => leaf_last w _ a _ top _ ht li (fun v hv => by
      simp only [Tree.lastCv, ↓reduceIte, Option.some.injEq] at hv; exact hv.symm)⟩
  | .join l r, top, n, a, ix, f, ha, hr, hi => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    have kpos := splitAt_pos n
    simp only [emit, List.mem_append] at hr ⊢
    have il := emit_sound w cb len L k hl hc l false (splitAt n) a ix fl (by omega)
      (fun x h => hr x (.inl h)) (fun x h => hi x (by
        rcases mem_insts.1 h with h | h | h | h
        · exact mem_insts.2 (.inl (List.mem_append_left _ h))
        · exact mem_insts.2 (.inr (.inl (List.mem_append_left _ h)))
        · exact mem_insts.2 (.inr (.inr (.inl (List.mem_append_left _ h))))
        · exact mem_insts.2 (.inr (.inr (.inr (List.mem_append_left _ (List.mem_append_left _ h)))))))
    have ir := emit_sound w cb len L k hl hc r false (n - splitAt n) (a + splitAt n) _ fr (by omega)
      (fun x h => hr x (.inr h)) (fun x h => hi x (by
        rcases mem_insts.1 h with h | h | h | h
        · exact mem_insts.2 (.inl (List.mem_append_right _ h))
        · exact mem_insts.2 (.inr (.inl (List.mem_append_right _ h)))
        · exact mem_insts.2 (.inr (.inr (.inl (List.mem_append_right _ h))))
        · exact mem_insts.2 (.inr (.inr (.inr (List.mem_append_left _ (List.mem_append_right _ h)))))))
    rw [emit_cv] at il ir
    have own : top = false → InstSat w (chainInst cb (parentAt cb
        (emit cb len L l false (splitAt n) a ix).loc.cvw
        (emit cb len L r false (n - splitAt n) (a + splitAt n) (emit cb len L l false (splitAt n) a ix).next).loc.cvw)
        (L.par + compWords * (emit cb len L r false (n - splitAt n) (a + splitAt n)
          (emit cb len L l false (splitAt n) a ix).next).next.p)) := fun e =>
      hi _ (mem_insts.2 (.inr (.inr (.inr (List.mem_append_right _ (by subst e; simp [emit]))))))
    have tail := ir.2.2 (.inl rfl)
    generalize emit cb len L l false (splitAt n) a ix = lr at *
    generalize emit cb len L r false (n - splitAt n) (a + splitAt n) lr.next = rr at *
    have cl : CvInv w _ _ := il.1
    have cr : CvInv w _ _ := ir.1
    have z := k.small 0 (by decide)
    simp only [Nat.add_zero] at z
    have inv : OutInv w (parentAt cb lr.loc.cvw rr.loc.cvw)
        (parentOutput ((lr.tree w).chain (splitAt n) a)
          ((rr.tree w).chain (n - splitAt n) (a + splitAt n))) := by
      refine ⟨fun i => k.ivFull i, fun i => ?_, z, show 0 < 2 ^ 32 by decide, rfl, rfl,
        show (64 : UInt32).toNat ≤ 64 by decide, show parentFlag.toNat < constCount by decide,
        show (parentFlag ||| rootFlag).toNat < constCount by decide⟩
      simp only [parentAt, parentOutput]
      by_cases lo : i.val < 8
      · simp only [lo, ↓reduceDIte]
        rw [cl ⟨i.val, lo⟩]
        exact (Vector.getElem_append_left lo).symm
      · simp only [lo, ↓reduceDIte]
        rw [cr ⟨i.val - 8, by omega⟩]
        exact (Vector.getElem_append_right (by omega) (by omega)).symm
    exact ⟨locInv_of w cb k top _ n a _ _ rfl inv _ own, ⟨two, il.2.1, ir.2.1⟩, fun _ v hv => tail v hv⟩

/-! ## Open chunks and their bytes -/

theorem emit_chunks (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) :
    ∀ (S : Skel) (top : Bool) (n a : Nat) (ix : Ix) (c ib : Nat),
    S.Fits len n a → (c, ib) ∈ (emit cb len L S top n a ix).chunks →
    ((emit cb len L S top n a ix).tree w).chunkAt n a c = some (imageOf w ib (chunkSize len c)) ∧
      a ≤ c ∧ c < a + n
  | .closed, _, _, _, _, _, _, _, h => by simp [emit] at h
  | .part _, _, _, _, _, _, _, _, h => by simp [emit] at h
  | .chunk, _, n, a, ix, c, ib, f, h => by
    simp only [Skel.Fits] at f
    simp only [emit, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [emit, Tree.chunkAt], Nat.le_refl _, by omega⟩
  | .join l r, _, n, a, ix, c, ib, f, h => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    simp only [emit, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨e, lo, hi⟩ := emit_chunks w cb len L l false _ a ix c ib fl h
      refine ⟨?_, lo, by omega⟩
      simp only [Tree.chunkAt, hi, ↓reduceIte]; exact e
    · obtain ⟨e, lo, hi⟩ := emit_chunks w cb len L r false _ _ _ c ib fr h
      refine ⟨?_, by omega, by omega⟩
      simp only [Tree.chunkAt, show ¬ c < a + splitAt n by omega, ↓reduceIte]; exact e

/-- Every open chunk of a skeleton not given from a block is laid out. -/
theorem emit_has (cb len : Nat) (L : Lay) (isOpen : Nat → Bool) (pf : Nat → Nat) :
    ∀ (n : Nat) (top : Bool) (a : Nat) (ix : Ix) (c : Nat),
    a ≤ c → c < a + n → isOpen c = true → pf c = 0 →
    ∃ ib, (c, ib) ∈ (emit cb len L (Skel.of isOpen pf n a) top n a ix).chunks := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro top a ix c lo hi oc p0
  have any : (List.range n).any (fun j => isOpen (a + j)) = true :=
    List.any_eq_true.2 ⟨c - a, List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' lo]; exact oc⟩
  rw [Skel.of]
  simp only [any, ↓reduceIte]
  split
  · have ca : c = a := by omega
    subst ca
    simp only [p0, ↓reduceIte]
    refine ⟨L.img + 256 * ix.k, ?_⟩
    simp [emit]
  · have klt := splitAt_lt (n := n) (by omega)
    have kpos := splitAt_pos n
    simp only [emit, List.mem_append]
    by_cases h : c < a + splitAt n
    · obtain ⟨ib, m⟩ := ih _ klt false a ix c lo h oc p0
      exact ⟨ib, .inl m⟩
    · obtain ⟨ib, m⟩ := ih (n - splitAt n) (by omega) false (a + splitAt n) _ c (by omega) (by omega) oc p0
      exact ⟨ib, .inr m⟩

/-- The first word of the open chunk `c` among laid-out chunks. -/
def chunkBase (cs : List (Nat × Nat)) (c : Nat) : Nat := ((cs.find? (·.1 == c)).map (·.2)).getD 0

theorem chunkBase_mem {cs : List (Nat × Nat)} {c : Nat} (h : ∃ ib, (c, ib) ∈ cs) :
    (c, chunkBase cs c) ∈ cs := by
  obtain ⟨ib, m⟩ := h
  have some : (cs.find? (·.1 == c)).isSome := List.find?_isSome.2 ⟨(c, ib), m, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 some
  have e : x.1 = c := by simpa using List.find?_some hx
  have mem := List.mem_of_find?_eq_some hx
  simp only [chunkBase, hx, Option.map_some, Option.getD_some]
  rw [← e]
  exact mem

/-- Byte `q` of the opening a trace holds, when its chunk is open: the byte its chunk's words
hold. -/
theorem emit_byte (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) (S : Skel) (top : Bool) (n : Nat) (ix : Ix)
    (q : Nat) (f : S.Fits len n 0) (hq : q < len)
    (m : (q / 1024, chunkBase (emit cb len L S top n 0 ix).chunks (q / 1024)) ∈ (emit cb len L S top n 0 ix).chunks) :
    ((emit cb len L S top n 0 ix).tree w).byteAt n 0 q =
      some (UInt8.ofNat (PanZk.Solana.BankStep.imgByte w
        (chunkBase (emit cb len L S top n 0 ix).chunks (q / 1024)) (q % 1024))) := by
  obtain ⟨e, _, _⟩ := emit_chunks w cb len L S top n 0 ix _ _ f m
  unfold Tree.byteAt
  rw [e, Option.bind_some]
  exact PanZk.Solana.BankStep.imageOf_getElem w _ _ _ (by unfold chunkSize; omega)

/-! ## One side: an image by its opening, added to an accumulator -/

/-- The output words of the root of an opening (a closed root has none). -/
def Loc.outLoc : Loc → OutLoc
  | .out o => o
  | .cv _ => ⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩

theorem emit_out (cb len : Nat) (L : Lay) : ∀ (S : Skel) (n a : Nat) (ix : Ix), S ≠ .closed →
    (emit cb len L S true n a ix).loc = .out (emit cb len L S true n a ix).loc.outLoc
  | .closed, _, _, _, h => absurd rfl h
  | .chunk, _, _, _, _ => rfl
  | .part _, _, _, _, _ => rfl
  | .join _ _, _, _, _, _ => rfl

/-- Open chunks of a skeleton, not given from a block. -/
def Skel.opens : Skel → Nat
  | .chunk => 1
  | .join l r => l.opens + r.opens
  | .closed => 0
  | .part _ => 0

/-- Open parents of a skeleton. -/
def Skel.joins : Skel → Nat
  | .chunk => 0
  | .join l r => l.joins + r.joins + 1
  | .closed => 0
  | .part _ => 0

/-- Chunks given from a block. -/
def Skel.partCount : Skel → Nat
  | .join l r => l.partCount + r.partCount
  | .part _ => 1
  | _ => 0

/-- The blocks hashed of the chunks given from a block, over `n` chunks from chunk `a` of an image
of `len` bytes. -/
def Skel.partBlocks (len : Nat) : Skel → Nat → Nat → Nat
  | .join l r, n, a => l.partBlocks len (splitAt n) a + r.partBlocks len (n - splitAt n) (a + splitAt n)
  | .part j, _, a => blockCount (chunkSize len a - 64 * j)
  | _, _, _ => 0

/-- Bytes of the last open chunk not given from a block (`0` when there is none). -/
def Skel.lastWhole (len : Nat) : Skel → Nat → Nat → Nat
  | .chunk, _, a => chunkSize len a
  | .join l r, n, a =>
    if r.opens = 0 then l.lastWhole len (splitAt n) a else r.lastWhole len (n - splitAt n) (a + splitAt n)
  | _, _, _ => 0

/-- The body of a side of `len` bytes from `b`: the open parents' chaining compressions but the
root's, the open chunks' blocks (`256` words a chunk, the last open chunk's blocks and chaining
compression after them), their image words (`256` a chunk, then the last one's `imageWords`), their
counters, then the chunks given from a block (their blocks' outputs, their image words, `16` words
a block each, and their counters; `sideAcc` after them). Its 13 packed root inputs and 256 packed
root output words are placed apart, from `rb` (`sidePack`, `sideRoot`): a bank step puts a new
side's there inside its after record. Every word is written once. -/
def sideLay (len : Nat) (S : Skel) (b : Nat) : Lay :=
  let last := S.lastWhole len (chunks len) 0
  let par := b
  let out := par + compWords * (S.joins - 1)
  let img := out + 256 * (S.opens - 1) + compWords * (blockCount last - (if S = .chunk then 1 else 0))
  let ctr := img + 256 * (S.opens - 1) + (if S.opens = 0 then 0 else imageWords last)
  let pout := ctr + S.opens
  let pimg := pout + compWords * S.partBlocks len (chunks len) 0
  ⟨par, out, img, ctr, pout, pimg, pimg + compWords * S.partBlocks len (chunks len) 0⟩

/-- Where a side starts laying out: nothing laid, closed chaining values from `cvb`. -/
def ixAt (cvb : Nat) : Ix := ⟨0, 0, 0, 0, cvb⟩

/-- The opening of an image of `len` bytes with skeleton `S`: its words from `b` (`sideLay`), the
shared constants at `cb`, closed chaining values from `cvb`. -/
def sideOf (len : Nat) (S : Skel) (cb cvb b : Nat) : Res :=
  emit cb len (sideLay len S b) S true (chunks len) 0 (ixAt cvb)

/-- Where the side's packed root inputs and root output words live, from `rb`, and its
accumulation words, after its body. -/
def sidePack (rb : Nat) : Nat := rb
def sideRoot (rb : Nat) : Nat := sidePack rb + 13
def sideAcc (len : Nat) (S : Skel) (b : Nat) : Nat := (sideLay len S b).pctr + S.partCount
/-- The first word after the side. -/
def sideEnd (len : Nat) (S : Skel) (b : Nat) : Nat := sideAcc len S b + 256

/-- The new accumulator of a side: its sum words. -/
def sideSumAcc (len : Nat) (S : Skel) (b : Nat) : Nat × Nat := LatticePack.laneSumAcc (sideAcc len S b)

/-- The AND rows of one side that are not the accumulation or the shared constants. -/
def sideFixed (len : Nat) (S : Skel) (cb cvb rb b : Nat) : List SlabAndRow :=
  let r := sideOf len S cb cvb b
  r.rows ++ packRows r.loc.outLoc (sidePack rb)

/-- Its accumulation into the accumulator `A` as one block (`LatticePack.laneBlock`). -/
def sideBlock (len : Nat) (S : Skel) (add : Bool) (A : Nat × Nat) (rb b : Nat) : UniformRowBlock :=
  LatticePack.laneBlock add A (sideRoot rb) (sideAcc len S b)

/-- The AND rows of one side added (`add`) to or subtracted from the accumulator `A`: the fixed
rows and the block's rows. -/
def sideRows (len : Nat) (S : Skel) (cb cvb : Nat) (add : Bool) (A : Nat × Nat) (rb b : Nat) :
    List SlabAndRow :=
  sideFixed len S cb cvb rb b ++ (sideBlock len S add A rb b).unrollAnd

/-- Its BLAKE3 compressions below the root, by kind. -/
def sideInsts (len : Nat) (S : Skel) (cb cvb b : Nat) : List (List Nat × List Nat) :=
  (sideOf len S cb cvb b).insts

/-- Its 32 packed root compressions: they read only the side's packed root inputs, wherever the
opening put the root output. -/
def sideRootInsts (cb rb : Nat) : List (List Nat × List Nat) := rootP cb (sidePack rb) (sideRoot rb)

/-- The layout check of one side: the compressions writing each of the body's two compression
regions read only words of that region an earlier one wrote, and all of them write every word of
the two regions once; the root's write the 256 words from
`sideRoot`; the open chunks' image words fill their region, and the chunks given from a block fill
theirs. -/
def sideLayOk (len : Nat) (S : Skel) : Bool :=
  let b := constWords + 269
  let L := sideLay len S b
  let r := sideOf len S 0 0 b
  let within (lo hi : Nat) := (sideInsts len S 0 0 b).filter fun x => x.2.all fun o => lo ≤ o && o < hi
  readsWritten (within L.par L.img) L.par L.img && readsWritten (within L.pout L.pimg) L.pout L.pimg &&
  ((sideInsts len S 0 0 b).flatMap (·.2)).mergeSort (· ≤ ·) ==
      List.range' L.par (L.img - L.par) ++ List.range' L.pout (L.pimg - L.pout) &&
    (sideRootInsts 0 constWords).flatMap (·.2) == List.range' (sideRoot constWords) 256 &&
    ((r.chunks.map fun (c, ib) => List.range' ib
      (if (c, ib) = r.chunks.getLast! then imageWords (chunkSize len c) else 256)).flatten.mergeSort (· ≤ ·)) ==
      List.range' L.img (L.ctr - L.img) &&
    ((r.parts.map fun (c, j, ib) => List.range' ib (compWords * blockCount (chunkSize len c - 64 * j))).flatten.mergeSort
      (· ≤ ·)) == List.range' L.pimg (L.pctr - L.pimg)

-- Openings of whole chunks, of chunks from a block, and with the rightmost chunk closed.
#guard [(6081, [0, 5], []), (20561, [3, 20], []), (131170, [7, 128], []), (3835, [3], []), (174, [0], []),
    (2048, [1], []), (1025, [1], []), (9000, List.range 9, []), (5000, [0, 1, 2, 3, 4], []),
    (3835, [0, 3], [(0, 5)]), (20561, [2, 3, 7, 20], [(2, 1), (7, 15)]), (131170, [0, 64, 128], [(0, 3), (64, 9)])].all
  fun (len, op, pf) =>
    let S := Skel.of (fun j => op.contains j) (fun j => (pf.lookup j).getD 0) (chunks len) 0
    sideLayOk len S && (chunks len ≤ 1 || sideLayOk len S.graft)

theorem side_spine (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cb cvb b : Nat) (h : S.Spine) :
    ((sideOf len S cb cvb b).tree w).Spine := emit_spine w _ _ _ S true _ _ _ h

/-- **Two sides of one length and skeleton from one `cvb` are a pair opening.** -/
theorem side_pair (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cb cvb b b' : Nat) :
    Tree.Pair ((sideOf len S cb cvb b).tree w) ((sideOf len S cb cvb b').tree w) :=
  emit_pair w _ _ _ _ _ S true _ _ _

theorem side_has (len : Nat) (isOpen : Nat → Bool) (pf : Nat → Nat) (cb cvb b c : Nat) (hc : c < chunks len)
    (oc : isOpen c = true) (p0 : pf c = 0) :
    ∃ ib, (c, ib) ∈ (sideOf len (Skel.of isOpen pf (chunks len) 0) cb cvb b).chunks :=
  emit_has _ _ _ isOpen pf _ true 0 _ c (Nat.zero_le _) (by omega) oc p0

theorem side_byte (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cb cvb b q : Nat) (f : S.Fits len (chunks len) 0)
    (hq : q < len) (m : (q / 1024, chunkBase (sideOf len S cb cvb b).chunks (q / 1024)) ∈ (sideOf len S cb cvb b).chunks) :
    ((sideOf len S cb cvb b).tree w).byteAt (chunks len) 0 q =
      some (UInt8.ofNat (PanZk.Solana.BankStep.imgByte w
        (chunkBase (sideOf len S cb cvb b).chunks (q / 1024)) (q % 1024))) :=
  emit_byte w _ _ _ S true _ _ q f hq m

/-- The side over a skeleton with its rightmost chunk closed: its rightmost node is a closed chunk
whose value the words `Res.tl` hold. -/
theorem side_lastClosed (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cb cvb b : Nat) (s : S.Spine)
    (f : S.Fits len (chunks len) 0) :
    ((sideOf len S.graft cb cvb b).tree w).lastClosed (chunks len) = some (cvWords (sideOf len S.graft cb cvb b).tl w) :=
  emit_lastClosed w _ _ _ S true _ _ _ s f

/-- **One side.** On every trace satisfying the rows and compressions of a side whose skeleton
fits the image and is not closed at the root, the opening the trace holds has the image's shape,
each output coordinate is the input coordinate plus (`add`) or minus coordinate `i` of the lattice
hash of the opening's output, modulo `2^16`, and over more than one chunk the words `Res.tl` hold
the opening's rightmost chunk's chaining value. -/
theorem sideRows_sound (len : Nat) (S : Skel) (cb cvb : Nat) (hl : 0 < len) (hc : chunks len ≤ 2 ^ 32)
    (hS : S.Fits len (chunks len) 0) (hroot : S ≠ .closed) (add : Bool) (A : Nat × Nat) (rb b : Nat)
    (w : Nat → BitVec 64) (hk : ∀ r ∈ constRows cb, r.Sat w) (h : ∀ r ∈ sideRows len S cb cvb add A rb b, r.Sat w)
    (hb : ∀ x ∈ sideInsts len S cb cvb b, InstSat w x) (hp : ∀ x ∈ sideRootInsts cb rb, PInstSat w x) :
    ((sideOf len S cb cvb b).tree w).Fits len (chunks len) 0 ∧
    (∃ o, ((sideOf len S cb cvb b).tree w).out (chunks len) 0 = some o ∧
      OutInv w (sideOf len S cb cvb b).loc.outLoc o ∧ ∀ i : Fin 1024, (coordOf w (sideSumAcc len S b) i.val : Int) =
        ((coordOf w A i.val : Int) + (if add then 1 else -1) * ((o.lat i).val : Int)) % 65536) ∧
    (2 ≤ chunks len → ∀ v, ((sideOf len S cb cvb b).tree w).lastCv (chunks len) 0 = some v →
      CvInv w (fun i => (sideOf len S cb cvb b).tl + i.val) v) := by
  simp only [sideRows, sideFixed, List.mem_append] at h
  have k := consts_of cb w hk
  have e := emit_sound w cb len (sideLay len S b) k hl hc S true (chunks len) 0 (ixAt cvb) hS (by omega)
    (fun r hr => h r (.inl (.inl hr))) hb
  have hout := emit_out cb len (sideLay len S b) S (chunks len) 0 (ixAt cvb) hroot
  refine ⟨e.2.1, ?_, fun two => e.2.2 (.inr two)⟩
  have li := e.1
  rw [hout] at li
  obtain ⟨o, ho, inv⟩ := li
  refine ⟨o, ho, inv, ?_⟩
  have root := rootP_sound w cb (const_word cb w hk)
    _ (sidePack rb) (sideRoot rb) (fun r hr => h r (.inl (.inr hr))) hp o inv
  intro i
  have acc := LatticePack.laneBlock_sound add A (sideRoot rb) (sideAcc len S b) w
    (fun r hr => h r (.inr hr)) i.val i.isLt
  rw [root i] at acc
  exact acc

end PanZk.Solana.TreeSlab
