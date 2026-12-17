import PanZk.Solana.BankStep
import PanZk.Solana.Blake3Tree

/-!
# The lattice term of an image given by a BLAKE3 tree opening

`LatticeSlab.termRows` hashes an image whole. `sideRows` and `sideInsts` hash it by a tree opening
of a static shape (`Skel`): an open chunk is read from its own words and hashed as
`LatticeSlab.chunkEmit` does, a closed subtree is eight words holding its chaining value, and a
parent compresses each open child once for its chaining value. The root output is compressed 32
times for the 2048-byte extended output and its 1024 coordinates are added to (or subtracted from)
an accumulator, as in `termRows`.

`emit` lays the opening out by kind (`Lay`: open chunk `k`'s image words at stride 256, its
blocks' outputs at stride 256, its counter word at stride 1; open parents' chaining compressions
at stride 16) and its closed chaining values from the words `cvn`; `Res.insts` lists the
compressions as strided families (block 0 of every open chunk; the other blocks, chunk by chunk;
the open chunks' chaining compressions; the parents', children first). Two sides emitted over one
skeleton from one `cvn` read the same chaining value words: their openings are a pair
(`emit_pair`, `Blake3.Tree.Pair`), so a change hashes only its open chunks, the parents above them
and the root on each side.

`sideRows_sound`: on every trace satisfying the rows and the compression instances, the opening
the trace holds (`Res.tree`: the open chunks' bytes, the closed values) has the image's shape
(`Tree.Fits`) and an output whose lattice hash the accumulator moved by. What that output binds is
`Blake3.Tree.root_binds` and `Solana.Root`.
-/

namespace PanZk.Solana.TreeSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u u_ofNat wd)
open PanZk.Solana.Blake3
open PanZk.Solana.Blake3Arx (inst InstSat)
open PanZk.Solana.LatticeSlab

set_option autoImplicit false

/-! ## Skeletons -/

/-- The shape of an opening: chunks, parents and closed subtrees. -/
inductive Skel where
  | chunk
  | join (l r : Skel)
  | closed
  deriving Repr, DecidableEq, Inhabited

/-- The skeleton over `n` chunks from chunk `a` opening the chunks `isOpen` holds: a subtree with
no open chunk is closed. -/
def Skel.of (isOpen : Nat → Bool) (n a : Nat) : Skel :=
  if (List.range n).any (fun j => isOpen (a + j)) then
    if h : n ≤ 1 then .chunk
    else
      have := splitAt_lt (n := n) (by omega)
      have := splitAt_pos n
      .join (Skel.of isOpen (splitAt n) a) (Skel.of isOpen (n - splitAt n) (a + splitAt n))
  else .closed
termination_by n

/-- `S` splits `n` chunks as `Blake3.node` does. -/
def Skel.Fits : Skel → Nat → Prop
  | .chunk, n => n = 1
  | .join l r, n => 2 ≤ n ∧ l.Fits (splitAt n) ∧ r.Fits (n - splitAt n)
  | .closed, n => 1 ≤ n

/-- The rightmost chunk is open. -/
def Skel.Spine : Skel → Prop
  | .chunk => True
  | .join _ r => r.Spine
  | .closed => False

theorem Skel.of_fits (isOpen : Nat → Bool) : ∀ n a, 1 ≤ n → (Skel.of isOpen n a).Fits n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a hn
  rw [Skel.of]
  split
  · split
    · show n = 1; omega
    · have klt := splitAt_lt (n := n) (by omega)
      have kpos := splitAt_pos n
      exact ⟨by omega, ih _ klt _ kpos, ih _ (by omega) _ (by omega)⟩
  · exact hn

theorem Skel.of_spine (isOpen : Nat → Bool) : ∀ n a, 1 ≤ n → isOpen (a + n - 1) = true →
    (Skel.of isOpen n a).Spine := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a hn last
  rw [Skel.of]
  have any : (List.range n).any (fun j => isOpen (a + j)) = true :=
    List.any_eq_true.2 ⟨n - 1, List.mem_range.2 (by omega), by rw [← Nat.add_sub_assoc hn]; exact last⟩
  simp only [any, ↓reduceIte]
  split
  · trivial
  · have klt := splitAt_lt (n := n) (by omega)
    exact ih _ (by have := splitAt_pos n; omega) _ (by omega)
      (by rw [show a + splitAt n + (n - splitAt n) - 1 = a + n - 1 by omega]; exact last)

theorem Skel.of_root (isOpen : Nat → Bool) (n : Nat) (hn : 1 ≤ n) (last : isOpen (n - 1) = true) :
    Skel.of isOpen n 0 ≠ .closed := by
  have := Skel.of_spine isOpen n 0 hn (by simpa using last)
  intro e; rw [e] at this; exact this

/-! ## Laying an opening out

An opening's compressions are placed by kind (`Lay`), so the compressions of one kind are strided
families: open chunk `k` (in chunk order) has its image words from `img + 256 k`, its counter word
at `ctr + k`, block `j`'s output at `out + 256 k + 16 j` and its chaining compression after its
blocks (`out + 256 k + 240` for a chunk of 1024 bytes); open parent `p` (children first) has its chaining compression at
`par + 16 p`. Every node but the root of the opening compresses its own output for its chaining
value. `Res.insts` lists them by kind: block 0 of every open chunk, the other blocks chunk by
chunk, the open chunks' chaining compressions, the parents'. -/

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

/-- What laying out a subtree gives: its words, AND rows, compressions by kind, the next open
chunk and parent indices and closed chaining value word, every open chunk with its first word,
and the opening a trace holds there. -/
structure Res where
  loc : Loc
  rows : List SlabAndRow
  first : List (List Nat × List Nat)
  inner : List (List Nat × List Nat)
  finals : List (List Nat × List Nat)
  parents : List (List Nat × List Nat)
  kNext : Nat
  pNext : Nat
  cvNext : Nat
  chunks : List (Nat × Nat)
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
constants at `cb`, placed by `L`, its first open chunk the `k`-th and first open parent the `p`-th
of the opening, closed chaining values from `cvn`; `top` for the root of the opening. -/
def emit (cb len : Nat) (L : Lay) : Skel → Bool → Nat → Nat → Nat → Nat → Nat → Res
  | .closed, _, _, _, k, p, cvn =>
    ⟨.cv (fun i => cvn + i.val), [], [], [], [], [], k, p, cvn + 8, [], fun w => .closed (cvWords cvn w)⟩
  | .chunk, top, _, a, k, p, cvn =>
    let ib := L.img + 256 * k
    let ob := L.out + 256 * k
    let c := chunkEmit cb (L.ctr + k) (ivCv cb) true (chunkShape cb ib (chunkSize len a) 0) ⟨[], ob⟩
    let cw := ob + compWords * (blockCount (chunkSize len a) - 1)
    ⟨if top then .out c.1 else .cv (fun i => cw + i.val),
      maskRows ib (chunkSize len a) ++ [SlabAndRow.eqLin (wd (L.ctr + k)) (SlabLin.const (BitVec.ofNat 64 a))],
      c.2.insts.take 1, c.2.insts.drop 1, if top then [] else [chainInst cb c.1 cw], [],
      k + 1, p, cvn, [(a, ib)], fun w => .chunk (imageOf w ib (chunkSize len a))⟩
  | .join l r, top, n, a, k, p, cvn =>
    let lr := emit cb len L l false (splitAt n) a k p cvn
    let rr := emit cb len L r false (n - splitAt n) (a + splitAt n) lr.kNext lr.pNext lr.cvNext
    let o := parentAt cb lr.loc.cvw rr.loc.cvw
    ⟨if top then .out o else .cv (fun i => L.par + compWords * rr.pNext + i.val), lr.rows ++ rr.rows,
      lr.first ++ rr.first, lr.inner ++ rr.inner, lr.finals ++ rr.finals,
      lr.parents ++ rr.parents ++ (if top then [] else [chainInst cb o (L.par + compWords * rr.pNext)]),
      rr.kNext, if top then rr.pNext else rr.pNext + 1, rr.cvNext, lr.chunks ++ rr.chunks,
      fun w => .join (lr.tree w) (rr.tree w)⟩

theorem emit_cv (cb len : Nat) (L : Lay) (S : Skel) (n a k p cvn : Nat) :
    (emit cb len L S false n a k p cvn).loc = .cv (emit cb len L S false n a k p cvn).loc.cvw := by
  cases S <;> rfl

/-! ## Two sides over one skeleton -/

theorem emit_cvNext (cb cb' len len' : Nat) (L L' : Lay) : ∀ (S : Skel) (top : Bool) (n a k k' p p' cvn : Nat),
    (emit cb len L S top n a k p cvn).cvNext = (emit cb' len' L' S top n a k' p' cvn).cvNext
  | .closed, _, _, _, _, _, _, _, _ => rfl
  | .chunk, _, _, _, _, _, _, _, _ => rfl
  | .join l r, top, n, a, k, k', p, p', cvn => by
    simp only [emit]
    rw [emit_cvNext cb cb' len len' L L' l false _ _ k k' p p' cvn]
    exact emit_cvNext cb cb' len len' L L' r false _ _ _ _ _ _ _

/-- **Two sides over one skeleton from one `cvn` are a pair opening**: they share every closed
chaining value. -/
theorem emit_pair (w : Nat → BitVec 64) (cb cb' len len' : Nat) (L L' : Lay) :
    ∀ (S : Skel) (top : Bool) (n a k k' p p' cvn : Nat),
    Tree.Pair ((emit cb len L S top n a k p cvn).tree w) ((emit cb' len' L' S top n a k' p' cvn).tree w)
  | .closed, _, _, _, _, _, _, _, _ => rfl
  | .chunk, _, _, _, _, _, _, _, _ => trivial
  | .join l r, top, n, a, k, k', p, p', cvn => by
    simp only [emit]
    refine ⟨emit_pair w cb cb' len len' L L' l false _ _ k k' p p' cvn, ?_⟩
    rw [emit_cvNext cb cb' len len' L L' l false _ _ k k' p p' cvn]
    exact emit_pair w cb cb' len len' L L' r false _ _ _ _ _ _ _

theorem emit_spine (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) :
    ∀ (S : Skel) (top : Bool) (n a k p cvn : Nat), S.Spine → ((emit cb len L S top n a k p cvn).tree w).Spine
  | .closed, _, _, _, _, _, _, h => h.elim
  | .chunk, _, _, _, _, _, _, _ => trivial
  | .join _ r, _, _, _, _, _, _, h => emit_spine w cb len L r false _ _ _ _ _ h

/-! ## What a satisfying trace holds -/

/-- The words at `loc` carry the opening `t` of `n` chunks from chunk `a`: a chaining value, or
the root's output. -/
def LocInv (w : Nat → BitVec 64) : Loc → Tree → Nat → Nat → Prop
  | .cv c, t, n, a => CvInv w c (t.chain n a)
  | .out o, t, n, a => ∃ x, t.out n a = some x ∧ OutInv w o x

theorem chunkSize_pos {len a : Nat} (hl : 0 < len) (ha : a < chunks len) : 0 < chunkSize len a := by
  unfold chunkSize chunks at *; split at ha <;> omega

theorem chunkSize_le (len a : Nat) : chunkSize len a ≤ 1024 := Nat.min_le_left _ _

/-- One open chunk: its words carry `chunkOutput` of the bytes its image words hold. -/
theorem leaf_sound (w : Nat → BitVec 64) (cb ib ctr ob sz a : Nat) (k : Consts w cb) (pos : 0 < sz)
    (le : sz ≤ 1024) (ha : a < 2 ^ 32)
    (hmask : ∀ r ∈ maskRows ib sz, r.Sat w)
    (hctr : u (w ctr) = UInt32.ofNat a)
    (h : ∀ x ∈ (chunkEmit cb ctr (ivCv cb) true (chunkShape cb ib sz 0) ⟨[], ob⟩).2.insts, InstSat w x) :
    OutInv w (chunkEmit cb ctr (ivCv cb) true (chunkShape cb ib sz 0) ⟨[], ob⟩).1
      (chunkOutput (imageOf w ib sz) a) := by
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
  have hc := chunkEmit_sound w cb ctr a k hctr ha blocks ok (ivCv cb) iv
    (fun i => k.ivFull i) true ⟨[], ob⟩ h
  rw [pcs] at hc
  obtain ⟨hcv, hm, hl, hf, hctr', hloc, hle⟩ := hc
  obtain ⟨f, hff⟩ := chunkEmit_flags cb ctr (ivCv cb) true (blocks.map fun x => (x.1, x.2.1)) ⟨[], ob⟩
  have fl := startFlag_lt f
  show OutInv w _ (chunkOut iv true a (pieces 63 chunk))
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

/-- **A laid-out subtree carries the opening the trace holds.** On every trace satisfying its rows
and compressions, the opening `Res.tree` has the image's shape and the subtree's words carry its
chaining value, or its output at the root of the opening. -/
theorem emit_sound (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) (k : Consts w cb) (hl : 0 < len)
    (hc : chunks len ≤ 2 ^ 32) : ∀ (S : Skel) (top : Bool) (n a kk p cvn : Nat), S.Fits n → a + n ≤ chunks len →
    (∀ r ∈ (emit cb len L S top n a kk p cvn).rows, r.Sat w) →
    (∀ x ∈ (emit cb len L S top n a kk p cvn).insts, InstSat w x) →
    LocInv w (emit cb len L S top n a kk p cvn).loc ((emit cb len L S top n a kk p cvn).tree w) n a ∧
      ((emit cb len L S top n a kk p cvn).tree w).Fits len n a
  | .closed, _, n, a, _, _, cvn, f, _, _, _ => by
    refine ⟨fun i => ?_, f⟩
    simp [emit, Tree.chain, cvWords]
  | .chunk, top, n, a, kk, p, cvn, f, ha, hr, hi => by
    simp only [Skel.Fits] at f
    subst f
    simp only [emit, List.mem_append, List.mem_singleton] at hr ⊢
    have ctr : u (w (L.ctr + kk)) = UInt32.ofNat a := by
      have := eq_u (hr _ (.inr rfl))
      rw [this, eval_const, u_ofNat]
    have leaf := leaf_sound w cb (L.img + 256 * kk) (L.ctr + kk) (L.out + 256 * kk) (chunkSize len a) a k
      (chunkSize_pos hl (by omega)) (chunkSize_le len a) (by omega) (fun r h => hr r (.inl h)) ctr
      (fun x hx => by
        rw [← List.take_append_drop 1 (chunkEmit _ _ _ _ _ _).2.insts, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hi x (mem_insts.2 (.inl hx))
        · exact hi x (mem_insts.2 (.inr (.inl hx))))
    refine ⟨locInv_of w cb k top _ 1 a _ _ rfl leaf _
      (fun e => hi _ (mem_insts.2 (.inr (.inr (.inl (by subst e; simp [emit])))))), rfl, imageOf_length _ _ _⟩
  | .join l r, top, n, a, kk, p, cvn, f, ha, hr, hi => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    have kpos := splitAt_pos n
    simp only [emit, List.mem_append] at hr ⊢
    have il := emit_sound w cb len L k hl hc l false (splitAt n) a kk p cvn fl (by omega)
      (fun x h => hr x (.inl h)) (fun x h => hi x (by
        rcases mem_insts.1 h with h | h | h | h
        · exact mem_insts.2 (.inl (List.mem_append_left _ h))
        · exact mem_insts.2 (.inr (.inl (List.mem_append_left _ h)))
        · exact mem_insts.2 (.inr (.inr (.inl (List.mem_append_left _ h))))
        · exact mem_insts.2 (.inr (.inr (.inr (List.mem_append_left _ (List.mem_append_left _ h)))))))
    have ir := emit_sound w cb len L k hl hc r false (n - splitAt n) (a + splitAt n) _ _ _ fr (by omega)
      (fun x h => hr x (.inr h)) (fun x h => hi x (by
        rcases mem_insts.1 h with h | h | h | h
        · exact mem_insts.2 (.inl (List.mem_append_right _ h))
        · exact mem_insts.2 (.inr (.inl (List.mem_append_right _ h)))
        · exact mem_insts.2 (.inr (.inr (.inl (List.mem_append_right _ h))))
        · exact mem_insts.2 (.inr (.inr (.inr (List.mem_append_left _ (List.mem_append_right _ h)))))))
    rw [emit_cv] at il ir
    have own : top = false → InstSat w (chainInst cb (parentAt cb
        (emit cb len L l false (splitAt n) a kk p cvn).loc.cvw
        (emit cb len L r false (n - splitAt n) (a + splitAt n) (emit cb len L l false (splitAt n) a kk p cvn).kNext
          (emit cb len L l false (splitAt n) a kk p cvn).pNext
          (emit cb len L l false (splitAt n) a kk p cvn).cvNext).loc.cvw)
        (L.par + compWords * (emit cb len L r false (n - splitAt n) (a + splitAt n)
          (emit cb len L l false (splitAt n) a kk p cvn).kNext
          (emit cb len L l false (splitAt n) a kk p cvn).pNext
          (emit cb len L l false (splitAt n) a kk p cvn).cvNext).pNext)) := fun e =>
      hi _ (mem_insts.2 (.inr (.inr (.inr (List.mem_append_right _ (by subst e; simp [emit]))))))
    generalize emit cb len L l false (splitAt n) a kk p cvn = lr at *
    generalize emit cb len L r false (n - splitAt n) (a + splitAt n) lr.kNext lr.pNext lr.cvNext = rr at *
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
    exact ⟨locInv_of w cb k top _ n a _ _ rfl inv _ own, two, il.2, ir.2⟩

/-! ## Open chunks and their bytes -/

theorem emit_chunks (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) :
    ∀ (S : Skel) (top : Bool) (n a k p cvn c ib : Nat),
    S.Fits n → (c, ib) ∈ (emit cb len L S top n a k p cvn).chunks →
    ((emit cb len L S top n a k p cvn).tree w).chunkAt n a c = some (imageOf w ib (chunkSize len c)) ∧
      a ≤ c ∧ c < a + n
  | .closed, _, _, _, _, _, _, _, _, _, h => by simp [emit] at h
  | .chunk, _, n, a, k, p, cvn, c, ib, f, h => by
    simp only [Skel.Fits] at f
    simp only [emit, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [emit, Tree.chunkAt], Nat.le_refl _, by omega⟩
  | .join l r, _, n, a, k, p, cvn, c, ib, f, h => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    simp only [emit, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨e, lo, hi⟩ := emit_chunks w cb len L l false _ a k p cvn c ib fl h
      refine ⟨?_, lo, by omega⟩
      simp only [Tree.chunkAt, hi, ↓reduceIte]; exact e
    · obtain ⟨e, lo, hi⟩ := emit_chunks w cb len L r false _ _ _ _ _ c ib fr h
      refine ⟨?_, by omega, by omega⟩
      simp only [Tree.chunkAt, show ¬ c < a + splitAt n by omega, ↓reduceIte]; exact e

/-- Every open chunk of a skeleton is laid out. -/
theorem emit_has (cb len : Nat) (L : Lay) (isOpen : Nat → Bool) : ∀ (n : Nat) (top : Bool) (a k p cvn c : Nat),
    a ≤ c → c < a + n → isOpen c = true →
    ∃ ib, (c, ib) ∈ (emit cb len L (Skel.of isOpen n a) top n a k p cvn).chunks := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro top a k p cvn c lo hi oc
  have any : (List.range n).any (fun j => isOpen (a + j)) = true :=
    List.any_eq_true.2 ⟨c - a, List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' lo]; exact oc⟩
  rw [Skel.of]
  simp only [any, ↓reduceIte]
  split
  · refine ⟨L.img + 256 * k, ?_⟩
    simp only [emit, List.mem_singleton, Prod.mk.injEq, and_true]
    omega
  · have klt := splitAt_lt (n := n) (by omega)
    have kpos := splitAt_pos n
    simp only [emit, List.mem_append]
    by_cases h : c < a + splitAt n
    · obtain ⟨ib, m⟩ := ih _ klt false a k p cvn c lo h oc
      exact ⟨ib, .inl m⟩
    · obtain ⟨ib, m⟩ := ih (n - splitAt n) (by omega) false (a + splitAt n) _ _ _ c (by omega) (by omega) oc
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
theorem emit_byte (w : Nat → BitVec 64) (cb len : Nat) (L : Lay) (S : Skel) (top : Bool) (n k p cvn q : Nat)
    (f : S.Fits n) (hq : q < len) (m : (q / 1024, chunkBase (emit cb len L S top n 0 k p cvn).chunks (q / 1024)) ∈
      (emit cb len L S top n 0 k p cvn).chunks) :
    ((emit cb len L S top n 0 k p cvn).tree w).byteAt n 0 q =
      some (UInt8.ofNat (PanZk.Solana.BankStep.imgByte w
        (chunkBase (emit cb len L S top n 0 k p cvn).chunks (q / 1024)) (q % 1024))) := by
  obtain ⟨e, _, _⟩ := emit_chunks w cb len L S top n 0 k p cvn _ _ f m
  unfold Tree.byteAt
  rw [e, Option.bind_some]
  exact PanZk.Solana.BankStep.imageOf_getElem w _ _ _ (by unfold chunkSize; omega)

/-! ## One side: an image by its opening, added to an accumulator -/

/-- The output words of the root of an opening (a closed root has none). -/
def Loc.outLoc : Loc → OutLoc
  | .out o => o
  | .cv _ => ⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩

theorem emit_out (cb len : Nat) (L : Lay) : ∀ (S : Skel) (n a k p cvn : Nat), S ≠ .closed →
    (emit cb len L S true n a k p cvn).loc = .out (emit cb len L S true n a k p cvn).loc.outLoc
  | .closed, _, _, _, _, _, h => absurd rfl h
  | .chunk, _, _, _, _, _, _ => rfl
  | .join _ _, _, _, _, _, _, _ => rfl

/-- Open chunks of a skeleton. -/
def Skel.opens : Skel → Nat
  | .chunk => 1
  | .join l r => l.opens + r.opens
  | .closed => 0

/-- Open parents of a skeleton. -/
def Skel.joins : Skel → Nat
  | .chunk => 0
  | .join l r => l.joins + r.joins + 1
  | .closed => 0

/-- The words of a side of `len` bytes from `b`: constants, the 32 root compressions, the open
parents' chaining compressions but the root's, the open chunks' blocks (`256` words a chunk, the
last chunk's blocks and chaining compression after them), their image words (`256` a chunk, then
the last chunk's `imageWords`), their counters (`sideAcc` after them). The compressions are placed
in the reverse of their order in `sideInsts`, so consecutive families never continue one another's
strides. When the last chunk is open (as `skel_spine` gives every side) every word is written once. -/
def sideLay (len : Nat) (S : Skel) (b : Nat) : Lay :=
  let last := chunkSize len (chunks len - 1)
  let par := b + constWords + compWords * 32
  let out := par + compWords * (S.joins - 1)
  let img := out + 256 * (S.opens - 1) + compWords * (blockCount last - (if S = .chunk then 1 else 0))
  ⟨par, out, img, img + 256 * (S.opens - 1) + imageWords last⟩

/-- The opening of an image of `len` bytes with skeleton `S`: constants at `b`, its words after
them (`sideLay`), closed chaining values from `cvb`. -/
def sideOf (len : Nat) (S : Skel) (cvb b : Nat) : Res := emit b len (sideLay len S b) S true (chunks len) 0 0 0 cvb

/-- Where the side's root compressions, accumulator words and output coordinates live. -/
def sideRoot (b : Nat) : Nat := b + constWords
def sideAcc (len : Nat) (S : Skel) (b : Nat) : Nat := (sideLay len S b).ctr + S.opens
def sideSum (len : Nat) (S : Skel) (b i : Nat) : Nat := sideAcc len S b + 2 * i + 1
/-- The first word after the side. -/
def sideEnd (len : Nat) (S : Skel) (b : Nat) : Nat := sideAcc len S b + 2048

/-- The new accumulator of a side: coordinate `i` at `sideSum len S b i`. -/
def sideSumAcc (len : Nat) (S : Skel) (b : Nat) : Nat × Nat := (sideAcc len S b + 1, 2)

theorem accAt_sideSumAcc (len : Nat) (S : Skel) (b : Nat) (i : Fin 1024) :
    accAt (sideSumAcc len S b) i = sideSum len S b i.val := by
  simp only [accAt, sideSumAcc, sideSum]; omega

/-- The AND rows of one side that are not the accumulation. -/
def sideFixed (len : Nat) (S : Skel) (cvb b : Nat) : List SlabAndRow := constRows b ++ (sideOf len S cvb b).rows

/-- Its accumulation into the accumulator `A` as one block (`accBlock`). -/
def sideBlock (len : Nat) (S : Skel) (add : Bool) (A : Nat × Nat) (b : Nat) : UniformRowBlock :=
  accBlock add A (sideRoot b) (sideAcc len S b)

/-- The AND rows of one side added (`add`) to or subtracted from the accumulator whose
coordinate `i` is word `accAt A i`: the fixed rows and the block's rows. -/
def sideRows (len : Nat) (S : Skel) (cvb : Nat) (add : Bool) (A : Nat × Nat) (b : Nat) :
    List SlabAndRow :=
  sideFixed len S cvb b ++ (sideBlock len S add A b).unrollAnd

/-- Its BLAKE3 compressions: the opening's by kind, then the 32 root compressions. -/
def sideInsts (len : Nat) (S : Skel) (cvb b : Nat) : List (List Nat × List Nat) :=
  (sideOf len S cvb b).insts ++ rootInsts b (sideOf len S cvb b).loc.outLoc (sideRoot b)

-- With the last chunk open, the compressions read only words an earlier one wrote and write
-- every word from `sideRoot` to the image words once, and the open chunks' image words fill the
-- image region.
#guard [(6081, [0, 5]), (20561, [3, 20]), (131170, [7, 128]), (3835, [3]), (174, [0]), (2048, [1]),
    (1025, [1]), (9000, List.range 9), (5000, [0, 1, 2, 3, 4])].all fun (len, op) =>
  let S := Skel.of (fun j => op.contains j) (chunks len) 0
  let r := sideOf len S 0 0
  readsWritten (sideInsts len S 0 0) (sideRoot 0) (sideLay len S 0).img &&
  ((sideInsts len S 0 0).flatMap (·.2)).mergeSort (· ≤ ·) ==
      List.range' (sideRoot 0) ((sideLay len S 0).img - sideRoot 0) &&
    ((r.chunks.map fun (c, ib) => List.range' ib (if c + 1 = chunks len then imageWords (chunkSize len c) else 256)).flatten.mergeSort (· ≤ ·)) ==
      List.range' (sideLay len S 0).img ((sideLay len S 0).ctr - (sideLay len S 0).img)

theorem side_spine (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cvb b : Nat) (h : S.Spine) :
    ((sideOf len S cvb b).tree w).Spine := emit_spine w _ _ _ S true _ _ _ _ _ h

/-- **Two sides of one length and skeleton from one `cvb` are a pair opening.** -/
theorem side_pair (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cvb b b' : Nat) :
    Tree.Pair ((sideOf len S cvb b).tree w) ((sideOf len S cvb b').tree w) :=
  emit_pair w _ _ _ _ _ _ S true _ _ _ _ _ _ _

theorem side_has (len : Nat) (isOpen : Nat → Bool) (cvb b c : Nat) (hc : c < chunks len)
    (oc : isOpen c = true) : ∃ ib, (c, ib) ∈ (sideOf len (Skel.of isOpen (chunks len) 0) cvb b).chunks :=
  emit_has _ _ _ isOpen _ true 0 0 0 cvb c (Nat.zero_le _) (by omega) oc

theorem side_byte (w : Nat → BitVec 64) (len : Nat) (S : Skel) (cvb b q : Nat) (f : S.Fits (chunks len))
    (hq : q < len) (m : (q / 1024, chunkBase (sideOf len S cvb b).chunks (q / 1024)) ∈ (sideOf len S cvb b).chunks) :
    ((sideOf len S cvb b).tree w).byteAt (chunks len) 0 q =
      some (UInt8.ofNat (PanZk.Solana.BankStep.imgByte w
        (chunkBase (sideOf len S cvb b).chunks (q / 1024)) (q % 1024))) :=
  emit_byte w _ _ _ S true _ _ _ _ q f hq m

/-- **One side.** On every trace satisfying the rows and compressions of a side whose skeleton
fits the image and is not closed at the root, the opening the trace holds has the image's shape,
and each output coordinate is the input coordinate plus (`add`) or minus coordinate `i` of the
lattice hash of the opening's output, modulo `2^16`. -/
theorem sideRows_sound (len : Nat) (S : Skel) (cvb : Nat) (hl : 0 < len) (hc : chunks len ≤ 2 ^ 32)
    (hS : S.Fits (chunks len)) (hroot : S ≠ .closed) (add : Bool) (A : Nat × Nat) (b : Nat)
    (w : Nat → BitVec 64) (h : ∀ r ∈ sideRows len S cvb add A b, r.Sat w)
    (hb : ∀ x ∈ sideInsts len S cvb b, InstSat w x) :
    ((sideOf len S cvb b).tree w).Fits len (chunks len) 0 ∧
    ∃ o, ((sideOf len S cvb b).tree w).out (chunks len) 0 = some o ∧
      OutInv w (sideOf len S cvb b).loc.outLoc o ∧ ∀ i : Fin 1024, ((w (sideSum len S b i.val)).toNat % 65536 : Int) =
        (((w (accAt A i)).toNat % 65536 : Int) + (if add then 1 else -1) * ((o.lat i).val : Int)) % 65536 := by
  simp only [sideRows, sideFixed, List.mem_append] at h
  have k := consts_of b w (fun r hr => h r (.inl (.inl hr)))
  have e := emit_sound w b len (sideLay len S b) k hl hc S true (chunks len) 0 0 0 cvb hS (by omega)
    (fun r hr => h r (.inl (.inr hr))) (fun x hx => hb x (List.mem_append_left _ hx))
  have hout := emit_out b len (sideLay len S b) S (chunks len) 0 0 0 cvb hroot
  refine ⟨e.2, ?_⟩
  have li := e.1
  simp only [sideInsts] at hb
  rw [hout] at li
  obtain ⟨o, ho, inv⟩ := li
  refine ⟨o, ho, inv, ?_⟩
  have hroot' := rootInsts_sound w b k _ o (sideRoot b)
    (fun x hx => hb x (List.mem_append_right _ hx)) inv.cv inv.msg inv.len inv.flags inv.lenLe inv.rootLt
  intro ⟨i, hi⟩
  have acc := accBlock_sound add A (sideRoot b) (sideAcc len S b) w (fun r hr => h r (.inr hr)) ⟨i, hi⟩
  rw [show sideSum len S b i = sideAcc len S b + 2 * i + 1 from rfl, acc]
  have word := hroot' (i / 32) (by omega) ⟨(i % 32) / 2, by omega⟩
  have x := congrArg UInt32.toNat word
  rw [u_toNat] at x
  have c := coord_eval (sideRoot b) i w
  dsimp only at x
  rw [x] at c
  have lat : ((o.lat ⟨i, hi⟩).val : Int) =
      ((((coordLin (sideRoot b) i).eval w).toNat % 65536 : Nat) : Int) := by
    rw [c]; rfl
  rw [lat, Int.natCast_emod]
  rfl

end PanZk.Solana.TreeSlab
