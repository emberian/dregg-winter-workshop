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

`emit` lays the opening out from the words `next` (chunk words, the chunk's counter word, its
compressions) and its closed chaining values from the words `cvn`. Two sides emitted over one
skeleton from one `cvn` read the same chaining value words: their openings are a pair
(`emit_pair`, `Blake3.Tree.Pair`), so a change hashes only its open chunks, the parents above them
and the root on each side.

`sideRows_sound`: on every trace satisfying the rows and the compression instances, the opening
the trace holds (`Res.tree`: the open chunks' bytes, the closed values) has the image's shape
(`Tree.Fits`) and an output whose lattice hash the accumulator moved by. What that output binds is
`Blake3.Tree.root_binds` and `Dreggference.Finality.SolanaRoot`.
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

/-! ## Laying an opening out -/

/-- A node's words: a closed subtree's chaining value, or an open node's output. -/
inductive Loc where
  | cv (c : Fin 8 → Nat)
  | out (o : OutLoc)

/-- What laying out a subtree gives: its words, AND rows, compressions, the next free words, every
open chunk with its first word, and the opening a trace holds there. -/
structure Res where
  loc : Loc
  rows : List SlabAndRow
  insts : List (List Nat × List Nat)
  next : Nat
  cvNext : Nat
  chunks : List (Nat × Nat)
  tree : (Nat → BitVec 64) → Tree

/-- The chaining value eight words hold. -/
def cvWords (c : Nat) (w : Nat → BitVec 64) : W8 := Vector.ofFn fun i => u (w (c + i.val))

/-- A child's chaining value: a closed subtree's words, or an open node's output compressed into
the words from `m`. -/
def chainOf (cb : Nat) : Loc → Nat → (Fin 8 → Nat) × List (List Nat × List Nat) × Nat
  | .cv c, m => (c, [], m)
  | .out o, m => (fun i => m + i.val, [chainInst cb o m], m + compWords)

/-- The parent over two children's chaining values. -/
def parentAt (cb : Nat) (l r : Fin 8 → Nat) : OutLoc :=
  ⟨ivCv cb, fun i => if h : i.val < 8 then l ⟨i.val, h⟩ else r ⟨i.val - 8, by omega⟩, cb, 64, parentFlag⟩

/-- The subtree of skeleton `S` over `n` chunks from chunk `a` of an image of `len` bytes, with
constants at `cb`, fresh words from `next` and closed chaining values from `cvn`. An open chunk
`a` takes the words of its bytes (`LatticeSlab.imageWords`), then a word holding its counter,
then its compressions. -/
def emit (cb len : Nat) : Skel → Nat → Nat → Nat → Nat → Res
  | .closed, _, _, next, cvn =>
    ⟨.cv (fun i => cvn + i.val), [], [], next, cvn + 8, [], fun w => .closed (cvWords cvn w)⟩
  | .chunk, _, a, next, cvn =>
    let ctr := next + imageWords (chunkSize len a)
    let c := chunkEmit cb ctr (ivCv cb) true (chunkShape cb next (chunkSize len a) 0) ⟨[], ctr + 1⟩
    ⟨.out c.1, maskRows next (chunkSize len a) ++
        [SlabAndRow.eqLin (wd ctr) (SlabLin.const (BitVec.ofNat 64 a))],
      c.2.insts, c.2.next, cvn, [(a, next)], fun w => .chunk (imageOf w next (chunkSize len a))⟩
  | .join l r, n, a, next, cvn =>
    let L := emit cb len l (splitAt n) a next cvn
    let R := emit cb len r (n - splitAt n) (a + splitAt n) L.next L.cvNext
    let cl := chainOf cb L.loc R.next
    let cr := chainOf cb R.loc cl.2.2
    ⟨.out (parentAt cb cl.1 cr.1), L.rows ++ R.rows, L.insts ++ R.insts ++ cl.2.1 ++ cr.2.1, cr.2.2,
      R.cvNext, L.chunks ++ R.chunks, fun w => .join (L.tree w) (R.tree w)⟩

/-! ## Two sides over one skeleton -/

theorem emit_cvNext (cb cb' len len' : Nat) : ∀ (S : Skel) (n a next next' cvn : Nat),
    (emit cb len S n a next cvn).cvNext = (emit cb' len' S n a next' cvn).cvNext
  | .closed, _, _, _, _, _ => rfl
  | .chunk, _, _, _, _, _ => rfl
  | .join l r, n, a, next, next', cvn => by
    simp only [emit]
    rw [emit_cvNext cb cb' len len' l _ _ next next' cvn]
    exact emit_cvNext cb cb' len len' r _ _ _ _ _

/-- **Two sides over one skeleton from one `cvn` are a pair opening**: they share every closed
chaining value. -/
theorem emit_pair (w : Nat → BitVec 64) (cb cb' len len' : Nat) : ∀ (S : Skel) (n a next next' cvn : Nat),
    Tree.Pair ((emit cb len S n a next cvn).tree w) ((emit cb' len' S n a next' cvn).tree w)
  | .closed, _, _, _, _, _ => rfl
  | .chunk, _, _, _, _, _ => trivial
  | .join l r, n, a, next, next', cvn => by
    simp only [emit]
    refine ⟨emit_pair w cb cb' len len' l _ _ next next' cvn, ?_⟩
    rw [emit_cvNext cb cb' len len' l _ _ next next' cvn]
    exact emit_pair w cb cb' len len' r _ _ _ _ _

theorem emit_spine (w : Nat → BitVec 64) (cb len : Nat) : ∀ (S : Skel) (n a next cvn : Nat),
    S.Spine → ((emit cb len S n a next cvn).tree w).Spine
  | .closed, _, _, _, _, h => h.elim
  | .chunk, _, _, _, _, _ => trivial
  | .join _ r, _, _, _, _, h => emit_spine w cb len r _ _ _ _ h

/-! ## What a satisfying trace holds -/

/-- The words at `loc` carry the opening `t` of `n` chunks from chunk `a`: a closed subtree's
chaining value, or an open node's output. -/
def LocInv (w : Nat → BitVec 64) : Loc → Tree → Nat → Nat → Prop
  | .cv c, t, n, a => CvInv w c (t.chain n a)
  | .out o, t, n, a => ∃ x, t.out n a = some x ∧ OutInv w o x

theorem chainOf_sound (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb) (loc : Loc) (t : Tree)
    (n a m : Nat) (h : LocInv w loc t n a) (hi : ∀ x ∈ (chainOf cb loc m).2.1, InstSat w x) :
    CvInv w (chainOf cb loc m).1 (t.chain n a) := by
  match loc, h, hi with
  | .cv c, h, _ => exact h
  | .out o, ⟨x, hx, inv⟩, hi =>
    have := chainInst_sound w cb k o x inv m (hi _ (List.mem_singleton_self _))
    intro i
    rw [Tree.chain_of_out hx]
    exact this i

theorem chunkSize_pos {len a : Nat} (hl : 0 < len) (ha : a < chunks len) : 0 < chunkSize len a := by
  unfold chunkSize chunks at *; split at ha <;> omega

theorem chunkSize_le (len a : Nat) : chunkSize len a ≤ 1024 := Nat.min_le_left _ _

/-- One open chunk: its words carry `chunkOutput` of the bytes its image words hold. -/
theorem leaf_sound (w : Nat → BitVec 64) (cb next sz a : Nat) (k : Consts w cb) (pos : 0 < sz)
    (le : sz ≤ 1024) (ha : a < 2 ^ 32)
    (hmask : ∀ r ∈ maskRows next sz, r.Sat w)
    (hctr : u (w (next + imageWords sz)) = UInt32.ofNat a)
    (h : ∀ x ∈ (chunkEmit cb (next + imageWords sz) (ivCv cb) true (chunkShape cb next sz 0)
      ⟨[], next + imageWords sz + 1⟩).2.insts, InstSat w x) :
    OutInv w (chunkEmit cb (next + imageWords sz) (ivCv cb) true (chunkShape cb next sz 0)
      ⟨[], next + imageWords sz + 1⟩).1 (chunkOutput (imageOf w next sz) a) := by
  let chunk := imageOf w next sz
  have clen : chunk.length = sz := imageOf_length w next sz
  let blocks := (List.range (blockCount (chunkLen sz 0))).map fun j =>
    ((fun i : Fin 16 => wordLoc cb next sz (16 * (16 * 0 + j) + i.val)),
      min 64 (sz - 64 * (16 * 0 + j)), (chunk.drop (64 * (16 * 0 + j))).take 64)
  have shape : chunkShape cb next sz 0 = blocks.map fun x => (x.1, x.2.1) := by
    simp [chunkShape, blocks, List.map_map, Function.comp_def]
  have ok : ∀ x ∈ blocks, BlockOk w x := by
    intro x hx'
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx'
    exact blocks_ok w cb next sz k hmask (16 * 0 + j)
  have pcs : blocks.map (fun x => x.2.2) = pieces 63 chunk := by
    rw [pieces_eq 63 chunk (by omega), clen]
    have cnt : blockCount (chunkLen sz 0) = (sz + 63) / (63 + 1) := by
      unfold blockCount chunkLen; rw [Nat.mul_zero, Nat.sub_zero, Nat.min_eq_right le]
    simp only [blocks, List.map_map, Function.comp_def, cnt]
    apply List.map_congr_left
    intro j _
    simp
  rw [shape] at h ⊢
  have hc := chunkEmit_sound w cb (next + imageWords sz) a k hctr ha blocks ok (ivCv cb) iv
    (fun i => k.ivFull i) true ⟨[], next + imageWords sz + 1⟩ h
  rw [pcs] at hc
  obtain ⟨hcv, hm, hl, hf, hctr', hloc, hle⟩ := hc
  obtain ⟨f, hff⟩ := chunkEmit_flags cb (next + imageWords sz) (ivCv cb) true
    (blocks.map fun x => (x.1, x.2.1)) ⟨[], next + imageWords sz + 1⟩
  have fl := startFlag_lt f
  show OutInv w _ (chunkOut iv true a (pieces 63 chunk))
  refine ⟨hcv, hm, by rw [hloc, hctr']; exact hctr, by rw [hctr']; exact ha, hl, hf, hle, ?_, ?_⟩
  · rw [hff]; exact fl.2.2
  · rw [hff]; exact fl.1

/-- **A laid-out subtree carries the opening the trace holds.** On every trace satisfying its rows
and compressions, the opening `Res.tree` has the image's shape and the subtree's words carry its
chaining value (closed) or output (open). -/
theorem emit_sound (w : Nat → BitVec 64) (cb len : Nat) (k : Consts w cb) (hl : 0 < len)
    (hc : chunks len ≤ 2 ^ 32) : ∀ (S : Skel) (n a next cvn : Nat), S.Fits n → a + n ≤ chunks len →
    (∀ r ∈ (emit cb len S n a next cvn).rows, r.Sat w) →
    (∀ x ∈ (emit cb len S n a next cvn).insts, InstSat w x) →
    LocInv w (emit cb len S n a next cvn).loc ((emit cb len S n a next cvn).tree w) n a ∧
      ((emit cb len S n a next cvn).tree w).Fits len n a
  | .closed, n, a, next, cvn, f, _, _, _ => by
    refine ⟨fun i => ?_, f⟩
    simp [emit, Tree.chain, cvWords]
  | .chunk, n, a, next, cvn, f, ha, hr, hi => by
    simp only [Skel.Fits] at f
    subst f
    simp only [emit, List.mem_append, List.mem_singleton] at hr hi ⊢
    have ctr : u (w (next + imageWords (chunkSize len a))) = UInt32.ofNat a := by
      have := eq_u (hr _ (.inr rfl))
      rw [this, eval_const, u_ofNat]
    have leaf := leaf_sound w cb next (chunkSize len a) a k (chunkSize_pos hl (by omega))
      (chunkSize_le len a) (by omega) (fun r h => hr r (.inl h)) ctr hi
    exact ⟨⟨_, rfl, leaf⟩, rfl, imageOf_length _ _ _⟩
  | .join l r, n, a, next, cvn, f, ha, hr, hi => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    have kpos := splitAt_pos n
    simp only [emit, List.mem_append] at hr hi ⊢
    have il := emit_sound w cb len k hl hc l (splitAt n) a next cvn fl (by omega)
      (fun x h => hr x (.inl h)) (fun x h => hi x (.inl (.inl (.inl h))))
    have ir := emit_sound w cb len k hl hc r (n - splitAt n) (a + splitAt n) _ _ fr (by omega)
      (fun x h => hr x (.inr h)) (fun x h => hi x (.inl (.inl (.inr h))))
    have cl := chainOf_sound w cb k _ _ _ _ _ il.1 (fun x h => hi x (.inl (.inr h)))
    have cr := chainOf_sound w cb k _ _ _ _ _ ir.1 (fun x h => hi x (.inr h))
    refine ⟨⟨_, rfl, ?_⟩, two, il.2, ir.2⟩
    have z := k.small 0 (by decide)
    simp only [Nat.add_zero] at z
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

/-! ## Open chunks and their bytes -/

theorem emit_chunks (w : Nat → BitVec 64) (cb len : Nat) : ∀ (S : Skel) (n a next cvn c ib : Nat),
    S.Fits n → (c, ib) ∈ (emit cb len S n a next cvn).chunks →
    ((emit cb len S n a next cvn).tree w).chunkAt n a c = some (imageOf w ib (chunkSize len c)) ∧
      a ≤ c ∧ c < a + n
  | .closed, _, _, _, _, _, _, _, h => by simp [emit] at h
  | .chunk, n, a, next, cvn, c, ib, f, h => by
    simp only [Skel.Fits] at f
    simp only [emit, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [emit, Tree.chunkAt], Nat.le_refl _, by omega⟩
  | .join l r, n, a, next, cvn, c, ib, f, h => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    simp only [emit, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨e, lo, hi⟩ := emit_chunks w cb len l _ a next cvn c ib fl h
      refine ⟨?_, lo, by omega⟩
      simp only [Tree.chunkAt, hi, ↓reduceIte]; exact e
    · obtain ⟨e, lo, hi⟩ := emit_chunks w cb len r _ _ _ _ c ib fr h
      refine ⟨?_, by omega, by omega⟩
      simp only [Tree.chunkAt, show ¬ c < a + splitAt n by omega, ↓reduceIte]; exact e

/-- Every open chunk of a skeleton is laid out. -/
theorem emit_has (cb len : Nat) (isOpen : Nat → Bool) : ∀ (n a next cvn c : Nat), a ≤ c → c < a + n →
    isOpen c = true → ∃ ib, (c, ib) ∈ (emit cb len (Skel.of isOpen n a) n a next cvn).chunks := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a next cvn c lo hi oc
  have any : (List.range n).any (fun j => isOpen (a + j)) = true :=
    List.any_eq_true.2 ⟨c - a, List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' lo]; exact oc⟩
  rw [Skel.of]
  simp only [any, ↓reduceIte]
  split
  · refine ⟨next, ?_⟩
    simp only [emit, List.mem_singleton, Prod.mk.injEq, and_true]
    omega
  · have klt := splitAt_lt (n := n) (by omega)
    have kpos := splitAt_pos n
    simp only [emit, List.mem_append]
    by_cases h : c < a + splitAt n
    · obtain ⟨ib, m⟩ := ih _ klt a next cvn c lo h oc
      exact ⟨ib, .inl m⟩
    · obtain ⟨ib, m⟩ := ih (n - splitAt n) (by omega) (a + splitAt n) _ _ c (by omega) (by omega) oc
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
theorem emit_byte (w : Nat → BitVec 64) (cb len : Nat) (S : Skel) (n next cvn q : Nat) (f : S.Fits n)
    (hq : q < len) (m : (q / 1024, chunkBase (emit cb len S n 0 next cvn).chunks (q / 1024)) ∈
      (emit cb len S n 0 next cvn).chunks) :
    ((emit cb len S n 0 next cvn).tree w).byteAt n 0 q =
      some (UInt8.ofNat (PanZk.Solana.BankStep.imgByte w
        (chunkBase (emit cb len S n 0 next cvn).chunks (q / 1024)) (q % 1024))) := by
  obtain ⟨e, _, _⟩ := emit_chunks w cb len S n 0 next cvn _ _ f m
  unfold Tree.byteAt
  rw [e, Option.bind_some]
  exact PanZk.Solana.BankStep.imageOf_getElem w _ _ _ (by unfold chunkSize; omega)

/-! ## One side: an image by its opening, added to an accumulator -/

/-- The output words of an open node (a closed root has none). -/
def Loc.outLoc : Loc → OutLoc
  | .out o => o
  | .cv _ => ⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩

theorem emit_out (cb len : Nat) : ∀ (S : Skel) (n a next cvn : Nat), S ≠ .closed →
    (emit cb len S n a next cvn).loc = .out (emit cb len S n a next cvn).loc.outLoc
  | .closed, _, _, _, _, h => absurd rfl h
  | .chunk, _, _, _, _, _ => rfl
  | .join _ _, _, _, _, _, _ => rfl

/-- The opening of an image of `len` bytes with skeleton `S`: constants at `b`, its words after
them, closed chaining values from `cvb`. -/
def sideOf (len : Nat) (S : Skel) (cvb b : Nat) : Res := emit b len S (chunks len) 0 (b + constWords) cvb

/-- Where the side's root compressions, accumulator words and output coordinates live. -/
def sideRoot (len : Nat) (S : Skel) (cvb b : Nat) : Nat := (sideOf len S cvb b).next
def sideAcc (len : Nat) (S : Skel) (cvb b : Nat) : Nat := sideRoot len S cvb b + compWords * 32
def sideSum (len : Nat) (S : Skel) (cvb b i : Nat) : Nat := sideAcc len S cvb b + 2 * i + 1
/-- The first word after the side. -/
def sideEnd (len : Nat) (S : Skel) (cvb b : Nat) : Nat := sideAcc len S cvb b + 2048

/-- The AND rows of one side added (`add`) to or subtracted from the accumulator whose
coordinate `i` is word `accIn i`. -/
def sideRows (len : Nat) (S : Skel) (cvb : Nat) (add : Bool) (accIn : Fin 1024 → Nat) (b : Nat) :
    List SlabAndRow :=
  constRows b ++ (sideOf len S cvb b).rows ++
    (List.finRange 1024).flatMap fun i =>
      accRows add (accIn i) (coordLin (sideRoot len S cvb b) i.val) (sideAcc len S cvb b + 2 * i.val)
        (sideSum len S cvb b i.val)

/-- Its BLAKE3 compressions: the opening's, then the 32 root compressions. -/
def sideInsts (len : Nat) (S : Skel) (cvb b : Nat) : List (List Nat × List Nat) :=
  (sideOf len S cvb b).insts ++ rootInsts b (sideOf len S cvb b).loc.outLoc (sideRoot len S cvb b)

/-- **One side.** On every trace satisfying the rows and compressions of a side whose skeleton
fits the image and is not closed at the root, the opening the trace holds has the image's shape,
and each output coordinate is the input coordinate plus (`add`) or minus coordinate `i` of the
lattice hash of the opening's output, modulo `2^16`. -/
theorem sideRows_sound (len : Nat) (S : Skel) (cvb : Nat) (hl : 0 < len) (hc : chunks len ≤ 2 ^ 32)
    (hS : S.Fits (chunks len)) (hroot : S ≠ .closed) (add : Bool) (accIn : Fin 1024 → Nat) (b : Nat)
    (w : Nat → BitVec 64) (h : ∀ r ∈ sideRows len S cvb add accIn b, r.Sat w)
    (hb : ∀ x ∈ sideInsts len S cvb b, InstSat w x) :
    ((sideOf len S cvb b).tree w).Fits len (chunks len) 0 ∧
    ∃ o, ((sideOf len S cvb b).tree w).out (chunks len) 0 = some o ∧
      OutInv w (sideOf len S cvb b).loc.outLoc o ∧ ∀ i : Fin 1024, ((w (sideSum len S cvb b i.val)).toNat % 65536 : Int) =
        (((w (accIn i)).toNat % 65536 : Int) + (if add then 1 else -1) * ((o.lat i).val : Int)) % 65536 := by
  simp only [sideRows, List.mem_append] at h
  have k := consts_of b w (fun r hr => h r (.inl (.inl hr)))
  have e := emit_sound w b len k hl hc S (chunks len) 0 (b + constWords) cvb hS (by omega)
    (fun r hr => h r (.inl (.inr hr))) (fun x hx => hb x (List.mem_append_left _ hx))
  have hout := emit_out b len S (chunks len) 0 (b + constWords) cvb hroot
  refine ⟨e.2, ?_⟩
  have li := e.1
  simp only [sideInsts] at hb
  rw [hout] at li
  obtain ⟨o, ho, inv⟩ := li
  refine ⟨o, ho, inv, ?_⟩
  have hroot' := rootInsts_sound w b k _ o (sideRoot len S cvb b)
    (fun x hx => hb x (List.mem_append_right _ hx)) inv.cv inv.msg inv.len inv.flags inv.lenLe inv.rootLt
  intro ⟨i, hi⟩
  have acc := accRows_sound add (accIn ⟨i, hi⟩) (coordLin (sideRoot len S cvb b) i) (sideAcc len S cvb b + 2 * i)
    (sideSum len S cvb b i) w (fun r hr => h r (.inr (List.mem_flatMap.2 ⟨⟨i, hi⟩, List.mem_finRange _, hr⟩)))
  rw [acc]
  have word := hroot' (i / 32) (by omega) ⟨(i % 32) / 2, by omega⟩
  have x := congrArg UInt32.toNat word
  rw [u_toNat] at x
  have c := coord_eval (sideRoot len S cvb b) i w
  dsimp only at x
  rw [x] at c
  have lat : ((o.lat ⟨i, hi⟩).val : Int) =
      ((((coordLin (sideRoot len S cvb b) i).eval w).toNat % 65536 : Nat) : Int) := by
    rw [c]; rfl
  rw [lat, Int.natCast_emod]
  rfl

end PanZk.Solana.TreeSlab
