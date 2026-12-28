-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Preimage
import PanZk.Zkvm.SolanaSquaredDirectoryHeader

/-!
# The climbs of an edit, as loops

An edit climbs nine paths of 32 levels and one pair of 256. Written out they were most of the entry's 28,847
words, and what a verifier pays for a proof grows with the words of a program's regions, however few lanes
run. Here a region goes up two levels of a path and calls itself (`climbSrc`, region 20), and another goes up
one level of the pair (`spendSrc`, region 21). The entry says where the siblings are and what it starts with.

`climbM_bwp` and `spendM_bwp` say of the calls what `pathM_bwp` and `dualPath256M_bwp` say of the climbs
written out, with the siblings read from the heap.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire header_bwp)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
  (Canonical Node pair path checkCanonicalM checkCanonicalM_bwp pairM pairM_bwp selectM selectM_bwp)
open PanZk.Zkvm.MlDsaBook (wd wd_shift loopW bwp_loopW vs lanes_left)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask}
  {n : Nat} {es : ESt} {P : Permutation} {H : Comp} {Q : Asked}

/-! ## Paths of nodes -/

def nodeOf (f : Nat → Word) (j : Nat) : D50 := ⟨f j, f (j+1), f (j+2), f (j+3), f (j+4), f (j+5), f (j+6)⟩

/-- `k` nodes of seven words, one after another from the cell `p`. -/
def heapNodes (mem : Heap) (p : Word) (k : Nat) : List D50 := (List.range k).map fun j => nodeOf (wd mem p) (7*j)

theorem heapNodes_length (p : Word) (k : Nat) : (heapNodes mem p k).length = k := by simp [heapNodes]

theorem heapNodes_two (p : Word) (k : Nat) :
    heapNodes mem p (2*(k+1)) = nodeOf (wd mem p) 0 :: nodeOf (wd mem p) 7 :: heapNodes mem (p + w64 7) (2*k) := by
  unfold heapNodes
  rw [show 2*(k+1) = 2*k + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq, Nat.mul_zero, Nat.zero_add, true_and]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, nodeOf, wd_shift]
  congr 1 <;> congr 1 <;> omega

/-- A node returned as a cell of two pointers. -/
def heapNode (mem : Heap) (r : Word) : D50 :=
  let a := recAt mem (mem r).1
  let b := recAt mem (mem r).2
  ⟨a.a, a.b, a.c, a.d, b.a, b.b, b.c⟩

/-- One level: the node's sibling is `s`, and the low bit of `i` says on which side. -/
def levelM (s : Node) (i : Wire) (x : Node) : SemM Node := do
  checkCanonicalM s
  let side ← bit0W i
  let l ← selectM side s x
  let r ← selectM side x s
  pairM 27 l r

theorem levelM_bwp (hp : IsPerm P sponge) {s x : Node} {i : Wire} (hs : s.Lt n) (hx : x.Lt n) (hi : i.id < n) :
    SemBWP mem sponge C V g true n es (levelM s i x) (fun o m _ => n ≤ m ∧ o.Lt m ∧ Canonical (s.val V) ∧
      ∀ l, path P (s.val V :: l) (V i.id) (x.val V) = path P l (V i.id >>> 1) (o.val V)) := by
  unfold levelM
  refine (checkCanonicalM_bwp hs).step ?_
  intro _ _ _ _ ⟨_, can⟩
  bstep side hside
  refine (selectM_bwp (by omega) (hs.mono (by omega)) (hx.mono (by omega))).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (selectM_bwp (by omega) (hx.mono (by omega)) (hs.mono (by omega))).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  refine (pairM_bwp hp _ (ba.mono (by omega)) bb).weaken ?_
  intro o _ _ _ ⟨_, bo, eo, _⟩
  rw [hside, maskOf_getLsbD_zero] at ha hb
  refine ⟨by omega, bo, can, fun l => ?_⟩
  rw [eo, ha, hb, path]

def cClimb : Word := 20#64

def climbProg : SemM Wire := do
  let base ← arg0W
  let left ← arg1W
  let x : Node := ⟨⟨← carryInW 0, ← carryInW 1, ← carryInW 2, ← carryInW 3⟩, ← carryInW 4, ← carryInW 5, ← carryInW 6⟩
  let i ← carryInW 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let cells ← cellsM base 7
  let w := fun j => cells.toArray[j]?.getD zero
  let y ← levelM ⟨⟨w 0, w 1, w 2, w 3⟩, w 4, w 5, w 6⟩ i x
  let i1 ← shrW i 1
  let z ← levelM ⟨⟨w 7, w 8, w 9, w 10⟩, w 11, w 12, w 13⟩ i1 y
  let i2 ← shrW i1 1
  let left' ← left -w one
  let more ← neZeroW left'
  requireW (← orW more (← eqW i2 zero))
  let base' ← addKW base 7#64
  let lo ← allocD z.lo
  let hi ← allocD ⟨z.e, z.f, z.g, zero⟩
  let out ← consAllocW lo.fromHashPtr hi.fromHashPtr
  loopW cClimb more base' left' [z.lo.a, z.lo.b, z.lo.c, z.lo.d, z.e, z.f, z.g, i2] out.fromConsPtr

def climbSrc : SemSrc := SemM.regionC 20 "dir_climb" 1 8 climbProg

/-- `2 n` levels from the node in the first seven words carried, whose place is the eighth. -/
def climbC (P : Permutation) : RegionContract := fun mem p n cs ret => n ≠ 0#64 →
  (cs.getD 7 0#64).toNat < 2 ^ (2 * n.toNat) ∧ (∀ s ∈ heapNodes mem p (2 * n.toNat), Canonical s) ∧
    heapNode mem ret = path P (heapNodes mem p (2 * n.toNat)) (cs.getD 7 0#64) (nodeOf (fun j => cs.getD j 0#64) 0)

theorem climb_region {book : SemBook} (hp : IsPerm P sponge) (K : BookContracts book) (h20 : K 20 = climbC P) :
    RegionSatisfiesContract book sponge K climbSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h20]
  unfold climbProg arg0W arg1W carryInW
  simp only [pure_bind]
  bstep zero hz
  bstep one h1
  refine (header_bwp 7 zero (show (⟨0⟩ : Wire).id < _ by dsimp; omega)).step ?_
  intro cells k _ _ ⟨_, small, read⟩
  let w : Nat → Wire := fun j => (cells.toArray[j]? : Option Wire).getD zero
  have bw : ∀ j, (w j).id < k := fun j => by
    dsimp only [w]
    cases h : cells.toArray[j]? with
    | none => simp; omega
    | some u => exact small u (by simpa using Array.mem_of_getElem? h)
  have nd : ∀ m, k ≤ m → ∀ j, (⟨⟨w j, w (j+1), w (j+2), w (j+3)⟩, w (j+4), w (j+5), w (j+6)⟩ : Node).Lt m := fun m h j =>
    ⟨⟨Nat.lt_of_lt_of_le (bw _) h, Nat.lt_of_lt_of_le (bw _) h, Nat.lt_of_lt_of_le (bw _) h, Nat.lt_of_lt_of_le (bw _) h⟩,
      Nat.lt_of_lt_of_le (bw _) h, Nat.lt_of_lt_of_le (bw _) h, Nat.lt_of_lt_of_le (bw _) h⟩
  refine (levelM_bwp hp (nd _ (Nat.le_refl _) 0) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp <;> omega) (by dsimp; omega)).step ?_
  intro y _ _ _ ⟨_, by', can0, up0⟩
  bstep i1 hi1
  refine (levelM_bwp hp (nd _ (by omega) 7) (by'.mono (by omega)) (by omega)).step ?_
  intro z _ _ _ ⟨_, bz, can7, up7⟩
  bstep i2 hi2
  bstep left' hl
  bstep more hm
  bstep nought hn
  bstep ok hok
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, holds⟩
  bstep base' hb
  have bz' := bz.mono (show _ ≤ _ from Nat.le_refl _)
  obtain ⟨⟨z0, z1, z2, z3⟩, z4, z5, z6⟩ := bz
  refine (allocD_bwp (x := z.lo) ⟨by omega, by omega, by omega, by omega⟩).step ?_
  intro lo _ _ _ ⟨_, blo, elo⟩
  refine (allocD_bwp (x := ⟨z.e, z.f, z.g, zero⟩) ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro hi _ _ _ ⟨_, bhi, ehi⟩
  refine (bwp_consAllocW (by dsimp only [W.fromHashPtr]; omega) (by dsimp only [W.fromHashPtr]; omega)).step ?_
  intro out _ _ _ ⟨_, bout, eout, _⟩
  refine (bwp_loopW (by omega) (by omega) (by omega) (by dsimp only [W.fromConsPtr]; omega) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) rfl).weaken ?_
  intro ret _ _ _ ⟨done, again⟩ nz
  have v : ∀ i < 8, V (2 + i) = cs.getD i 0#64 := hvc
  have en : V left'.id = a1 - 1#64 := by rw [hl, h1]; exact congrArg (· - 1#64) e1
  obtain ⟨len, zero_iff⟩ := lanes_left nz en
  have base0 : V (⟨0⟩ : Wire).id = a0 := e0
  have s0 : (⟨⟨w 0, w (0+1), w (0+2), w (0+3)⟩, w (0+4), w (0+5), w (0+6)⟩ : Node).val V = nodeOf (wd mem a0) 0 := by
    simp only [Node.val, nodeOf, w, read _ (show 0 < 2*7 by decide), read _ (show 0+1 < 2*7 by decide), read _ (show 0+2 < 2*7 by decide),
      read _ (show 0+3 < 2*7 by decide), read _ (show 0+4 < 2*7 by decide), read _ (show 0+5 < 2*7 by decide), read _ (show 0+6 < 2*7 by decide), base0]
  have s7 : (⟨⟨w 7, w (7+1), w (7+2), w (7+3)⟩, w (7+4), w (7+5), w (7+6)⟩ : Node).val V = nodeOf (wd mem a0) 7 := by
    simp only [Node.val, nodeOf, w, read _ (show 7 < 2*7 by decide), read _ (show 7+1 < 2*7 by decide), read _ (show 7+2 < 2*7 by decide),
      read _ (show 7+3 < 2*7 by decide), read _ (show 7+4 < 2*7 by decide), read _ (show 7+5 < 2*7 by decide), read _ (show 7+6 < 2*7 by decide), base0]
  have from_ : (⟨⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩⟩ : Node).val V = nodeOf (fun j => cs.getD j 0#64) 0 := by
    simp only [Node.val, nodeOf]
    rw [← v 0 (by decide), ← v 1 (by decide), ← v 2 (by decide), ← v 3 (by decide), ← v 4 (by decide), ← v 5 (by decide), ← v 6 (by decide)]
  have place : V (⟨9⟩ : Wire).id = cs.getD 7 0#64 := v 7 (by decide)
  have next2 : V i2.id = V (⟨9⟩ : Wire).id >>> 1 >>> 1 := by rw [hi2, hi1]; rfl
  rw [s0] at can0
  rw [s7] at can7
  have goUp : ∀ l, path P (nodeOf (wd mem a0) 0 :: nodeOf (wd mem a0) 7 :: l) (cs.getD 7 0#64) (nodeOf (fun j => cs.getD j 0#64) 0) =
      path P l (V i2.id) (z.val V) := fun l => by
    have a := up0 (nodeOf (wd mem a0) 7 :: l)
    have b := up7 l
    rw [s0, from_, place] at a
    rw [s7] at b
    rw [a, next2, place]
    rw [show V i1.id = cs.getD 7 0#64 >>> 1 by rw [hi1, ← place]; rfl] at b
    exact b
  have sizes : ∀ k, (V i2.id).toNat < 2 ^ (2*k) → (cs.getD 7 0#64).toNat < 2 ^ (2*(k+1)) := fun k h => by
    rw [next2, place] at h
    simp only [BitVec.toNat_ushiftRight, show (1 : UInt8).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one] at h
    rw [show 2*(k+1) = 2*k + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    omega
  rw [len, heapNodes_two]
  by_cases fin : V left'.id = 0#64
  · have none : (V left'.id).toNat = 0 := zero_iff.1 fin
    have off : (V more.id).getLsbD 0 = false := by rw [hm, maskOf_getLsbD_zero, fin]; rfl
    have i0 : V i2.id = 0#64 := by
      have := holds rfl
      rw [hok, BitVec.getLsbD_or, off, hn, maskOf_getLsbD_zero, hz] at this
      simpa using this
    have node : heapNode mem (V ret.id) = z.val V := by
      have pair : mem (V out.fromConsPtr.id) = (V lo.fromHashPtr.id, V hi.fromHashPtr.id) := eout rfl
      have a : recAt mem (V lo.fromHashPtr.id) = z.lo.v V := elo rfl
      have b : recAt mem (V hi.fromHashPtr.id) = (⟨z.e, z.f, z.g, zero⟩ : DW).v V := ehi rfl
      unfold heapNode
      rw [done off, pair]
      dsimp only
      rw [a, b]
      rfl
    rw [none]
    refine ⟨sizes 0 (by rw [i0]; decide), ?_, ?_⟩
    · intro s hs
      simp only [heapNodes, Nat.mul_zero, List.range_zero, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact can0
      · exact can7
    · rw [goUp, node]; rfl
  · have on : (V more.id).getLsbD 0 = true := by rw [hm, maskOf_getLsbD_zero, decide_eq_true_eq]; exact fin
    obtain ⟨_, _, call⟩ := again on
    have said := call rfl
    rw [show cClimb.toNat = 20 from rfl, h20] at said
    obtain ⟨lt, cans, ends⟩ := said fin
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at lt
    have b7 : V base'.id = a0 + w64 7 := by rw [hb, base0]; rfl
    rw [b7] at cans ends
    refine ⟨sizes _ lt, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact can0
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact can7
        · exact cans s hs
    · rw [goUp, ends]; rfl

def climbM (base : Word) (i : Wire) (x : Node) : SemM Node := do
  let region ← constW cClimb
  let p ← constW base
  let steps ← constW 16#64
  let r ← callW region p steps [x.lo.a, x.lo.b, x.lo.c, x.lo.d, x.e, x.f, x.g, i]
  let two ← consReadW r.toConsPtr
  let lo ← readD two.1
  let hi ← readD two.2
  return ⟨lo, hi.a, hi.b, hi.c⟩

/-- What is asked of a region 20 that a program calls. -/
def Climbs (P : Permutation) (mem : Heap) (C : SRec → Prop) : Prop :=
  ∀ r, C r → r.region = cClimb → r.status = 0#64 → climbC P mem r.arg0 r.arg1 r.carry r.ret

theorem climbM_bwp (hC : Climbs P mem C) (base : Word) {i : Wire} {x : Node} (hi : i.id < n) (hx : x.Lt n) :
    SemBWP mem sponge C V g true n es (climbM base i x) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      (V i.id).toNat < 2 ^ 32 ∧ (∀ s ∈ heapNodes mem base 32, Canonical s) ∧
      o.val V = path P (heapNodes mem base 32) (V i.id) (x.val V)) := by
  unfold climbM
  bstep region hr
  bstep p hp
  bstep steps hs
  obtain ⟨⟨x0, x1, x2, x3⟩, x4, x5, x6⟩ := hx
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro r _ _ _ ⟨_, br, call, _⟩
  refine (bwp_consReadW (p := r.toConsPtr) br).step ?_
  intro two _ _ _ ⟨_, b1, b2, e2, _⟩
  refine (readD_bwp b1).step ?_
  intro lo _ _ _ ⟨_, bl, el⟩
  refine (readD_bwp (Nat.lt_of_lt_of_le b2 (by omega))).step ?_
  intro hi' _ _ _ ⟨_, bh, eh⟩
  have said := hC _ (call rfl) hr rfl
  rw [show V steps.id = 16#64 from hs, show V p.id = base from hp] at said
  obtain ⟨lt, cans, ends⟩ := said (show (16#64 : Word) ≠ 0#64 by decide)
  refine .pure fun _ _ _ => ⟨by omega, ⟨bl.mono (by omega), bh.a, bh.b, bh.c⟩, lt, cans, ?_⟩
  have a : V two.1.id = (mem (V r.id)).1 := (e2 rfl).1
  have b : V two.2.id = (mem (V r.id)).2 := (e2 rfl).2
  have l := el rfl
  have h := eh rfl
  rw [a] at l
  rw [b] at h
  refine Eq.trans ?_ ends
  unfold heapNode
  rw [← l, ← h]
  rfl

/-! ## The empty tree -/

/-- The root of a tree of `d` levels whose leaves are all `leaf`. -/
def emptyTree (P : Permutation) : Nat → D50 → D50
  | 0, leaf => leaf
  | d + 1, leaf =>
    let sub := emptyTree P d leaf
    pair P 27 sub sub

/-- From the leaves up instead of from the root down. -/
theorem emptyTree_up (P : Permutation) : ∀ (d : Nat) (x : D50), emptyTree P (d+1) x = emptyTree P d (pair P 27 x x)
  | 0, _ => rfl
  | d+1, x => by
    show pair P 27 (emptyTree P (d+1) x) (emptyTree P (d+1) x) = _
    rw [emptyTree_up P d x]; rfl

def cEmpty : Word := 22#64

/-- One level of a tree whose two halves are the same. -/
def emptyProg : SemM Wire := do
  let left ← arg1W
  let x : Node := ⟨⟨← carryInW 0, ← carryInW 1, ← carryInW 2, ← carryInW 3⟩, ← carryInW 4, ← carryInW 5, ← carryInW 6⟩
  let zero ← constW 0#64
  let one ← constW 1#64
  let y ← pairM 27 x x
  let left' ← left -w one
  let more ← neZeroW left'
  let lo ← allocD y.lo
  let hi ← allocD ⟨y.e, y.f, y.g, zero⟩
  let out ← consAllocW lo.fromHashPtr hi.fromHashPtr
  loopW cEmpty more zero left' [y.lo.a, y.lo.b, y.lo.c, y.lo.d, y.e, y.f, y.g] out.fromConsPtr

def emptySrc : SemSrc := SemM.regionC 22 "dir_empty" 1 7 emptyProg

def emptyC (P : Permutation) : RegionContract := fun mem _ n cs ret => n ≠ 0#64 →
  heapNode mem ret = emptyTree P n.toNat (nodeOf (fun j => cs.getD j 0#64) 0)

theorem empty_region {book : SemBook} (hp : IsPerm P sponge) (K : BookContracts book) (h22 : K 22 = emptyC P) :
    RegionSatisfiesContract book sponge K emptySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h22]
  unfold emptyProg arg1W carryInW
  simp only [pure_bind]
  bstep zero hz
  bstep one h1
  refine (pairM_bwp hp 27 (a := ⟨⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩⟩) (b := ⟨⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩⟩)
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp <;> omega) (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp <;> omega)).step ?_
  intro y _ _ _ ⟨_, ⟨⟨y0, y1, y2, y3⟩, y4, y5, y6⟩, ey, _⟩
  bstep left' hl
  bstep more hm
  refine (allocD_bwp (x := y.lo) ⟨by omega, by omega, by omega, by omega⟩).step ?_
  intro lo _ _ _ ⟨_, blo, elo⟩
  refine (allocD_bwp (x := ⟨y.e, y.f, y.g, zero⟩) ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro hi _ _ _ ⟨_, bhi, ehi⟩
  refine (bwp_consAllocW (by dsimp only [W.fromHashPtr]; omega) (by dsimp only [W.fromHashPtr]; omega)).step ?_
  intro out _ _ _ ⟨_, bout, eout, _⟩
  refine (bwp_loopW (by omega) (by omega) (by omega) (by dsimp only [W.fromConsPtr]; omega) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) rfl).weaken ?_
  intro ret _ _ _ ⟨done, again⟩ nz
  have v : ∀ i < 7, V (2 + i) = cs.getD i 0#64 := hvc
  have en : V left'.id = a1 - 1#64 := by rw [hl, h1]; exact congrArg (· - 1#64) e1
  obtain ⟨len, zero_iff⟩ := lanes_left nz en
  have from_ : (⟨⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩⟩ : Node).val V = nodeOf (fun j => cs.getD j 0#64) 0 := by
    simp only [Node.val, nodeOf]
    rw [← v 0 (by decide), ← v 1 (by decide), ← v 2 (by decide), ← v 3 (by decide), ← v 4 (by decide), ← v 5 (by decide), ← v 6 (by decide)]
  rw [from_] at ey
  rw [len, emptyTree_up, ← ey]
  by_cases fin : V left'.id = 0#64
  · have none : (V left'.id).toNat = 0 := zero_iff.1 fin
    have off : (V more.id).getLsbD 0 = false := by rw [hm, maskOf_getLsbD_zero, fin]; rfl
    have pair_ : mem (V out.fromConsPtr.id) = (V lo.fromHashPtr.id, V hi.fromHashPtr.id) := eout rfl
    have a : recAt mem (V lo.fromHashPtr.id) = y.lo.v V := elo rfl
    have b : recAt mem (V hi.fromHashPtr.id) = (⟨y.e, y.f, y.g, zero⟩ : DW).v V := ehi rfl
    unfold heapNode
    rw [none, done off, pair_]
    dsimp only
    rw [a, b]
    rfl
  · have on : (V more.id).getLsbD 0 = true := by rw [hm, maskOf_getLsbD_zero, decide_eq_true_eq]; exact fin
    obtain ⟨_, _, call⟩ := again on
    have said := call rfl
    rw [show cEmpty.toNat = 22 from rfl, h22] at said
    exact said fin

/-- What is asked of a region 22 that a program calls. -/
def Empties (P : Permutation) (mem : Heap) (C : SRec → Prop) : Prop :=
  ∀ r, C r → r.region = cEmpty → r.status = 0#64 → emptyC P mem r.arg0 r.arg1 r.carry r.ret

/-- The empty tree of 32 levels over `x`. -/
def emptyM (x : Node) : SemM Node := do
  let region ← constW cEmpty
  let zero ← constW 0#64
  let steps ← constW 32#64
  let r ← callW region zero steps [x.lo.a, x.lo.b, x.lo.c, x.lo.d, x.e, x.f, x.g]
  let two ← consReadW r.toConsPtr
  let lo ← readD two.1
  let hi ← readD two.2
  return ⟨lo, hi.a, hi.b, hi.c⟩

theorem emptyM_bwp (hC : Empties P mem C) {x : Node} (hx : x.Lt n) :
    SemBWP mem sponge C V g true n es (emptyM x) (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.val V = emptyTree P 32 (x.val V)) := by
  unfold emptyM
  bstep region hr
  bstep zero hz
  bstep steps hs
  obtain ⟨⟨x0, x1, x2, x3⟩, x4, x5, x6⟩ := hx
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro r _ _ _ ⟨_, br, call, _⟩
  refine (bwp_consReadW (p := r.toConsPtr) br).step ?_
  intro two _ _ _ ⟨_, b1, b2, e2, _⟩
  refine (readD_bwp b1).step ?_
  intro lo _ _ _ ⟨_, bl, el⟩
  refine (readD_bwp (Nat.lt_of_lt_of_le b2 (by omega))).step ?_
  intro hi' _ _ _ ⟨_, bh, eh⟩
  have said := hC _ (call rfl) hr rfl
  rw [show V steps.id = 32#64 from hs] at said
  have ends := said (show (32#64 : Word) ≠ 0#64 by decide)
  refine .pure fun _ _ _ => ⟨by omega, ⟨bl.mono (by omega), bh.a, bh.b, bh.c⟩, ?_⟩
  have l := el rfl
  have h := eh rfl
  rw [show V two.1.id = (mem (V r.id)).1 from (e2 rfl).1] at l
  rw [show V two.2.id = (mem (V r.id)).2 from (e2 rfl).2] at h
  refine Eq.trans ?_ ends
  unfold heapNode
  rw [← l, ← h]
  rfl

/-! ## The pair of paths to a spent fee -/

/-- `k` digests, one after another from the cell `p`. -/
def heapDigests (mem : Heap) (p : Word) (k : Nat) : List Dg := (List.range k).map fun j => dgS (wd mem p) (4*j)

theorem heapDigests_succ (p : Word) (k : Nat) :
    heapDigests mem p (k+1) = dgS (wd mem p) 0 :: heapDigests mem (p + w64 2) k := by
  unfold heapDigests
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq, Nat.mul_zero, true_and]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, dgS, wd_shift]
  congr 1 <;> congr 1 <;> omega

def cSpend : Word := 21#64

def levelPairM (s x y : DW) (i : Wire) : SemM (DW × DW) := do
  let side ← bit0W i
  let a ← hashD (← muxD side s x) (← muxD side x s)
  let b ← hashD (← muxD side s y) (← muxD side y s)
  return (a, b)

/-- One level more below a path. -/
theorem extends_cons {s a b x z : Dg} {l : List Dg} {i : Nat}
    (left : a = if decide (i % 2 = 1) then s else x) (right : b = if decide (i % 2 = 1) then x else s)
    (hash : Q a b) (h : DirectoryFrame.ExtendsPath H Q l (i / 2) (H a b) z) :
    DirectoryFrame.ExtendsPath H Q (s :: l) i x z := by
  intro tail hi r p
  have step := h tail hi r p
  simp only [List.cons_append, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ l.length) 2 hi]
  rw [Path, show (i + 2 ^ l.length * hi * 2) % 2 = i % 2 by omega,
    show (i + 2 ^ l.length * hi * 2) / 2 = i / 2 + 2 ^ l.length * hi by omega]
  by_cases bit : i % 2 = 1 <;> simp [bit] at left right ⊢ <;> subst a <;> subst b <;> exact ⟨hash, step⟩

private theorem odd (w : Word) : w.getLsbD 0 = decide (w.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

theorem levelPairM_bwp (hs : IsComp H Q sponge) {s x y : DW} {i : Wire} (bs : s.Lt n) (bx : x.Lt n) (by' : y.Lt n)
    (hi : i.id < n) :
    SemBWP mem sponge C V g true n es (levelPairM s x y i) (fun o m _ => n ≤ m ∧ o.1.Lt m ∧ o.2.Lt m ∧
      ∀ l za zb, DirectoryFrame.ExtendsPath H Q l ((V i.id).toNat / 2) (o.1.v V) za →
        DirectoryFrame.ExtendsPath H Q l ((V i.id).toNat / 2) (o.2.v V) zb →
        DirectoryFrame.ExtendsPath H Q (s.v V :: l) (V i.id).toNat (x.v V) za ∧
        DirectoryFrame.ExtendsPath H Q (s.v V :: l) (V i.id).toNat (y.v V) zb) := by
  unfold levelPairM
  bstep side hside
  refine (muxD_bwp (by omega) (bs.mono (by omega)) (bx.mono (by omega))).step ?_
  intro a1 _ _ _ ⟨_, b1, e1⟩
  refine (muxD_bwp (by omega) (bx.mono (by omega)) (bs.mono (by omega))).step ?_
  intro a2 _ _ _ ⟨_, b2, e2⟩
  refine (hashD_bwp hs (b1.mono (by omega)) b2).step ?_
  intro a _ _ _ ⟨_, ba, ea⟩
  refine (muxD_bwp (by omega) (bs.mono (by omega)) (by'.mono (by omega))).step ?_
  intro c1 _ _ _ ⟨_, b3, e3⟩
  refine (muxD_bwp (by omega) (by'.mono (by omega)) (bs.mono (by omega))).step ?_
  intro c2 _ _ _ ⟨_, b4, e4⟩
  refine (hashD_bwp hs (b3.mono (by omega)) b4).step ?_
  intro b _ _ _ ⟨_, bb, eb⟩
  refine .pure fun _ _ _ => ⟨by omega, ba.mono (by omega), bb, fun l za zb pa pb => ?_⟩
  rw [hside, maskOf_getLsbD_zero, odd] at e1 e2 e3 e4
  dsimp only at pa pb
  rw [(ea rfl).1] at pa
  rw [(eb rfl).1] at pb
  exact ⟨extends_cons e1 e2 (ea rfl).2 pa, extends_cons e3 e4 (eb rfl).2 pb⟩

/-- One level of both paths, whose siblings are the same. -/
def spendProg : SemM Wire := do
  let base ← arg0W
  let left ← arg1W
  let x : DW := ⟨← carryInW 0, ← carryInW 1, ← carryInW 2, ← carryInW 3⟩
  let y : DW := ⟨← carryInW 4, ← carryInW 5, ← carryInW 6, ← carryInW 7⟩
  let i ← carryInW 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let cells ← cellsM base 2
  let w := fun j => cells.toArray[j]?.getD zero
  let up ← levelPairM ⟨w 0, w 1, w 2, w 3⟩ x y i
  let i1 ← shrW i 1
  let left' ← left -w one
  let more ← neZeroW left'
  requireW (← orW more (← eqW i1 zero))
  let base' ← addKW base 2#64
  let a ← allocD up.1
  let b ← allocD up.2
  let out ← consAllocW a.fromHashPtr b.fromHashPtr
  loopW cSpend more base' left' (up.1.wires ++ up.2.wires ++ [i1]) out.fromConsPtr

def spendSrc : SemSrc := SemM.regionC 21 "dir_spend" 1 9 spendProg

def spendC (H : Comp) (Q : Asked) : RegionContract := fun mem p n cs ret => n ≠ 0#64 →
  (cs.getD 8 0#64).toNat < 2 ^ n.toNat ∧
    DirectoryFrame.ExtendsPath H Q (heapDigests mem p n.toNat) (cs.getD 8 0#64).toNat (dgAt cs 0) (recAt mem (mem ret).1) ∧
    DirectoryFrame.ExtendsPath H Q (heapDigests mem p n.toNat) (cs.getD 8 0#64).toNat (dgAt cs 4) (recAt mem (mem ret).2)

theorem spend_region {book : SemBook} (hs : IsComp H Q sponge) (K : BookContracts book) (h21 : K 21 = spendC H Q) :
    RegionSatisfiesContract book sponge K spendSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h21]
  unfold spendProg arg0W arg1W carryInW
  simp only [pure_bind]
  bstep zero hz
  bstep one h1
  refine (header_bwp 2 zero (show (⟨0⟩ : Wire).id < _ by dsimp; omega)).step ?_
  intro cells k _ _ ⟨_, small, read⟩
  let w : Nat → Wire := fun j => (cells.toArray[j]? : Option Wire).getD zero
  have bw : ∀ j, (w j).id < k := fun j => by
    dsimp only [w]
    cases h : cells.toArray[j]? with
    | none => simp; omega
    | some u => exact small u (by simpa using Array.mem_of_getElem? h)
  refine (levelPairM_bwp hs (s := ⟨w 0, w 1, w 2, w 3⟩) (x := ⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩) (y := ⟨⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩⟩) (i := ⟨10⟩)
    ⟨bw 0, bw 1, bw 2, bw 3⟩ (by refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega) (by dsimp; omega)).step ?_
  intro up _ _ _ ⟨_, bu, bv, goUp⟩
  bstep i1 hi1
  bstep left' hl
  bstep more hm
  bstep nought hn
  bstep ok hok
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, holds⟩
  bstep base' hb
  refine (allocD_bwp (bu.mono (by omega))).step ?_
  intro a _ _ _ ⟨_, ba, ea⟩
  refine (allocD_bwp (bv.mono (by omega))).step ?_
  intro b _ _ _ ⟨_, bb, eb⟩
  refine (bwp_consAllocW (by dsimp only [W.fromHashPtr]; omega) (by dsimp only [W.fromHashPtr]; omega)).step ?_
  intro out _ _ _ ⟨_, bout, eout, _⟩
  obtain ⟨u0, u1, u2, u3⟩ := bu
  obtain ⟨v0, v1, v2, v3⟩ := bv
  refine (bwp_loopW (by omega) (by omega) (by omega) (by dsimp only [W.fromConsPtr]; omega) (fun u hu => by
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) rfl).weaken ?_
  intro ret _ _ _ ⟨done, again⟩ nz
  have v : ∀ i < 9, V (2 + i) = cs.getD i 0#64 := hvc
  have en : V left'.id = a1 - 1#64 := by rw [hl, h1]; exact congrArg (· - 1#64) e1
  obtain ⟨len, zero_iff⟩ := lanes_left nz en
  have base0 : V (⟨0⟩ : Wire).id = a0 := e0
  have place : V (⟨10⟩ : Wire).id = cs.getD 8 0#64 := v 8 (by decide)
  have sib : (⟨w 0, w 1, w 2, w 3⟩ : DW).v V = dgS (wd mem a0) 0 := by
    simp only [DW.v, dgS, w, read _ (show 0 < 2*2 by decide), read _ (show 1 < 2*2 by decide), read _ (show 2 < 2*2 by decide),
      read _ (show 3 < 2*2 by decide), base0, Nat.zero_add]
  have fx : (⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩ : DW).v V = dgAt cs 0 :=
    Dg.ext (v 0 (by decide)) (v 1 (by decide)) (v 2 (by decide)) (v 3 (by decide))
  have fy : (⟨⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩⟩ : DW).v V = dgAt cs 4 :=
    Dg.ext (v 4 (by decide)) (v 5 (by decide)) (v 6 (by decide)) (v 7 (by decide))
  have half : (V i1.id).toNat = (cs.getD 8 0#64).toNat / 2 := by
    rw [hi1, ← place, BitVec.toNat_ushiftRight, show (1 : UInt8).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [sib, fx, fy, place] at goUp
  rw [len, heapDigests_succ]
  by_cases fin : V left'.id = 0#64
  · have none : (V left'.id).toNat = 0 := zero_iff.1 fin
    have off : (V more.id).getLsbD 0 = false := by rw [hm, maskOf_getLsbD_zero, fin]; rfl
    have i0 : V i1.id = 0#64 := by
      have := holds rfl
      rw [hok, BitVec.getLsbD_or, off, hn, maskOf_getLsbD_zero, hz] at this
      simpa using this
    have h0 : (cs.getD 8 0#64).toNat / 2 = 0 := by rw [← half, i0]; rfl
    have pair : mem (V out.fromConsPtr.id) = (V a.fromHashPtr.id, V b.fromHashPtr.id) := eout rfl
    have one : recAt mem (mem (V ret.id)).1 = up.1.v V := by rw [done off, pair]; exact ea rfl
    have two : recAt mem (mem (V ret.id)).2 = up.2.v V := by rw [done off, pair]; exact eb rfl
    have nil : ∀ z, DirectoryFrame.ExtendsPath H Q [] ((cs.getD 8 0#64).toNat / 2) z z := fun z tail hi r p => by
      rw [h0]; simpa using p
    rw [none, one, two]
    have both := goUp [] _ _ (nil _) (nil _)
    exact ⟨by rw [Nat.zero_add, Nat.pow_one]; omega, both.1, both.2⟩
  · have on : (V more.id).getLsbD 0 = true := by rw [hm, maskOf_getLsbD_zero, decide_eq_true_eq]; exact fin
    obtain ⟨_, _, call⟩ := again on
    have said := call rfl
    rw [show cSpend.toNat = 21 from rfl, h21] at said
    obtain ⟨lt, p, q⟩ := said fin
    have c8 : (vs V (up.1.wires ++ up.2.wires ++ [i1])).getD 8 0#64 = V i1.id := by simp [vs, DW.wires]
    have c0 : dgAt (vs V (up.1.wires ++ up.2.wires ++ [i1])) 0 = up.1.v V := by simp [vs, dgAt, DW.wires, DW.v]
    have c4 : dgAt (vs V (up.1.wires ++ up.2.wires ++ [i1])) 4 = up.2.v V := by simp [vs, dgAt, DW.wires, DW.v]
    have b2 : V base'.id = a0 + w64 2 := by rw [hb, base0]; rfl
    rw [c8, half] at lt p q
    rw [c0, b2] at p
    rw [c4, b2] at q
    have both := goUp _ _ _ p q
    refine ⟨?_, both.1, both.2⟩
    have := (cs.getD 8 0#64).toNat.div_add_mod 2
    have m := Nat.mod_lt (cs.getD 8 0#64).toNat (show 0 < 2 by decide)
    rw [Nat.pow_succ]
    generalize 2 ^ (V left'.id).toNat = b at *
    omega

/-- 64 levels of both paths, from the siblings at the cell `base`. -/
def spendLegM (base : Word) (x y : DW) (i : Wire) : SemM (DW × DW) := do
  let region ← constW cSpend
  let steps ← constW 64#64
  let p ← constW base
  let r ← callW region p steps (x.wires ++ y.wires ++ [i])
  let two ← consReadW r.toConsPtr
  let a ← readD two.1
  let b ← readD two.2
  return (a, b)

/-- What is asked of a region 21 that a program calls. -/
def Spends (H : Comp) (Q : Asked) (mem : Heap) (C : SRec → Prop) : Prop :=
  ∀ r, C r → r.region = cSpend → r.status = 0#64 → spendC H Q mem r.arg0 r.arg1 r.carry r.ret

theorem spendLegM_bwp (hC : Spends H Q mem C) (base : Word) {x y : DW} {i : Wire} (bx : x.Lt n) (by' : y.Lt n) (hi : i.id < n) :
    SemBWP mem sponge C V g true n es (spendLegM base x y i) (fun o m _ => n ≤ m ∧ o.1.Lt m ∧ o.2.Lt m ∧
      DirectoryFrame.ExtendsPath H Q (heapDigests mem base 64) (V i.id).toNat (x.v V) (o.1.v V) ∧
      DirectoryFrame.ExtendsPath H Q (heapDigests mem base 64) (V i.id).toNat (y.v V) (o.2.v V)) := by
  unfold spendLegM
  bstep region hr
  bstep steps hs
  bstep p hp
  have bx := bx; have by' := by'
  obtain ⟨x0, x1, x2, x3⟩ := bx
  obtain ⟨y0, y1, y2, y3⟩ := by'
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => by
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro r _ _ _ ⟨_, br, call, _⟩
  refine (bwp_consReadW (p := r.toConsPtr) br).step ?_
  intro two _ _ _ ⟨_, b1, b2, e2, _⟩
  refine (readD_bwp b1).step ?_
  intro a _ _ _ ⟨_, ba, ea⟩
  refine (readD_bwp (Nat.lt_of_lt_of_le b2 (by omega))).step ?_
  intro b _ _ _ ⟨_, bb, eb⟩
  have said := hC _ (call rfl) hr rfl
  rw [show V steps.id = 64#64 from hs, show V p.id = base from hp] at said
  obtain ⟨_, one, other⟩ := said (show (64#64 : Word) ≠ 0#64 by decide)
  have c8 : ((x.wires ++ y.wires ++ [i]).map fun w => V w.id).getD 8 0#64 = V i.id := by simp [DW.wires]
  have c0 : dgAt ((x.wires ++ y.wires ++ [i]).map fun w => V w.id) 0 = x.v V := by simp [dgAt, DW.wires, DW.v]
  have c4 : dgAt ((x.wires ++ y.wires ++ [i]).map fun w => V w.id) 4 = y.v V := by simp [dgAt, DW.wires, DW.v]
  rw [c8, c0] at one
  rw [c8, c4] at other
  have l := ea rfl
  have h := eb rfl
  rw [show V two.1.id = (mem (V r.id)).1 from (e2 rfl).1] at l
  rw [show V two.2.id = (mem (V r.id)).2 from (e2 rfl).2] at h
  refine .pure fun _ _ _ => ⟨by omega, ba.mono (by omega), bb, ?_, ?_⟩
  · dsimp only; rw [l]; exact one
  · dsimp only; rw [h]; exact other

/-- Both paths of 256 levels, of which each word of the place is 64. -/
def spendM (base : Word) (index x y : DW) : SemM (DW × DW) := do
  let a ← spendLegM base x y index.a
  let b ← spendLegM (base + w64 128) a.1 a.2 index.b
  let c ← spendLegM (base + w64 256) b.1 b.2 index.c
  spendLegM (base + w64 384) c.1 c.2 index.d

def spendSiblings (mem : Heap) (base : Word) : List Dg :=
  heapDigests mem base 64 ++ (heapDigests mem (base + w64 128) 64 ++
    (heapDigests mem (base + w64 256) 64 ++ heapDigests mem (base + w64 384) 64))

theorem heapDigests_length (p : Word) (k : Nat) : (heapDigests mem p k).length = k := by simp [heapDigests]

private theorem four {la lb lc ld : List Dg} (ha : la.length = 64) (hb : lb.length = 64) (hc : lc.length = 64)
    {x v a b c r : Dg} (pa : DirectoryFrame.ExtendsPath H Q la x.a.toNat v a) (pb : DirectoryFrame.ExtendsPath H Q lb x.b.toNat a b)
    (pc : DirectoryFrame.ExtendsPath H Q lc x.c.toNat b c) (pd : DirectoryFrame.ExtendsPath H Q ld x.d.toNat c r) :
    Path H Q (la ++ (lb ++ (lc ++ ld))) x.nat v r := by
  have p := pa _ _ _ (pb _ _ _ (pc _ _ _ (pd [] 0 r ⟨rfl, rfl⟩)))
  simp only [ha, hb, hc, List.append_nil, Nat.mul_zero, Nat.add_zero] at p
  exact p

theorem spendM_bwp (hC : Spends H Q mem C) (base : Word) {index x y : DW} (bi : index.Lt n) (bx : x.Lt n) (by' : y.Lt n) :
    SemBWP mem sponge C V g true n es (spendM base index x y) (fun o m _ => n ≤ m ∧ o.1.Lt m ∧ o.2.Lt m ∧
      ∃ l : List Dg, l.length = 256 ∧ Path H Q l (index.v V).nat (x.v V) (o.1.v V) ∧ Path H Q l (index.v V).nat (y.v V) (o.2.v V)) := by
  unfold spendM
  refine (spendLegM_bwp hC base bx by' bi.a).step ?_
  intro a _ _ _ ⟨_, a1, a2, pa, qa⟩
  refine (spendLegM_bwp hC _ a1 a2 (Nat.lt_of_lt_of_le bi.b (by omega))).step ?_
  intro b _ _ _ ⟨_, b1, b2, pb, qb⟩
  refine (spendLegM_bwp hC _ b1 b2 (Nat.lt_of_lt_of_le bi.c (by omega))).step ?_
  intro c _ _ _ ⟨_, c1, c2, pc, qc⟩
  refine (spendLegM_bwp hC _ c1 c2 (Nat.lt_of_lt_of_le bi.d (by omega))).weaken ?_
  intro d _ _ _ ⟨_, d1, d2, pd, qd⟩
  exact ⟨by omega, d1, d2, spendSiblings mem base, by simp [spendSiblings, heapDigests_length],
    four (heapDigests_length _ _) (heapDigests_length _ _) (heapDigests_length _ _) pa pb pc pd,
    four (heapDigests_length _ _) (heapDigests_length _ _) (heapDigests_length _ _) qa qb qc qd⟩

#assert_std_axioms empty_region emptyM_bwp climb_region climbM_bwp heapDigests_succ levelPairM_bwp spend_region spendM_bwp
end PanZk.Zkvm.SolanaSquared.DirectoryEditChild
