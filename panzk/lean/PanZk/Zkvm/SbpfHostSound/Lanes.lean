-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfHost
import PanZk.Zkvm.SbpfSparseSound.WholeBook

/-!
# `PanZk.Zkvm.SbpfHostSound.Lanes`: what the lanes that read an ask have checked

`AskLane`, `BlockLane`, `OutLane`: of a lane of `host_ask`, `host_block` and `host_out`, the cells it read and the lane it goes on in.
-/

namespace PanZk.Zkvm.SbpfHost

open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChiplets (badBit requireZerosW domSbpfCalls)
open PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SbpfSparseSound
open Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## Asks -/

def chainD (H : Dig → Dig → Dig) (s : Dig) (l : List Dig) : Dig := l.foldl H s

/-- The blocks that `chainD` hashes, in order. -/
def chainBlocksD (H : Dig → Dig → Dig) : Dig → List Dig → List (Dig × Dig)
  | _, [] => []
  | s, b :: l => (s, b) :: chainBlocksD H (H s b) l

/-- The two cells of 32 bytes. -/
def pair (d : Dig) : List Cell := [(d.1, d.2.1), (d.2.2.1, d.2.2.2)]

/-- An ask: the units before it and what it took, its addresses, its state and its blocks. -/
structure Ask where
  spent : Word
  units : Word
  /-- `r1`, `r2` and `r4`: where the state is, the blocks, and where the answer goes. -/
  state : Word
  blocks : Word
  out : Word
  from_ : Dig
  over : List Dig

/-- The cells of an ask that `H` answers. -/
def Ask.cells (H : Dig → Dig → Dig) (a : Ask) : List Cell :=
  [(askNumber, a.spent), (a.units, a.state), (a.blocks, BitVec.ofNat 64 a.over.length), (a.out, 0#64), (a.state, readTag)] ++ pair a.from_ ++
    [(a.blocks, BitVec.ofNat 64 a.over.length <<< 5 + readBit)] ++ a.over.flatMap pair ++ [(a.out, writeTag)] ++ pair (chainD H a.from_ a.over) ++ [(0#64, 0#64)]

/-- The last record: `O` is at `state`. -/
structure Last where
  spent : Word
  units : Word
  state : Word
  a1 : Word
  a2 : Word
  a3 : Word

def Last.cells (l : Last) (O : Dig) : List Cell :=
  [(askNumber, l.spent), (l.units, l.state), (l.a1, l.a2), (l.a3, 1#64), (l.state, readTag)] ++ pair O ++ [(0#64, 0#64)]

/-! ## The lanes -/

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig}

theorem cellW_wp {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {a : W .u64} {k : Word} (ha : a.id < n) :
    SemBWP mem sponge CallOk V g true n es (cellW a k) (fun o n' _ => n < n' ∧ o.1.id < n' ∧ o.2.id < n' ∧ (V o.1.id, V o.2.id) = mem (V a.id + k)) := by
  unfold cellW
  refine (SemBWP.of_semWP (wp_addKW ha)).step ?_; intro p n1 _ _ ⟨a1, b1, _, v1⟩
  refine (bwp_consReadW (p := p.toConsPtr) b1).weaken ?_
  intro ⟨x, y⟩ n2 _ _ ⟨a2, b2, c2, v2, _⟩
  obtain ⟨g1, g2⟩ := v2 rfl
  refine ⟨by omega, b2, c2, ?_⟩
  dsimp only at g1 g2 ⊢
  rw [g1, g2, show V p.toConsPtr.id = _ from v1]

/-- What a lane of `R_2` has checked, and the lane it goes on in. -/
structure AskLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (at_ stop : Word) : Prop where
  number : (mem at_).1 = askNumber
  kind : (mem (at_ + 3#64)).2 = 0#64
  state : mem (at_ + 4#64) = ((mem (at_ + 1#64)).2, readTag)
  blocks : mem (at_ + 7#64) = ((mem (at_ + 2#64)).1, (mem (at_ + 2#64)).2 <<< 5 + readBit)
  some : (mem (at_ + 2#64)).2 ≠ 0#64
  next : ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rBlock) (at_ + 8#64) (mem (at_ + 2#64)).2
    [(mem (at_ + 5#64)).1, (mem (at_ + 5#64)).2, (mem (at_ + 6#64)).1, (mem (at_ + 6#64)).2, (mem (at_ + 3#64)).1, stop] r

set_option maxHeartbeats 8000000 in
theorem ask_wp {V : Nat → Word} {es : ESt} {at_ stop : Word} (h0 : V 0 = at_) (h1 : V 1 = stop) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨2⟩ true 3 es askProg (fun _ _ _ => AskLane b mem sponge K at_ stop) := by
  unfold askProg arg0W arg1W
  simp only [sem_pure_bind]
  refine (cellW_wp (a := ⟨0⟩) (by decide)).step ?_; intro ⟨number, x0⟩ n0 _ _ ⟨a0, b0, _, v0⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨x1, r1⟩ n1 _ _ ⟨a1, _, b1, v1⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨r2, r3⟩ n2 _ _ ⟨a2, b2, c2, v2⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨r4, r5⟩ n3 _ _ ⟨a3, b3, c3, v3⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨va, tag⟩ n4 _ _ ⟨a4, b4, c4, v4⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨s0, s1⟩ n5 _ _ ⟨a5, b5, c5, v5⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨s2, s3⟩ n6 _ _ ⟨a6, b6, c6, v6⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨vb, tagB⟩ n7 _ _ ⟨a7, b7, c7, v7⟩
  dsimp only at b0 v0 b1 v1 b2 c2 v2 b3 c3 v3 b4 c4 v4 b5 c5 v5 b6 c6 v6 b7 c7 v7 ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro q8 n8 _ _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_xorW (a := number) (b := q8) (by omega) (by omega))).step ?_; intro z0 n9 _ _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_xorW (a := va) (b := r1) (by omega) (by omega))).step ?_; intro z2 n10 _ _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro q11 n11 _ _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_xorW (a := tag) (b := q11) (by omega) (by omega))).step ?_; intro z3 n12 _ _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_xorW (a := vb) (b := r2) (by omega) (by omega))).step ?_; intro z4 n13 _ _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_shlW (a := r3) (by omega))).step ?_; intro q14 n14 _ _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro q15 n15 _ _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_addW (a := q14) (b := q15) (by omega) (by omega))).step ?_; intro q16 n16 _ _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_xorW (a := tagB) (b := q16) (by omega) (by omega))).step ?_; intro z5 n17 _ _ ⟨a17, b17, _, v17⟩
  refine (SemBWP.of_semWP (wp_isZeroW (a := r3) (by omega))).step ?_; intro q18 n18 _ _ ⟨a18, b18, _, v18⟩
  unfold badBit
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_requireZerosW (xs := [z0, r5, z2, z3, z4, z5, ⟨q18.id⟩]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega))).step ?_
  intro _ n19 _ _ ⟨a19, _, hz⟩
  have hz := hz rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := hz
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self n20 _ _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro nx n21 _ _ ⟨a21, b21, _, v21⟩
  refine (bwp_callW (callee := self) (a0 := nx) (a1 := r3) (by omega) (by omega) (by omega) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega)).weaken ?_
  intro r _ _ _ ⟨_, _, hr, _⟩
  have hr := RunsTo.of_call (hr rfl)
  dsimp only at *
  rw [h0] at v0 v1 v2 v3 v4 v5 v6 v7 v21
  rw [BitVec.add_zero] at v0
  obtain ⟨e0, -⟩ := Prod.ext_iff.1 v0
  obtain ⟨-, e1⟩ := Prod.ext_iff.1 v1
  obtain ⟨e2, e2'⟩ := Prod.ext_iff.1 v2
  obtain ⟨e3, e3'⟩ := Prod.ext_iff.1 v3
  obtain ⟨e5, e5'⟩ := Prod.ext_iff.1 v5
  obtain ⟨e6, e6'⟩ := Prod.ext_iff.1 v6
  dsimp only at e0 e1 e2 e2' e3 e3' e5 e5' e6 e6'
  rw [v9, BitVec.xor_eq_zero_iff, v8] at y0
  rw [v10, BitVec.xor_eq_zero_iff] at y2
  rw [v12, BitVec.xor_eq_zero_iff, v11] at y3
  rw [v13, BitVec.xor_eq_zero_iff] at y4
  rw [v17, BitVec.xor_eq_zero_iff, v16, v14, v15] at y5
  rw [show V (⟨q18.id⟩ : W .u64).id = _ from v18] at y6
  refine ⟨e0 ▸ y0, e3' ▸ y1, ?_, ?_, ?_, V r.id, ?_⟩
  · rw [← v4, y2, y3, e1]
  · rw [← v7, y4, y5, e2, e2']; rfl
  · rw [← e2']; exact of_decide_eq_false (off_of_zero y6)
  · simp only [List.map_cons, List.map_nil] at hr
    rwa [v20, v21, e2', e5, e5', e6, e6', e3, h1] at hr

/-- The block at `at_`. -/
abbrev blockAt (mem : Heap) (at_ : Word) : Dig := ((mem at_).1, (mem at_).2, (mem (at_ + 1#64)).1, (mem (at_ + 1#64)).2)

/-- What a lane of `R_3` has hashed, and the lane it goes on in. -/
def BlockLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig) (at_ left : Word) (s : Dig) (to stop : Word) : Prop :=
  Queried H sponge (s, blockAt mem at_) ∧ if 1 < left.toNat then
    ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rBlock) (at_ + 2#64) (left - 1#64) (words (H s (blockAt mem at_)) ++ [to, stop]) r
  else ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rOut) (at_ + 2#64) to (words (H s (blockAt mem at_)) ++ [stop]) r

set_option maxHeartbeats 8000000 in
theorem block_wp (hH : IsHash H sponge) {V : Nat → Word} {es : ESt} {at_ left : Word} {s : Dig} {to stop : Word} (h0 : V 0 = at_) (h1 : V 1 = left)
    (c0 : V 2 = s.1) (c1 : V 3 = s.2.1) (c2 : V 4 = s.2.2.1) (c3 : V 5 = s.2.2.2) (c4 : V 6 = to) (c5 : V 7 = stop) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨8⟩ true 9 es blockProg (fun _ _ _ => BlockLane b mem sponge K H at_ left s to stop) := by
  unfold blockProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (cellW_wp (a := ⟨0⟩) (by decide)).step ?_; intro ⟨x0, x1⟩ n0 _ _ ⟨a0, b0, b0', v0⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨x2, x3⟩ n1 _ _ ⟨a1, b1, b1', v1⟩
  dsimp only at b0 b0' v0 b1 b1' v1 ⊢
  refine (bwp_hash8W (w0 := ⟨2⟩) (w1 := ⟨3⟩) (w2 := ⟨4⟩) (w3 := ⟨5⟩) (w4 := x0) (w5 := x1) (w6 := x2) (w7 := x3)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) b1 b1').step ?_
  intro ⟨d0, d1, d2, d3⟩ n2 _ _ ⟨a2, b2, c2', d2', e2, hs⟩
  dsimp only at b2 c2' d2' e2 hs ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro nx n3 _ _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro one n4 _ _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_ltW (a := one) (b := ⟨1⟩) b4 (by dsimp only; omega))).step ?_; intro more n5 _ _ ⟨a5, b5, _, v5⟩
  -- What the arms name is made before the branch.
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self n6 _ _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_subKW (a := ⟨1⟩) (by dsimp only; omega))).step ?_; intro less n7 _ _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro out n8 _ _ ⟨a8, b8, _, v8⟩
  have hs := hs rfl
  rw [h0, BitVec.add_zero] at v0
  rw [h0] at v1 v3
  obtain ⟨e0, e0'⟩ := Prod.ext_iff.1 v0
  obtain ⟨e1, e1'⟩ := Prod.ext_iff.1 v1
  dsimp only at e0 e0' e1 e1'
  rw [show V (⟨2⟩ : W .u64).id = _ from c0, show V (⟨3⟩ : W .u64).id = _ from c1, show V (⟨4⟩ : W .u64).id = _ from c2,
    show V (⟨5⟩ : W .u64).id = _ from c3, e0, e0', e1, e1'] at hs
  have hd : (V d0.id, V d1.id, V d2.id, V d3.id) = H s (blockAt mem at_) := hH.out s (blockAt mem at_) _ hs
  have hw : [V d0.id, V d1.id, V d2.id, V d3.id] = words (H s (blockAt mem at_)) := by rw [← hd]; rfl
  have hq : Queried H sponge (s, blockAt mem at_) := by
    show sponge (words s ++ words (blockAt mem at_) ++ words (H s (blockAt mem at_)))
    rw [← hd]; exact hs
  rw [v4, show V (⟨1⟩ : W .u64).id = left from h1, show (1#64 : Word).toNat = 1 from rfl] at v5
  refine (bwp_branch (T := fun _ => ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rBlock) (at_ + 2#64) (left - 1#64) (words (H s (blockAt mem at_)) ++ [to, stop]) r)
    (F := fun _ => ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rOut) (at_ + 2#64) to (words (H s (blockAt mem at_)) ++ [stop]) r) (by omega) v5 ?_ ?_).weaken ?_
  · intro g' m0 es0 hm
    refine (bwp_callNextW (callee := self) (a0 := nx) (a1 := less) (by omega) (by omega) (by omega) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega)).weaken ?_
    intro r m3 _ _ ⟨_, q3, hr, _⟩
    refine ⟨q3, fun hb => ⟨V r.id, ?_⟩⟩
    have := RunsTo.of_call (hr hb)
    simp only [List.map_cons, List.map_nil] at this
    rw [v6, v7, v3, show V (⟨1⟩ : W .u64).id = left from h1, show V 6 = to from c4, show V 7 = stop from c5] at this
    rw [← hw]; exact this
  · intro g' m0 es0 hm
    refine (bwp_callW (callee := out) (a0 := nx) (a1 := ⟨6⟩) (by omega) (by omega) (by dsimp only; omega) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega)).weaken ?_
    intro r m3 _ _ ⟨_, q3, hr, _⟩
    refine ⟨q3, fun hb => ⟨V r.id, ?_⟩⟩
    have := RunsTo.of_call (hr (by rw [hb]; rfl))
    simp only [List.map_cons, List.map_nil] at this
    rw [v8, v3, show V 6 = to from c4, show V 7 = stop from c5] at this
    rw [← hw]; exact this
  · intro w _ _ _ ⟨hT, hF⟩
    unfold BlockLane
    refine ⟨hq, ?_⟩
    by_cases h : 1 < left.toNat
    · rw [ite_eq_left h]; exact hT (decide_eq_true h)
    · rw [ite_eq_right h]; exact hF (decide_eq_false h)

/-- What a lane of `R_4` has checked, and the lane it goes on in. -/
structure OutLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (at_ to : Word) (s : Dig) (stop : Word) : Prop where
  place : mem at_ = (to, writeTag)
  first : mem (at_ + 1#64) = (s.1, s.2.1)
  second : mem (at_ + 2#64) = (s.2.2.1, s.2.2.2)
  ends : mem (at_ + 3#64) = (0#64, 0#64)
  next : at_ + 4#64 ≠ stop → ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rAsk) (at_ + 4#64) stop [] r

set_option maxHeartbeats 8000000 in
theorem out_wp {V : Nat → Word} {es : ESt} {at_ to : Word} {s : Dig} {stop : Word} (h0 : V 0 = at_) (h1 : V 1 = to)
    (c0 : V 2 = s.1) (c1 : V 3 = s.2.1) (c2 : V 4 = s.2.2.1) (c3 : V 5 = s.2.2.2) (c4 : V 6 = stop) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨7⟩ true 8 es outProg (fun _ _ _ => OutLane b mem sponge K at_ to s stop) := by
  unfold outProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (cellW_wp (a := ⟨0⟩) (by decide)).step ?_; intro ⟨va, tag⟩ n0 _ _ ⟨a0, b0, b0', v0⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨x0, x1⟩ n1 _ _ ⟨a1, b1, b1', v1⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨x2, x3⟩ n2 _ _ ⟨a2, b2, b2', v2⟩
  refine (cellW_wp (a := ⟨0⟩) (by dsimp only; omega)).step ?_; intro ⟨r0, z⟩ n3 _ _ ⟨a3, b3, b3', v3⟩
  dsimp only at b0 b0' v0 b1 b1' v1 b2 b2' v2 b3 b3' v3 ⊢
  refine (SemBWP.of_semWP (wp_xorW (a := va) (b := ⟨1⟩) (by omega) (by dsimp only; omega))).step ?_; intro z0 n4 _ _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro q5 n5 _ _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_xorW (a := tag) (b := q5) (by omega) (by omega))).step ?_; intro z1 n6 _ _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x0) (b := ⟨2⟩) (by omega) (by dsimp only; omega))).step ?_; intro z2 n7 _ _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x1) (b := ⟨3⟩) (by omega) (by dsimp only; omega))).step ?_; intro z3 n8 _ _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x2) (b := ⟨4⟩) (by omega) (by dsimp only; omega))).step ?_; intro z4 n9 _ _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x3) (b := ⟨5⟩) (by omega) (by dsimp only; omega))).step ?_; intro z5 n10 _ _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_requireZerosW (xs := [z0, z1, z2, z3, z4, z5, r0, z]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e | e <;> subst e <;> omega))).step ?_
  intro _ n11 _ _ ⟨a11, _, hz⟩
  have hz := hz rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := hz
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro nx n12 _ _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_eqW (a := nx) (b := ⟨6⟩) b12 (by dsimp only; omega))).step ?_; intro same n13 _ _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_notW (a := same) b13)).step ?_; intro more n14 _ _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self n15 _ _ ⟨a15, b15, _, v15⟩
  rw [v13, not_mask] at v14
  rw [h0, BitVec.add_zero] at v0
  rw [h0] at v1 v2 v3 v12
  refine (bwp_branch (T := fun _ => ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rAsk) (at_ + 4#64) stop [] r) (F := fun _ => True) (by omega) v14 ?_ ?_).weaken ?_
  · intro g' m0 es0 hm
    refine (bwp_callW (callee := self) (a0 := nx) (a1 := ⟨6⟩) (carry := []) (by omega) (by omega) (by dsimp only; omega) (by
      intro w hw; cases hw)).weaken ?_
    intro r m3 _ _ ⟨_, q3, hr, _⟩
    refine ⟨q3, fun hb => ⟨V r.id, ?_⟩⟩
    have := RunsTo.of_call (hr hb)
    rw [v15, v12, show V (⟨6⟩ : W .u64).id = stop from c4] at this
    exact this
  · intro g' m0 es0 hm
    exact (SemBWP.of_semWP (wp_constW _)).weaken fun w _ _ _ h => ⟨h.2.1, fun _ => trivial⟩
  · intro w _ _ _ ⟨hT, _⟩
    rw [v4, BitVec.xor_eq_zero_iff] at y0
    rw [v6, BitVec.xor_eq_zero_iff, v5] at y1
    rw [v7, BitVec.xor_eq_zero_iff] at y2
    rw [v8, BitVec.xor_eq_zero_iff] at y3
    rw [v9, BitVec.xor_eq_zero_iff] at y4
    rw [v10, BitVec.xor_eq_zero_iff] at y5
    refine ⟨?_, ?_, ?_, ?_, fun hne => hT ?_⟩
    · rw [← v0, y0, y1]; exact Prod.ext h1 rfl
    · rw [← v1, y2, y3]; exact Prod.ext c0 c1
    · rw [← v2, y4, y5]; exact Prod.ext c2 c3
    · rw [← v3, y6, y7]
    · rw [v12, show V (⟨6⟩ : W .u64).id = stop from c4]; simpa using hne

end PanZk.Zkvm.SbpfHost
