-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfHostSound.Lanes

/-!
# `PanZk.Zkvm.SbpfHostSound.Entry`: what the entry of the host's book has checked

`EntryLane`: the last record of the tape, the runs over the others and over all of the cells, and the root that it returns.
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

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig}

/-! ## The entry -/

abbrev dig (V : Nat → Word) (o : W .u64 × W .u64 × W .u64 × W .u64) : Dig := (V o.1.id, V o.2.1.id, V o.2.2.1.id, V o.2.2.2.id)

theorem hash_wp (hH : IsHash H sponge) {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {w0 w1 w2 w3 w4 w5 w6 w7 : W .u64}
    (h0 : w0.id < n) (h1 : w1.id < n) (h2 : w2.id < n) (h3 : w3.id < n) (h4 : w4.id < n) (h5 : w5.id < n) (h6 : w6.id < n) (h7 : w7.id < n) :
    SemBWP mem sponge CallOk V g true n es (hash8W w0 w1 w2 w3 w4 w5 w6 w7) (fun o n' _ =>
      n < n' ∧ o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.id < n' ∧
      dig V o = H (V w0.id, V w1.id, V w2.id, V w3.id) (V w4.id, V w5.id, V w6.id, V w7.id) ∧
      Queried H sponge ((V w0.id, V w1.id, V w2.id, V w3.id), (V w4.id, V w5.id, V w6.id, V w7.id))) := by
  refine (bwp_hash8W h0 h1 h2 h3 h4 h5 h6 h7).weaken ?_
  intro o _ _ _ ⟨a, b, c, d, e, hs⟩
  have hs := hs rfl
  have hd : dig V o = H (V w0.id, V w1.id, V w2.id, V w3.id) (V w4.id, V w5.id, V w6.id, V w7.id) := hH.out _ _ _ hs
  refine ⟨a, b, c, d, e, hd, ?_⟩
  unfold Queried
  rw [← hd]
  exact hs

/-- The root of a proof of the book. -/
def hostRoot (H : Dig → Dig → Dig) (prog regs run out : Dig) : Dig := H (H (H prog regs) run) out

def hostBlocks (H : Dig → Dig → Dig) (prog regs run out : Dig) : List (Dig × Dig) := [(prog, regs), (H prog regs, run), (H (H prog regs) run, out)]

/-- The blocks of a run's root over its parts' digests and a salt. -/
def runBlocks (H : Dig → Dig → Dig) (prog regs dict calls : Dig) (cu count : Word) (salt : Dig) : List (Dig × Dig) :=
  (sparseRootOf H prog regs dict calls 0#64 cu count, salt) :: sparseRootBlocks H prog regs dict calls 0#64 cu count

/-- What the entry has checked. The header's cells are `prog`, `regs`, `words`, `(cu, count)`, `(tape, n)`, `salt` and `out`. -/
structure EntryLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig) (last ret : Word) : Prop where
  at_ : last = (mem 7#64).1 + (mem 7#64).2 - 9#64
  tape : (mem 7#64).1.toNat < 2 ^ 31
  some : 9 < (mem 7#64).2.toNat
  cells : (mem 7#64).2.toNat < 2 ^ 31
  number : (mem last).1 = askNumber
  kind : (mem (last + 3#64)).2 = 1#64
  state : mem (last + 4#64) = ((mem (last + 1#64)).2, readTag)
  out : blockAt mem (last + 5#64) = blockAt mem 10#64
  ends : mem (last + 7#64) = (0#64, 0#64)
  zeros : mem (last + 8#64) = (0#64, 0#64)
  asks : ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rAsk) (mem 7#64).1 last [] r
  root : ∃ t, RunsTo b mem sponge K (BitVec.ofNat 64 rTape) 0#64 (mem 7#64).2 ([(mem 7#64).1] ++ words (domCalls, 0#64, 0#64, 0#64)) t ∧
    let calls := H (rec4 mem t) (callsBlock (rec4 mem t) (mem 7#64).2).2
    let run := H (sparseRootOf H (blockAt mem 0#64) (blockAt mem 2#64) (blockAt mem 4#64) calls 0#64 (mem 6#64).1 (mem 6#64).2) (blockAt mem 8#64)
    rec4 mem ret = hostRoot H (blockAt mem 0#64) (blockAt mem 2#64) run (blockAt mem 10#64) ∧
      (∀ x ∈ hostBlocks H (blockAt mem 0#64) (blockAt mem 2#64) run (blockAt mem 10#64), Queried H sponge x) ∧
      Queried H sponge (callsBlock (rec4 mem t) (mem 7#64).2) ∧
      ∀ x ∈ runBlocks H (blockAt mem 0#64) (blockAt mem 2#64) (blockAt mem 4#64) calls (mem 6#64).1 (mem 6#64).2 (blockAt mem 8#64), Queried H sponge x

set_option maxHeartbeats 8000000 in
theorem entry_wp (hH : IsHash H sponge) {V : Nat → Word} {es : ESt} :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨2⟩ true 3 es entryProg (fun w _ _ => ∃ last, EntryLane b mem sponge K H last (V w.id)) := by
  unfold entryProg
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro z m0 _ _ ⟨i0, j0, _, vz⟩
  refine (cellW_wp j0).step ?_; intro ⟨p0, p1⟩ m1 _ _ ⟨i1, j1, k1, v1⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨p2, p3⟩ m2 _ _ ⟨i2, j2, k2, v2⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨g0, g1⟩ m3 _ _ ⟨i3, j3, k3, v3⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨g2, g3⟩ m4 _ _ ⟨i4, j4, k4, v4⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨w0, w1⟩ m5 _ _ ⟨i5, j5, k5, v5⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨w2, w3⟩ m6 _ _ ⟨i6, j6, k6, v6⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨cu, count⟩ m7 _ _ ⟨i7, j7, k7, v7⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨tape, n⟩ m8 _ _ ⟨i8, j8, k8, v8⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨t0, t1⟩ m9 _ _ ⟨i9, j9, k9, v9⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨t2, t3⟩ m10 _ _ ⟨i10, j10, k10, v10⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨o0, o1⟩ m11 _ _ ⟨i11, j11, k11, v11⟩
  refine (cellW_wp (a := z) (by omega)).step ?_; intro ⟨o2, o3⟩ m12 _ _ ⟨i12, j12, k12, v12⟩
  dsimp only at j1 k1 v1 j2 k2 v2 j3 k3 v3 j4 k4 v4 j5 k5 v5 j6 k6 v6 j7 k7 v7 j8 k8 v8 j9 k9 v9 j10 k10 v10 j11 k11 v11 j12 k12 v12 ⊢
  refine (SemBWP.of_semWP (wp_addW (a := tape) (b := n) (by omega) (by omega))).step ?_; intro q m13 _ _ ⟨i13, j13, _, v13⟩
  refine (SemBWP.of_semWP (wp_subKW (a := q) j13)).step ?_; intro last m14 _ _ ⟨i14, j14, _, v14⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨num, u0⟩ m15 _ _ ⟨i15, j15, _, v15⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨u1, a0⟩ m16 _ _ ⟨i16, _, j16, v16⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨u2, a4⟩ m17 _ _ ⟨i17, _, j17, v17⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨va, tag⟩ m18 _ _ ⟨i18, j18, k18, v18⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨x0, x1⟩ m19 _ _ ⟨i19, j19, k19, v19⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨x2, x3⟩ m20 _ _ ⟨i20, j20, k20, v20⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨r0, z0⟩ m21 _ _ ⟨i21, j21, k21, v21⟩
  refine (cellW_wp (a := last) (by omega)).step ?_; intro ⟨z1, z2⟩ m22 _ _ ⟨i22, j22, k22, v22⟩
  dsimp only at j15 v15 j16 v16 j17 v17 j18 k18 v18 j19 k19 v19 j20 k20 v20 j21 k21 v21 j22 k22 v22 ⊢
  refine (SemBWP.of_semWP (wp_shrW (a := tape) (by omega))).step ?_; intro y0 m23 _ _ ⟨i23, j23, _, v23⟩
  refine (SemBWP.of_semWP (wp_shrW (a := n) (by omega))).step ?_; intro y1 m24 _ _ ⟨i24, j24, _, v24⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro nine m25 _ _ ⟨i25, j25, _, v25⟩
  refine (SemBWP.of_semWP (wp_ltW (a := nine) (b := n) j25 (by omega))).step ?_; intro lt m26 _ _ ⟨i26, j26, _, v26⟩
  refine (SemBWP.of_semWP (wp_notW (a := lt) j26)).step ?_; intro y2 m27 _ _ ⟨i27, j27, _, v27⟩
  rw [badBit, sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro kn m28 _ _ ⟨i28, j28, _, v28⟩
  refine (SemBWP.of_semWP (wp_xorW (a := num) (b := kn) (by omega) (by omega))).step ?_; intro y3 m29 _ _ ⟨i29, j29, _, v29⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro one m30 _ _ ⟨i30, j30, _, v30⟩
  refine (SemBWP.of_semWP (wp_xorW (a := a4) (b := one) (by omega) (by omega))).step ?_; intro y4 m31 _ _ ⟨i31, j31, _, v31⟩
  refine (SemBWP.of_semWP (wp_xorW (a := va) (b := a0) (by omega) (by omega))).step ?_; intro y5 m32 _ _ ⟨i32, j32, _, v32⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro rt m33 _ _ ⟨i33, j33, _, v33⟩
  refine (SemBWP.of_semWP (wp_xorW (a := tag) (b := rt) (by omega) (by omega))).step ?_; intro y6 m34 _ _ ⟨i34, j34, _, v34⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x0) (b := o0) (by omega) (by omega))).step ?_; intro y7 m35 _ _ ⟨i35, j35, _, v35⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x1) (b := o1) (by omega) (by omega))).step ?_; intro y8 m36 _ _ ⟨i36, j36, _, v36⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x2) (b := o2) (by omega) (by omega))).step ?_; intro y9 m37 _ _ ⟨i37, j37, _, v37⟩
  refine (SemBWP.of_semWP (wp_xorW (a := x3) (b := o3) (by omega) (by omega))).step ?_; intro y10 m38 _ _ ⟨i38, j38, _, v38⟩
  refine (SemBWP.of_semWP (wp_requireZerosW (xs := [y0, y1, ⟨y2.id⟩, y3, y4, y5, y6, y7, y8, y9, y10, r0, z0, z1, z2]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega))).step ?_
  intro _ m39 _ _ ⟨i39, _, hz⟩
  have hz := hz rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hz
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro ka m40 _ _ ⟨i40, j40, _, v40⟩
  refine (bwp_callW (callee := ka) (a0 := tape) (a1 := last) (carry := []) j40 (by omega) (by omega) (by intro w hw; cases hw)).step ?_
  intro ra m41 _ _ ⟨i41, _, hra, _⟩
  have hra := RunsTo.of_call (hra rfl)
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro dom m42 _ _ ⟨i42, j42, _, v42⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro kt m43 _ _ ⟨i43, j43, _, v43⟩
  refine (bwp_callW (callee := kt) (a0 := z) (a1 := n) (carry := [tape, dom, z, z, z]) j43 (by omega) (by omega) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e <;> subst e <;> omega)).step ?_
  intro t m44 _ _ ⟨i44, j44, ht, _⟩
  have ht := RunsTo.of_call (ht rfl)
  refine (bwp_hashReadW (p := t.toHashPtr) j44).step ?_; intro ⟨d0, d1, d2, d3⟩ m45 _ _ ⟨i45, l0, l1, l2, l3, hd, _⟩
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hd rfl
  dsimp only at l0 l1 l2 l3 hd0 hd1 hd2 hd3 ⊢
  refine (hash_wp hH (w0 := d0) (w1 := d1) (w2 := d2) (w3 := d3) (w4 := n) (w5 := dom) (w6 := z) (w7 := z) l0 l1 l2 l3 (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨e0, e1, e2, e3⟩ m46 _ _ ⟨i46, n0, n1, n2, n3, h1, r1⟩
  dsimp only at n0 n1 n2 n3 h1 r1 ⊢
  refine (hash_wp hH (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := e0) (w5 := e1) (w6 := e2) (w7 := e3) (by omega) (by omega) (by omega) (by omega) n0 n1 n2 n3).step ?_
  intro ⟨f0, f1, f2, f3⟩ m47 _ _ ⟨i47, o0', o1', o2', o3', h2, r2⟩
  dsimp only at o0' o1' o2' o3' h2 r2 ⊢
  refine (hash_wp hH (w0 := p0) (w1 := p1) (w2 := p2) (w3 := p3) (w4 := g0) (w5 := g1) (w6 := g2) (w7 := g3) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨pr0, pr1, pr2, pr3⟩ m48 _ _ ⟨i48, a0', a1', a2', a3', h3, qA⟩
  dsimp only at a0' a1' a2' a3' h3 qA ⊢
  refine (hash_wp hH (w0 := pr0) (w1 := pr1) (w2 := pr2) (w3 := pr3) (w4 := f0) (w5 := f1) (w6 := f2) (w7 := f3) a0' a1' a2' a3'
    (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨al0, al1, al2, al3⟩ m49 _ _ ⟨i49, b0', b1', b2', b3', h4, r4⟩
  dsimp only at b0' b1' b2' b3' h4 r4 ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro ds m50 _ _ ⟨i50, j50, _, v50⟩
  refine (hash_wp hH (w0 := al0) (w1 := al1) (w2 := al2) (w3 := al3) (w4 := ds) (w5 := z) (w6 := cu) (w7 := count) (by omega) (by omega) (by omega) (by omega)
    j50 (by omega) (by omega) (by omega)).step ?_
  intro ⟨op0, op1, op2, op3⟩ m51 _ _ ⟨i51, c0', c1', c2', c3', h5, r5⟩
  dsimp only at c0' c1' c2' c3' h5 r5 ⊢
  refine (hash_wp hH (w0 := op0) (w1 := op1) (w2 := op2) (w3 := op3) (w4 := t0) (w5 := t1) (w6 := t2) (w7 := t3) c0' c1' c2' c3'
    (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨rn0, rn1, rn2, rn3⟩ m52 _ _ ⟨i52, d0', d1', d2', d3', h6, r6⟩
  dsimp only at d0' d1' d2' d3' h6 r6 ⊢
  refine (hash_wp hH (w0 := pr0) (w1 := pr1) (w2 := pr2) (w3 := pr3) (w4 := rn0) (w5 := rn1) (w6 := rn2) (w7 := rn3) (by omega) (by omega) (by omega) (by omega)
    d0' d1' d2' d3').step ?_
  intro ⟨ab0, ab1, ab2, ab3⟩ m53 _ _ ⟨i53, e0', e1', e2', e3', h7, qB⟩
  dsimp only at e0' e1' e2' e3' h7 qB ⊢
  refine (hash_wp hH (w0 := ab0) (w1 := ab1) (w2 := ab2) (w3 := ab3) (w4 := o0) (w5 := o1) (w6 := o2) (w7 := o3) e0' e1' e2' e3'
    (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨rr0, rr1, rr2, rr3⟩ m54 _ _ ⟨i54, f0', f1', f2', f3', h8, qC⟩
  dsimp only at f0' f1' f2' f3' h8 qC ⊢
  refine (bwp_hashAllocW f0' f1' f2' f3').weaken ?_
  intro w _ _ _ ⟨_, _, hw, _⟩
  obtain ⟨hw0, hw1⟩ := hw rfl
  have cell : ∀ {a b : W .u64} {k : Word}, (V a.id, V b.id) = mem (V z.id + k) → V a.id = (mem k).1 ∧ V b.id = (mem k).2 := fun h => by
    rw [vz, BitVec.zero_add] at h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have cellL : ∀ {a b : W .u64} {k : Word}, (V a.id, V b.id) = mem (V last.id + k) → V a.id = (mem (V last.id + k)).1 ∧ V b.id = (mem (V last.id + k)).2 := fun h =>
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨v1, v1'⟩ := cell v1
  obtain ⟨v2, v2'⟩ := cell v2
  obtain ⟨v3, v3'⟩ := cell v3
  obtain ⟨v4, v4'⟩ := cell v4
  obtain ⟨v5, v5'⟩ := cell v5
  obtain ⟨v6, v6'⟩ := cell v6
  obtain ⟨v7, v7'⟩ := cell v7
  obtain ⟨v8, v8'⟩ := cell v8
  obtain ⟨v9, v9'⟩ := cell v9
  obtain ⟨v10, v10'⟩ := cell v10
  obtain ⟨v11, v11'⟩ := cell v11
  obtain ⟨v12, v12'⟩ := cell v12
  obtain ⟨v15, -⟩ := cellL v15
  obtain ⟨-, v16⟩ := cellL v16
  obtain ⟨-, v17⟩ := cellL v17
  have v18p := v18
  obtain ⟨v18, v18'⟩ := cellL v18
  obtain ⟨v19, v19'⟩ := cellL v19
  obtain ⟨v20, v20'⟩ := cellL v20
  rw [v29, BitVec.xor_eq_zero_iff, v28] at c3
  rw [v31, BitVec.xor_eq_zero_iff, v30] at c4
  rw [v32, BitVec.xor_eq_zero_iff] at c5
  rw [v34, BitVec.xor_eq_zero_iff, v33] at c6
  rw [v35, BitVec.xor_eq_zero_iff] at c7
  rw [v36, BitVec.xor_eq_zero_iff] at c8
  rw [v37, BitVec.xor_eq_zero_iff] at c9
  rw [v38, BitVec.xor_eq_zero_iff] at c10
  rw [v23] at c0
  rw [v24] at c1
  rw [show V (⟨y2.id⟩ : W .u64).id = _ from v27, v26, not_mask, v25] at c2
  have small : ∀ {x : Word}, x >>> (31 : UInt8).toNat = 0#64 → x.toNat < 2 ^ 31 := fun {x} h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    exact Nat.lt_of_div_eq_zero (by decide) this
  refine ⟨V last.id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v14, v13, v8, v8']
  · rw [← v8]; exact small c0
  · have := off_of_zero c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at this
    rw [← v8']; exact this
  · rw [← v8']; exact small c1
  · rw [← BitVec.add_zero (V last.id), ← v15]; exact c3
  · rw [← v17]; exact c4
  · rw [← v18p, c5, c6, v16]
  · have e6 : V last.id + 5#64 + 1#64 = V last.id + 6#64 := by rw [BitVec.add_assoc]; rfl
    show ((mem (V last.id + 5#64)).1, (mem (V last.id + 5#64)).2, (mem (V last.id + 5#64 + 1#64)).1, (mem (V last.id + 5#64 + 1#64)).2) =
      ((mem 10#64).1, (mem 10#64).2, (mem 11#64).1, (mem 11#64).2)
    rw [e6, ← v19, ← v19', ← v20, ← v20', c7, c8, c9, c10, v11, v11', v12, v12']
  · rw [← v21, c11, c12]
  · rw [← v22, c13, c14]
  · simp only [List.map_nil] at hra
    rw [v40, v8] at hra
    exact ⟨_, hra⟩
  · refine ⟨V t.id, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil] at ht
      rw [v43, vz, v8, v8', v42] at ht
      exact ht
    · have ht4 : ((V d0.id, V d1.id, V d2.id, V d3.id) : Dig) = rec4 mem (V t.id) := by
        unfold rec4; rw [hd0, hd1, hd2, hd3]; rfl
      simp only [dig] at h1 h2 h3 h4 h5 h6 h7 h8
      rw [ht4, v8', v42, vz] at h1 r1
      rw [h1, v5, v5', v6, v6'] at h2 r2
      rw [v1, v1', v2, v2', v3, v3', v4, v4'] at h3 qA
      rw [h3, h2] at h4 r4
      rw [h4, v50, vz, v7, v7'] at h5 r5
      rw [h5, v9, v9', v10, v10'] at h6 r6
      rw [h3, h6] at h7 qB
      rw [h7, v11, v11', v12, v12'] at h8 qC
      refine ⟨?_, ?_, r1, ?_⟩
      · unfold rec4
        rw [hw0, hw1]
        exact h8
      · simp only [hostBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨qA, qB, qC⟩
      · simp only [runBlocks, sparseRootBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨r6, qA, r2, r4, r5⟩

end PanZk.Zkvm.SbpfHost
