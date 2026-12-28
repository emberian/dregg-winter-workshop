-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsBytes

/-! # Last step of the public HTTPS JSON scanner

The scalar at the root has no following delimiter on which to finish.
Only this case can flush a word at EOF. The digest location is a
parameter of the enclosing book.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (bwp_lowW)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp recAt dgAt dwAt
  hashD_bwp muxD_bwp readD_bwp sameD_bwp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def accepting (k : Word) : Bool :=
  (decide (k = 4#64) || (decide (k = 13#64) || decide (k = 14#64))) ||
    (decide (k = 16#64) || decide (k = 19#64))

def block (w : Word) : Dg := ⟨w, 0#64, 0#64, 0#64⟩

/-- All tests performed by the final step, including evidence for the last query. -/
structure EndCheck (H : Comp) (Q : Asked) (want : Dg)
    (state depth found pos cur count room len : Word) (acc : Dg) (kind : Word) : Prop where
  empty : depth = 0#64
  complete : state = 5#64 ∨ state = 4#64
  scalar : state = 4#64 → accepting kind = true
  finished : found = 2#64 ∨ (state = 4#64 ∧ found = 1#64 ∧ pos = len)
  digest : if state = 4#64 ∧ found = 1#64 ∧ pos.toNat % 8 ≠ 0 ∧ count.toNat < room.toNat
    then want = H acc (block cur) ∧ Q acc (block cur)
    else want = acc

variable {H : Comp} {Q : Asked} {sp : SpongeRel} {mem : Heap} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {cell : Nat}

private theorem readCell {gv : Bool} :
    SemBWP mem sp CallOk V g gv n es (cellM cell) (fun d n' _ =>
      n ≤ n' ∧ d.Lt n' ∧ (gv = true → d.v V = recAt mem (BitVec.ofNat 64 cell))) := by
  unfold cellM lit
  mstep p hp
  refine (readD_bwp (by omega)).weaken ?_
  intro d _ _ _ ⟨_, hd, h⟩
  exact ⟨by omega, hd, fun t => by rw [h t, hp]⟩

/-- One gated compression. Its output is used only when the gate holds. -/
theorem guardedHash (hs : IsComp H Q sp) {c : W .mask} {x y : DW}
    (hc : c.id < n) (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sp CallOk V g true n es (withGuard c (Book.hashD x y)) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ ((V c.id).getLsbD 0 = true →
        o.v V = H (x.v V) (y.v V) ∧ Q (x.v V) (y.v V))) := by
  refine bwp_withGuard_tail hc fun _ _ _ l _ => ?_
  refine (hashD_bwp hs (hx.mono (Nat.le_of_lt l)) (hy.mono (Nat.le_of_lt l))).weaken ?_
  intro o _ _ l' ⟨_, ho, h⟩
  exact ⟨Nat.le_trans (Nat.le_of_lt l) l', ho, fun t => h (by rw [t]; rfl)⟩

theorem checkEof_bwp (hs : IsComp H Q sp) {e : W .mask}
    {st depth found pos cur count room len z one two four five kind : U} {acc : DW}
    (he : e.id < n) (hst : st.id < n) (hd : depth.id < n) (hf : found.id < n)
    (hp : pos.id < n) (hw : cur.id < n) (hc : count.id < n) (hr : room.id < n)
    (hl : len.id < n) (hz : z.id < n) (h1 : one.id < n) (h2 : two.id < n)
    (h4 : four.id < n) (h5 : five.id < n) (ha : acc.Lt n) (hk : kind.id < n)
    (vz : V z.id = 0#64) (v1 : V one.id = 1#64) (v2 : V two.id = 2#64)
    (v4 : V four.id = 4#64) (v5 : V five.id = 5#64) :
    SemBWP mem sp CallOk V g true n es
      (jsonCheckEof cell e st depth found pos cur count room len z one two four five acc kind)
      (fun m n' _ => n ≤ n' ∧ m.1.id < n' ∧ m.2.1.id < n' ∧ m.2.2.1.id < n' ∧ m.2.2.2.id < n' ∧
        V m.1.id = maskOf (accepting (V kind.id)) ∧
        V m.2.1.id = maskOf (decide (V st.id = 4#64)) ∧
        V m.2.2.1.id = maskOf (decide (V st.id = 5#64)) ∧
        V m.2.2.2.id = maskOf (decide (V found.id = 1#64)) ∧
        ((V e.id).getLsbD 0 = true → EndCheck H Q (recAt mem (BitVec.ofNat 64 cell))
          (V st.id) (V depth.id) (V found.id) (V pos.id) (V cur.id) (V count.id)
          (V room.id) (V len.id) (acc.v V) (V kind.id))) := by
  unfold jsonCheckEof lit
  mstep k4 a4
  mstep l13 v13
  mstep k13 a13
  mstep l14 v14
  mstep k14 a14
  mstep i1 hi1
  mstep i2 hi2
  mstep l16 v16
  mstep k16 a16
  mstep l19 v19
  mstep k19 a19
  mstep i3 hi3
  mstep sk hsk
  have ask : V sk.id = maskOf (accepting (V kind.id)) := by
    rw [hsk, hi2, hi1, hi3, a4, a13, a14, a16, a19, v4, v13, v14, v16, v19]
    simp only [maskOf_or_maskOf]
    rfl
  mstep s4 hs4
  mstep s5 hs5
  mstep scalar hscalar
  mstep f1 hfound
  mstep root hroot
  rw [v4] at hs4
  rw [v5] at hs5
  rw [v1] at hfound
  refine (bwp_lowW (by decide) (by omega)).step ?_
  intro rem _ _ _ ⟨_, _, hrem⟩
  mstep part hpart
  mstep fits hfits
  mstep flush hflush
  mstep push hpush
  refine (guardedHash hs (by omega) (ha.mono (by omega))
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro out _ _ _ ⟨_, hout, houtv⟩
  refine (muxD_bwp (by omega) hout (ha.mono (by omega))).step ?_
  intro final _ _ _ ⟨_, hfinal, hv⟩
  mstep done hdone
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  mstep u hd0
  mstep allowed hallowed
  mstep u hstate
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, haccept⟩
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hlen⟩
  mstep u hdone2
  refine readCell.step ?_
  intro want _ _ _ ⟨_, bwant, vwant⟩
  refine (sameD_bwp (hfinal.mono (by omega)) bwant).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine .pure fun _ _ _ => ⟨by omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
    by dsimp; omega, ask, hs4, hs5, hfound, fun t => ?_⟩
  have atEnd : (true && (V e.id).getLsbD 0) = true := by simp [t]
  have rootEq : (V root.id).getLsbD 0 = true ↔ V st.id = 4#64 ∧ V found.id = 1#64 := by
    simp only [hroot, hscalar, BitVec.getLsbD_and, hs4, hfound, maskOf_getLsbD_zero,
      Bool.and_eq_true, t, true_and, decide_eq_true_eq]
  have pushEq : (V push.id).getLsbD 0 = true ↔
      V st.id = 4#64 ∧ V found.id = 1#64 ∧ (V pos.id).toNat % 8 ≠ 0 ∧
        (V count.id).toNat < (V room.id).toNat := by
    have remEq : V rem.id ≠ 0#64 ↔ (V pos.id).toNat % 8 ≠ 0 := by
      simp only [ne_eq, ← BitVec.toNat_inj, hrem] <;> rfl
    simp only [hpush, hflush, BitVec.getLsbD_and, hfits, hpart, maskOf_getLsbD_zero,
      Bool.and_eq_true, rootEq, decide_eq_true_eq, remEq, and_assoc]
  have vout := (hsame atEnd).trans (vwant atEnd)
  rw [hv] at vout
  refine ⟨(hd0 atEnd).trans vz, ?_, ?_, ?_, ?_⟩
  · have a := hstate atEnd
    simpa only [hallowed, hs5, hs4, maskOf_or_maskOf, maskOf_getLsbD_zero, Bool.or_eq_true,
      decide_eq_true_eq] using a
  · intro a
    have sc := haccept (by rw [atEnd, hs4, a, maskOf_getLsbD_zero]; rfl)
    simpa only [ask, maskOf_getLsbD_zero] using sc
  · by_cases h : (V root.id).getLsbD 0 = true
    · exact .inr ⟨(rootEq.mp h).1, (rootEq.mp h).2, hlen (by rw [atEnd, h]; rfl)⟩
    · have b := hdone2 atEnd
      rw [hdone, ite_eq_right h, v2] at b
      exact .inl b
  · split
    · rename_i h
      have p := pushEq.mpr h
      rw [ite_eq_left p] at vout
      have b := houtv p
      simp only [DW.v, vz] at b
      exact ⟨vout.symm.trans b.1, b.2⟩
    · rename_i h
      rw [ite_eq_right (mt pushEq.mp h)] at vout
      exact vout.symm


def endAt (H : Comp) (Q : Asked) (want : Dg) (cs : List Word) : Prop :=
  let c := fun i => cs.getD i 0#64
  EndCheck H Q want (c 1) (c 3) (c 10) (c 12) (c 13) (c 14) (c 15) (c 16) (dgAt cs 17) (c 21)

#assert_std_axioms guardedHash checkEof_bwp
#print axioms checkEof_bwp

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
