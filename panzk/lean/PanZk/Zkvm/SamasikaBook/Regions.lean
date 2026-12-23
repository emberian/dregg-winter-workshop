-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Program

/-! # The book's regions meet their contracts -/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

structure HW.Lt (h : HW) (n : Nat) : Prop where
  clock : h.clock.Lt n
  window : h.window.Lt n
  seed : h.seed.Lt n
  nextSeed : h.nextSeed.Lt n
  stakes : h.stakes.Lt n
  nextStakes : h.nextStakes.Lt n
  lock : h.lock.Lt n
  nextLock : h.nextLock.Lt n
  vrf : h.vrf.Lt n
  ledger : h.ledger.Lt n
  boundaries : h.boundaries.Lt n

theorem HW.blocks_v (V : Nat → Word) (h : HW) : h.blocks.map (DW.v V) = (h.v V).blocks := rfl

theorem HW.Lt.blocks {h : HW} {n : Nat} (l : h.Lt n) : ∀ x ∈ h.blocks, x.Lt n := by
  intro x m
  simp only [HW.blocks, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact l.clock
  · exact l.window
  · exact l.seed
  · exact l.nextSeed
  · exact l.stakes
  · exact l.nextStakes
  · exact l.lock
  · exact l.nextLock
  · exact l.vrf
  · exact l.ledger
  · exact l.boundaries

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem cellM_bwp {c : Nat} : SemBWP mem sponge CallOk V g true n es (cellM c) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ True) := by
  unfold cellM
  bstep p h1
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, _⟩
  exact ⟨by omega, ho, trivial⟩

theorem headM_bwp : SemBWP mem sponge CallOk V g true n es headM (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ True) := by
  unfold headM
  bfrag cellM_bwp with a h
  bfrag cellM_bwp with b h
  bfrag cellM_bwp with c h
  bfrag cellM_bwp with d h
  bfrag cellM_bwp with e h
  bfrag cellM_bwp with f h
  bfrag cellM_bwp with i h
  bfrag cellM_bwp with j h
  bfrag cellM_bwp with k h
  bfrag cellM_bwp with l h
  bfrag cellM_bwp with m h
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩, trivial⟩

/-- **The boundary records' half of a step**: one record more when the slot is in a later sub-window, by two blocks that were asked. -/
theorem boundaryM_bwp (hs : IsComp H Q sponge) {pre c bd : DW} {slot zero : W .u64} (hp : pre.Lt n) (hc : c.Lt n) (hb : bd.Lt n)
    (hsl : slot.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (boundaryM pre c bd slot zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (o.v V = if ssqParams.subWindow (V c.b.id).toNat < ssqParams.subWindow (V slot.id).toNat then
        H (bd.v V) (H (pre.v V) ⟨V c.a.id, V c.b.id, 0#64, 0#64⟩) else bd.v V) ∧
      (ssqParams.subWindow (V c.b.id).toNat < ssqParams.subWindow (V slot.id).toNat →
        Q (pre.v V) ⟨V c.a.id, V c.b.id, 0#64, 0#64⟩ ∧ Q (bd.v V) (H (pre.v V) ⟨V c.a.id, V c.b.id, 0#64, 0#64⟩))) := by
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨_, _, _, _⟩ := hc
  obtain ⟨_, _, _, _⟩ := hb
  unfold boundaryM
  bstep s₀ h1
  bstep s₁ h2
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro pass _ _ _ ⟨_, _, _, h3⟩
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine SemBWP.step (hashD_bwp hs (by dlt) ⟨by wlt, by wlt, by wlt, by wlt⟩) ?_
  intro leaf _ _ _ ⟨_, _, h4⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro next _ _ _ ⟨_, _, h5⟩
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h6⟩
  have sh : ∀ y : Word, (y >>> (14 : UInt8).toNat).toNat = ssqParams.subWindow y.toNat := fun y => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have blk : DW.v V ⟨c.a, c.b, zero, zero⟩ = ⟨V c.a.id, V c.b.id, 0#64, 0#64⟩ := by simp only [DW.v, z]
  rw [h3, maskOf_getLsbD_zero, h1, h2, sh, sh] at h4 h5 h6
  rw [blk] at h4
  refine ⟨by omega, ho, ?_, fun k => ?_⟩
  · rw [h6]
    by_cases k : ssqParams.subWindow (V c.b.id).toNat < ssqParams.subWindow (V slot.id).toNat
    · have t : (true && decide (ssqParams.subWindow (V c.b.id).toNat < ssqParams.subWindow (V slot.id).toNat)) = true := by simp [k]
      rw [ite_eq_left (by simpa using k), ite_eq_left k, (h5 t).1, (h4 t).1]
    · rw [ite_eq_right (by simpa using k), ite_eq_right k]
  · have t : (true && decide (ssqParams.subWindow (V c.b.id).toNat < ssqParams.subWindow (V slot.id).toNat)) = true := by simp [k]
    have q := (h5 t).2
    rw [(h4 t).1] at q
    exact ⟨(h4 t).2, q⟩

/-- The epoch after: without the wrap of a word. -/
theorem next_epoch_iff (x c : Word) : x.toNat = c.toNat + 1 ↔ c.toNat < x.toNat ∧ x - 1#64 = c := by
  have hx := x.isLt
  have hc := c.isLt
  constructor
  · intro h
    refine ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  · rintro ⟨_, e⟩
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_sub] at this
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- **The lock checkpoints' half of a step.** -/
theorem locksM_bwp {pre c lock nextLock : DW} {e : W .u64} {same : W .mask} {cut one : W .u64} (hp : pre.Lt n) (hc : c.Lt n) (hl : lock.Lt n)
    (hn : nextLock.Lt n) (he : e.id < n) (hsm : same.id < n) (hcut : cut.id < n) (ho : one.id < n)
    (sm : V same.id = maskOf (decide (V e.id = V c.c.id))) (ct : V cut.id = 688128#64) (o : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (locksM pre c lock nextLock e same cut one) (fun x n' _ => n ≤ n' ∧ (x.1.Lt n' ∧ x.2.Lt n') ∧
      x.1.v V = (if V e.id = V c.c.id then lock.v V else
        if (V e.id).toNat = (V c.c.id).toNat + 1 ∧ ¬ (V c.d.id).toNat < 688128 then nextLock.v V else pre.v V) ∧
      x.2.v V = (if ¬ V e.id = V c.c.id ∨ (V c.d.id).toNat < 688128 then pre.v V else nextLock.v V)) := by
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨_, _, _, _⟩ := hc
  obtain ⟨_, _, _, _⟩ := hl
  obtain ⟨_, _, _, _⟩ := hn
  unfold locksM
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro early _ _ _ ⟨_, _, _, h1⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with inner h2
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro below _ _ _ ⟨_, _, _, h3⟩
  bstep prev h4
  bstep next h5
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with inner₂ h6
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with cross h7
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with lock' h8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with nextLock' h9
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, ?_, ?_⟩
  · have nx := next_epoch_iff (V e.id) (V c.c.id)
    show lock'.v V = _
    rw [h8, sm, maskOf_getLsbD_zero, h7, h3, maskOf_getLsbD_zero, h6, h5, maskOf_getLsbD_zero, h4, o, h2, h1, maskOf_getLsbD_zero, ct]
    by_cases a : V e.id = V c.c.id <;> by_cases b : (V c.c.id).toNat < (V e.id).toNat <;> by_cases d : V e.id - 1#64 = V c.c.id <;>
      by_cases k : (V c.d.id).toNat < 688128 <;> simp [a, b, d, k, nx]
  · show nextLock'.v V = _
    rw [h9, sm, maskOf_getLsbD_zero, h2, h1, maskOf_getLsbD_zero, ct]
    by_cases a : V e.id = V c.c.id <;> by_cases k : (V c.d.id).toNat < 688128 <;> simp [a, k]

/-- **The draw**: what comes back is a winning output of a key of the table. -/
theorem drawM_bwp (hs : IsComp H Q sponge) {seed stakes : DW} {slot zero one : W .u64} (h₁ : seed.Lt n) (h₂ : stakes.Lt n) (h₃ : slot.id < n)
    (hz : zero.id < n) (ho : one.id < n) (z : V zero.id = 0#64) (o : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk (samasikaContracts H Q) mem) V g true n es (drawM seed stakes slot zero one) (fun out n' _ => n ≤ n' ∧
      out.Lt n' ∧ Won H Q (seed.v V) (stakes.v V) (V slot.id) (out.v V)) := by
  unfold drawM
  refine SemBWP.step cellM_bwp ?_
  intro sk _ _ _ ⟨_, hsk, _⟩
  refine SemBWP.step cellM_bwp ?_
  intro a _ _ _ ⟨_, ha, _⟩
  have ⟨_, _, _, _⟩ := ha
  refine SemBWP.step cellM_bwp ?_
  intro table _ _ _ ⟨_, ht, _⟩
  have ⟨_, _, _, _⟩ := ht
  bstep ssq c1
  bstep pkw c2
  bstep ev c3
  bfrag hashD_bwp hs (by dlt) (by dlt) with pk e1
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro leaf _ _ _ ⟨_, hl, e2⟩
  have ⟨_, _, _, _⟩ := hl
  have e2 := e2 rfl
  bstep sibs c4
  bstep levels c5
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro u _ _ _ ⟨_, _, e3, _⟩
  have e3 := e3 rfl rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with held e4
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e5⟩
  have e5 := e5 rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with x e6
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro out _ _ _ ⟨_, hout, e7⟩
  have ⟨_, _, _, _⟩ := hout
  have e7 := e7 rfl
  refine SemBWP.step (winM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) z o) ?_
  intro _ _ _ _ ⟨_, e8⟩
  refine .pure fun _ _ _ => ⟨by omega, by dlt, ?_⟩
  dsimp only at e3
  rw [o, c5] at e3
  change Climb H Q stakeDepth (V a.d.id).toNat (leaf.v V) (table.v V) at e3
  simp only [dwv, z, c1, c2, c3] at e1 e2 e4 e6
  rw [e1.1] at e2
  rw [e2.1] at e3
  rw [e6.1] at e7
  refine ⟨vrfPk H (sk.v V), (V a.d.id).toNat, V a.a.id, V a.b.id, ⟨⟨sk.v V, e1.2, rfl, e6.2, e7.2, e7.1⟩,
    ⟨table.v V, e2.2, e3, e4.2, e4.1.symm.trans e5⟩, ?_⟩⟩
  exact decide_eq_true e8

end

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem block_region (hs : IsComp H Q sponge) : RegionSatisfiesContract samasikaBook sponge (samasikaContracts H Q) blockSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ blockProg (fun r _ _ =>
    OneBlock H Q (dgAt cs 0) (recAt mem (mem (V r.id)).1) ((List.range 13).map (spineWord mem (mem (V r.id)).2)))
  rw [← hp]
  unfold blockProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero k0
  bstep one k1
  refine SemBWP.step headM_bwp ?_
  intro h _ _ _ ⟨_, hh, _⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := hh
  have hc := hh.clock
  have ⟨_, _, _, _⟩ := hc
  have hled := hh.ledger
  have ⟨_, _, _, _⟩ := hled
  refine SemBWP.step cellM_bwp ?_
  intro ledger _ _ _ ⟨_, hl', _⟩
  have ⟨_, _, _, _⟩ := hl'
  refine SemBWP.step cellM_bwp ?_
  intro taken _ _ _ ⟨_, htk, _⟩
  refine SemBWP.step cellM_bwp ?_
  intro t _ _ _ ⟨_, ht, _⟩
  have ⟨_, _, _, _⟩ := ht
  bfrag chainM_bwp hs _ (by dlt) (fun x m => (hh.blocks x m).mono (by omega)) with r₀ e1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (clockM_bwp (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) k0 k1) ?_
  intro cw' _ _ _ ⟨_, ⟨_, _⟩, ⟨e17, e18⟩, tick⟩
  bstep same e3
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with seed e4
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with stakes e5
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with nextStakes e6
  bstep cut e8
  refine SemBWP.step (locksM_bwp (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) e3 e8 k1) ?_
  intro lk _ _ _ ⟨_, ⟨_, _⟩, e7, e12⟩
  bfrag drawM_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) k0 k1 with vrf won
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro early _ _ _ ⟨_, _, _, e9⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with mixed e10
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with nextSeed e11
  refine SemBWP.step (boundaryM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) k0) ?_
  intro bdy _ _ _ ⟨_, hbd, eb, qb⟩
  bfrag chainM_bwp hs _ (by dlt) (HW.Lt.blocks ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩) with r₁ e13
  bfrag allocD_bwp (by dlt) with root e14
  bstep o₀ e15
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ho, e16⟩
  have ⟨_, _, _, _⟩ := ho
  bstep s12 q12
  bstep s11 q11
  bstep s10 q10
  bstep s9 q9
  bstep s8 q8
  bstep s7 q7
  bstep s6 q6
  bstep s5 q5
  bstep s4 q4
  bstep s3 q3
  bstep s2 q2
  bstep s1 q1
  bstep s0 q0
  bstep ret qr
  refine .pure fun _ _ _ => ?_
  rw [HW.blocks_v, dw0 k0] at e1 e13
  rw [e3, maskOf_getLsbD_zero] at e4 e5 e6 e15 e16
  rw [e9, maskOf_getLsbD_zero, e8] at e11
  refine ⟨h.v V, HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vrf, ledger, bdy⟩, V t.a.id, taken.v V,
    ⟨e1.2, e1.1.symm.trans e2⟩, ⟨e13.2, ?_⟩, tick.later, ?_, won, qb, ?_⟩
  · rw [qr]; exact (e14.trans e13.1).symm
  · have ts := tick.stepDensity (h := h.v V) (h' := HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vrf, ledger, bdy⟩)
    have ep : (V t.b.id).toNat = ssqParams.epochOf (V t.a.id).toNat := by rw [← e17]; exact tick.epoch
    have pl : (V t.c.id).toNat = (V t.a.id).toNat % ssqParams.slotsPerEpoch := by rw [← e18]; exact tick.place
    have cross : (ssqParams.epochOf (V t.a.id).toNat ≠ (h.v V).summary.epoch) ↔ ¬ V t.b.id = V h.clock.c.id := by
      rw [← ep, ← BitVec.toNat_inj]; exact Iff.rfl
    have range : ssqParams.inSeedRange (V t.a.id).toNat = decide ((V t.c.id).toNat < 688128) := by
      unfold Params.inSeedRange; rw [← pl]; rfl
    have nxt : (ssqParams.epochOf (V t.a.id).toNat = (h.v V).summary.epoch + 1) ↔ (V t.b.id).toNat = (V h.clock.c.id).toNat + 1 := by
      rw [← ep]; exact Iff.rfl
    have sc : ssqParams.seedCutoff = 688128 := rfl
    unfold step Params.parentEarly
    simp only [ts, range, cross, nxt]
    unfold Head.summary HW.v
    dsimp only
    rw [e4, e5, e6, e7, e11, e12, e10.1, eb]
    have bl : ∀ x : Dg, boundaryLeaf H x (V h.clock.a.id).toNat (V h.clock.b.id).toNat = H x ⟨V h.clock.a.id, V h.clock.b.id, 0#64, 0#64⟩ :=
      fun x => by simp [boundaryLeaf]
    by_cases c : V t.b.id = V h.clock.c.id <;> by_cases k : (V t.c.id).toNat < 688128 <;>
      by_cases w : ssqParams.subWindow (V h.clock.b.id).toNat < ssqParams.subWindow (V t.a.id).toNat <;>
      by_cases pk : (V h.clock.d.id).toNat < 688128 <;>
      by_cases nx : (V t.b.id).toNat = (V h.clock.c.id).toNat + 1 <;>
      simp [c, k, w, pk, nx, sc, Params.passes, bl, DW.v]
  · rw [qr]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
    unfold takenOf
    rw [show (HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vrf, ledger, bdy⟩).clock.c = V t.b.id from e17,
      show (h.v V).clock.c = V h.clock.c.id from rfl]
    rw [dw0 k0] at e16
    have e₁ : V o.a.id = (o.v V).a := rfl
    have e₂ : V o.b.id = (o.v V).b := rfl
    have e₃ : V o.c.id = (o.v V).c := rfl
    have e₄ : V o.d.id = (o.v V).d := rfl
    rw [e₁, e₂, e₃, e₄, e15, e16, k0]
    by_cases c : V t.b.id = V h.clock.c.id
    · simp only [c, decide_true, ite_true]; rfl
    · simp only [c, decide_false, Bool.false_eq_true, ite_false]; rfl

#assert_std_axioms block_region
#assert_std_axioms drawM_bwp

end PanZk.Zkvm.Samasika.Book
