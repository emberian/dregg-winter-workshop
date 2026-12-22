-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SpCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.Settle`: the end of the entry region is the settled root

`spec_settle`: the record `settleSP` leaves is `sbpfSettledRoot` of the program's and the entry state's
digests, the digests the dictionary's last row left (zeros where there is no dictionary) and the run's
result, for some bus commitment. The boundary products say nothing here.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.GigacircuitSparseRam
open PanZk.Zkvm.SbpfWordSem (Dig)

set_option autoImplicit false

/-- The digest a list of value ids holds, `z` standing for a missing one. -/
def digL (w : Nat → BitVec 64) (z : Nat) (l : List Nat) : Dig := dig4 w (l.getD 0 z) (l.getD 1 z) (l.getD 2 z) (l.getD 3 z)

/-- The blocks of `sbpfSettledRoot`: `rootBlocks` but for the last. -/
def settledBlocks (H : Dig → Dig → Dig) (prog regs pre post : Dig) (ver exit cu : BitVec 64) (bus : SbpfHash384) :
    List (Dig × Dig) :=
  let lo : Dig × Dig := ((domSbpfSettled, ver, exit, cu), (bus.1, bus.2.1, bus.2.2.1, bus.2.2.2.1))
  let hi : Dig × Dig := ((domSbpfSettled ^^^ 1#64, bus.2.2.2.2.1, bus.2.2.2.2.2, 0#64), H lo.1 lo.2)
  [(prog, regs), (pre, post), (H prog regs, H pre post), lo, hi, (H (H prog regs) (H pre post), H hi.1 hi.2)]

theorem rootBlocks_eq (H : Dig → Dig → Dig) (prog regs pre post : Dig) (ver exit cu : BitVec 64) (bus : SbpfHash384)
    (calls : Dig) : rootBlocks H prog regs pre post ver exit cu bus calls =
      settledBlocks H prog regs pre post ver exit cu bus ++
        [(sbpfSettledRoot (asSponge H) prog regs pre post ver exit cu bus, calls)] := rfl

variable {E : RunEnv}

theorem any_ts12SP (en a b c d e f g h : Nat) : Any E (ts12SP en a b c d e f g h) := by
  unfold ts12SP SP.hash64; spec_any
theorem any_readCellsSP (en c n : Nat) : Any E (readCellsSP en c n) := spec_mono (spec_readCellsSP en c n) fun _ _ => trivial
theorem any_neqWordsSP (xs ys : List Nat) : Any E (neqWordsSP xs ys) := spec_mono (spec_neqWordsSP xs ys) fun _ _ => trivial
theorem any_orAllSP (xs : List Nat) : Any E (orAllSP xs) := spec_mono (spec_orAllSP xs) fun _ _ => trivial
theorem any_unpackExt5SP (en p : Nat) : Any E (unpackExt5SP en p) := by unfold unpackExt5SP; spec_any
theorem any_extNonZeroMaskSP (e : Nat) : Any E (extNonZeroMaskSP e) :=
  any_bind (spec_mono (spec_extToWords e) fun _ _ => trivial) fun _ => any_bind (any_orAllSP _) fun _ => any_emit _
theorem any_summarySP (en a b : Nat) (p q : List Nat) : Any E (gigaSummary256SbpfSP en a b p q) :=
  any_bind (any_emit _) fun _ => any_bind (any_ts12SP _ _ _ _ _ _ _ _ _) fun _ => any_bind (any_emit _) fun _ => any_ts12SP _ _ _ _ _ _ _ _ _
theorem any_commit48SP (en s : Nat) (p q : List Nat) : Any E (drglinkCommit48SbpfSP en s p q) := by
  unfold drglinkCommit48SbpfSP
  refine any_bind (any_emit _) fun _ => any_bind (any_emit _) fun _ => any_bind (any_emit _) fun _ =>
    any_bind (any_emit _) fun _ => any_bind (any_emit _) fun _ => any_bind (any_ts12SP _ _ _ _ _ _ _ _ _) fun _ =>
    any_bind (any_ts12SP _ _ _ _ _ _ _ _ _) fun _ => any_bind (any_emit _) fun _ => any_bind (any_emit _) fun _ =>
    any_bind (any_emit _) fun _ => any_bind (any_emit _) fun _ => any_bind (any_ts12SP _ _ _ _ _ _ _ _ _) fun _ => spec_pure trivial

theorem spec_settle {H : Dig → Dig → Dig} (hH : IsHash H E.sponge)
    (one z shardIdx sbfVer nDict pChal pAcc exitCode cuUsed hasDict topPtr : Nat)
    (pg rg salt bus : List Nat) :
    Spec E (settleSP one z shardIdx sbfVer nDict pChal pAcc exitCode cuUsed hasDict topPtr pg rg salt
      bus) fun r => (E.w one).getLsbD 0 = true → E.w z = 0#64 → ∀ b, E.w hasDict = maskOf b →
        let pre := if b then rec4 E.heap (E.heap (E.heap (E.w topPtr)).1).1 else zeroD
        let post := if b then rec4 E.heap (E.heap (E.heap (E.w topPtr)).1).2 else zeroD
        ∃ bs : SbpfHash384,
          rec4 E.heap (E.w r) = sbpfSettledRoot (asSponge H) (digL E.w z pg) (digL E.w z rg) pre post
            (E.w sbfVer) (E.w exitCode) (E.w cuUsed) bs ∧
          ∀ x ∈ settledBlocks H (digL E.w z pg) (digL E.w z rg) pre post (E.w sbfVer) (E.w exitCode)
            (E.w cuUsed) bs, Queried H E.sponge x := by
  unfold settleSP
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine spec_bind (spec_consRead _ _) fun pt => spec_bind (spec_consRead _ _) fun pd => spec_bind (any_bind (any_emit _) fun _ => spec_pure trivial) fun pP =>
    spec_bind (spec_hashRead _ _) fun pr => spec_bind (spec_hashRead _ _) fun po => ?_
  refine spec_bind (spec_mux _ _ _) fun a0 => spec_bind (spec_mux _ _ _) fun a1 => spec_bind (spec_mux _ _ _) fun a2 =>
    spec_bind (spec_mux _ _ _) fun a3 => spec_bind (spec_mux _ _ _) fun b0 => spec_bind (spec_mux _ _ _) fun b1 =>
    spec_bind (spec_mux _ _ _) fun b2 => spec_bind (spec_mux _ _ _) fun b3 => ?_
  refine spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ => spec_bind (any_perm _) fun fs =>
    spec_bind (any_readCellsSP _ _ _) fun ch => spec_bind (any_unpackExt5SP _ _) fun u1 =>
    spec_bind (any_unpackExt5SP _ _) fun u2 => ?_
  refine spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_emit _) fun _ => spec_bind (any_emitE _ rfl) fun _ => spec_bind (any_emitE _ rfl) fun _ =>
    spec_bind (any_readCellsSP _ _ _) fun acc => spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_emitE _ rfl) fun _ => ?_
  refine spec_bind (any_neqWordsSP _ _) fun _ => spec_bind (any_extNonZeroMaskSP _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_emitE _ rfl) fun _ => spec_bind (any_emitE _ rfl) fun _ => spec_bind (any_extNonZeroMaskSP _) fun _ =>
    spec_bind (any_orAllSP _) fun _ => spec_bind (any_emit _) fun _ =>
    spec_bind (any_bind (any_emit _) fun _ => spec_pure trivial) fun _ => ?_
  refine spec_bind (any_bind (any_emit _) fun _ => any_emit _) fun _ => spec_bind (any_summarySP _ _ _ _ _) fun sum =>
    spec_bind (any_emit _) fun _ => spec_bind (any_commit48SP _ _ _ _) fun b48 => spec_bind (any_neqWordsSP _ _) fun _ =>
    spec_bind (any_bind (any_emit _) fun _ => spec_pure trivial) fun _ => ?_
  refine spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun prh => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun rh =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun lh => spec_bind (spec_const _) fun d0 =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun lo => spec_bind (spec_const _) fun d1 =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun hi => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun st =>
    spec_mono (spec_hashAlloc _ _ _ _ _) fun r => ?_
  intro er est ehi ed1 elo ed0 elh erh eprh
  iterate 40 intro _
  intro eb3 eb2 eb1 eb0 ea3 ea2 ea1 ea0 epo epr _ epd ept hone hz b hb
  obtain ⟨x0, x1, x2, x3, rfl, est⟩ := est
  obtain ⟨y0, y1, y2, y3, rfl, ehi⟩ := ehi
  obtain ⟨u0, u1, u2, u3, rfl, elo⟩ := elo
  obtain ⟨l0, l1, l2, l3, rfl, elh⟩ := elh
  obtain ⟨m0, m1, m2, m3, rfl, erh⟩ := erh
  obtain ⟨n0, n1, n2, n3, rfl, eprh⟩ := eprh
  simp only [List.getD_cons_zero, List.getD_cons_succ] at er est ehi elo elh erh eprh
  obtain ⟨r1', r2'⟩ := er hone
  obtain ⟨est, qst⟩ := est hone
  obtain ⟨ehi, qhi⟩ := ehi hone
  obtain ⟨elo, qlo⟩ := elo hone
  obtain ⟨elh, qlh⟩ := elh hone
  obtain ⟨erh, qrh⟩ := erh hone
  obtain ⟨eprh, qprh⟩ := eprh hone
  have hpre : dig4 E.w a0 a1 a2 a3 = if b then rec4 E.heap (E.heap (E.heap (E.w topPtr)).1).1 else zeroD := by
    unfold dig4
    rw [ea0, ea1, ea2, ea3, hb, hz, maskBit]
    cases b with
    | false => rfl
    | true =>
      have hon : (E.w hasDict).getLsbD 0 = true := by rw [hb]; rfl
      obtain ⟨g0, g1, g2, g3⟩ := epr hon
      rw [hb, maskBit] at epd ept
      simp only [↓reduceIte] at epd ept ⊢
      rw [g0, g1, g2, g3, epd.1, ept.1]
      rfl
  have hpost : dig4 E.w b0 b1 b2 b3 = if b then rec4 E.heap (E.heap (E.heap (E.w topPtr)).1).2 else zeroD := by
    unfold dig4
    rw [eb0, eb1, eb2, eb3, hb, hz, maskBit]
    cases b with
    | false => rfl
    | true =>
      have hon : (E.w hasDict).getLsbD 0 = true := by rw [hb]; rfl
      obtain ⟨g0, g1, g2, g3⟩ := epo hon
      rw [hb, maskBit] at epd ept
      simp only [↓reduceIte] at epd ept ⊢
      rw [g0, g1, g2, g3, epd.2, ept.1]
      rfl
  rw [hpre, hpost] at erh qrh
  change _ = H (digL E.w z pg) (digL E.w z rg) at eprh
  change Queried H E.sponge (digL E.w z pg, digL E.w z rg) at qprh
  refine ⟨(E.w (b48.getD 0 z), E.w (b48.getD 1 z), E.w (b48.getD 2 z), E.w (b48.getD 3 z), E.w (b48.getD 4 z),
    E.w (b48.getD 5 z)), ?_, ?_⟩
  · have hr : rec4 E.heap (E.w r) = dig4 E.w x0 x1 x2 x3 := by unfold rec4 dig4; rw [r1', r2']
    rw [hr, est, elh, eprh, erh, ehi, elo]
    unfold dig4
    rw [ed0, ed1, hz]
    rfl
  · rw [elh, ehi, eprh, erh, elo] at qst
    rw [elo] at qhi
    rw [eprh, erh] at qlh
    unfold dig4 at qst qhi qlo
    rw [ed0, ed1, hz] at qst
    rw [ed1, hz, ed0] at qhi
    rw [ed0] at qlo
    simp only [settledBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨qprh, qrh, qlh, qlo, qhi, qst⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.spec_settle
