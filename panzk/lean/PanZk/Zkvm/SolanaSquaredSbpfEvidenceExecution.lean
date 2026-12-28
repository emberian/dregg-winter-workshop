-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceMachine

/-! The execution-root comparison of region 25, with witnesses for the
sparse execution, the dictionary walk and both views of the call tape. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

def RowsRead (mem : Heap) (sponge : SpongeRel) (n dict segs : Word) (rows : Dg) (changes : Word) : Prop :=
  if n = 0#64 then rows = Dg.zero ∧ changes = 0#64 else
    ∃ r, Called mem sponge 26 0#64 n ([dict, segs] ++ Dg.zero.words ++ [0#64]) r ∧
      rows = recAt mem (mem r).1 ∧ changes = (mem r).2

structure TapeRead (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (base off cells : Word) (calls : Dg) : Prop where
  positive : 0 < cells.toNat
  walk : ∃ r, Called mem sponge 38 (base + off) (base + off + (cells - 1#64)) [] r
  hash : ∃ r, Called mem sponge 7 0#64 cells
      [off, SbpfChiplets.domSbpfCalls, 0#64, 0#64, 0#64, base] r ∧
    Q (recAt mem (base + r)) ⟨cells, SbpfChiplets.domSbpfCalls, 0#64, 0#64⟩ ∧
    calls = H (recAt mem (base + r)) ⟨cells, SbpfChiplets.domSbpfCalls, 0#64, 0#64⟩

structure MachineRunAt (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (base segs len cu : Word) (image : List Word) (changes exit : Word) where
  hdr : List Word
  dict : Word
  program : Dg
  checked : HeaderOk H mem base len image hdr dict program
  ret : Word
  ran : SparseRan mem sponge base ret
  rows : Dg
  touched : RowsRead mem sponge (hdr.getD 18 0#64) dict segs rows changes
  calls : Dg
  tape : TapeRead H Q mem sponge base (hdr.getD 44 0#64) (hdr.getD 45 0#64) calls
  root : recAt mem (base + ret) = executionRootWithExitSpec H program rows calls
    (hdr.getD 39 0#64) len cu (hdr.getD 18 0#64) exit

abbrev MachineRun (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (base segs len cu : Word) (image : List Word) (changes : Word) :=
  MachineRunAt H Q mem sponge base segs len cu image changes 0#64

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem MachineRun.lift {base segs len cu changes : Word} {image : List Word}
    (m : MachineRun H Q mem sponge base segs len cu image changes)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2) :
    SparseLifted mem sponge base m.ret := m.checked.lift tabs m.ran

namespace Run

def executeM (base one z segs inputLen cu exit : Wire) (image : Words) : SemM (Wire × Wire) := do
  let zero := zeroD z
  let (hdr, dict, ran) ← headerM base one z inputLen image
  let words := idx hdr 18
  let stk := idx hdr 39
  let ret ← callW z (← k SbpfSparse.rOpen) (← k SbpfChiplets.rDecode) [base]
  let sparse ← readD (← base +w ret)
  -- A run may touch no memory at all.
  let touched ← neZeroW words
  let (rows, changes) ← withGuard touched (do
    let (rows, changes) ← consReadW (← callW (← k 26) z words ([dict, segs] ++ zero.wires ++ [z])).toConsPtr
    return (← readD rows, changes))
  let changes ← muxW touched changes z
  -- What it asked, and what it was told.
  let tape ← base +w (idx hdr 44)
  let cells := idx hdr 45
  requireLtW z cells
  let _ ← callW (← k 38) tape (← tape +w (← cells -w one))
  let dom ← constW SbpfChiplets.domSbpfCalls
  let asked ← callW (← k SbpfChiplets.rCodeHash) z cells [idx hdr 44, dom, z, z, z, base]
  let asked ← readD (← base +w asked)
  let calls ← hashD asked ⟨cells, dom, z, z⟩
  sameD sparse (← executionRootWithExit ran (← muxD touched rows zero) calls stk inputLen cu words exit z)
  pure (changes, cells)

set_option maxHeartbeats 1200000 in
theorem execute_bwp (hs : IsComp H Q sponge) (sub : ∀ r, C r → BoundedCall mem sponge r)
    {base one z segs inputLen cu exit : Wire} {image : Words}
    (hb : base.id < n) (ho : one.id < n) (hz : z.id < n) (hseg : segs.id < n)
    (hl : inputLen.id < n) (hcu : cu.id < n) (hexit : exit.id < n) (bi : Below image n) (li : image.length = 18)
    (vo : V one.id = 1#64) (vz : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (executeM base one z segs inputLen cu exit image)
      (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
        ∃ m : MachineRunAt H Q mem sponge (V base.id) (V segs.id) (V inputLen.id) (V cu.id)
          (vs V image) (V o.1.id) (V exit.id), V o.2.id = m.hdr.getD 45 0#64) := by
  unfold executeM k
  have zero : (zeroD z).v V = Dg.zero := by simp [DW.v, zeroD, vz, Dg.zero]
  have bz : (zeroD z).Lt n := ⟨hz, hz, hz, hz⟩
  refine (header_bwp hs hb ho hz hl bi li vo vz).step ?_
  intro ⟨hdr, dict, prog⟩ m _ _ ⟨_, bh, lh, hd, hprog, header⟩
  dsimp only at bh lh hd hprog header ⊢
  have i18 := idx_lt bh (by omega) 18
  have i39 := idx_lt bh (by omega) 39
  have i44 := idx_lt bh (by omega) 44
  have i45 := idx_lt bh (by omega) 45
  have word (i : Nat) (hi : i < 62) : V (idx hdr i).id = (vs V hdr).getD i 0#64 :=
    idx_v hdr (by omega)
  bstep op vop
  bstep dec vdec
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (fun w hw => by rcases List.mem_singleton.mp hw with rfl; omega)).step ?_
  intro ret _ _ _ ⟨_, hret, run, _⟩
  have ran : SparseRan mem sponge (V base.id) (V ret.id) := by
    obtain ⟨der, fuel⟩ := sub _ (run rfl)
    rw [vz, vop, vdec] at der
    exact ⟨_, _, fuel, der⟩
  bstep ptr vptr
  bfrag readD_bwp (by wlt) with root vroot
  rw [vptr] at vroot
  bstep touched vt
  have bit : (V touched.id).getLsbD 0 = decide ((vs V hdr).getD 18 0#64 ≠ 0#64) := by
    rw [vt, maskOf_getLsbD_zero, word 18 (by decide)]
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bstep k26 v26
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, zeroD, DW.wires] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro point _ _ _ ⟨_, hp, walk, _⟩
  refine (bwp_consReadW (p := point.toConsPtr) hp).step ?_
  intro ⟨rowPtr, cnt⟩ _ _ _ ⟨_, br, bc, pair, _⟩
  dsimp only [W.toConsPtr] at br bc pair ⊢
  refine (readD_bwp br).step ?_
  intro rows _ _ _ ⟨_, brow, vrow⟩
  refine .pure fun _ _ _ => ?_
  bstep changes vchanges
  bstep tape vtape
  bstep cellTest pos
  rw [vz, word 45 (by decide)] at pos
  rw [word 44 (by decide)] at vtape
  bstep k38 v38
  bstep span vspan
  bstep stop vstop
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).step ?_
  intro endPtr _ _ _ ⟨_, _, ask, _⟩
  have asking := called_of_sub sub 38 0 _ (ask rfl) rfl v38 rfl
  change Called mem sponge 38 (V tape.id) (V stop.id) [] (V endPtr.id) at asking
  rw [vstop, vspan, vo, vtape, word 45 (by decide)] at asking
  bstep dom vdom
  bstep tag vtag
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro hashed _ _ _ ⟨_, _, hash, _⟩
  have hashing := called_of_sub sub 7 6 _ (hash rfl) rfl vtag rfl
  simp only [List.map_cons, List.map_nil, vz, vdom, word 44 (by decide), word 45 (by decide)] at hashing
  bstep address vaddr
  bfrag readD_bwp (by wlt) with asked vasked
  rw [vaddr] at vasked
  refine (hashD_bwp hs (by dlt) (dwLt (by wlt) (by wlt) (by wlt) (by wlt))).step ?_
  intro calls _ _ _ ⟨_, hcalls, value⟩
  obtain ⟨vcalls, q⟩ := value rfl
  have block : DW.v V ⟨idx hdr 45,dom,z,z⟩ =
      ⟨(vs V hdr).getD 45 0#64,SbpfChiplets.domSbpfCalls,0#64,0#64⟩ := by
    simp only [DW.v, vdom, vz, word 45 (by decide)]
  rw [vasked, block] at vcalls q
  refine (muxD_bwp (by wlt) (brow.mono (by omega)) (bz.mono (by omega))).step ?_
  intro selected _ _ _ ⟨_, hsel, vsell⟩
  have touch : RowsRead mem sponge ((vs V hdr).getD 18 0#64) (V dict.id)
      (V segs.id) (selected.v V) (V changes.id) := by
    unfold RowsRead
    rw [vsell, vchanges, zero, vz, bit]
    split
    · rename_i h
      simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, and_self]
      <;> exact ⟨rfl,rfl⟩
    · rename_i h
      have active : (true && (V touched.id).getLsbD 0) = true := by rw [Bool.true_and, bit, decide_eq_true h]
      have tr := called_of_sub sub 26 7 _ (walk active) rfl v26 rfl
      simp only [List.map_append, List.map_cons, List.map_nil,
        DW.wires, zeroD, vz, word 18 (by decide)] at tr
      refine ⟨V point.id, tr, ?_, ?_⟩
      · simpa only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, (pair active).1]
          using vrow active
      · simpa only [decide_eq_true h, ↓reduceIte] using (pair active).2
  refine (bwp_executionRootWithExit hs rfl (hprog.mono (by omega)) hsel (hcalls.mono (by omega))
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) vz).step ?_
  intro expected _ _ _ ⟨_, he, ve⟩
  refine (sameD_bwp (by dlt) he).step ?_
  intro _ _ _ _ ⟨_, same⟩
  have eq := same rfl
  rw [vroot, ve, word 39 (by decide), word 18 (by decide)] at eq
  refine .pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; wlt, ⟨vs V hdr, V dict.id, prog.v V, header, V ret.id,
    ran, selected.v V, touch, calls.v V, ⟨pos, ⟨_, asking⟩, ⟨_, hashing, q, vcalls⟩⟩, eq⟩, word 45 (by decide)⟩

end Run

#assert_std_axioms MachineRun.lift Run.execute_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
