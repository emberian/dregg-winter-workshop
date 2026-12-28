-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfTwoLayouts.Regions
import PanZk.Zkvm.SbpfTwoLayouts.Lift
import PanZk.Zkvm.SemBookFuel
import Dsig.Tactics.StdAxioms

/-!
# Whole-book soundness of `sbpfEvidenceBook`

Composes:
1. Fuel monotonicity (`bookSem_fuel_le`, `runs_subcall_fuel_lt`): every region of
   `sbpfEvidenceBook` has `cost ≥ 1`, so every subcall strictly decreases fuel.
2. `outerContract_of_bookSem`: single structural induction on `BookSem sbpfEvidenceBook`,
   discharging regions 0, 24..29 via `touches_bwp`, `project_bwp`, `runOne_bwp`, `entry_bwp`,
   and `opTabBoth_sound`.
3. `sbpfEvidenceBook_sound`: lifts every run's relocated region-0 call through
   `repeatedSparse_to_sparseCallBook` to an actual `BookSem SbpfSparse.sparseCallBook` derivation
   over `shifted mem run.base` with `< 2 ^ 31` fuel, returning `EntryOk` with `SparseLifted`.
-/

namespace PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChiplets (opTable ctlOf)
open PanZk.Zkvm.SbpfSparse (sparseCallBook)
open PanZk.Zkvm.SbpfChipletSound (opTable_row)
open PanZk.Zkvm.FpPcsLink (shifted even_xor)

set_option autoImplicit false

theorem bookSem_fuel_le {b : SemBook} (hcost : ∀ s ∈ b.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64)
    {mem : Heap} {sponge : SpongeRel} {r : SRec} (hder : BookSem b mem sponge r) :
    r.fuelOut.toNat ≤ r.fuelIn.toNat :=
  SemBookFuel.bookSem_fuel_le hcost hder

theorem runs_subcall_fuel_lt {src : SemSrc} (hcost : 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (hnl : src.ops.all SemBookLookFree.sopNoLook = true)
    {a0 a1 fi : Word} {cs : List Word} {rs : List Reply}
    (hsub : ∀ c ∈ (evalSrc src a0 a1 fi cs rs).log.filterMap callRec, c.fuelOut.toNat ≤ c.fuelIn.toNat)
    (hok : (evalSrc src a0 a1 fi cs rs).status = 0#64) :
    ∀ c ∈ (evalSrc src a0 a1 fi cs rs).log.filterMap callRec, c.fuelIn.toNat < fi.toNat :=
  SemBookFuel.runs_subcall_fuel_lt hcost hnl hsub hok

private theorem outerSrcs_noLook : ∀ s ∈ outerSrcs, s.ops.all SemBookLookFree.sopNoLook = true :=
  List.all_eq_true.1 (by decide +kernel)

/-! ## Whole-book `BookSem` induction over `sbpfEvidenceBook` -/

/-- Relocated sparse execution inside `sbpfEvidenceBook`, carrying the `< 2 ^ 31 - 256` fuel bound. -/
def SparseRan (mem : Heap) (sponge : SpongeRel) (base ret : Word) : Prop :=
  ∃ fi fo : Word, fi.toNat + 256 < 2 ^ 31 ∧
    BookSem sbpfEvidenceBook mem sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, [base]⟩

/-- Lifted execution of `SbpfSparse.sparseCallBook` over `shifted mem base` with `< 2 ^ 31` fuel. -/
def SparseLifted (mem : Heap) (sponge : SpongeRel) (base ret : Word) : Prop :=
  ∃ fi fo : Word, fi.toNat < 2 ^ 31 ∧
    BookSem sparseCallBook (shifted mem base) sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, []⟩

/-- Bridge from `SemBWP` on a `SemM.regionC` source to `evalSrc` given `EnvLogOk`. -/
private theorem evalSrcC_of_bwp {α : SemTy} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    (rid : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    {a0 a1 fi : Word} {cs : List Word} {rs : List Reply} (hcs : cs.length = ncarry)
    {P : Word → Prop}
    (hbwp : ∀ (V : Nat → Word) (es₁ : ESt), V 0 = a0 → V 1 = a1 →
      (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge CallOk V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun retW _ _ => P (V retW.id)))
    (hok : (evalSrc (SemM.regionC rid name cost ncarry prog) a0 a1 fi cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC rid name cost ncarry prog) a0 a1 fi cs rs).log,
      EnvLogOk mem sponge CallOk qr) :
    P (evalSrc (SemM.regionC rid name cost ncarry prog) a0 a1 fi cs rs).ret :=
  (SemM.evalSrcC_wp rid name cost ncarry prog a0 a1 fi cs hcs rs
    (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge CallOk qr) → P ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF =>
      (hbwp V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
    hok).2 hlog

/-- Single structural induction over `BookSem sbpfEvidenceBook` discharging all outer regions (0, 24..29). -/
theorem outerContract_of_bookSem {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {r : SRec} (hder : BookSem sbpfEvidenceBook mem sponge r)
    (hfi : r.fuelIn.toNat + 256 < 2 ^ 31) :
    outerContract H Q mem sponge SparseRan r := by
  induction hder with
  | mk r calls hrun hcalls ih =>
    intro hok
    have henv : ∀ (src : SemSrc) (rs : List Reply),
        src ∈ sbpfEvidenceBook.srcs → src ∈ outerSrcs →
        (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).status = 0#64 →
        (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log.filterMap callRec = calls →
        (∀ q ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log, ReplyOk mem sponge q) →
        ∀ qr ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log,
          EnvLogOk mem sponge (outerContract H Q mem sponge SparseRan) qr := by
      intro src rs hsrc houter hst hclog hrep qr hqr
      have hlt := runs_subcall_fuel_lt (sbpfEvidenceBook_costs src hsrc) (outerSrcs_noLook src houter)
        (fun c hc => bookSem_fuel_le sbpfEvidenceBook_costs (hcalls c (hclog ▸ hc))) hst
      refine ⟨hrep qr hqr, fun c hcr => ?_⟩
      have hcmem : c ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log.filterMap callRec :=
        List.mem_filterMap.2 ⟨qr, hqr, hcr⟩
      exact ih c (hclog ▸ hcmem) (by have := hlt c hcmem; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Region 0 (relocated sparse entry)
      intro hreg ha0 ha1 hcl
      cases hcs : r.carry with
      | nil => simp [hcs] at hcl
      | cons b rest =>
        cases rest with
        | cons _ _ => simp [hcs] at hcl
        | nil =>
          refine ⟨r.fuelIn, r.fuelOut, hfi, ?_⟩
          have hrEq : r = ⟨0#64, 23#64, 9#64, r.fuelIn, r.ret, r.fuelOut, 0#64, [b]⟩ := by
            cases r; simp_all
          simp only [List.getD_cons_zero]
          rw [← hrEq]
          exact .mk r calls hrun hcalls
    · -- Region 26 (`touches`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = touchesSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [touchesSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv touchesSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      dsimp only [touchesSrc] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp 26 "touches" 1 7 touches hcl
        (fun V es₁ h0 h1 hvc => touches_bwp hs hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 27 (`counter`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = counterSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [counterSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv counterSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      rw [show counterSrc = SemM.regionC 27 "counter" 1 1 (project false) from rfl] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp (P := fun rv => Nonempty (ProjectOk H Q mem false r.arg0 r.arg1 (r.carry.getD 0 0#64) rv))
        27 "counter" 1 1 (project false) hcl
        (fun V es₁ h0 h1 hvc => project_bwp hs hp false hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 28 (`transfer_checked`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = transferCheckedSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [transferCheckedSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv transferCheckedSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      rw [show transferCheckedSrc = SemM.regionC 28 "transfer_checked" 1 1 (project true) from rfl] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp (P := fun rv => Nonempty (ProjectOk H Q mem true r.arg0 r.arg1 (r.carry.getD 0 0#64) rv))
        28 "transfer_checked" 1 1 (project true) hcl
        (fun V es₁ h0 h1 hvc => project_bwp hs hp true hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 29 (`op_table_pair`)
      intro hreg ha0 hcl
      cases hcs : r.carry with
      | nil => simp [hcs] at hcl
      | cons tv3 rest =>
        cases rest with
        | cons _ _ => simp [hcs] at hcl
        | nil =>
          have hrEq : r = ⟨29#64, 0#64, r.arg1, r.fuelIn, r.ret, r.fuelOut, 0#64, [tv3]⟩ := by
            cases r; simp_all
          have hder29 : BookSem sbpfEvidenceBook mem sponge ⟨29#64, 0#64, r.arg1, r.fuelIn, r.ret, r.fuelOut, 0#64, [tv3]⟩ :=
            hrEq ▸ (ExecLookup.Derives.mk r calls hrun hcalls)
          have htab := opTabBoth_sound hder29
          intro j hj
          simp only [List.getD_cons_zero]
          rw [opTable_row j hj 0 (by decide), opTable_row j hj 3 (by decide)]
          exact htab j hj
    · -- Region 25 (`runOne`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = runOneSrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [runOneSrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv runOneSrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      dsimp only [runOneSrc] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp 25 "run" 1 6 runOne hcl
        (fun V es₁ h0 h1 hvc => runOne_bwp hs hcl h0 h1 hvc)
        (hst.trans hok) hlog
    · -- Region 24 (`entry`)
      intro hreg hcl
      obtain ⟨src, hsrc, hrid, _, rs, hret, _, hst, hclog, hrep⟩ := hrun
      have hsEq : src = entrySrc := outer_unique (by simp [outerSrcs]) src hsrc (hrid.trans (hreg.trans (by rw [entrySrc_meta.1])))
      rw [hsEq] at hsrc hret hst hclog hrep
      have hlog := henv entrySrc rs hsrc (by simp [outerSrcs]) (hst.trans hok) hclog hrep
      rw [show entrySrc = SemM.regionC 24 "evidence" 1 8 entry from rfl] at hret hst hlog
      rw [← hret]
      exact evalSrcC_of_bwp (P := fun rv => Nonempty (EntryOk H Q mem sponge SparseRan
          (fun _ => dgAt r.carry 0) (fun _ => dgAt r.carry 4) (fun _ => recAt mem rv) rv))
        24 "evidence" 1 8 entry hcl
        (fun V es₁ _ _ hvc => entry_bwp (_a0 := r.arg0) (_a1 := r.arg1) hs hp hcl hvc)
        (hst.trans hok) hlog

/-! ## Lifting every run in `EntryOk` from `SparseRan` to `SparseLifted` -/

theorem even_of_and1 {x : Word} (h : x &&& 1#64 = 0#64) : x.getLsbD 0 = false := by
  have hb := congrArg (fun v : Word => v.getLsbD 0) h
  simpa using hb

/-- `rec4` on the shifted heap equals `dgToDig (recAt mem (base + p))` for any even `base`. -/
theorem rec4_shifted_eq {mem : Heap} {base p : Word} (heven : base.getLsbD 0 = false) :
    SbpfChipletSound.rec4 (shifted mem base) p = dgToDig (recAt mem (base + p)) := by
  unfold SbpfChipletSound.rec4 shifted recAt dgToDig
  rw [even_xor base p heven]

/-- Lift a single `JoinedRun` from `SparseRan` to `SparseLifted` using `opTabBoth`. -/
def JoinedRun.lift {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    (hop : OpTabBothOk mem tabV0 tabV3)
    (run : JoinedRun H Q mem sponge SparseRan tabV0 tabV3) :
    JoinedRun H Q mem sponge SparseLifted tabV0 tabV3 :=
  { run with
    sparseRan := by
      obtain ⟨fi, fo, hfi, hder⟩ := run.sparseRan
      have heven : run.base.getLsbD 0 = false := even_of_and1 run.base_even
      have hhdr1 : (shifted mem run.base 0#64).2 = run.ver := by
        have hget := (heapWords_getD mem run.base 31 0 (by decide)).2
        rw [← run.hdr_eq] at hget
        simpa [shifted] using hget.symm.trans run.ver_hdr.symm
      have hhdr25 : (shifted mem run.base 12#64).2 = run.hdr.getD 25 0#64 := by
        have hget := (heapWords_getD mem run.base 31 12 (by decide)).2
        rw [← run.hdr_eq] at hget
        simpa [shifted] using hget.symm
      have hver : (shifted mem run.base 0#64).2 = 0#64 ∨ (shifted mem run.base 0#64).2 = 3#64 := by
        rw [hhdr1, run.ver_eq]
        cases run.spl <;> simp
      have htab : ∀ j < 256,
          (shifted mem run.base ((shifted mem run.base 12#64).2 + BitVec.ofNat 64 j)).1 =
          BitVec.ofNat 64 (ctlOf (shifted mem run.base 0#64).2.toNat j) := by
        intro j hj
        rw [hhdr1, run.ver_eq, hhdr25]
        have hsh : shifted mem run.base (run.hdr.getD 25 0#64 + BitVec.ofNat 64 j) =
            mem ((if run.spl then tabV0 else tabV3) + BitVec.ofNat 64 j) := by
          unfold shifted; rw [← BitVec.add_assoc, run.tab_eq]
        rw [hsh]
        obtain ⟨h0, h3⟩ := hop j hj
        cases run.spl
        · simp only [Bool.false_eq_true, ↓reduceIte, show (3#64 : Word).toNat = 3 by decide]
          rw [h3, opTable_row j hj 3 (by decide)]
        · simp only [↓reduceIte, show (0#64 : Word).toNat = 0 by decide]
          rw [h0, opTable_row j hj 0 (by decide)]
      refine ⟨fi + 256#64, fo, ?_, repeatedSparse_to_sparseCallBook heven hfi hver htab hder⟩
      rw [BitVec.toNat_add, show (256#64 : Word).toNat = 256 by decide]
      omega }

theorem JoinedRun.lift_claim {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    (hop : OpTabBothOk mem tabV0 tabV3) (run : JoinedRun H Q mem sponge SparseRan tabV0 tabV3) :
    (run.lift hop).claim = run.claim := rfl

/-- Lift an entire `EntryOk` from `SparseRan` to `SparseLifted`. -/
def EntryOk.lift {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {pre inst ret : Word → Dg} {retPtr : Word}
    (e : EntryOk H Q mem sponge SparseRan pre inst ret retPtr) :
    EntryOk H Q mem sponge SparseLifted pre inst ret retPtr :=
  { e with
    runs := e.runs.map (JoinedRun.lift e.opTab)
    runs_len := by simp [e.runs_len]
    chain_in := by
      have hmap : (e.runs.map (JoinedRun.lift e.opTab)).map (·.claim) = e.runs.map (·.claim) := by
        rw [List.map_map]; rfl
      rw [hmap]; exact e.chain_in
    chain_eq := by
      have hmap : (e.runs.map (JoinedRun.lift e.opTab)).map (·.claim) = e.runs.map (·.claim) := by
        rw [List.map_map]; rfl
      rw [hmap]; exact e.chain_eq }

/-- Every accepted region-29 (`op_table_pair`) run of `sbpfEvidenceBook` establishes `OpTabBothOk`. -/
theorem opTabBothOk_of_bookSem {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 fi ret fo : Word}
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨29#64, 0#64, tabV0, fi, ret, fo, 0#64, [tabV3]⟩) :
    OpTabBothOk mem tabV0 tabV3 := by
  have htab := opTabBoth_sound hder
  intro j hj
  rw [opTable_row j hj 0 (by decide), opTable_row j hj 3 (by decide)]
  exact htab j hj

/-- **Master PanZk soundness theorem for `sbpfEvidenceBook`**:
any accepted run of region 24 (`entry`) on `cs` (`length = 8`: `pre_root ++ instance`) with fuel
`< 2 ^ 31 - 256` establishes `EntryOk` with every run (`1..64`) backed by an actual
`BookSem SbpfSparse.sparseCallBook` derivation over `shifted mem run.base` (`SparseLifted`). -/
theorem sbpfEvidenceBook_sound {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {a0 a1 fi ret fo : Word} {cs : List Word} (hcs : cs.length = 8) (hfi : fi.toNat + 256 < 2 ^ 31)
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, cs⟩) :
    Nonempty (EntryOk H Q mem sponge SparseLifted
      (fun _ => dgAt cs 0) (fun _ => dgAt cs 4) (fun _ => recAt mem ret) ret) := by
  have ⟨e⟩ := (outerContract_of_bookSem hs hp hder hfi rfl).2.2.2.2.2.2 rfl hcs
  exact ⟨e.lift⟩

#assert_std_axioms
  bookSem_fuel_le runs_subcall_fuel_lt outerContract_of_bookSem
  opTabBothOk_of_bookSem rec4_shifted_eq sbpfEvidenceBook_sound

end PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts
