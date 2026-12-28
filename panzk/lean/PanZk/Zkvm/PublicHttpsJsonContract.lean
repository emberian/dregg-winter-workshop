-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsSound
import PanZk.Zkvm.PublicHttpsJsonStep

/-! # The JSON slot in PublicHttps.ReaderProofs

A RegionContract sees arguments, carried words and the return value.
Each node below records the real evaluator, replies and successful
recursive calls. Fuel is local to each node, as it is in the contract
interface. The separate BookSem induction retains the actual fuel.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp dgAt dwAt recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def scanner (cell : Nat) :=
  SemM.regionC ridJsonExtract "agent_fulfil_json_extract" 1 22 (jsonExtractProg cell)

/-- Finite derivation for the actual public reader, projected to the
arguments visible to the surrounding contract table. -/
inductive Checked (src : SemSrc) (sp : SpongeRel) (mem : Heap) :
    Word → Word → List Word → Word → Prop where
  | step (pos lim fuel : Word) (cs : List Word) (rs : List Reply)
      (len : cs.length = src.ncarry)
      (status : (evalSrc src pos lim fuel cs rs).status = 0#64)
      (replies : ∀ qr ∈ (evalSrc src pos lim fuel cs rs).log, ReplyOk mem sp qr)
      (children : ∀ qr ∈ (evalSrc src pos lim fuel cs rs).log,
        ∀ c, callRec qr = some c → c.region = 28#64 → c.status = 0#64 →
          Checked src sp mem c.arg0 c.arg1 c.carry c.ret) :
      Checked src sp mem pos lim cs (evalSrc src pos lim fuel cs rs).ret

def runC (cell : Nat) (sp : SpongeRel) : RegionContract := Checked (scanner cell) sp

variable {big : SemBook} {cell : Nat} {sp : SpongeRel} {mem : Heap} {r : SRec}
  {H : Comp} {Q : Asked}

private theorem satisfies_checked {K : BookContracts big} {src : SemSrc}
    (hk : K src.regionId = Checked src sp) (id : src.regionId = ridJsonExtract) :
    RegionSatisfiesContract big sp K src := by
  intro m a b fuel cs rs len status log
  rw [hk]
  refine Checked.step a b fuel cs rs len status (fun qr h => (log qr h).1) ?_
  intro qr h c e reg good
  have child := (log qr h).2 c e good
  rw [reg, show (28#64).toNat = src.regionId from id.symm, hk] at child
  exact child

/-- This is the type of the `json` field of `ReaderProofs`. -/
theorem run_satisfies {K : BookContracts big} (hk : K ridJsonExtract = runC cell sp) :
    RegionSatisfiesContract big sp K (scanner cell) := by
  have id : (scanner cell).regionId = ridJsonExtract := regionC_id ..
  exact satisfies_checked (big := big) (K := K) (src := scanner cell)
    (by rw [id]; exact hk) id

theorem reader_json {entry : RegionContract} {readers : Nat → RegionContract}
    (hk : readers 28 = runC cell sp) :
    RegionSatisfiesContract big sp (contracts big H Q entry readers) (scanner cell) := by
  have row : contracts big H Q entry readers ridJsonExtract = readers 28 := rfl
  exact run_satisfies (big := big) (sp := sp) (cell := cell)
    (K := contracts big H Q entry readers) (row.trans hk)

/-- The same projected contract at either installed call site. -/
theorem book_run (hb : HasPublicHttps big cell)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    runC cell sp mem r.arg0 r.arg1 r.carry r.ret := by
  revert hr ok
  induction hd with
  | mk r calls runs children ih =>
    intro hr ok
    obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
    have eq := hb.onlyJsonExtract src hm (by rw [← BitVec.toNat_ofNat (w := 64), hi, hr]; rfl)
    subst src
    rw [← ret]
    refine Checked.step (src := scanner cell) r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans ok) env ?_
    intro qr h c e reg good
    exact ih c (by rw [← hf]; exact List.mem_filterMap.mpr ⟨qr, h, e⟩) reg good

/-- Common elimination principle for the evaluator and the surrounding
book. The successful current call is available at each induction step. -/
def ScannerInduction (cell : Nat) (mem : Heap) (sp : SpongeRel) (valid : SRec → Prop) : Prop :=
  ∀ {r : SRec}, valid r → r.region = 28#64 → r.status = 0#64 →
  ∀ P : SRec → Prop,
    (∀ x : SRec, valid x → x.region = 28#64 → x.status = 0#64 →
      ∀ (V : Nat → Word) (es : ESt), V 0 = x.arg0 → V 1 = x.arg1 →
        (∀ i < 22, V (2 + i) = x.carry.getD i 0#64) →
        SemBWP mem sp (fun c => c.region = 28#64 → c.status = 0#64 → P c) V ⟨2 + 22⟩ true (3 + 22) es
          (jsonExtractProg cell) (fun _ _ _ => P x)) → P r

theorem book_induction (hb : HasPublicHttps big cell) :
    ScannerInduction cell mem sp (BookSem big mem sp) := by
  intro r hd hr ok
  exact induct_run hb hd hr ok

def projected (cell : Nat) (mem : Heap) (sp : SpongeRel) (x : SRec) : Prop :=
  runC cell sp mem x.arg0 x.arg1 x.carry x.ret

private theorem apply_checked {p q fuel : Word} {cs : List Word} {rs : List Reply}
    (len : cs.length = (scanner cell).ncarry)
    (status : (evalSrc (scanner cell) p q fuel cs rs).status = 0#64)
    {CallOk : SRec → Prop}
    (log : ∀ qr ∈ (evalSrc (scanner cell) p q fuel cs rs).log, EnvLogOk mem sp CallOk qr)
    {goal : Prop}
    (wp : ∀ V es, V 0 = p → V 1 = q →
      (∀ i < 22, V (2+i) = cs.getD i 0#64) →
      SemBWP mem sp CallOk V ⟨2+22⟩ true (3+22) es (jsonExtractProg cell) (fun _ _ _ => goal)) :
    goal := by
  unfold scanner at len log status
  generalize jsonExtractProg cell = prog at len log status wp
  rw [(semRegionC_no_slots ridJsonExtract "agent_fulfil_json_extract" 1 22 prog).1] at len
  exact (SemM.evalSrcC_wp ridJsonExtract "agent_fulfil_json_extract" 1 22 prog p q fuel cs len rs
    (fun _ entries => (∀ qr ∈ entries, EnvLogOk mem sp CallOk qr) → goal)
    (fun V es v0 v1 vc _ => ⟨fun l g t a s => (wp V es v0 v1 vc).hold l g t a s⟩)
    status).2 log

theorem contract_induction : ScannerInduction cell mem sp (projected cell mem sp) := by
  intro r hd hr ok P step
  have aux : ∀ a b cs ret, Checked (scanner cell) sp mem a b cs ret →
      ∀ x : SRec, x.arg0 = a → x.arg1 = b → x.carry = cs → x.ret = ret →
        x.region = 28#64 → x.status = 0#64 → P x := by
    intro a b cs ret h
    induction h with
    | step a b fuel cs rs len status replies children ih =>
      intro x a0 a1 carry out reg good
      have here : projected cell mem sp x := by
        unfold projected
        rw [a0, a1, carry, out]
        exact Checked.step a b fuel cs rs len status replies children
      refine apply_checked (p := a) (q := b) (cs := cs) (fuel := fuel) (rs := rs) (mem := mem) (sp := sp) (cell := cell)
        (CallOk := fun c => c.region = 28#64 → c.status = 0#64 → P c)
        len status ?_ ?_
      · intro qr e
        exact ⟨replies qr e, fun c eq h1 h2 => ih qr e c eq h1 h2 c rfl rfl rfl rfl h1 h2⟩
      · intro V es v0 v1 vc
        exact step x here reg good V es (v0.trans a0.symm) (v1.trans a1.symm)
          (fun i bnd => by rw [carry]; exact vc i bnd)
  exact aux r.arg0 r.arg1 r.carry r.ret hd r rfl rfl rfl rfl hr ok

/-- The same inlined EOF checks for either form of the induction. -/
theorem end_via {valid : SRec → Prop} (ind : ScannerInduction cell mem sp valid)
    (hs : IsComp H Q sp) (hd : valid r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    r.arg0 = r.arg1 → endAt H Q (recAt mem (BitVec.ofNat 64 cell)) r.carry := by
  refine ind hd hr ok (fun x => x.arg0 = x.arg1 →
    endAt H Q (recAt mem (BitVec.ofNat 64 cell)) x.carry) ?_
  intro r _ _ _ V es v0 v1 vc
  jsonInputs
  jsonLit zero vz 0
  jsonLit one v1' 1
  jsonLit two v2 2
  jsonLit three v3 3
  jsonLit four v4 4
  jsonLit five v5 5
  jsonLit six v6 6
  jsonLit seven v7 7
  mstep eq he
  mstep ne hn
  refine (checkEof_bwp hs (by omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by constructor <;> dsimp [dwAt] <;> omega)
    (by dsimp; omega) vz v1' v2 v4 v5).step ?_
  intro m _ _ _ ⟨_, _, _, _, _, _, _, _, _, finish⟩
  refine after_checks fun eof => ?_
  have e : (V eq.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    rw [he, maskOf_getLsbD_zero, v0, v1, eof, decide_eq_true_eq]
  have a := finish e
  unfold endAt
  dsimp only [dgAt]
  rw [← vc 1 (by decide), ← vc 3 (by decide), ← vc 10 (by decide), ← vc 12 (by decide),
    ← vc 13 (by decide), ← vc 14 (by decide), ← vc 15 (by decide), ← vc 16 (by decide),
    ← vc 17 (by decide), ← vc 18 (by decide), ← vc 19 (by decide), ← vc 20 (by decide),
    ← vc 21 (by decide)]
  exact a

#assert_std_axioms end_via run_satisfies reader_json book_run book_induction contract_induction
#print axioms reader_json
#print axioms contract_induction

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
