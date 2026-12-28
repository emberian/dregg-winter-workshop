-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCore

/-! # The installed JSON region in either public HTTPS book

The region and its carry count come from the enclosing book. An
adjacent call may reprocess a byte. Induction is over actual calls.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {sp : SpongeRel} {mem : Heap} {CallOk : SRec → Prop} {cell : Nat}

/-- Common input shape of both existing calls. The first count and
digest are supplied by the caller. -/
def initialCarry (base p segments count room len : Word) (acc : Book.Dg) : List Word :=
  [base, 0#64, 0#64, 0#64, 0#64, p, segments, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, count, room, len] ++ (acc.words ++ [0#64])

/-- Apply a proof about the actual 22-input program directly to a call in
either book. Recursive calls retain their finite derivations. -/
theorem of_lane {big : SemBook} (hb : HasPublicHttps big cell)
    {r : SRec} {calls : List SRec} (runs : PanZk.Zkvm.SemVmRefine.Runs big mem sp r calls)
    (children : ∀ c ∈ calls, CallOk c) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (P : Prop)
    (hp : ∀ (V : Nat → Word) (es : ESt), V 0 = r.arg0 → V 1 = r.arg1 →
      (∀ i < 22, V (2 + i) = r.carry.getD i 0#64) →
      SemBWP mem sp CallOk V ⟨2 + 22⟩ true (3 + 22) es
        (jsonExtractProg cell) (fun _ _ _ => P)) : P := by
  obtain ⟨src, hm, hi, hc, rs, _, _, st, hf, env⟩ := runs
  have hid : src.regionId % 2 ^ 64 = ridJsonExtract := by rw [← BitVec.toNat_ofNat (w := 64), hi, hr]; rfl
  have eq := hb.onlyJsonExtract src hm hid
  subst src
  -- Keep the evaluator abstract while applying the general WP theorem.
  generalize jsonExtractProg cell = prog at hc st hf env hp
  have nc := (semRegionC_no_slots ridJsonExtract "agent_fulfil_json_extract" 1 22
    prog).1
  rw [nc] at hc
  have h := (SemM.evalSrcC_wp ridJsonExtract "agent_fulfil_json_extract" 1 22 prog
    r.arg0 r.arg1 r.fuelIn r.carry hc rs (fun _ log =>
      (∀ qr ∈ log, EnvLogOk mem sp CallOk qr) → P)
    (fun V es v0 v1 vc _ => ⟨fun l g t a s => (hp V es v0 v1 vc).hold l g t a s⟩)
    (st.trans ok)).2
  apply h
  intro qr hqr
  refine ⟨env _ hqr, fun c hcr => children c ?_⟩
  rw [← hf]
  exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩

theorem of_run {big : SemBook} (hb : HasPublicHttps big cell)
    {r : SRec} (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (P : Prop)
    (hp : ∀ (V : Nat → Word) (es : ESt), V 0 = r.arg0 → V 1 = r.arg1 →
      (∀ i < 22, V (2 + i) = r.carry.getD i 0#64) →
      SemBWP mem sp (BookSem big mem sp) V ⟨2 + 22⟩ true (3 + 22) es
        (jsonExtractProg cell) (fun _ _ _ => P)) : P := by
  obtain ⟨_, calls, runs, children⟩ := hd
  exact of_lane hb runs children hr ok P hp

/-- Induction on the finite derivation, restricted to region 28.
Reprocessing a delimiter can leave the byte offset unchanged. -/
theorem induct_run {big : SemBook} (hb : HasPublicHttps big cell)
    {r : SRec} (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (P : SRec → Prop)
    (step : ∀ r : SRec, BookSem big mem sp r → r.region = 28#64 → r.status = 0#64 →
      ∀ (V : Nat → Word) (es : ESt), V 0 = r.arg0 → V 1 = r.arg1 →
        (∀ i < 22, V (2 + i) = r.carry.getD i 0#64) →
        SemBWP mem sp (fun c => c.region = 28#64 → c.status = 0#64 → P c) V ⟨2 + 22⟩ true (3 + 22) es
          (jsonExtractProg cell) (fun _ _ _ => P r)) : P r := by
  revert hr ok
  induction hd with
  | mk r calls runs children ih =>
    intro hr ok
    exact of_lane (CallOk := fun c => c.region = 28#64 → c.status = 0#64 → P c)
      hb runs ih hr ok _ (step r ⟨r, calls, runs, children⟩ hr ok)

#assert_std_axioms of_run induct_run
#print axioms induct_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
