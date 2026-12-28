-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonBook
import PanZk.Zkvm.PublicHttpsJsonEof

/-! # Entry wires and the final invocation of the installed scanner -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp recAt dgAt dwAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {H : Comp} {Q : Asked} {sp : SpongeRel} {mem : Heap} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {cell : Nat}

/-- Eliminate a fixed input wire without simplifying all subsequent
binds on every rewrite. -/
theorem input_bwp {x : U} {k : U → SemM U} {goal : U → Nat → ESt → Prop}
    (h : SemBWP mem sp CallOk V g true n es (k x) goal) :
    SemBWP mem sp CallOk V g true n es (pure x >>= k) goal := h

theorem carry_bwp {i : Nat} {k : U → SemM U} {goal : U → Nat → ESt → Prop}
    (h : SemBWP mem sp CallOk V g true n es (k ⟨2+i⟩) goal) :
    SemBWP mem sp CallOk V g true n es (carryInW i >>= k) goal := h

theorem after_checks {prog : SemM U} {P : Prop} (p : P) :
    SemBWP mem sp CallOk V g true n es prog (fun _ _ _ => P) :=
  ⟨fun _ _ _ _ _ _ => p⟩

macro "jsonInputs" : tactic => `(tactic| (
  unfold jsonExtractProg
  refine input_bwp (x := ⟨0⟩) ?_
  refine input_bwp (x := ⟨1⟩) ?_
  iterate 18 refine carry_bwp ?_))

macro "jsonLit" w:ident h:ident k:term : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 $k))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

/-- The final invocation of region 28 in the enclosing book. All of the
inputs here are the actual carried words, including the digest and count. -/
theorem eof_of_run {big : SemBook} (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    {r : SRec} (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (eof : r.arg0 = r.arg1) :
    endAt H Q (recAt mem (BitVec.ofNat 64 cell)) r.carry := by
  refine of_run hb hd hr ok _ ?_
  intro V es v0 v1 vc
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
  refine after_checks ?_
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

#assert_std_axioms eof_of_run
#print axioms eof_of_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
