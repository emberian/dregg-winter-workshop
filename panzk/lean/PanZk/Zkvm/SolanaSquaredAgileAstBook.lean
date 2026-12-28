-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAstRegion
import PanZk.Zkvm.SolanaSquaredAgileEntryIds

/-!
# Successful numeral and AST calls of the Agile book

Induct on the derivation, using the actual region lookup, argument words, carried words and
the child records in the execution log. No assumption about the shape of the heap is needed
to derive the three contracts.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Ast

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked Flat flat_bits flat_index)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64 exprBounded64)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.VaultFloor (Bits bitsOf)
open PanZk.ZkLean.AgileVerifier (bitsVal)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}

private def Results (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (r : SRec) : Prop :=
  r.status = 0#64 →
    (r.region = 11#64 → BitsC H Q mem r.arg0 r.arg1 r.carry r.ret) ∧
    (r.region = 12#64 → NatC H Q mem r.arg0 r.arg1 r.carry r.ret) ∧
    (r.region = 13#64 → AstC H Q mem r.arg0 r.arg1 r.carry r.ret)

private theorem results (hs : IsComp (comp H) (asked Q) sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) : Results H Q mem r := by
  have ib : Gives mem (Results H Q mem) bitsId (BitsC H Q) :=
    fun _ h e t => (h t).1 e
  have inat : Gives mem (Results H Q mem) natId (NatC H Q) :=
    fun _ h e t => (h t).2.1 e
  have ia : Gives mem (Results H Q mem) astId (AstC H Q) :=
    fun _ h e t => (h t).2.2 e
  induction run with
  | mk r calls hr _ ih =>
    intro ok
    obtain ⟨src, hsrc, id, len, rs, ret, _, st, log, valid⟩ := hr
    have child : ∀ qr ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (Results H Q mem) qr := by
      intro qr hqr
      refine ⟨valid qr hqr, fun c hc => ih c ?_⟩
      rw [← log]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩
    rw [← ret]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have eq := agile_lookup bitsId bitsSrc rfl src hsrc (id.trans e)
      subst src
      refine Closing.meets_of_bwp bitsId "ssq_agile_bits" 1 4 bits256Prog
        (P := BitsC H Q mem) ?_ _ _ _ _ rs len (st.trans ok) child
      intro x y cs _ V es h0 h1 hv
      rw [← h0, ← h1]
      exact bits_bwp hs ib hv
    · have eq := agile_lookup natId natSrc rfl src hsrc (id.trans e)
      subst src
      refine Closing.meets_of_bwp natId "ssq_agile_nat" 1 0 natProg
        (P := NatC H Q mem) ?_ _ _ _ _ rs len (st.trans ok) child
      intro x y cs _ V es h0 h1 _
      rw [← h0, ← h1]
      exact nat_bwp hs inat
    · have eq := agile_lookup astId astSrc rfl src hsrc (id.trans e)
      subst src
      refine Closing.meets_of_bwp astId "ssq_agile_ast" 1 0 astProg
        (P := AstC H Q mem) ?_ _ _ _ _ rs len (st.trans ok) child
      intro x y cs _ V es h0 h1 _
      rw [← h0, ← h1]
      exact ast_bwp hs ia ib inat

theorem of_call (hs : IsComp (comp H) (asked Q) sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) (reg : r.region = 13#64) (ok : r.status = 0#64)
    (dictOk : Dict H Q mem) : Checked H Q mem r.arg0 (recAt mem (mem r.ret).1) :=
  (results hs run ok).2.2 reg dictOk

/-- A successful canonical read names exactly the bits of the four carried words. -/
theorem canonical_of_call (hs : IsComp (comp H) (asked Q) sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) (reg : r.region = 11#64) (ok : r.status = 0#64)
    (dictOk : Dict H Q mem) (mode : r.arg1 ≠ 0#64) :
    Canon H Q r.arg0 (dgAt r.carry 0) (recAt mem r.ret) :=
  (results hs run ok).1 reg dictOk mode

theorem bits_of_call (hs : IsComp (comp H) (asked Q) sponge) :
    Gives mem (BookSem agileBook mem sponge) bitsId (BitsC H Q) :=
  fun _ h reg ok => canonical_of_call hs h reg ok

theorem nat_of_call (hs : IsComp (comp H) (asked Q) sponge) :
    Gives mem (BookSem agileBook mem sponge) natId (NatC H Q) :=
  fun _ h reg ok => (results hs h ok).2.1 reg

theorem astM_bwp (hs : IsComp (comp H) (asked Q) sponge)
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p zero : W .u64} (hp : p.id < n) (hz : zero.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (astM p zero)
      (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.id < n') ∧
        (gVal = true → Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V))) := by
  unfold astM
  bstep k hk
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
  intro r _ _ _ ⟨_, _, run, _⟩
  bstep c hc
  bfrag readD_bwp (by wlt) with d hd
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t dictOk => ?_⟩
  rw [hd t, (hc t).1]
  exact of_call hs (run t) hk rfl dictOk

#assert_std_axioms of_call canonical_of_call bits_of_call nat_of_call astM_bwp

end PanZk.Zkvm.SolanaSquared.Agile.Ast
