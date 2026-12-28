-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileSound

/-!
# Challenge tape of an Agile Step

Only the zero and two round cases are enabled. Each two-round check passes
the full length into the first hash and the packed length into region 16.
The records below keep both terms and the successful call itself.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (withG_bwp bit_mask isZeroW_bwp)

set_option autoImplicit false

def stepWord (w : Word) : Dg := ⟨w, 0#64, 0#64, 0#64⟩

def lowChallenge (d : Dg) : Dg := ⟨d.a, d.b, 0#64, 0#64⟩

def AbsorbCall (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (seed : Dg) (msg : Word × Word) (result : Dg) : Prop :=
  Q seed (stepWord msg.2) ∧
  ∃ r, BookSem agileBook mem sponge r ∧ r.status = 0#64 ∧ r.region = 16#64 ∧
    r.arg0 = (msg.2 <<< 2 ||| 2#64) ∧ r.arg1 = msg.1 ∧
    r.carry = (H seed (stepWord msg.2)).words ∧ recAt mem r.ret = result

def TwoRounds (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (seed : Dg) (tb base : Word) : Prop :=
  ∃ s0 s1, AbsorbCall H Q mem sponge seed (mem (tb + 7#64)) s0 ∧
    AbsorbCall H Q mem sponge s0 (mem (tb + 6#64)) s1 ∧
    recAt mem (base + 2#64) = lowChallenge s0 ∧ recAt mem base = lowChallenge s1

def Challenges (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (seed : Dg) (rounds tb : Word) : Prop :=
  (mem (tb + 4#64)).2 = rounds ∧
  (rounds = 0#64 ∨ rounds = 2#64 ∧ TwoRounds H Q mem sponge seed tb (mem (tb + 4#64)).1)

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {V : Nat → Word}
  {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

set_option maxHeartbeats 2000000 in
theorem fsCheckM_bwp (hs : IsComp H Q sponge) {zero rounds tb : W .u64} {seed : DW}
    (z : V zero.id = 0#64) (hz : zero.id < n) (hseed : seed.Lt n) (hr : rounds.id < n) (ht : tb.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (fsCheckM zero seed rounds tb)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → Challenges H Q mem sponge (seed.v V) (V rounds.id) (V tb.id))) := by
  unfold fsCheckM
  bstep kLoop hk
  bstep two htwo
  bfrag isZeroW_bwp (by wlt) with r0 h0
  bstep r2 h2
  bstep both hb
  bstep check ok
  bstep pc epc
  bstep ch ec
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => V ch.2.id = V zero.id) (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
    exact fun _ _ _ l h => ⟨l, trivial, h.2.2⟩
  intro _ _ _ _ ⟨_, _, empty⟩
  refine (withG_bwp (fun _ _ => True) (fun _ => V ch.2.id = V two.id ∧
    TwoRounds H Q mem sponge (seed.v V) (V tb.id) (V ch.1.id)) (by wlt) ?_).weaken ?_
  · intro _ _ _ _ _ _
    bstep check2 len
    bstep p0 e0
    bstep m0 hm0
    bstep p1 e1
    bstep m1 hm1
    bfrag hashD_bwp hs (by dlt) (by dlt) with init0 hi0
    bstep sh0 esh0
    bstep arg0 ea0
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by wall)) ?_
    intro ret0 _ _ _ ⟨_, _, call0, _⟩
    bfrag readD_bwp (by wlt) with s0 hs0
    bstep plus2 ep
    bfrag readD_bwp (by wlt) with c0 hc0
    lts
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, same0⟩
    bfrag hashD_bwp hs (by dlt) (by dlt) with init1 hi1
    bstep sh1 esh1
    bstep arg1 ea1
    refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by wall)) ?_
    intro ret1 _ _ _ ⟨_, _, call1, _⟩
    bfrag readD_bwp (by wlt) with s1 hs1
    bfrag readD_bwp (by wlt) with c1 hc1
    lts
    refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, same1⟩
    refine ⟨by omega, trivial, fun t => ⟨len t, s0.v V, s1.v V, ?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨mb, ml⟩ := hm0 t
      obtain ⟨e, q⟩ := hi0 t
      simp only [W.toConsPtr, e0] at mb ml
      simp only [dwv, ml, z] at e q
      refine ⟨q, _, call0 t, rfl, hk, ?_, mb, ?_, (hs0 t).symm⟩
      · dsimp only; rw [ea0, esh0, ml, htwo]; rfl
      · exact congrArg Dg.words e
    · obtain ⟨mb, ml⟩ := hm1 t
      obtain ⟨e, q⟩ := hi1 t
      simp only [W.toConsPtr, e1] at mb ml
      simp only [dwv, ml, z] at e q
      refine ⟨q, _, call1 t, rfl, hk, ?_, mb, ?_, (hs1 t).symm⟩
      · dsimp only; rw [ea1, esh1, ml, htwo]; rfl
      · exact congrArg Dg.words e
    · have e := same0 t
      rw [hc0 t, ep, dwv, z] at e
      exact e
    · have e := same1 t
      rw [hc1 t, dwv, z] at e
      exact e
  intro _ _ _ l ⟨_, _, checked⟩
  refine ⟨by omega, fun t => ?_⟩
  obtain ⟨base, count⟩ := ec t
  simp only [W.toConsPtr, epc] at base count
  have yes := ok t
  rw [hb, BitVec.getLsbD_or, Bool.or_eq_true] at yes
  rcases yes with y | y
  · have e := empty t y
    rw [h0, bit_mask, decide_eq_true_eq] at y
    exact ⟨count.symm.trans (e.trans (z.trans y.symm)), .inl y⟩
  · obtain ⟨e, twoRounds⟩ := checked t y
    rw [h2, htwo, bit_mask, decide_eq_true_eq] at y
    rw [base] at twoRounds
    exact ⟨count.symm.trans (e.trans (htwo.trans y.symm)), .inr ⟨y, twoRounds⟩⟩

#assert_std_axioms fsCheckM_bwp

end PanZk.Zkvm.SolanaSquared.Agile
