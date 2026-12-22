-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldFinalLoop

/-! Discharge the terminal refinement on the compiled receipt path. The output witnesses come from the actual final memory. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


variable {F G H : Mem} {cd : Bytes} {k : Nat} {w g : Vec} {st : RoundState}

theorem final_match (s : Sealed cd k w g st F) (cos : CosTable (replay cd k) F)
    (p : TtResult F st.2.2 (tt cd k) G)
    (fin : TermState G (traceTerm st.2.2 (freshVec cd k) w g (tt cd k)) 6 H) :
    (replay cd k).matches (reg H) ∧ reg H 9 = nonceOf cd k ∧ CosTable (replay cd k) H := by
  have keep (i : Nat) (l : i < 19 ∨ i = 21 ∨ 1704 ≤ i ∧ i < 2216) :
      reg H i = reg F i :=
    (fin.1 i (by unfold FinalKey;omega)).trans (p.1 i (by unfold TtSaved;omega))
  have claimOk : claim H = (replay cd k).claim :=
    s.claim_eq (by rw [claim,claim,keep 17 (by decide),keep 18 (by decide)])
  have endOk : (reg H 19,reg H 20) = (replay cd k).expected := by
    have target := s.expected_eq
    rw [expected_terms] at target
    exact Eq.trans fin.2 target
  refine ⟨⟨claimOk,endOk,(keep 21 (by decide)).trans s.seed_eq⟩,
    (keep 9 (by decide)).trans s.data.pins.nonce,?_⟩
  intro j hj
  have t := cos j hj
  have eq : memCosSin + 32*j = 32*(1704+j) := by unfold memCosSin;omega
  rw [eq] at t ⊢
  exact (keep (1704+j) (by omega)).trans t

theorem after_mapping (e : Env) (hr : 16 < e.rank) (hh : HeaderOk e.ctx.calldata k) :
    Triple e (Holds e (Mapped e.ctx.calldata k))
      (RoundsOut e.ctx.calldata k (replay e.ctx.calldata k) e.w) (Accepts False) ttTail := by
  rw [tt_split]
  rintro t ⟨F,p,line⟩
  obtain ⟨u,v,st,s⟩ := p.ready
  have sz : st.2.2.size ≤ 20 := by rw [s.size];exact hh.1.2.2.1.2.2.2.2.2.1
  have cnt : reg F 6 = st.2.2.size := s.data.pins.rings.trans s.size.symm
  have first := tt_run e (by omega) sz s.data.points.words cnt s.data.pins.seed
  have last : Triple e (Holds e (TtResult F st.2.2 (tt e.ctx.calldata k)))
      (RoundsOut e.ctx.calldata k (replay e.ctx.calldata k) e.w) (Accepts False) traceEnd := by
    rintro y ⟨G,r,l⟩
    have endRun := six_terms_run e hr (from_tt s p.crt p.us r)
    refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h) endRun y l
    rintro z ⟨H,fin,frame⟩
    obtain ⟨m,n,c⟩ := final_match s p.cos r fin
    exact ⟨reg H,H,m,n,c,fun _ _ => rfl,frame⟩
  exact chain (xs := ttOps) (y := traceEnd) (ys := []) first last t line

theorem transform_refines (ctx : CallContext) (w : World) : TransformRefines ctx w :=
  after_crt (fun _ hh _ => after_mapping (top ctx w) (by decide : 16 < 18) hh)

theorem rounds_refine (ctx : CallContext) (w : World) : RoundsRefine replay ctx w :=
  rounds_of_transform (transform_refines ctx w)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.final_match
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.after_mapping
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.transform_refines
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_refine
