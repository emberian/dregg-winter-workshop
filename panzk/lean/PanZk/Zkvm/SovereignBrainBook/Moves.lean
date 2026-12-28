-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Contracts
import PanZk.Zkvm.SovereignBook.Steps
import PanZk.Zkvm.SovereignBrainBook.Opening
import PanZk.Zkvm.SovereignBrainBook.Native
import PanZk.Zkvm.SovereignBrainBook.Payments

/-!
# From the installed regions to the entry contract

The four fragments of the crank check the cut, the child proof, the native act and
the asset payments. Induction on the actual call tree retains each child derivation
so the hiding verifier can consume it in Sound.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (nameWords childM fourM wordM)
open PanZk.Zkvm.SolanaSquared.Fold (childM_bwp fourM_bwp wordM_bwp)
open PanZk.Zkvm.SolanaSquared.Closing (Checked outOf meets_of_bwp)
open PanZk.Zkvm.ProofFission.Book (mulW wp_mulW low high)
open PanZk.Zkvm.TransparentMachine (has_of)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 4096

section MoveBwp

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap} {V : Nat → Word} {es₁ : ESt}

set_option maxHeartbeats 3000000 in
theorem brainFund_bwp :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainFundProg (fun _ _ _ => fundC mem) := by
  unfold brainFundProg
  mstep zero h0; cell at_ hat; cell o0 ho; cell n0 hn
  amount l₁; mstep t ht; amount l₂; same hs₀; kept hk
  refine .pure fun _ _ _ => ?_
  unfold fundC oldD newD
  rw [← hat, ← ho, ← hn]; rw [ht] at l₂
  refine ⟨l₁, l₂, ?_, hk⟩
  rw [hs₀]; simp only [DW.v, ht]

set_option maxHeartbeats 6000000 in
theorem brainMail_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainMailProg (fun _ _ _ => mailC H Q mem) := by
  unfold brainMailProg mailSaltM; dsimp only
  mstep zero h0; mstep one h1
  cell at_ hat; cell t0 ht0; cell t1 ht1; cell t2 ht2; cell arg harg
  cell from_ hfrom; cell more hmore; cell words hwords
  amount l₀
  refine (pow2M_bwp (by widx) (by widx) h1).step ?_; intro bcap _ _ _ ⟨_, _, hbcap⟩
  mstep nextSlot hnextSlot; mstep u inBeacon
  same narrow; mstep u least; mstep u gain; mstep u short; mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  chained hs with l hl
  cell o1 ho1; cell o5 ho5
  mstep u room; mstep count hcount; mstep fees hfees
  amount l₁; amount l₂; cell n1 hn1; same s₁
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_; intro inbox _ _ _ ⟨_, _, hin⟩
  replace hin := hin rfl
  cell n5 hn5; same s₅; cell me hme
  simp only [bind_assoc]
  bfrag tagM_bwp _ (by widx) (by widx) with tg htg
  chained hs with salt hsalt
  refine (hashD_bwp hs (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro b _ _ _ ⟨_, _, hb⟩; replace hb := hb rfl
  chained hs with t ht; cell tx htx; same s₆; kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0
  rw [zz] at narrow hl hsalt hb ht
  unfold mailC oldD newD termD
  rw [← hat, ← ht0, ← ht1, ← ht2, ← harg, ← hfrom, ← hmore, ← hwords, ← ho1, ← ho5, ← hn1, ← hn5, ← hme, ← htx]
  dsimp only
  obtain ⟨qw, ew, _⟩ := callKnownF (r := rWords) (by decide) hk (hcall rfl)
  change ChainIn H Q ((zD zero).v V) _ at qw
  change chainFrom H ((zD zero).v V) _ = words.v V at ew
  rw [zz] at qw ew
  simp only [DW.v, Dg.zero, Dg.mk.injEq] at narrow
  rw [hfees] at l₂; rw [hnextSlot, h1, hbcap] at inBeacon
  have el : l.v V = chain H [from_.v V, more.v V, words.v V] := hl.1
  refine ⟨l₀, inBeacon, ⟨narrow.1, narrow.2.1, narrow.2.2.1⟩, least, gain,
    ⟨heapWords mem (V arg.a.id) (V arg.b.id).toNat, by rw [heapWords_length]; exact short, qw, ew⟩,
    hl.2, room, l₁, l₂, ?_, ⟨by rw [← el]; exact hin.2, by rw [s₅, hin.1, el]⟩, ?_, hkeep⟩
  · rw [s₁]; simp only [DW.v, hcount, hfees, h1]
  · rw [s₆, ht.1, hb.1, hsalt.1, htg, el, h0]; rfl

set_option maxHeartbeats 6000000 in
theorem brainPass_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainPassProg (fun _ _ _ => passC H Q mem) := by
  unfold brainPassProg; dsimp only
  mstep zero h0; mstep one h1
  cell at_ hat; cell t1 ht1; cell o0 ho0; cell o2 ho2; cell o6 ho6
  cell c0 hc0; cell c1 hc1; cell c2 hc2; cell c3 hc3
  amount l₁; mstep u gain; chained hs with c hc; same s₁
  mstep last hlast; mstep u late; mstep t ht; amount l₂; mstep e he; amount l₃
  cell n0 hn0; same s₂; mstep woke hwoke
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_
  intro w _ _ _ ⟨_, _, hw⟩
  cell n2 hn2; same s₃; cell n6 hn6; same s₄; kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0
  rw [zz] at hc hw s₄
  unfold passC cutCells oldD newD termD
  rw [← hat, ← ht1, ← ho0, ← ho2, ← ho6, ← hc0, ← hc1, ← hc2, ← hc3, ← hn0, ← hn2, ← hn6]
  dsimp only
  rw [hlast] at late; rw [ht] at l₂; rw [he, h1] at l₃; rw [ite_mask hwoke] at hw
  refine ⟨l₁, gain.trans h0, hc.2, hc.1.symm.trans s₁, late, l₂, l₃, ?_, s₃.trans hw, s₄, hkeep⟩
  rw [s₂]; simp only [DW.v, ht, he, h1]

private theorem brainWithoutM_bwp (_hs : IsComp H Q sponge) {n : Nat} {es : ESt}
    {zero one : W .u64} {d : DW} (hz : zero.id < n) (ho : one.id < n) (hd : d.Lt n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true n es (brainWithoutM zero one d)
      (fun _ n' _ => n ≤ n' ∧ Without H Q mem (d.v V)) := by
  unfold brainWithoutM
  cell arg harg; mstep u lt_; mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  cell o1 ho1; cell n1 hn1; mstep count hcount
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, s₁⟩
  have zz := zD_vB h0
  obtain ⟨xs, len, q₁, e₁, q₂, e₂, at_⟩ := callKnownF (r := rWithout) (by decide) hk (hcall rfl)
  change ChainIn H Q ((zD zero).v V) xs at q₁
  change chainFrom H ((zD zero).v V) xs = _ at e₁
  change ChainIn H Q ((zD zero).v V) (xs.eraseIdx (V arg.c.id).toNat) at q₂
  change chainFrom H ((zD zero).v V) (xs.eraseIdx (V arg.c.id).toNat) = _ at e₂
  change (V arg.c.id).toNat < (V arg.b.id).toNat → xs[(V arg.c.id).toNat]? = some (d.v V) at at_
  rw [zz] at q₁ e₁ q₂ e₂
  refine ⟨by omega, ?_⟩
  unfold Without
  rw [← harg]
  refine ⟨⟨xs, q₁, e₁, q₂, e₂, at_ lt_⟩, ?_⟩
  unfold oldD newD
  rw [← ho1, ← hn1, s₁ rfl]
  simp only [DW.v, hcount, h1]

set_option maxHeartbeats 8000000 in
theorem brainCollect_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainCollectProg (fun _ _ _ => collectC H Q mem) := by
  unfold brainCollectProg mailSaltM; dsimp only
  mstep zero h0; mstep one h1
  cell at_ hat; cell x0 hx0; cell to hto; cell hi hhi; cell more hmore
  chained hs with d hd
  refine (brainWithoutM_bwp hs (by widx) (by widx) (by dlt) h0 h1).step ?_
  intro _ _ _ _ ⟨_, hwo⟩
  mstep gain hgain; mstep u gained; same shi; mstep two htwo; mstep u le2
  mstep above habove; mstep letter hletter; cell me hme
  chained hs with l hl
  cell arg harg
  simp only [bind_assoc]
  bfrag tagM_bwp _ (by widx) (by widx) with tg htg
  chained hs with theirs htheirs
  cell any hany
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro salt _ _ _ ⟨_, _, hsalt⟩
  mstep eight height
  refine (hashD_bwp hs (by exact ⟨by widx, by widx, by widx, by widx⟩) (by exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro e0 _ _ _ ⟨_, _, he0⟩; replace he0 := he0 rfl
  refine (hashD_bwp hs (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_
  intro e1 _ _ _ ⟨_, _, he1⟩; replace he1 := he1 rfl
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro e2 _ _ _ ⟨_, _, he2⟩; replace he2 := he2 rfl
  refine (muxD_bwp (by widx) (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro owes _ _ _ ⟨_, _, howes⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro b _ _ _ ⟨_, _, hb⟩; replace hb := hb rfl
  chained hs with alone halone
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro both _ _ _ ⟨_, _, hboth⟩; replace hboth := hboth rfl
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro t _ _ _ ⟨_, _, ht⟩
  cell tx htx; same stx; kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0
  rw [zz] at hd shi hl htheirs he0 he1 howes halone
  unfold collectC dueCells
  rw [← hat, ← hx0, ← hto, ← hhi, ← hmore, ← hme, ← harg, ← htx]
  dsimp only
  rw [h1] at habove
  rw [htwo] at hletter le2
  rw [ite_mask habove] at howes ht
  rw [ite_mask hletter] at hsalt
  have e : d.v V = chain H [x0.v V, to.v V, hi.v V, more.v V] := hd.1
  have ea : alone.v V = chain H [H (salt.v V) (owes.v V), me.v V] := by rw [halone.1, hb.1]; rfl
  have eb : both.v V = chain H [H (salt.v V) (owes.v V), me.v V, to.v V] := by rw [hboth.1, ea]; rfl
  have ex : e2.v V = exitD H (to.v V) (x0.v V).b := by
    rw [he2.1, he1.1, he0.1]; unfold exitD
    simp only [DW.v, h0, height]
  refine ⟨hd.2, by rw [← e]; exact hwo, by rw [show (at_.v V).d = V at_.d.id from rfl, gained, hgain, h0]; rfl, shi, le2,
    fun k => ?_, fun k => ?_, fun k => ?_, hkeep⟩
  · have n1 : ¬ V x0.a.id = 1#64 := fun h => by rw [show V x0.a.id = 0#64 from k] at h; exact absurd h (by decide)
    rw [ite_eq_right n1] at ht howes
    exact ⟨salt.v V, by rw [stx, ht, eb, howes]⟩
  · rw [ite_eq_left (show V x0.a.id = 1#64 from k)] at ht howes
    exact ⟨salt.v V, by rw [stx, ht, ea, howes, ex]⟩
  · have n1 : ¬ V x0.a.id = 1#64 := fun h => by rw [show V x0.a.id = 2#64 from k] at h; exact absurd h (by decide)
    rw [ite_eq_right n1] at ht howes
    rw [ite_eq_left (show V x0.a.id = 2#64 from k)] at hsalt
    rw [stx, ht, eb, howes, hsalt, htheirs.1, htg]
    have el : l.v V = chain H [me.v V, ⟨0#64, 0#64, 0#64, V x0.b.id⟩, more.v V] := by
      rw [hl.1]; simp only [DW.v, h0]; rfl
    rw [el, h0]
    rfl

set_option maxHeartbeats 6000000 in
theorem brainLapse_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainLapseProg (fun _ _ _ => lapseC H Q mem) := by
  unfold brainLapseProg; dsimp only
  mstep zero h0; mstep one h1
  cell at_ hat; cell x0 hx0; cell to hto; cell hi hhi; cell more hmore
  chained hs with d hd
  refine (brainWithoutM_bwp hs (by widx) (by widx) (by dlt) h0 h1).step ?_
  intro _ _ _ _ ⟨_, hwo⟩
  mstep u gain; mstep u late; cell o0 ho0; mstep t ht; amount l₁
  cell n0 hn0; same s₁; kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0; rw [zz] at hd
  have e : d.v V = chain H [x0.v V, to.v V, hi.v V, more.v V] := hd.1
  unfold lapseC dueCells oldD newD
  rw [← hat, ← hx0, ← hto, ← hhi, ← hmore, ← ho0, ← hn0]
  dsimp only
  rw [ht] at l₁
  refine ⟨hd.2, by rw [← e]; exact hwo, gain.trans h0, late, l₁, ?_, hkeep⟩
  rw [s₁]; simp only [DW.v, ht]

set_option maxHeartbeats 12000000 in
theorem brainCut_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainCutProg (fun _ _ _ => brainCutC H Q mem) := by
  unfold brainCutProg; dsimp only
  mstep zero h0; mstep one h1
  cell at_ hat; cell t0 ht0; cell t1 ht1; cell t2 ht2
  cell o0 ho0; cell o1 ho1; cell o2 ho2; cell o5 ho5; cell o6 ho6; cell o9 ho9; cell n0 hn0
  amount l₀
  refine (pow2M_bwp (by widx) (by widx) h1).step ?_; intro bcap _ _ _ ⟨_, _, hbcap⟩
  mstep nextSlot hnextSlot; mstep u inBeacon; mstep u gain; same s6
  refine (SemBWP.of_semWP (wp_mulW (by widx) (by widx))).step ?_; intro x _ _ _ ⟨_, ⟨_, _⟩, x₁, x₂⟩
  mstep u mhi; mstep u mle; mstep r hr; mstep u rlt
  mstep same hsame; mstep used hused; mstep sameW hsameW
  cell oldV holdV; cell oldAD holdAD
  refine (pairDM_bwp hs (by widx) (by dlt) (by dlt) h0).step ?_; intro po9 _ _ _ ⟨_, _, hpo9, hqo9⟩
  same so9
  cell aArg2 haArg2; mstep kv hkv
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hvc, _⟩
  cell adArg hadArg; mstep kad hkad
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hadc, _⟩
  cell newV hnewV; cell n9 hn9
  refine (pairDM_bwp hs (by widx) (by dlt) (by dlt) h0).step ?_; intro pn9 _ _ _ ⟨_, _, hpn9, hqn9⟩
  same sn9
  cell cAS hcAS; cell cAB hcAB
  refine (pairDM_bwp hs (by widx) (by dlt) (by dlt) h0).step ?_; intro c3 _ _ _ ⟨_, _, hc3, hqc3⟩
  mstep set hset; mstep come hcome; mstep due hdue
  mstep has hhas; mstep none_ hnone; mstep own hown; mstep spent hspent; mstep left hleft
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u rdue; mstep some_ hsome; mstep u rsome; mstep u rle1; mstep u rle2
  refine (SemBWP.of_semWP (wp_requireLeW (by widx) (by widx))).weaken ?_; intro _ _ _ _ ⟨_, _, rle3⟩
  mstep over hover; mstep free hfree; mstep places hplaces
  mstep aOver haOver; mstep aFree haFree; mstep aPlaces haPlaces
  mstep woke hwoke; mstep reward hreward
  chained hs with c hc
  cell n6 hn6; same sn6; same sn0; cell n1 hn1; same sn1; cell n5 hn5; same sn5; kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0
  rw [zz] at s6 hc sn5
  obtain ⟨vs, _, vd0, qv1, ev1, qv2, ev2, qv3, ev3, qv4, ev4⟩ := callKnownF (r := rVaultsCut) (by decide) hkv (hvc rfl)
  change ChainIn H Q ((zD zero).v V) vs at qv1
  change chainFrom H ((zD zero).v V) vs = _ at ev1
  change ChainIn H Q ((zD zero).v V) (vs.map fun v : Dg => (⟨v.a, v.b, if V sameW.id ≠ 0#64 then v.c else 0#64, 0#64⟩ : Dg)) at qv2
  change chainFrom H ((zD zero).v V) (vs.map fun v : Dg => (⟨v.a, v.b, if V sameW.id ≠ 0#64 then v.c else 0#64, 0#64⟩ : Dg)) = _ at ev2
  change ChainIn H Q ((zD zero).v V) (vs.map fun v : Dg => (⟨v.a, if V sameW.id ≠ 0#64 then v.c else 0#64, 0#64, 0#64⟩ : Dg)) at qv3
  change chainFrom H ((zD zero).v V) (vs.map fun v : Dg => (⟨v.a, if V sameW.id ≠ 0#64 then v.c else 0#64, 0#64, 0#64⟩ : Dg)) = _ at ev3
  change ChainIn H Q ((zD zero).v V) _ at qv4
  change chainFrom H ((zD zero).v V) _ = _ at ev4
  rw [zz] at qv1 ev1 qv2 ev2 qv3 ev3 qv4 ev4
  obtain ⟨ads, lenAds, qads, eads⟩ := callKnownF (r := rADues) (by decide) hkad (hadc rfl)
  change ads.length = (V adArg.b.id).toNat at lenAds
  change ChainIn H Q ((zD zero).v V) ads at qads
  change chainFrom H ((zD zero).v V) ads = _ at eads
  rw [zz] at qads eads
  have due_ := mask_and hdue hset hcome
  rw [ite_mask hsame, h0] at hused
  rw [ite_mask hsame, h0, h1] at hsameW
  rw [ite_mask hhas, h0] at hown
  rw [ite_mask hover, h0, hfree] at hplaces
  rw [ite_mask haOver, h0, haFree] at haPlaces
  rw [ite_mask due_, h0, h1] at hwoke
  rw [ite_mask hhas] at hreward
  rw [h0] at mhi gain
  have sameNe : (V sameW.id ≠ 0#64) ↔ V n0.b.id = V o0.b.id := by
    rw [hsameW]
    by_cases h : V n0.b.id = V o0.b.id
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => by decide⟩
    · rw [ite_eq_right h]; exact ⟨fun n => absurd rfl n, fun e => absurd e h⟩
  simp only [sameNe] at qv2 ev2 qv3 ev3
  unfold brainCutC oldD newD termD
  rw [holdV, holdAD] at hpo9 hqo9
  rw [hnewV, holdAD] at hpn9 hqn9
  rw [hcAS, hcAB] at hc3 hqc3
  rw [← hat, ← ht0, ← ht1, ← ht2, ← ho0, ← ho1, ← ho2, ← ho5, ← ho6, ← ho9, ← hn0, ← hn1, ← hn5, ← hn6, ← hn9, ← hadArg]
  dsimp only
  rw [hnextSlot, h1, hbcap] at inBeacon
  have no : (V n0.b.id).toNat * (V t0.d.id).toNat < 2 ^ 64 := by
    rw [x₂] at mhi
    have := congrArg BitVec.toNat mhi
    unfold high at this
    have b := Nat.mul_le_mul (Nat.le_of_lt_succ (V n0.b.id).isLt) (Nat.le_of_lt_succ (V t0.d.id).isLt)
    rw [BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl] at this
    simp only [Nat.reducePow] at this b ⊢
    omega
  have lowN : (V x.1.id).toNat = (V n0.b.id).toNat * (V t0.d.id).toNat := by rw [x₁]; unfold low; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt no
  have epoch : (V n0.b.id).toNat * (V t0.d.id).toNat ≤ (V at_.b.id).toNat ∧ (V at_.b.id).toNat - (V n0.b.id).toNat * (V t0.d.id).toNat < (V t0.d.id).toNat := by
    rw [lowN] at mle
    refine ⟨mle, ?_⟩
    rw [hr, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, lowN]; exact mle), lowN] at rlt
    exact rlt
  have blocks : [DW.v V ⟨at_.b, woke, reward, left⟩, DW.v V ⟨places, aPlaces, zero, zero⟩, o5.v V, c3.v V] =
      [(⟨(at_.v V).b, if (o2.v V).a ≠ 0#64 ∧ (o2.v V).b.toNat ≤ (at_.v V).b.toNat then 1#64 else 0#64,
        if (o1.v V).a ≠ 0#64 then (o1.v V).b else (t1.v V).a, (o0.v V).a - if (o1.v V).a ≠ 0#64 then 0#64 else (t1.v V).a⟩ : Dg),
       ⟨if (t1.v V).b.toNat < (o1.v V).c.toNat then 0#64 else (t1.v V).b - (o1.v V).c,
        if (t1.v V).b.toNat < (adArg.v V).b.toNat then 0#64 else (t1.v V).b - (adArg.v V).b, 0#64, 0#64⟩,
       o5.v V, pairD H (cellD mem cCutASpent) (cellD mem cCutABudgets)] := by
    simp only [DW.v, hwoke, hreward, hleft, hown, hplaces, haPlaces, h0, ← hc3]
    rfl
  rw [blocks] at hc
  refine ⟨l₀, inBeacon, gain, s6, epoch, ⟨hpo9.symm.trans so9, hqo9⟩,
    ⟨vs, vd0, qv1, ev1, qv2, ev2, qv3, ev3, qv4, ev4⟩,
    ⟨ads, lenAds, qads, eads⟩, ⟨sn9.trans hpn9, hqn9⟩, hqc3, fun e => ?_, hc.2, sn6.trans hc.1, ?_, ?_, sn5, hkeep⟩
  · have g : (true && (V none_.id).getLsbD 0) = true := by
      rw [mask_on (mask_not hnone hhas)]; simp only [Bool.true_and, decide_eq_true_eq]; exact not_not_intro e
    have g₂ := rsome g
    rw [mask_on hsome] at g₂
    have g₁ := rdue g
    rw [mask_on due_] at g₁
    have g₃ := rle1 g; have g₄ := rle2 g; have g₅ := rle3 g
    rw [hown] at g₃
    rw [hspent, hused, hown] at g₄
    rw [hleft, hown] at g₅
    exact ⟨of_decide_eq_true g₁, of_decide_eq_true g₂, g₃, g₄, g₅⟩
  · rw [sn0]; simp only [DW.v, hleft, hown, hspent, hused]; rfl
  · rw [sn1]; simp only [DW.v, h0]

set_option maxHeartbeats 6000000 in
theorem brainCrank_bwp (hs : IsComp H Q sponge) {cs : List Word}
    (hvc : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainCrankProg (fun _ _ _ =>
      brainCrankC H Q (BookSem brainBook mem sponge) mem (dgAt cs 0)) := by
  have c_t : (dwAt 2).v V = dgAt cs 0 := carried4B hvc 0 (by decide)
  unfold brainCrankProg; dsimp only
  mstep zero h0; mstep one h1; mstep two h2
  refine (brainCrankPreM_bwp hs (by dlt) (by widx) (by widx) (by widx) h0 h1 h2).step ?_
  intro ⟨seed, brainDesc, bp, obsRoot, obsSender, obsWords⟩ _ _ _ ⟨_, hsLt, hbdLt, hbpLt, horLt, hosLt, howLt,
    hseedE, hbdE, hbpE, horE, hosE, howE, opens⟩
  dsimp only at hsLt hbdLt hbpLt horLt hosLt howLt hseedE hbdE hbpE horE hosE howE ⊢
  refine (brainCrankChildM_bwp (by widx) hsLt hbdLt hbpLt horLt hosLt howLt hbpE h0).step ?_
  intro out _ _ _ ⟨_, houtLt, houtCell, base, checked, asked⟩
  refine (brainCrankNativeM_bwp hs houtLt (by widx) (by widx) (by widx) h0 h1 h2).step ?_
  intro _ _ _ _ ⟨_, native⟩
  refine (brainCrankPayVecM_bwp hs (by widx) (by widx) (by widx) (by widx) h0 h1 h2).step ?_
  intro _ _ _ _ ⟨_, pays⟩
  cell at_ hat; cell c0 hc0; cell n6 hn6; same sn6
  mstep gain hgain; mstep u hreqGain; kept hkeep
  refine .pure fun _ _ _ => ?_
  have houtS : heapStream mem (V out.id) = outOf mem (cellD mem cBrainPtr).a := by
    unfold outOf; rw [houtCell, hbpE]
  rw [c_t] at hseedE opens
  rw [hbpE] at base checked asked
  rw [hbdE] at checked
  rw [horE, hosE, howE, hseedE] at asked
  rw [houtS] at native pays
  exact
    { opens, base, checked, asked, native, pays
      done := hn6.symm.trans (sn6.trans (zD_vB h0))
      gain := by
        rw [show (cellD mem cAt).d = V at_.d.id from congrArg Dg.d hat.symm, hreqGain, hgain, h0,
          show (cellD mem (cX 0)).c = V c0.c.id from congrArg Dg.c hc0.symm]
      keep := hkeep }

set_option maxHeartbeats 12000000 in
theorem brainEntry_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (hvc : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨10⟩ true 11 es₁ brainEntryProg (fun r _ _ =>
      brainEntryC H Q (BookSem brainBook mem sponge) mem a0 a1 cs (V r.id)) := by
  have c_p : (dwAt 2).v V = dgAt cs 0 := carried4B hvc 0 (by decide)
  have c_t : (dwAt 6).v V = dgAt cs 4 := carried4B hvc 4 (by decide)
  unfold brainEntryProg; dsimp only [W.fromConsPtr, W.fromHashPtr]
  mstep zero h0
  cell t0 ht0; cell t1 ht1; cell t2 ht2; cell t3 ht3; cell t4 ht4; cell t5 ht5; cell t6 ht6
  bfrag tagM_bwp _ (by widx) (by widx) with tt htt
  chained hs with td htd; same st
  bfrag tagM_bwp _ (by widx) (by widx) with ta hta
  cell o0 ho0; cell o1 ho1; cell o2 ho2; cell o3 ho3; cell o4 ho4
  cell o5 ho5; cell o6 ho6; cell o7 ho7; cell o8 ho8; cell o9 ho9
  chained hs with od hod; same so
  cell n0 hn0; cell n1 hn1; cell n2 hn2; cell n3 hn3; cell n4 hn4
  cell n5 hn5; cell n6 hn6; cell n7 hn7; cell n8 hn8; cell n9 hn9
  chained hs with nd hnd
  cell at_ hat; mstep least hleast; mstep most hmost; mstep u hge; mstep u hle
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  cell tx htx; cell me hme; cell inst hinst
  bfrag allocD_bwp (by dlt) with post hpost
  bstep l16 c16; bstep l15 c15; bstep l14 c14; bstep l13 c13; bstep l12 c12; bstep l11 c11
  bstep l10 c10; bstep l9 c9; bstep l8 c8; bstep l7 c7; bstep l6 c6; bstep l5 c5
  bstep l4 c4; bstep l3 c3; bstep l2 c2; bstep l1 c1; bstep l0 c0; bstep ret cr
  refine .pure fun _ _ _ => ?_
  have zz := zD_vB h0
  rw [zz] at htd hod hnd
  rw [hleast] at hge; rw [hmost] at hle
  have hmvK := (hcall rfl).2 rfl
  have hmv : brainMoveC H Q (BookSem brainBook mem sponge) mem (dgAt cs 4) (cellD mem cAt).c.toNat := by
    rw [show (cellD mem cAt).c = V at_.c.id from congrArg Dg.c hat.symm]
    have hlo : 12 ≤ (V at_.c.id).toNat := hge
    have hhi : (V at_.c.id).toNat ≤ 18 := hle
    have hc4 : dgAt ((dwAt 6).wires.map fun w => V w.id) 0 = dgAt cs 4 := by
      simp only [dwAt, DW.wires, List.map_cons, List.map_nil, dgAt, List.getD_cons_zero, List.getD_cons_succ]
      exact c_t
    generalize hr : (V at_.c.id).toNat = k at hlo hhi hmvK ⊢
    rcases (show k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmvK
    · exact hmvK
    · exact hmvK
    · rw [← hc4]; exact hmvK
    · exact hmvK
    · exact hmvK
    · exact hmvK
  have eT : termCells mem = [tt.v V, t0.v V, t1.v V, t2.v V, t3.v V, t4.v V, t5.v V, t6.v V] := by
    rw [htt, h0, ht0, ht1, ht2, ht3, ht4, ht5, ht6]; rfl
  have eO : oldCells mem = [ta.v V, o0.v V, o1.v V, o2.v V, o3.v V, o4.v V, o5.v V, o6.v V, o7.v V, o8.v V, o9.v V] := by
    rw [hta, h0, ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9]; rfl
  have eN : newCells mem = [ta.v V, n0.v V, n1.v V, n2.v V, n3.v V, n4.v V, n5.v V, n6.v V, n7.v V, n8.v V, n9.v V] := by
    rw [hta, h0, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]; rfl
  unfold brainEntryC
  rw [← c_p, ← c_t, eT, eO, eN]
  refine ⟨htd.2, htd.1.symm.trans st, hod.2, hod.1.symm.trans so, hnd.2, by rw [c_t]; exact hmv, ?_, ?_⟩
  · rw [cr]; exact hpost.trans hnd.1
  · rw [cr]
    unfold legWords
    rw [← hat, ← htx, ← hme, ← hinst]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr,
      c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, h0]
    rfl

/-! ## `BookSem` induction over all 27 regions of `brainBook` -/

private theorem brainBook_small (src : SemSrc) (h : src ∈ brainBook.srcs) : src.regionId < 27 := by
  have hm : src.regionId ∈ brainBook.srcs.map (·.regionId) := List.mem_map.2 ⟨src, h, rfl⟩
  rw [brainBook_ids] at hm
  exact List.mem_range.1 hm

set_option maxHeartbeats 4000000 in
/-- **Whole-book `BookSem` induction**: every accepted call in `BookSem brainBook mem sponge`
satisfies its region contract (`9..26`), while `TransparentMachine` calls (`0..8`) carry their
exact `BookSem` derivation for `Fold.called_proof`. -/
theorem brainBook_known (hs : IsComp H Q sponge) (mem : Heap) :
    ∀ r, BookSem brainBook mem sponge r → Known H Q sponge mem r := by
  intro r hder
  induction hder with
  | @mk r calls hruns hcalls ih =>
    refine ⟨ExecLookup.Derives.mk r calls hruns hcalls, fun hst => ?_⟩
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hlog : ∀ qr ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (Known H Q sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc => ih c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
    have hlt := brainBook_small src hsrc
    have hrid : r.region.toNat = src.regionId := by
      rw [← hid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
    rw [hrid, ← hret]
    have hok := hstatus.trans hst
    have hhas := has_of brainBook 27 (by decide) brainBook_ids
    match h : src.regionId with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => trivial
    | 9 =>
      have hs' : src = entrySrc := hhas 9 entrySrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp (P := brainEntryC H Q (BookSem brainBook mem sponge) mem) rEntry "brain_entry" 1 8 brainEntryProg
        (fun a0 a1 cs _ V es₁ _ _ hvc => brainEntry_bwp (a0 := a0) (a1 := a1) hs hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 10 =>
      have hs' : src = pathSrc := hhas 10 pathSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rPath "brain_path" 1 9 brainPathProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainPath_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 11 =>
      have hs' : src = beaconSrc := hhas 11 beaconSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rBeacon "brain_beacon" 1 10 brainBeaconProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainBeacon_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 12 =>
      have hs' : src = mailSrc := hhas 12 mailSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rMail "brain_mail" 1 4 brainMailProg
        (fun _ _ _ _ _ _ _ _ _ => brainMail_bwp hs) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 13 =>
      have hs' : src = fundSrc := hhas 13 fundSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rFund "brain_fund" 1 4 brainFundProg
        (fun _ _ _ _ _ _ _ _ _ => brainFund_bwp) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 14 =>
      have hs' : src = cutSrc := hhas 14 cutSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rCut "brain_cut" 1 4 brainCutProg
        (fun _ _ _ _ _ _ _ _ _ => brainCut_bwp hs) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 15 =>
      have hs' : src = crankSrc := hhas 15 crankSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rCrank "brain_crank" 1 4 brainCrankProg
        (fun _ _ cs _ _ _ _ _ hvc => brainCrank_bwp hs hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 16 =>
      have hs' : src = passSrc := hhas 16 passSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rPass "brain_pass" 1 4 brainPassProg
        (fun _ _ _ _ _ _ _ _ _ => brainPass_bwp hs) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 17 =>
      have hs' : src = collectSrc := hhas 17 collectSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rCollect "brain_collect" 1 4 brainCollectProg
        (fun _ _ _ _ _ _ _ _ _ => brainCollect_bwp hs) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 18 =>
      have hs' : src = lapseSrc := hhas 18 lapseSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rLapse "brain_lapse" 1 4 brainLapseProg
        (fun _ _ _ _ _ _ _ _ _ => brainLapse_bwp hs) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 19 =>
      have hs' : src = lettersSrc := hhas 19 lettersSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rLetters "brain_letters" 1 10 brainLettersProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainLetters_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 20 =>
      have hs' : src = wordsSrc := hhas 20 wordsSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rWords "brain_words" 1 10 brainWordsProg
        (fun a0 a1 cs _ V es₁ e0 e1 hvc => brainWords_bwp hs e0 e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 21 =>
      have hs' : src = withoutSrc := hhas 21 withoutSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rWithout "brain_without" 1 13 brainWithoutProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainWithout_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 22 =>
      have hs' : src = capsSrc := hhas 22 capsSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rCaps "brain_caps" 1 8 brainCapsProg
        (fun a0 a1 cs _ V es₁ e0 e1 hvc => brainCaps_bwp hs e0 e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 23 =>
      have hs' : src = amountsSrc := hhas 23 amountsSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rAmounts "brain_amounts" 1 11 brainAmountsProg
        (fun a0 a1 cs _ V es₁ e0 e1 hvc => brainAmounts_bwp hs e0 e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 24 =>
      have hs' : src = vaultsCutSrc := hhas 24 vaultsCutSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rVaultsCut "brain_vaults_cut" 1 17 brainVaultsCutProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainVaultsCut_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 25 =>
      have hs' : src = vaultsDebitSrc := hhas 25 vaultsDebitSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rVaultsDebit "brain_vaults_debit" 1 15 brainVaultsDebitProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainVaultsDebit_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | 26 =>
      have hs' : src = aDuesSrc := hhas 26 aDuesSrc rfl src hsrc (congrArg (BitVec.ofNat 64) h); subst hs'
      exact meets_of_bwp rADues "brain_adues" 1 4 brainADuesProg
        (fun a0 a1 cs _ V es₁ _ e1 hvc => brainADues_bwp (a0 := a0) hs e1 hvc) r.arg0 r.arg1 r.fuelIn r.carry rs hclen hok hlog
    | n + 27 => omega

/-- The accepted cut region opens both asset snapshots of the new cut. -/
theorem brainCut_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem brainBook mem sponge r) (hreg : r.region = BitVec.ofNat 64 rCut)
    (hst : r.status = 0#64) : brainCutC H Q mem := by
  have hk := (brainBook_known hs mem r hder).2 hst
  rw [hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at hk
  exact hk

/-- The crank region retains the verifier call and uses its own carried terms. -/
theorem brainCrank_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem brainBook mem sponge r) (hreg : r.region = BitVec.ofNat 64 rCrank)
    (hst : r.status = 0#64) :
    brainCrankC H Q (BookSem brainBook mem sponge) mem (dgAt r.carry 0) := by
  have hk := (brainBook_known hs mem r hder).2 hst
  rw [hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at hk
  exact hk

/-- **Accepted entry run of `brainBook` satisfies `brainEntryC`.** -/
theorem brainBook_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem brainBook mem sponge r) (hreg : r.region = BitVec.ofNat 64 rEntry) (hst : r.status = 0#64) :
    brainEntryC H Q (BookSem brainBook mem sponge) mem r.arg0 r.arg1 r.carry r.ret := by
  have hk := (brainBook_known hs mem r hder).2 hst
  rw [hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at hk
  exact hk

end MoveBwp

#assert_std_axioms brainFund_bwp brainMail_bwp brainPass_bwp brainCollect_bwp brainLapse_bwp
  brainCut_bwp brainCrankPreM_bwp brainCrankChildM_bwp brainCrankNativeM_bwp brainCrankPayVecM_bwp
  brainCrank_bwp brainEntry_bwp brainBook_known brainCut_run brainCrank_run brainBook_run

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
