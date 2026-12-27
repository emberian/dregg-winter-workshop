-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Loops

/-! # The regions of the moves -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (mulW wp_mulW low high)

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Comp} {Q : Asked} {book : SemBook} {sponge : SpongeRel}

/-- Read a block at a fixed cell: its wires are there, and it is the cell's. -/
macro "cell" o:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, ⟨_, _, _, _⟩, $h⟩
  (try dsimp only)
  replace $h := $h rfl))
/-- Two blocks are one. -/
macro "same" h:ident : tactic => `(tactic| (
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, $h⟩
  (try dsimp only)
  replace $h := $h rfl))
macro "chained" t:term " with " o:ident h:ident : tactic => `(tactic| (
  refine (chainM_bwp $t _ (by dlt) (by dall)).step ?_
  intro $o _ _ _ ⟨_, ⟨_, _, _, _⟩, $h⟩
  (try dsimp only)
  replace $h := $h rfl
  simp only [List.map_cons, List.map_nil] at $h:ident))
macro "amount" h:ident : tactic => `(tactic| (
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, $h⟩
  (try dsimp only)
  replace $h := $h rfl))
macro "kept" h:ident : tactic => `(tactic| (
  refine (keepM_bwp _).step ?_
  intro _ _ _ _ ⟨_, $h⟩
  (try dsimp only)
  replace $h := $h rfl))

theorem zD_v {V : Nat → Word} {z : W .u64} (h : V z.id = 0#64) : (zD z).v V = Dg.zero := by simp only [DW.v, zD, h]; rfl

set_option maxHeartbeats 3000000 in
theorem fund_region (K : BookContracts book) (h : K 3 = fun mem _ _ _ _ => fundC mem) : RegionSatisfiesContract book sponge K fundSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  unfold fundProg
  mstep zero h0
  cell at_ hat
  cell o0 ho
  cell n0 hn
  amount l₁
  mstep t ht
  amount l₂
  same hs₀
  kept hk
  refine .pure fun _ _ _ => ?_
  unfold fundC oldD newD
  rw [← hat, ← ho, ← hn]
  rw [ht] at l₂
  refine ⟨l₁, l₂, ?_, hk⟩
  rw [hs₀]
  simp only [DW.v, ht]

set_option maxHeartbeats 6000000 in
theorem mail_region (hs : IsComp H Q sponge) (K : BookContracts book) (h13 : K 13 = wordC H Q) (h : K 2 = fun mem _ _ _ _ => mailC H Q mem) :
    RegionSatisfiesContract book sponge K mailSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  unfold mailProg mailSaltM
  dsimp only
  mstep zero h0
  mstep one h1
  cell at_ hat
  cell t0 ht0
  cell t1 ht1
  cell t2 ht2
  cell arg harg
  cell from_ hfrom
  cell more hmore
  cell words hwords
  amount l₀
  refine (pow2M_bwp (by widx) (by widx) h1).step ?_
  intro bcap _ _ _ ⟨_, _, hbcap⟩
  mstep nextSlot hnextSlot
  mstep u inBeacon
  same narrow
  mstep u least
  mstep u gain
  mstep u short
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  chained hs with l hl
  cell o1 ho1
  cell o5 ho5
  mstep u room
  mstep count hcount
  mstep fees hfees
  amount l₁
  amount l₂
  cell n1 hn1
  same s₁
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro inbox _ _ _ ⟨_, _, hin⟩
  replace hin := hin rfl
  cell n5 hn5
  same s₅
  cell me hme
  simp only [bind_assoc]
  bfrag tagM_bwp _ (by widx) (by widx) with tg htg
  chained hs with salt hsalt
  refine (hashD_bwp hs (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro b _ _ _ ⟨_, _, hb⟩
  replace hb := hb rfl
  chained hs with t ht
  cell tx htx
  same s₆
  kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_v h0
  rw [zz] at narrow hl hsalt hb ht
  unfold mailC oldD newD termD
  rw [← hat, ← ht0, ← ht1, ← ht2, ← harg, ← hfrom, ← hmore, ← hwords, ← ho1, ← ho5, ← hn1, ← hn5, ← hme, ← htx]
  dsimp only
  obtain ⟨ws, len, qw, ew, _⟩ := called h13 hk (by decide) (hcall rfl rfl)
  change ChainIn H Q (DW.v V (zD zero)) _ at qw
  change chainFrom H (DW.v V (zD zero)) _ = words.v V at ew
  rw [zz] at qw ew
  simp only [DW.v, Dg.zero, Dg.mk.injEq] at narrow
  rw [hfees] at l₂
  rw [hnextSlot, h1, hbcap] at inBeacon
  have el : l.v V = chain H [from_.v V, more.v V, words.v V] := hl.1
  refine ⟨l₀, inBeacon, ⟨narrow.1, narrow.2.1, narrow.2.2.1⟩, least, gain, ⟨ws, by rw [len]; exact short, qw, ew⟩, hl.2, room, l₁, l₂, ?_, ⟨by rw [← el]; exact hin.2, by rw [s₅, hin.1, el]⟩, ?_, hkeep⟩
  · rw [s₁]; simp only [DW.v, hcount, hfees, h1]
  · rw [s₆, ht.1, hb.1, hsalt.1, htg, el, h0]; rfl

set_option maxHeartbeats 6000000 in
theorem pass_region (hs : IsComp H Q sponge) (K : BookContracts book) (h : K 6 = fun mem _ _ _ _ => passC H Q mem) : RegionSatisfiesContract book sponge K passSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  unfold passProg
  dsimp only
  mstep zero h0
  mstep one h1
  cell at_ hat
  cell t1 ht1
  cell o0 ho0
  cell o2 ho2
  cell o6 ho6
  cell c0 hc0
  cell c1 hc1
  cell c2 hc2
  cell c3 hc3
  amount l₁
  mstep u gain
  chained hs with c hc
  same s₁
  mstep last hlast
  mstep u late
  mstep t ht
  amount l₂
  mstep e he
  amount l₃
  cell n0 hn0
  same s₂
  mstep woke hwoke
  refine (muxD_bwp (by widx) (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dlt)).step ?_
  intro w _ _ _ ⟨_, _, hw⟩
  cell n2 hn2
  same s₃
  cell n6 hn6
  same s₄
  kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_v h0
  rw [zz] at hc s₄ hw
  unfold passC cutCells oldD newD termD
  rw [← hat, ← ht1, ← ho0, ← ho2, ← ho6, ← hc0, ← hc1, ← hc2, ← hc3, ← hn0, ← hn2, ← hn6]
  dsimp only
  rw [hlast] at late
  rw [ht] at l₂
  rw [he, h1] at l₃
  rw [ite_mask hwoke] at hw
  refine ⟨l₁, gain.trans h0, hc.2, hc.1.symm.trans s₁, late, l₂, l₃, ?_, s₃.trans hw, s₄, hkeep⟩
  rw [s₂]; simp only [DW.v, ht, he, h1]

set_option maxHeartbeats 8000000 in
theorem cut_region (hs : IsComp H Q sponge) (K : BookContracts book) (h : K 4 = fun mem _ _ _ _ => cutC H Q mem) : RegionSatisfiesContract book sponge K cutSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  unfold cutProg
  dsimp only
  mstep zero h0
  mstep one h1
  cell at_ hat
  cell t0 ht0
  cell t1 ht1
  cell t2 ht2
  cell o0 ho0
  cell o1 ho1
  cell o2 ho2
  cell o5 ho5
  cell o6 ho6
  cell o9 ho9
  cell n0 hn0
  amount l₁
  refine (pow2M_bwp (by widx) (by widx) h1).step ?_
  intro bcap _ _ _ ⟨_, _, hbcap⟩
  mstep nextSlot hnextSlot
  mstep u inBeacon
  mstep u gain
  same s₆
  same s₉
  refine (SemBWP.of_semWP (wp_mulW (by widx) (by widx))).step ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, x₁, x₂⟩
  mstep u top
  mstep u below
  mstep r hr
  mstep u rest
  mstep same_ hsame
  mstep used hused
  mstep set hset
  mstep come hcome
  mstep due hdue
  mstep has hhas
  mstep none_ hnone
  mstep own hown
  mstep spent hspent
  mstep left hleft
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u g₁
  mstep some_ hsome
  mstep u g₂
  mstep u g₃
  mstep u g₄
  refine (SemBWP.of_semWP (wp_requireLeW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, g₅⟩
  mstep over hover
  mstep free hfree
  mstep places hplaces
  mstep woke hwoke
  mstep reward hreward
  chained hs with c hc
  cell n6 hn6
  same t₆
  same t₀
  cell n1 hn1
  same t₁
  cell n5 hn5
  same t₅
  kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_v h0
  rw [zz] at s₆ s₉ hc t₅
  have due_ := mask_and hdue hset hcome
  rw [ite_mask hsame, h0] at hused
  rw [ite_mask hhas, h0] at hown
  rw [ite_mask hover, h0, hfree] at hplaces
  rw [ite_mask due_, h0, h1] at hwoke
  rw [ite_mask hhas] at hreward
  rw [h0] at top gain
  unfold cutC oldD newD termD
  rw [← hat, ← ht0, ← ht1, ← ht2, ← ho0, ← ho1, ← ho2, ← ho5, ← ho6, ← ho9, ← hn0, ← hn1, ← hn5, ← hn6]
  dsimp only
  rw [hnextSlot, h1, hbcap] at inBeacon
  have no : (V n0.b.id).toNat * (V t0.d.id).toNat < 2 ^ 64 := by
    rw [x₂] at top
    have := congrArg BitVec.toNat top
    unfold high at this
    have b := Nat.mul_le_mul (Nat.le_of_lt_succ (V n0.b.id).isLt) (Nat.le_of_lt_succ (V t0.d.id).isLt)
    rw [BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl] at this
    simp only [Nat.reducePow] at this b ⊢
    omega
  have lowN : (V x.1.id).toNat = (V n0.b.id).toNat * (V t0.d.id).toNat := by rw [x₁]; unfold low; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt no
  have epoch : (V n0.b.id).toNat * (V t0.d.id).toNat ≤ (V at_.b.id).toNat ∧ (V at_.b.id).toNat - (V n0.b.id).toNat * (V t0.d.id).toNat < (V t0.d.id).toNat := by
    rw [lowN] at below
    refine ⟨below, ?_⟩
    rw [hr, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, lowN]; exact below), lowN] at rest
    exact rest
  have blocks : [DW.v V ⟨at_.b, woke, reward, left⟩, DW.v V ⟨places, t1.b, zero, zero⟩, o5.v V, Dg.zero] = [(⟨(at_.v V).b, if (o2.v V).a ≠ 0#64 ∧ (o2.v V).b.toNat ≤ (at_.v V).b.toNat then 1#64 else 0#64,
      if (o1.v V).a ≠ 0#64 then (o1.v V).b else (t1.v V).a, (o0.v V).a - if (o1.v V).a ≠ 0#64 then 0#64 else (t1.v V).a⟩ : Dg),
      ⟨if (t1.v V).b.toNat < (o1.v V).c.toNat then 0#64 else (t1.v V).b - (o1.v V).c, (t1.v V).b, 0#64, 0#64⟩, o5.v V, Dg.zero] := by
    simp only [DW.v, hwoke, hreward, hleft, hown, hplaces, h0]
    rfl
  rw [blocks] at hc
  refine ⟨l₁, inBeacon, gain, s₆, s₉, epoch, fun e => ?_, hc.2, t₆.trans hc.1, ?_, ?_, t₅, hkeep⟩
  · have g : (true && (V none_.id).getLsbD 0) = true := by rw [mask_on (mask_not hnone hhas)]; simp only [Bool.true_and, decide_eq_true_eq]; exact not_not_intro e
    have g₂ := g₂ g
    rw [mask_on hsome] at g₂
    have g₁ := g₁ g
    rw [mask_on due_] at g₁
    have g₃ := g₃ g; have g₄ := g₄ g; have g₅ := g₅ g
    rw [hown] at g₃
    rw [hspent, hused, hown] at g₄
    rw [hleft, hown] at g₅
    exact ⟨of_decide_eq_true g₁, of_decide_eq_true g₂, g₃, g₄, g₅⟩
  · rw [t₀]; simp only [DW.v, hleft, hown, hspent, hused]; rfl
  · rw [t₁]; simp only [DW.v, h0]

/-- `withoutM` says `Without`. -/
theorem withoutM_bwp {K : BookContracts book} (h14 : K 14 = withoutC H Q) {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {zero one : W .u64} {d : DW}
    (hz : zero.id < n) (ho : one.id < n) (hd : d.Lt n) (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk K mem) V g true n es (withoutM zero one d) (fun _ n' _ => n ≤ n' ∧ (true = true → Without H Q mem (d.v V))) := by
  unfold withoutM
  cell arg harg
  mstep u lt
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  cell o1 ho1
  cell n1 hn1
  mstep count hcount
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, s₁⟩
  refine ⟨by omega, fun _ => ?_⟩
  obtain ⟨xs, len, q₁, e₁, q₂, e₂, at_⟩ := called h14 hk (by decide) (hcall rfl rfl)
  have zz := zD_v h0
  change ChainIn H Q ((zD zero).v V) _ at q₁
  change chainFrom H ((zD zero).v V) _ = _ at e₁
  change ChainIn H Q ((zD zero).v V) (xs.eraseIdx (V arg.c.id).toNat) at q₂
  change chainFrom H ((zD zero).v V) (xs.eraseIdx (V arg.c.id).toNat) = _ at e₂
  change (V arg.c.id).toNat < (V arg.b.id).toNat → xs[(V arg.c.id).toNat]? = some (d.v V) at at_
  rw [zz] at q₁ e₁ q₂ e₂
  unfold Without
  rw [← harg]
  refine ⟨⟨xs, q₁, e₁, q₂, e₂, at_ lt⟩, ?_⟩
  unfold oldD newD
  rw [← ho1, ← hn1, s₁ rfl]
  simp only [DW.v, hcount, h1]

set_option maxHeartbeats 3000000 in
theorem lapse_region (hs : IsComp H Q sponge) (K : BookContracts book) (h14 : K 14 = withoutC H Q) (h : K 8 = fun mem _ _ _ _ => lapseC H Q mem) :
    RegionSatisfiesContract book sponge K lapseSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  unfold lapseProg
  dsimp only
  mstep zero h0
  mstep one h1
  cell at_ hat
  cell x0 hx0
  cell to hto
  cell hi hhi
  cell more hmore
  chained hs with d hd
  refine (withoutM_bwp h14 (by widx) (by widx) (by dlt) h0 h1).step ?_
  intro _ _ _ _ ⟨_, hw⟩
  replace hw := hw rfl
  mstep u gain
  mstep u late
  cell o0 ho0
  mstep t ht
  amount l₁
  cell n0 hn0
  same s₀
  kept hkeep
  refine .pure fun _ _ _ => ?_
  rw [zD_v h0] at hd
  unfold lapseC dueCells oldD newD
  rw [← hat, ← hx0, ← hto, ← hhi, ← hmore, ← ho0, ← hn0]
  dsimp only
  rw [ht] at l₁
  have e : d.v V = chain H [x0.v V, to.v V, hi.v V, more.v V] := hd.1
  refine ⟨hd.2, by rw [← e]; exact hw, gain.trans h0, late, l₁, ?_, hkeep⟩
  rw [s₀]; simp only [DW.v, ht]

set_option maxHeartbeats 6000000 in
theorem collect_region (hs : IsComp H Q sponge) (K : BookContracts book) (h14 : K 14 = withoutC H Q) (h : K 7 = fun mem _ _ _ _ => collectC H Q mem) :
    RegionSatisfiesContract book sponge K collectSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  unfold collectProg mailSaltM
  dsimp only
  mstep zero h0
  mstep one h1
  cell at_ hat
  cell x0 hx0
  cell to hto
  cell hi hhi
  cell more hmore
  chained hs with d hd
  refine (withoutM_bwp h14 (by widx) (by widx) (by dlt) h0 h1).step ?_
  intro _ _ _ _ ⟨_, hw⟩
  replace hw := hw rfl
  mstep gain hgain
  mstep u gained
  same narrow
  mstep two h2
  mstep u kind
  mstep above habove
  mstep letter hletter
  cell me hme
  chained hs with l hl
  cell arg harg
  simp only [bind_assoc]
  bfrag tagM_bwp _ (by widx) (by widx) with tg htg
  chained hs with theirs htheirs
  cell any hany
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro salt _ _ _ ⟨_, _, hsalt⟩
  mstep eight h8
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro x₀ _ _ _ ⟨_, _, hx₀⟩
  replace hx₀ := hx₀ rfl
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro x₁ _ _ _ ⟨_, _, hx₁⟩
  replace hx₁ := hx₁ rfl
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro x₂ _ _ _ ⟨_, _, hx₂⟩
  replace hx₂ := hx₂ rfl
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro owes _ _ _ ⟨_, _, howes⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro b _ _ _ ⟨_, _, hb⟩
  replace hb := hb rfl
  chained hs with alone halone
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro both _ _ _ ⟨_, _, hboth⟩
  replace hboth := hboth rfl
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro t _ _ _ ⟨_, _, ht⟩
  cell tx htx
  same s₁
  kept hkeep
  refine .pure fun _ _ _ => ?_
  have zz := zD_v h0
  rw [zz] at hd narrow hl htheirs hx₀ hx₁ howes halone
  rw [h1] at habove
  rw [h2] at hletter kind
  rw [ite_mask habove] at howes ht
  rw [ite_mask hletter] at hsalt
  unfold collectC dueCells
  rw [← hat, ← hx0, ← hto, ← hhi, ← hmore, ← hme, ← harg, ← htx]
  dsimp only
  have e : d.v V = chain H [x0.v V, to.v V, hi.v V, more.v V] := hd.1
  have ea : alone.v V = chain H [H (salt.v V) (owes.v V), me.v V] := by rw [halone.1, hb.1]; rfl
  have eb : both.v V = chain H [H (salt.v V) (owes.v V), me.v V, to.v V] := by rw [hboth.1, ea]; rfl
  have ex : x₂.v V = exitD H (to.v V) (x0.v V).b := by
    rw [hx₂.1, hx₁.1, hx₀.1]; unfold exitD
    simp only [DW.v, h0, h8]
  refine ⟨hd.2, by rw [← e]; exact hw, by rw [show (at_.v V).d = V at_.d.id from rfl, gained, hgain, h0]; rfl, narrow, kind, fun k => ?_, fun k => ?_, fun k => ?_, hkeep⟩
  · have n1 : ¬ V x0.a.id = 1#64 := fun h => by rw [show V x0.a.id = 0#64 from k] at h; exact absurd h (by decide)
    rw [ite_eq_right n1] at ht howes
    exact ⟨salt.v V, by rw [s₁, ht, eb, howes]⟩
  · rw [ite_eq_left (show V x0.a.id = 1#64 from k)] at ht howes
    exact ⟨salt.v V, by rw [s₁, ht, ea, howes, ex]⟩
  · have n1 : ¬ V x0.a.id = 1#64 := fun h => by rw [show V x0.a.id = 2#64 from k] at h; exact absurd h (by decide)
    rw [ite_eq_right n1] at ht howes
    rw [ite_eq_left (show V x0.a.id = 2#64 from k)] at hsalt
    rw [s₁, ht, eb, howes, hsalt, htheirs.1, htg]
    have el : l.v V = chain H [me.v V, ⟨0#64, 0#64, 0#64, V x0.b.id⟩, more.v V] := by
      rw [hl.1]; simp only [DW.v, h0]; rfl
    rw [el, h0]
    rfl

#assert_std_axioms fund_region mail_region pass_region cut_region withoutM_bwp lapse_region collect_region

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
