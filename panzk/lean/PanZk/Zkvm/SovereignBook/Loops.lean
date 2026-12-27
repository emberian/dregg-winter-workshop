-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Lists

/-! # The regions of an episode: the letters, the rules, the acts -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Comp} {Q : Asked} {book : SemBook} {sponge : SpongeRel}

theorem maskOf_and (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> decide

/-- A mask is on when what it stands for holds. -/
theorem mask_on {x : Word} {p : Prop} [Decidable p] (h : x = maskOf (decide p)) : x.getLsbD 0 = decide p := by rw [h, maskOf_getLsbD_zero]

theorem ite_mask {α : Type} {x : Word} {p : Prop} [Decidable p] (h : x = maskOf (decide p)) (a b : α) : (if x.getLsbD 0 = true then a else b) = if p then a else b := by
  rw [mask_on h]; simp only [decide_eq_true_eq]

theorem mask_and {x y z : Word} {p q : Prop} [Decidable p] [Decidable q] (h : z = x &&& y) (hx : x = maskOf (decide p)) (hy : y = maskOf (decide q)) : z = maskOf (decide (p ∧ q)) := by
  rw [h, hx, hy, maskOf_and, Bool.decide_and]
theorem mask_or {x y z : Word} {p q : Prop} [Decidable p] [Decidable q] (h : z = x ||| y) (hx : x = maskOf (decide p)) (hy : y = maskOf (decide q)) : z = maskOf (decide (p ∨ q)) := by
  rw [h, hx, hy, maskOf_or_maskOf, Bool.decide_or]
theorem mask_not {x z : Word} {p : Prop} [Decidable p] (h : z = ~~~x) (hx : x = maskOf (decide p)) : z = maskOf (decide (¬ p)) := by
  rw [h, hx, maskOf_not_eq, decide_not]

theorem flag_ne {b : Bool} : flag b ≠ 0#64 ↔ b = true := by cases b <;> decide

set_option maxHeartbeats 12000000 in
theorem acts_region (hs : IsComp H Q sponge) (K : BookContracts book) (h13 : K 13 = wordC H Q) (h12 : K 12 = actsC H Q) : RegionSatisfiesContract book sponge K actsSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h12]
  have cgp := hvc 0 (by decide)
  have clp := hvc 1 (by decide)
  have cl := hvc 2 (by decide)
  have c_s := carried4 hvc 3 (by decide)
  have c_d := carried4 hvc 7 (by decide)
  have c_w := carried4 hvc 11 (by decide)
  have c_x := carried4 hvc 15 (by decide)
  have c_a := carried4 hvc 19 (by decide)
  have c_g := carried4 hvc 23 (by decide)
  clear hvc hcs
  unfold actsProg
  dsimp only
  mstep p hp
  mstep n hn
  mstep gp hgp
  mstep lp hlp
  mstep isL hisL
  mstep zero h0
  mstep one h1
  mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_
  intro a _ _ _ ⟨_, ba, _⟩
  have ⟨_, _, _, _⟩ := ba
  refine (atM_bwp (by widx) _).step ?_
  intro k _ _ _ ⟨_, bk, _⟩
  refine (atM_bwp (by widx) _).step ?_
  intro h _ _ _ ⟨_, bh, _⟩
  have ⟨_, _, _, _⟩ := bh
  refine (atM_bwp (by widx) _).step ?_
  intro q _ _ _ ⟨_, bq, _⟩
  bfrag chainM_bwp hs _ (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dall) with y hy
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc hacc
  bfrag readD_bwp (by widx) with from_ hfrom
  refine (atM_bwp (by widx) _).step ?_
  intro fromHi _ _ _ ⟨_, bf, hfromHi⟩
  have ⟨_, _, _, _⟩ := bf
  bfrag atM_bwp (by widx) _ with words hwords
  refine (atM_bwp (by widx) _).step ?_
  intro at_ _ _ _ ⟨_, bat, _⟩
  have ⟨_, _, _, _⟩ := bat
  mstep isLetter hisLetter
  mstep byWord hbyWord
  mstep look hlook
  mstep kw hkw
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro got _ _ _ ⟨_, _, hgot, _⟩
  mstep v₁ hv₁
  mstep v hv
  mstep named hnamed
  mstep some_ hsome
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with to hto
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro toHi _ _ _ ⟨_, _, htoHi⟩
  refine (cellM_bwp _).step ?_
  intro t0 _ _ _ ⟨_, bt0, ht0⟩
  have ⟨_, _, _, _⟩ := bt0
  refine (cellM_bwp _).step ?_
  intro t1 _ _ _ ⟨_, bt1, ht1⟩
  have ⟨_, _, _, _⟩ := bt1
  refine (cellM_bwp _).step ?_
  intro t2 _ _ _ ⟨_, bt2, ht2⟩
  have ⟨_, _, _, _⟩ := bt2
  refine (cellM_bwp _).step ?_
  intro c0 _ _ _ ⟨_, bc0, hc0⟩
  have ⟨_, _, _, _⟩ := bc0
  mstep three h3
  mstep costs hcosts
  mstep any hany
  mstep there hthere
  mstep sum hsum
  mstep within hwithin
  mstep rest hrest
  mstep above habove
  mstep room hroom
  mstep p₁ hp₁
  mstep p₂ hp₂
  mstep p₃ hp₃
  mstep p₄ hp₄
  mstep p₅ hp₅
  mstep pays hpays
  mstep four h4
  mstep five h5
  mstep wakes hwakes
  mstep turns hturns
  mstep done₁ hdone₁
  mstep done hdone
  mstep two h2
  mstep isLetter' hisLetter'
  mstep isCall hisCall
  refine (cellM_bwp _).step ?_
  intro o0 _ _ _ ⟨_, bo0, ho0⟩
  have ⟨_, _, _, _⟩ := bo0
  bfrag muxD_bwp (by widx) (by dlt) (by exact ⟨by widx, by widx, by widx, by widx⟩) with ask hask
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with rest_ hrest_
  mstep lapses hlapses
  bfrag chainM_bwp hs _ (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dall) with due hdue
  bfrag hashD_bwp hs (by dlt) (by dlt) with d₁ hd₁
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with d' hd'
  mstep less hless
  mstep sa hsa
  mstep sb hsb
  mstep sc hsc
  mstep up hup
  mstep sd hsd
  mstep far hfar
  mstep near hnear
  mstep after hafter
  mstep when_ hwhen
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with w' hw'
  mstep from' hfrom'
  bfrag hashD_bwp hs (by dlt) (by dlt) with x₁ hx₁
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with x' hx'
  mstep self hself
  mstep p' hp'
  mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hend⟩
  bfrag atM_bwp (by widx) _ with g1 hg1
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, he1⟩
  bfrag atM_bwp (by widx) _ with g2 hg2
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, he2⟩
  bfrag atM_bwp (by widx) _ with g3 hg3
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, he3⟩
  bfrag atM_bwp (by widx) _ with g4 hg4
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, he4⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold actsC
  rw [← cgp, ← clp, ← cl, ← c_s, ← c_d, ← c_w, ← c_x, ← c_a, ← c_g]
  intro b hb
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    refine ⟨[], by rw [← hn, z]; rfl, trivial, hend t, ?_⟩
    rw [hgp] at hg1 hg2 hg3 hg4
    exact St.ext ((he1 t).trans (hg1 t)) ((he2 t).trans (hg2 t)) ((he3 t).trans (hg3 t)) ((he4 t).trans (hg4 t))
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ey, qy⟩ := hy t
    obtain ⟨ea, qa⟩ := hacc t
    obtain ⟨edue, qdue⟩ := hdue t
    obtain ⟨ed₁, qd₁⟩ := hd₁ t
    obtain ⟨ex₁, qx₁⟩ := hx₁ t
    have ef := hfrom t
    have eh := hfromHi t
    have ew := hwords t
    rw [hlp] at ef eh ew
    have zz : DW.v V (zD zero) = Dg.zero := by simp only [DW.v, zD, h0]; rfl
    rw [zz] at ey qy edue qdue
    -- The deed and what is around it.
    obtain ⟨Y, hY⟩ : ∃ Y : Deed, Y = ⟨a.v V, k.v V, h.v V, q.v V, V v.id⟩ := ⟨_, rfl⟩
    have ist : (V isLetter.id) = maskOf (decide (b = true)) := by
      rw [hisLetter, hisL, hb]; congr 1; exact decide_eq_decide.2 flag_ne
    have hA : aroundM mem = ⟨t0.v V, t1.v V, t2.v V, o0.v V, c0.v V⟩ := by rw [ht0 t, ht1 t, ht2 t, ho0 t, hc0 t]; rfl
    have st0 : (⟨(dwAt 5).v V, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ : St) = ⟨⟨V 5, V 6, V 7, V 8⟩, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ := rfl
    have to_ : to.v V = toW (from_.v V) Y := by rw [hto, ite_mask hnamed, hY]; rfl
    have toHi_ : toHi.v V = toHiW (fromHi.v V) Y := by
      rw [htoHi, ite_mask hnamed, hY]; unfold toHiW low3
      simp only [DW.v, h0]
      rfl
    have pay_ : V pays.id = maskOf (decide (PaysW (aroundM mem) b ⟨(dwAt 5).v V, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ Y)) := by
      have c1 := mask_or hsome hnamed ist
      rw [h3] at hcosts
      have c2 := mask_and hp₁ c1 hcosts
      have c3 := mask_and hp₂ hany hthere
      have c4 := mask_and hp₃ hwithin habove
      have c5 := mask_and hp₄ c2 c3
      have c6 := mask_and hp₅ c4 hroom
      have c7 := mask_and hpays c5 c6
      rw [c7]
      congr 1
      refine decide_eq_decide.2 ?_
      rw [hsum, hrest, hA, hY]
      exact Iff.rfl
    rw [h4] at hwakes
    rw [h5] at hturns
    rw [h2] at hisLetter'
    rw [h3] at hisCall
    have done_ := mask_or hdone (mask_or hdone₁ pay_ hwakes) hturns
    have rest' : rest_.v V = if Y.a.a = 2#64 then Y.q else if Y.a.a = 3#64 then ⟨(aroundM mem).o0.d, (dwAt 5).v V |>.d, 1#64, 0#64⟩ else Dg.zero := by
      rw [hrest_, ite_mask hisLetter', hask, ite_mask hisCall, zz, hA, hY]
      simp only [DW.v, h0, h1]
      rfl
    have due_ : due.v V = chain H (dueW (aroundM mem) (from_.v V) (fromHi.v V) ⟨(dwAt 5).v V, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ Y) ∧
        ChainIn H Q Dg.zero (dueW (aroundM mem) (from_.v V) (fromHi.v V) ⟨(dwAt 5).v V, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ Y) := by
      have l : dueW (aroundM mem) (from_.v V) (fromHi.v V) ⟨(dwAt 5).v V, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ Y =
          [DW.v V ⟨a.a, v, lapses, zero⟩, to.v V, toHi.v V, rest_.v V] := by
        unfold dueW
        rw [to_, toHi_, rest', hA, hY]
        simp only [DW.v, hlapses, h0]
      rw [l]
      exact ⟨edue, qdue⟩
    have next_ : DW.v V ⟨h.a, h.b, h.c, from'⟩ = nextW (aroundM mem) Y := by
      unfold nextW; rw [hA, hY]; simp only [DW.v, hfrom']
    have amount : Amounts H Q b (words.v V) Y := by
      unfold Amounts
      rw [ite_mask hbyWord] at hv
      rw [hY]
      by_cases w : V a.c.id = 0#64
      · rw [ite_eq_left (show (a.v V).c = 0#64 from w)]
        rw [ite_eq_right (not_not_intro w)] at hv
        exact hv
      · rw [ite_eq_right (show (a.v V).c ≠ 0#64 from w)]
        rw [ite_eq_left w] at hv
        have lk := mask_and hlook hbyWord ist
        rw [ite_mask lk] at hv₁
        cases b with
        | false =>
          rw [ite_eq_right (fun h => by cases h.2)] at hv₁
          exact (hv.trans hv₁).trans h0
        | true =>
          rw [ite_eq_left ⟨w, rfl⟩] at hv₁
          have g : ((true && (V more.id).getLsbD 0) && (V look.id).getLsbD 0) = true := by rw [t, mask_on lk]; simp [w]
          obtain ⟨ws, len, qw, wd, rv⟩ := called h13 hkw (by decide) (hgot g rfl)
          change ChainIn H Q (DW.v V (zD zero)) _ at qw
          change chainFrom H (DW.v V (zD zero)) _ = words.v V at wd
          change V got.id = if (V a.d.id).toNat < _ then ws[(V a.d.id).toNat]?.getD 0#64 else V zero.id at rv
          rw [zz] at qw wd
          refine ⟨ws, qw, wd, ?_⟩
          show V v.id = ws[(V a.d.id).toNat]?.getD 0#64
          rw [hv, hv₁, rv, h0]
          split
          · rfl
          · rename_i nl
            rw [List.getElem?_eq_none (by rw [len]; omega)]; rfl
    obtain ⟨ys, len, qs, es, deeds⟩ := called h12 hself (by decide) (hcall t rfl) b (hisL.trans hb)
    change ChainIn H Q (acc.v V) _ at qs
    change chainFrom H (acc.v V) _ = (dwAt 25).v V at es
    change Deeds H Q (aroundM mem) b (recAt mem (V lp.id)) (recK mem (V lp.id) 2) (Amounts H Q b (recK mem (V lp.id) 4)) ys ⟨⟨V sa.id, V sb.id, V sc.id, V sd.id⟩, d'.v V, w'.v V, x'.v V⟩ (stAt mem (V gp.id)) at deeds
    have after_ : (⟨⟨V sa.id, V sb.id, V sc.id, V sd.id⟩, d'.v V, w'.v V, x'.v V⟩ : St) =
        actW H (aroundM mem) b (from_.v V) (fromHi.v V) ⟨(dwAt 5).v V, (dwAt 9).v V, (dwAt 13).v V, (dwAt 17).v V⟩ Y := by
      unfold actW
      refine St.ext (Dg.ext ?_ ?_ ?_ ?_) ?_ ?_ ?_
      · show V sa.id = _
        rw [hsa, ite_mask pay_, hsum, hY]; rfl
      · show V sb.id = _
        rw [hsb, ite_mask pay_, hrest, hY]; rfl
      · show V sc.id = _
        rw [hsc, ite_mask pay_, hless, h1]; rfl
      · show V sd.id = _
        rw [hsd, hup, ite_mask done_, h1, h0, hY]; rfl
      · show d'.v V = _
        rw [hd', ite_mask pay_, ed₁, due_.1]
      · show w'.v V = _
        rw [hw', ite_mask hwakes, hA, hY]
        simp only [DW.v, h0, h1, hwhen, hafter, ite_mask hnear, hfar]
        rfl
      · show x'.v V = _
        rw [hx', ite_mask hturns, ex₁, next_, hY]; rfl
    rw [after_] at deeds
    obtain ⟨i, hi, hi'⟩ := pred z
    rw [show V n'.id = V n.id - 1#64 by rw [hn', h1], hi'] at len
    rw [hlp, hgp] at deeds
    have eY : chain H Y.blocks = y.v V := by rw [ey, hY]; rfl
    rw [ea, ← eY] at qs es
    rw [← eY] at qa
    refine ⟨Y :: ys, by rw [← hn, hi, List.length_cons, len], ⟨qa, qs⟩, es, ?_, ?_, ?_, ?_⟩
    · rw [hY]; exact qy
    · rw [← ew]; exact amount
    · rw [← ef, ← eh]
      refine ⟨due_.2, by rw [← due_.1]; exact qd₁, ?_⟩
      rw [next_] at qx₁
      rw [hY] at qx₁ ⊢
      exact qx₁
    · rw [ef, eh] at deeds
      exact deeds

set_option maxHeartbeats 6000000 in
theorem rules_region (hs : IsComp H Q sponge) (K : BookContracts book) (h12 : K 12 = actsC H Q) (h11 : K 11 = rulesC H Q) : RegionSatisfiesContract book sponge K rulesSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h11]
  have csp := hvc 0 (by decide)
  have cgp := hvc 1 (by decide)
  have clp := hvc 2 (by decide)
  have cl := hvc 3 (by decide)
  have ctag := hvc 4 (by decide)
  have cluck := hvc 5 (by decide)
  have cfound := hvc 6 (by decide)
  have c_r := carried4 hvc 7 (by decide)
  have c_o := carried4 hvc 11 (by decide)
  have c_n := carried4 hvc 15 (by decide)
  clear hvc hcs
  unfold rulesProg
  dsimp only
  mstep p hp
  mstep n hn
  mstep sp hsp
  mstep gp hgp
  mstep lp hlp
  mstep isL hisL
  mstep tag htag
  mstep luck hluck
  mstep found hfound
  mstep zero h0
  mstep one h1
  mstep more hm
  bone (wp_isZeroW (by widx)) with not_ hnot
  bfrag atM_bwp (by widx) _ with s h_s
  bfrag atM_bwp (by widx) _ with d h_d
  bfrag atM_bwp (by widx) _ with w h_w
  bfrag atM_bwp (by widx) _ with x h_x
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_
  intro h _ _ _ ⟨_, bh, _⟩
  have ⟨_, _, _, _⟩ := bh
  refine (atM_bwp (by widx) _).step ?_
  intro does _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_
  intro q _ _ _ ⟨_, bq, _⟩
  have ⟨_, _, _, _⟩ := bq
  bfrag chainM_bwp hs _ (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dall) with r hr
  bfrag hashD_bwp hs (by dlt) (by dlt) with rules hrules
  bfrag hashD_bwp hs (by dlt) (by dlt) with was hwas
  mstep kind hkind
  mstep same hsame
  mstep often hoften
  mstep lucky hlucky
  mstep f₁ hf₁
  mstep f₂ hf₂
  mstep f₃ hf₃
  mstep fires hfires
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hacts, _⟩
  mstep up hup
  mstep c hc
  bfrag hashD_bwp hs (by dlt) (by dlt) with is his
  mstep found' hfound'
  mstep self hself
  mstep p' hp'
  mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with o3 ho3
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, he₁⟩
  bfrag readD_bwp (by widx) with m hm₀
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, he₂⟩
  bfrag readD_bwp (by widx) with m' hm'
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, he₃⟩
  mstep idle hidle
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag atM_bwp (by widx) _ with g1 hg1
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hs1⟩
  bfrag atM_bwp (by widx) _ with g2 hg2
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hs2⟩
  bfrag atM_bwp (by widx) _ with g3 hg3
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hs3⟩
  bfrag atM_bwp (by widx) _ with g4 hg4
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hs4⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold rulesC
  rw [← csp, ← cgp, ← clp, ← cl, ← ctag, ← cluck, ← cfound, ← c_r, ← c_o, ← c_n]
  rw [hsp] at h_s h_d h_w h_x hm₀
  rw [hgp] at hm' hg1 hg2 hg3 hg4
  intro b hb
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    refine ⟨[], by rw [← hn, z]; rfl, (fun _ h => absurd h List.not_mem_nil), trivial, (he₁ t).trans (ho3 t), trivial, (he₂ t).trans (hm₀ t), (he₃ t).trans (hm' t), fun f => ?_⟩
    have t' : (true && (V idle.id).getLsbD 0) = true := by
      rw [hidle, BitVec.getLsbD_and, off, hnot, hfound, maskOf_getLsbD_zero, z, f]; rfl
    exact St.ext (h_s.symm.trans ((hs1 t').trans (hg1 t'))) (h_d.symm.trans ((hs2 t').trans (hg2 t'))) (h_w.symm.trans ((hs3 t').trans (hg3 t'))) (h_x.symm.trans ((hs4 t').trans (hg4 t')))
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨er, qr⟩ := hr t
    obtain ⟨eR, qR⟩ := hrules t
    obtain ⟨eO, qO⟩ := hwas t
    obtain ⟨eN, qN⟩ := his t
    have zz : DW.v V (zD zero) = Dg.zero := by simp only [DW.v, zD, h0]; rfl
    rw [zz] at er qr
    obtain ⟨R, hR⟩ : ∃ R : RuleW, R = ⟨h.v V, does.v V, V q.a.id⟩ := ⟨_, rfl⟩
    have fires_ : V fires.id = maskOf (decide (FiresW ⟨b, V 6, V 7⟩ (V 8) R)) := by
      have c1 := mask_and hf₁ hkind hsame
      have c2 := mask_and hf₂ hoften hlucky
      have c3 := mask_and hf₃ c1 c2
      have c4 := mask_and hfires c3 hnot
      rw [c4]
      congr 1
      refine decide_eq_decide.2 ?_
      rw [hisL, hb, htag, hluck, hfound, hR]
      exact Iff.rfl
    obtain ⟨rs, len, ir, q₁, e₁, q₂, e₂, run⟩ := called h11 hself (by decide) (hcall t rfl) b (hisL.trans hb)
    change ChainIn H Q (rules.v V) _ at q₁
    change chainFrom H (rules.v V) _ = _ at e₁
    change ChainIn H Q (was.v V) _ at q₂
    change chainFrom H (was.v V) _ = recAt mem (V sp.id) at e₂
    change RulesRun H Q (aroundM mem) ⟨b, V tag.id, V luck.id⟩ (recAt mem (V lp.id)) (recK mem (V lp.id) 2) (Amounts H Q b (recK mem (V lp.id) 4)) (stAt mem (V sp.id)) (stAt mem (V gp.id))
      (recAt mem (V gp.id)) rs (V found'.id) (is.v V) at run
    rw [htag, hluck, hlp, hsp, hgp] at run
    rw [hsp] at e₂
    obtain ⟨i, hi, hi'⟩ := pred z
    rw [show V n'.id = V n.id - 1#64 by rw [hn', h1], hi'] at len
    have eR' : chain H [R.head, R.does] = r.v V := by rw [er, hR]; rfl
    have count : DW.v V ⟨q.a, zero, zero, zero⟩ = wordB R.count := by rw [hR]; simp only [DW.v, h0]; rfl
    have next : DW.v V ⟨c, zero, zero, zero⟩ = wordB (R.count + if FiresW ⟨b, V 6, V 7⟩ (V 8) R then 1#64 else 0#64) := by
      simp only [DW.v, h0, hc, hup, ite_mask fires_, h1]; rw [hR]; rfl
    rw [eR, ← eR'] at q₁ e₁
    rw [← eR'] at qR
    rw [count] at eO qO
    rw [eO] at q₂ e₂
    rw [next] at eN qN
    rw [eN, hfound', ite_mask fires_, h1, hfound] at run
    refine ⟨R :: rs, by rw [← hn, hi, List.length_cons, len], ?_, ⟨qR, q₁⟩, e₁, ⟨qO, q₂⟩, e₂, ?_, qN, run⟩
    · intro y m
      rcases List.mem_cons.1 m with rfl | m
      · rw [hR]; exact qr
      · exact ir y m
    · intro f
      have g : ((true && (V more.id).getLsbD 0) && (V fires.id).getLsbD 0) = true := by rw [t, mask_on fires_]; simp [f]
      obtain ⟨ys, _, qs, es, deeds⟩ := called h12 hk (by decide) (hacts g rfl) b (hisL.trans hb)
      change ChainIn H Q (DW.v V (zD zero)) _ at qs
      change chainFrom H (DW.v V (zD zero)) _ = does.v V at es
      change Deeds H Q (aroundM mem) b (recAt mem (V lp.id)) (recK mem (V lp.id) 2) (Amounts H Q b (recK mem (V lp.id) 4)) ys ⟨s.v V, d.v V, w.v V, x.v V⟩ (stAt mem (V gp.id)) at deeds
      rw [zz] at qs es
      rw [hlp, hgp, h_s, h_d, h_w, h_x] at deeds
      exact ⟨ys, qs, by rw [hR]; exact es, deeds⟩

set_option maxHeartbeats 6000000 in
theorem letters_region (hs : IsComp H Q sponge) (K : BookContracts book) (h13 : K 13 = wordC H Q) (h11 : K 11 = rulesC H Q) (h10 : K 10 = lettersC H Q) :
    RegionSatisfiesContract book sponge K lettersSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h10]
  have csp := hvc 0 (by decide)
  have ci := hvc 1 (by decide)
  have c_a := carried4 hvc 2 (by decide)
  have c_s := carried4 hvc 6 (by decide)
  have c_t := carried4 hvc 10 (by decide)
  clear hvc hcs
  unfold lettersProg
  dsimp only
  mstep p hp
  mstep n hn
  mstep sp hsp
  mstep i hi₀
  mstep zero h0
  mstep one h1
  mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag readD_bwp (by widx) with from_ hfrom
  bfrag atM_bwp (by widx) _ with hi hhi
  bfrag atM_bwp (by widx) _ with words hwords
  refine (atM_bwp (by widx) _).step ?_
  intro w _ _ _ ⟨_, bw, _⟩
  have ⟨_, _, _, _⟩ := bw
  bfrag chainM_bwp hs _ (by exact ⟨by widx, by widx, by widx, by widx⟩) (by dall) with l hl₀
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc hacc
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro tag _ _ _ ⟨_, _, htag, _⟩
  bfrag tagM_bwp _ (by widx) (by widx) with tl htl
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro lk _ _ _ ⟨_, blk, hlk⟩
  have ⟨_, _, _, _⟩ := blk
  mstep low hlow
  mstep luck hluck
  mstep gp hgp
  mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hrules, _⟩
  mstep self hself
  mstep p' hp'
  mstep n' hn'
  mstep i' hi'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with c2 hc2
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hend⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, hret⟩
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold lettersC
  rw [← csp, ← ci, ← c_a, ← c_s, ← c_t]
  intro rt
  rw [ite_mask hm] at hret
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    rw [ite_eq_right (not_not_intro z), hsp] at hret
    rw [hret]
    exact ⟨[], by rw [← hn, z]; rfl, trivial, (hend t).trans (hc2 t), rfl, rfl⟩
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    rw [ite_eq_left z] at hret
    obtain ⟨el, ql⟩ := hl₀ t
    obtain ⟨ea, qa⟩ := hacc t
    obtain ⟨elk, _⟩ := hlk t
    have zz : DW.v V (zD zero) = Dg.zero := by simp only [DW.v, zD, h0]; rfl
    rw [zz] at el ql
    obtain ⟨xs, len, qs, es, run⟩ := called h10 hself (by decide) (hcall t rfl) rt
    change ChainIn H Q (acc.v V) _ at qs
    change chainFrom H (acc.v V) _ = _ at es
    change Letters H Q (aroundM mem) (oldD mem 3) ((dwAt 8).v V) (recAt mem (V r.id)) (stAt mem (V r.id)) xs (V i'.id) (recAt mem (V gp.id)) (stAt mem (V gp.id)) at run
    obtain ⟨j, hj, hj'⟩ := pred z
    rw [show V n'.id = V n.id - 1#64 by rw [hn', h1], hj'] at len
    obtain ⟨ws, lw, qw, ew, rw_⟩ := called h13 hk (by decide) (htag t rfl)
    change ChainIn H Q (DW.v V (zD zero)) _ at qw
    change chainFrom H (DW.v V (zD zero)) _ = words.v V at ew
    change V tag.id = if (V zero.id).toNat < _ then ws[(V zero.id).toNat]?.getD 0#64 else V zero.id at rw_
    rw [zz] at qw ew
    obtain ⟨rs, _, ir, q₁, e₁, q₂, e₂, rr⟩ := called h11 hkr (by decide) (hrules t rfl) true h1
    change ChainIn H Q ((dwAt 12).v V) _ at q₁
    change chainFrom H ((dwAt 12).v V) _ = _ at e₁
    change ChainIn H Q (DW.v V (zD zero)) _ at q₂
    change chainFrom H (DW.v V (zD zero)) _ = recAt mem (V sp.id) at e₂
    change RulesRun H Q (aroundM mem) ⟨true, V tag.id, V luck.id⟩ (recAt mem (V p.id)) (recK mem (V p.id) 2) (Amounts H Q true (recK mem (V p.id) 4)) (stAt mem (V sp.id)) (stAt mem (V gp.id))
      (recAt mem (V gp.id)) rs (V zero.id) (DW.v V (zD zero)) at rr
    rw [zz, h0] at rr
    rw [zz] at q₂ e₂
    rw [rt] at q₁ e₁
    have luck_ : V luck.id = luckW H ((dwAt 8).v V) (V 3) := by
      rw [hluck, hlow]
      unfold luckW
      rw [show V lk.a.id = (lk.v V).a from rfl, elk, htl, h0, hi₀]
      rfl
    rw [luck_, hsp] at rr
    rw [hsp] at e₂
    obtain ⟨X, hX⟩ : ∃ X : LetterW, X = ⟨from_.v V, hi.v V, words.v V⟩ := ⟨_, rfl⟩
    have eX : chain H X.blocks = l.v V := by rw [el, hX]; rfl
    rw [ea, ← eX] at qs es
    rw [← eX] at qa
    refine ⟨X :: xs, by rw [← hn, hj, List.length_cons, len], ⟨qa, qs⟩, es, ?_, V tag.id, recAt mem (V gp.id), stAt mem (V gp.id), ⟨ws, qw, by rw [hX]; exact ew, ?_⟩, ⟨rs, ir, q₁, e₁, q₂, e₂, ?_⟩, ?_⟩
    · rw [hX]; exact ql
    · rw [rw_, h0]
      split
      · rfl
      · rename_i nl
        have : ws = [] := List.eq_nil_of_length_eq_zero (lw.trans (Nat.eq_zero_of_not_pos nl))
        rw [this]; rfl
    · rw [hX, hfrom t, hhi t, hwords t]; exact rr
    · rw [hret, ← hi₀, ← h1, ← hi']; exact run

#assert_std_axioms acts_region rules_region letters_region

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
