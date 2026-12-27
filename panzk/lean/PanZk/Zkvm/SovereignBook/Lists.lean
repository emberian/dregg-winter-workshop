-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Contracts

/-! # The regions that go through words, payments and roots

Each lane takes one entry, hashes it to what it was handed, and calls the next lane for the rest; the last compares. -/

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

/-- Four carried words, as a digest. -/
theorem carried4 {V : Nat → Word} {cs : List Word} {m : Nat} (hvc : ∀ i < m, V (2 + i) = cs.getD i 0#64) (i : Nat) (h : i + 3 < m) : (dwAt (2 + i)).v V = dgAt cs i :=
  Dg.ext (hvc i (by omega)) (hvc (i + 1) (by omega)) (hvc (i + 2) (by omega)) (hvc (i + 3) (by omega))

theorem pred {n : Word} (h : n ≠ 0#64) : ∃ k, n.toNat = k + 1 ∧ (n - 1#64).toNat = k := Samasika.Book.step_down h

set_option maxHeartbeats 1600000 in
theorem word_region (hs : IsComp H Q sponge) (K : BookContracts book) (h13 : K 13 = wordC H Q) : RegionSatisfiesContract book sponge K wordSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h13]
  have ck := hvc 0 (by decide)
  have cv := hvc 1 (by decide)
  have ca := carried4 hvc 2 (by decide)
  have cg := carried4 hvc 6 (by decide)
  unfold wordProg
  dsimp only
  mstep p hp
  mstep n hn
  mstep k hk
  mstep v hv
  mstep zero h0
  mstep one h1
  mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep c hc
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc ha
  bone (wp_isZeroW (by widx)) with here hh
  mstep v' hv'
  mstep self hself
  mstep p' hp'
  mstep n' hn'
  mstep k' hk'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hend⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, hret⟩
  obtain ⟨on, off⟩ := more_on hm hl
  rw [on] at hret
  rw [e1] at hn
  unfold wordC
  rw [← ck, ← cv, ← ca, ← cg]
  by_cases z : V n.id = 0#64
  · rw [z] at hn off hret
    refine ⟨[], by rw [← hn]; rfl, trivial, hend (by rw [off]; rfl), ?_⟩
    rw [hret, ← hn, hv]; simp
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨e, q⟩ := ha t
    obtain ⟨ws, len, qs, es, rs⟩ := called h13 hself (by decide) (hcall t rfl)
    change ChainIn H Q (acc.v V) _ at qs
    change chainFrom H (acc.v V) _ = _ at es
    change V r.id = if (V k'.id).toNat < _ then ws[(V k'.id).toNat]?.getD 0#64 else V v'.id at rs
    obtain ⟨j, hj, hj'⟩ := pred z
    rw [hn', h1, hj'] at len rs
    have block : DW.v V ⟨c.1, zero, zero, zero⟩ = wordB (V c.1.id) := by simp only [DW.v, h0]; rfl
    rw [block] at e q
    rw [e] at qs es
    refine ⟨V c.1.id :: ws, by rw [← hn, hj, List.length_cons, len], ⟨q, qs⟩, es, ?_⟩
    rw [hret, ← hn, hj]
    simp only [z, ne_eq, not_false_eq_true, decide_true, ite_true]
    rw [rs, hk', h1, hv', hh, maskOf_getLsbD_zero, hk, hv]
    by_cases y : V 2 = 0#64
    · simp only [y, decide_true, ite_true]
      have : ¬ (0#64 - 1#64 : Word).toNat < j := by
        have := (V n.id).isLt
        rw [show (0#64 - 1#64 : Word).toNat = 18446744073709551615 from rfl]; omega
      rw [ite_eq_right this]; simp
    · obtain ⟨i, hi, hi'⟩ := pred y
      rw [hi', hi]
      simp only [y, decide_false, Bool.false_eq_true, ite_false, List.getElem?_cons_succ, Nat.add_lt_add_iff_right]

set_option maxHeartbeats 1600000 in
theorem without_region_at (rid : Nat) (name : String) (fit : rid < 2 ^ 64)
    (hs : IsComp H Q sponge) (K : BookContracts book) (hselfC : K rid = withoutC H Q) :
    RegionSatisfiesContract book sponge K (SemM.regionC rid name 1 13 (withoutProgAt rid)) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [hselfC]
  have ci := hvc 0 (by decide)
  have ca := carried4 hvc 1 (by decide)
  have cr := carried4 hvc 5 (by decide)
  have cd := carried4 hvc 9 (by decide)
  unfold withoutProgAt
  dsimp only
  mstep p hp
  mstep n hn
  mstep i hi
  mstep zero h0
  mstep one h1
  mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_
  intro x _ _ _ ⟨_, _, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with all ha
  bone (wp_isZeroW (by widx)) with here hh
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hit⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with kept hkept
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro rest _ _ _ ⟨_, _, hrest⟩
  mstep self hself
  mstep p' hp'
  mstep n' hn'
  mstep i' hi'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with o7 ho
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hend⟩
  bfrag cellM_bwp _ with n7 hn7
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hend'⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold withoutC
  rw [← ci, ← ca, ← cr, ← cd]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    refine ⟨[], by rw [← hn, z]; rfl, trivial, (hend t).trans (ho t), trivial, (hend' t).trans (hn7 t), fun l => ?_⟩
    rw [← hn, z] at l; exact absurd l (Nat.not_lt_zero _)
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ea, qa⟩ := ha t
    obtain ⟨ek, qk⟩ := hkept t
    obtain ⟨xs, len, q₁, h₁, q₂, h₂, at_⟩ := called hselfC hself fit (hcall t rfl)
    change ChainIn H Q (all.v V) _ at q₁
    change chainFrom H (all.v V) _ = _ at h₁
    change ChainIn H Q (rest.v V) (xs.eraseIdx (V i'.id).toNat) at q₂
    change chainFrom H (rest.v V) (xs.eraseIdx (V i'.id).toNat) = _ at h₂
    change (V i'.id).toNat < _ → xs[(V i'.id).toNat]? = some (DW.v V (dwAt 11)) at at_
    obtain ⟨j, hj, hj'⟩ := pred z
    rw [hn', h1, hj'] at len at_
    rw [ea] at q₁ h₁
    rw [hh, maskOf_getLsbD_zero] at hrest hit
    refine ⟨x.v V :: xs, by rw [← hn, hj, List.length_cons, len], ⟨qa, q₁⟩, h₁, ?_⟩
    rw [hi', h1, hi] at q₂ h₂ at_
    rw [hi] at hrest hit
    by_cases y : V 2 = 0#64
    · have big : xs.length ≤ (0#64 - 1#64 : Word).toNat := by
        have := (V n.id).isLt
        rw [show (0#64 - 1#64 : Word).toNat = 18446744073709551615 from rfl]; omega
      rw [y] at q₂ h₂
      rw [List.eraseIdx_of_length_le big] at q₂ h₂
      simp only [y, decide_true, ite_true] at hrest hit
      rw [hrest] at q₂ h₂
      rw [y]
      refine ⟨q₂, h₂, fun _ => ?_⟩
      have same := hit (by rw [t]; rfl)
      show some (x.v V) = _
      rw [same]
    · obtain ⟨i₀, hi₀, hi₁⟩ := pred y
      simp only [y, decide_false, Bool.false_eq_true, ite_false] at hrest
      rw [hrest, ek, hi₁] at q₂ h₂
      rw [hi₁] at at_
      rw [hi₀]
      refine ⟨⟨qk, q₂⟩, h₂, fun l => ?_⟩
      rw [← hn, hj] at l
      exact at_ (by omega)

theorem without_region (hs : IsComp H Q sponge) (K : BookContracts book) (h14 : K 14 = withoutC H Q) : RegionSatisfiesContract book sponge K withoutSrc :=
  without_region_at 14 "agent_without" (by decide) hs K h14

set_option maxHeartbeats 2000000 in
theorem beacon_region (hs : IsComp H Q sponge) (K : BookContracts book) (h1' : K 1 = pathC H Q) (h9 : K 9 = beaconC H Q) : RegionSatisfiesContract book sponge K beaconSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h9]
  have cj := hvc 0 (by decide)
  have cs_ := hvc 1 (by decide)
  have cr := carried4 hvc 2 (by decide)
  have cd := carried4 hvc 6 (by decide)
  unfold beaconProg
  dsimp only
  mstep p hp
  mstep n hn
  mstep j hj
  mstep s hs_
  mstep zero h0
  mstep one h1
  mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_
  intro r _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_
  intro x _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_
  intro w _ _ _ ⟨_, hw, _⟩
  have ⟨_, _, _, _⟩ := hw
  bfrag hashD_bwp hs (by dlt) (by dlt) with roots hroots
  bfrag hashD_bwp hs (by dlt) (by dlt) with draw hdraw
  bfrag tagM_bwp _ (by widx) (by widx) with t ht
  bfrag hashD_bwp hs (by dlt) (by dlt) with v hv
  refine (cellM_bwp _).step ?_
  intro t2 _ _ _ ⟨_, bt, ht2⟩
  have ⟨_, _, _, _⟩ := bt
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hpath, _⟩
  mstep k hk
  mstep p' hp'
  mstep n' hn'
  mstep j' hj'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with t3 ht3
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hend⟩
  bfrag cellM_bwp _ with d hd
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hend'⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold beaconC
  rw [← cj, ← cs_, ← cr, ← cd]
  intro jn hjn
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    exact ⟨[], [], by rw [← hn, z]; rfl, trivial, (hend t).trans (ht3 t), trivial, (hend' t).trans (hd t), trivial⟩
  · have on' : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨er, qr⟩ := hroots on'
    obtain ⟨ed, qd⟩ := hdraw on'
    obtain ⟨ev, qv⟩ := hv on'
    have climb := called h1' h1 (by decide) (hpath on' rfl)
    change Samasika.Book.Climb H Q (V t2.b.id).toNat (V s.id).toNat (v.v V) (r.v V) at climb
    obtain ⟨rs, xs, len, q₁, e₁, q₂, e₂, op⟩ := called h9 hk (by decide) (hcall on' rfl) (jn + 1) (by
      show w64 (jn + 1) = V j'.id
      rw [hj', h1, hj, ← hjn, show (1#64 : Word) = w64 1 from rfl, w64_add])
    change ChainIn H Q (roots.v V) _ at q₁
    change chainFrom H (roots.v V) _ = _ at e₁
    change ChainIn H Q (draw.v V) _ at q₂
    change chainFrom H (draw.v V) _ = _ at e₂
    change OpensFrom H Q _ (V s.id).toNat _ rs xs at op
    obtain ⟨i, hi, hi'⟩ := pred z
    rw [hn', h1, hi'] at len
    rw [er] at q₁ e₁
    rw [ed] at q₂ e₂
    have block : t.v V = beaconBlock (V s.id).toNat jn := by
      rw [ht, hj, ← hjn]
      simp only [beaconBlock, tagD, w64_of_toNat]
      rfl
    rw [block] at ev qv
    rw [ev] at climb
    rw [show (V t2.b.id) = (termD mem 2).b from congrArg Dg.b (ht2 on')] at climb
    refine ⟨r.v V :: rs, x.v V :: xs, by rw [← hn, hi, List.length_cons, len], ⟨qr, q₁⟩, e₁, ⟨qd, q₂⟩, e₂, ?_⟩
    rw [← hs_]
    exact ⟨qv, climb, op⟩

#assert_std_axioms word_region without_region beacon_region

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
