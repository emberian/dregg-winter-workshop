import Dsig.Logic.WfsSolver

/-! Exact model semantics for all three native scans. In a three-level
certificate, false atoms follow all true atoms at their stage. This is
why a negative blocker may tie a false head but a negative premise may
not tie a true head. -/
namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

def FlatModel (P : FlatProgram) (v : Values) : Prop :=
  P.WF ∧ ValidValues P v ∧ SameSet (flatT v) (wfsT P.toGround) ∧ SameSet (flatF v) (wfsF P.toGround)

theorem checkSingleFlat_exact (P : FlatProgram) (v : Values) :
    (∃ k, checkSingleFlat P v k = true) ↔ FlatModel P v := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨wf,hv,_,c⟩ := (checkSingleFlat_iff_wf _ _ _).mp h
    exact ⟨wf,hv,(wfsSingleRank_iff wf.2.2.2 _ _).mp ⟨_,c⟩⟩
  · rintro ⟨wf,hv,ht,hf⟩
    obtain ⟨_,_,hk,c⟩ := (checkSingleFlat_iff_wf _ _ _).mp (reference_ok wf)
    obtain ⟨ht',hf'⟩ := (wfsSingleRank_iff wf.2.2.2 _ _).mp ⟨_,c⟩
    refine ⟨referenceRanks P.toGround,(checkSingleFlat_iff_wf _ _ _).mpr ⟨wf,hv,hk,?_⟩⟩
    rw [funext ht,funext hf,← funext ht',← funext hf']
    exact c

theorem checkDualFlat_exact (P : FlatProgram) (v : Values) :
    (∃ k u, checkDualFlat P v k u = true) ↔ FlatModel P v := by
  constructor
  · rintro ⟨k,u,h⟩
    obtain ⟨wf,hv,_,_,c⟩ := (checkDualFlat_iff_wf _ _ _ _).mp h
    exact ⟨wf,hv,dualRank_sound wf.2 c⟩
  · intro h
    obtain ⟨k,ok⟩ := (checkSingleFlat_exact P v).mpr h
    obtain ⟨wf,hv,hk,c⟩ := (checkSingleFlat_iff_wf _ _ _).mp ok
    exact ⟨k,k,(checkDualFlat_iff_wf _ _ _ _).mpr ⟨wf,hv,hk,hk,c.toDual wf.2⟩⟩

private def tripleKey (v : Values) (k l u : Levels) (i : Nat) : Nat :=
  if flatT v i then 4294967297 * readLevel k i + readLevel l i
  else if flatF v i then 4294967297 * readLevel k i + 4294967296
  else 18446744078004518912 + readLevel u i

private theorem limit (l : Levels) (a : Nat) : readLevel l a < 4294967296 :=
  (l.getD a 0).toNat_lt

/-- Interpret every accepted three-column assignment in the existing
single-rank calculus, including equal-stage blockers and positive ties. -/
theorem triple_single {P : FlatProgram} {v : Values} {k l u : Levels}
    (h : checkTripleFlat P v k l u = true) :
    ∃ rank, SingleRankCert P.toGround (flatT v) (flatF v) rank := by
  obtain ⟨wf,hv,_,_,_,c⟩ := (checkTripleFlat_iff_wf _ _ _ _ _).mp h
  let key := tripleKey v k l u
  have small (a : Nat) (_ : a < P.n.toNat) : key a < 2^65 := by
    have := limit k a
    have := limit l a
    have := limit u a
    unfold key tripleKey
    split <;> first | omega | split <;> omega
  obtain ⟨_,bd,ord⟩ := compress_spec P.n.toNat key small
  have bt (a : Nat) := (flat_bounds hv a).1
  have bf (a : Nat) := (flat_bounds hv a).2.1
  have dis (a : Nat) := (flat_bounds hv a).2.2
  have kt {a : Nat} (ht : flatT v a = true) :
      key a = 4294967297 * readLevel k a + readLevel l a := by simp [key,tripleKey,ht]
  have kf {a : Nat} (hf : flatF v a = true) :
      key a = 4294967297 * readLevel k a + 4294967296 := by
    have ht := Bool.eq_false_iff.mpr (fun ht => dis a ⟨ht,hf⟩)
    simp [key,tripleKey,hf,ht]
  refine ⟨fun a => (compress P.n.toNat key).getD a 0,
    ⟨⟨bt,bf,fun a _ => dis a,bd,c.closed,?_,?_⟩,?_⟩⟩
  · intro a ha
    obtain ⟨r,hr,he,hp,hn⟩ := c.strict a (bt a ha) ha
    refine ⟨r,hr,he,?_,?_⟩
    · intro b hb
      obtain ⟨tb,lt⟩ := hp b hb
      refine ⟨tb,(ord b (bt b tb) a (bt a ha)).mpr ?_⟩
      rw [kt tb,kt ha]
      have := limit l b
      omega
    · intro b hb
      obtain ⟨fb,lt⟩ := hn b hb
      refine ⟨fb,(ord b (bf b fb) a (bt a ha)).mpr ?_⟩
      rw [kf fb,kt ha]
      omega
  · intro a ha r hr he
    subst a
    rcases c.blocked r hr ha with ⟨b,hb,fb,le⟩ | ⟨b,hb,tb,le⟩
    · refine Or.inl ⟨b,hb,fb,Nat.le_of_not_lt fun lt => ?_⟩
      have hlt := (ord _ (bf _ ha) _ (bf _ fb)).mp lt
      rw [kf ha,kf fb] at hlt
      omega
    · refine Or.inr ⟨b,hb,tb,(ord _ (bt _ tb) _ (bf _ ha)).mpr ?_⟩
      rw [kt tb,kf ha]
      have := limit l b
      simp only [ite_true] at le
      omega
  · intro a ha ht hf
    obtain ⟨r,hr,he,hp,hn⟩ := c.supported a ha hf
    refine ⟨r,hr,he,hn,?_⟩
    intro b hb
    obtain ⟨fb,lt⟩ := hp b hb
    refine ⟨fb,(ord b ((wf.2.2.2 r hr).2.1 b hb) a ha).mpr ?_⟩
    cases tb : flatT v b <;> simp [key,tripleKey,ht,hf,fb,tb]
    all_goals
      have := limit k b
      have := limit l b
      omega

theorem checkTripleFlat_exact (P : FlatProgram) (v : Values) :
    (∃ k l u, checkTripleFlat P v k l u = true) ↔ FlatModel P v := by
  constructor
  · rintro ⟨k,l,u,h⟩
    obtain ⟨wf,hv,_⟩ := (checkTripleFlat_iff_wf _ _ _ _ _).mp h
    exact ⟨wf,hv,(wfsSingleRank_iff wf.2.2.2 _ _).mp (triple_single h)⟩
  · intro h
    obtain ⟨k,ok⟩ := (checkSingleFlat_exact P v).mpr h
    obtain ⟨wf,hv,hk,c⟩ := (checkSingleFlat_iff_wf _ _ _).mp ok
    refine ⟨k,k,k,(checkTripleFlat_iff_wf _ _ _ _ _).mpr
      ⟨wf,hv,hk,hk,hk,⟨c.closed_t,?_,?_,?_⟩⟩⟩
    · intro r hr hf
      rcases c.f_unfounded _ hf _ hr rfl with hp | ⟨b,hb,tb,lt⟩
      · exact .inl hp
      · exact .inr ⟨b,hb,tb,by simpa using Nat.le_of_lt lt⟩
    · intro a _ ht
      obtain ⟨r,hr,e,hp,hn⟩ := c.t_rank a ht
      exact ⟨r,hr,e,fun b hb => ⟨(hp b hb).1,.inl (hp b hb).2⟩,hn⟩
    · intro a ha hf
      obtain ⟨r,hr,e,hn,hp⟩ := c.s_rank a ha hf
      exact ⟨r,hr,e,hp,hn⟩

/-- A tied negative blocker passes only the three-level convention. -/
theorem blocker_example :
    let p : FlatProgram := ⟨2,#[0,1],#[0,0,0],#[],#[0,0,1],#[0]⟩
    checkTripleFlat p #[1,2] #[0,0] #[0,0] #[0,0] = true ∧
    checkDualFlat p #[1,2] #[0,0] #[0,0] = false ∧
    checkSingleFlat p #[1,2] #[0,0] = false ∧ FlatModel p #[1,2] := by
  intro p
  refine ⟨by decide,by decide,by decide,(checkTripleFlat_exact _ _).mp ⟨#[0,0],#[0,0],#[0,0],by decide⟩⟩

#assert_std_axioms checkSingleFlat_exact checkDualFlat_exact triple_single checkTripleFlat_exact blocker_example
end Dsig.Logic.WfsSingleRank
