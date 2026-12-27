import Dsig.Logic.WfsSolver

/-! Correctness of the three native bucket loops. Only occupied buckets
advance the counter, so there are no holes between emitted ranks. -/
namespace Dsig.Logic.WfsSingleRank.Solver
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

def bucketKey (t : Trace) (i : Nat) : Nat :=
  if t.vals[i]! == 0 then t.vals.size + readLevel t.upper i else readLevel t.stage i

private def keys (t : Trace) := (List.range t.vals.size).map (bucketKey t)

def rankCount (t : Trace) (j : Nat) :=
  ((List.range j).filter (fun q => decide (q ∈ keys t))).length

private def marked (t : Trace) (m : Nat) : Levels :=
  (List.range m).foldl (fun a i => a.setIfInBounds (bucketKey t i) 1)
    (Array.replicate (2*t.vals.size) 0)

private def table (t : Trace) (j : Nat) : Levels × UInt32 :=
  (List.range j).foldl (fun p i => (p.1.set! i p.2,p.2 + p.1[i]!))
    (marked t t.vals.size,0)

private def result (t : Trace) (m : Nat) : Levels :=
  (List.range m).foldl (fun a i => a.push ((table t (2*t.vals.size)).1.getD (bucketKey t i) 0)) #[]

private theorem loop_eq (t : Trace) : buckets t = result t t.vals.size := by
  simp [buckets,result,table,marked,bucketKey, List.range_eq_range']

private theorem succ (t : Trace) (j : Nat) :
    rankCount t (j+1) = rankCount t j + if j ∈ keys t then 1 else 0 := by
  by_cases h : j ∈ keys t <;> simp [rankCount,List.range_succ,h]

private theorem mono (t : Trace) {i j : Nat} (h : i ≤ j) : rankCount t i ≤ rankCount t j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [succ]; omega

private theorem le (t : Trace) (j : Nat) : rankCount t j ≤ t.vals.size := by
  have hd : ((List.range j).filter fun q => decide (q ∈ keys t)).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have sub : ((List.range j).filter fun q => decide (q ∈ keys t)) ⊆ keys t :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have h := hd.length_le_of_subset sub
  rw [show (keys t).length = t.vals.size by simp [keys]] at h
  exact h

private theorem hit (t : Trace) (i : Nat) (hi : i < t.vals.size) : bucketKey t i ∈ keys t :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

private theorem mark_spec (t : Trace) (m : Nat) :
    (marked t m).size = 2*t.vals.size ∧ ∀ j, j < 2*t.vals.size →
      (marked t m).getD j 0 = if j ∈ (List.range m).map (bucketKey t) then 1 else 0 := by
  induction m with
  | zero => simp [marked,Array.getD_eq_getD_getElem?]; intro j hj; simp [hj]
  | succ m ih =>
    have eq : marked t (m+1) = (marked t m).setIfInBounds (bucketKey t m) 1 := by
      simp [marked,List.range_succ]
    rw [eq]
    refine ⟨by simp [ih.1],?_⟩
    intro j hj
    have hh := ih.2 j hj
    rw [Array.getD_eq_getD_getElem?] at hh
    by_cases he : bucketKey t m = j
    · subst j
      simp [List.range_succ,Array.getD_eq_getD_getElem?,ih.1,hj]
    · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,he,ite_false,hh,
        List.range_succ,List.map_append,List.mem_append,List.map_cons,List.map_nil,
        List.mem_singleton,Ne.symm he,or_false]

private theorem table_spec (t : Trace) (m : Nat) (hm : m ≤ 2*t.vals.size) :
    (table t m).1.size = 2*t.vals.size ∧ (table t m).2 = UInt32.ofNat (rankCount t m) ∧
    ∀ j, j < 2*t.vals.size → (table t m).1.getD j 0 =
      if j < m then UInt32.ofNat (rankCount t j) else if j ∈ keys t then 1 else 0 := by
  induction m with
  | zero =>
    have h := mark_spec t t.vals.size
    exact ⟨h.1,rfl,fun j hj => by simpa [table,keys] using h.2 j hj⟩
  | succ m ih =>
    obtain ⟨hs,hc,h⟩ := ih (by omega)
    have eq : table t (m+1) =
        ((table t m).1.set! m (table t m).2, (table t m).2 + (table t m).1[m]!) := by
      simp [table,List.range_succ]
    rw [eq]
    refine ⟨by simp [hs],?_,?_⟩
    · rw [Array.getElem!_eq_getD, show (default : UInt32) = 0 from rfl, h m hm, hc, succ,
        UInt32.ofNat_add]
      by_cases hh : m ∈ keys t <;> simp [hh]
    · intro j hj
      by_cases he : m = j
      · subst j
        simp [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, hs, hc, show m < 2*t.vals.size from hm]
      · have heq := h j hj
        rw [Array.getD_eq_getD_getElem?] at heq
        simp only [Array.set!_eq_setIfInBounds,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,
          he,ite_false,heq, show j < m+1 ↔ j < m by omega]

private theorem result_list (t : Trace) (m : Nat) :
    (result t m).toList = (List.range m).map fun i => (table t (2*t.vals.size)).1.getD (bucketKey t i) 0 := by
  unfold result
  induction m with
  | zero => rfl
  | succ m ih => simp [List.range_succ]


theorem buckets_size (t : Trace) : (buckets t).size = t.vals.size := by
  rw [loop_eq,← Array.length_toList,result_list,List.length_map,List.length_range]

/-- Number of distinct occupied keys strictly below the atom's key. -/
theorem buckets_get (t : Trace) (hn : t.vals.size < 2^32) (i : Nat) (hi : i < t.vals.size)
    (hk : bucketKey t i < 2*t.vals.size) :
    readLevel (buckets t) i = rankCount t (bucketKey t i) := by
  have hw := (table_spec t (2*t.vals.size) (Nat.le_refl _)).2.2 _ hk
  rw [ite_eq_left hk] at hw
  rw [readLevel,Array.getD_eq_getD_getElem?,loop_eq,← Array.getElem?_toList,result_list,
    List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,hw]
  have lt := Nat.lt_of_le_of_lt (le t (bucketKey t i)) hn
  simp [Nat.mod_eq_of_lt lt]

private theorem strict (t : Trace) (a : Nat) (ha : a < t.vals.size) {j : Nat}
    (lt : bucketKey t a < j) : rankCount t (bucketKey t a) < rankCount t j := by
  have h := mono t lt
  rw [succ,ite_eq_left (hit t a ha)] at h
  exact h

/-- All ranks below the occupied count are attained, even when the key
space is sparse. In particular there is no gap before the undefined atoms. -/
theorem buckets_spec (t : Trace) (hn : t.vals.size < 2^32)
    (hk : ∀ a, a < t.vals.size → bucketKey t a < 2*t.vals.size) :
    (∀ a, a < t.vals.size → readLevel (buckets t) a < t.vals.size) ∧
    (∀ a, a < t.vals.size → ∀ b, b < t.vals.size →
      (readLevel (buckets t) a < readLevel (buckets t) b ↔ bucketKey t a < bucketKey t b)) ∧
    (∀ d, d < rankCount t (2*t.vals.size) →
      ∃ a, a < t.vals.size ∧ readLevel (buckets t) a = d) := by
  have get := fun a ha => buckets_get t hn a ha (hk a ha)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [get a ha]
    exact Nat.lt_of_lt_of_le (strict t a ha (hk a ha)) (le _ _)
  · intro a ha b hb
    rw [get a ha,get b hb]
    exact ⟨fun h => Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h (mono t e)),strict t a ha⟩
  · suffices ∀ j d, d < rankCount t j → ∃ a, a < t.vals.size ∧ readLevel (buckets t) a = d from
      this _
    intro j
    induction j with
    | zero => simp [rankCount]
    | succ j ih =>
      intro d hd
      rw [succ] at hd
      by_cases h : d < rankCount t j
      · exact ih d h
      have hj : j ∈ keys t := by
        by_cases hj : j ∈ keys t
        · exact hj
        · simp [hj,h] at hd
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp hj
      have lt := List.mem_range.mp ha
      exact ⟨a,lt,by rw [get a lt,eq]; split at hd <;> omega⟩

/-- Compression of any checked, bounded solver trace, independent of the
particular decomposition or queue order used to produce it. -/
theorem buckets_accept {P : FlatProgram} (t : Trace)
    (hc : checkDualFlat P t.vals t.stage t.upper = true)
    (hs : ∀ a, a < P.n.toNat → readLevel t.stage a < P.n.toNat)
    (hu : ∀ a, a < P.n.toNat → readLevel t.upper a < P.n.toNat) :
    checkSingleFlat P t.vals (buckets t) = true := by
  obtain ⟨wf,hv,_,_,c⟩ := (checkDualFlat_iff_wf _ _ _ _).mp hc
  have hn : t.vals.size < 2^32 := hv.1.symm ▸ P.n.toNat_lt
  have hk (a : Nat) (ha : a < t.vals.size) : bucketKey t a < 2*t.vals.size := by
    rw [hv.1] at ha
    have := hs a ha
    have := hu a ha
    unfold bucketKey
    rw [hv.1]
    split <;> omega
  obtain ⟨bound,ord,_⟩ := buckets_spec t hn hk
  rw [hv.1] at bound ord
  have kt {a : Nat} (ht : flatT t.vals a = true) : bucketKey t a = readLevel t.stage a := by
    simp only [flatT,beq_iff_eq] at ht
    simp [bucketKey,Array.getElem!_eq_getD,show (default : UInt8) = 0 by rfl,ht]
  have kf {a : Nat} (hf : flatF t.vals a = true) : bucketKey t a = readLevel t.stage a := by
    simp only [flatF,beq_iff_eq] at hf
    simp [bucketKey,Array.getElem!_eq_getD,show (default : UInt8) = 0 by rfl,hf]
  have ku {a : Nat} (ha : a < P.n.toNat) (ht : flatT t.vals a = false) (hf : flatF t.vals a = false) :
      bucketKey t a = P.n.toNat + readLevel t.upper a := by
    have lim := hv.2 a ha
    have h1 : t.vals.getD a 0 ≠ 1 := fun e => Bool.noConfusion (ht.symm.trans (beq_iff_eq.mpr e))
    have h2 : t.vals.getD a 0 ≠ 2 := fun e => Bool.noConfusion (hf.symm.trans (beq_iff_eq.mpr e))
    have e : t.vals.getD a 0 = 0 := by
      simp only [ne_eq,← UInt8.toNat_inj,show (0:UInt8).toNat = 0 by rfl,
        show (1:UInt8).toNat = 1 by rfl,show (2:UInt8).toNat = 2 by rfl] at h1 h2 ⊢
      omega
    simp [bucketKey,Array.getElem!_eq_getD,show (default : UInt8) = 0 by rfl,e,hv.1]
  apply (checkSingleFlat_iff_wf _ _ _).mpr
  refine ⟨wf,hv,(buckets_size t).trans hv.1,⟨⟨c.bounded_t,c.bounded_f,c.disjoint,
    bound,c.closed_t,?_,?_⟩,?_⟩⟩
  · intro a ta
    obtain ⟨r,hr,he,hp,hn'⟩ := c.t_rank a ta
    refine ⟨r,hr,he,?_,?_⟩
    · intro b hb
      obtain ⟨tb,_,bo,top⟩ := hp b hb
      refine ⟨tb,(ord _ (c.bounded_t _ tb) _ (c.bounded_t _ ta)).mpr ?_⟩
      simpa [kt tb,kt ta,levelWord_nat] using (borrow64Eq_lt_iff bo).mp top
    · intro b hb
      obtain ⟨fb,_,bo,top⟩ := hn' b hb
      refine ⟨fb,(ord _ (c.bounded_f _ fb) _ (c.bounded_t _ ta)).mpr ?_⟩
      simpa [kf fb,kt ta,levelWord_nat] using (borrow64Eq_lt_iff bo).mp top
  · intro a fa r hr he
    rcases c.f_unfounded _ fa r hr he with ⟨b,hb,fb,_,bo,top⟩ | ⟨b,hb,tb,_,bo,top⟩
    · refine Or.inl ⟨b,hb,fb,Nat.le_of_not_lt fun h => ?_⟩
      have lt := (ord _ (c.bounded_f _ fa) _ (c.bounded_f _ fb)).mp h
      rw [kf fb,kf fa] at lt
      exact Nat.not_le_of_gt lt (by simpa [levelWord_nat] using (borrow64Eq_le_iff bo).mp top)
    · refine Or.inr ⟨b,hb,tb,(ord _ (c.bounded_t _ tb) _ (c.bounded_f _ fa)).mpr ?_⟩
      simpa [kt tb,kf fa,levelWord_nat] using (borrow64Eq_lt_iff bo).mp top
  · intro a ha nt nf
    obtain ⟨r,hr,he,hneg,hpos⟩ := c.s_rank _ ha nf
    refine ⟨r,hr,he,hneg,?_⟩
    intro b hb
    obtain ⟨fb,_,bo,top⟩ := hpos b hb
    have lt := (wf.2.2.2 r hr).2.1 b hb
    refine ⟨fb,(ord _ lt _ ha).mpr ?_⟩
    rw [ku ha nt nf]
    cases tb : flatT t.vals b with
    | true => rw [kt tb]; exact Nat.lt_of_lt_of_le (hs b lt) (Nat.le_add_right _ _)
    | false =>
      rw [ku lt tb fb]
      exact Nat.add_lt_add_left (by simpa [levelWord_nat] using (borrow64Eq_lt_iff bo).mp top) _

theorem buckets_example :
    let t : Trace := ⟨#[2,2,1,0],#[1,1,3,0],#[0,0,0,0],#[0,0,0,3],2,1⟩
    let p : FlatProgram := ⟨4,#[0,1,2,3],#[0,1,2,2,2],#[1,0],#[0,0,0,0,1],#[3]⟩
    buckets t = #[0,0,1,2] ∧ checkDualFlat p t.vals t.stage t.upper = true ∧
    checkSingleFlat p t.vals (buckets t) = true := by decide +kernel

#assert_std_axioms buckets_size buckets_get buckets_spec buckets_accept buckets_example
end Dsig.Logic.WfsSingleRank.Solver
