-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.ArxSchedule

/-! # All image lengths have a closed BLAKE3 compression order

Carry the offset of the chaining value through the chunk emitter.
Each read is a base word or a word of a lower-ranked compression.
Slot uniqueness and the order of the families then suffice for the
sequential fill, with no enumeration of lengths or instructions. -/

namespace PanZk.Solana.ArxFill
open PanZk.Solana.LatticeSlab PanZk.Solana.TermComplete
open PanZk.Solana.Blake3 hiding blockWords
open PanZk.Solana.Blake3Arx (inst)

set_option autoImplicit false

variable {len cb b c : Nat}

def Ready (len cb b t r : Nat) : Prop :=
  InBase len cb b r ∨ ∃ y : Job, y.valid len ∧ y.rank len < t ∧
    ∃ i, i < 16 ∧ r = y.addr len b + i

def LocReady (len cb b t : Nat) (o : OutLoc) : Prop :=
  (∀ i, Ready len cb b t (o.cv i)) ∧ (∀ i, Ready len cb b t (o.msg i)) ∧
  InBase len cb b o.ctr ∧ o.len.toNat ≤ 64 ∧ o.flags.toNat < 80

def Job.Spec (len cb b : Nat) (x : Job) (ins : Inst) : Prop :=
  ins.2 = (List.range 16).map (x.addr len b + ·) ∧
  ∀ r ∈ ins.1, Ready len cb b (x.rank len) r

theorem Ready.mono {r t u : Nat} (h : Ready len cb b t r) (le : t ≤ u) : Ready len cb b u r := by
  rcases h with h | ⟨y, v, lt, i⟩
  · exact .inl h
  · exact .inr ⟨y, v, by omega, i⟩

theorem iv_ready {t : Nat} (i : Fin 8) : Ready len cb b t (ivCv cb i) := by
  left; left
  simp only [ivCv, constWords, constCount]; omega

theorem loc_reads {t : Nat} {o : OutLoc} (h : LocReady len cb b t o) :
    ∀ r ∈ outLocs o, Ready len cb b t r := by
  intro r hr
  rcases List.mem_append.1 hr with m | m
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.1 m
    exact h.1 i
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.1 m
    exact h.2.1 i

theorem chain_spec {x : Job} {o : OutLoc} (h : LocReady len cb b (x.rank len) o) :
    x.Spec len cb b (chainInst cb o (x.addr len b)) := by
  refine ⟨rfl, ?_⟩
  intro r hr
  rcases List.mem_append.1 hr with m | m
  · exact loc_reads h r m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.1 m
  left
  obtain ⟨-, -, ctr, hl, hf⟩ := h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with e | e | e | e
  · subst i; exact ctr
  all_goals subst i; left; simp only [paramsAt, constWords, constCount]; omega

abbrev Piece := (Fin 16 → Nat) × Nat

def GoodBlocks (len cb b : Nat) (bs : List Piece) : Prop :=
  ∀ z ∈ bs, (∀ i, InBase len cb b (z.1 i)) ∧ z.2 ≤ 64

theorem chunk_spec (hc : c < chunkCount len) (bs : List Piece)
    (good : GoodBlocks len cb b bs) (nonempty : 0 < bs.length)
    (k : Nat) (size : k + bs.length = blocksIn len c)
    (cv : Fin 8 → Nat) (hcv : ∀ i, Ready len cb b k (cv i))
    (first : Bool) (st : St) (pos : st.next = (Job.block c k).addr len b) :
    let res := chunkEmit cb (ctrLoc (xconstBase len b) c) cv first bs st
    LocReady len cb b 16 res.1 ∧
    ∀ j, j + 1 < bs.length → ∃ ins, res.2.insts[st.insts.length + j]? = some ins ∧
      (Job.block c (k+j)).Spec len cb b ins := by
  have ctr : InBase len cb b (ctrLoc (xconstBase len b) c) := by
    right; right; unfold ctrLoc; omega
  have lim := (block_limits hc).2
  induction bs generalizing k cv first st with
  | nil => cases nonempty
  | cons z rest ih =>
    obtain ⟨m,l⟩ := z
    obtain ⟨msg, hl⟩ := good _ List.mem_cons_self
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at size
      refine ⟨⟨fun i => (hcv i).mono (by omega), fun i => .inl (msg i), ctr, ?_, ?_⟩,
        fun j hj => False.elim (by simp at hj)⟩
      · change (UInt32.ofNat l).toNat ≤ 64
        change l ≤ 64 at hl
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hl
      · change (startFlag first ||| chunkEnd).toNat < 80
        cases first <;> decide
    | cons y ys =>
      let tl := ctrLoc (xconstBase len b) c
      let ins := inst cv m (paramsAt cb tl 64 (startFlag first)) st.next
      let st' : St := ⟨st.insts ++ [ins], st.next + compWords⟩
      have v : (Job.block c k).valid len := by
        simp only [List.length_cons] at size
        exact ⟨hc, by omega⟩
      have next : ∀ i : Fin 8, Ready len cb b (k+1) (st.next + i.val) := fun i =>
        .inr ⟨.block c k, v, Nat.lt_succ_self k, i.val, by omega, by rw [pos]⟩
      have ind := ih (fun z hz => good z (List.mem_cons_of_mem _ hz)) (by simp) (k+1)
        (by simp only [List.length_cons] at size ⊢; omega) _ next false st'
        (by simp only [st', compWords, pos, Job.addr]; omega)
      rw [chunkEmit]
      refine ⟨ind.1, ?_⟩
      intro j hj
      cases j with
      | zero =>
        refine ⟨ins, ?_, ?_⟩
        · obtain ⟨t, eq⟩ := chunkEmit_insts cb tl (fun i => st.next + i.val) false (y :: ys) st'
          rw [eq, List.getElem?_append_left (by simp [st']), Nat.add_zero]
          exact List.getElem?_concat_length
        · have ok : LocReady len cb b k ⟨cv,m,tl,64,startFlag first⟩ :=
            ⟨hcv, fun i => .inl (msg i), ctr, show (64 : UInt32).toNat ≤ 64 by decide, show (startFlag first).toNat < 80 by cases first <;> decide⟩
          unfold ins
          rw [pos]
          exact chain_spec (x := .block c k) ok
      | succ j =>
        obtain ⟨x, get, spec⟩ := ind.2 j (by simp only [List.length_cons] at hj ⊢; omega)
        refine ⟨x, ?_, ?_⟩
        · rw [show st'.insts.length + j = st.insts.length + j.succ by simp [st']; omega] at get
          exact get
        · rw [show k + j.succ = k + 1 + j by omega]
          exact spec

theorem leaf_spec (cb b : Nat) (hc : c < chunkCount len) :
    let leaf := leafEmit cb (imageBase b) (xconstBase len b) len (flatPlace len b) c
    LocReady len cb b 16 leaf.1 ∧
      ∀ j, j + 1 < blocksIn len c →
        (Job.block c j).Spec len cb b ((Job.block c j).emit len cb b) := by
  let bs := chunkShape cb (imageBase b) len c
  have size : bs.length = blocksIn len c := by simp [bs, chunkShape, blocksIn]
  have ok : GoodBlocks len cb b bs := by
    intro z hz
    obtain ⟨j,-,rfl⟩ := List.mem_map.1 hz
    refine ⟨fun i => ?_, Nat.min_le_left _ _⟩
    simp only [wordLoc]
    split
    · right; left; omega
    · left; rw [constWords, constCount]; omega
  have th := chunk_spec hc bs ok (by rw [size]; exact (block_limits hc).1)
    0 (by omega) (ivCv cb) iv_ready true ⟨[],(flatPlace len b).blk c⟩ rfl
  refine ⟨th.1, fun j hj => ?_⟩
  obtain ⟨ins,get,spec⟩ := th.2 j (by omega)
  simp only [List.length_nil, Nat.zero_add] at get spec
  rw [Job.emit, List.getD_eq_getElem?_getD, leafEmit, get]
  exact spec

theorem node_ready (cb b : Nat) {a n : Nat} (hn : TreeNode (chunkCount len) a n) :
    LocReady len cb b ((Job.node a n).rank len)
      (nodeOut cb (imageBase b) (xconstBase len b) len (flatPlace len b) a n) := by
  have lo := hn.1
  have le := hn.2.1
  rw [nodeOut]
  split
  · have en : n = 1 := by omega
    subst n
    rw [show (Job.node a 1).rank len = 16 by simp [Job.rank, aligned, Nat.mod_one]]
    exact (leaf_spec cb b (c := a) (len := len) (by omega)).1
  · have two : 2 ≤ n := by omega
    have k := splitAt_lt two
    have pp := splitAt_pos n
    obtain ⟨hl, hr⟩ := treeNode_children hn two
    have ranks :
        (Job.node a (splitAt n)).rank len < (Job.node a n).rank len ∧
        (Job.node (a + splitAt n) (n - splitAt n)).rank len < (Job.node a n).rank len := by
      simp only [Job.rank]
      by_cases al : aligned a n = true
      · obtain ⟨eq, l, r⟩ := aligned_split al two
        rw [show n - splitAt n = splitAt n by omega, ite_eq_left al, ite_eq_left l, ite_eq_left r]
        omega
      · rw [ite_eq_right al]
        split <;> split <;> omega
    refine ⟨iv_ready, ?_, .inl ⟨Nat.le_refl _, by change cb < cb + constWords; rw [constWords, constCount]; omega⟩,
      show (64 : UInt32).toNat ≤ 64 by decide, show parentFlag.toNat < 80 by decide⟩
    intro i
    simp only [parentLoc]
    split
    · exact .inr ⟨.node a (splitAt n), ⟨hl, by omega⟩, ranks.1, i.val, by omega, rfl⟩
    · exact .inr ⟨.node (a + splitAt n) (n - splitAt n), ⟨hr, by omega⟩, ranks.2, i.val - 8, by omega, rfl⟩

theorem job_spec (cb b : Nat) {x : Job} (v : x.valid len) :
    x.Spec len cb b (x.emit len cb b) := by
  cases x with
  | block c j => exact (leaf_spec cb b v.1).2 j v.2
  | node a n => exact chain_spec (node_ready cb b v.1)

/-- Every producer has a place in the schedule. For an internal node
use the emitter's coverage theorem and identify the job by its output. -/
theorem scheduled {x : Job} (v : x.valid len) : x ∈ schedule len := by
  cases x with
  | block c j =>
    have := block_limits v.1
    have lt := v.2
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), ?_⟩)))
    exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_range.2 v.1, decide_eq_true lt⟩, rfl⟩
  | node a n =>
    have mem : (Job.node a n).emit len 0 0 ∈ (schedule len).map (Job.emit len 0 0) := by
      rw [emit_schedule]
      exact chain_mem _ _ _ _ _ v.1 v.2
    obtain ⟨y, hy, eq⟩ := List.mem_map.1 mem
    have vy := valid_job hy
    have outs := congrArg Prod.snd eq
    rw [(job_spec 0 0 vy).1, (job_spec 0 0 v).1] at outs
    have same : y.addr len 0 = (Job.node a n).addr len 0 := by
      have := congrArg (fun l : List Nat => l[0]?) outs
      simpa [List.getElem?_map, List.getElem?_range] using this
    rwa [← job_unique (b := 0) vy v (by omega) (by omega)]

theorem word_written (cb b : Nat) {x : Job} (v : x.valid len) (r : Nat) :
    r ∈ (x.emit len cb b).2 ↔ ∃ i, i < 16 ∧ r = x.addr len b + i := by
  rw [(job_spec cb b v).1]
  simp only [List.mem_map, List.mem_range, eq_comm]

theorem outside_base (hcb : cb + constWords ≤ b) {r : Nat} (h : InBase len cb b r) :
    r < levelBase len b ∨ accBase len b ≤ r := by
  rcases h with h | h | h
  · left; unfold levelBase rootBase packBase imageBase; omega
  · left; unfold levelBase rootBase packBase imageWords; omega
  · right; unfold xconstBase at h; omega

theorem ready_bound {r t : Nat} (h : Ready len cb b t r) :
    InBase len cb b r ∨ (levelBase len b ≤ r ∧ r < accBase len b) := by
  rcases h with h | ⟨y, v, -, i, hi, rfl⟩
  · exact .inl h
  · have := job_bounds b v; right; omega

theorem order_jobs (hcb : cb + constWords ≤ b) (jobs : List Job) (done : List Nat)
    (v : ∀ x ∈ jobs, x.valid len) (sorted : jobs.Pairwise (Earlier len))
    (fresh : ∀ x ∈ jobs, ∀ r ∈ (x.emit len cb b).2, r ∉ done)
    (cover : ∀ x : Job, x.valid len → x ∈ jobs ∨ ∀ r ∈ (x.emit len cb b).2, r ∈ done) :
    Order (levelBase len b) (accBase len b) done (jobs.map (Job.emit len cb b)) := by
  induction jobs generalizing done with
  | nil => exact True.intro
  | cons x xs ih =>
    have vx := v x List.mem_cons_self
    have vs : ∀ y ∈ xs, Job.valid len y := fun y h => v y (List.mem_cons_of_mem _ h)
    obtain ⟨ahead, rest⟩ := List.pairwise_cons.1 sorted
    have separate : ∀ y ∈ xs, ∀ r ∈ (x.emit len cb b).2, r ∉ (y.emit len cb b).2 := by
      intro y hy r rx ry
      obtain ⟨i,hi,ex⟩ := (word_written cb b vx _).1 rx
      obtain ⟨j,hj,ey⟩ := (word_written cb b (vs y hy) _).1 ry
      exact (ahead y hy).2 (job_unique (b := b) vx (vs y hy) (by omega) (by omega))
    rw [List.map_cons, Order]
    refine ⟨?_, ?_, ?_, ih _ vs rest ?_ ?_⟩
    · rw [(job_spec cb b vx).1]
      apply List.pairwise_map.2
      exact List.pairwise_lt_range.imp fun {i j} h e => by omega
    · intro r hr
      obtain ⟨i,hi,e⟩ := (word_written cb b vx _).1 hr
      have := job_bounds b vx
      refine ⟨by omega, by omega, fresh _ List.mem_cons_self _ hr, ?_⟩
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hz
      exact separate y hy r hr
    · intro r hr lo hi
      rcases (job_spec cb b vx).2 r hr with base | ⟨y,vy,lt,word⟩
      · have := outside_base hcb base; omega
      rcases cover y vy with hy | past
      · rcases List.mem_cons.1 hy with eq | hy
        · subst y; omega
        · have := (ahead y hy).1; omega
      · exact past r ((word_written cb b vy _).2 word)
    · intro y hy r hr mem
      rcases List.mem_append.1 mem with old | new
      · exact fresh y (List.mem_cons_of_mem _ hy) r hr old
      · exact separate y hy r new hr
    · intro y vy
      rcases cover y vy with hy | old
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr fun r h => List.mem_append_right _ h
        · exact .inl hy
      · exact .inr fun r h => List.mem_append_left _ (old r h)

/-- The production layout works at every positive image length. -/
theorem tree_order : TreeOrder := by
  intro len cb b pos _ hcb
  rw [← emit_schedule]
  refine ⟨⟨order_jobs hcb _ _ (fun _ h => valid_job h) (sorted_jobs len)
    (by simp) (fun _ h => .inl (scheduled h)), ?_⟩, ?_⟩
  · intro ins h r hr ext
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 h
    rcases ready_bound ((job_spec cb b (valid_job hx)).2 r hr) with base | region
    · exact base
    · omega
  · have root : TreeNode (chunkCount len) 0 (chunkCount len) := by
      have lo : 1 ≤ chunkCount len := by unfold chunkCount; omega
      refine ⟨lo, by omega, ?_⟩
      by_cases one : chunkCount len = 1
      · exact .inl one
      · right; right; rw [rightSpine, dif_neg (by omega)]; exact List.mem_cons_self
    exact fun r h => ready_bound (loc_reads (node_ready cb b root) r h)

/-- The closed order provides the witness required by term completeness. -/
theorem tree_fill : TreeFill := treeFill_of_order tree_order

#assert_std_axioms tree_order tree_fill
end PanZk.Solana.ArxFill
