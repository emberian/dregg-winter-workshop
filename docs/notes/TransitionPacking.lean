import TransitionSheetpan

/-!
# Exact packing of registered transitions

A logical path can be cut at every block boundary and realized by padded
physical batches, even with aliased ports and existential advice. In
particular, two registrations implementing the same application relation
may use different circuits, widths and numbers of live lanes. At any
common whole-block count they admit the same endpoints.

This concerns the relation checked by the chain extractor. Constructing
receipts additionally requires prover completeness and fitting headers.
-/

namespace TransitionSheetpan

open RecursiveContinuity PanZk.Zkvm.StraightlineIvcReduction

set_option autoImplicit false

variable (p : Program) {a b : State}

private theorem step_lane (edge : Step p a b) :
    ∃ l : Lane p.scale, LaneSat p (laneWords l) ∧ before p l = a ∧ after p l = b := by
  obtain ⟨w, sat, rfl, rfl⟩ := edge
  let l : Lane p.scale := fun i => w i.val
  have agree : ∀ i < p.circuit.numWords, laneWords l i = w i := by
    intro i hi
    simp [laneWords, Nat.lt_of_lt_of_le hi p.size, l]
  exact ⟨l, ⟨(padded_exact p l _ (fun _ _ => rfl)).mp ((padded_exact p l w agree).mpr sat.1),
    hash_congr p (fun i h => (agree i h).symm) sat.2⟩,
    funext fun i => agree _ (p.inputs i).isLt, funext fun i => agree _ (p.outputs i).isLt⟩

/-- Index the witnesses of the given path in execution order. -/
private theorem run_lanes {n : Nat} (run : Run (Step p) n a b) :
    ∃ f : Nat → Lane p.scale, 0 < n ∧
      (∀ i, i < n → LaneSat p (laneWords (f i))) ∧
      before p (f 0) = a ∧
      (∀ i, i+1 < n → after p (f i) = before p (f (i+1))) ∧
      after p (f (n-1)) = b := by
  induction run with
  | first edge =>
    obtain ⟨l, sat, start, finish⟩ := step_lane p edge
    exact ⟨fun _ => l, by decide, fun _ _ => sat, start, by intros; omega, finish⟩
  | @more n a mid b _ edge ih =>
    obtain ⟨f, pos, valid, start, links, finish⟩ := ih
    obtain ⟨l, sat, left, right⟩ := step_lane p edge
    refine ⟨fun i => if i < n then f i else l, by omega, ?_, by simpa [pos] using start, ?_, by simpa using right⟩
    · intro i _
      dsimp only
      split
      · exact valid i (by assumption)
      · exact sat
    · intro i hi
      simp only [show i < n by omega, ↓reduceIte]
      split
      · exact links i (by assumption)
      · rw [show i = n-1 by omega, finish, left]

/-- The converse of block_run, with inactive lanes filled from lane zero. -/
theorem run_block (run : Run (Step p) p.k a b) : Block p a b := by
  obtain ⟨f, pos, valid, start, links, finish⟩ := run_lanes p run
  let live : Fin p.k → Lane p.scale := fun i => f i.val
  obtain ⟨rows, eq⟩ := fill_valid p live (fun i => valid i i.isLt)
  refine ⟨_, rows, ?_⟩
  have bound := p.bound
  constructor
  · exact (congrArg (before p) (eq ⟨0, pos⟩)).trans start
  · intro i hi
    exact (congrArg (after p) (eq ⟨i, by omega⟩)).trans
      ((links i hi).trans (congrArg (before p) (eq ⟨i+1, hi⟩)).symm)
  · exact (congrArg (after p) (eq ⟨p.k-1, by omega⟩)).trans finish

private theorem cut {step : State → State → Prop} {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (run : Run step (m+n) a b) :
    ∃ mid, Run step m a mid ∧ Run step n mid b := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_succ] at run
    generalize h : Nat.succ (m+n) = len at run
    cases run with
    | first => omega
    | more prior edge =>
      simp only [Nat.succ.injEq] at h
      subst_vars
      cases n with
      | zero => exact ⟨_, prior, .first edge⟩
      | succ n =>
        obtain ⟨mid, left, right⟩ := ih (by omega) prior
        exact ⟨mid, left, .more right edge⟩

theorem packing_exact (height : Nat) :
    (∃ ss, ValidChain (blockOk p) a b height ss) ↔
    Run (Step p) (p.k * (height+1)) a b := by
  classical
  constructor
  · rintro ⟨ss, chain⟩
    exact chain_run p (Nat.succ_pos _) chain
  · intro run
    induction height generalizing b with
    | zero =>
      rw [Nat.mul_one] at run
      exact ⟨[a,b], rfl, rfl, rfl, (block_iff p a b).mpr (run_block p run), trivial⟩
    | succ h ih =>
      rw [Nat.mul_succ] at run
      obtain ⟨mid, prior, last⟩ := cut (Nat.mul_pos p.pos (Nat.succ_pos h)) p.pos run
      obtain ⟨ss, size, start, finish, ok⟩ := ih prior
      refine ⟨ss ++ [b], by simp [size], ?_, by simp,
        chainOk_append _ _ _ _ ok finish ((block_iff p _ _).mpr (run_block p last))⟩
      cases ss <;> simp_all

variable {app : State → State → Prop} {rounds : Nat}

/-- Soundness needs only the forward direction of the per-lane specification. -/
theorem application_run (sound : ∀ x y, Step p x y → Run app rounds x y)
    {n : Nat} (run : Run (Step p) n a b) : Run app (rounds * n) a b := by
  have join {x y z : State} {i j : Nat} (l : Run app i x y) (r : Run app j y z) :
      Run app (i+j) x z := by
    induction r with
    | first edge => exact .more l edge
    | more _ edge ih => exact .more (ih l) edge
  induction run with
  | first edge => rw [Nat.mul_one]; exact sound _ _ edge
  | more _ edge ih => rw [Nat.mul_succ]; exact join ih (sound _ _ edge)

/-- A local equivalence for one WPRG suffices to characterize the whole
chain in units of application rounds, including composition inside a lane. -/
theorem application_exact (pos : 0 < rounds)
    (spec : ∀ x y, Step p x y ↔ Run app rounds x y) (height : Nat) :
    (∃ ss, ValidChain (blockOk p) a b height ss) ↔
    Run app (rounds * (p.k * (height+1))) a b := by
  rw [packing_exact]
  refine ⟨application_run p (fun x y => (spec x y).mp), ?_⟩
  have hn := Nat.mul_pos p.pos (Nat.succ_pos height)
  generalize p.k * (height+1) = n at hn ⊢
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    intro run
    cases n with
    | zero =>
      rw [Nat.mul_one] at run
      exact .first ((spec _ _).mpr run)
    | succ n =>
      rw [Nat.mul_succ] at run
      obtain ⟨mid, prior, last⟩ := cut (Nat.mul_pos pos (Nat.succ_pos n)) pos run
      exact .more (ih (Nat.succ_pos n) prior) ((spec _ _).mpr last)

/-- Equal application work admits the same endpoints under either key's
relation. A receipt itself stays bound to its original registration. -/
theorem repack (q : Program) {s h j : Nat} (pr : 0 < rounds) (ps : 0 < s)
    (left : ∀ x y, Step p x y ↔ Run app rounds x y)
    (right : ∀ x y, Step q x y ↔ Run app s x y)
    (same : rounds * (p.k * (h+1)) = s * (q.k * (j+1))) :
    (∃ ss, ValidChain (blockOk p) a b h ss) ↔
    (∃ ss, ValidChain (blockOk q) a b j ss) := by
  rw [application_exact p pr left, application_exact q ps right, same]

open PanZk.Zkvm PanZk.Zkvm.SheetpanStepSound Dsig.Spine

/-- Transfer the fixed-log extractor to application units without assuming
the converse specification, uniqueness of advice, or completeness. -/
theorem application_sound {D : Type} [DecidableEq D]
    {pcs : ScopedSheetpan.Pcs State D} {log : ScopedSheetpan.Log State D}
    {coin : SheetpanCoin} {vk root : D} {base height steps total : Nat}
    (sound : ∀ x y, Step p x y → Run app rounds x y)
    (Xof : List Nat → D) (consistent : LogConsistentWithXof Xof log)
    (lower : Lowering p pcs log coin vk a base)
    (pins : Counts p steps height total)
    (ok : ScopedSheetpan.Accepts pcs coin vk a b height root) :
    Run app (rounds * steps) a b ∨
    Nonempty (FramedXofCollision Xof (loggedInputs log)) ∨
    ∃ j c r, j ≤ height ∧ ScopedSheetpan.Bad pcs (fun _ _ _ => False) log coin vk a j c r := by
  classical
  rcases knowledge_sound p Xof consistent lower pins ok with ⟨_, run⟩ | exception
  · exact Or.inl (application_run p sound run)
  · exact Or.inr exception

#assert_std_axioms application_sound
#assert_std_axioms run_block
#assert_std_axioms packing_exact
#assert_std_axioms application_run
#assert_std_axioms application_exact
#assert_std_axioms repack

end TransitionSheetpan
