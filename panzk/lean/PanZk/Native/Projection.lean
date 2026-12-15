/-!
# Projecting a single-assignment schedule

A step computes one word from its explicit operands. Internal recurrences
are part of the pure operator. The Rust evaluator uses a bitmap for the
set of demanded words and partitions each stage in place. This list model
proves what those operations must preserve. It does not assume that an
unused constraint is true or that witness generation is a verifier.
-/
namespace PanZk.Native.Projection

abbrev State := Nat → UInt64

structure Step where
  dst : Nat
  src : List Nat
  op : List UInt64 → UInt64

def Step.apply (s : Step) (x : State) : State :=
  fun i => if i = s.dst then s.op (s.src.map x) else x i

def run (ss : List Step) (x : State) : State :=
  ss.foldl (fun st s => s.apply st) x

def ordered (ss : List Step) : Prop :=
  ss.Pairwise fun a b => a.dst ≠ b.dst ∧ b.dst ∉ a.src

def mark (roots : List Nat) : List Step → List Nat
  | [] => roots
  | s :: ss =>
    let live := mark roots ss
    if s.dst ∈ live then s.src ++ live else live

def Closed (live : List Nat) (ss : List Step) : Prop :=
  ∀ s ∈ ss, s.dst ∈ live → ∀ w ∈ s.src, w ∈ live

theorem marked (roots : List Nat) (ss : List Step) (h : ordered ss) :
    roots ⊆ mark roots ss ∧ Closed (mark roots ss) ss := by
  induction ss with
  | nil => simp [mark, Closed]
  | cons a ss ih =>
    obtain ⟨sep, ord⟩ := List.pairwise_cons.mp h
    obtain ⟨sub, cl⟩ := ih ord
    rw [mark]
    dsimp only
    split
    · constructor
      · exact fun _ hw => List.mem_append_right _ (sub hw)
      intro b hb dst i hi
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_append_left _ hi
      · have d := (List.mem_append.mp dst).resolve_left (sep b hb).2
        exact List.mem_append_right _ (cl b hb d i hi)
    · rename_i dead
      refine ⟨sub, ?_⟩
      intro b hb dst
      rcases List.mem_cons.mp hb with rfl | hb
      · contradiction
      · exact cl b hb dst

def active (live : List Nat) (s : Step) : Bool := live.contains s.dst

private theorem commute (a b : Step) (x : State) (ne : a.dst ≠ b.dst)
    (ha : b.dst ∉ a.src) (hb : a.dst ∉ b.src) :
    b.apply (a.apply x) = a.apply (b.apply x) := by
  have unchanged (s : Step) (ws : List Nat) (h : s.dst ∉ ws) :
      ws.map (s.apply x) = ws.map x := by
    apply List.map_congr_left
    intro i hi
    simp [Step.apply, show i ≠ s.dst from fun he => h (he ▸ hi)]
  funext i
  simp only [Step.apply, unchanged a b.src hb, unchanged b a.src ha]
  split <;> split <;> grind

private theorem move (a : Step) (ss : List Step) (x : State)
    (sep : ∀ b ∈ ss, a.dst ≠ b.dst ∧ b.dst ∉ a.src ∧ a.dst ∉ b.src) :
    run ss (a.apply x) = a.apply (run ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons b ss ih =>
    obtain ⟨ne, ha, hb⟩ := sep b (by simp)
    change run ss (b.apply (a.apply x)) = a.apply (run ss (b.apply x))
    rw [commute a b x ne ha hb]
    exact ih _ (fun c hc => sep c (List.mem_cons_of_mem _ hc))

/-- Moving all proof-only steps to the end of a stage preserves every word. -/
theorem partition_exact (live : List Nat) (ss : List Step) (x : State)
    (ord : ordered ss) (cl : Closed live ss) :
    run (ss.filter (fun s => !active live s)) (run (ss.filter (active live)) x) = run ss x := by
  induction ss generalizing x with
  | nil => rfl
  | cons a ss ih =>
    obtain ⟨sep, ord⟩ := List.pairwise_cons.mp ord
    have tail := fun y => ih y ord (fun s hs => cl s (List.mem_cons_of_mem _ hs))
    by_cases h : active live a = true
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact tail (a.apply x)
    · have disj : ∀ b ∈ ss.filter (active live),
          a.dst ≠ b.dst ∧ b.dst ∉ a.src ∧ a.dst ∉ b.src := by
        intro b hb
        obtain ⟨mem, on⟩ := List.mem_filter.mp hb
        have liveB : b.dst ∈ live := by simpa [active] using on
        refine ⟨(sep b mem).1, (sep b mem).2, fun bad => h ?_⟩
        simpa [active] using cl b (List.mem_cons_of_mem _ mem) liveB a.dst bad
      have off : active live a = false := by simp [h]
      simp only [List.filter_cons, off, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have eq := tail (a.apply x)
      rw [move a _ x disj] at eq
      exact eq

/-- The prefix alone computes all observable words. -/
theorem execution_exact (live : List Nat) (ss : List Step) (x : State)
    (ord : ordered ss) (cl : Closed live ss) (i : Nat) (hi : i ∈ live) :
    run (ss.filter (active live)) x i = run ss x i := by
  rw [← partition_exact live ss x ord cl]
  suffices ∀ (ys : List Step) (y : State), (∀ s ∈ ys, i ≠ s.dst) → y i = run ys y i by
    apply this
    intro s hs eq
    have off := (List.mem_filter.mp hs).2
    simp [active, ← eq, hi] at off
  intro ys
  induction ys with
  | nil => exact fun _ _ => rfl
  | cons s ys ih =>
    intro y h
    have same : s.apply y i = y i := by simp [Step.apply, h s (by simp)]
    exact same.symm.trans (ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- Project a stage with a demanded set that includes all later effects
and return words. Demand can be propagated from the end of a whole region
and restricted to any ordered sublist via the closure premise above. -/
theorem project (roots : List Nat) (ss : List Step) (x : State) (ord : ordered ss) :
    let live := mark roots ss
    let out := run (ss.filter (active live)) x
    (∀ i ∈ roots, out i = run ss x i) ∧
      run (ss.filter (fun s => !active live s)) out = run ss x := by
  obtain ⟨sub, cl⟩ := marked roots ss ord
  exact ⟨fun i hi => execution_exact _ ss x ord cl i (sub hi), partition_exact _ ss x ord cl⟩


end PanZk.Native.Projection
