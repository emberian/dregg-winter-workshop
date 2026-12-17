import PanZk.Zkvm.CycleSound

/-! # A step of several applications, registered over lanes

`Program::repeated` in `dsig-sheetpan/src/transition/prefix/work.rs`
registers one circuit `c` under ports `p` and a copy count `k`. Nothing is
unrolled: the registration is the triple, and lane `l` of the work segment
holds the whole trace of application `l`.

`Lanes.Step` says what such a Step key relates: every lane satisfies every
row and fixed word of `c`, each state-in word of a lane equals the
matching state-out word of the lane before, the first lane starts at the
child's state, the digest is extended once per lane from the child's
digest, and the statement carries the last lane's state and published
words and the last digest.

`step_iff` proves this equal to `Block (Hashed.Relation h c p hs) H k`: `k`
consecutive applications of the registered relation of one copy, with the
digest rolled over each. `Block.one` shows one copy is the Step statement
of `CycleSound`, and `Chain.executed` composes `n` such steps into `k * n`
applications.

A registration may also carry hash ports (`HashPort` of
`dsig-sheetpan/src/transition.rs`): output witness words that are the first
words of the TurboSHAKE12 sponge of the input witness words, any number of
each. `Hashed.Relation` is the registered relation with those equations,
for any function `h` in place of the squeezed sponge state, and `Hashed.relation_nil` shows it is `CycleSound.Relation` when
there are none.

`CycleWork.step_sound` proves that every table satisfying the work
template `work::step` installs (its word rows, links, Keccak instances and
statement words) satisfies `Lanes.Step` between the child's pinned frame
and the statement, with `h` the sponge and `H` the block chain.
-/
namespace PanZk.Zkvm.CycleLanes
open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.WordCompile (WordCircuit)
set_option autoImplicit false

/-- A registered hash port: the words at `output` are the first words of
    the image of the words at `input`. -/
structure HashPort where
  input : List Nat
  output : List Nat

/-- One trace satisfies a circuit, its fixed words and its hash ports. -/
def Hashed (h : List Word → List Word) (c : WordCircuit) (p : Ports) (hs : List HashPort)
    (w : Nat → Word) : Prop :=
  c.Sat w ∧ (∀ q ∈ p.fixed, w q.1 = q.2) ∧ ∀ q ∈ hs, q.output.map w = (h (q.input.map w)).take q.output.length

/-- The relation a Step key registers for a program with hash ports. -/
def Hashed.Relation (h : List Word → List Word) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (s x t : List Word) : Prop :=
  ∃ w : Nat → Word, Hashed h c p hs w ∧
    p.stateIn.map w = s ∧ p.pub.map w = x ∧ p.stateOut.map w = t

theorem Hashed.relation_nil (h : List Word → List Word) (c : WordCircuit) (p : Ports)
    (s x t : List Word) :
    Hashed.Relation h c p [] s x t ↔ CycleSound.Relation c p s x t := by
  simp [Hashed.Relation, Hashed, CycleSound.Relation, and_assoc]

/-- A registration of `copies` applications of `circuit` under `ports`
    and `hashes`. -/
structure Lanes where
  circuit : WordCircuit
  ports : Ports
  hashes : List HashPort
  copies : Nat

/-- The lane region: `w l` is the trace in lane `l`. One shifted row per
    state word ties a lane to its predecessor. -/
def Lanes.Sat (h : List Word → List Word) (L : Lanes) (w : Nat → Nat → Word) : Prop :=
  (∀ l < L.copies, Hashed h L.circuit L.ports L.hashes (w l)) ∧
  ∀ l, l + 1 < L.copies →
    ∀ q ∈ L.ports.stateIn.zip L.ports.stateOut, w (l + 1) q.1 = w l q.2

/-- The Step statement between the child's frame `g` and the new frame
    `f`. `d l` is the digest entering lane `l`. -/
def Lanes.Step (h : List Word → List Word) (L : Lanes) (H : Compress) (g f : Frame) : Prop :=
  ∃ (w : Nat → Nat → Word) (d : Nat → Hash),
    L.Sat h w ∧ L.ports.stateIn.map (w 0) = g.state ∧ d 0 = g.digest ∧
    (∀ l < L.copies,
      d (l + 1) = H (d l) (L.ports.pub.map (w l)) (L.ports.stateOut.map (w l))) ∧
    f.state = L.ports.stateOut.map (w (L.copies - 1)) ∧
    f.pub = L.ports.pub.map (w (L.copies - 1)) ∧
    f.digest = d L.copies

/-- The rolling digest continued from `d`. Most recent entry first. -/
def rollingFrom (H : Compress) (d : Hash) : List Entry → Hash
  | [] => d
  | e :: es => H (rollingFrom H d es) e.pub e.after

theorem rollingFrom_zero (H : Compress) (es : List Entry) :
    rollingFrom H (fun _ => 0) es = rolling H es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show H (rollingFrom H (fun _ => 0) es) e.pub e.after = H (rolling H es) e.pub e.after
    rw [ih]

theorem rollingFrom_append (H : Compress) (d : Hash) (xs ys : List Entry) :
    rollingFrom H d (xs ++ ys) = rollingFrom H (rollingFrom H d ys) xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [rollingFrom, ih]

/-- `k` applications of `R` from `g` to `f`, each extending the digest,
    the statement publishing the words of the last. -/
def Block (R : List Word → List Word → List Word → Prop) (H : Compress) (k : Nat)
    (g f : Frame) : Prop :=
  ∃ es : List Entry, es.length = k ∧ Executed R g.state es f.state ∧
    rollingFrom H g.digest es = f.digest ∧ es.head?.map (·.pub) = some f.pub

private theorem single {R : List Word → List Word → List Word → Prop} {s t : List Word}
    {es : List Entry} (run : Executed R s es t) (len : es.length = 1) :
    ∃ x, es = [⟨x, t⟩] ∧ R s x t := by
  cases run with
  | nil => simp at len
  | push pre rel =>
    cases pre with
    | nil => exact ⟨_, rfl, rel⟩
    | push _ _ => simp at len

/-- One copy is the Step statement of `CycleSound.Residual`. -/
theorem Block.one (R : List Word → List Word → List Word → Prop) (H : Compress)
    (g f : Frame) :
    Block R H 1 g f ↔ R g.state f.pub f.state ∧ H g.digest f.pub f.state = f.digest := by
  constructor
  · rintro ⟨es, len, run, dig, hd⟩
    obtain ⟨x, rfl, rel⟩ := single run len
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hd
    subst hd
    exact ⟨rel, dig⟩
  · rintro ⟨rel, dig⟩
    exact ⟨[⟨f.pub, f.state⟩], rfl, .push .nil rel, dig, rfl⟩

private theorem zip_eq {α : Type} (a b : Nat → α) :
    ∀ xs ys : List Nat, xs.length = ys.length →
      ((∀ q ∈ xs.zip ys, a q.1 = b q.2) ↔ xs.map a = ys.map b)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := zip_eq a b xs ys (by simpa using h)
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.map_cons,
      List.cons.injEq, ih]

section
variable (h : List Word → List Word) (L : Lanes) (H : Compress)

private def ent (w : Nat → Nat → Word) (l : Nat) : Entry :=
  ⟨L.ports.pub.map (w l), L.ports.stateOut.map (w l)⟩

/-- Entries of lanes `j-1, …, 0`. -/
private def hist (w : Nat → Nat → Word) : Nat → List Entry
  | 0 => []
  | j + 1 => ent L w j :: hist w j

private def after (w : Nat → Nat → Word) (s : List Word) : Nat → List Word
  | 0 => s
  | j + 1 => L.ports.stateOut.map (w j)

private theorem hist_length (w : Nat → Nat → Word) (j : Nat) : (hist L w j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [hist, ih]

private theorem hist_congr (w v : Nat → Nat → Word) (j : Nat) (h : ∀ l < j, w l = v l) :
    hist L w j = hist L v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [hist, ent, h j (Nat.lt_succ_self j)]
    rw [ih fun l hl => h l (Nat.lt_succ_of_lt hl)]

private theorem after_congr (w v : Nat → Nat → Word) (s : List Word) (j : Nat)
    (h : ∀ l < j, w l = v l) : after L w s j = after L v s j := by
  cases j with
  | zero => rfl
  | succ j => simp [after, h j (Nat.lt_succ_self j)]

/-- Every satisfying lane assignment is an execution, lane by lane. -/
private theorem lanes_run (len : L.ports.stateIn.length = L.ports.stateOut.length)
    (w : Nat → Nat → Word) (s : List Word) (sat : L.Sat h w)
    (first : L.ports.stateIn.map (w 0) = s) :
    ∀ j ≤ L.copies, Executed (Hashed.Relation h L.circuit L.ports L.hashes) s
      (hist L w j) (after L w s j) := by
  intro j
  induction j with
  | zero => intro _; exact .nil
  | succ j ih =>
    intro hj
    have lt : j < L.copies := hj
    refine .push (ih (Nat.le_of_lt lt)) ⟨w j, sat.1 j lt, ?_, rfl, rfl⟩
    cases j with
    | zero => exact first
    | succ i =>
      exact (zip_eq (w (i + 1)) (w i) _ _ len).1 (sat.2 i lt)

/-- Every execution has a lane assignment. -/
private theorem run_lanes {s t : List Word} {es : List Entry}
    (run : Executed (Hashed.Relation h L.circuit L.ports L.hashes) s es t) :
    ∃ w : Nat → Nat → Word,
      (∀ l < es.length, Hashed h L.circuit L.ports L.hashes (w l)) ∧
      (∀ l < es.length, L.ports.stateIn.map (w l) = after L w s l) ∧
      hist L w es.length = es ∧ after L w s es.length = t := by
  induction run with
  | nil => exact ⟨fun _ _ => 0, by simp, by simp, rfl, rfl⟩
  | @push es m t x _ rel ih =>
    obtain ⟨w, sat, chain, hh, ha⟩ := ih
    obtain ⟨v, vs, vi, vx, vt⟩ := rel
    let u : Nat → Nat → Word := fun l => if l = es.length then v else w l
    have same : ∀ l < es.length, u l = w l := fun l hl => by
      simp [u, Nat.ne_of_lt hl]
    have top : u es.length = v := by simp [u]
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hl) with lo | rfl
      · rw [same l lo]; exact sat l lo
      · rw [top]; exact vs
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hl) with lo | rfl
      · rw [same l lo, after_congr L u w s l fun i hi => same i (Nat.lt_trans hi lo)]
        exact chain l lo
      · rw [top, after_congr L u w s es.length same, ha]
        exact vi
    · show ent L u es.length :: hist L u es.length = _
      rw [hist_congr L u w es.length same, hh]
      simp [ent, top, vx, vt]
    · show L.ports.stateOut.map (u es.length) = t
      rw [top]; exact vt

/-- **A lane registration is `copies` applications of its circuit.** For
    ports with as many state-in as state-out words (which `Program::new`
    requires) and at least one copy, the Step statement of the lane
    registration holds between `g` and `f` exactly when `copies`
    consecutive applications of the registered relation lead from `g.state`
    to `f.state`, the digest is rolled over every one of them from
    `g.digest`, and `f.pub` is what the last application publishes. -/
theorem step_iff (len : L.ports.stateIn.length = L.ports.stateOut.length)
    (pos : 0 < L.copies) (g f : Frame) :
    L.Step h H g f ↔ Block (Hashed.Relation h L.circuit L.ports L.hashes) H L.copies g f := by
  obtain ⟨k, hk⟩ : ∃ k, L.copies = k + 1 := ⟨L.copies - 1, by omega⟩
  constructor
  · rintro ⟨w, d, sat, first, d0, dig, fs, fp, fd⟩
    have run := lanes_run h L len w g.state sat first L.copies (Nat.le_refl _)
    have roll : ∀ j ≤ L.copies, rollingFrom H g.digest (hist L w j) = d j := by
      intro j
      induction j with
      | zero => intro _; exact d0.symm
      | succ j ih =>
        intro hj
        simp only [hist, rollingFrom, ent, ih (Nat.le_of_lt hj)]
        exact (dig j hj).symm
    refine ⟨hist L w L.copies, hist_length L w _, ?_, ?_, ?_⟩
    · rw [fs]
      simpa [hk, after] using run
    · rw [fd]; exact roll _ (Nat.le_refl _)
    · rw [fp]; simp [hk, hist, ent]
  · rintro ⟨es, elen, run, dig, hd⟩
    obtain ⟨w, sat, chain, hh, ha⟩ := run_lanes h L run
    rw [elen] at sat chain hh ha
    refine ⟨w, fun j => rollingFrom H g.digest (hist L w j), ⟨sat, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro l hl
      have := chain (l + 1) hl
      exact (zip_eq (w (l + 1)) (w l) _ _ len).2 this
    · exact chain 0 pos
    · intro l _; rfl
    · rw [← ha]; simp [hk, after]
    · have : (hist L w L.copies).head?.map (·.pub) = some f.pub := by rw [hh]; exact hd
      simpa [hk, hist, ent] using this.symm
    · show f.digest = rollingFrom H g.digest (hist L w L.copies)
      rw [hh]; exact dig.symm

end

/-- `n` consecutive statements, oldest first. -/
inductive Chain (S : Frame → Frame → Prop) : Nat → Frame → Frame → Prop where
  | nil {g} : Chain S 0 g g
  | push {n g m f} : Chain S n g m → S m f → Chain S (n + 1) g f

private theorem Executed.append {R : List Word → List Word → List Word → Prop}
    {s m t : List Word} {xs ys : List Entry}
    (a : Executed R s ys m) (b : Executed R m xs t) : Executed R s (xs ++ ys) t := by
  induction b with
  | nil => exact a
  | push _ rel ih => exact .push ih rel

/-- `n` steps of `k` applications are `k * n` applications, with one
    rolling digest over all of them. -/
theorem Chain.executed {R : List Word → List Word → List Word → Prop} {H : Compress}
    {k n : Nat} {g f : Frame} (h : Chain (Block R H k) n g f) :
    ∃ es : List Entry, es.length = k * n ∧ Executed R g.state es f.state ∧
      rollingFrom H g.digest es = f.digest := by
  induction h with
  | nil => exact ⟨[], by simp, .nil, rfl⟩
  | @push n g m f _ step ih =>
    obtain ⟨ys, ylen, yrun, ydig⟩ := ih
    obtain ⟨xs, xlen, xrun, xdig, _⟩ := step
    refine ⟨xs ++ ys, ?_, Executed.append yrun xrun, ?_⟩
    · simp [xlen, ylen, Nat.mul_succ, Nat.add_comm]
    · rw [rollingFrom_append, ydig, xdig]

#assert_std_axioms rollingFrom_zero rollingFrom_append Block.one step_iff Chain.executed
#assert_std_axioms Hashed.relation_nil

end PanZk.Zkvm.CycleLanes
