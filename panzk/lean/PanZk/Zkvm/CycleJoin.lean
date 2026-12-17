import PanZk.Zkvm.CycleBase

/-! # The `join` and `shared` fields of `CycleSound.Residual`, for the registered Join keys

A tree registration has two Join keys over one join program: the Join key
(`Gate::Join`, two children, one application) and the shared-opening Join
key (`Gate::Shared`, `fan` children, `fan - 1` applications). Each table of
either key carries the work piece `Work.template` at `reg c p hs true y`
(installed by `work::join`, `y.copies` one less than the children) and the
size and kind gate `CycleCounter.fanGate fan own` (loaded from the Lean
`WPRG` by `cycle_key.rs`). This file reads the statement of such a table
as `CycleSound` does and proves the `join` and `shared` fields of
`Residual` for the experiment whose Join shells are those tables:

* `JoinKey`: a Join key's registration; `JoinKey.Holds perm j seg x g`: the
  work piece holds over the segments `seg` (local `0` work, `1` tree,
  `2 + i` child `i`'s unified segment) with statement words `x`, the gate's
  rows hold on its trace `g`, and the gate's size words are the children's
  pinned size words and the statement's;
* `joinShell perm j Bind`: the statement of such a table, with children
  `cs` whose frames and sizes are the ones their pins hold, and `Bind` of
  the tape, the anchor, the children and the carry: what the rows not yet
  lowered to Lean pieces give (below);
* `fan_sound`: every such shell has `fan` children, the size conjunct and
  `Comb J G (cs.map Child.frame) f` at `J := Hashed.Relation … (l ++ r)`,
  `G := joinDigest perm` (`CycleWork.comb_sound`, `CycleCounter.fanGate_sound`);
* `join_field`, `shared_field`: exactly the types of `Residual.join` and
  `Residual.shared`, given `hbind`: that `Bind` gives the tape split, the
  line fold `Fan` and the child verifiers' `pending` (or the `pooled`
  opening). `tree` is the experiment of a tree registration with both
  keys; `tree_join` and `tree_shared` are its two fields.

What `Bind` stands for and who discharges `hbind`: the tape is the
children's coins stacked below the node's own (`stacked`, `drawn`) by the
transcript binding of the key's duplex (Fiat–Shamir); `Fan` by the line-fold
rows of `n` links and `n - 1` merges (`LineFold.Rows`, lowered by
`line_gate.rs`; its Lean template is in progress in `Dsig.Sheetpan.LineSound`);
`pending` by the in-circuit child verifiers, and `pooled` by the shared
opening (`Dsig.Sheetpan.ForestSound` for its forest rows). Besides `hbind`,
the field theorems assume what `base_field` assumes: that an accepted
receipt has such a table (knowledge soundness of the Slab proof and
Fiat–Shamir), that the Keccak coprocessor computes `perm`, and that the Rust
key installs these pieces at these parameters; and `hsize`, the gate's size
links, which `cycle.rs` writes by hand (not a Lean piece).
-/

namespace PanZk.Zkvm.CycleJoin

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.CycleBase PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleLanes (HashPort Hashed)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.WorkSound
open PanZk.Zkvm.WordCompile (WordCircuit)

set_option autoImplicit false

/-- What a Join key registers besides the parts every key shares: the join
    program `c` under ports `p` (two states in, one out) with hash ports
    `hs`, the work layout `y` (`y.copies` applications, one less than the
    children), the gate's own kind word `own` (2 for the Join key, 3 for
    the shared-opening one) and the statement position `sizeAt` of the five
    size words, the same in the node's statement and in every child's. -/
structure JoinKey where
  c : WordCircuit
  p : Ports
  hs : List HashPort
  y : Layout
  own : Word
  sizeAt : Nat

namespace JoinKey
variable (j : JoinKey)

/-- The children of a node: one more than the applications. -/
def fan : Nat := j.y.copies + 1

/-- The work piece of the key (`work::join`). -/
def work : Piece := Work.template.piece (reg j.c j.p j.hs true j.y).params

/-- Child `i`'s frame, read from its pins. -/
def frameOf (seg : Nat → Seg) (i : Nat) : Frame :=
  pinFrame (seg (2 + i)) j.y.pinWord j.y.pos j.p.stateOut.length j.p.pub.length j.y.pad

/-- Child `i`'s size, read from its pins. -/
def countAt (seg : Nat → Seg) (i : Nat) : Counter :=
  fun m => word (seg (2 + i) (pinAt j.y.pinWord (j.sizeAt + m.val)))

/-- A table on which the Join key's pieces hold: the work piece over `seg`
    with statement words `x` (`StructuredWordCo`, `StructuredLinkCo`, the
    Keccak coprocessor, the statement binding), the gate's rows on its trace
    `g` (`StructuredWordCo` over the rows `cycle_key.rs` loads from the
    Lean `WPRG`), and the gate's size words: child `i`'s are its pinned
    size words and the new size is the statement's (`cycle.rs`). -/
def Holds (perm : List UInt64 → List UInt64) (seg : Nat → Seg) (x : Nat → UInt64) (g : Nat → Word) :
    Prop :=
  j.work.WordsHold ops seg ∧ j.work.Linked seg ∧ j.work.Permuted perm seg ∧ j.work.Published seg x ∧
  (fanGate j.fan j.own).Sat g ∧
  (∀ i < j.fan, ∀ m : Fin 5, g (fanSizeWord i + m.val) = j.countAt seg i m) ∧
  (∀ m : Fin 5, g (fanNewWord j.fan + m.val) = countOf x j.sizeAt m)

end JoinKey

/-- The Join shells of key `j`: the statement of a table on which its
    pieces hold, read as `Cycle::read` reads it, with children `cs` whose
    frames and sizes are the ones their pins hold, and `Bind tape a cs y`. -/
def joinShell {A : Type} (perm : List UInt64 → List UInt64) (j : JoinKey)
    (Bind : List E → A → List (Child ι) → Carry ι → Prop) :
    List E → A → Frame → Counter → Carry ι → Prop :=
  fun tape a f n y => ∃ (seg : Nat → Seg) (x : Nat → UInt64) (g : Nat → Word) (cs : List (Child ι)), j.Holds perm seg x g ∧
    cs.map Child.frame = (List.range j.fan).map (j.frameOf seg) ∧
    cs.map Child.count = (List.range j.fan).map (j.countAt seg) ∧
    f = statementFrame x j.y.pos j.p.stateOut.length j.p.pub.length j.y.pad ∧
    n = countOf x j.sizeAt ∧ Bind tape a cs y

/-- The join relation of a key: its program from the left state followed
    by the right, with its hash ports. -/
def JoinKey.J (perm : List UInt64 → List UInt64) (j : JoinKey) :
    List Word → List Word → List Word → List Word → Prop :=
  fun l r x t => Hashed.Relation (portHash perm) j.c j.p j.hs (l ++ r) x t

/-- **What a Join shell of a registered key states.** For every
    experiment whose shells under key digest `kd` are Join shells of `j`,
    every such shell has `fan` children, the new size is the sum of their
    sizes plus one per application, and the children's frames are joined
    into the statement's by `Comb (j.J perm) (joinDigest perm)`, with
    `Bind` of the tape, anchor, children and carry. `hmul`, `hs0`, `hlen`,
    `hports` are checked by `Program::join_from_lean_wprg`/`Program::new`,
    `hk` by `Program::repeated` and `work::join`. -/
theorem fan_sound (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (kd : Digest)
    (j : JoinKey) (Bind : List E → A → List (Child ι) → Carry ι → Prop)
    (hsh : ∀ tape a f n y, e.shell tape kd a f n y → joinShell perm j Bind tape a f n y)
    (hmul : j.c.mulRows = []) (hs0 : 0 < j.p.stateOut.length)
    (hlen : j.p.stateIn.length = 2 * j.p.stateOut.length)
    (hports : ∀ q ∈ j.hs, q.output.length ≤ 17) (hk : 0 < j.y.copies) :
    ∀ tape a f new out, e.shell tape kd a f new out →
      ∃ cs : List (Child ι), cs.length = j.fan ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (j.J perm) (joinDigest perm) (cs.map Child.frame) f ∧ Bind tape a cs out := by
  intro tape a f new out h
  obtain ⟨seg, x, g, cs, ⟨hW, hL, hP, hX, hG, hsz, hnew⟩, hfr, hct, rfl, rfl, hb⟩ := hsh _ _ _ _ _ h
  have hcs : cs.length = j.fan := by simpa using congrArg List.length hfr
  obtain ⟨comb, -⟩ := comb_sound perm j.c j.p j.hs j.y seg x hmul hk hs0 hlen hports hW hL hP hX
  refine ⟨cs, hcs, ?_, by rw [hfr]; exact comb, hb⟩
  have gs := (fanGate_sound j.fan (by simp only [JoinKey.fan]; omega) j.own g hG).2.1
  have e1 : (fun m : Fin 5 => g (fanNewWord j.fan + m.val)) = countOf x j.sizeAt := funext hnew
  have e3 : cs.map (fun c => value c.count) =
      (List.range j.fan).map fun i => value (fun m : Fin 5 => g (fanSizeWord i + m.val)) := by
    rw [show cs.map (fun c => value c.count) = (cs.map Child.count).map value by
      simp [List.map_map, Function.comp_def], hct, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply]
    rw [show (fun m : Fin 5 => g (fanSizeWord i + m.val)) = j.countAt seg i from
      funext (hsz i (List.mem_range.1 hi))]
  rw [e3, hcs, ← e1]
  exact gs

/-- The tape split, line fold and child verifiers of a Join over closed
    children, as `Residual.join` states them, for children `cs`. -/
def ClosedBound {A : Type} (e : Experiment A ι) (k : Keys ι) (pl : Play ι) (tape : List E) (a : A)
    (cs : List (Child ι)) (out : Carry ι) : Prop :=
  ∃ ss : List E, tape = ss.reverse ++ drawn (stacked [] cs) cs ∧ Fan k pl (stacked [] cs) cs ss out ∧
    ∀ q ∈ placed [] cs,
      e.pending q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry q.2.x q.2.w q.2.c

/-- The tape split, line fold and pooled opening of a shared-opening Join,
    as `Residual.shared` states them, for children `cs`. -/
def SharedBound {A : Type} (e : Experiment A ι) (k : Keys ι) (pl : Play ι) (tape : List E) (a : A)
    (cs : List (Child ι)) (out : Carry ι) : Prop :=
  ∃ ss : List E, tape = ss.reverse ++ drawn (stacked [] cs) cs ∧ Fan k pl (stacked [] cs) cs ss out ∧
    e.pooled ((placed [] cs).map (Child.pending k)) a

/-- **`Residual.join` for a registered Join key.** For every experiment
    whose shells under `k.join` are Join shells of `j` with `j.fan` the
    closed arity: the `join` field, with exactly its type. `hfan` is the
    registration (the key's children are `k.fan .closed`); `hbind` is what
    the rows not yet lowered give of `Bind` (module docstring: transcript
    binding, `LineFold.Rows`, the child verifiers); the rest as in
    `fan_sound`. -/
theorem join_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι)
    (pl : Play ι) (j : JoinKey) (Bind : List E → A → List (Child ι) → Carry ι → Prop)
    (hsh : ∀ tape a f n y, e.shell tape k.join a f n y → joinShell perm j Bind tape a f n y)
    (hfan : k.fan .closed = j.fan)
    (hbind : ∀ tape a cs out, Bind tape a cs out → ClosedBound e k pl tape a cs out)
    (hmul : j.c.mulRows = []) (hs0 : 0 < j.p.stateOut.length)
    (hlen : j.p.stateIn.length = 2 * j.p.stateOut.length)
    (hports : ∀ q ∈ j.hs, q.output.length ≤ 17) (hk : 0 < j.y.copies) :
    ∀ tape a f new out, e.shell tape k.join a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .closed ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k pl (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (j.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        ∀ q ∈ placed [] cs,
          e.pending q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry q.2.x q.2.w q.2.c := by
  intro tape a f new out h
  obtain ⟨cs, hcs, hsize, comb, hb⟩ := fan_sound perm e k.join j Bind hsh hmul hs0 hlen hports hk _ _ _ _ _ h
  obtain ⟨ss, htape, hfanf, hpend⟩ := hbind _ _ _ _ hb
  exact ⟨cs, ss, hcs.trans hfan.symm, htape, hfanf, hsize, comb, hpend⟩

/-- **`Residual.shared` for a registered shared-opening Join key.** As
    `join_field`, for the shells under `k.shared` and the shared arity,
    with `pooled` in place of each child's `pending`. -/
theorem shared_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι)
    (pl : Play ι) (j : JoinKey) (Bind : List E → A → List (Child ι) → Carry ι → Prop)
    (hsh : ∀ tape a f n y, e.shell tape k.shared a f n y → joinShell perm j Bind tape a f n y)
    (hfan : k.fan .shared = j.fan)
    (hbind : ∀ tape a cs out, Bind tape a cs out → SharedBound e k pl tape a cs out)
    (hmul : j.c.mulRows = []) (hs0 : 0 < j.p.stateOut.length)
    (hlen : j.p.stateIn.length = 2 * j.p.stateOut.length)
    (hports : ∀ q ∈ j.hs, q.output.length ≤ 17) (hk : 0 < j.y.copies) :
    ∀ tape a f new out, e.shell tape k.shared a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .shared ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k pl (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (j.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        e.pooled ((placed [] cs).map (Child.pending k)) a := by
  intro tape a f new out h
  obtain ⟨cs, hcs, hsize, comb, hb⟩ := fan_sound perm e k.shared j Bind hsh hmul hs0 hlen hports hk _ _ _ _ _ h
  obtain ⟨ss, htape, hfanf, hpool⟩ := hbind _ _ _ _ hb
  exact ⟨cs, ss, hcs.trans hfan.symm, htape, hfanf, hsize, comb, hpool⟩

/-- The experiment of a tree registration: its shells under `k.join` are
    the Join shells of `j2` and under `k.shared` those of `j4`; under any
    other digest, `e`'s. -/
def tree {A : Type} (e : Experiment A ι) (k : Keys ι)
    (sh2 sh4 : List E → A → Frame → Counter → Carry ι → Prop) : Experiment A ι :=
  { e with
    shell := fun tape d a f n y =>
      (d = k.join ∧ sh2 tape a f n y) ∨ (d = k.shared ∧ sh4 tape a f n y) ∨
        (d ≠ k.join ∧ d ≠ k.shared ∧ e.shell tape d a f n y) }

/-- The two Join keys of a tree registration over one join program: the
    Join key `j2` (two children, one application) and the shared-opening
    key `j4` (`fan` children), the same program, ports and hash ports. -/
structure Tree where
  j2 : JoinKey
  j4 : JoinKey
  same_c : j4.c = j2.c
  same_p : j4.p = j2.p
  same_hs : j4.hs = j2.hs

section tree
variable (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι) (pl : Play ι)
  (t : Tree) (B2 B4 : List E → A → List (Child ι) → Carry ι → Prop)

/-- The experiment of a tree registration with Join keys `t`. -/
abbrev Tree.experiment : Experiment A ι := tree e k (joinShell perm t.j2 B2) (joinShell perm t.j4 B4)

/-- **`Residual.join` of a tree registration.** `join_field` for its Join
    key `t.j2`. `hne`: the Join and Shared key digests differ (they select
    different keys, `Keys.digest`); `h2`: the registered arity; `hb2`: as
    `hbind` in `join_field`; the rest as in `fan_sound`. -/
theorem tree_join (hne : k.join ≠ k.shared) (h2 : k.fan .closed = t.j2.fan)
    (hb2 : ∀ tape a cs out, B2 tape a cs out →
      ClosedBound (Tree.experiment perm e k t B2 B4) k pl tape a cs out)
    (hmul : t.j2.c.mulRows = []) (hs0 : 0 < t.j2.p.stateOut.length)
    (hlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length)
    (hports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17) (hk2 : 0 < t.j2.y.copies) :
    ∀ tape a f new out, (Tree.experiment perm e k t B2 B4).shell tape k.join a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .closed ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k pl (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (t.j2.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        ∀ q ∈ placed [] cs, (Tree.experiment perm e k t B2 B4).pending q.1 (k.digest q.2.kind) a
          q.2.frame q.2.count q.2.carry q.2.x q.2.w q.2.c := by
  refine join_field perm _ k pl t.j2 B2 ?_ h2 hb2 hmul hs0 hlen hports hk2
  rintro tape a f n y (⟨-, hs⟩ | ⟨he, -⟩ | ⟨hn, -⟩)
  · exact hs
  · exact absurd he hne
  · exact absurd rfl hn

/-- **`Residual.shared` of a tree registration.** `shared_field` for its
    shared-opening key `t.j4`, stated with the Join key's relation
    `t.j2.J perm` (one program, `Tree.same_*`). Hypotheses as in
    `tree_join`, with `h4` the shared arity and `hb4` as `hbind` in
    `shared_field`. -/
theorem tree_shared (hne : k.join ≠ k.shared) (h4 : k.fan .shared = t.j4.fan)
    (hb4 : ∀ tape a cs out, B4 tape a cs out →
      SharedBound (Tree.experiment perm e k t B2 B4) k pl tape a cs out)
    (hmul : t.j2.c.mulRows = []) (hs0 : 0 < t.j2.p.stateOut.length)
    (hlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length)
    (hports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17) (hk4 : 0 < t.j4.y.copies) :
    ∀ tape a f new out, (Tree.experiment perm e k t B2 B4).shell tape k.shared a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .shared ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k pl (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (t.j2.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        (Tree.experiment perm e k t B2 B4).pooled ((placed [] cs).map (Child.pending k)) a := by
  have hJ : t.j4.J perm = t.j2.J perm := by unfold JoinKey.J; rw [t.same_c, t.same_p, t.same_hs]
  rw [← hJ]
  refine shared_field perm _ k pl t.j4 B4 ?_ h4 hb4 (by rw [t.same_c]; exact hmul)
    (by rw [t.same_p]; exact hs0) (by rw [t.same_p]; exact hlen) (by rw [t.same_hs]; exact hports) hk4
  rintro tape a f n y (⟨he, -⟩ | ⟨-, hs⟩ | ⟨-, hn, -⟩)
  · exact absurd he.symm hne
  · exact hs
  · exact absurd rfl hn

/-- The two theorems fill the `join` and `shared` fields of `Residual` for
    a tree registration's experiment: replacing those fields of any
    instance by them typechecks. -/
example {R : List Word → List Word → List Word → Prop} {L : Leaf} {H : Compress}
    (hne : k.join ≠ k.shared) (h2 : k.fan .closed = t.j2.fan) (h4 : k.fan .shared = t.j4.fan)
    (hb2 : ∀ tape a cs out, B2 tape a cs out →
      ClosedBound (Tree.experiment perm e k t B2 B4) k pl tape a cs out)
    (hb4 : ∀ tape a cs out, B4 tape a cs out →
      SharedBound (Tree.experiment perm e k t B2 B4) k pl tape a cs out)
    (hmul : t.j2.c.mulRows = []) (hs0 : 0 < t.j2.p.stateOut.length)
    (hlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length)
    (hports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17) (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies)
    (res : Residual R (t.j2.J perm) L H (joinDigest perm) k pl (Tree.experiment perm e k t B2 B4)) :
    Residual R (t.j2.J perm) L H (joinDigest perm) k pl (Tree.experiment perm e k t B2 B4) :=
  { res with
    join := tree_join perm e k pl t B2 B4 hne h2 hb2 hmul hs0 hlen hports hk2
    shared := tree_shared perm e k pl t B2 B4 hne h4 hb4 hmul hs0 hlen hports hk4 }

end tree

#assert_std_axioms fan_sound join_field shared_field tree_join tree_shared

end PanZk.Zkvm.CycleJoin
