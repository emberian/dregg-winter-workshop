import PanZk.Zkvm.CycleStep

/-! # The `join` and `shared` fields of `CycleSound.Residual`, for the registered Join keys

A tree registration has two Join keys over one join program: the Join key
(`Gate::Join`, closed children) and the shared-opening Join key
(`Gate::Shared`). A Join key with `n` children applies the program
`n - 1` times (`Work.template` at `y.copies = n - 1`, `work::join`). Its
table carries, besides the `n` child verifiers, these Lean pieces and
circuits:

* `Work.template` at `reg c p hs true y`: `CycleWork.comb_sound` states
  that the statement's frame is the left comb `Comb` of the children's
  pinned frames under the registered relation and `joinDigest perm`;
* the gate `CycleCounter.fanGate n own` over the counter segment
  (`cycle_key::build` lowers its `WPRG` row for row): `fanGate_sound`
  states each child's kind is 0 to 3 with its two bits in the slot's
  selector words and the digest it is verified under `pick4` of its kind,
  and the new size is the sum of the children's plus `n - 1`; with it
  `Line.Fixed` (`cycle_key::build`): the gate's Base digest words are the
  registered Base digest (`LineSound.fixed_words`);
* per child `i`, at its slot's segments: `Line.template` (the link's fold
  rows, `LineSound.eqs`), `Line.Bind` at the gate's slot `i`
  (`cycle::prepare`: kind, size and carry from the child's pins, selector
  coordinates; `LineSound.bound`, `flagged`) and `Line.Answers` (the
  proposed answers are the child verifier's; `LineSound.answered`);
* per merge `m < n - 1`, at its own line segment: `Line.template` (the
  merge's rows) and `Line.Merge` (its old claim is child 0's folded claim
  at `m = 0`, else merge `m - 1`'s, and its fresh claim child `m + 1`'s;
  `LineSound.merged`), both installed by `cycle::publish`;
* `Line.Publish` over the counter and the last merge's line
  (`cycle::publish`): the statement's kind, carried digests, size and
  carry are the gate's kind, carried digest words and new size and the
  last merge's folded claim (`LineSound.published`, `published_digests`).

A table on which they all hold is `JoinKey.Holds`. A Join shell
(`fanShell`) is, by definition, the statement of such a table (read as
`Cycle::read` reads it) on the tape `ss.reverse ++ drawn (stacked [] cs) cs`,
where the children `cs` are read from the table's cells (kind, frame, size
and carry from each child's pins, the fresh point, `b` and `t` from its
line, the proposed answers from its pin and claims segments) with their
own subtree coins, and `ss` are the merges' fold challenges; where the
strategy played, for each child on the tape after the coins of the
children before it, the fresh point with the proposed answers and the
fold of the pinned carry with the fresh claim, and for each merge the fold
of its two claims; and where the children's equations were recorded:
`pending` of each child on its own tape for the Join key (`joinShell`),
`pooled` of all of them for the shared-opening key (`sharedShell`). The
coins are drawn by the key's transcript after each child's statement,
fresh point, proposed answers and quotient, and after each merge's
quotient (`Fold::record`, `close`). Each child's equations are recorded
under the digest the gate selects for it (`JoinKey.pendingAt`), and the
statement carries the registration's digests (`CycleStep.carries`). That
an accepted Join receipt is such a shell is knowledge soundness of the
Slab proof under the key and Fiat–Shamir for its transcript, the
assumptions outside `Residual`.

`join_field` is `Residual.join` for the experiment `joined e k p perm j`
and `shared_field` is `Residual.shared` for `sharedd e k p perm j`: the
line folds `Links` and `Merges` (hence `Fan`), the size, `Comb`, and that
each child's frame, size, kind and carry are its pinned statement are
theorems about the emitted pieces above, and so is that the digest each
child is recorded under is `k.digest` of its kind (`CycleStep.select`);
the tape, the plays and `pending`/`pooled` are what the shells are.
`treeExp` is one experiment
with Base, Step, Join and shared-opening Join shells, and the last
`example` fills `base`, `step`, `join` and `shared` of `Residual` on it;
`resolve` and `resolve2` remain assumed.

Not covered here: that the child verifiers' equations hold at the pinned
statements, queried coordinates and proposed answers (what `pending` and
`pooled` record and `resolve`, `resolve2` consume).
-/

namespace PanZk.Zkvm.CycleJoin

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase (ι countOf ext5 carryOf)
open PanZk.Zkvm.CyclePieces (reading reading_lawful)
open PanZk.Zkvm.CycleStep (segsOf kindOf C_eq ext5_congr selector word_eq withShell withShell_other fixed carries
  selected select fixed_base carried)
open PanZk.Zkvm.CycleLanes (HashPort Hashed)
open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.WorkSound (pinAt)
open PanZk.Zkvm.WordCompile (WordCircuit)

set_option autoImplicit false

/-! ## Claims on a line segment -/

/-- Lane `l` of a line segment. -/
def lane (w : Seg) (l : Nat) : E := Dsig.Sheetpan.LineSound.C reading w l

/-- The claim at lanes `o + i` of a line segment: 222 coordinates, the mix
    and the value. -/
def claimAt (w : Seg) (o : Nat) : Carry ι := ⟨fun i => lane w (o + i.val), lane w (o + 222), lane w (o + 223)⟩

/-- The quotient's 80 coefficients. -/
def quot (w : Seg) : List E := (List.range 80).map fun i => lane w (Line.quot + i)

theorem quot_length (w : Seg) : (quot w).length = 80 := by simp [quot]

/-- The fold rows of `cycle.rs` at claim width 224 and quotient length 80. -/
def fold : Piece := Line.template.piece [224, 80]

/-- The links of a merge fold at claim width 224. -/
def merging : Piece := Line.Merge.template.piece [224]

theorem lane_eq (w : Seg) (l : Nat) : lane w l = ext5 w (8 * l) := C_eq w l

/-- Two lanes are equal when their five limbs are. -/
theorem lane_link {w v : Seg} {a b : Nat} (h : ∀ k < 5, w (8 * a + k) = v (8 * b + k)) : lane w a = lane v b := by
  rw [lane_eq, lane_eq]; exact ext5_congr h

/-- Two claims are equal when the limbs of their 224 lanes are. -/
theorem claim_link {w v : Seg} {a b : Nat} (h : ∀ j < 224, ∀ k < 5, w (8 * a + 8 * j + k) = v (8 * b + 8 * j + k)) :
    claimAt w a = claimAt v b := by
  have l : ∀ j < 224, lane w (a + j) = lane v (b + j) := fun j hj =>
    lane_link fun k hk => by rw [Nat.mul_add, Nat.mul_add]; exact h j hj k hk
  simp only [claimAt]
  congr 1
  · funext i; exact l i.val (by omega)
  · exact l 222 (by decide)
  · exact l 223 (by decide)

/-- A claim is the carry of statement words `x` from `p` when the limbs of
    its 224 lanes are those words. -/
theorem carry_link {w : Seg} {x : Nat → UInt64} {a p : Nat}
    (h : ∀ j < 224, ∀ k < 5, w (8 * a + 8 * j + k) = x (p + 5 * j + k)) : claimAt w a = carryOf x p := by
  have l : ∀ j < 224, lane w (a + j) = ext5 x (p + 5 * j) := fun j hj => by
    rw [lane_eq]; exact ext5_congr fun k hk => by rw [Nat.mul_add]; exact h j hj k hk
  simp only [claimAt, carryOf]
  congr 1
  · funext i; exact l i.val (by omega)
  · exact l 222 (by decide)
  · exact l 223 (by decide)

/-- **One fold's rows on its line.** For every table whose rows satisfy the
    fold piece on line segment `w`, the lanes of `w` satisfy `Rows` between
    its old, fresh and folded claims at its weight, correction, challenge,
    quotient, Horner lanes and interpolated answer. `h` is discharged by
    `RowSimdBinExtCo` on the key `line_gate::build` registers. -/
theorem fold_rows (w : Seg) (h : fold.Holds reading (segsOf [w])) :
    Rows (claimAt w Line.old) (claimAt w Line.fresh) (claimAt w Line.out) (lane w Line.weight) (lane w Line.corr)
      (lane w Line.chal) (quot w) (fun i => lane w (Line.horner + i)) (lane w Line.line) := by
  have eqs : Dsig.Sheetpan.LineSound.Eqs (lane w) 224 80 :=
    Dsig.Sheetpan.LineSound.eqs (ps := [224, 80]) reading_lawful (by decide) h
  refine ⟨eqs.given, fun j => eqs.coords j.val (by omega), eqs.coords 222 (by decide), eqs.answer, ?_, ?_, ?_⟩
  · rw [quot_length]; exact eqs.stop
  · intro i hi
    rw [quot_length] at hi
    simp only [quot, List.getElem_map, List.getElem_range]
    exact eqs.chain i hi
  · have := eqs.final
    simp only [Nat.reduceSub] at this
    show (lane w Line.chal + Dsig.BinField.sqIter (lane w Line.chal) 1) * lane w (Line.horner + 0) =
      lane w (Line.out + 223) + lane w Line.line
    rw [← this, Nat.add_zero]
    show (lane w Line.chal + lane w Line.chal * lane w Line.chal) * _ = _
    grind

/-- **A merge's rows.** For every table whose rows satisfy the fold piece on
    line segment `w`, `Rows` holds between its old, fresh and folded claims
    at weight the fresh claim's value and correction zero, the form of
    `Merges`: a merge projects no fresh query. `h` as in `fold_rows`. -/
theorem merge_rows (w : Seg) (h : fold.Holds reading (segsOf [w])) :
    Rows (claimAt w Line.old) (claimAt w Line.fresh) (claimAt w Line.out) (claimAt w Line.fresh).val 0
      (lane w Line.chal) (quot w) (fun i => lane w (Line.horner + i)) (lane w Line.line) := by
  have r := fold_rows w h
  refine ⟨?_, r.coords, r.proj, r.answer, r.stop, r.horner, r.final⟩
  have := reading_lawful.char2 (claimAt w Line.fresh).val
  grind

/-! ## Links and merges from their parts -/

section lists
variable {k : Keys ι} {play : Play ι}

/-- The links of children `ch 0, …, ch (n - 1)` from `past`, when each child
    `i` is a `Link` on the tape after the two coins of every child before it,
    with result `o i`. -/
theorem links_of (ch : Nat → Child ι) (o : Nat → Carry ι) :
    ∀ (n : Nat) (past : List E),
      (∀ i < n, CycleSound.Link k play (drawn past ((List.range i).map ch)) (ch i).b (ch i).t (ch i).kind (ch i).carry
        (o i) (ch i).x (ch i).w (ch i).c) →
      Links k play past ((List.range n).map ch) ((List.range n).map o) := by
  intro n
  induction n generalizing ch o with
  | zero => intro past _; exact .nil
  | succ n ih =>
    intro past h
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine .cons (h 0 (by omega)) ?_
    refine ih (ch ∘ Nat.succ) (o ∘ Nat.succ) _ fun i hi => ?_
    have := h (i + 1) (by omega)
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, drawn] at this
    exact this

/-- Each child of `ch 0, …, ch (n - 1)` placed on its tape: its own subtree
    coins above those of every child before it. -/
theorem placed_range (ch : Nat → Child ι) :
    ∀ (n : Nat) (before : List E), placed before ((List.range n).map ch) =
      (List.range n).map fun i => (stacked before ((List.range (i + 1)).map ch), ch i) := by
  intro n
  induction n generalizing ch with
  | zero => intro before; rfl
  | succ n ih =>
    intro before
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, placed]
    rw [ih (ch ∘ Nat.succ) ((ch 0).coins ++ before)]
    simp only [List.cons.injEq, List.map_inj_left, Function.comp_apply, Prod.mk.injEq, and_true]
    exact ⟨rfl, fun i _ => rfl⟩

/-- The merges of results `M 0, …, M (n - 1)` into the running result `R`,
    with coins `S`, from `tape`: each merge `m` is `Rows` from `R m` and
    `M m` to `R (m + 1)` played on the tape after the coins of the merges
    before it. -/
theorem merges_of (R M : Nat → Carry ι) (S : Nat → E) :
    ∀ (n : Nat) (tape : List E),
      (∀ m < n, ∃ (q : List E) (size : q.length = 80) (h : Nat → E) (sc : E),
        Rows (R m) (M m) (R (m + 1)) (M m).val 0 (S m) q h sc ∧
        play (((List.range m).map S).reverse ++ tape).reverse = .fold (R m) (M m) ⟨q⟩ size) →
      Merges play tape (R 0) ((List.range n).map M) ((List.range n).map S) (R n) := by
  intro n
  induction n generalizing R M S with
  | zero => intro tape _; exact .nil
  | succ n ih =>
    intro tape h
    obtain ⟨q, size, hh, sc, rows, fold⟩ := h 0 (by omega)
    simp only [List.range_zero, List.map_nil, List.reverse_nil, List.nil_append] at fold
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine .cons q size hh sc rows fold ?_
    refine ih (R ∘ Nat.succ) (M ∘ Nat.succ) (S ∘ Nat.succ) (S 0 :: tape) fun m hm => ?_
    obtain ⟨q, size, hh, sc, rows, fold⟩ := h (m + 1) (by omega)
    refine ⟨q, size, hh, sc, rows, ?_⟩
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc,
      List.singleton_append] at fold
    exact fold

end lists

/-! ## The registered key -/

/-- `cycle::prepare`'s parameters for a child of a tree key whose gate slot
    has kind word `ks`, first size word `os` and selector words `ls`, `hs`
    (`Line.Bind`): head 27 words, carry width 224, selector coordinates 220
    and 221, carried digests at counter words 0, 7 and 14. -/
def bindPs (pw base ks os ls hs taps tap0 tap1 tap2 : Nat) (slots : List Nat) : List Nat :=
  [pw, base, 27, 224, 1, ks, os, ls, hs, 220, 221, 0, 7, 14, taps, tap0, tap1, tap2, slots.length] ++ slots

/-- The segments of a Join key's table its pieces read: the work piece's
    (`work 0` the work segment, `work 1` the tree segment, `work (2 + i)`
    child `i`'s unified segment), the counter segment, child `i`'s pin,
    claims and line segments, and merge `m`'s line segment. -/
structure JSegs where
  work : Nat → Seg
  counter : Seg
  pin : Nat → Seg
  claims : Nat → Seg
  line : Nat → Seg
  merge : Nat → Seg

namespace JSegs
variable (s : JSegs)

/-- Child `i`'s unified segment. -/
def main (i : Nat) : Seg := s.work (2 + i)

/-- The line whose folded claim merge `m` takes as its old claim: child 0's
    at the first merge, the previous merge's after. -/
def acc (m : Nat) : Seg := if m = 0 then s.line 0 else s.merge (m - 1)

end JSegs

/-- What a Join key registers besides the parts every key shares: the join
    program `c` under ports `p` (two states in, one out) with hash ports
    `hs`, the work layout `y` (`y.copies` applications, one less than the
    children), the kind `own` the gate fixes for the key's statement (2 for
    the Join key, 3 for the shared-opening one), the statement position
    `base` of the head (`cycle::prepare`), the first ladder coordinate and
    the three tapped coordinates, the main slots of the child verifiers'
    queried coordinates, and the pin and claims words of their static
    correction and weight. -/
structure JoinKey where
  c : WordCircuit
  p : Ports
  hs : List HashPort
  y : Layout
  own : Word
  base : Nat
  taps : Nat
  tap0 : Nat
  tap1 : Nat
  tap2 : Nat
  slots : List Nat
  static : Nat
  weight : Nat

namespace JoinKey
variable (j : JoinKey)

/-- The children of a node: one more than the applications. -/
def fan : Nat := j.y.copies + 1

/-- The work piece (`work::join`). -/
def work : Piece := Work.template.piece (reg j.c j.p j.hs true j.y).params

/-- `Line.Bind` for child `i`, at slot `i` of `fanGate fan own`. -/
def bind (i : Nat) : Piece :=
  Line.Bind.template.piece (bindPs j.y.pinWord j.base (fanKindWord i) (fanSizeWord i) (fanSlotWord j.fan i + 3)
    (fanSlotWord j.fan i) j.taps j.tap0 j.tap1 j.tap2 j.slots)

def answers : Piece := Line.Answers.template.piece [j.static, j.weight]

/-- `cycle::publish`: the gate's own kind word and new size, the carried
    digests at counter words 0, 7 and 14. -/
def publish : Piece := Line.Publish.template.piece [j.base, fanOwnWord j.fan, fanNewWord j.fan, 27, 224, 1, 0, 7, 14]

/-- A table on which the Join key's pieces and gate hold, with statement
    words `x` and registered Base digest `kb`. -/
def Holds (perm : List UInt64 → List UInt64) (kb : Digest) (s : JSegs) (x : Nat → UInt64) : Prop :=
  j.work.WordsHold ops s.work ∧ j.work.Linked s.work ∧ j.work.Permuted perm s.work ∧ j.work.Published s.work x ∧
  (fanGate j.fan j.own).Sat (fun i => word (s.counter i)) ∧
  (fixed (fanGate j.fan j.own).numWords kb).WordsHold ops (segsOf [s.counter]) ∧
  (∀ i < j.fan, fold.Holds reading (segsOf [s.line i]) ∧
    (j.bind i).Holds reading (segsOf [s.main i, s.counter, s.line i]) ∧
    (j.bind i).WordsHold ops (segsOf [s.main i, s.counter, s.line i]) ∧
    j.answers.Linked (segsOf [s.pin i, s.claims i, s.line i])) ∧
  (∀ m < j.fan - 1, fold.Holds reading (segsOf [s.merge m]) ∧
    merging.Linked (segsOf [s.acc m, s.line (m + 1), s.merge m])) ∧
  j.publish.Published (segsOf [s.counter, s.merge (j.fan - 2)]) x

/-- Child `i`'s statement words as its pins hold them. -/
def pins (s : JSegs) (i : Nat) : Nat → UInt64 := fun w => s.main i (pinAt j.y.pinWord w)

/-- Child `i` as the table holds it, with subtree coins `coins`: its kind,
    frame, size and carry read from its pins, the fresh point, `b` and `t`
    from its line, and the proposed answers from its claims and pin
    segments. -/
def child (s : JSegs) (coins : List E) (i : Nat) : Child ι where
  coins := coins
  kind := kindOf (j.pins s i j.base)
  frame := pinFrame (s.main i) j.y.pinWord j.y.pos j.p.stateOut.length j.p.pub.length j.y.pad
  count := countOf (j.pins s i) (j.base + 22)
  carry := carryOf (j.pins s i) (j.base + 27)
  x := fun c => lane (s.line i) (Line.fresh + c.val)
  w := ext5 (s.claims i) j.weight
  c := ext5 (s.pin i) j.static
  b := lane (s.line i) (Line.fresh + 222)
  t := lane (s.line i) Line.chal

/-- The children of the table, child `i` with subtree coins `coins i`. -/
def children (s : JSegs) (coins : Nat → List E) : List (Child ι) :=
  (List.range j.fan).map fun i => j.child s (coins i) i

/-- What child `i`'s verifier equations take, as the table holds them: its
    tape (its own subtree coins above those of the children before it), the
    digest the gate selects for it, its statement and the fresh point with
    the proposed answers. -/
def pendingAt (s : JSegs) (coins : Nat → List E) (i : Nat) : Pending ι :=
  ⟨stacked [] ((List.range (i + 1)).map fun l => j.child s (coins l) l), selected s.counter (fanDigestWord j.fan i),
    (j.child s (coins i) i).frame, (j.child s (coins i) i).count, (j.child s (coins i) i).carry,
    (j.child s (coins i) i).x, (j.child s (coins i) i).w, (j.child s (coins i) i).c⟩

/-- The merges' fold challenges, in order. -/
def coins (s : JSegs) : List E := (List.range (j.fan - 1)).map fun m => lane (s.merge m) Line.chal

/-- The join relation of the key: its program from the left state followed
    by the right, with its hash ports. -/
def J (perm : List UInt64 → List UInt64) : List Word → List Word → List Word → List Word → Prop :=
  fun l r x t => Hashed.Relation (portHash perm) j.c j.p j.hs (l ++ r) x t

end JoinKey

/-! ## The shells -/

/-- The Join shells of key `j` whose children's equations are recorded by
    `V`: the statement of a table on which the key's pieces hold, read as
    `Cycle::read` reads it, on the tape of its merges' challenges above the
    links of its children, where `play` played each child's fresh point and
    fold and each merge's fold on the table's cells, and `V` holds of what
    each child's verifier equations take (`JoinKey.pendingAt`). -/
def fanShell {A : Type} (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64) (j : JoinKey)
    (V : A → List (Pending ι) → Prop) : List E → A → Frame → Counter → Carry ι → Prop :=
  fun tape a f n y => ∃ (s : JSegs) (x : Nat → UInt64) (coins : Nat → List E), j.Holds perm k.base s x ∧
    f = statementFrame x j.y.pos j.p.stateOut.length j.p.pub.length j.y.pad ∧
    n = countOf x (j.base + 22) ∧ y = carryOf x (j.base + 27) ∧ carries k x j.base ∧
    tape = (j.coins s).reverse ++ drawn (stacked [] (j.children s coins)) (j.children s coins) ∧
    (∀ i < j.fan,
      play (drawn (stacked [] (j.children s coins)) ((List.range i).map fun l => j.child s (coins l) l)).reverse =
        .leaf (j.child s (coins i) i).x (j.child s (coins i) i).w (j.child s (coins i) i).c ∧
      play ((j.child s (coins i) i).b ::
          drawn (stacked [] (j.children s coins)) ((List.range i).map fun l => j.child s (coins l) l)).reverse =
        .fold (j.child s (coins i) i).carry (claimAt (s.line i) Line.fresh) ⟨quot (s.line i)⟩ (quot_length _)) ∧
    (∀ m < j.fan - 1,
      play ((((List.range m).map fun l => lane (s.merge l) Line.chal).reverse ++
          drawn (stacked [] (j.children s coins)) (j.children s coins))).reverse =
        .fold (claimAt (s.merge m) Line.old) (claimAt (s.merge m) Line.fresh) ⟨quot (s.merge m)⟩ (quot_length _)) ∧
    V a ((List.range j.fan).map (j.pendingAt s coins))

/-- The Join shells: each child's equations recorded on its own tape under
    the digest the gate selects for it. -/
def joinShell {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (j : JoinKey) : List E → A → Frame → Counter → Carry ι → Prop :=
  fanShell k play perm j fun a ps => ∀ q ∈ ps, e.pending q.tape q.key a q.frame q.count q.carry q.x q.w q.c

/-- The shared-opening Join shells: the children's equations recorded
    together with the one opening of their tables. -/
def sharedShell {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (j : JoinKey) : List E → A → Frame → Counter → Carry ι → Prop :=
  fanShell k play perm j fun a ps => e.pooled ps a

/-- The experiment whose Join shells are `joinShell`. -/
def joined {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (j : JoinKey) : Experiment A ι :=
  withShell e k.join (joinShell e k play perm j)

/-- The experiment whose shared-opening Join shells are `sharedShell`. -/
def sharedd {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι) (perm : List UInt64 → List UInt64)
    (j : JoinKey) : Experiment A ι :=
  withShell e k.shared (sharedShell e k play perm j)

/-! ## What a Join shell states -/

/-- The selector coordinates of a fresh point whose selector lanes hold the
    gate's selector words of a kind word `kw`. -/
theorem flag_of (w : Seg) (kw lw hw : UInt64) (bLo : w ((Line.fresh + 220) * 8) = lw)
    (bHi : w ((Line.fresh + 221) * 8) = hw)
    (fLo : ∀ j, 1 ≤ j → j < 5 → w ((Line.fresh + 220 + 0) * 8 + j) = 0)
    (fHi : ∀ j, 1 ≤ j → j < 5 → w ((Line.fresh + 220 + 1) * 8 + j) = 0)
    (kinds : word kw = 0#64 ∨ word kw = 1#64 ∨ word kw = 2#64 ∨ word kw = 3#64)
    (hl : word lw = if word kw = 1#64 ∨ word kw = 3#64 then 1#64 else 0#64)
    (hh : word hw = if word kw = 2#64 ∨ word kw = 3#64 then 1#64 else 0#64) :
    lane w (Line.fresh + 220) = (kindOf kw).lo ∧ lane w (Line.fresh + 221) = (kindOf kw).hi := by
  rw [lane_eq, lane_eq]
  have vlo := selector w (Line.fresh + 220) lw (by rw [Nat.mul_comm]; exact bLo)
    (fun j h1 h2 => by rw [Nat.mul_comm]; simpa using fLo j h1 h2) hl
  have vhi := selector w (Line.fresh + 221) hw (by rw [Nat.mul_comm]; exact bHi)
    (fun j h1 h2 => by rw [Nat.mul_comm]; simpa [Nat.add_assoc] using fHi j h1 h2) hh
  rw [vlo, vhi]
  rcases kinds with h | h | h | h <;> rw [word_eq h] <;> simp [kindOf, Kind.lo, Kind.hi, word] <;> decide

/-- **What a table of a Join key states, for every Join shell.** Every
    shell of `fanShell k play perm j V` exposes `j.fan` children in order on
    the tape `ss.reverse ++ drawn (stacked [] cs) cs`, the line fold `Fan`
    of their links and merges ending in the statement's carry, size the sum
    of the children's sizes plus one per application, the comb of the
    children's pinned frames into the statement under `j.J perm` and
    `joinDigest perm`, and `V` of the anchor and the children.

    Hypotheses: `hlo` and `hhi` say the keys' selector coordinates are the
    tree registration's (`cycle.rs` `Form::lo`, `Form::hi`); `hmul`, `hs0`,
    `hlen`, `hports` are what `Program::join_from_lean_wprg` and
    `Program::new` check, `hk` what `Program::repeated` and `work::join`
    check (at least one application), as in `CycleWork.comb_sound`. -/
theorem fan_field (perm : List UInt64 → List UInt64) {A : Type} (k : Keys ι) (play : Play ι) (j : JoinKey)
    (V : A → List (Pending ι) → Prop) (hlo : k.lo = 220) (hhi : k.hi = 221)
    (hmul : j.c.mulRows = []) (hs0 : 0 < j.p.stateOut.length)
    (hlen : j.p.stateIn.length = 2 * j.p.stateOut.length)
    (hports : ∀ q ∈ j.hs, q.output.length ≤ 17) (hk : 0 < j.y.copies) :
    ∀ tape a f new out, fanShell k play perm j V tape a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = j.fan ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k play (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (j.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        V a ((placed [] cs).map (Child.pending k)) := by
  intro tape a f new out hsh
  obtain ⟨s, x, coins, ⟨hW, hL, hP, hX, hG, hFx, hC, hM, hPub⟩, rfl, rfl, rfl, hcar, htape, hplay, hmerge, hv⟩ :=
    hsh
  have two : 2 ≤ j.fan := by simp only [JoinKey.fan]; omega
  have gate := fanGate_sound j.fan two j.own _ hG
  have pub := Dsig.Sheetpan.LineSound.published [j.base, fanOwnWord j.fan, fanNewWord j.fan, 27, 224, 1, 0, 7, 14] _ x
    hPub
  have dig := carried k s.counter x j.base hcar
    (Dsig.Sheetpan.LineSound.published_digests [j.base, fanOwnWord j.fan, fanNewWord j.fan, 27, 224, 1, 0, 7, 14] _ x
      hPub)
  -- The digest the gate selects for each child is the registered digest of its kind.
  have hsel : ∀ i < j.fan, selected s.counter (fanDigestWord j.fan i) = k.digest (j.child s (coins i) i).kind := by
    intro i hi
    obtain ⟨kinds, sel, -⟩ := gate.1 i hi
    have bnd := Dsig.Sheetpan.LineSound.bound _ (hC i hi).2.1.2
    have bKind : s.counter (fanKindWord i) = s.main i (pinAt j.y.pinWord j.base) := bnd.kind
    have hkw : word (s.counter (fanKindWord i)) = word (j.pins s i j.base) := by rw [bKind]; rfl
    rw [hkw] at kinds sel
    exact select k (fun l => word (s.counter l)) _ _ kinds sel (fixed_base _ k.base s.counter hFx)
      dig.1 dig.2.1 dig.2.2
  have hpend : (List.range j.fan).map (j.pendingAt s coins) = (placed [] (j.children s coins)).map (Child.pending k) := by
    rw [JoinKey.children, placed_range, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, Child.pending, JoinKey.pendingAt, hsel i (List.mem_range.1 hi)]
  rw [hpend] at hv
  refine ⟨j.children s coins, j.coins s, by simp [JoinKey.children], htape, ?_, ?_, ?_, hv⟩
  · -- The line fold: the links of the children, then the merges.
    have link : ∀ i < j.fan, CycleSound.Link k play (drawn (stacked [] (j.children s coins)) ((List.range i).map fun l => j.child s (coins l) l))
        (j.child s (coins i) i).b (j.child s (coins i) i).t (j.child s (coins i) i).kind
        (j.child s (coins i) i).carry (claimAt (s.line i) Line.out) (j.child s (coins i) i).x
        (j.child s (coins i) i).w (j.child s (coins i) i).c := by
      intro i hi
      obtain ⟨hF, hB, hBW, hA⟩ := hC i hi
      obtain ⟨hleaf, hfold⟩ := hplay i hi
      have bnd := Dsig.Sheetpan.LineSound.bound _ hB.2
      have flg := Dsig.Sheetpan.LineSound.flagged ops ops_zero _ hBW
      have ans := Dsig.Sheetpan.LineSound.answered [j.static, j.weight] _ hA
      have bCarry : ∀ l < 224, ∀ m < 5,
          s.line i (8 * l + m) = s.main i (pinAt j.y.pinWord (j.base + 27 + (5 * l + m))) := bnd.carry
      have bKind : s.counter (fanKindWord i) = s.main i (pinAt j.y.pinWord j.base) := bnd.kind
      have bLo : s.line i ((Line.fresh + 220) * 8) = s.counter (fanSlotWord j.fan i + 3) := bnd.lo
      have bHi : s.line i ((Line.fresh + 221) * 8) = s.counter (fanSlotWord j.fan i) :=
        bnd.hi (by simp [bindPs])
      have fLo : ∀ m, 1 ≤ m → m < 5 → s.line i ((Line.fresh + 220 + 0) * 8 + m) = 0 :=
        flg 0 (by simp [bindPs])
      have fHi : ∀ m, 1 ≤ m → m < 5 → s.line i ((Line.fresh + 220 + 1) * 8 + m) = 0 :=
        flg 1 (by simp [bindPs])
      have aC : ∀ m < 5, s.line i (8 * Line.corr + m) = s.pin i (j.static + m) := ans.1
      have aW : ∀ m < 5, s.line i (8 * Line.weight + m) = s.claims i (j.weight + m) := ans.2
      have hprev : claimAt (s.line i) Line.old = (j.child s (coins i) i).carry := carry_link fun l hl m hm => by
        simp only [Line.old, Nat.mul_zero, Nat.zero_add]
        rw [bCarry l hl m hm]; simp only [JoinKey.pins, Nat.add_assoc]
      have hw : lane (s.line i) Line.weight = (j.child s (coins i) i).w := by
        rw [lane_eq]; exact ext5_congr fun m hm => aW m hm
      have hc : lane (s.line i) Line.corr = (j.child s (coins i) i).c := by
        rw [lane_eq]; exact ext5_congr fun m hm => aC m hm
      have rows := fold_rows (s.line i) hF
      rw [hprev, hw, hc] at rows
      obtain ⟨kinds, -, hl, hh⟩ := gate.1 i hi
      have flag := flag_of (s.line i) (s.counter (fanKindWord i)) _ _ bLo bHi fLo fHi kinds hl hh
      rw [bKind] at flag
      refine ⟨?_, hleaf, claimAt (s.line i) Line.fresh, quot (s.line i), quot_length _,
        fun l => lane (s.line i) (Line.horner + l), lane (s.line i) Line.line, rfl, rfl, rows, hfold⟩
      rw [hlo, hhi]
      exact flag
    -- Each merge's two claims.
    have mlinks : ∀ m < j.fan - 1, claimAt (s.merge m) Line.old = claimAt (s.acc m) Line.out ∧
        claimAt (s.merge m) Line.fresh = claimAt (s.line (m + 1)) Line.out := by
      intro m hm
      have mg := Dsig.Sheetpan.LineSound.merged _ (hM m hm).2
      exact ⟨claim_link fun l hl q hq => (mg l hl q hq).1, claim_link fun l hl q hq => (mg l hl q hq).2⟩
    let R : Nat → Carry ι := fun m => if m = 0 then claimAt (s.line 0) Line.out else claimAt (s.merge (m - 1)) Line.out
    have hR : ∀ m, R m = claimAt (s.acc m) Line.out := fun m => by
      by_cases h : m = 0 <;> simp [R, JSegs.acc, h]
    have hlast : claimAt (s.merge (j.fan - 2)) Line.out = carryOf x (j.base + 27) :=
      carry_link fun l hl q hq => (pub.2.2 l hl q hq).symm
    have hfan : j.fan = j.y.copies + 1 := rfl
    have hsplit : (List.range j.fan).map (fun i => claimAt (s.line i) Line.out) =
        R 0 :: (List.range j.y.copies).map fun m => claimAt (s.line (m + 1)) Line.out := by
      rw [hfan, List.range_succ_eq_map]; simp [R, List.map_map, Function.comp_def]
    refine ⟨R 0, (List.range j.y.copies).map fun m => claimAt (s.line (m + 1)) Line.out, ?_, ?_⟩
    · rw [← hsplit]
      exact links_of (fun i => j.child s (coins i) i) (fun i => claimAt (s.line i) Line.out) j.fan _ link
    · have hc : j.coins s = (List.range j.y.copies).map fun m => lane (s.merge m) Line.chal := by
        simp only [JoinKey.coins, hfan, Nat.add_sub_cancel]
      have hR' : R j.y.copies = carryOf x (j.base + 27) := by
        rw [← hlast, hR]; simp only [JSegs.acc, hfan]
        by_cases h0 : j.y.copies = 0
        · omega
        · simp only [h0, ite_false, show j.y.copies + 1 - 2 = j.y.copies - 1 by omega]
      rw [hc, ← hR']
      refine merges_of R (fun m => claimAt (s.line (m + 1)) Line.out) (fun m => lane (s.merge m) Line.chal)
        j.y.copies _ fun m hm => ?_
      have hm' : m < j.fan - 1 := by rw [hfan]; omega
      obtain ⟨hold, hfresh⟩ := mlinks m hm'
      have rows := merge_rows (s.merge m) (hM m hm').1
      have play := hmerge m hm'
      rw [hold, ← hR m, hfresh] at rows play
      have hnext : R (m + 1) = claimAt (s.merge m) Line.out := by simp [R]
      rw [hnext]
      exact ⟨quot (s.merge m), quot_length _, fun l => lane (s.merge m) (Line.horner + l), lane (s.merge m) Line.line,
        rows, play⟩
  · -- The size.
    have pSize : ∀ i < 5, x (j.base + 27 - 5 + i) = s.counter (fanNewWord j.fan + i) := pub.2.1
    have e1 : (fun m : Fin 5 => word (s.counter (fanNewWord j.fan + m.val))) = countOf x (j.base + 22) := by
      funext m
      simp only [countOf]
      rw [show j.base + 22 + m.val = j.base + 27 - 5 + m.val by omega, pSize m.val m.isLt]
    have e2 : ((j.children s coins).map fun c => value c.count) =
        (List.range j.fan).map fun i => value (fun m : Fin 5 => word (s.counter (fanSizeWord i + m.val))) := by
      simp only [JoinKey.children, List.map_map]
      apply List.map_congr_left
      intro i hi
      have bnd := Dsig.Sheetpan.LineSound.bound _ (hC i (List.mem_range.1 hi)).2.1.2
      have bOld : ∀ m < 5, s.counter (fanSizeWord i + m) =
          s.main i (pinAt j.y.pinWord (j.base + 27 - 5 + m)) := bnd.old
      simp only [Function.comp_apply, JoinKey.child]
      congr 1
      funext m
      simp only [countOf, JoinKey.pins]
      rw [bOld m.val m.isLt, show j.base + 27 - 5 + m.val = j.base + 22 + m.val by omega]
    rw [← e1, e2, show (j.children s coins).length = j.fan by simp [JoinKey.children]]
    exact gate.2.1
  · -- The comb.
    have comb := (comb_sound perm j.c j.p j.hs j.y s.work x hmul hk hs0 hlen hports hW hL hP hX).1
    have hf : (j.children s coins).map Child.frame = (List.range (j.y.copies + 1)).map fun i =>
        pinFrame (s.work (2 + i)) j.y.pinWord j.y.pos j.p.stateOut.length j.p.pub.length j.y.pad := by
      simp only [JoinKey.children, List.map_map]; rfl
    rw [hf]
    exact comb

/-! ## The two fields -/

/-- **`Residual.join` for a registered Join key.** Every Join shell of
    `joined e k play perm j` exposes `k.fan .closed` children with the tape
    split, the line fold `Fan`, the size, the comb under `j.J perm` and
    `joinDigest perm`, and each child's `pending` on its own tape under the
    key its kind names. `hfan` is the registration (the key's children are
    `k.fan .closed`); the other hypotheses are `fan_field`'s. -/
theorem join_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι) (play : Play ι)
    (j : JoinKey) (hlo : k.lo = 220) (hhi : k.hi = 221) (hfan : k.fan .closed = j.fan)
    (hmul : j.c.mulRows = []) (hs0 : 0 < j.p.stateOut.length)
    (hlen : j.p.stateIn.length = 2 * j.p.stateOut.length)
    (hports : ∀ q ∈ j.hs, q.output.length ≤ 17) (hk : 0 < j.y.copies) :
    ∀ tape a f new out, (joined e k play perm j).shell tape k.join a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .closed ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k play (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (j.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        ∀ q ∈ placed [] cs, (joined e k play perm j).pending q.1 (k.digest q.2.kind) a q.2.frame q.2.count
          q.2.carry q.2.x q.2.w q.2.c := by
  intro tape a f new out hsh
  rcases hsh with ⟨-, h⟩ | ⟨hne, -⟩
  case inr => exact absurd rfl hne
  obtain ⟨cs, ss, hcs, htape, hf, hsize, comb, hv⟩ :=
    fan_field perm k play j _ hlo hhi hmul hs0 hlen hports hk tape a f new out h
  exact ⟨cs, ss, hcs.trans hfan.symm, htape, hf, hsize, comb, fun q hq => hv _ (List.mem_map_of_mem hq)⟩

/-- **`Residual.shared` for a registered shared-opening Join key.** As
    `join_field`, for the shells of `sharedd e k play perm j` under
    `k.shared` and the shared arity, with `pooled` of all the children in
    place of each child's `pending`. -/
theorem shared_field (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : Keys ι)
    (play : Play ι) (j : JoinKey) (hlo : k.lo = 220) (hhi : k.hi = 221) (hfan : k.fan .shared = j.fan)
    (hmul : j.c.mulRows = []) (hs0 : 0 < j.p.stateOut.length)
    (hlen : j.p.stateIn.length = 2 * j.p.stateOut.length)
    (hports : ∀ q ∈ j.hs, q.output.length ≤ 17) (hk : 0 < j.y.copies) :
    ∀ tape a f new out, (sharedd e k play perm j).shell tape k.shared a f new out →
      ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .shared ∧
        tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
        Fan k play (stacked [] cs) cs ss out ∧
        value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
        Comb (j.J perm) (joinDigest perm) (cs.map Child.frame) f ∧
        (sharedd e k play perm j).pooled ((placed [] cs).map (Child.pending k)) a := by
  intro tape a f new out hsh
  rcases hsh with ⟨-, h⟩ | ⟨hne, -⟩
  case inr => exact absurd rfl hne
  obtain ⟨cs, ss, hcs, htape, hf, hsize, comb, hv⟩ :=
    fan_field perm k play j _ hlo hhi hmul hs0 hlen hports hk tape a f new out h
  exact ⟨cs, ss, hcs.trans hfan.symm, htape, hf, hsize, comb, hv⟩

/-! ## One experiment with Base, Step, Join and shared-opening Join shells -/

/-- The two Join keys of a tree registration apply one join program: the
    Join key `j2` and the shared-opening key `j4`, with the same program,
    ports and hash ports. -/
structure Tree where
  j2 : JoinKey
  j4 : JoinKey
  same_c : j4.c = j2.c
  same_p : j4.p = j2.p
  same_hs : j4.hs = j2.hs

theorem Tree.same_J (t : Tree) (perm : List UInt64 → List UInt64) : t.j4.J perm = t.j2.J perm := by
  unfold JoinKey.J; rw [t.same_c, t.same_p, t.same_hs]

/-- The experiment of a tree registration admitting starts `St`: its Base
    shells are the tables of the Base key `b`, its Step shells those of the
    Step key `sk`, its Join and shared-opening Join shells those of `t.j2`
    and `t.j4`. -/
def treeExp {A : Type} (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : Keys ι) (play : Play ι)
    (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : CycleStep.StepKey) (t : Tree) : Experiment A ι :=
  sharedd (joined (CycleStep.stepped (CycleBase.registered e k.base St (CycleBase.baseShell perm b)) k play perm sk)
    k play perm t.j2) k play perm t.j4

/-- A field proved for an experiment holds for it with shells added under
    another key digest. -/
theorem lift {A : Type} {e : Experiment A ι} {kd d : Digest} {sh : List E → A → Frame → Counter → Carry ι → Prop}
    (hne : d ≠ kd) {P : List E → A → Frame → Counter → Carry ι → Prop}
    (h : ∀ tape a f n y, e.shell tape d a f n y → P tape a f n y) :
    ∀ tape a f n y, (withShell e kd sh).shell tape d a f n y → P tape a f n y :=
  fun tape a f n y hs => h tape a f n y (withShell_other hne hs)

/-- The four key digests of a registration are distinct: each is the hash
    of a different key's spec. -/
structure Distinct (k : Keys ι) : Prop where
  base_step : k.base ≠ k.step
  base_join : k.base ≠ k.join
  base_shared : k.base ≠ k.shared
  step_join : k.step ≠ k.join
  step_shared : k.step ≠ k.shared
  join_shared : k.join ≠ k.shared

/-- **Four fields of `Residual` on one experiment.** For the experiment of
    a tree registration whose Base, Step, Join and shared-opening Join shells
    are the tables of its four keys, `base`, `step`, `join` and `shared` are
    `CycleBase.base_field`, `CycleStep.step_field`, `join_field` and
    `shared_field`: replacing those fields of any instance typechecks, and
    `resolve` and `resolve2` remain.

    Hypotheses: `hd`, that the four key digests differ; `hs`, `hwidth` as
    in `CycleBase.base_field` (`work::base`, `cycle::base_bind`); `hlo`,
    `hhi` the tree registration's selector coordinates; the Step key's
    `hmul`, `hk1`, `hs0`, `hlen`, `hports` as in `CycleStep.step_field`;
    the join program's `jmul`, `js0`, `jlen`, `jports` and the two keys'
    `hk2`, `hk4`, `h2`, `h4` (copies and the registered arities) as in
    `join_field`. -/
example {A : Type} (perm : List UInt64 → List UInt64) (e : Experiment A ι) (k : Keys ι)
    (play : Play ι) (b : CycleBase.BaseKey) (sk : CycleStep.StepKey) (t : Tree) (hd : Distinct k)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) (hlo : k.lo = 220) (hhi : k.hi = 221)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length) (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan)
    (res : Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (t.j2.J perm) (leafDigest perm)
      (stepDigest perm) (joinDigest perm) k play (treeExp perm e k play (fun _ => True) b sk t)) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (t.j2.J perm) (leafDigest perm)
      (stepDigest perm) (joinDigest perm) k play (treeExp perm e k play (fun _ => True) b sk t) :=
  { res with
    base := lift hd.base_shared (lift hd.base_join
      (CycleStep.base_field perm _ k play b sk _ (fun _ _ => trivial) hs hwidth hd.base_step))
    step := lift hd.step_shared (lift hd.step_join
      (CycleStep.step_field perm _ k play sk hlo hhi hmul hk1 hs0 hlen hports))
    join := lift hd.join_shared (join_field perm _ k play t.j2 hlo hhi h2 jmul js0 jlen jports hk2)
    shared := by
      rw [← t.same_J perm]
      exact shared_field perm _ k play t.j4 hlo hhi h4 (by rw [t.same_c]; exact jmul) (by rw [t.same_p]; exact js0)
        (by rw [t.same_p]; exact jlen) (by rw [t.same_hs]; exact jports) hk4 }

#assert_std_axioms fold_rows merge_rows links_of merges_of flag_of fan_field join_field shared_field

end PanZk.Zkvm.CycleJoin
