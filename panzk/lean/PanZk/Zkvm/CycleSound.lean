import Dsig.Prelude.CollisionIn
import PanZk.Zkvm.CycleKeyList
import PanZk.Zkvm.WordCompile

/-! # Induction for recursive trees of a registered program

One construction: a list of keys (`CycleKeyList.KeyList`) indexed by the
kind word a receipt states (`Kind.index`): a leaf key (Base, 0), a Step key
that verifies one child (1) and two Join keys that verify several (2, 3), a
five-word size, line folds carrying one claim per receipt, a registered
step program and a registered join program. A fresh claim's selector
coordinates are the bits of its child's kind (`Link.flag`), so the one
carried claim on the blended maps binds each child to the key its kind
names. A chain registration is the list of the first two keys over one
selector, a tree registration the list of all four over two; a kind the
list does not have (`KeyList.Has`) has no shells to account for. The two Join keys apply the same join program and differ in
how they open their children (`Opening`): one verifies each child's own
opening, so its children are closed receipts anyone may hold; the other
verifies one opening of all its children's committed tables, which only a
prover that still holds those tables can produce.

The arity of a Join is data of the registration, as its kind is:
`KeyList.fan o` is the number of children of the Join key with opening `o`.
A Join of `n` children proves in one node a left comb (`Comb`) of `n - 1`
applications of the same binary join program: the first joins children
one and two, each later one joins the previous result with the next child.
Its size counts the `n - 1` Join nodes of the binary tree it stands for,
so the extracted `Log` is the nested binary `Log.join` and `Run`, `J` and
`G` stay binary. Its line fold (`Fan`) verifies the `n` children in order
and merges their results in `n - 1` more folds: `3n - 1` coins. Every
theorem below holds for every arity; the Rust keys register two children
over closed receipts, and four for the shared-opening key is a value of
`fan`, not a new construction.

A leaf states its start: the first state `s` of its history is a witness
of the leaf, the registration says which starts it admits
(`Experiment.start`, a predicate), and the leaf's digest is `L s`, so the
tree digest binds the start of every leaf as it binds the published words
of every node. A receiver that holds the starts recomputes the digest from
them as it does from the published words. A leaf carries a claim like
every node: a leaf whose rows take a value they do not check (the weight of
a flat proof's key, for a leaf that verifies that proof) carries the claim
that the value is that map's, and its start is admitted when the claim
holds (`Residual.base`), which the final receiver's evaluation of the blend
makes true for every leaf of an accepted tree. A constant start is the
instance `fun _ s => s = start`; a registered checkpoint `C` with a hash
port is `fun _ s => hash s = C`.

Everything here is quantified over the step relation `R`, the
join relation `J`, the digest functions `L`, `H` and `G`, the keys, the
prover strategy and the size. `Relation c ports` is the relation of a
registered word circuit, and `reaches` at those relations is the statement
a receiver obtains for any registration. A registration without a Join key
is the instance `J := fun _ _ _ _ => False`, where `reaches_chain` gives
the linear history. `CyclePayment` is one instance.

What is proved: if every accepted shell satisfies the local equations
collected in `Residual`, then an accepted receipt of size `n` is the root
of a tree with exactly `n` inner nodes, every leaf at a start the
registration admits, every Step an application of `R`, every Join an
application of `J`, and the digest is the tree digest of the leaves'
starts and the published words, except on the event `Failure`, whose
count over uniformly drawn fold challenges is bounded by `adaptive`.

What is assumed is exactly `Residual` and the two degree bounds of
`adaptive`. Its docstring names who must discharge each field. No theorem
here is about a hand-written model of work rows: the step and join
relations are the satisfaction of the emitted circuits.
-/
namespace PanZk.Zkvm.CycleSound
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.LineFold PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleKeyList
open PanZk.Zkvm.WordCompile (WordCircuit)
export PanZk.Zkvm.CycleKeyList (KeyList)
set_option autoImplicit false

/-! ## The relation of a registered program -/

/-- Which witness words of a program are ports. This is `work::Ports` of
    `dsig-sheetpan/src/transition/prefix/work.rs`. -/
structure Ports where
  stateIn : List Nat
  stateOut : List Nat
  pub : List Nat
  fixed : List (Nat × Word)

/-- The relation a Step key registers for circuit `c` under `p`: some word
    trace satisfies every row and every fixed word, starts at state `s`,
    publishes `x` and ends at state `t`. All other words are existential. -/
def Relation (c : WordCircuit) (p : Ports) (s x t : List Word) : Prop :=
  ∃ w : Nat → Word, c.Sat w ∧ (∀ q ∈ p.fixed, w q.1 = q.2) ∧
    p.stateIn.map w = s ∧ p.pub.map w = x ∧ p.stateOut.map w = t

/-- The relation a Join key registers for circuit `c` under `p`: the
    declared input state is the left child's state followed by the right
    child's. -/
def JoinRelation (c : WordCircuit) (p : Ports) (l r x t : List Word) : Prop :=
  Relation c p (l ++ r) x t

/-! ## Kinds and keys -/

/-- How a Join key opens its children. -/
inductive Opening where
  /-- Each child is a closed receipt: the Join verifies the child's own
      opening, as a Step does. -/
  | closed
  /-- No child was opened: the Join verifies one opening of all the
      committed tables, made by a prover that holds them all. -/
  | shared
  deriving DecidableEq

/-- Which key a receipt is accepted under. Each key fixes the kind word of
    its own statement (0, 1, 2 for a Join over closed receipts, 3 for a
    shared-opening Join), and a parent selects a child's key by that word. -/
inductive Kind where
  | base
  | step
  | join (o : Opening)
  deriving DecidableEq

/-- The key a receipt of kind `κ` is accepted under: its index in the
    registration's key list, the kind word its statement carries. -/
def Kind.index : Kind → Nat
  | .base => 0
  | .step => 1
  | .join .closed => 2
  | .join .shared => 3

variable {ι : Type} {deg : Nat}

abbrev Carry (ι : Type) := Claim ι
/-- A play of the line folds of a registration whose quotients have
    `deg + 1` coefficients: the registered line degree is `deg + 2`. The
    default, 79 (degree 81), is a tree of four keys over two selectors;
    each further selector of the key list (a deferred map, such as a flat
    key's weight that a verified leaf carries a claim on) adds one
    (`CycleKeyList.select_degree`, `CycleDegree.adaptive_premises`). -/
abbrev Play (ι : Type) (deg : Nat := 79) := Strategy ι deg

def neutral : Carry ι := ⟨fun _ => 0, 0, 0⟩

/-- The digest of the key of kind `κ`. -/
def _root_.PanZk.Zkvm.CycleKeyList.KeyList.digest (K : KeyList ι) (κ : Kind) : Digest := K.digests κ.index

/-- The maps of the key of kind `κ`. -/
def _root_.PanZk.Zkvm.CycleKeyList.KeyList.of (K : KeyList ι) (κ : Kind) : Maps ι := K.maps κ.index

/-- The number of children of the Join key with opening `o`. A Join applies
    the join program at least once (`Comb`), so under `Residual` a key
    registered with fewer than two children accepts no shell. -/
def _root_.PanZk.Zkvm.CycleKeyList.KeyList.fan (K : KeyList ι) (o : Opening) : Nat := K.fans (Kind.join o).index

/-- The registration has a key of kind `κ`. -/
def _root_.PanZk.Zkvm.CycleKeyList.KeyList.Has (K : KeyList ι) (κ : Kind) : Prop := κ.index < 2 ^ K.sel.length

theorem neutral_valid (k : KeyList ι) : (neutral : Carry ι).Holds k.blended := by
  rw [k.at_index neutral 0 (selects_zero k.sel)]
  show (0 : E) = (k.maps 0).weight (fun _ => 0) + 0 * (k.maps 0).correction (fun _ => 0)
  rw [k.zero]; grind

/-- Every round is charged the line degree `deg + 2`. A projection round
    costs 1. -/
def budget (deg : Nat) (_ : Nat) : Nat := deg + 2

/-! ## One verification of a child -/

/-- Two cuts per verified child. The fresh query and both proposed answers
    precede b. The quotient may depend on b, but must precede t. The
    selector coordinates of the fresh point are the bits of the child's
    kind's index (`Selects`). -/
structure Link (k : KeyList ι) (play : Play ι deg) (past : List E) (b t : E)
    (κ : Kind) (a out : Carry ι) (x : ι → E) (w c : E) : Prop where
  flag : Selects k.sel x κ.index
  leaf : play past.reverse = .leaf x w c
  gate : ∃ (fresh : Carry ι) (q : List E) (size : q.length = deg + 1) (h : Nat → E) (s : E),
    fresh.x = x ∧ fresh.mix = b ∧ Rows a fresh out w c t q h s ∧
    play (b :: past).reverse = .fold a fresh ⟨q⟩ size

variable {k : KeyList ι} {play : Play ι deg} {past : List E} {b t : E}
  {κ : Kind} {a out : Carry ι} {x : ι → E} {w c : E}

theorem unwind (h : Link k play past b t κ a out x w c)
    (clean : ¬Leak (budget deg) play k.blended (t :: b :: past))
    (final : out.Holds k.blended) :
    ¬Leak (budget deg) play k.blended past ∧ a.Holds k.blended ∧
    w = (k.of κ).weight x ∧ c = (k.of κ).correction x := by
  obtain ⟨fresh,q,size,hor,s,fx,fb,rows,fold⟩ := h.gate
  obtain ⟨eq,merged⟩ := rows.correct
  have valid : (play (b :: past).reverse).valid k.blended := by
    apply Classical.byContradiction
    intro bad
    apply clean
    right
    refine ⟨⟨?_,bad⟩,?_⟩
    · rw [fold,Step.cost]
      simp [budget]
    · rw [fold,Step.out,← merged]
      exact final
  rw [fold,Step.valid] at valid
  have leaf : (play past.reverse).valid k.blended := by
    apply Classical.byContradiction
    intro bad
    apply clean
    left
    right
    refine ⟨⟨?_,bad⟩,?_⟩
    · rw [h.leaf,Step.cost]
      simp [budget]
    · rw [h.leaf,Step.out,← fx,← fb,← eq]
      exact valid.2
  obtain ⟨hw,hc⟩ := k.maps_at x κ.index h.flag
  rw [h.leaf,Step.valid,hw,hc] at leaf
  exact ⟨fun hh => clean (.inl (.inl hh)),valid.1,leaf⟩

theorem Leak.append {n : Nat} {budget : Nat → Nat} {play : Strategy ι n} {m : Maps ι}
    {past : List E} (pre : List E) (h : Leak budget play m past) :
    Leak budget play m (pre ++ past) := by
  induction pre with
  | nil => exact h
  | cons t pre ih => exact .inl ih

#assert_std_axioms unwind Leak.append

/-! ## The children of a Join -/

abbrev Hash := Fin 4 → Word

/-- The public tail of a receipt: state, the words published by the latest
    step, and the rolling digest. -/
structure Frame where
  state : List Word
  pub : List Word
  digest : Hash

/-- One child of a Join as the Join sees it: the coins of the child's own
    subtree, its kind, statement, size and carried claim, the fresh point
    with the two proposed static answers, and the two coins of its link
    (`b`, then `t`). -/
structure Child (ι : Type) where
  coins : List E
  kind : Kind
  frame : Frame
  count : Counter
  carry : Carry ι
  x : ι → E
  w : E
  c : E
  b : E
  t : E

/-- The tape below the coins of a Join of children `cs`: each child's
    subtree coins on top of those of every child before it. -/
def stacked (before : List E) : List (Child ι) → List E
  | [] => before
  | c :: cs => stacked (c.coins ++ before) cs

/-- Each child with the tape its shell is on: its own subtree coins
    followed by those of every child before it, newest first. -/
def placed (before : List E) : List (Child ι) → List (List E × Child ι)
  | [] => []
  | c :: cs => (c.coins ++ before, c) :: placed (c.coins ++ before) cs

/-- The tape after the links of `cs` played in order from `past`: each
    child's two coins on top of the previous child's. -/
def drawn (past : List E) : List (Child ι) → List E
  | [] => past
  | c :: cs => drawn (c.t :: c.b :: past) cs

theorem stacked_suffix (before : List E) (cs : List (Child ι)) :
    ∃ pre, stacked before cs = pre ++ before := by
  induction cs generalizing before with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨pre, h⟩ := ih (c.coins ++ before)
    exact ⟨pre ++ c.coins, by simp [stacked, h]⟩

theorem placed_suffix {before : List E} {cs : List (Child ι)} {q : List E × Child ι}
    (mem : q ∈ placed before cs) : ∃ pre, stacked before cs = pre ++ q.1 := by
  induction cs generalizing before with
  | nil => simp [placed] at mem
  | cons c cs ih =>
    simp only [placed, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact stacked_suffix _ cs
    · exact ih mem

theorem placed_mem {before : List E} {cs : List (Child ι)} {q : List E × Child ι}
    (mem : q ∈ placed before cs) : q.2 ∈ cs := by
  induction cs generalizing before with
  | nil => simp [placed] at mem
  | cons c cs ih =>
    simp only [placed, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih mem)

theorem mem_placed {before : List E} {cs : List (Child ι)} {c : Child ι} (mem : c ∈ cs) :
    ∃ tape, (tape, c) ∈ placed before cs := by
  induction cs generalizing before with
  | nil => simp at mem
  | cons d cs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨tape, h⟩ := ih (before := d.coins ++ before) mem
      exact ⟨tape, List.mem_cons_of_mem _ h⟩

theorem drawn_length (past : List E) (cs : List (Child ι)) :
    (drawn past cs).length = past.length + 2 * cs.length := by
  induction cs generalizing past with
  | nil => rfl
  | cons c cs ih => simp only [drawn, ih, List.length_cons]; omega

/-- The links of a Join's children in order: each child is verified on the
    tape after the two coins of every child before it. `ms` are the
    results. -/
inductive Links (k : KeyList ι) (play : Play ι deg) :
    List E → List (Child ι) → List (Carry ι) → Prop where
  | nil {past : List E} : Links k play past [] []
  | cons {past : List E} {c : Child ι} {cs : List (Child ι)} {m : Carry ι}
      {ms : List (Carry ι)} :
      Link k play past c.b c.t c.kind c.carry m c.x c.w c.c →
      Links k play (c.t :: c.b :: past) cs ms → Links k play past (c :: cs) (m :: ms)

/-- The merges of a Join: the running result `r` folded with each later
    result in order, one coin each, ending in `out`. A merge takes two
    carried claims, so its gate has no projection row: `Rows` is used at
    `weight := m.val`, `correction := 0`, where that row is `0 = 0`. -/
inductive Merges (play : Play ι deg) :
    List E → Carry ι → List (Carry ι) → List E → Carry ι → Prop where
  | nil {tape : List E} {r : Carry ι} : Merges play tape r [] [] r
  | cons {tape : List E} {r m next out : Carry ι} {ms : List (Carry ι)} {s : E} {ss : List E}
      (q : List E) (size : q.length = deg + 1) (h : Nat → E) (sc : E) :
      Rows r m next m.val 0 s q h sc → play tape.reverse = .fold r m ⟨q⟩ size →
      Merges play (s :: tape) next ms ss out → Merges play tape r (m :: ms) (s :: ss) out

/-- The line fold of a Join of children `cs` over the tape `past`: the
    links of the children in order, then the merges of their results with
    the coins `ss`, ending in `out`. The node's tape is
    `ss.reverse ++ drawn past cs`: two coins per child and one per merge,
    `3n - 1` for `n` children (`Fan.count`). With two children this is one
    link from `past`, one from the tape after the first child's two coins
    and one fold of the two results: five coins. -/
def Fan (k : KeyList ι) (play : Play ι deg) (past : List E) (cs : List (Child ι)) (ss : List E)
    (out : Carry ι) : Prop :=
  ∃ m ms, Links k play past cs (m :: ms) ∧ Merges play (drawn past cs) m ms ss out

theorem Links.length {past : List E} {cs : List (Child ι)} {ms : List (Carry ι)}
    (h : Links k play past cs ms) : ms.length = cs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Merges.length {tape : List E} {r out : Carry ι} {ms : List (Carry ι)} {ss : List E}
    (h : Merges play tape r ms ss out) : ss.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => simp [ih]

theorem Fan.count {cs : List (Child ι)} {ss : List E} (h : Fan k play past cs ss out) :
    ss.length + 1 = cs.length := by
  obtain ⟨m, ms, links, merges⟩ := h
  rw [← links.length, merges.length]
  rfl

theorem Links.holds {past : List E} {cs : List (Child ι)} {ms : List (Carry ι)}
    (h : Links k play past cs ms) :
    ¬Leak (budget deg) play k.blended (drawn past cs) → (∀ m ∈ ms, m.Holds k.blended) →
    ¬Leak (budget deg) play k.blended past ∧ ∀ c ∈ cs, c.carry.Holds k.blended ∧
      c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x ∧ k.Has c.kind := by
  induction h with
  | nil => intro clean _; exact ⟨clean, by simp⟩
  | @cons past c cs m ms link _ ih =>
    intro clean final
    obtain ⟨below, rest⟩ := ih clean (fun x hx => final x (List.mem_cons_of_mem _ hx))
    obtain ⟨ok, holds, hw, hc⟩ := unwind link below (final m List.mem_cons_self)
    refine ⟨ok, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨holds, hw, hc, link.flag.lt⟩
    · exact rest d hd

theorem Merges.holds {tape : List E} {r out : Carry ι} {ms : List (Carry ι)} {ss : List E}
    (h : Merges play tape r ms ss out) :
    ¬Leak (budget deg) play k.blended (ss.reverse ++ tape) → out.Holds k.blended →
    ¬Leak (budget deg) play k.blended tape ∧ r.Holds k.blended ∧ ∀ m ∈ ms, m.Holds k.blended := by
  induction h with
  | nil => intro clean final; exact ⟨by simpa using clean, final, by simp⟩
  | @cons tape r m next out ms s ss q size hor sc rows fold _ ih =>
    intro clean final
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at clean
    obtain ⟨above, holds, rest⟩ := ih clean final
    obtain ⟨_, merged⟩ := rows.correct
    have valid : (play tape.reverse).valid k.blended := by
      apply Classical.byContradiction
      intro bad
      apply above
      right
      refine ⟨⟨?_, bad⟩, ?_⟩
      · rw [fold, Step.cost]
        simp [budget]
      · rw [fold, Step.out, ← merged]
        exact holds
    rw [fold, Step.valid] at valid
    refine ⟨fun hh => above (.inl hh), valid.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact valid.2
    · exact rest x hx

/-- A Join's line fold, a true final claim and no fold failure on the
    node's tape leave no fold failure below the node's coins, and for every
    child a true carried claim, the two exact static answers of its kind
    and that the registration has that kind. With two children this is `unwind` twice under one merge. -/
theorem unfan {cs : List (Child ι)} {ss : List E} (h : Fan k play past cs ss out)
    (clean : ¬Leak (budget deg) play k.blended (ss.reverse ++ drawn past cs))
    (final : out.Holds k.blended) :
    ¬Leak (budget deg) play k.blended past ∧ ∀ c ∈ cs, c.carry.Holds k.blended ∧
      c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x ∧ k.Has c.kind := by
  obtain ⟨m, ms, links, merges⟩ := h
  obtain ⟨below, first, rest⟩ := merges.holds clean final
  refine links.holds below fun x hx => ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact first
  · exact rest x hx

#assert_std_axioms stacked_suffix placed_suffix placed_mem mem_placed drawn_length
#assert_std_axioms Links.length Merges.length Fan.count Links.holds Merges.holds unfan

/-! ## Statements, digests and executions -/

/-- One step of the digest: previous digest, published words, new state.
    The Rust chain of one-block TurboSHAKE12 is one such function. Only its
    inputs are reasoned about, never its cryptographic quality. -/
abbrev Compress := Hash → List Word → List Word → Hash

structure Entry where
  pub : List Word
  after : List Word
  deriving DecidableEq

/-- The rolling digest from `d`, the digest of the history's leaf. Most
    recent entry first. -/
def rolling (H : Compress) (d : Hash) : List Entry → Hash
  | [] => d
  | e :: es => H (rolling H d es) e.pub e.after

theorem rolling_append (H : Compress) (d : Hash) (xs ys : List Entry) :
    rolling H d (xs ++ ys) = rolling H (rolling H d ys) xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [rolling, ih]

/-- `es.length` applications of `R` from `s`, each new state being the
    state the next application consumes. -/
inductive Executed (R : List Word → List Word → List Word → Prop) (s : List Word) :
    List Entry → List Word → Prop where
  | nil : Executed R s [] s
  | push {es m t x} : Executed R s es m → R m x t → Executed R s (⟨x,t⟩ :: es) t

theorem Executed.mono {R Q : List Word → List Word → List Word → Prop}
    (sub : ∀ s x t, R s x t → Q s x t) {s t : List Word} {es : List Entry}
    (h : Executed R s es t) : Executed Q s es t := by
  induction h with
  | nil => exact .nil
  | push _ rel ih => exact .push ih (sub _ _ _ rel)

/-- Two histories of equal length from leaf digests `d` and `d'` with one
    digest, differing first at a located pair of distinct inputs to `H`
    with equal outputs. -/
def Clash (H : Compress) (d d' : Hash) (left right : List Entry) : Prop :=
  ∃ suffix x y xs ys, left = suffix ++ x :: xs ∧ right = suffix ++ y :: ys ∧
    xs.length = ys.length ∧ (rolling H d xs, x) ≠ (rolling H d' ys, y) ∧
    H (rolling H d xs) x.pub x.after = H (rolling H d' ys) y.pub y.after

theorem unroll (H : Compress) (d d' : Hash) (left right : List Entry)
    (len : left.length = right.length) (eq : rolling H d left = rolling H d' right) :
    (d = d' ∧ left = right) ∨ Clash H d d' left right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact .inl ⟨eq, rfl⟩
    | cons => simp at len
  | cons x xs ih =>
    cases right with
    | nil => simp at len
    | cons y ys =>
      have same : xs.length = ys.length := by simpa using len
      by_cases pre : (rolling H d xs, x) = (rolling H d' ys, y)
      · obtain ⟨prev,rfl⟩ := Prod.mk.inj pre
        rcases ih ys same prev with ⟨rfl, rfl⟩ | ⟨tail,u,v,us,vs,hl,hr,mismatch⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨x::tail,u,v,us,vs,by simp only [hl,List.cons_append],
            by simp only [hr,List.cons_append],mismatch⟩
      · exact .inr ⟨[],x,y,xs,ys,rfl,rfl,same,pre,eq⟩

#assert_std_axioms rolling_append Executed.mono unroll

/-! ## Tree histories -/

/-- The digest step of a Join: left digest, right digest, published words,
    new state. -/
abbrev Combine := Hash → Hash → List Word → List Word → Hash

/-- The digest of a leaf from the start it states. The Base key publishes
    one block of the work digest chain over the start, under a leaf domain
    byte. -/
abbrev Leaf := List Word → Hash

/-- What a tree of receipts published. A leaf publishes its start. -/
inductive Log where
  | leaf (start : List Word)
  | step (prev : Log) (pub after : List Word)
  | join (left right : Log) (pub after : List Word)

/-- The number of Step and Join nodes. -/
def Log.size : Log → Nat
  | .leaf _ => 0
  | .step p _ _ => p.size + 1
  | .join l r _ _ => l.size + r.size + 1

def Log.digest (L : Leaf) (H : Compress) (G : Combine) : Log → Hash
  | .leaf s => L s
  | .step p x t => H (p.digest L H G) x t
  | .join l r x t => G (l.digest L H G) (r.digest L H G) x t

/-- Every leaf is at a start satisfying `St`, every Step applies `R` to
    its child's state and every Join applies `J` to its children's
    states. -/
inductive Run (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop) (St : List Word → Prop) :
    Log → List Word → Prop where
  | leaf {s} : St s → Run R J St (.leaf s) s
  | step {p m x t} : Run R J St p m → R m x t → Run R J St (.step p x t) t
  | join {l r a b x t} : Run R J St l a → Run R J St r b → J a b x t →
      Run R J St (.join l r x t) t

theorem Run.mono {R Q : List Word → List Word → List Word → Prop}
    {J K : List Word → List Word → List Word → List Word → Prop}
    (sub : ∀ s x t, R s x t → Q s x t) (subj : ∀ l r x t, J l r x t → K l r x t)
    {St : List Word → Prop} {t : List Word} {log : Log} (h : Run R J St log t) :
    Run Q K St log t := by
  induction h with
  | leaf st => exact .leaf st
  | step _ rel ih => exact .step ih (sub _ _ _ rel)
  | join _ _ rel ihl ihr => exact .join ihl ihr (subj _ _ _ _ rel)

/-- A history whose starts satisfy `St` is one whose starts satisfy any
    weaker `St'`: at `St' := (· = start)` it is a history from `start`. -/
theorem Run.weaken {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    {St St' : List Word → Prop} {t : List Word} {log : Log} (h : Run R J St log t)
    (sub : ∀ s, St s → St' s) : Run R J St' log t := by
  induction h with
  | leaf st => exact .leaf (sub _ st)
  | step _ rel ih => exact .step ih rel
  | join _ _ rel ihl ihr => exact .join ihl ihr rel

/-- Every history has a leaf, so some start satisfies `St`. -/
theorem Run.start {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    {St : List Word → Prop} {t : List Word} {log : Log} (h : Run R J St log t) :
    ∃ s, St s := by
  induction h with
  | leaf st => exact ⟨_, st⟩
  | step _ _ ih => exact ih
  | join _ _ _ ihl _ => exact ihl

/-- Without joins a tree history is a chain from its leaf's start. -/
theorem Run.chain {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    (L : Leaf) (H : Compress) (G : Combine) (none : ∀ l r x t, ¬ J l r x t)
    {St : List Word → Prop} {t : List Word} {log : Log} (h : Run R J St log t) :
    ∃ s es, St s ∧ es.length = log.size ∧ Executed R s es t ∧
      rolling H (L s) es = log.digest L H G := by
  induction h with
  | leaf st => exact ⟨_, [], st, rfl, .nil, rfl⟩
  | step _ rel ih =>
    obtain ⟨s, es, st, n, ex, roll⟩ := ih
    exact ⟨s, ⟨_,_⟩ :: es, st, by simp [Log.size, n], .push ex rel,
      by simp [rolling, Log.digest, roll]⟩
  | join _ _ rel => exact absurd rel (none _ _ _ _)

/-- The input of one digest evaluation. -/
inductive Node where
  | leaf (s : List Word)
  | step (d : Hash) (x t : List Word)
  | join (l r : Hash) (x t : List Word)

def Node.eval (L : Leaf) (H : Compress) (G : Combine) : Node → Hash
  | .leaf s => L s
  | .step d x t => H d x t
  | .join l r x t => G l r x t

def Log.node (L : Leaf) (H : Compress) (G : Combine) : Log → Node
  | .leaf s => .leaf s
  | .step p x t => .step (p.digest L H G) x t
  | .join l r x t => .join (l.digest L H G) (r.digest L H G) x t

theorem Log.digest_node (L : Leaf) (H : Compress) (G : Combine) (u : Log) :
    u.digest L H G = (u.node L H G).eval L H G := by
  cases u <;> rfl

/-- Every digest evaluation made while computing `u.digest L H G`. -/
def Log.nodes (L : Leaf) (H : Compress) (G : Combine) : Log → List Node
  | .leaf s => [.leaf s]
  | .step p x t => .step (p.digest L H G) x t :: p.nodes L H G
  | .join l r x t => .join (l.digest L H G) (r.digest L H G) x t :: (l.nodes L H G ++ r.nodes L H G)

/-- Two logs with one digest are equal or two of the digest inputs they
    evaluate collide. No size is compared: a leaf against an inner node is
    already a collision, and so are two leaves at distinct starts with one
    digest. -/
theorem Log.inj (L : Leaf) (H : Compress) (G : Combine) (u : Log) :
    ∀ v : Log, u.digest L H G = v.digest L H G →
      u = v ∨ Dsig.CollisionIn (Node.eval L H G) (u.nodes L H G ++ v.nodes L H G) := by
  induction u with
  | leaf s =>
    intro v eq
    cases v with
    | leaf s' =>
      by_cases same : s = s'
      · exact .inl (same ▸ rfl)
      · exact .inr ⟨.leaf s, List.mem_append_left _ List.mem_cons_self,
          .leaf s', List.mem_append_right _ List.mem_cons_self, by simpa using same, eq⟩
    | step p x t =>
      exact .inr ⟨.leaf s, List.mem_append_left _ List.mem_cons_self,
        .step (p.digest L H G) x t, List.mem_append_right _ List.mem_cons_self, by simp, eq⟩
    | join l r x t =>
      exact .inr ⟨.leaf s, List.mem_append_left _ List.mem_cons_self,
        .join (l.digest L H G) (r.digest L H G) x t, List.mem_append_right _ List.mem_cons_self,
        by simp, eq⟩
  | step p x t ih =>
    intro v eq
    cases v with
    | leaf s =>
      exact .inr ⟨.step (p.digest L H G) x t, List.mem_append_left _ List.mem_cons_self,
        .leaf s, List.mem_append_right _ List.mem_cons_self, by simp, eq⟩
    | join l r y u =>
      exact .inr ⟨.step (p.digest L H G) x t, List.mem_append_left _ List.mem_cons_self,
        .join (l.digest L H G) (r.digest L H G) y u, List.mem_append_right _ List.mem_cons_self,
        by simp, eq⟩
    | step q y u =>
      by_cases same : p.digest L H G = q.digest L H G ∧ x = y ∧ t = u
      · obtain ⟨d, rfl, rfl⟩ := same
        rcases ih q d with rfl | c
        · exact .inl rfl
        · exact .inr (c.mono fun z hz => by
            rcases List.mem_append.mp hz with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      · exact .inr ⟨.step (p.digest L H G) x t, List.mem_append_left _ List.mem_cons_self,
          .step (q.digest L H G) y u, List.mem_append_right _ List.mem_cons_self,
          by simpa using same, eq⟩
  | join l r x t ihl ihr =>
    intro v eq
    cases v with
    | leaf s =>
      exact .inr ⟨.join (l.digest L H G) (r.digest L H G) x t,
        List.mem_append_left _ List.mem_cons_self,
        .leaf s, List.mem_append_right _ List.mem_cons_self, by simp, eq⟩
    | step q y u =>
      exact .inr ⟨.join (l.digest L H G) (r.digest L H G) x t,
        List.mem_append_left _ List.mem_cons_self,
        .step (q.digest L H G) y u, List.mem_append_right _ List.mem_cons_self, by simp, eq⟩
    | join l' r' y u =>
      by_cases same : l.digest L H G = l'.digest L H G ∧ r.digest L H G = r'.digest L H G ∧
          x = y ∧ t = u
      · obtain ⟨dl, dr, rfl, rfl⟩ := same
        rcases ihl l' dl with rfl | c
        · rcases ihr r' dr with rfl | c
          · exact .inl rfl
          · exact .inr (c.mono fun z hz => by
              rcases List.mem_append.mp hz with h | h
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
        · exact .inr (c.mono fun z hz => by
            rcases List.mem_append.mp hz with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      · exact .inr ⟨.join (l.digest L H G) (r.digest L H G) x t,
          List.mem_append_left _ List.mem_cons_self,
          .join (l'.digest L H G) (r'.digest L H G) y u,
          List.mem_append_right _ List.mem_cons_self, by simpa using same, eq⟩

#assert_std_axioms Run.mono Run.weaken Run.start Run.chain Log.inj

/-! ## The comb of a Join -/

/-- `Comb J G gs f`: the frames `gs`, in order, joined into `f` by a left
    comb of applications of the join relation `J` and digest `G`: the first
    application joins the first two frames, each later one joins the
    previous result (its state and digest) with the next frame. The states,
    published words and digests of the intermediate results are
    existential, and `f.pub` is the last application's. A comb has at least
    two frames (`Comb.two_le`); on two it is one application
    (`Comb.pair_iff`). -/
inductive Comb (J : List Word → List Word → List Word → List Word → Prop) (G : Combine) :
    List Frame → Frame → Prop where
  | last {l r f : Frame} : J l.state r.state f.pub f.state →
      G l.digest r.digest f.pub f.state = f.digest → Comb J G [l, r] f
  | next {l r f : Frame} {gs : List Frame} {s x : List Word} {d : Hash} :
      J l.state r.state x s → G l.digest r.digest x s = d →
      Comb J G (⟨s, x, d⟩ :: gs) f → Comb J G (l :: r :: gs) f

section Comb
variable {R : List Word → List Word → List Word → Prop}
  {J : List Word → List Word → List Word → List Word → Prop} {L : Leaf} {H : Compress}
  {G : Combine}

theorem Comb.two_le {gs : List Frame} {f : Frame} (h : Comb J G gs f) : 2 ≤ gs.length := by
  cases h <;> simp

theorem Comb.pair_iff {l r f : Frame} :
    Comb J G [l, r] f ↔
      J l.state r.state f.pub f.state ∧ G l.digest r.digest f.pub f.state = f.digest := by
  constructor
  · intro h
    cases h with
    | last hj hg => exact ⟨hj, hg⟩
    | next _ _ tail => exact absurd tail.two_le (by simp)
  · rintro ⟨hj, hg⟩
    exact .last hj hg

theorem Comb.inv {l r f : Frame} {gs : List Frame} (h : Comb J G (l :: r :: gs) f) :
    (gs = [] ∧ J l.state r.state f.pub f.state ∧
      G l.digest r.digest f.pub f.state = f.digest) ∨
    ∃ s x d, J l.state r.state x s ∧ G l.digest r.digest x s = d ∧
      Comb J G (⟨s, x, d⟩ :: gs) f := by
  cases h with
  | last hj hg => exact .inl ⟨rfl, hj, hg⟩
  | next hj hg tail => exact .inr ⟨_, _, _, hj, hg, tail⟩

/-- A comb whose first frame is reached by the log `l0` and whose other
    frames are children reached by logs of their sizes is reached by the
    nested binary `Log.join` of those logs, of size `l0.size` plus the
    children's sizes plus one per application. -/
theorem Comb.logs {St : List Word → Prop} {f : Frame} (rest : List (Child ι)) :
    ∀ (r : Frame) (l0 : Log), Comb J G (r :: rest.map Child.frame) f →
    Run R J St l0 r.state → l0.digest L H G = r.digest →
    (∀ c ∈ rest, ∃ log : Log, log.size = value c.count ∧ Run R J St log c.frame.state ∧
      log.digest L H G = c.frame.digest) →
    ∃ log : Log, log.size = l0.size + (rest.map fun c => value c.count).sum + rest.length ∧
      Run R J St log f.state ∧ log.digest L H G = f.digest := by
  induction rest with
  | nil => intro r l0 comb; exact absurd comb.two_le (by simp)
  | cons c rest ih =>
    intro r l0 comb run0 dig0 kids
    obtain ⟨lc, nc, runc, digc⟩ := kids c List.mem_cons_self
    rcases Comb.inv comb with ⟨none, hj, hg⟩ | ⟨s', x, d, hj, hg, tail⟩
    · have empty : rest = [] := List.map_eq_nil_iff.mp none
      subst empty
      refine ⟨.join l0 lc f.pub f.state, by simp [Log.size, nc], .join run0 runc hj, ?_⟩
      simp only [Log.digest, dig0, digc]
      exact hg
    · obtain ⟨log, n, run, dig⟩ := ih ⟨s', x, d⟩ (.join l0 lc x s') tail (.join run0 runc hj)
        (by simp only [Log.digest, dig0, digc]; exact hg)
        (fun c' hc' => kids c' (List.mem_cons_of_mem _ hc'))
      refine ⟨log, ?_, run, dig⟩
      rw [n]
      simp [Log.size, nc]
      omega

end Comb

#assert_std_axioms Comb.two_le Comb.pair_iff Comb.inv Comb.logs

/-! ## The residual assumption and the induction -/

/-- The arguments `Experiment.pending` takes of one child: the tape of its
    shell, its key digest, statement, size and carry, the fresh point and
    the proposed static answers. -/
structure Pending (ι : Type) where
  tape : List E
  key : Digest
  frame : Frame
  count : Counter
  carry : Carry ι
  x : ι → E
  w : E
  c : E

/-- What a Join's verifier equations take of a child on the tape `q.1`. -/
def Child.pending (k : KeyList ι) (q : List E × Child ι) : Pending ι :=
  ⟨q.1, k.digest q.2.kind, q.2.frame, q.2.count, q.2.carry, q.2.x, q.2.w, q.2.c⟩

/-- A family of proof experiments under one fixed registration. `A` indexes
    the retained public anchor and `start a s` says that the registration
    admits `s` as the first state of a history under `a`: `s = start` for a
    constant start, `hash s = C` for a registered checkpoint `C`.
    The reverse tape identifying each shell is part of the extraction
    experiment, not an independently selectable string after the verifier
    has accepted: it is one linear order of the fold coins of the whole
    tree, each child's coins before its parent's and the subtrees of a
    Join's children in their order. Pending means the compiled verifier's
    proof-dependent equations with proposed static answers. It does not
    include an external acceptance flag. -/
structure Experiment (A : Type) (ι : Type) where
  start : A → List Word → Prop
  shell : List E → Digest → A → Frame → Counter → Carry ι → Prop
  pending : List E → Digest → A → Frame → Counter → Carry ι → (ι → E) → E → E → Prop
  /-- The children of a shared-opening Join together: the equations of
      every child verifier without its opening, and the one opening of all
      the committed tables at the claims those leave, with proposed static
      answers for each child. Every child in order, with the arguments
      `pending` would take of it, then the anchor. -/
  pooled : List (Pending ι) → A → Prop
  /-- Opening-coin bad event for this experiment (e.g., an exceptional
      batching or index-round coin in the forest opening of a shared-opening
      Join, or a child BinPcs opening soundness failure). Defaults to `False`
      for experiments that do not track opening coins separately. -/
  openBad : Prop := False

variable {A : Type}

/-- The type of `Residual.base` for the experiment `e`: every accepted leaf
    states a start `s` with state `s`, digest `L s` and size zero, and when
    its carried claim holds of the blended maps and no fold on its own tape
    failed, the experiment admits `s`. Named so that a registration's Base
    field can be a hypothesis of an assembler (`CycleResolve.tree_residual`). -/
abbrev BaseField (L : Leaf) (k : KeyList ι) (p : Play ι deg) (e : Experiment A ι) : Prop :=
  ∀ tape a f c y, e.shell tape (k.digest .base) a f c y →
    ∃ s, f.state = s ∧ f.digest = L s ∧ value c = 0 ∧
      (y.Holds k.blended → ¬Leak (budget deg) p k.blended tape → e.start a s)

/-- The type of `Residual.step` for the experiment `e`: every accepted Step
    shell is one application of `R` to a child statement under the line fold
    `Link`, with the child's pending equations on the tape below. -/
abbrev StepField (R : List Word → List Word → List Word → Prop) (H : Compress) (k : KeyList ι)
    (p : Play ι deg) (e : Experiment A ι) : Prop :=
  k.Has .step → ∀ tape a f new out, e.shell tape (k.digest .step) a f new out →
    ∃ t b past g old κ prev x w c, tape = t :: b :: past ∧
      Link k p past b t κ prev out x w c ∧
      value new = value old + 1 ∧
      R g.state f.pub f.state ∧
      H g.digest f.pub f.state = f.digest ∧
      e.pending past (k.digest κ) a g old prev x w c

/-- **The one assumption of this file.** What must hold of every shell the
    extraction experiment accepts under the four keys. Nothing in Lean
    instantiates it for the Rust keys. Each field names its discharger.

    * `base`: an accepted leaf states a start `s`, its state is `s`, its
      digest the leaf digest `L s` and its size zero; and when its carried
      claim holds of the blended maps and no fold on its own tape failed,
      the registration admits `s`. A leaf whose rows take a value they do
      not check (a flat key's weight at the flat proof's point, the input
      of a recorded verifier) carries the claim that the value is that
      map's, and the final receiver's one evaluation of the blend makes it
      true: the extraction hands every leaf a true carry (`unwind`,
      `unfan`), so its start follows. A leaf may fold several such claims
      into its one carry with coins of its own tape; their failures are
      counted with every other fold's by `adaptive`. A Base key that checks
      everything it uses carries `neutral` and admits its start
      unconditionally: `base_of_neutral` gives the field from that form.
      A theorem for the registered Base key at
      `L := CycleWork.leafDigest perm`: `CycleBase.base_field` proves this
      field for the experiment whose Base shells are the tables on which
      the Base key's two Lean pieces hold (`Work.Base.template`,
      `Leaf.template`), for any start predicate that admits what the key's
      rows allow; `base_stated`, `base_constant` and `base_checkpoint` are
      its instances for the three starts `work::Start` registers. Left to
      the cryptographic assumptions: that an accepted Base receipt has such
      a table (knowledge soundness of the Slab proof under the Base key,
      and Fiat–Shamir for its transcript), and that the key's Keccak
      coprocessor computes `perm`.
    * `step`: an accepted Step shell exposes a child statement `g` of some
      kind `κ`, the child's key digest selected by `κ`, the line-fold
      equations of `Link`, size `old + 1`, the registered relation `R` from
      `g.state` to `f.state` publishing `f.pub`, the digest equation, and
      the child verifier's proof-dependent equations. A theorem for the
      Step key of a tree registration at `R := Hashed.Relation (portHash
      perm) c p hs`, `H := stepDigest perm`: `CycleStep.step_field` proves
      this field for the experiment whose Step shells are the tables on
      which the key's Lean pieces and gate hold (`Work.template`,
      `quadStepGate`, `Line.template`, `Line.Bind`, `Line.Answers`,
      `Line.Publish`, `Header.template`) at the tape of the table's two
      challenges, with the play and `pending` the shell records under the
      digest the child verifier absorbs from its header;
      `CycleBase.base_field` stays a theorem on the same experiment, the
      Step shells being under another digest.
      For the Step key of a chain registration (`stepGate`, one selector)
      `CycleStep.chain_step_field` and `chain_base_field` do the same, and
      the chain `example` of `CycleStep` fills `base`, `step`, `join` and
      `shared`. Left to the cryptographic
      assumptions: that an accepted Step receipt is such a shell (knowledge
      soundness of the Slab proof under the Step key, Fiat–Shamir for the
      transcript that absorbs the child's statement, the fresh point, both
      answers and the quotient before drawing `b` and `t`), and the key's
      Keccak coprocessor computing `perm`.
    * `join`: an accepted Join shell over closed receipts exposes
      `k.fan .closed` children (`Child`) in order, their subtree coins
      stacked below the node's own (`stacked`, `drawn`), the line fold
      `Fan` of their links and merges, size the sum of the children's sizes
      plus one per application of the join program, the comb `Comb` of the
      children's frames into the statement, and every child verifier's
      proof-dependent equations, each on its own tape (`placed`).
      A theorem for the Join key of a tree registration at `J :=
      Hashed.Relation (portHash perm) c p hs (l ++ r)`, `G := joinDigest
      perm`: `CycleJoin.join_field` proves this field for the experiment
      whose Join shells are the tables on which the key's Lean pieces and
      gate hold (`Work.template` at `n - 1` copies, `fanGate n own`, per
      child `Line.template`, `Line.Bind`, `Line.Answers`, per merge
      `Line.template` and `Line.Merge`, and `Line.Publish`) on the tape of
      the merges' challenges above the children's links, with the plays
      and each child's `pending` the shell records: `Links`, `Merges`, the
      size, `Comb` (`CycleWork.comb_sound`) and each child's statement read
      from its pins are theorems about those pieces. Left to the
      cryptographic assumptions: that an accepted Join receipt is such a
      shell (knowledge soundness of the Slab proof under the Join key,
      Fiat–Shamir for the transcript that absorbs each child's statement,
      fresh point, answers and quotient before its `b` and `t`, and each
      merge's quotient before its coin), and the Keccak coprocessor
      computing `perm`. The last `example` of `CycleJoin` fills `base`,
      `step`, `join` and `shared` on one experiment.
    * `shared`: an accepted shared-opening Join shell exposes the same as
      `join` for `k.fan .shared` children, except that their equations hold
      only together, as `pooled`: no child has an opening of its own.
      `CycleJoin.shared_field` proves the rows of this field as
      `join_field` does, for the experiment whose shared-opening shells
      record `pooled` of the children. What `pooled` records is discharged
      by the same parties as `join`, with the in-circuit
      verifier of one opening of all the roots (`dsig_binfield::pcs::forest`)
      in place of the children's opening verifiers. That verifier is
      lowered: `dsig-sheetpan`'s `wrap::successor::wire_pool` registers, for
      the fourth key, each table's claim, weight and stage-0 paths, and once
      the rounds, later trees and final codeword of an opening of one table.
      Its rows that are particular to several tables are two Lean pieces,
      `Dsig.Sheetpan.Forest.head` and `fibers`, and every table's lane fold
      and the rounds of the one opening are a third,
      `Dsig.Sheetpan.Opening.rounds`. On every table satisfying them, the
      claim after the index rounds, the index weights, the final check and
      the combination of the tables' stage-0 folds are those of the
      protocol (`Dsig.Sheetpan.ForestSound.head_claim`, `head_weights`,
      `head_check`, `fibers_sound`; in this project's terms
      `ForestIndex.head_claim_rounds`, `head_weights_coef`,
      `head_check_remaining`), each table's value is the multilinear
      extension of its 64 lane evaluations at the point's six low
      coordinates (`Dsig.Sheetpan.OpeningSound.lanes_value`,
      `lanes_value_eq`), and the claim after the opening's rounds is the
      start claim carried through `pcs::fold_challenge` and
      `pcs::sumcheck_challenge` (`OpeningSound.rounds_claim`,
      `sent_foldC0`). Still hand-written rows, and not Lean statements:
      the transcript that binds these cells to the stream's coins, each
      table's sigma at alpha, the ring coefficients and the packed weight,
      the final polynomial's value, the paths and leaf hashes, the folds of
      the opened fibers and the selectors; and that the key registers the
      pieces at the cells the stream's coins occupy. The Rust keys register
      two or four children (`Cycle::register_tree_with`).
    * `resolve`: at a kind the registration has, a child's proof-dependent
      equations together with the two exact static answers are a full
      acceptance of the child. This is the completeness direction of the
      split of the child verifier into a proof-dependent part and the
      registered polynomial `Maps::at`, whose values at the Rust keys are
      `KeyWeight.Key.weight` and `Key.correction` (`Query::evaluate_at`,
      `UnifiedStepCo::linear_query` at lifted ladders).
      `CycleResolve.resolve_field` proves this field for every experiment
      whose `pending` is a child verifier's proof-dependent equations
      (`Experiment.verifying`), under two hypotheses kept outside
      `Residual`: `CycleResolve.Split` (those equations at the exact static
      answers of a key are acceptance under that key's digest;
      `CycleUnified.split` proves it for the cycle child verifier whose
      unified argument is `Dsig.Verifier.UnifiedDyn.dyn`, with its other
      coprocessors and its opening a parameter, for every registration
      whose maps are its keys' static values) and `CycleResolve.Extraction`
      (knowledge soundness of the Slab proof under the child's key and
      Fiat–Shamir for its transcript, the assumption the other fields leave
      outside). The shells record each child's statement, the child
      verifier's queried coordinates and the proposed answers
      (`CycleStep.Records`); the point part of `pending` follows from the
      Step and Join keys' rows, which make the child's fresh point a fresh
      point of the registration's geometry over those coordinates
      (`CycleStep.fresh_of_bind`), where the key's point maps read the key
      at them (`CycleUnified.Parts.reads`).
      `CycleUnified.tree_residual` has the five fields other than
      `resolve2` for a tree registration over any Base and Step shells,
      their two fields taken as hypotheses.
    * `resolve2`: the pooled equations of a Join's children together with
      the exact static answers of every child, each of a kind the
      registration has, are a full acceptance of each,
      on its own tape. `CyclePool.resolve2_field` proves it for every
      experiment whose `pooled` is `CyclePool.Pool.pooled` (per child a
      recorded held proof: its unified argument at the proposed answers with
      the key read at the fresh point, its KeccakCo and PointerLinkCo, leaving
      its table claim; and one forest opening of all their roots at those
      claims), from `CycleUnified.Registered` (through `CycleUnified.split`)
      and `CyclePool.PoolExtraction`. `CyclePool.pool_extraction` derives
      that from `CycleResolve.Extraction`, the hypothesis `resolve` has, and
      `CyclePool.Closes`: an accepted pool opening gives each member an
      accepted opening of its own. `CyclePool.tree_residual` has all six
      fields for a tree registration; `Solana.SlotLeaf.slot_residual` is its
      instance for slot leaves under the bank fold's Join keys.
      Toward `Closes`, in Lean, over `2^k` tables: the coin that batches the
      tables leaves a false claim of one table false outside `2^k - 1`
      values (`ForestIndex.batch_claims`, `batchExc_bound`); a false
      batched claim stays false through the `k` rounds over the table index
      unless a coin falls in its round's set of at most two
      (`ForestIndex.rounds_sound`, `exc_bound`; counted over adaptive
      messages by `rounds_count`; `ForestRound.round_bound` is one round of
      one pair); the table that remains is the index-weighted sum of the
      tables (`ForestIndex.remaining`); together, a true claim of that
      combined table at the remaining point makes every table's claim true
      when no coin is exceptional (`ForestIndex.forest_claims`; from the
      cell `claimOut` to every cell `sigma_i` of the emitted
      `Dsig.Sheetpan.Forest.head`, `ForestIndex.head_tables`). Of the
      in-circuit verifier of that opening, the lane checks and the
      sum-check rounds are Lean statements about the rows the key loads
      (`Dsig.Sheetpan.OpeningSound.lanes_value_eq`, `rounds_claim`); its
      transcript binding, ring coefficients, packed weight, paths, leaf
      hashes, folds and selectors are hand-written rows (`shared`), and so
      is the placement of `Forest.head` at the children's table claims
      (`successor::record_pool`, `wire_pool`). Not in Lean: the opening of
      that combined table, and the proximity of the combined stage-0 word
      (the line proximity gap the Rust module documentation cites).

    `step`, `join` and `shared` are asked only of a registration that has
    the key (`KeyList.Has`): a chain registration has no Join keys, and a
    receipt of a kind the registration lacks is not accepted (`Decision`).

    Empty experiments satisfy all six fields. The theorems below are
    therefore about whatever experiments do satisfy them, and say nothing
    until the lowering is established for the real keys. -/
structure Residual (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (e : Experiment A ι) : Prop where
  base : BaseField L k p e
  step : StepField R H k p e
  join : k.Has (.join .closed) → ∀ tape a f new out, e.shell tape (k.digest (.join .closed)) a f new out →
    ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .closed ∧
      tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
      Fan k p (stacked [] cs) cs ss out ∧
      value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
      Comb J G (cs.map Child.frame) f ∧
      ∀ q ∈ placed [] cs,
        e.pending q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry q.2.x q.2.w q.2.c
  shared : k.Has (.join .shared) → ∀ tape a f new out,
    e.shell tape (k.digest (.join .shared)) a f new out →
    ∃ (cs : List (Child ι)) (ss : List E), cs.length = k.fan .shared ∧
      tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
      Fan k p (stacked [] cs) cs ss out ∧
      value new = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
      Comb J G (cs.map Child.frame) f ∧
      e.pooled ((placed [] cs).map (Child.pending k)) a
  resolve : ∀ tape a g n prev x κ, k.Has κ →
    e.pending tape (k.digest κ) a g n prev x ((k.of κ).weight x) ((k.of κ).correction x) →
    e.openBad ∨ e.shell tape (k.digest κ) a g n prev
  resolve2 : ∀ a (cs : List (Child ι)),
    (∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x) →
    e.pooled ((placed [] cs).map (Child.pending k)) a →
    e.openBad ∨ ∀ q ∈ placed [] cs, e.shell q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry

variable {R : List Word → List Word → List Word → Prop}
  {J : List Word → List Word → List Word → List Word → Prop}
  {L : Leaf} {H : Compress} {G : Combine} {k : KeyList ι}

/-- **A leaf that carries nothing.** A Base key whose accepted shells
    admit their start unconditionally and carry `neutral` satisfies the
    `base` field: the carried-claim premise is not needed. The registered
    Base key (`CycleBase.base_field`) is of this form. -/
theorem base_of_neutral {e : Experiment A ι} {p : Play ι deg}
    (h : ∀ tape a f c y, e.shell tape (k.digest .base) a f c y →
      ∃ s, e.start a s ∧ f.state = s ∧ f.digest = L s ∧ value c = 0 ∧ y = neutral) :
    BaseField L k p e :=
  fun tape a f c y sh =>
    let ⟨s, st, hs, dg, z, _⟩ := h tape a f c y sh
    ⟨s, hs, dg, z, fun _ _ => st⟩

/-- The extracted lineage of an accepted receipt: leaves at starts the
    registration admits, with the leaf digest of their start, and one
    application of `R`, or a comb of applications of `J`, with a true carry
    at every node, leaves included. A Join node records which Join key accepted it and
    that its children are as many as that key's arity. -/
inductive History (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (e : Experiment A ι) (a : A) :
    List E → Counter → Frame → Carry ι → Prop where
  | leaf {tape f c y} (s : List Word) : value c = 0 → e.start a s → f.state = s →
      f.digest = L s → y.Holds k.blended → History R J L H G k e a tape c f y
  | step {past old g prev b t new f out} :
      History R J L H G k e a past old g prev →
      value new = value old + 1 →
      R g.state f.pub f.state → H g.digest f.pub f.state = f.digest →
      out.Holds k.blended →
      History R J L H G k e a (t::b::past) new f out
  | join {cs : List (Child ι)} {ss : List E} {new : Counter} {f : Frame} {out : Carry ι}
      (o : Opening) :
      cs.length = k.fan o →
      (∀ q ∈ placed [] cs, History R J L H G k e a q.1 q.2.count q.2.frame q.2.carry) →
      value new = (cs.map fun c => value c.count).sum + (cs.length - 1) →
      Comb J G (cs.map Child.frame) f →
      out.Holds k.blended →
      History R J L H G k e a (ss.reverse ++ drawn (stacked [] cs) cs) new f out

theorem History.reaches {e : Experiment A ι} {a : A}
    {tape : List E} {count : Counter} {f : Frame} {y : Carry ι}
    (tr : History R J L H G k e a tape count f y) :
    y.Holds k.blended ∧
    ∃ log : Log, log.size = value count ∧ Run R J (e.start a) log f.state ∧
      log.digest L H G = f.digest := by
  induction tr with
  | leaf s z st hs dg hy =>
    refine ⟨hy, .leaf s, by simp [Log.size, z], ?_, ?_⟩
    · rw [hs]
      exact .leaf st
    · rw [dg]
      rfl
  | step _ inc rel dig ok ih =>
    obtain ⟨_,log,n,run,d⟩ := ih
    refine ⟨ok, .step log _ _, by simp [Log.size, n, inc], .step run rel, ?_⟩
    simp only [Log.digest, d]
    exact dig
  | @join cs ss new f out o _ _ inc comb ok ih =>
    cases cs with
    | nil => exact absurd comb.two_le (by simp)
    | cons c rest =>
      obtain ⟨_, l0, n0, run0, dig0⟩ := ih (c.coins ++ [], c) List.mem_cons_self
      have kids : ∀ d ∈ rest, ∃ log : Log, log.size = value d.count ∧
          Run R J (e.start a) log d.frame.state ∧ log.digest L H G = d.frame.digest := by
        intro d hd
        obtain ⟨tape, mem⟩ := mem_placed (before := c.coins ++ []) hd
        obtain ⟨_, log, n, run, dig⟩ := ih (tape, d) (List.mem_cons_of_mem _ mem)
        exact ⟨log, n, run, dig⟩
      obtain ⟨log, n, run, dig⟩ := Comb.logs rest c.frame l0 comb run0 dig0 kids
      refine ⟨ok, log, ?_, run, dig⟩
      rw [n, n0, inc]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- What either Join key leaves of an accepted shell with a true carry and
    no earlier fold failure, for a key of arity `n`: `n` children in order,
    each an accepted shell on its own tape with a true carry and a kind the
    registration has, the tape of
    the node (`n - 1` merge coins over two coins per child over the
    children's subtrees), no fold failure below the node's coins, the size
    and the comb of the children's frames into the statement. -/
def Children (J : List Word → List Word → List Word → List Word → Prop) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (e : Experiment A ι) (a : A) (n : Nat)
    (tape : List E) (f : Frame) (count : Counter) : Prop :=
  ∃ (cs : List (Child ι)) (ss : List E), cs.length = n ∧ ss.length + 1 = n ∧
    tape = ss.reverse ++ drawn (stacked [] cs) cs ∧
    (∀ q ∈ placed [] cs, e.shell q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry ∧
      q.2.carry.Holds k.blended ∧ k.Has q.2.kind) ∧
    ¬Leak (budget deg) p k.blended (stacked [] cs) ∧
    value count = (cs.map fun c => value c.count).sum + (cs.length - 1) ∧
    Comb J G (cs.map Child.frame) f

/-- **A Join over closed receipts.** Each child is accepted on its own:
    its proof-dependent equations, which include its own opening, hold
    separately (`Residual.join`), and its exact static answers alone make
    it an accepted shell (`Residual.resolve`). Anyone holding the
    children's receipts may join them: nothing is required of who made the
    children or of what the prover holds beyond their bytes. Holds for
    every arity `k.fan .closed`.
    Undischarged premise: `Residual` (fields `join`, `resolve`). -/
theorem closed_children {e : Experiment A ι} {p : Play ι deg}
    (res : Residual R J L H G k p e) (a : A) (tape : List E) (f : Frame)
    (count : Counter) (y : Carry ι)
    (has : k.Has (.join .closed)) (outer : e.shell tape (k.digest (.join .closed)) a f count y)
    (last : y.Holds k.blended) (clean : ¬Leak (budget deg) p k.blended tape)
    (hOpen : ¬ e.openBad) :
    Children J G k p e a (k.fan .closed) tape f count := by
  obtain ⟨cs, ss, arity, rfl, fan, inc, comb, pend⟩ := res.join has tape a f count y outer
  obtain ⟨ok, each⟩ := unfan fan clean last
  refine ⟨cs, ss, arity, by rw [← arity]; exact fan.count, rfl, fun q mem => ?_, ok, inc, comb⟩
  obtain ⟨holds, hw, hc, hk⟩ := each q.2 (placed_mem mem)
  have pq := pend q mem
  rw [hw, hc] at pq
  exact ⟨(res.resolve q.1 a q.2.frame q.2.count q.2.carry q.2.x q.2.kind hk pq).resolve_left hOpen,
    holds, hk⟩

/-- **A shared-opening Join.** The children are accepted only together:
    the equations of every child verifier and the one opening of all the
    committed tables hold as one fact (`Residual.shared`), and the exact
    static answers of every child are needed before any is an accepted
    shell (`Residual.resolve2`, off `e.openBad`). No child has an opening of its own, so no
    receipt of a child exists: the prover of the Join holds every table.
    The conclusion is the one of `closed_children`, at the arity
    `k.fan .shared`.
    Undischarged premise: `Residual` (fields `shared`, `resolve2`). -/
theorem shared_children {e : Experiment A ι} {p : Play ι deg}
    (res : Residual R J L H G k p e) (a : A) (tape : List E) (f : Frame)
    (count : Counter) (y : Carry ι)
    (has : k.Has (.join .shared)) (outer : e.shell tape (k.digest (.join .shared)) a f count y)
    (last : y.Holds k.blended) (clean : ¬Leak (budget deg) p k.blended tape)
    (hOpen : ¬ e.openBad) :
    Children J G k p e a (k.fan .shared) tape f count := by
  obtain ⟨cs, ss, arity, rfl, fan, inc, comb, pool⟩ := res.shared has tape a f count y outer
  obtain ⟨ok, each⟩ := unfan fan clean last
  have acc := (res.resolve2 a cs
    (fun c mem => ⟨(each c mem).2.2.2, (each c mem).2.1, (each c mem).2.2.1⟩) pool).resolve_left hOpen
  exact ⟨cs, ss, arity, by rw [← arity]; exact fan.count, rfl,
    fun q mem => ⟨acc q mem, (each q.2 (placed_mem mem)).1, (each q.2 (placed_mem mem)).2.2.2⟩, ok, inc, comb⟩

private theorem lineage {e : Experiment A ι} {p : Play ι deg}
    (localOK : Residual R J L H G k p e) (hOpen : ¬ e.openBad) (a : A) (n : Nat) :
    ∀ (tape : List E), tape.length = n → ∀ (κ : Kind) (count : Counter) (f : Frame)
      (y : Carry ι), k.Has κ → e.shell tape (k.digest κ) a f count y → y.Holds k.blended →
      ¬Leak (budget deg) p k.blended tape → History R J L H G k e a tape count f y := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro tape len κ count f y has outer last clean
    cases κ with
    | base =>
      obtain ⟨s,hs,dg,z,st⟩ := localOK.base tape a f count y outer
      exact .leaf s z (st last clean) hs dg last
    | step =>
      obtain ⟨t,b,past,g,old,κ',prev,x,w,c,rfl,h,inc,rel,dig,pend⟩ :=
        localOK.step has tape a f count y outer
      obtain ⟨ok,holds,hw,hc⟩ := unwind h clean last
      rw [hw,hc] at pend
      have acc := (localOK.resolve past a g old prev x κ' h.flag.lt pend).resolve_left hOpen
      have shorter : past.length < n := by
        simp only [List.length_cons] at len
        omega
      exact .step (ih past.length shorter past rfl κ' old g prev h.flag.lt acc holds ok) inc rel dig last
    | join o =>
      have kids : Children J G k p e a (k.fan o) tape f count := by
        cases o with
        | closed => exact closed_children localOK a tape f count y has outer last clean hOpen
        | shared => exact shared_children localOK a tape f count y has outer last clean hOpen
      obtain ⟨cs, ss, arity, _, rfl, accepted, ok, inc, comb⟩ := kids
      refine .join o arity (fun q mem => ?_) inc comb last
      obtain ⟨acc, holds, hk⟩ := accepted q mem
      obtain ⟨pre, eq⟩ := placed_suffix mem
      have shorter : q.1.length < n := by
        have pos : 0 < cs.length := List.length_pos_of_mem (placed_mem mem)
        have hl := congrArg List.length eq
        simp only [List.length_append, List.length_reverse, drawn_length, hl] at len hl
        omega
      exact ih q.1.length shorter q.1 rfl q.2.kind q.2.count q.2.frame q.2.carry hk acc holds
        (fun hh => ok (by rw [eq]; exact Leak.append pre hh))

/-- **Full induction at any node.** An accepted shell of any kind the
    registration has, with a true final carry, no opening bad event (`¬ e.openBad`),
    and no earlier fold failure has a complete lineage.
    The measure is the tape: no assumption is made about any child. -/
theorem induction_at {e : Experiment A ι} {p : Play ι deg}
    (localOK : Residual R J L H G k p e) (hOpen : ¬ e.openBad) (a : A)
    (tape : List E) (κ : Kind) (count : Counter) (f : Frame) (y : Carry ι) (has : k.Has κ)
    (outer : e.shell tape (k.digest κ) a f count y)
    (last : y.Holds k.blended) (clean : ¬Leak (budget deg) p k.blended tape) :
    History R J L H G k e a tape count f y :=
  lineage localOK hOpen a tape.length tape rfl κ count f y has outer last clean

#assert_std_axioms base_of_neutral closed_children shared_children History.reaches induction_at

/-! ## The failure event and its count -/

/-- Fresh-coins line-fold risk after local extraction (off the opening bad event `e.openBad`).
    Counted by `failures` and bounded over the line-fold coins by `adaptive`. -/
def LineFailure (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (κ : Kind) (count : Counter) (coins : List E) : Prop :=
  ∃ (e : Experiment A ι) (a : A) (f : Frame) (y : Carry ι), Residual R J L H G k p e ∧
    ¬ e.openBad ∧ k.Has κ ∧ e.shell coins.reverse (k.digest κ) a f count y ∧ y.Holds k.blended ∧
    ¬ History R J L H G k e a coins.reverse count f y

/-- Opening-coin bad event for an accepted shell on the fixed experiment `e` (e.g., an exceptional
    batching or index-round coin in an accepted shared-opening forest opening, or a child BinPcs
    opening soundness failure). Parameterized by `e` (never existentially quantified over arbitrary
    experiments) so flipping `openBad` on an unrelated experiment cannot trigger `OpenFailure`. -/
def OpenFailure {A : Type} (e : Experiment A ι)
    (k : KeyList ι) (κ : Kind) (count : Counter) (coins : List E) : Prop :=
  e.openBad ∧ ∃ (a : A) (f : Frame) (y : Carry ι),
    k.Has κ ∧ e.shell coins.reverse (k.digest κ) a f count y ∧ y.Holds k.blended

/-- Combined receipt failure event for experiment `e`: either a line-fold failure (`LineFailure`,
    counted over the line-fold coins by `adaptive`) or `e`'s opening-coin bad event (`OpenFailure`,
    empty whenever `¬ e.openBad`, and bounded over the opening's coins on `forestPool` by
    `CyclePool.forest_pool_bad_count_le`). -/
def Failure {A : Type} (e : Experiment A ι) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (κ : Kind) (count : Counter) (coins : List E) : Prop :=
  LineFailure A R J L H G k p κ count coins ∨ OpenFailure e k κ count coins

theorem failure_iff_lineFailure {A : Type} {e : Experiment A ι}
    {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    {L : Leaf} {H : Compress} {G : Combine}
    {k : KeyList ι} {p : Play ι deg} {κ : Kind} {count : Counter} {coins : List E}
    (hNoOpen : ¬ e.openBad) :
    Failure e R J L H G k p κ count coins ↔ LineFailure A R J L H G k p κ count coins := by
  unfold Failure OpenFailure
  exact ⟨fun h => h.elim id (fun ho => absurd ho.1 hNoOpen), Or.inl⟩

private noncomputable def escaped (k : KeyList ι) (p : Play ι deg) (coins : List E) : Bool := by
  classical
  exact decide (Leak (budget deg) p k.blended coins.reverse)

private theorem escape (k : KeyList ι) (p : Play ι deg)
    (hw : Bounded (deg + 2) k.blended.weight) (hc : Bounded (deg + 1) k.blended.correction)
    (S : List E) (nd : S.Nodup) (pre : List E)
    (clean : escaped k p pre = false) :
    (S.filter fun t => escaped k p (pre ++ [t])).length ≤ budget deg pre.length := by
  classical
  have old : ¬ Leak (budget deg) p k.blended pre.reverse := by simpa [escaped] using clean
  have esc (t) (h : escaped k p (pre ++ [t]) = true) :
      ((p pre).cost ≤ budget deg pre.length ∧ ¬ (p pre).valid k.blended) ∧
      ((p pre).out t).Holds k.blended := by
    simpa [escaped,Leak,old] using h
  by_cases ex : ∃ t, escaped k p (pre ++ [t]) = true
  · obtain ⟨t,h⟩ := ex
    obtain ⟨⟨cost,bad⟩,_⟩ := esc t h
    refine Nat.le_trans ?_ (Nat.le_trans (step_bound S nd k.blended hw hc (p pre) bad) cost)
    apply Twist.length_filter_mono
    exact fun x _ hx => decide_eq_true (esc x hx).2
  · rw [List.filter_eq_nil_iff.mpr (fun t _ h => ex ⟨t,h⟩)]
    exact Nat.zero_le _

/-- Coin tapes of `rounds` coins on which a receipt of kind `κ` and size
    `count` is accepted without a lineage. A Step draws two coins and adds
    one to the size; a Join of `n` children draws `3n - 1` (two per child
    and one per merge) and adds `n - 1`, and `3n - 1 ≤ 5 (n - 1)` for
    `n ≥ 2`, so the experiment of a receipt of size `s` has at most `5 * s`
    rounds besides the coins its leaves draw to fold their own carried
    claims (none for a leaf that carries one claim or `neutral`). -/
noncomputable def failures (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine) (k : KeyList ι) (p : Play ι deg) (κ : Kind) (count : Counter)
    (rounds : Nat) (S : List E) : Nat := by
  classical
  exact ((Twist.tuples S rounds).filter fun xs =>
    decide (LineFailure A R J L H G k p κ count xs)).length

/-- Divide by |S|^(rounds+1) for the conditional algebraic loss: at most
    `(deg + 2) * rounds / |S|`. Every round is charged the line degree
    `deg + 2` (81 for the default play), which
    is exact for fold rounds and generous for projection rounds.
    Using leak prefixes instead of assuming a correct complete trace
    is essential. A false fresh answer can block predecessor extraction.
    Undischarged premises: `Residual` (inside `LineFailure`) and the degree
    bounds `hw`, `hc` of the registered maps, which no theorem establishes
    for the Rust keys (docs/notes/cycle-degree.md argues them by hand). -/
theorem adaptive (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (κ : Kind) (count : Counter) (rounds : Nat)
    (hw : Bounded (deg + 2) k.blended.weight) (hc : Bounded (deg + 1) k.blended.correction)
    (S : List E) (nd : S.Nodup) :
    failures A R J L H G k p κ count rounds S * S.length ≤
      (deg + 2) * rounds * S.length^rounds := by
  classical
  let h := escaped k p
  have inc : failures A R J L H G k p κ count rounds S ≤
      ((Twist.tuples S rounds).filter h).length := by
    unfold failures
    apply Twist.length_filter_mono
    intro tape _ ha
    obtain ⟨e, a, f, y, ok, hOpen, has, outer, final, bad⟩ := of_decide_eq_true ha
    unfold h escaped
    apply decide_eq_true
    apply Classical.byContradiction
    intro clean
    exact bad (induction_at ok hOpen a _ κ count f y has outer final clean)
  have init : h [] = false := by simp [h,escaped,Leak]
  have b := Twist.rbr_count S h (budget deg) rounds (fun pre _ c => escape k p hw hc S nd pre c)
    rounds [] (by simp) init
  rw [Twist.countLive_eq_filter_length] at b
  simp only [List.nil_append,List.length_nil] at b
  rw [Twist.degSum_const (budget deg) (deg + 2) rounds 0 (fun _ _ => rfl), Nat.mul_comm rounds (deg + 2)] at b
  exact Nat.le_trans (Nat.mul_le_mul_right S.length inc) b

set_option exponentiation.threshold 321 in
/-- `adaptive` over all of GF(2^320). Same undischarged premises. -/
theorem full_field (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (κ : Kind) (count : Counter) (rounds : Nat)
    (hw : Bounded (deg + 2) k.blended.weight) (hc : Bounded (deg + 1) k.blended.correction) :
    failures A R J L H G k p κ count rounds BinExt320.elems * 2^320 ≤
      (deg + 2) * rounds * (2^320)^rounds := by
  have h := adaptive A R J L H G k p κ count rounds hw hc BinExt320.elems BinExt320.nodup_elems
  rw [BinExt320.length_elems] at h
  exact h

noncomputable def experimentFailures {A : Type} (e : Experiment A ι)
    (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine) (k : KeyList ι) (p : Play ι deg)
    (κ : Kind) (count : Counter) (rounds : Nat) (S : List E) : Nat := by
  classical
  exact ((Twist.tuples S rounds).filter fun xs =>
    decide (Failure e R J L H G k p κ count xs)).length

/-- Non-vacuity coin-count bound for `Failure e ...` on any experiment `e` with `¬ e.openBad`
    (including every default `openBad := False` experiment). -/
theorem adaptive_experiment {A : Type} (e : Experiment A ι) (hNoOpen : ¬ e.openBad)
    (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (p : Play ι deg) (κ : Kind) (count : Counter) (rounds : Nat)
    (hw : Bounded (deg + 2) k.blended.weight) (hc : Bounded (deg + 1) k.blended.correction)
    (S : List E) (nd : S.Nodup) :
    experimentFailures e R J L H G k p κ count rounds S * S.length ≤
      (deg + 2) * rounds * S.length^rounds := by
  classical
  have hEq : experimentFailures e R J L H G k p κ count rounds S =
      failures A R J L H G k p κ count rounds S := by
    unfold experimentFailures failures
    congr 1
    apply List.filter_congr
    intro xs _
    exact decide_eq_decide.mpr (failure_iff_lineFailure hNoOpen)
  rw [hEq]
  exact adaptive A R J L H G k p κ count rounds hw hc S nd

#assert_std_axioms failure_iff_lineFailure adaptive full_field adaptive_experiment

/-! ## What a receiver obtains -/

variable {p : Play ι deg} {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : Counter} {coins : List E}

/-- Kind and size are read by the receiver. The kind is one the
    registration has, and the outer proof has to use the key of that kind
    and finish the line claim. -/
def Decision (k : KeyList ι) (e : Experiment A ι) (a : A) (f : Frame) (κ : Kind)
    (count : Counter) (coins : List E) : Prop :=
  k.Has κ ∧ ∃ y, e.shell coins.reverse (k.digest κ) a f count y ∧ y.Holds k.blended

/-- **The statement of an accepted receipt, for any registered relations.**
    Outside the failure event the state is the root of a tree with exactly
    `value count` inner nodes, every leaf at a start the registration
    admits under the anchor, Steps applying `R` and Joins applying `J`,
    whose leaves' starts and published words have tree digest `f.digest`.
    Undischarged premise: `Residual`. -/
theorem reaches (res : Residual R J L H G k p e) (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e R J L H G k p κ count coins) :
    ∃ log : Log, log.size = value count ∧
      Run R J (e.start a) log f.state ∧ log.digest L H G = f.digest := by
  obtain ⟨has, y, accepted, last⟩ := ok
  have hOpen : ¬ e.openBad := fun ho => clean (Or.inr ⟨ho, a, f, y, has, accepted, last⟩)
  have tr : History R J L H G k e a coins.reverse count f y :=
    Classical.byContradiction fun h =>
      clean (Or.inl ⟨e, a, f, y, res, hOpen, has, accepted, last, h⟩)
  exact tr.reaches.2

/-- A registration without a Join key: the state is reached from a start
    `s` the registration admits by exactly `value count` applications of
    `R` whose published words have rolling digest `f.digest` from the leaf
    digest `L s`.
    Undischarged premise: `Residual`. -/
theorem reaches_chain (res : Residual R (fun _ _ _ _ => False) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e R (fun _ _ _ _ => False) L H G k p κ count coins) :
    ∃ s es, e.start a s ∧ es.length = value count ∧
      Executed R s es f.state ∧ rolling H (L s) es = f.digest := by
  obtain ⟨log,n,run,d⟩ := reaches res ok clean
  obtain ⟨s,es,st,len,exec,roll⟩ := run.chain L H G (fun _ _ _ _ h => h)
  exact ⟨s,es,st,len.trans n,exec,roll.trans d⟩

/-- A separately retained tree of requests, with the start of each of its
    leaves, fixes the digest. A different executed tree gives a collision
    among the digest inputs evaluated for the two trees.
    Undischarged premise: `Residual`. -/
theorem checked_tree (res : Residual R J L H G k p e) (ok : Decision k e a f κ count coins)
    (want : Log) (pinned : want.digest L H G = f.digest) :
    Run R J (e.start a) want f.state ∨
    (∃ log : Log, log.size = value count ∧ Run R J (e.start a) log f.state ∧
      Dsig.CollisionIn (Node.eval L H G) (log.nodes L H G ++ want.nodes L H G)) ∨
    Failure e R J L H G k p κ count coins := by
  by_cases fail : Failure e R J L H G k p κ count coins
  · exact .inr (.inr fail)
  obtain ⟨log, n, run, eq⟩ := reaches res ok fail
  rcases Log.inj L H G log want (eq.trans pinned.symm) with rfl | c
  · exact .inl run
  · exact .inr (.inl ⟨log, n, run, c⟩)

/-- The chain form: a retained start `s0` and request list fix the start,
    the length and the ordered digest. Something with their digest was executed,
    and whatever was, is what was asked, or it has a located collision with the
    receiver's inputs at one index, or its start is another one with one leaf digest.
    Undischarged premise: `Residual`. -/
theorem checked_request (res : Residual R (fun _ _ _ _ => False) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (s0 : List Word) (want : List Entry) (len : want.length = value count)
    (pinned : rolling H (L s0) want = f.digest) :
    ((∃ s es, e.start a s ∧ es.length = want.length ∧ Executed R s es f.state ∧ rolling H (L s) es = f.digest) ∧
      ∀ s es, es.length = want.length → rolling H (L s) es = f.digest →
        (s = s0 ∧ es = want) ∨ Clash H (L s) (L s0) es want ∨ (s ≠ s0 ∧ L s = L s0)) ∨
    Failure e R (fun _ _ _ _ => False) L H G k p κ count coins := by
  by_cases fail : Failure e R (fun _ _ _ _ => False) L H G k p κ count coins
  · exact .inr fail
  obtain ⟨s,es,st,n,exec,eq⟩ := reaches_chain res ok fail
  refine .inl ⟨⟨s,es,st,n.trans len.symm,exec,eq⟩, fun s es n eq => ?_⟩
  rcases unroll H (L s) (L s0) es want n (eq.trans pinned.symm) with ⟨leaf, rfl⟩ | clash
  · by_cases same : s = s0
    · exact .inl ⟨same, rfl⟩
    · exact .inr (.inr ⟨same,leaf⟩)
  · exact .inr (.inl clash)

#assert_std_axioms reaches reaches_chain checked_tree checked_request
end PanZk.Zkvm.CycleSound
