import PanZk.Zkvm.LineFold
import PanZk.Zkvm.TreeSound
import PanZk.Zkvm.CycleCounter
import PanZk.Zkvm.WordCompile

/-! # Induction for recursive trees of a registered program

One construction: a leaf key (Base), a Step key that verifies one child
and two Join keys that verify two, a five-word size, line folds carrying
one claim per receipt, a registered step program and a registered join
program. The two Join keys apply the same join program and differ in how
they open their children (`Opening`): one verifies each child's own
opening, so its children are closed receipts anyone may hold; the other
verifies one opening of both children's committed tables, which only a
prover that still holds those tables can produce. Everything here is quantified over the step relation `R`, the
join relation `J`, the digest functions `H` and `G`, the keys, the prover
strategy and the size. `Relation c ports` is the relation of a registered
word circuit, and `reaches` at those relations is the statement a
receiver obtains for any registration. A registration without a Join key
is the instance `J := fun _ _ _ _ => False`, where `reaches_chain` gives
the linear history. `CyclePayment` is one instance.

What is proved: if every accepted shell satisfies the local equations
collected in `Residual`, then an accepted receipt of size `n` is the root
of a tree with exactly `n` inner nodes, every leaf at the registered
start, every Step an application of `R`, every Join an application of
`J`, and the digest is the tree digest of the published words, except on
the event `Failure`, whose count over uniformly drawn fold challenges is
bounded by `adaptive`.

What is assumed is exactly `Residual` and the two degree bounds of
`adaptive`. Its docstring names who must discharge each field. No theorem
here is about a hand-written model of work rows: the step and join
relations are the satisfaction of the emitted circuits.
-/
namespace PanZk.Zkvm.CycleSound
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.LineFold PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.WordCompile (WordCircuit)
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

/-! ## Keys and the terminal claim -/

/-- How a Join key opens its two children. -/
inductive Opening where
  /-- Each child is a closed receipt: the Join verifies the child's own
      opening, as a Step does. -/
  | closed
  /-- Neither child was opened: the Join verifies one opening of the two
      committed tables, made by a prover that holds both. -/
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

def Kind.pick {α : Type} : Kind → α → α → α → α → α
  | .base, a, _, _, _ => a
  | .step, _, b, _, _ => b
  | .join .closed, _, _, c, _ => c
  | .join .shared, _, _, _, d => d

/-- The two selector coordinates of a fresh claim: the bits of the kind
    word 0, 1, 2, 3. -/
def Kind.lo : Kind → E
  | .step => 1
  | .join .shared => 1
  | _ => 0

def Kind.hi : Kind → E
  | .join _ => 1
  | _ => 0

variable {ι : Type}

abbrev Carry (ι : Type) := Claim ι
/-- Quotients have 80 coefficients: the registered line degree is 81. -/
abbrev Play (ι : Type) := Strategy ι 79

def neutral : Carry ι := ⟨fun _ => 0, 0, 0⟩

/-- `ι` indexes the point coordinates a receipt serializes, and `lo`, `hi`
    are the two that select the map. Mixed points use all four maps.
    `join` and `merge` are the digest and maps of the Join key over closed
    receipts, `shared` and `pooled` those of the shared-opening Join key. -/
structure Keys (ι : Type) where
  base : Digest
  step : Digest
  join : Digest
  shared : Digest
  lo : ι
  hi : ι
  first : Maps ι
  later : Maps ι
  merge : Maps ι
  pooled : Maps ι
  zero : first.weight (fun _ => 0) = 0

def Keys.digest (k : Keys ι) (κ : Kind) : Digest := κ.pick k.base k.step k.join k.shared

def Keys.of (k : Keys ι) (κ : Kind) : Maps ι := κ.pick k.first k.later k.merge k.pooled

/-- The four maps over the two selector coordinates: bilinear, so one
    degree in each selector whichever map a point selects. -/
def blend (lo hi : ι) (f g h i : (ι → E) → E) (x : ι → E) : E :=
  lerp (lerp (f x) (g x) (x lo)) (lerp (h x) (i x) (x lo)) (x hi)

def Keys.maps (k : Keys ι) : Maps ι :=
  ⟨blend k.lo k.hi k.first.weight k.later.weight k.merge.weight k.pooled.weight,
   blend k.lo k.hi k.first.correction k.later.correction k.merge.correction
     k.pooled.correction⟩

/-- The terminal decision in Maps::at uses the selectors after mixing
    weight and correction. It is linear in each selector even off the cube. -/
theorem terminal (k : Keys ι) (c : Carry ι) :
    c.Holds k.maps ↔ c.val = lerp
      (lerp (k.first.weight c.x + c.mix * k.first.correction c.x)
        (k.later.weight c.x + c.mix * k.later.correction c.x) (c.x k.lo))
      (lerp (k.merge.weight c.x + c.mix * k.merge.correction c.x)
        (k.pooled.weight c.x + c.mix * k.pooled.correction c.x) (c.x k.lo))
      (c.x k.hi) := by
  unfold Claim.Holds Keys.maps blend lerp
  simp only
  grind

theorem neutral_valid (k : Keys ι) : (neutral : Carry ι).Holds k.maps := by
  simp [terminal,neutral,k.zero]; grind

theorem at_kind (k : Keys ι) (κ : Kind) (x : ι → E)
    (hlo : x k.lo = κ.lo) (hhi : x k.hi = κ.hi) :
    k.maps.weight x = (k.of κ).weight x ∧
    k.maps.correction x = (k.of κ).correction x := by
  rcases κ with _ | _ | (_ | _) <;> simp only [Kind.lo, Kind.hi] at hlo hhi <;>
    simp [Keys.maps, blend, Keys.of, Kind.pick, hlo, hhi]

/-- Every round is charged the line degree. A projection round costs 1. -/
def budget (_ : Nat) : Nat := 81

/-! ## One verification of a child -/

/-- Two cuts per verified child. The fresh query and both proposed answers
    precede b. The quotient may depend on b, but must precede t. The
    selector coordinates of the fresh point are the bits of the child's
    kind. -/
structure Link (k : Keys ι) (play : Play ι) (past : List E) (b t : E)
    (κ : Kind) (a out : Carry ι) (x : ι → E) (w c : E) : Prop where
  flag : x k.lo = κ.lo ∧ x k.hi = κ.hi
  leaf : play past.reverse = .leaf x w c
  gate : ∃ (fresh : Carry ι) (q : List E) (size : q.length = 80) (h : Nat → E) (s : E),
    fresh.x = x ∧ fresh.mix = b ∧ Rows a fresh out w c t q h s ∧
    play (b :: past).reverse = .fold a fresh ⟨q⟩ size

variable {k : Keys ι} {play : Play ι} {past : List E} {b t : E}
  {κ : Kind} {a out : Carry ι} {x : ι → E} {w c : E}

theorem unwind (h : Link k play past b t κ a out x w c)
    (clean : ¬Leak budget play k.maps (t :: b :: past))
    (final : out.Holds k.maps) :
    ¬Leak budget play k.maps past ∧ a.Holds k.maps ∧
    w = (k.of κ).weight x ∧ c = (k.of κ).correction x := by
  obtain ⟨fresh,q,size,hor,s,fx,fb,rows,fold⟩ := h.gate
  obtain ⟨eq,merged⟩ := rows.correct
  have valid : (play (b :: past).reverse).valid k.maps := by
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
  have leaf : (play past.reverse).valid k.maps := by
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
  obtain ⟨hw,hc⟩ := at_kind k κ x h.flag.1 h.flag.2
  rw [h.leaf,Step.valid,hw,hc] at leaf
  exact ⟨fun hh => clean (.inl (.inl hh)),valid.1,leaf⟩

/-- Five cuts per Join: the left child's projection and fold, the right
    child's, and one fold of the two results. The last fold takes two
    carried claims, so its gate has no projection row: `Rows` is used at
    `weight := mR.val`, `correction := 0`, where that row is `0 = 0`. -/
structure Fork (k : Keys ι) (play : Play ι) (past : List E) (bL tL bR tR t3 : E)
    (κL κR : Kind) (aL aR out : Carry ι) (xL xR : ι → E) (wL cL wR cR : E) : Prop where
  parts : ∃ (mL mR : Carry ι) (q : List E) (size : q.length = 80) (h : Nat → E) (s : E),
    Link k play past bL tL κL aL mL xL wL cL ∧
    Link k play (tL :: bL :: past) bR tR κR aR mR xR wR cR ∧
    Rows mL mR out mR.val 0 t3 q h s ∧
    play (tR :: bR :: tL :: bL :: past).reverse = .fold mL mR ⟨q⟩ size

theorem unfork {bL tL bR tR t3 : E} {κL κR : Kind} {aL aR : Carry ι}
    {xL xR : ι → E} {wL cL wR cR : E}
    (h : Fork k play past bL tL bR tR t3 κL κR aL aR out xL xR wL cL wR cR)
    (clean : ¬Leak budget play k.maps (t3 :: tR :: bR :: tL :: bL :: past))
    (final : out.Holds k.maps) :
    ¬Leak budget play k.maps past ∧ aL.Holds k.maps ∧ aR.Holds k.maps ∧
    wL = (k.of κL).weight xL ∧ cL = (k.of κL).correction xL ∧
    wR = (k.of κR).weight xR ∧ cR = (k.of κR).correction xR := by
  obtain ⟨mL,mR,q,size,hor,s,left,right,rows,fold⟩ := h.parts
  obtain ⟨_,merged⟩ := rows.correct
  have valid : (play (tR :: bR :: tL :: bL :: past).reverse).valid k.maps := by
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
  obtain ⟨c2,hR,wr,cr⟩ := unwind right (fun hh => clean (.inl hh)) valid.2
  obtain ⟨c3,hL,wl,cl⟩ := unwind left c2 valid.1
  exact ⟨c3,hL,hR,wl,cl,wr,cr⟩

theorem Leak.append {n : Nat} {budget : Nat → Nat} {play : Strategy ι n} {m : Maps ι}
    {past : List E} (pre : List E) (h : Leak budget play m past) :
    Leak budget play m (pre ++ past) := by
  induction pre with
  | nil => exact h
  | cons t pre ih => exact .inl ih

#assert_std_axioms unwind unfork

/-! ## Statements, digests and executions -/

abbrev Hash := Fin 4 → Word

/-- The public tail of a receipt: state, the words published by the latest
    step, and the rolling digest. -/
structure Frame where
  state : List Word
  pub : List Word
  digest : Hash

/-- One step of the digest: previous digest, published words, new state.
    The Rust chain of one-block TurboSHAKE12 is one such function. Only its
    inputs are reasoned about, never its cryptographic quality. -/
abbrev Compress := Hash → List Word → List Word → Hash

structure Entry where
  pub : List Word
  after : List Word
  deriving DecidableEq

/-- Most recent entry first. -/
def rolling (H : Compress) : List Entry → Hash
  | [] => fun _ => 0
  | e :: es => H (rolling H es) e.pub e.after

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

/-- Two histories of equal length with one digest, differing first at a
    located pair of distinct inputs to `H` with equal outputs. -/
def Clash (H : Compress) (left right : List Entry) : Prop :=
  ∃ suffix x y xs ys, left = suffix ++ x :: xs ∧ right = suffix ++ y :: ys ∧
    xs.length = ys.length ∧ (rolling H xs, x) ≠ (rolling H ys, y) ∧
    H (rolling H xs) x.pub x.after = H (rolling H ys) y.pub y.after

theorem unroll (H : Compress) (left right : List Entry) (len : left.length = right.length)
    (eq : rolling H left = rolling H right) : left = right ∨ Clash H left right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons x xs ih =>
    cases right with
    | nil => simp at len
    | cons y ys =>
      have same : xs.length = ys.length := by simpa using len
      by_cases pre : (rolling H xs, x) = (rolling H ys, y)
      · obtain ⟨prev,rfl⟩ := Prod.mk.inj pre
        rcases ih ys same prev with rfl | ⟨tail,u,v,us,vs,hl,hr,mismatch⟩
        · exact .inl rfl
        · exact .inr ⟨x::tail,u,v,us,vs,by simp only [hl,List.cons_append],
            by simp only [hr,List.cons_append],mismatch⟩
      · exact .inr ⟨[],x,y,xs,ys,rfl,rfl,same,pre,eq⟩

#assert_std_axioms Executed.mono unroll

/-! ## Tree histories -/

/-- The digest step of a Join: left digest, right digest, published words,
    new state. -/
abbrev Combine := Hash → Hash → List Word → List Word → Hash

/-- What a tree of receipts published. A leaf publishes nothing. -/
inductive Log where
  | leaf
  | step (prev : Log) (pub after : List Word)
  | join (left right : Log) (pub after : List Word)

/-- The number of Step and Join nodes. -/
def Log.size : Log → Nat
  | .leaf => 0
  | .step p _ _ => p.size + 1
  | .join l r _ _ => l.size + r.size + 1

def Log.digest (H : Compress) (G : Combine) : Log → Hash
  | .leaf => fun _ => 0
  | .step p x t => H (p.digest H G) x t
  | .join l r x t => G (l.digest H G) (r.digest H G) x t

/-- Every leaf is at `s`, every Step applies `R` to its child's state and
    every Join applies `J` to its children's states. -/
inductive Run (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop) (s : List Word) :
    Log → List Word → Prop where
  | leaf : Run R J s .leaf s
  | step {p m x t} : Run R J s p m → R m x t → Run R J s (.step p x t) t
  | join {l r a b x t} : Run R J s l a → Run R J s r b → J a b x t →
      Run R J s (.join l r x t) t

theorem Run.mono {R Q : List Word → List Word → List Word → Prop}
    {J K : List Word → List Word → List Word → List Word → Prop}
    (sub : ∀ s x t, R s x t → Q s x t) (subj : ∀ l r x t, J l r x t → K l r x t)
    {s t : List Word} {log : Log} (h : Run R J s log t) : Run Q K s log t := by
  induction h with
  | leaf => exact .leaf
  | step _ rel ih => exact .step ih (sub _ _ _ rel)
  | join _ _ rel ihl ihr => exact .join ihl ihr (subj _ _ _ _ rel)

/-- Without joins a tree history is a chain. -/
theorem Run.chain {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    (H : Compress) (G : Combine) (none : ∀ l r x t, ¬ J l r x t)
    {s t : List Word} {log : Log} (h : Run R J s log t) :
    ∃ es, es.length = log.size ∧ Executed R s es t ∧ rolling H es = log.digest H G := by
  induction h with
  | leaf => exact ⟨[], rfl, .nil, rfl⟩
  | step _ rel ih =>
    obtain ⟨es, n, ex, roll⟩ := ih
    exact ⟨⟨_,_⟩ :: es, by simp [Log.size, n], .push ex rel, by simp [rolling, Log.digest, roll]⟩
  | join _ _ rel => exact absurd rel (none _ _ _ _)

/-- The input of one digest evaluation. -/
inductive Node where
  | leaf
  | step (d : Hash) (x t : List Word)
  | join (l r : Hash) (x t : List Word)

def Node.eval (H : Compress) (G : Combine) : Node → Hash
  | .leaf => fun _ => 0
  | .step d x t => H d x t
  | .join l r x t => G l r x t

def Log.node (H : Compress) (G : Combine) : Log → Node
  | .leaf => .leaf
  | .step p x t => .step (p.digest H G) x t
  | .join l r x t => .join (l.digest H G) (r.digest H G) x t

theorem Log.digest_node (H : Compress) (G : Combine) (u : Log) :
    u.digest H G = (u.node H G).eval H G := by
  cases u <;> rfl

/-- Two distinct digest inputs with one output, where the constant leaf
    digest counts as the output of the empty input. -/
def Collision (H : Compress) (G : Combine) : Prop :=
  ∃ m n : Node, m ≠ n ∧ m.eval H G = n.eval H G

/-- Two logs with one digest are equal or exhibit a collision. No size is
    compared: a leaf against an inner node is already a collision. -/
theorem Log.inj (H : Compress) (G : Combine) (u : Log) :
    ∀ v : Log, u.digest H G = v.digest H G → u = v ∨ Collision H G := by
  induction u with
  | leaf =>
    intro v eq
    cases v with
    | leaf => exact .inl rfl
    | step p x t => exact .inr ⟨.leaf, .step (p.digest H G) x t, by simp, eq⟩
    | join l r x t =>
      exact .inr ⟨.leaf, .join (l.digest H G) (r.digest H G) x t, by simp, eq⟩
  | step p x t ih =>
    intro v eq
    cases v with
    | leaf => exact .inr ⟨.step (p.digest H G) x t, .leaf, by simp, eq⟩
    | join l r y u =>
      exact .inr ⟨.step (p.digest H G) x t, .join (l.digest H G) (r.digest H G) y u,
        by simp, eq⟩
    | step q y u =>
      by_cases same : p.digest H G = q.digest H G ∧ x = y ∧ t = u
      · obtain ⟨d, rfl, rfl⟩ := same
        rcases ih q d with rfl | c
        · exact .inl rfl
        · exact .inr c
      · exact .inr ⟨.step (p.digest H G) x t, .step (q.digest H G) y u,
          by simpa using same, eq⟩
  | join l r x t ihl ihr =>
    intro v eq
    cases v with
    | leaf => exact .inr ⟨.join (l.digest H G) (r.digest H G) x t, .leaf, by simp, eq⟩
    | step q y u =>
      exact .inr ⟨.join (l.digest H G) (r.digest H G) x t, .step (q.digest H G) y u,
        by simp, eq⟩
    | join l' r' y u =>
      by_cases same : l.digest H G = l'.digest H G ∧ r.digest H G = r'.digest H G ∧
          x = y ∧ t = u
      · obtain ⟨dl, dr, rfl, rfl⟩ := same
        rcases ihl l' dl with rfl | c
        · rcases ihr r' dr with rfl | c
          · exact .inl rfl
          · exact .inr c
        · exact .inr c
      · exact .inr ⟨.join (l.digest H G) (r.digest H G) x t,
          .join (l'.digest H G) (r'.digest H G) y u, by simpa using same, eq⟩

#assert_std_axioms Run.mono Run.chain Log.inj

/-! ## The residual assumption and the induction -/

/-- A family of proof experiments under one fixed registration. `A` indexes
    the retained public anchor and `start` is the registered first state.
    The reverse tape identifying each shell is part of the extraction
    experiment, not an independently selectable string after the verifier
    has accepted: it is one linear order of the fold coins of the whole
    tree, each child's coins before its parent's and a left subtree before
    a right one. Pending means the compiled verifier's proof-dependent
    equations with proposed static answers. It does not include an
    external acceptance flag. -/
structure Experiment (A : Type) (ι : Type) where
  start : A → List Word
  sfq : A → Prop
  shell : List E → Digest → A → Frame → Counter → Carry ι → Prop
  pending : List E → Digest → A → Frame → Counter → Carry ι → (ι → E) → E → E → Prop
  /-- The two children of a shared-opening Join together: the
      proof-dependent equations of both child verifiers without their
      openings, and the one opening of the two committed tables at the
      claims those leave, with proposed static answers for each child.
      In order: the left and right tapes, the two key digests, the anchor,
      the two statements, sizes and carries, the two fresh points, and the
      left and right static answers. -/
  pooled : List E → List E → Digest → Digest → A → Frame → Frame → Counter → Counter →
    Carry ι → Carry ι → (ι → E) → (ι → E) → E → E → E → E → Prop

variable {A : Type}

/-- **The one assumption of this file.** What must hold of every shell the
    extraction experiment accepts under the four keys. Nothing in Lean
    instantiates it for the Rust keys. Each field names its discharger.

    * `base`: an accepted leaf has a valid anchor (trivially, for a
      registered constant start), the registered start, the empty digest,
      size zero and the neutral carry. A theorem for a registration with a
      constant start: `CycleBase.base_field` proves this field for the
      experiment whose Base shells are the tables on which the Base key's
      two Lean pieces hold (`Work.Base.template`, `Leaf.template`). Left to
      the cryptographic assumptions: that an accepted Base receipt has such
      a table (knowledge soundness of the Slab proof under the Base key,
      and Fiat–Shamir for its transcript).
    * `step`: an accepted Step shell exposes a child statement `g` of some
      kind `κ`, the child's key digest selected by `κ`, the line-fold
      equations of `Link`, size `old + 1`, the registered relation `R` from
      `g.state` to `f.state` publishing `f.pub`, the digest equation, and
      the child verifier's proof-dependent equations. Discharged by:
      `CycleWork.step_one` for `R` and `H` (a table satisfying the Step
      work template relates the child's pinned frame to the statement by
      the registered relation with its hash ports and the block chain
      `stepDigest`; its tree rows by the Keccak coprocessor), the lowering
      of the size and kind gate, `line_gate.rs` lowering `LineFold.Rows`, the
      in-circuit child verifier emitters, knowledge soundness of the Slab
      proof under the Step key, and Fiat–Shamir.
    * `join`: an accepted Join shell exposes two child statements, the fold
      equations of `Fork`, size `left + right + 1`, the registered relation
      `J`, the digest equation, and both child verifiers' proof-dependent
      equations. The right child's coins are `pr`, after the left child's
      `pl`. Discharged by: the same parties as `step`, with
      `CycleWork.join_sound` (`J` of the left state followed by the right,
      `G := joinDigest`) in place of `CycleWork.step_one`. Both children
      are shells of the Join's own anchor `a`: over an anchor graph this is
      the equality of the two children's anchor words that the Join key
      registers (`cycle::one_anchor`, lowering of a Rust emitter,
      unproved), so a tree has one anchor and a receiver evaluates its
      queries once.
    * `shared`: an accepted shared-opening Join shell exposes the same as
      `join`, except that its children's equations hold only together, as
      `pooled`: neither child has an opening of its own. Discharged by: the
      same parties as `join`, with the in-circuit verifier of one opening
      of both roots (`dsig_binfield::pcs::forest`; not yet lowered to rows)
      in place of the two opening verifiers.
    * `resolve`: a child's proof-dependent equations together with the two
      exact static answers are a full acceptance of the child. This is the
      completeness direction of the split of the child verifier into a
      proof-dependent part and the registered polynomial `Maps::at`.
      Discharged by: the correspondence between `Query::evaluate_at` and
      the in-circuit weight and correction ports.
    * `resolve2`: the pooled equations of two children together with the
      exact static answers of both are a full acceptance of each. Discharged
      by: the same correspondence for each child, and knowledge soundness of
      the one opening of the two tables: `ForestRound.round_bound` for the
      round that binds the table index (a false pair of claims survives it
      at no more than two coins), the opening of the combined table, and
      the proximity of the combined stage-0 word, which is not stated in
      Lean.

    Empty experiments satisfy all six fields. The theorems below are
    therefore about whatever experiments do satisfy them, and say nothing
    until the lowering is established for the real keys. -/
structure Residual (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (H : Compress) (G : Combine)
    (k : Keys ι) (p : Play ι) (e : Experiment A ι) : Prop where
  base : ∀ tape a f c y, e.shell tape k.base a f c y →
    e.sfq a ∧ f.state = e.start a ∧ f.digest = (fun _ => 0) ∧ value c = 0 ∧ y = neutral
  step : ∀ tape a f new out, e.shell tape k.step a f new out →
    ∃ t b past g old κ prev x w c, tape = t :: b :: past ∧
      Link k p past b t κ prev out x w c ∧
      value new = value old + 1 ∧
      R g.state f.pub f.state ∧
      H g.digest f.pub f.state = f.digest ∧
      e.pending past (k.digest κ) a g old prev x w c
  join : ∀ tape a f new out, e.shell tape k.join a f new out →
    ∃ t3 tR bR tL bL pr pl gL gR nL nR κL κR prevL prevR xL xR wL cL wR cR,
      tape = t3 :: tR :: bR :: tL :: bL :: (pr ++ pl) ∧
      Fork k p (pr ++ pl) bL tL bR tR t3 κL κR prevL prevR out xL xR wL cL wR cR ∧
      value new = value nL + value nR + 1 ∧
      J gL.state gR.state f.pub f.state ∧
      G gL.digest gR.digest f.pub f.state = f.digest ∧
      e.pending pl (k.digest κL) a gL nL prevL xL wL cL ∧
      e.pending (pr ++ pl) (k.digest κR) a gR nR prevR xR wR cR
  shared : ∀ tape a f new out, e.shell tape k.shared a f new out →
    ∃ t3 tR bR tL bL pr pl gL gR nL nR κL κR prevL prevR xL xR wL cL wR cR,
      tape = t3 :: tR :: bR :: tL :: bL :: (pr ++ pl) ∧
      Fork k p (pr ++ pl) bL tL bR tR t3 κL κR prevL prevR out xL xR wL cL wR cR ∧
      value new = value nL + value nR + 1 ∧
      J gL.state gR.state f.pub f.state ∧
      G gL.digest gR.digest f.pub f.state = f.digest ∧
      e.pooled pl (pr ++ pl) (k.digest κL) (k.digest κR) a gL gR nL nR prevL prevR
        xL xR wL cL wR cR
  resolve : ∀ tape a g n prev x κ,
    e.pending tape (k.digest κ) a g n prev x ((k.of κ).weight x) ((k.of κ).correction x) →
    e.shell tape (k.digest κ) a g n prev
  resolve2 : ∀ pl pr a gL gR nL nR prevL prevR xL xR κL κR,
    e.pooled pl pr (k.digest κL) (k.digest κR) a gL gR nL nR prevL prevR xL xR
      ((k.of κL).weight xL) ((k.of κL).correction xL)
      ((k.of κR).weight xR) ((k.of κR).correction xR) →
    e.shell pl (k.digest κL) a gL nL prevL ∧ e.shell pr (k.digest κR) a gR nR prevR

variable {R : List Word → List Word → List Word → Prop}
  {J : List Word → List Word → List Word → List Word → Prop}
  {H : Compress} {G : Combine} {k : Keys ι}

/-- The extracted lineage of an accepted receipt: leaves at the registered
    start, and one application of `R` or `J` with a true carry at every
    inner node. A Join node records which Join key accepted it. -/
inductive History (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (H : Compress) (G : Combine)
    (k : Keys ι) (e : Experiment A ι) (a : A) :
    List E → Counter → Frame → Carry ι → Prop where
  | leaf {tape f c} : value c = 0 → e.sfq a → f.state = e.start a →
      f.digest = (fun _ => 0) → History R J H G k e a tape c f neutral
  | step {past old g prev b t new f out} :
      History R J H G k e a past old g prev →
      value new = value old + 1 →
      R g.state f.pub f.state → H g.digest f.pub f.state = f.digest →
      out.Holds k.maps →
      History R J H G k e a (t::b::past) new f out
  | join {pl pr nL nR gL gR prevL prevR t3 tR bR tL bL new f out} (o : Opening) :
      History R J H G k e a pl nL gL prevL →
      History R J H G k e a (pr ++ pl) nR gR prevR →
      value new = value nL + value nR + 1 →
      J gL.state gR.state f.pub f.state →
      G gL.digest gR.digest f.pub f.state = f.digest →
      out.Holds k.maps →
      History R J H G k e a (t3::tR::bR::tL::bL::(pr ++ pl)) new f out

theorem History.reaches {e : Experiment A ι} {a : A}
    {tape : List E} {count : Counter} {f : Frame} {y : Carry ι}
    (tr : History R J H G k e a tape count f y) :
    e.sfq a ∧ y.Holds k.maps ∧
    ∃ log : Log, log.size = value count ∧ Run R J (e.start a) log f.state ∧
      log.digest H G = f.digest := by
  induction tr with
  | leaf z sfq st dg =>
    refine ⟨sfq, neutral_valid k, .leaf, by simp [Log.size, z], ?_, ?_⟩
    · rw [st]
      exact .leaf
    · rw [dg]
      rfl
  | step _ inc rel dig ok ih =>
    obtain ⟨sfq,_,log,n,run,d⟩ := ih
    refine ⟨sfq, ok, .step log _ _, by simp [Log.size, n, inc], .step run rel, ?_⟩
    simp only [Log.digest, d]
    exact dig
  | join _ _ _ inc rel dig ok ihl ihr =>
    obtain ⟨sfq,_,ll,nl,runl,dl⟩ := ihl
    obtain ⟨_,_,lr,nr,runr,dr⟩ := ihr
    refine ⟨sfq, ok, .join ll lr _ _, by simp [Log.size, nl, nr, inc],
      .join runl runr rel, ?_⟩
    simp only [Log.digest, dl, dr]
    exact dig

/-- What either Join key leaves of an accepted shell with a true carry and
    no earlier fold failure: two accepted child shells with true carries,
    the size, the join relation and the digest. -/
def Children (J : List Word → List Word → List Word → List Word → Prop) (G : Combine)
    (k : Keys ι) (p : Play ι) (e : Experiment A ι) (a : A)
    (tape : List E) (f : Frame) (count : Counter) : Prop :=
  ∃ t3 tR bR tL bL pr pl gL gR nL nR κL κR prevL prevR,
    tape = t3 :: tR :: bR :: tL :: bL :: (pr ++ pl) ∧
    e.shell pl (k.digest κL) a gL nL prevL ∧ prevL.Holds k.maps ∧
    e.shell (pr ++ pl) (k.digest κR) a gR nR prevR ∧ prevR.Holds k.maps ∧
    ¬Leak budget p k.maps (pr ++ pl) ∧
    value count = value nL + value nR + 1 ∧
    J gL.state gR.state f.pub f.state ∧
    G gL.digest gR.digest f.pub f.state = f.digest

/-- **A Join over closed receipts.** Each child is accepted on its own:
    its proof-dependent equations, which include its own opening, hold
    separately (`Residual.join`), and its exact static answers alone make
    it an accepted shell (`Residual.resolve`). Nothing is required of who
    made the children or of what the prover holds beyond their bytes.
    Undischarged premise: `Residual` (fields `join`, `resolve`). -/
theorem closed_children {e : Experiment A ι} {p : Play ι}
    (res : Residual R J H G k p e) (a : A) (tape : List E) (f : Frame)
    (count : Counter) (y : Carry ι)
    (outer : e.shell tape k.join a f count y)
    (last : y.Holds k.maps) (clean : ¬Leak budget p k.maps tape) :
    Children J G k p e a tape f count := by
  obtain ⟨t3,tR,bR,tL,bL,pr,pl,gL,gR,nL,nR,κL,κR,prevL,prevR,xL,xR,wL,cL,wR,cR,
    rfl,fork,inc,rel,dig,pendL,pendR⟩ := res.join tape a f count y outer
  obtain ⟨ok,hL,hR,wl,cl,wr,cr⟩ := unfork fork clean last
  rw [wl,cl] at pendL
  rw [wr,cr] at pendR
  exact ⟨t3,tR,bR,tL,bL,pr,pl,gL,gR,nL,nR,κL,κR,prevL,prevR,rfl,
    res.resolve pl a gL nL prevL xL κL pendL, hL,
    res.resolve (pr ++ pl) a gR nR prevR xR κR pendR, hR, ok, inc, rel, dig⟩

/-- **A shared-opening Join.** The children are accepted only together:
    the equations of both child verifiers and the one opening of the two
    committed tables hold as one fact (`Residual.shared`), and the exact
    static answers of both children are needed before either is an
    accepted shell (`Residual.resolve2`). No child has an opening of its
    own, so no receipt of a child exists: the prover of the Join holds both
    tables. The conclusion is the one of `closed_children`.
    Undischarged premise: `Residual` (fields `shared`, `resolve2`). -/
theorem shared_children {e : Experiment A ι} {p : Play ι}
    (res : Residual R J H G k p e) (a : A) (tape : List E) (f : Frame)
    (count : Counter) (y : Carry ι)
    (outer : e.shell tape k.shared a f count y)
    (last : y.Holds k.maps) (clean : ¬Leak budget p k.maps tape) :
    Children J G k p e a tape f count := by
  obtain ⟨t3,tR,bR,tL,bL,pr,pl,gL,gR,nL,nR,κL,κR,prevL,prevR,xL,xR,wL,cL,wR,cR,
    rfl,fork,inc,rel,dig,pend⟩ := res.shared tape a f count y outer
  obtain ⟨ok,hL,hR,wl,cl,wr,cr⟩ := unfork fork clean last
  rw [wl,cl,wr,cr] at pend
  obtain ⟨accL,accR⟩ := res.resolve2 pl (pr ++ pl) a gL gR nL nR prevL prevR xL xR κL κR pend
  exact ⟨t3,tR,bR,tL,bL,pr,pl,gL,gR,nL,nR,κL,κR,prevL,prevR,rfl,accL,hL,accR,hR,ok,inc,rel,dig⟩

private theorem lineage {e : Experiment A ι} {p : Play ι}
    (localOK : Residual R J H G k p e) (a : A) (n : Nat) :
    ∀ (tape : List E), tape.length = n → ∀ (κ : Kind) (count : Counter) (f : Frame)
      (y : Carry ι), e.shell tape (k.digest κ) a f count y → y.Holds k.maps →
      ¬Leak budget p k.maps tape → History R J H G k e a tape count f y := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro tape len κ count f y outer last clean
    cases κ with
    | base =>
      obtain ⟨sfq,st,dg,z,rfl⟩ := localOK.base tape a f count y outer
      exact .leaf z sfq st dg
    | step =>
      obtain ⟨t,b,past,g,old,κ',prev,x,w,c,rfl,h,inc,rel,dig,pend⟩ :=
        localOK.step tape a f count y outer
      obtain ⟨ok,holds,hw,hc⟩ := unwind h clean last
      rw [hw,hc] at pend
      have acc := localOK.resolve past a g old prev x κ' pend
      have shorter : past.length < n := by
        simp only [List.length_cons] at len
        omega
      exact .step (ih past.length shorter past rfl κ' old g prev acc holds ok) inc rel dig last
    | join o =>
      have kids : Children J G k p e a tape f count := by
        cases o with
        | closed => exact closed_children localOK a tape f count y outer last clean
        | shared => exact shared_children localOK a tape f count y outer last clean
      obtain ⟨t3,tR,bR,tL,bL,pr,pl,gL,gR,nL,nR,κL,κR,prevL,prevR,rfl,accL,hL,accR,hR,ok,
        inc,rel,dig⟩ := kids
      have lenR : (pr ++ pl).length < n := by
        simp only [List.length_cons] at len
        omega
      have lenL : pl.length < n := by
        simp only [List.length_append] at lenR
        omega
      exact .join o
        (ih pl.length lenL pl rfl κL nL gL prevL accL hL (fun hh => ok (Leak.append pr hh)))
        (ih (pr ++ pl).length lenR _ rfl κR nR gR prevR accR hR ok)
        inc rel dig last

/-- **Full induction at any node.** An accepted shell of any kind with a
    true final carry and no earlier fold failure has a complete lineage.
    The measure is the tape: no assumption is made about any child. -/
theorem induction_at {e : Experiment A ι} {p : Play ι}
    (localOK : Residual R J H G k p e) (a : A)
    (tape : List E) (κ : Kind) (count : Counter) (f : Frame) (y : Carry ι)
    (outer : e.shell tape (k.digest κ) a f count y)
    (last : y.Holds k.maps) (clean : ¬Leak budget p k.maps tape) :
    History R J H G k e a tape count f y :=
  lineage localOK a tape.length tape rfl κ count f y outer last clean

#assert_std_axioms closed_children shared_children History.reaches induction_at

/-! ## The failure event and its count -/

/-- Fresh-coins risk after local extraction. A failed verification lineage
    is already counted, even when the underlying anchor happened to be
    valid. The extracted experiment and anchor may depend on the tape. All
    pre-challenge cuts must be explained by a single adaptive strategy. -/
def Failure (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (H : Compress) (G : Combine)
    (k : Keys ι) (p : Play ι) (κ : Kind) (count : Counter) (coins : List E) : Prop :=
  ∃ (e : Experiment A ι) (a : A) (f : Frame) (y : Carry ι), Residual R J H G k p e ∧
    e.shell coins.reverse (k.digest κ) a f count y ∧ y.Holds k.maps ∧
    ¬ History R J H G k e a coins.reverse count f y

private noncomputable def escaped (k : Keys ι) (p : Play ι) (coins : List E) : Bool := by
  classical
  exact decide (Leak budget p k.maps coins.reverse)

private theorem escape (k : Keys ι) (p : Play ι)
    (hw : Bounded 81 k.maps.weight) (hc : Bounded 80 k.maps.correction)
    (S : List E) (nd : S.Nodup) (pre : List E)
    (clean : escaped k p pre = false) :
    (S.filter fun t => escaped k p (pre ++ [t])).length ≤ budget pre.length := by
  classical
  have old : ¬ Leak budget p k.maps pre.reverse := by simpa [escaped] using clean
  have esc (t) (h : escaped k p (pre ++ [t]) = true) :
      ((p pre).cost ≤ budget pre.length ∧ ¬ (p pre).valid k.maps) ∧
      ((p pre).out t).Holds k.maps := by
    simpa [escaped,Leak,old] using h
  by_cases ex : ∃ t, escaped k p (pre ++ [t]) = true
  · obtain ⟨t,h⟩ := ex
    obtain ⟨⟨cost,bad⟩,_⟩ := esc t h
    refine Nat.le_trans ?_ (Nat.le_trans (step_bound S nd k.maps hw hc (p pre) bad) cost)
    apply Twist.length_filter_mono
    exact fun x _ hx => decide_eq_true (esc x hx).2
  · rw [List.filter_eq_nil_iff.mpr (fun t _ h => ex ⟨t,h⟩)]
    exact Nat.zero_le _

/-- Coin tapes of `rounds` coins on which a receipt of kind `κ` and size
    `count` is accepted without a lineage. A Step draws two coins and a
    Join five, so the experiment of a receipt of size `n` has at most
    `5 * n` rounds. -/
noncomputable def failures (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (H : Compress) (G : Combine) (k : Keys ι) (p : Play ι) (κ : Kind) (count : Counter)
    (rounds : Nat) (S : List E) : Nat := by
  classical
  exact ((Twist.tuples S rounds).filter fun xs =>
    decide (Failure A R J H G k p κ count xs)).length

/-- Divide by |S|^(rounds+1) for the conditional algebraic loss: at most
    `81 * rounds / |S|`. Every round is charged the line degree 81, which
    is exact for fold rounds and generous for projection rounds.
    Using leak prefixes instead of assuming a correct complete trace
    is essential. A false fresh answer can block predecessor extraction.
    Undischarged premises: `Residual` (inside `Failure`) and the degree
    bounds `hw`, `hc` of the registered maps, which no theorem establishes
    for the Rust keys (docs/notes/cycle-degree.md argues them by hand). -/
theorem adaptive (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (H : Compress) (G : Combine)
    (k : Keys ι) (p : Play ι) (κ : Kind) (count : Counter) (rounds : Nat)
    (hw : Bounded 81 k.maps.weight) (hc : Bounded 80 k.maps.correction)
    (S : List E) (nd : S.Nodup) :
    failures A R J H G k p κ count rounds S * S.length ≤
      81 * rounds * S.length^rounds := by
  classical
  let h := escaped k p
  have inc : failures A R J H G k p κ count rounds S ≤
      ((Twist.tuples S rounds).filter h).length := by
    unfold failures
    apply Twist.length_filter_mono
    intro tape _ ha
    obtain ⟨e, a, f, y, ok, outer, final, bad⟩ := of_decide_eq_true ha
    unfold h escaped
    apply decide_eq_true
    apply Classical.byContradiction
    intro clean
    exact bad (induction_at ok a _ κ count f y outer final clean)
  have init : h [] = false := by simp [h,escaped,Leak]
  have b := Twist.rbr_count S h budget rounds (fun pre _ c => escape k p hw hc S nd pre c)
    rounds [] (by simp) init
  rw [Twist.countLive_eq_filter_length] at b
  simp only [List.nil_append,List.length_nil] at b
  rw [Twist.degSum_const budget 81 rounds 0 (fun _ _ => rfl), Nat.mul_comm rounds 81] at b
  exact Nat.le_trans (Nat.mul_le_mul_right S.length inc) b

set_option exponentiation.threshold 321 in
/-- `adaptive` over all of GF(2^320). Same undischarged premises. -/
theorem full_field (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (H : Compress) (G : Combine)
    (k : Keys ι) (p : Play ι) (κ : Kind) (count : Counter) (rounds : Nat)
    (hw : Bounded 81 k.maps.weight) (hc : Bounded 80 k.maps.correction) :
    failures A R J H G k p κ count rounds BinExt320.elems * 2^320 ≤
      81 * rounds * (2^320)^rounds := by
  have h := adaptive A R J H G k p κ count rounds hw hc BinExt320.elems BinExt320.nodup_elems
  rw [BinExt320.length_elems] at h
  exact h

#assert_std_axioms adaptive full_field

/-! ## What a receiver obtains -/

variable {p : Play ι} {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : Counter} {coins : List E}

/-- Kind and size are read by the receiver. The outer proof has to use
    the key of that kind and finish the line claim. -/
def Decision (k : Keys ι) (e : Experiment A ι) (a : A) (f : Frame) (κ : Kind)
    (count : Counter) (coins : List E) : Prop :=
  ∃ y, e.shell coins.reverse (k.digest κ) a f count y ∧ y.Holds k.maps

/-- **The statement of an accepted receipt, for any registered relations.**
    Outside the failure event the anchor is valid and the state is the
    root of a tree with exactly `value count` inner nodes, leaves at the
    registered start, Steps applying `R` and Joins applying `J`, whose
    published words have tree digest `f.digest`.
    Undischarged premise: `Residual`. -/
theorem reaches (res : Residual R J H G k p e) (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A R J H G k p κ count coins) :
    e.sfq a ∧ ∃ log : Log, log.size = value count ∧
      Run R J (e.start a) log f.state ∧ log.digest H G = f.digest := by
  obtain ⟨y,accepted,last⟩ := ok
  have tr : History R J H G k e a coins.reverse count f y :=
    Classical.byContradiction fun h =>
      clean ⟨e,a,f,y,res,accepted,last,h⟩
  obtain ⟨sfq,_,log⟩ := tr.reaches
  exact ⟨sfq,log⟩

/-- A registration without a Join key: the state is reached from the
    registered start by exactly `value count` applications of `R` whose
    published words have rolling digest `f.digest`.
    Undischarged premise: `Residual`. -/
theorem reaches_chain (res : Residual R (fun _ _ _ _ => False) H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A R (fun _ _ _ _ => False) H G k p κ count coins) :
    e.sfq a ∧ ∃ es, es.length = value count ∧
      Executed R (e.start a) es f.state ∧ rolling H es = f.digest := by
  obtain ⟨sfq,log,n,run,d⟩ := reaches res ok clean
  obtain ⟨es,len,exec,roll⟩ := run.chain H G (fun _ _ _ _ h => h)
  exact ⟨sfq,es,len.trans n,exec,roll.trans d⟩

/-- A separately retained tree of requests fixes the digest. A different
    executed tree gives a collision of the digest functions.
    Undischarged premise: `Residual`. -/
theorem checked_tree (res : Residual R J H G k p e) (ok : Decision k e a f κ count coins)
    (want : Log) (pinned : want.digest H G = f.digest) :
    (e.sfq a ∧ Run R J (e.start a) want f.state) ∨ Collision H G ∨
    Failure A R J H G k p κ count coins := by
  by_cases fail : Failure A R J H G k p κ count coins
  · exact .inr (.inr fail)
  obtain ⟨sfq,log,_,run,eq⟩ := reaches res ok fail
  rcases Log.inj H G log want (eq.trans pinned.symm) with rfl | c
  · exact .inl ⟨sfq,run⟩
  · exact .inr (.inl c)

/-- The chain form: a retained request list fixes both the length and the
    ordered digest. A different executed sequence gives a located
    collision between the receiver's and the extracted inputs at one index.
    Undischarged premise: `Residual`. -/
theorem checked_request (res : Residual R (fun _ _ _ _ => False) H G k p e)
    (ok : Decision k e a f κ count coins)
    (want : List Entry) (len : want.length = value count)
    (pinned : rolling H want = f.digest) :
    (e.sfq a ∧ Executed R (e.start a) want f.state) ∨
    (∃ es, Executed R (e.start a) es f.state ∧ Clash H es want) ∨
    Failure A R (fun _ _ _ _ => False) H G k p κ count coins := by
  by_cases fail : Failure A R (fun _ _ _ _ => False) H G k p κ count coins
  · exact .inr (.inr fail)
  obtain ⟨sfq,es,n,exec,eq⟩ := reaches_chain res ok fail
  rcases unroll H es want (n.trans len.symm) (eq.trans pinned.symm) with rfl | clash
  · exact .inl ⟨sfq,exec⟩
  · exact .inr (.inl ⟨es,exec,clash⟩)

open TreeSound DagPcdAndMegacircuit in
/-- Compose with the conditional soundness of the application anchor.
    Undischarged premises: `Residual`, `TreeSound.Local` for the anchor
    graph, and `binding`, a hypothesis about the receiver's enrollment. -/
theorem checked_journal {K D : Type} {n : Nat}
    (res : Residual R J H G k p e) (ok : Decision k e a f κ count coins)
    (g : Graph K D n) (lanes : K → Nat)
    (hash : D → D → D) (legal : K → D → D → D → Prop)
    {accept bad : Fin n → Prop} (tree : Local g (Edge hash legal) lanes accept bad)
    (root : Fin n) (binding : e.sfq a → accept root)
    (key : K) (s : Frontier D) (xs : List (Request D))
    (pins : g.claim root = requested hash key s xs) :
    Path legal key s.root xs (xs.foldl (advance hash) s).root ∨
    Located hash legal key s xs ∨
    (∃ i, InCausalCone g.parents i root ∧ bad i) ∨ Failure A R J H G k p κ count coins := by
  by_cases fail : Failure A R J H G k p κ count coins
  · exact .inr (.inr (.inr fail))
  · have sfq := (reaches res ok fail).1
    exact (journal g lanes hash legal tree root (binding sfq) key s xs pins).imp_right
      (fun hr => hr.imp_right Or.inl)

#assert_std_axioms reaches reaches_chain checked_tree checked_request checked_journal
end PanZk.Zkvm.CycleSound
