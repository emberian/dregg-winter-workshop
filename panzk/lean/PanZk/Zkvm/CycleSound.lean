import PanZk.Zkvm.LineFold
import PanZk.Zkvm.TreeSound
import PanZk.Zkvm.CycleCounter
import PanZk.Zkvm.WordCompile

/-! # Induction for the recursive cycle of a registered program

One construction: a Base key and a Step key over an anchored statement,
a five-word counter, a line fold carrying one claim, and a registered step
program. Everything here is quantified over the step relation `R`, the
digest function `H`, the keys, the prover strategy and the count.
`Relation c ports` is the relation of a registered word circuit, and
`reaches` at that relation is the statement a receiver obtains for any
registered program. `CyclePayment` is one instance.

What is proved: if every accepted shell satisfies the local equations
collected in `Residual`, then an accepted receipt at count `n` has a Base
ancestor exactly `n` steps back, the state is reached from the registered
start by `n` applications of `R`, and the digest is the rolling digest of
the published words, except on the event `Failure`, whose count over
uniformly drawn fold challenges is bounded by `adaptive`.

What is assumed is exactly `Residual` and the two degree bounds of
`adaptive`. Its docstring names who must discharge each field. No theorem
here is about a hand-written model of rows: the step relation is the
satisfaction of the emitted circuit.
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

/-! ## Keys and the terminal claim -/

/-- A receipt serializes 222 point coordinates, a batching scalar and an
    answer. The last point coordinate selects the map. Mixed points use
    both maps. -/
abbrev I := Fin 222
abbrev Point := I → E
abbrev Carry := Claim I
abbrev Play := Strategy I 78

def neutral : Carry := ⟨fun _ => 0, 0, 0⟩

structure Keys where
  base : Digest
  step : Digest
  first : Maps I
  later : Maps I
  zero : first.weight (fun _ => 0) = 0

def blend (f g : Point → E) (x : Point) := lerp (f x) (g x) (x 221)

def Keys.maps (k : Keys) : Maps I :=
  ⟨blend k.first.weight k.later.weight, blend k.first.correction k.later.correction⟩

/-- The terminal decision in Maps::at uses the selector after mixing
    weight and correction. It is linear in the selector even off the cube. -/
theorem terminal (k : Keys) (c : Carry) :
    c.Holds k.maps ↔ c.val = lerp
      (k.first.weight c.x + c.mix * k.first.correction c.x)
      (k.later.weight c.x + c.mix * k.later.correction c.x)
      (c.x 221) := by
  unfold Claim.Holds Keys.maps blend lerp
  simp only
  grind

theorem neutral_valid (k : Keys) : neutral.Holds k.maps := by
  simp [terminal,neutral,k.zero]; grind

private theorem at_selector (k : Keys) (old : Counter) (sel : Word) (x : Point)
    (h : sel = if value old = 0 then 0#64 else 1#64) (p : x 221 = if sel = 0 then 0 else 1) :
    k.maps.weight x = (chooseKey old k.first k.later).weight x ∧
    k.maps.correction x = (chooseKey old k.first k.later).correction x := by
  unfold chooseKey
  by_cases z : value old = 0
  · simp [z] at h
    simp [Keys.maps,blend,p,h,z]
  · simp [z] at h
    simp [Keys.maps,blend,p,h,z]

def budget (i : Nat) := if i % 2 = 0 then 1 else 80

theorem budget_pairs (count : Nat) :
    Twist.degSum budget 0 (2*count) = 81*count := by
  suffices ∀ start, start%2 = 0 → Twist.degSum budget start (2*count) = 81*count by
    exact this 0 rfl
  induction count with
  | zero => intro start _; simp [Twist.degSum]
  | succ n ih =>
    intro start h
    rw [Nat.mul_succ, Twist.degSum, Twist.degSum, ih _ (by omega)]
    simp only [budget, h, ite_true, show (start+1)%2 = 1 by omega]
    simp
    omega

/-! ## One verification step -/

/-- Two cuts per verification. The fresh query and both proposed answers
    precede b. The quotient may depend on b, but must precede t. The
    counter gates increment exactly and select the child key. -/
structure Link (k : Keys) (play : Play) (past : List E) (b t : E)
    (old new : Counter) (child : Digest) (a out : Carry) (x : Point) (w c : E) : Prop where
  count : Nonempty (WideRaw old new)
  key : ∃ g : KeyGates old k.base k.step child,
    x 221 = if g.selector.selected = 0 then 0 else 1
  leaf : play past.reverse = .leaf x w c
  gate : ∃ (fresh : Carry) (q : List E) (size : q.length = 79) (h : Nat → E) (s : E),
    fresh.x = x ∧ fresh.mix = b ∧ Rows a fresh out w c t q h s ∧
    play (b :: past).reverse = .fold a fresh ⟨q⟩ size

variable {k : Keys} {play : Play} {past : List E} {b t : E} {old new : Counter}
  {child : Digest} {a out : Carry} {x : Point} {w c : E}

theorem Link.step (h : Link k play past b t old new child a out x w c) :
    value new = value old + 1 :=
  let ⟨g⟩ := h.count
  g.exact

theorem Link.selects (h : Link k play past b t old new child a out x w c) :
    child = chooseKey old k.base k.step :=
  let ⟨g, _⟩ := h.key
  g.correct

theorem unwind (h : Link k play past b t old new child a out x w c)
    (len : past.length = 2 * value old)
    (clean : ¬Leak budget play k.maps (t :: b :: past))
    (final : out.Holds k.maps) :
    ¬Leak budget play k.maps past ∧ a.Holds k.maps ∧
    w = (chooseKey old k.first k.later).weight x ∧
    c = (chooseKey old k.first k.later).correction x := by
  obtain ⟨fresh,q,size,hor,s,fx,fb,rows,fold⟩ := h.gate
  obtain ⟨eq,merged⟩ := rows.correct
  have valid : (play (b :: past).reverse).valid k.maps := by
    apply Classical.byContradiction
    intro bad
    apply clean
    right
    refine ⟨⟨?_,bad⟩,?_⟩
    · rw [fold,Step.cost,List.length_cons,len]
      simp [budget,show (2 * value old + 1)%2 = 1 by omega]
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
    · rw [h.leaf,Step.cost,len]
      simp [budget]
    · rw [h.leaf,Step.out,← fx,← fb,← eq]
      exact valid.2
  obtain ⟨g,flag⟩ := h.key
  obtain ⟨hw,hc⟩ := at_selector k old g.selector.selected x g.selector.selected_eq flag
  rw [h.leaf,Step.valid,hw,hc] at leaf
  exact ⟨fun hh => clean (.inl (.inl hh)),valid.1,leaf⟩

#assert_std_axioms unwind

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

/-! ## The residual assumption and the induction -/

/-- A family of proof experiments under one fixed registration. `A` indexes
    the retained public anchor and `start` is the registered first state.
    The reverse tape identifying each shell is part of the extraction
    experiment, not an independently selectable string after the verifier
    has accepted. Pending means the compiled verifier's proof-dependent
    equations with proposed static answers. It does not include an
    external acceptance flag. -/
structure Experiment (A : Type) where
  start : A → List Word
  sfq : A → Prop
  shell : List E → Digest → A → Frame → Counter → Carry → Prop
  pending : List E → Digest → A → Frame → Counter → Carry → Point → E → E → Prop

variable {A : Type}

/-- **The one assumption of this file.** What must hold of every shell the
    extraction experiment accepts under the Base and Step keys. Nothing in
    Lean instantiates it for the Rust keys. Each field names its discharger.

    * `base`: an accepted Base shell has a valid anchor, the registered
      start, the empty digest and the neutral carry. Discharged by: the
      Base equations of `work::base` and `cycle::base_bind` (lowering of
      Rust emitters, unproved), knowledge soundness of the Slab proof under
      the Base key, and Fiat–Shamir for its transcript.
    * `step`: an accepted Step shell exposes a predecessor statement `g`,
      the counter and line-fold equations of `Link`, the registered
      relation `R` from `g.state` to `f.state` publishing `f.pub`, the
      digest equation, and the child verifier's proof-dependent equations.
      Discharged by: `work::step` lowering the registered rows index for
      index (for `R := Relation c ports` this is the statement that the
      committed work segment is a satisfying trace with those ports),
      `cycle_key.rs` and `line_gate.rs` lowering `WideRaw`, `KeyGates` and
      `LineFold.Rows`, the in-circuit child verifier emitters, knowledge
      soundness of the Slab proof under the Step key, and Fiat–Shamir.
    * `resolve`: the child's proof-dependent equations together with the
      two exact static answers are a full acceptance of the child. This is
      the completeness direction of the split of the child verifier into a
      proof-dependent part and the registered polynomial `Maps::at`.
      Discharged by: the correspondence between `Query::evaluate_at` and
      the in-circuit weight and correction ports.

    Empty experiments satisfy all three fields. The theorems below are
    therefore about whatever experiments do satisfy them, and say nothing
    until the lowering is established for the real keys. -/
structure Residual (R : List Word → List Word → List Word → Prop) (H : Compress)
    (k : Keys) (p : Play) (e : Experiment A) : Prop where
  base : ∀ a f c y, value c = 0 → e.shell [] k.base a f c y →
    e.sfq a ∧ f.state = e.start a ∧ f.digest = (fun _ => 0) ∧ y = neutral
  step : ∀ past b t a f new out, e.shell (t::b::past) k.step a f new out →
    ∃ g old child prev x w c,
      Link k p past b t old new child prev out x w c ∧
      R g.state f.pub f.state ∧
      H g.digest f.pub f.state = f.digest ∧
      e.pending past child a g old prev x w c
  resolve : ∀ past a g old prev x,
    e.pending past (chooseKey old k.base k.step) a g old prev x
      ((chooseKey old k.first k.later).weight x)
      ((chooseKey old k.first k.later).correction x) →
    e.shell past (chooseKey old k.base k.step) a g old prev

variable {R : List Word → List Word → List Word → Prop} {H : Compress}

/-- The extracted lineage of an accepted receipt: a Base ancestor and one
    application of `R` with a true carry at every later count. -/
inductive History (R : List Word → List Word → List Word → Prop) (H : Compress)
    (k : Keys) (e : Experiment A) (a : A) :
    List E → Counter → Frame → Carry → Prop where
  | start {f c} : value c = 0 → e.sfq a → f.state = e.start a →
      f.digest = (fun _ => 0) → History R H k e a [] c f neutral
  | push {past old g prev b t new f out} :
      History R H k e a past old g prev →
      value new = value old + 1 →
      R g.state f.pub f.state → H g.digest f.pub f.state = f.digest →
      out.Holds k.maps →
      History R H k e a (t::b::past) new f out

theorem History.reaches {e : Experiment A} {a : A}
    {tape : List E} {count : Counter} {f : Frame} {y : Carry}
    (tr : History R H k e a tape count f y) :
    e.sfq a ∧ tape.length = 2 * value count ∧ y.Holds k.maps ∧
    ∃ es, es.length = value count ∧ Executed R (e.start a) es f.state ∧
      rolling H es = f.digest := by
  induction tr with
  | start z sfq st dg =>
    refine ⟨sfq,by simp [z],neutral_valid k,[],by simp [z],?_,?_⟩
    · rw [st]
      exact .nil
    · rw [dg]
      rfl
  | push _ inc rel dig ok ih =>
    obtain ⟨sfq,len,_,es,n,exec,roll⟩ := ih
    refine ⟨sfq,by simp only [List.length_cons,len,inc]; omega,ok,⟨_,_⟩ :: es,
      by simp [n,inc],.push exec rel,?_⟩
    rw [rolling,roll]
    exact dig

private theorem pairInduction {motive : List E → Prop} (nil : motive [])
    (singleton : ∀ x, motive [x])
    (cons : ∀ t b past, motive past → motive (t :: b :: past)) : ∀ l, motive l
  | [] => nil
  | [x] => singleton x
  | t::b::past => cons t b past (pairInduction nil singleton cons past)

/-- **Full induction at any count.** An accepted shell with a true final
    carry and no earlier fold failure has a complete lineage. The counter
    is the measure: no assumption is made about any predecessor. -/
theorem induction_at {e : Experiment A} {p : Play}
    (localOK : Residual R H k p e) (a : A)
    (tape : List E) (count : Counter) (f : Frame) (y : Carry)
    (len : tape.length = 2 * value count)
    (outer : e.shell tape (chooseKey count k.base k.step) a f count y)
    (last : y.Holds k.maps) (clean : ¬Leak budget p k.maps tape) :
    History R H k e a tape count f y := by
  induction tape using pairInduction generalizing count f y with
  | nil =>
    have z : value count = 0 := by
      change 0 = 2 * value count at len
      omega
    simp only [chooseKey, z, ite_true] at outer
    obtain ⟨sfq,st,dg,rfl⟩ := localOK.base a f count y z outer
    exact .start z sfq st dg
  | singleton => simp only [List.length_singleton] at len; omega
  | cons t b past ih =>
    simp only [List.length_cons] at len
    have nz : value count ≠ 0 := by omega
    have here : e.shell (t::b::past) k.step a f count y := by
      simpa only [chooseKey, nz, ite_false] using outer
    obtain ⟨g,old,child,prev,x,w,c,h,rel,dig,partialOK⟩ :=
      localOK.step past b t a f count y here
    have inc := h.step
    have earlier : past.length = 2 * value old := by omega
    obtain ⟨ok,holds,hw,hc⟩ := unwind h earlier clean last
    rw [h.selects,hw,hc] at partialOK
    have accepted := localOK.resolve past a g old prev x partialOK
    exact .push (ih old g prev earlier accepted holds ok) inc rel dig last

#assert_std_axioms History.reaches induction_at

/-! ## The failure event and its count -/

/-- Fresh-coins risk after local extraction. A failed verification lineage
    is already counted, even when the underlying anchor happened to be
    valid. The extracted experiment and anchor may depend on the tape. The
    two pre-challenge cuts must be explained by a single adaptive strategy. -/
def Failure (A : Type) (R : List Word → List Word → List Word → Prop) (H : Compress)
    (k : Keys) (p : Play) (count : Counter) (coins : List E) : Prop :=
  ∃ (e : Experiment A) (a : A) (f : Frame) (y : Carry), Residual R H k p e ∧
    coins.length = 2 * value count ∧
    e.shell coins.reverse (chooseKey count k.base k.step) a f count y ∧ y.Holds k.maps ∧
    ¬ History R H k e a coins.reverse count f y

private noncomputable def escaped (k : Keys) (p : Play) (coins : List E) : Bool := by
  classical
  exact decide (Leak budget p k.maps coins.reverse)

private theorem escape (k : Keys) (p : Play)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction)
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

noncomputable def failures (A : Type) (R : List Word → List Word → List Word → Prop)
    (H : Compress) (k : Keys) (p : Play) (count : Counter) (S : List E) : Nat := by
  classical
  exact ((Twist.tuples S (2 * value count)).filter fun xs =>
    decide (Failure A R H k p count xs)).length

/-- Divide by |S|^(2*count+1) for the conditional algebraic loss.
    Using leak prefixes instead of assuming a correct complete trace
    is essential. A false fresh answer can block predecessor extraction.
    Undischarged premises: `Residual` (inside `Failure`) and the degree
    bounds `hw`, `hc` of the registered maps, which no theorem establishes
    for the Rust keys (docs/notes/cycle-degree.md argues them by hand). -/
theorem adaptive (A : Type) (R : List Word → List Word → List Word → Prop) (H : Compress)
    (k : Keys) (p : Play) (count : Counter)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction)
    (S : List E) (nd : S.Nodup) :
    failures A R H k p count S * S.length ≤ 81 * value count * S.length^(2 * value count) := by
  classical
  let rounds := 2 * value count
  let h := escaped k p
  have inc : failures A R H k p count S ≤ ((Twist.tuples S rounds).filter h).length := by
    unfold failures
    apply Twist.length_filter_mono
    intro tape _ ha
    obtain ⟨e, a, f, y, ok, len, outer, final, bad⟩ := of_decide_eq_true ha
    unfold h escaped
    apply decide_eq_true
    apply Classical.byContradiction
    intro clean
    exact bad (induction_at ok a _ count f y
      (by rw [List.length_reverse]; exact len) outer final clean)
  have init : h [] = false := by simp [h,escaped,Leak]
  have b := Twist.rbr_count S h budget rounds (fun pre _ c => escape k p hw hc S nd pre c)
    rounds [] (by simp) init
  rw [Twist.countLive_eq_filter_length] at b
  simp only [List.nil_append,List.length_nil,rounds,budget_pairs] at b
  exact Nat.le_trans (Nat.mul_le_mul_right S.length inc) b

set_option exponentiation.threshold 321 in
/-- `adaptive` over all of GF(2^320). Same undischarged premises. -/
theorem full_field (A : Type) (R : List Word → List Word → List Word → Prop) (H : Compress)
    (k : Keys) (p : Play) (count : Counter)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction) :
    failures A R H k p count BinExt320.elems * 2^320 ≤
      81 * value count * (2^320)^(2 * value count) := by
  have h := adaptive A R H k p count hw hc BinExt320.elems BinExt320.nodup_elems
  rw [BinExt320.length_elems] at h
  exact h

#assert_std_axioms adaptive full_field

/-! ## What a receiver obtains -/

variable {p : Play} {e : Experiment A} {a : A} {f : Frame} {count : Counter} {coins : List E}

/-- The count is supplied by the reader. The outer proof has to use the
    key selected by this count and finish the line claim. -/
structure Decision (k : Keys) (e : Experiment A) (a : A) (f : Frame)
    (count : Counter) (coins : List E) : Prop where
  length : coins.length = 2 * value count
  shell : ∃ y, e.shell coins.reverse (chooseKey count k.base k.step) a f count y ∧
    y.Holds k.maps

/-- **The statement of an accepted receipt, for any registered relation.**
    Outside the failure event the anchor is valid and the state is reached
    from the registered start by exactly `value count` applications of `R`
    whose published words have rolling digest `f.digest`.
    Undischarged premise: `Residual`. -/
theorem reaches (res : Residual R H k p e) (ok : Decision k e a f count coins)
    (clean : ¬ Failure A R H k p count coins) :
    e.sfq a ∧ ∃ es, es.length = value count ∧
      Executed R (e.start a) es f.state ∧ rolling H es = f.digest := by
  obtain ⟨y,accepted,last⟩ := ok.shell
  have tr : History R H k e a coins.reverse count f y :=
    Classical.byContradiction fun h =>
      clean ⟨e,a,f,y,res,ok.length,accepted,last,h⟩
  obtain ⟨sfq,_,_,es⟩ := tr.reaches
  exact ⟨sfq,es⟩

/-- A separately retained request fixes both the length and the ordered
    digest. A different executed sequence gives a located collision between
    the receiver's and the extracted inputs at one index.
    Undischarged premise: `Residual`. -/
theorem checked_request (res : Residual R H k p e) (ok : Decision k e a f count coins)
    (want : List Entry) (len : want.length = value count)
    (pinned : rolling H want = f.digest) :
    (e.sfq a ∧ Executed R (e.start a) want f.state) ∨
    (∃ es, Executed R (e.start a) es f.state ∧ Clash H es want) ∨
    Failure A R H k p count coins := by
  by_cases fail : Failure A R H k p count coins
  · exact .inr (.inr fail)
  obtain ⟨sfq,es,n,exec,eq⟩ := reaches res ok fail
  rcases unroll H es want (n.trans len.symm) (eq.trans pinned.symm) with rfl | clash
  · exact .inl ⟨sfq,exec⟩
  · exact .inr (.inl ⟨es,exec,clash⟩)

open TreeSound DagPcdAndMegacircuit in
/-- Compose with the conditional soundness of the application anchor.
    Undischarged premises: `Residual`, `TreeSound.Local` for the anchor
    graph, and `binding`, a hypothesis about the receiver's enrollment. -/
theorem checked_journal {K D : Type} {n : Nat}
    (res : Residual R H k p e) (ok : Decision k e a f count coins)
    (g : Graph K D n) (lanes : K → Nat)
    (hash : D → D → D) (legal : K → D → D → D → Prop)
    {accept bad : Fin n → Prop} (tree : Local g (Edge hash legal) lanes accept bad)
    (root : Fin n) (binding : e.sfq a → accept root)
    (key : K) (s : Frontier D) (xs : List (Request D))
    (pins : g.claim root = requested hash key s xs) :
    Path legal key s.root xs (xs.foldl (advance hash) s).root ∨
    Located hash legal key s xs ∨
    (∃ i, InCausalCone g.parents i root ∧ bad i) ∨ Failure A R H k p count coins := by
  by_cases fail : Failure A R H k p count coins
  · exact .inr (.inr (.inr fail))
  · have sfq := (reaches res ok fail).1
    exact (journal g lanes hash legal tree root (binding sfq) key s xs pins).imp_right
      (fun hr => hr.imp_right Or.inl)

#assert_std_axioms reaches checked_request checked_journal
end PanZk.Zkvm.CycleSound
