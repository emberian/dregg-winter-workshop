import Dsig.Logic.BilatticeAft
import Dsig.ConcreteSecurity.Counting
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Single-rank certificates for weighted thresholds

A rule tests two independent sets of available occurrences. This view
also describes the four local tests, including the complement of the
set of admissible blockers. An auxiliary expansion into conjunctions
transports the normal-program theorem, with exactly the same rank.
Neither solving nor checking constructs that expansion.
-/

namespace Dsig.Logic.AggregateSingleRank
open Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank Dsig.Logic.WfsAlternating
open Dsig.Logic.BilatticeAft
set_option autoImplicit false

abbrev Body := List (Nat × Nat)

structure AggRule where
  head : Nat
  pos : Body
  neg : Body
  threshold : Nat
  deriving Repr, Inhabited, DecidableEq

structure AggProgram where
  numAtoms : Nat
  rules : List AggRule
  deriving Repr, DecidableEq

def AggProgram.WF (P : AggProgram) : Prop :=
  ∀ r ∈ P.rules, r.head < P.numAtoms ∧ (∀ b ∈ r.pos, b.1 < P.numAtoms) ∧
    ∀ c ∈ r.neg, c.1 < P.numAtoms

def weight (s : AtomSet) : Body → Nat
  | [] => 0
  | (b,w)::xs => (if s b then w else 0) + weight s xs

def negated (s : AtomSet) : AtomSet := fun a => !s a
def mass (xs : Body) := weight (fun _ => true) xs

theorem partition_weight (s : AtomSet) (xs : Body) :
    weight s xs + weight (negated s) xs = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold mass at *
    cases h : s x.1 <;> simp [weight,negated,h] at * <;> omega

def score (r : AggRule) (x y : AtomSet) := weight x r.pos + weight y r.neg

/-- Even a negative shifted threshold is allowed. Truncation there is
exact since the score is nonnegative. -/
theorem signed_shift (p q : Body) (x y : AtomSet) (t : Int) :
    t ≤ (weight x p : Int) - weight y q ↔
    (t + mass q).toNat ≤ weight x p + weight (negated y) q := by
  have := partition_weight y q
  omega

private theorem weight_mono {x y : AtomSet} (s : SubSet x y) (xs : Body) :
    weight x xs ≤ weight y xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [weight,weight]
    apply Nat.add_le_add _ ih
    cases e : x a.1
    · simp
    · simp [s _ e]

/-- `y` records the available negative literals. -/
def Fires (P : AggProgram) (x y : AtomSet) (a : Nat) : Prop :=
  ∃ r ∈ P.rules, r.head = a ∧ r.threshold ≤ score r x y

def aggStep (P : AggProgram) (x y : AtomSet) : AtomSet :=
  fun a => decide (a < P.numAtoms) && P.rules.any fun r =>
    decide (r.head = a ∧ r.threshold ≤ score r x (negated y))

theorem aggStep_iff (P : AggProgram) (x y : AtomSet) (a : Nat) :
    aggStep P x y a = true ↔ a < P.numAtoms ∧ Fires P x (negated y) a := by
  simp [aggStep,Fires,List.any_eq_true]

theorem aggMixed (P : AggProgram) : Mixed P.numAtoms (aggStep P) := by
  refine ⟨fun _ _ _ h => ((aggStep_iff ..).mp h).1,?_⟩
  intro x u y v hx hy i hi
  obtain ⟨b,r,hr,e,w⟩ := (aggStep_iff ..).mp hi
  have hn : SubSet (negated y) (negated v) := by
    intro j hj
    simp only [negated,Bool.not_eq_true'] at hj ⊢
    exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion (hj.symm.trans (hy j h))
  exact (aggStep_iff ..).mpr ⟨b,r,hr,e,Nat.le_trans w
    (Nat.add_le_add (weight_mono hx _) (weight_mono hn _))⟩

def aggWfsT (P : AggProgram) := (model P.numAtoms (aggStep P)).1
def aggWfsF (P : AggProgram) := complement P.numAtoms (model P.numAtoms (aggStep P)).2

#assert_std_axioms partition_weight signed_shift aggStep_iff aggMixed

def earlier (s : AtomSet) (k : Nat → Nat) (a : Nat) : AtomSet :=
  fun b => s b && decide (k b < k a)

def unblocked (s : AtomSet) (k : Nat → Nat) (a : Nat) : AtomSet :=
  fun b => !(s b && decide (k b ≤ k a))

/-- Negating a firing test makes the blocking constraint universal over
all rules with the given head. Ties block on positive occurrences only. -/
structure AggSingleRankCert (P : AggProgram) (t f : AtomSet) (k : Nat → Nat) : Prop where
  bounded_t : Bounded P.numAtoms t
  bounded_f : Bounded P.numAtoms f
  disjoint : ∀ a, a < P.numAtoms → ¬ (t a = true ∧ f a = true)
  bounded_rank : ∀ a, a < P.numAtoms → k a < P.numAtoms
  closed_t : ∀ a, Fires P t f a → t a = true
  t_rank : ∀ a, t a = true → Fires P (earlier t k a) (earlier f k a) a
  f_unfounded : ∀ a, f a = true → ¬ Fires P (unblocked f k a) (negated (earlier t k a)) a
  u_rank : ∀ a, a < P.numAtoms → t a = false → f a = false →
    Fires P (earlier (negated f) k a) (negated t) a

variable {P : AggProgram} {Q : GroundProgram} {t f : AtomSet} {k : Nat → Nat}

theorem blocking_iff (P : AggProgram) (t f : AtomSet) (k : Nat → Nat) (a : Nat) :
    ¬ Fires P (unblocked f k a) (negated (earlier t k a)) a ↔
      ∀ r ∈ P.rules, r.head = a →
        score r (unblocked f k a) (negated (earlier t k a)) < r.threshold := by
  simp [Fires,Nat.not_le]

/-- The two presentations agree on all availability tests, even when
positive and negative occurrences of the same atom are both available. -/
structure Presentation (P : AggProgram) (Q : GroundProgram) : Prop where
  size : P.numAtoms = Q.numAtoms
  body : ∀ x y a, Fires P x y a ↔
    ∃ r ∈ Q.rules, r.head = a ∧ (∀ b ∈ r.pos, x b = true) ∧ (∀ c ∈ r.neg, y c = true)

namespace Presentation
variable (d : Presentation P Q)
include d

theorem step (x y : AtomSet) : aggStep P x y = reductTp Q y x := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [aggStep_iff,d.size,d.body,reductTp_iff,negated,Bool.not_eq_true']

theorem block (t f : AtomSet) (k : Nat → Nat) (a : Nat) :
    ¬ Fires P (unblocked f k a) (negated (earlier t k a)) a ↔
      ∀ r ∈ Q.rules, r.head = a →
        (∃ b ∈ r.pos, f b = true ∧ k b ≤ k a) ∨
        (∃ c ∈ r.neg, t c = true ∧ k c < k a) := by
  rw [d.body]
  have e (x y : Bool) : (! (x && y)) = true ↔ ¬ (x = true ∧ y = true) := by
    cases x <;> cases y <;> decide
  simp only [unblocked,negated,earlier,e,decide_eq_true_eq]
  constructor
  · intro no r hr eq
    apply Classical.byContradiction
    intro h
    exact no ⟨r,hr,eq,fun b hb h' => h (.inl ⟨b,hb,h'⟩),fun c hc h' => h (.inr ⟨c,hc,h'⟩)⟩
  · rintro h ⟨r,hr,eq,hp,hn⟩
    rcases h r hr eq with ⟨b,hb,hb'⟩ | ⟨c,hc,hc'⟩
    · exact hp b hb hb'
    · exact hn c hc hc'

theorem cert (t f : AtomSet) (k : Nat → Nat) :
    AggSingleRankCert P t f k ↔ SingleRankCert Q t f k := by
  have tr (a : Nat) : Fires P (earlier t k a) (earlier f k a) a ↔
      ∃ r ∈ Q.rules, r.head = a ∧ (∀ b ∈ r.pos, t b = true ∧ k b < k a) ∧
        (∀ b ∈ r.neg, f b = true ∧ k b < k a) := by
    simp only [d.body,earlier,Bool.and_eq_true,decide_eq_true_eq]
  have ur (a : Nat) : Fires P (earlier (negated f) k a) (negated t) a ↔
      ∃ r ∈ Q.rules, r.head = a ∧ (∀ b ∈ r.neg, t b = false) ∧
        (∀ b ∈ r.pos, f b = false ∧ k b < k a) := by
    simp only [d.body,earlier,negated,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => and_comm
  constructor
  · rintro ⟨bt,bf,dis,bd,cl,ht,hf,hu⟩
    rw [d.size] at bt bf dis bd hu
    exact ⟨⟨bt,bf,dis,bd,fun r hr hp hn => cl _ ((d.body ..).mpr ⟨r,hr,rfl,hp,hn⟩),
      fun a h => (tr a).mp (ht a h),fun a h => (d.block ..).mp (hf a h)⟩,
      fun a ha x y => (ur a).mp (hu a ha x y)⟩
  · rintro ⟨⟨bt,bf,dis,bd,cl,ht,hf⟩,hu⟩
    rw [← d.size] at bt bf dis bd hu
    refine ⟨bt,bf,dis,bd,?_,fun a h => (tr a).mpr (ht a h),
      fun a h => (d.block ..).mpr (hf a h),fun a ha x y => (ur a).mpr (hu a ha x y)⟩
    intro a ha
    obtain ⟨r,hr,rfl,hp,hn⟩ := (d.body ..).mp ha
    exact cl r hr hp hn

theorem reductStages (y : AtomSet) (j : Nat) :
    iter P.numAtoms (fun x => aggStep P x y) j = reductStage Q y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter_succ (fun x => (aggMixed P).bound x y),ih,d.step]
    rfl

theorem reduct (y : AtomSet) : Γ P.numAtoms (aggStep P) y = gamma Q y := by
  unfold Γ lfp
  rw [d.reductStages,d.size]
  rfl

theorem stages (hr : InRange Q) (j : Nat) :
    let p := stage P.numAtoms (aggStep P) j
    (p.1,complement P.numAtoms p.2) = wfsIter Q j := by
  induction j with
  | zero =>
    apply Prod.ext
    · rfl
    · funext a
      simp [stage,bottom,atoms,complement,wfsIter]
  | succ j ih =>
    dsimp only at ih ⊢
    rw [(aggMixed P).next,W,wfsIter,← ih]
    apply Prod.ext
    · simp only [d.step]
      funext a
      apply Bool.eq_iff_iff.mpr
      rw [tpOp_iff,reductTp_iff]
      apply and_congr_right
      intro _
      apply exists_congr
      intro r
      apply and_congr_right
      intro h
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      exact forall_congr' fun c => forall_congr' fun hc =>
        (complement_mem.trans (and_iff_right (d.size.symm ▸ (hr r h).2.2 c hc))).symm
    · simp only [d.reduct]
      rw [d.size]
      rfl

theorem model_eq (hr : InRange Q) : aggWfsT P = wfsT Q ∧ aggWfsF P = wfsF Q := by
  have e := d.stages hr P.numAtoms
  dsimp only at e
  rw [(aggMixed P).converges] at e
  have eq : wfsIter Q P.numAtoms = wfsIter Q Q.numAtoms := congrArg _ d.size
  have ht := congrArg Prod.fst (e.trans eq)
  have hf := congrArg Prod.snd (e.trans eq)
  exact ⟨ht,hf⟩

end Presentation

#assert_std_axioms blocking_iff Presentation.step Presentation.block Presentation.cert
  Presentation.reductStages Presentation.reduct Presentation.stages Presentation.model_eq

/-! ## Unit weights and expansion -/

private theorem exists_map {α β : Type} {xs : List α} {g : α → β} {p : β → Prop} :
    (∃ y ∈ xs.map g, p y) ↔ ∃ x ∈ xs, p (g x) := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,List.mem_map_of_mem hx,h⟩

private theorem exists_flat {α β : Type} {xs : List α} {g : α → List β} {p : β → Prop} :
    (∃ y ∈ xs.flatMap g, p y) ↔ ∃ x ∈ xs, ∃ y ∈ g x, p y := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hy
    exact ⟨x,hx,y,hm,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨y,List.mem_flatMap.mpr ⟨x,hx,hy⟩,h⟩

def unitBody (xs : List Nat) : Body := xs.map fun a => (a,1)
def unitRule (r : GroundRule) : AggRule :=
  ⟨r.head,unitBody r.pos,unitBody r.neg,r.pos.length + r.neg.length⟩
def normalToAgg (Q : GroundProgram) : AggProgram := ⟨Q.numAtoms,Q.rules.map unitRule⟩

theorem unit_spec (xs : List Nat) (s : AtomSet) :
    weight s (unitBody xs) ≤ xs.length ∧
    (weight s (unitBody xs) = xs.length ↔ ∀ i ∈ xs, s i = true) := by
  induction xs with
  | nil => simp [unitBody,weight]
  | cons x xs ih =>
    simp only [unitBody,List.map_cons,weight,List.length_cons,List.forall_mem_cons] at *
    rw [← ih.2]
    cases s x <;> simp <;> omega

theorem normal_presentation (Q : GroundProgram) : Presentation (normalToAgg Q) Q := by
  refine ⟨rfl,?_⟩
  intro x y a
  simp only [Fires,normalToAgg,exists_map,unitRule,score]
  refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => ?_
  obtain ⟨p,ep⟩ := unit_spec r.pos x
  obtain ⟨q,eq⟩ := unit_spec r.neg y
  rw [← ep,← eq]
  omega

theorem normalToAgg_wf (Q : GroundProgram) : (normalToAgg Q).WF ↔ InRange Q := by
  simp only [AggProgram.WF,normalToAgg,List.forall_mem_map,unitRule,unitBody,InRange]

theorem normalToAgg_cert_iff (Q : GroundProgram) (t f : AtomSet) (k : Nat → Nat) :
    AggSingleRankCert (normalToAgg Q) t f k ↔ SingleRankCert Q t f k :=
  (normal_presentation Q).cert t f k

theorem normalToAgg_model (hq : InRange Q) :
    (∀ p, Φ (aggStep (normalToAgg Q)) p = Φ (fun x y => reductTp Q y x) p) ∧
    aggWfsT (normalToAgg Q) = wfsT Q ∧ aggWfsF (normalToAgg Q) = wfsF Q :=
  ⟨fun _ => Prod.ext ((normal_presentation Q).step ..) ((normal_presentation Q).step ..),
    (normal_presentation Q).model_eq hq⟩

#assert_std_axioms unit_spec normal_presentation normalToAgg_wf normalToAgg_cert_iff normalToAgg_model

private abbrev Choice := List Nat × Nat

private def choices : Body → List Choice
  | [] => [([],0)]
  | (a,w)::xs =>
    let rest := choices xs
    rest ++ rest.map fun z => (a::z.1,w+z.2)

private theorem choice_le (s : AtomSet) (xs : Body) (z : Choice) (hz : z ∈ choices xs)
    (h : ∀ i ∈ z.1, s i = true) : z.2 ≤ weight s xs := by
  induction xs generalizing z with
  | nil => simp [choices] at hz; subst z; exact Nat.le_refl _
  | cons a xs ih =>
    rw [choices,List.mem_append] at hz
    rw [weight]
    rcases hz with hz | hz
    · exact Nat.le_trans (ih z hz h) (Nat.le_add_left _ _)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp h
      rw [ha,ite_eq_left rfl]
      exact Nat.add_le_add_left (ih u hu hs) _

private theorem choice_max (s : AtomSet) (xs : Body) :
    ∃ z ∈ choices xs, (∀ i ∈ z.1, s i = true) ∧ z.2 = weight s xs := by
  induction xs with
  | nil => exact ⟨([],0),List.mem_cons_self,by simp,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,hu,hs,e⟩ := ih
    rw [choices,weight]
    cases h : s a.1
    · exact ⟨u,List.mem_append_left _ hu,hs,by simpa⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem hu),
        List.forall_mem_cons.mpr ⟨h,hs⟩,by simp [e]⟩

private theorem choice_bound (xs : Body) (z : Choice) (hz : z ∈ choices xs)
    {n : Nat} (b : ∀ a ∈ xs, a.1 < n) : ∀ i ∈ z.1, i < n := by
  induction xs generalizing z with
  | nil => simp [choices] at hz; subst z; simp
  | cons a xs ih =>
    rw [choices,List.mem_append] at hz
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp b
    rcases hz with hz | hz
    · exact ih z hz hs
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      exact List.forall_mem_cons.mpr ⟨ha,ih u hu hs⟩

/-- A proof device. Occurrences, including duplicates, are independent
choices. Retain a conjunction precisely when its total meets the threshold. -/
private def expand (P : AggProgram) : GroundProgram :=
  ⟨P.numAtoms,P.rules.flatMap fun r => (choices r.pos).flatMap fun p =>
    ((choices r.neg).filter fun q => decide (r.threshold ≤ p.2 + q.2)).map fun q =>
      ⟨r.head,p.1,q.1⟩⟩

private theorem expand_range (wf : P.WF) : InRange (expand P) := by
  simp only [InRange,expand,List.forall_mem_flatMap,List.forall_mem_map,List.mem_filter]
  intro r hr p hp q hq
  obtain ⟨b,bp,bq⟩ := wf r hr
  exact ⟨b,choice_bound _ _ hp bp,choice_bound _ _ hq.1 bq⟩

private theorem expand_spec (P : AggProgram) : Presentation P (expand P) := by
  refine ⟨rfl,?_⟩
  intro x y a
  simp only [expand,exists_flat,exists_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,e,w⟩
    obtain ⟨p,hp,s,ep⟩ := choice_max x r.pos
    obtain ⟨q,hq,t,eq⟩ := choice_max y r.neg
    exact ⟨r,hr,p,hp,q,⟨hq,by rw [ep,eq]; exact w⟩,e,s,t⟩
  · rintro ⟨r,hr,p,hp,q,⟨hq,w⟩,e,s,t⟩
    exact ⟨r,hr,e,Nat.le_trans w (Nat.add_le_add (choice_le x _ p hp s) (choice_le y _ q hq t))⟩

/-- Exactness for all natural weights, including zero, arbitrary
multiplicities, empty bodies and empty universes. -/
theorem aggSingleRank_iff (wf : P.WF) (t f : AtomSet) :
    (∃ k, AggSingleRankCert P t f k) ↔ t = aggWfsT P ∧ f = aggWfsF P := by
  have d := expand_spec P
  have hr := expand_range wf
  rw [(d.model_eq hr).1,(d.model_eq hr).2,exists_congr (d.cert t f),wfsSingleRank_iff hr]
  exact and_congr ⟨funext,congrFun⟩ ⟨funext,congrFun⟩

#assert_std_axioms aggSingleRank_iff

/-! ## A counted scan

The machine accumulator promotes on overflow. A visit counts a rule,
a weighted occurrence, an initialized flag or a final atom test. With
unbounded input integers this is a visit bound, not a bit complexity bound.
-/

inductive Total where
  | word (v : UInt64)
  | wide (v : Nat)
  deriving DecidableEq, Repr

def Total.value : Total → Nat
  | .word v => v.toNat
  | .wide v => v

@[inline] def Total.add : Total → Nat → Total
  | .word v,w =>
    if w < 2^64 then
      let u := v + w.toUInt64
      if u < v then .wide (v.toNat + w) else .word u
    else .wide (v.toNat + w)
  | .wide v,w => .wide (v+w)

theorem Total.add_exact (v : Total) (w : Nat) : (v.add w).value = v.value + w := by
  cases v with
  | wide => rfl
  | word v =>
    simp only [add]
    split
    · rename_i h
      split
      · rfl
      · rename_i hu
        simp only [value,UInt64.lt_iff_toNat_lt,UInt64.toNat_add,
          Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h] at hu ⊢
        have := UInt64.toNat_lt v
        omega
    · rfl

#tooth wrapping_erases_support :
    (18446744073709551615 : UInt64) + 1 = 0 ∧
    (Total.word 18446744073709551615).add 1 = .wide (2^64) := by decide

#assert_std_axioms Total.add_exact wrapping_erases_support

private structure Sums where
  inside : Bool
  closed : Total
  support : Total
  possible : Total
  visits : Nat

private def initSums : Sums := ⟨true,.word 0,.word 0,.word 0,0⟩

/-- The head's status selects the strict T test or the U reduct test.
The remaining two sums check closure and the maximal unblocked body. -/
private structure Tests where
  closed : AtomSet
  support : AtomSet
  possible : AtomSet

private def posTests (t f : AtomSet) (k : Nat → Nat) (a : Nat) : Tests :=
  ⟨t,if t a then earlier t k a else earlier (negated f) k a,unblocked f k a⟩

private def negTests (t f : AtomSet) (k : Nat → Nat) (a : Nat) : Tests :=
  ⟨f,if t a then earlier f k a else negated t,negated (earlier t k a)⟩

@[inline] private def visit (n : Nat) (p : Tests) (s : Sums) (x : Nat × Nat) : Sums :=
  let (a,w) := x
  ⟨s.inside && decide (a < n),s.closed.add (if p.closed a then w else 0),
    s.support.add (if p.support a then w else 0),s.possible.add (if p.possible a then w else 0),
    s.visits + 1⟩

private theorem body_spec (n : Nat) (p : Tests) (xs : Body) (s : Sums) :
    let v := xs.foldl (visit n p) s
    v.inside = (s.inside && xs.all (fun x => decide (x.1 < n))) ∧
    v.closed.value = s.closed.value + weight p.closed xs ∧
    v.support.value = s.support.value + weight p.support xs ∧
    v.possible.value = s.possible.value + weight p.possible xs ∧
    v.visits = s.visits + xs.length := by
  induction xs generalizing s with
  | nil => simp [weight]
  | cons x xs ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (visit n p s x)
    simp only [List.foldl_cons,a,b,c,d,e]
    simp [visit,Total.add_exact,weight,Bool.and_assoc,Nat.add_assoc,Nat.add_comm 1]

private def good (n : Nat) (t f : AtomSet) (k : Nat → Nat) (r : AggRule) : Bool :=
  decide (r.head < n) && r.pos.all (fun x => decide (x.1 < n)) &&
    r.neg.all (fun x => decide (x.1 < n)) &&
    (decide (score r t f < r.threshold) || t r.head) &&
    (!f r.head || decide (score r (unblocked f k r.head) (negated (earlier t k r.head)) < r.threshold))

private def mark (t f : AtomSet) (k : Nat → Nat) (r : AggRule) : Bool :=
  decide (r.threshold ≤ score r (posTests t f k r.head).support (negTests t f k r.head).support)

private structure Pass where
  ok : Bool
  marks : Array Bool
  visits : Nat

private def initial (n : Nat) : Pass := ⟨true,Array.replicate n false,n⟩

@[noinline] private def save (ok : Bool) (count a : Nat) (flag : Bool) (arr : Array Bool) : Pass :=
  ⟨ok,if flag then arr.setIfInBounds a true else arr,count⟩

@[inline] private def record (n : Nat) (t f : AtomSet) (s : Pass) (a threshold : Nat)
    (v : Sums) : Pass :=
  let ok := decide (a < n) && v.inside && (decide (v.closed.value < threshold) || t a) &&
    (!f a || decide (v.possible.value < threshold))
  save (s.ok && ok) (s.visits + 1 + v.visits) a (decide (threshold ≤ v.support.value)) s.marks

private def row (n : Nat) (t f : AtomSet) (k : Nat → Nat) (s : Pass) (r : AggRule) : Pass :=
  let p := r.pos.foldl (visit n (posTests t f k r.head)) initSums
  let v := r.neg.foldl (visit n (negTests t f k r.head)) p
  record n t f s r.head r.threshold v

private theorem row_spec (n : Nat) (t f : AtomSet) (k : Nat → Nat) (s : Pass) (r : AggRule) :
    row n t f k s r =
      save (s.ok && good n t f k r) (s.visits + 1 + (r.pos.length + r.neg.length))
        r.head (mark t f k r) s.marks := by
  obtain ⟨a,b,c,d,e⟩ := body_spec n (posTests t f k r.head) r.pos initSums
  obtain ⟨u,v,w,x,y⟩ := body_spec n (negTests t f k r.head) r.neg
    (r.pos.foldl (visit n (posTests t f k r.head)) initSums)
  simp only [row,record,u,v,w,x,y,a,b,c,d,e]
  simp only [initSums,Total.value,UInt64.reduceToNat,
    Nat.zero_add,Bool.true_and,good,mark,score,posTests,negTests,Bool.and_assoc]
  rfl

def literalCount (rs : List AggRule) : Nat := (rs.map fun r => r.pos.length + r.neg.length).sum

private theorem scan_spec (n : Nat) (t f : AtomSet) (k : Nat → Nat) (rs : List AggRule) (s : Pass) :
    let v := rs.foldl (row n t f k) s
    v.ok = (s.ok && rs.all (good n t f k)) ∧
    (∀ i, i < s.marks.size → v.marks.getD i false =
      (s.marks.getD i false || rs.any fun r => decide (r.head = i) && mark t f k r)) ∧
    v.visits = s.visits + rs.length + literalCount rs := by
  induction rs generalizing s with
  | nil => simp [literalCount]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    obtain ⟨a,b,c⟩ := ih (row n t f k s r)
    refine ⟨?_,?_,?_⟩
    · rw [a,row_spec]; simp [save,Bool.and_assoc]
    · intro i hi
      have bound : i < (row n t f k s r).marks.size := by
        rw [row_spec,save]
        split <;> simpa
      rw [b i bound,row_spec]
      have flag : (s.marks.setIfInBounds r.head true).getD i false =
          (s.marks.getD i false || decide (r.head = i)) := by
        simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
        by_cases he : r.head = i
        · simp [he,hi]
        · simp [he]
      cases h : mark t f k r <;> simp [save,h,flag,Bool.or_assoc]
    · rw [c,row_spec]
      simp only [save,List.length_cons,literalCount,List.map_cons,List.sum_cons]
      omega

private def finish (n : Nat) (f : AtomSet) (k : Nat → Nat) (s : Pass) : Bool × Nat :=
  n.fold (fun a _ (v : Bool × Nat) =>
    (v.1 && (decide (k a < n) && (f a || s.marks.getD a false)),v.2+1)) (s.ok,s.visits)

private theorem finish_spec (n : Nat) (f : AtomSet) (k : Nat → Nat) (s : Pass) :
    finish n f k s =
      (s.ok && (List.range n).all (fun a => decide (k a < n) && (f a || s.marks.getD a false)),
        s.visits+n) := by
  let p := fun a => decide (k a < n) && (f a || s.marks.getD a false)
  suffices ∀ m : Nat, m.fold (fun a _ (v : Bool × Nat) => (v.1 && p a,v.2+1)) (s.ok,s.visits) =
    (s.ok && (List.range m).all p,s.visits+m) from this n
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.fold_succ,ih]; simp [List.range_succ,Bool.and_assoc,Nat.add_assoc]

def checkAggSingleCounted (P : AggProgram) (s : Array WfsVal) (rank : Array Nat) : Bool × Nat :=
  if s.size = P.numAtoms ∧ rank.size = P.numAtoms then
    let k := fun i => rank.getD i 0
    let v := P.rules.foldl (row P.numAtoms (trueSet s) (falseSet s) k) (initial P.numAtoms)
    finish P.numAtoms (falseSet s) k v
  else (false,0)

def checkAggSingle (P : AggProgram) (s : Array WfsVal) (rank : Array Nat) :=
  (checkAggSingleCounted P s rank).1

/-- Includes rejected rows and ranks. A header mismatch exits before allocation. -/
theorem checkAggSingle_visits (P : AggProgram) (s : Array WfsVal) (rank : Array Nat) :
    (checkAggSingleCounted P s rank).2 = if s.size = P.numAtoms ∧ rank.size = P.numAtoms then
      2 * P.numAtoms + P.rules.length + literalCount P.rules else 0 := by
  unfold checkAggSingleCounted
  split
  · rw [finish_spec,(scan_spec ..).2.2]
    simp only [initial]
    omega
  · rfl

#assert_std_axioms checkAggSingle_visits

private theorem good_iff (n : Nat) (t f : AtomSet) (k : Nat → Nat) (r : AggRule) :
    good n t f k r = true ↔
      (r.head < n ∧ (∀ b ∈ r.pos, b.1 < n) ∧ (∀ b ∈ r.neg, b.1 < n)) ∧
      (r.threshold ≤ score r t f → t r.head = true) ∧
      (f r.head = true →
        score r (unblocked f k r.head) (negated (earlier t k r.head)) < r.threshold) := by
  have lt (u v : Nat) (b : Bool) :
      (decide (u < v) || b) = true ↔ (v ≤ u → b = true) := by
    cases b <;> simp
  have imp (u v : Bool) : (!u || v) = true ↔ (u = true → v = true) := by
    cases u <;> simp
  simp only [good,Bool.and_eq_true,lt,imp,decide_eq_true_eq,List.all_eq_true,and_assoc]

private theorem labels {s : Array WfsVal} {n : Nat} (hs : s.size = n) (i : Nat) :
    (trueSet s i = true → i < n) ∧ (falseSet s i = true → i < n) ∧
    ¬ (trueSet s i = true ∧ falseSet s i = true) := by
  by_cases h : i < n
  · simp [trueSet,falseSet,h]
    grind
  · simp [trueSet,falseSet,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none
      (show s.size ≤ i by omega)]

private theorem scan_iff (P : AggProgram) (t f : AtomSet) (k : Nat → Nat) :
    (finish P.numAtoms f k (P.rules.foldl (row P.numAtoms t f k) (initial P.numAtoms))).1 = true ↔
      (∀ r ∈ P.rules, good P.numAtoms t f k r = true) ∧
      ∀ i, i < P.numAtoms → k i < P.numAtoms ∧
        (f i = true ∨ Fires P (posTests t f k i).support (negTests t f k i).support i) := by
  obtain ⟨a,b,_⟩ := scan_spec P.numAtoms t f k P.rules (initial P.numAtoms)
  rw [finish_spec]
  simp only [a,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine and_congr (and_iff_right rfl) ?_
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [b i (by simpa [initial])]
  have z : (initial P.numAtoms).marks.getD i false = false := by
    simp [initial,Array.getD_eq_getD_getElem?,hi]
  simp only [z,Bool.false_or,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,mark,Fires]
  refine and_congr_right fun _ => or_congr_right <|
    exists_congr fun r => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [h]

/-- Exact acceptance of each *individual* rank array. -/
theorem checkAggSingle_iff (P : AggProgram) (s : Array WfsVal) (rank : Array Nat) :
    checkAggSingle P s rank = true ↔ P.WF ∧ s.size = P.numAtoms ∧ rank.size = P.numAtoms ∧
      AggSingleRankCert P (trueSet s) (falseSet s) (fun a => rank.getD a 0) := by
  unfold checkAggSingle checkAggSingleCounted
  split
  · rename_i h
    obtain ⟨hs,hk⟩ := h
    dsimp only
    rw [scan_iff]
    simp only [good_iff]
    constructor
    · rintro ⟨rules,atoms⟩
      refine ⟨fun r hr => (rules r hr).1,hs,hk,fun a => (labels hs a).1,
        fun a => (labels hs a).2.1,fun a _ => (labels hs a).2.2,fun i b => (atoms i b).1,
        ?_,?_,?_,?_⟩
      · rintro _ ⟨r,hr,rfl,w⟩
        exact (rules r hr).2.1 w
      · intro i hi
        have m := (atoms i ((labels hs i).1 hi)).2.resolve_left fun hf =>
          (labels hs i).2.2 ⟨hi,hf⟩
        simpa [posTests,negTests,hi] using m
      · intro i hi
        rw [blocking_iff]
        rintro r hr rfl
        exact (rules r hr).2.2 hi
      · intro i b ht hf
        have m := (atoms i b).2.resolve_left (by simp [hf])
        simpa [posTests,negTests,ht] using m
    · rintro ⟨wf,_,_,c⟩
      refine ⟨fun r hr => ⟨wf r hr,fun w => c.closed_t _ ⟨r,hr,rfl,w⟩,
        fun h => (blocking_iff ..).mp (c.f_unfounded _ h) r hr rfl⟩,?_⟩
      intro i b
      refine ⟨c.bounded_rank _ b,?_⟩
      cases hf : falseSet s i with
      | true => exact .inl rfl
      | false =>
        right
        cases ht : trueSet s i with
        | true => simpa [posTests,negTests,ht] using c.t_rank i ht
        | false => simpa [posTests,negTests,ht] using c.u_rank i b ht hf
  · rename_i h
    exact iff_of_false (by decide) (fun a => h ⟨a.2.1,a.2.2.1⟩)

#assert_std_axioms checkAggSingle_iff

/-! ## Certifying evaluation

Decided keys are the first stages of W. Undefined keys come afterwards
in order of first appearance in the positive reduct. Dense ranks count
strictly smaller keys, preserving ties. The construction is a reference
solver, separate from the linear verification bound.
-/

def aggKey (P : AggProgram) (a : Nat) : Nat :=
  let n := P.numAtoms
  if aggWfsT P a || aggWfsF P a then
    findMinStage (fun j => decided n (stage n (aggStep P) j) a) (n+1) 0
  else
    n + 1 + findMinStage (fun j => iter n (fun x => aggStep P x (aggWfsT P)) j a) (n+1) 0

def aggRanks (P : AggProgram) : Array Nat :=
  let keys := Array.ofFn fun i : Fin P.numAtoms => aggKey P i
  Array.ofFn fun i : Fin P.numAtoms =>
    ((List.range P.numAtoms).filter fun b => decide (keys.getD b 0 < keys.getD i 0)).length

def aggStatus (P : AggProgram) : Array WfsVal :=
  let p := model P.numAtoms (aggStep P)
  Array.ofFn fun i : Fin P.numAtoms =>
    if p.1 i then .trueVal else if p.2 i then .undefVal else .falseVal

def solveAggCertifying (P : AggProgram) : Array WfsVal × Array Nat := (aggStatus P,aggRanks P)

private theorem aggKey_eq (d : Presentation P Q) (hr : InRange Q) (a : Nat) :
    aggKey P a = modelKey Q a := by
  have e (j : Nat) : decided P.numAtoms (stage P.numAtoms (aggStep P) j) a =
      ((wfsIter Q j).1 a || (wfsIter Q j).2 a) := by
    rw [← d.stages hr j]
    rfl
  unfold aggKey modelKey canonicalSigmaNat canonicalEllSNat
  dsimp only
  simp only [(d.model_eq hr).1,(d.model_eq hr).2,e,d.reductStages]
  rw [d.size]

private theorem rank_eq (d : Presentation P Q) (hr : InRange Q) (i : Nat) (hi : i < P.numAtoms) :
    (aggRanks P).getD i 0 = modelRank Q i := by
  simp only [aggRanks,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,hi,↓reduceDIte,
    Option.getD_some,modelRank,← d.size]
  congr 1
  apply List.filter_congr
  intro b hb
  simp [List.mem_range.mp hb,aggKey_eq d hr]

private theorem transport_rank {u v : Nat → Nat} (hr : InRange Q)
    (h : SingleRankCert Q t f u) (e : ∀ i, i < Q.numAtoms → v i = u i) :
    SingleRankCert Q t f v := by
  refine ⟨⟨h.bounded_t,h.bounded_f,h.disjoint,fun i hi => by rw [e i hi]; exact h.bounded_rank i hi,
    h.closed_t,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨r,m,eq,hp,hn⟩ := h.t_rank a ha
    rw [e a (h.bounded_t a ha)]
    refine ⟨r,m,eq,fun i hi => ?_,fun i hi => ?_⟩
    · rw [e i ((hr r m).2.1 i hi)]; exact hp i hi
    · rw [e i ((hr r m).2.2 i hi)]; exact hn i hi
  · intro a ha r m eq
    rw [e a (h.bounded_f a ha)]
    rcases h.f_unfounded a ha r m eq with ⟨b,hb,bf,w⟩ | ⟨b,hb,bt,w⟩
    · exact .inl ⟨b,hb,bf,by rwa [e b (h.bounded_f b bf)]⟩
    · exact .inr ⟨b,hb,bt,by rwa [e b (h.bounded_t b bt)]⟩
  · intro a b ht hf
    obtain ⟨r,m,eq,hn,hp⟩ := h.u_rank a b ht hf
    rw [e a b]
    refine ⟨r,m,eq,hn,fun i hi => ?_⟩
    rw [e i ((hr r m).2.1 i hi)]
    exact hp i hi

theorem aggRanks_spec (wf : P.WF) :
    AggSingleRankCert P (aggWfsT P) (aggWfsF P) (fun i => (aggRanks P).getD i 0) := by
  have d := expand_spec P
  have hr := expand_range wf
  rw [d.cert,(d.model_eq hr).1,(d.model_eq hr).2]
  exact transport_rank hr (modelRank_spec hr) (rank_eq d hr)

theorem aggStatus_spec (P : AggProgram) :
    trueSet (aggStatus P) = aggWfsT P ∧ falseSet (aggStatus P) = aggWfsF P := by
  have h := (aggMixed P).valid
  have e (i : Nat) : trueSet (aggStatus P) i = aggWfsT P i ∧
      falseSet (aggStatus P) i = aggWfsF P i := by
    by_cases b : i < P.numAtoms
    · cases ht : aggWfsT P i with
      | true =>
        have hs := h.2 i ht
        unfold aggWfsT at ht
        simp [trueSet,falseSet,aggStatus,aggWfsF,complement,Array.getD_eq_getD_getElem?,b,ht,hs]
      | false =>
        unfold aggWfsT at ht
        cases hs : (model P.numAtoms (aggStep P)).2 i <;>
          simp [trueSet,falseSet,aggStatus,aggWfsF,complement,Array.getD_eq_getD_getElem?,b,ht,hs]
    · have ht := Bool.eq_false_iff.mpr fun x => b (h.1.1 i x)
      simp [trueSet,falseSet,aggStatus,aggWfsT,aggWfsF,complement,Array.getD_eq_getD_getElem?,b,ht]
  exact ⟨funext fun i => (e i).1,funext fun i => (e i).2⟩

theorem checkAggSingle_exact (P : AggProgram) (s : Array WfsVal) :
    (∃ rank, checkAggSingle P s rank = true) ↔ P.WF ∧ s.size = P.numAtoms ∧
      trueSet s = aggWfsT P ∧ falseSet s = aggWfsF P := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨wf,hs,_,hc⟩ := (checkAggSingle_iff ..).mp h
    exact ⟨wf,hs,(aggSingleRank_iff wf ..).mp ⟨_,hc⟩⟩
  · rintro ⟨wf,hs,ht,hf⟩
    refine ⟨aggRanks P,(checkAggSingle_iff ..).mpr ⟨wf,hs,by simp [aggRanks],?_⟩⟩
    rw [ht,hf]
    exact aggRanks_spec wf

theorem solveAggCertifying_accepted (wf : P.WF) :
    checkAggSingle P (solveAggCertifying P).1 (solveAggCertifying P).2 = true := by
  refine (checkAggSingle_iff ..).mpr ⟨wf,by simp [solveAggCertifying,aggStatus],
    by simp [solveAggCertifying,aggRanks],?_⟩
  simp only [solveAggCertifying,(aggStatus_spec P).1,(aggStatus_spec P).2]
  exact aggRanks_spec wf

#assert_std_axioms aggRanks_spec aggStatus_spec checkAggSingle_exact solveAggCertifying_accepted

/-! ## Compressed sparse rows

One occurrence array. Each row stores its head, threshold and the
offset separating positive from negative occurrences. Only the
specification decodes lists. The implementation validates each slice
before visiting it, stopping at the first malformed offset.
-/

structure Header where
  head : Nat
  threshold : Nat
  splitAt : Nat
  deriving Inhabited, Repr

structure Flat where
  n : Nat
  headers : Array Header
  offsets : Array Nat
  entries : Array (Nat × Nat)
  deriving Repr

namespace Flat

def off (p : Flat) (i : Nat) := p.offsets.getD i 0
def hdr (p : Flat) (i : Nat) := p.headers.getD i default

def Shape (p : Flat) := p.offsets.size = p.headers.size + 1 ∧ p.off 0 = 0 ∧
    p.off p.headers.size = p.entries.size
def Slice (p : Flat) (i : Nat) := p.off i ≤ (p.hdr i).splitAt ∧
    (p.hdr i).splitAt ≤ p.off (i+1) ∧ p.off (i+1) ≤ p.entries.size

instance (p : Flat) : Decidable p.Shape := by unfold Shape; infer_instance
instance (p : Flat) (i : Nat) : Decidable (p.Slice i) := by unfold Slice; infer_instance

def Layout (p : Flat) := p.Shape ∧ ∀ i, i < p.headers.size → p.Slice i

private def segment (p : Flat) (a b : Nat) : Body :=
  (List.range (b-a)).map fun j => p.entries.getD (a+j) (0,0)

def decodeRow (p : Flat) (i : Nat) : AggRule :=
  let h := p.hdr i
  ⟨h.head,p.segment (p.off i) h.splitAt,p.segment h.splitAt (p.off (i+1)),h.threshold⟩

def decode (p : Flat) : AggProgram := ⟨p.n,(List.range p.headers.size).map p.decodeRow⟩

private def foldSegment (p : Flat) (a b : Nat) (tests : Tests) (s : Sums) :=
  (b-a).fold (fun j _ v => visit p.n tests v (p.entries.getD (a+j) (0,0))) s

private theorem segment_eq (p : Flat) (a b : Nat) (tests : Tests) (s : Sums) :
    p.foldSegment a b tests s = (p.segment a b).foldl (visit p.n tests) s := by
  unfold foldSegment segment
  generalize b-a = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.fold_succ,ih,List.range_succ,List.map_append,List.foldl_append]
    rfl

private def flatRow (p : Flat) (t f : AtomSet) (k : Nat → Nat) (i : Nat) (s : Pass) :=
  let h := p.hdr i
  let u := p.foldSegment (p.off i) h.splitAt (posTests t f k h.head) initSums
  let v := p.foldSegment h.splitAt (p.off (i+1)) (negTests t f k h.head) u
  record p.n t f s h.head h.threshold v

private def scan (p : Flat) (t f : AtomSet) (k : Nat → Nat) (m : Nat) : Option Pass :=
  m.fold (fun i _ acc => acc.bind fun s =>
    if p.Slice i then some (p.flatRow t f k i s) else none) (some (initial p.n))

private theorem scan_eq (p : Flat) (t f : AtomSet) (k : Nat → Nat) (m : Nat) :
    p.scan t f k m =
      if (List.range m).all (fun i => decide (p.Slice i)) then
        some (((List.range m).map p.decodeRow).foldl (row p.n t f k) (initial p.n))
      else none := by
  unfold scan
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.fold_succ,ih,List.range_succ,List.all_append,List.map_append,List.foldl_append]
    have e (s : Pass) : p.flatRow t f k m s = row p.n t f k s (p.decodeRow m) := by
      simp only [flatRow,segment_eq]
      rfl
    cases h : (List.range m).all (fun i => decide (p.Slice i)) <;>
      by_cases u : p.Slice m <;> simp [u,e]

theorem entries_eq (p : Flat) (h : p.Layout) : literalCount p.decode.rules = p.entries.size := by
  have aux (m : Nat) (hm : m ≤ p.headers.size) :
      literalCount ((List.range m).map p.decodeRow) = p.off m := by
    induction m with
    | zero => simp [literalCount,h.1.2.1]
    | succ m ih =>
      have b := h.2 m hm
      unfold Slice at b
      have e := ih (by omega)
      simp only [List.range_succ,List.map_append,literalCount,List.sum_append]
      unfold literalCount at e
      rw [e]
      simp [decodeRow,segment]
      omega
  exact (aux _ (Nat.le_refl _)).trans h.1.2.2

end Flat

def checkAggSingleFlatCounted (p : Flat) (s : Array WfsVal) (rank : Array Nat) : Bool × Nat :=
  if p.Shape ∧ s.size = p.n ∧ rank.size = p.n then
    let k := fun i => rank.getD i 0
    match p.scan (trueSet s) (falseSet s) k p.headers.size with
    | none => (false,0)
    | some v => finish p.n (falseSet s) k v
  else (false,0)

def checkAggSingleFlat (p : Flat) (s : Array WfsVal) (rank : Array Nat) :=
  (checkAggSingleFlatCounted p s rank).1

theorem flat_refines (p : Flat) (s : Array WfsVal) (rank : Array Nat) :
    checkAggSingleFlatCounted p s rank =
      if (decide p.Shape && (List.range p.headers.size).all fun i => decide (p.Slice i)) then
        checkAggSingleCounted p.decode s rank else (false,0) := by
  unfold checkAggSingleFlatCounted checkAggSingleCounted
  simp only [Flat.scan_eq,Flat.decode]
  by_cases a : p.Shape <;> by_cases b : s.size = p.n ∧ rank.size = p.n <;>
    cases h : (List.range p.headers.size).all (fun i => decide (p.Slice i)) <;> simp [a,b]

private theorem layout_test (p : Flat) :
    (decide p.Shape && (List.range p.headers.size).all fun i => decide (p.Slice i)) = true ↔
      p.Layout := by simp [Flat.Layout,List.all_eq_true]

theorem checkAggSingleFlat_iff (p : Flat) (s : Array WfsVal) (rank : Array Nat) :
    checkAggSingleFlat p s rank = true ↔ p.Layout ∧ p.decode.WF ∧
      s.size = p.n ∧ rank.size = p.n ∧
      AggSingleRankCert p.decode (trueSet s) (falseSet s) (fun a => rank.getD a 0) := by
  rw [checkAggSingleFlat,flat_refines]
  change _ ↔ p.Layout ∧ (p.decode.WF ∧ s.size = p.decode.numAtoms ∧ rank.size = p.decode.numAtoms ∧ _)
  rw [← checkAggSingle_iff,checkAggSingle]
  split
  · rename_i h; exact (and_iff_right ((layout_test p).mp h)).symm
  · rename_i h; simp [mt (layout_test p).mpr h]

theorem checkAggSingleFlat_visits (p : Flat) (h : p.Layout) (s : Array WfsVal) (rank : Array Nat)
    (hs : s.size = p.n) (hk : rank.size = p.n) :
    (checkAggSingleFlatCounted p s rank).2 = 2*p.n + p.headers.size + p.entries.size := by
  rw [flat_refines,ite_eq_left ((layout_test p).mpr h),checkAggSingle_visits,p.entries_eq h]
  simp [Flat.decode,hs,hk]

theorem checkAggSingleFlat_exact (p : Flat) (s : Array WfsVal) :
    (∃ rank, checkAggSingleFlat p s rank = true) ↔ p.Layout ∧ p.decode.WF ∧
      s.size = p.n ∧ trueSet s = aggWfsT p.decode ∧ falseSet s = aggWfsF p.decode := by
  have e (r : Array Nat) : checkAggSingleFlat p s r = true ↔
      p.Layout ∧ checkAggSingle p.decode s r = true := by
    rw [checkAggSingleFlat_iff,checkAggSingle_iff]
    rfl
  rw [exists_congr e,exists_and_left,checkAggSingle_exact]
  rfl

theorem solver_flat (p : Flat) (h : p.Layout) (wf : p.decode.WF) :
    checkAggSingleFlatCounted p (solveAggCertifying p.decode).1 (solveAggCertifying p.decode).2 =
      (true,2*p.n + p.headers.size + p.entries.size) := by
  have a := solveAggCertifying_accepted wf
  have b := (checkAggSingle_iff ..).mp a
  refine Prod.ext ?_ (checkAggSingleFlat_visits p h _ _ b.2.1 b.2.2.1)
  rw [flat_refines,ite_eq_left ((layout_test p).mpr h)]
  exact a

#assert_std_axioms Flat.entries_eq flat_refines checkAggSingleFlat_iff checkAggSingleFlat_visits
  checkAggSingleFlat_exact solver_flat

/-! ## Quorums versus normal DNF

Equivalence here is input-output equivalence of a single layer of
rules. Atoms below `2*t` are inputs. The output starts absent. No
recursive subcomputation or auxiliary predicates are charged as literals.
-/

namespace Quorum

/-- Pascal's binomial coefficient from the finite counting library. -/
abbrev Nat.choose := Dsig.ConcreteSecurity.choose

def card (n : Nat) (x : AtomSet) := ((List.range n).filter x).length
def input (n : Nat) (x : AtomSet) : AtomSet := fun i => decide (i < n) && x i

def quorum (t : Nat) : AggProgram :=
  ⟨2*t+1,[⟨2*t,unitBody (List.range (2*t)),[],t⟩]⟩

theorem quorum_wf (t : Nat) : (quorum t).WF := by
  simp [AggProgram.WF,quorum,unitBody]
  omega

private theorem unit_count (xs : List Nat) (x : AtomSet) :
    weight x (unitBody xs) = (xs.filter x).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold unitBody at *
    cases h : x i <;> simp [weight,h,ih,Nat.add_comm]

theorem quorum_step (t : Nat) (x y : AtomSet) :
    aggStep (quorum t) x y (2*t) = true ↔ t ≤ card (2*t) x := by
  simp [aggStep_iff,Fires,quorum,score,unit_count,weight,card]

theorem quorum_visits (t : Nat) (s : Array WfsVal) (r : Array Nat)
    (hs : s.size = 2*t+1) (hr : r.size = 2*t+1) :
    (checkAggSingleCounted (quorum t) s r).2 = 2*(2*t+1) + 1 + 2*t := by
  rw [checkAggSingle_visits]
  simp [quorum,hs,hr,literalCount,unitBody]

private def extend (n : Nat) (b : Bool) (x : AtomSet) : AtomSet :=
  fun i => if i = n then b else x i

private theorem extend_card (n : Nat) (b : Bool) (x : AtomSet) :
    card (n+1) (extend n b x) = card n x + (if b then 1 else 0) := by
  have e : (List.range n).filter (extend n b x) = (List.range n).filter x := by
    apply List.filter_congr
    intro i hi
    simp [extend,Nat.ne_of_lt (List.mem_range.mp hi)]
  unfold card
  rw [List.range_succ,List.filter_append,e,List.length_append]
  cases b <;> simp [extend]

private theorem split_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons,h] <;> simp <;> omega

/-- Count the middle layer without an enumeration. Partition the cover
by whether its unique assignment contains the last coordinate. -/
private theorem cover_bound {α : Type} (n k : Nat) (rs : List α) (R : α → AtomSet → Prop)
    (cover : ∀ x, card n x = k → ∃ r ∈ rs, R r x)
    (unique : ∀ r ∈ rs, ∀ x y, card n x = k → card n y = k → R r x → R r y →
      ∀ i, i < n → x i = y i) : Nat.choose n k ≤ rs.length := by
  classical
  induction n generalizing k rs R with
  | zero =>
    cases k with
    | zero =>
      obtain ⟨r,hr,_⟩ := cover empty rfl
      exact List.length_pos_of_mem hr
    | succ k => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨r,hr,_⟩ := cover empty (by simp [card,empty])
      exact List.length_pos_of_mem hr
    | succ k =>
      let p : α → Bool := fun r => decide (∃ x, card (n+1) x = k+1 ∧ R r x ∧ x n = true)
      have tag (r : α) (hr : r ∈ rs) (x : AtomSet) (b : Bool)
          (c : card (n+1) (extend n b x) = k+1) (e : R r (extend n b x)) : p r = b := by
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro h
          obtain ⟨z,cz,rz,hz⟩ := of_decide_eq_true h
          simpa [extend,hz] using unique r hr _ _ c cz e rz n (Nat.lt_succ_self _)
        · intro hb
          exact decide_eq_true ⟨_,c,e,by simp [extend,hb]⟩
      have part (b : Bool) (j : Nat) (hj : j + (if b then 1 else 0) = k+1) :
          Nat.choose n j ≤ (rs.filter (fun r => decide (p r = b))).length := by
        have ec (x : AtomSet) (h : card n x = j) : card (n+1) (extend n b x) = k+1 := by
          rw [extend_card,h,hj]
        apply ih j _ (fun r x => R r (extend n b x))
        · intro x cx
          obtain ⟨r,hr,e⟩ := cover _ (ec x cx)
          exact ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (tag r hr x b (ec x cx) e)⟩,e⟩
        · intro r hr x y cx cy rx ry i hi
          have a := unique r (List.mem_filter.mp hr).1 _ _ (ec x cx) (ec y cy)
            rx ry i (Nat.lt_succ_of_lt hi)
          simpa [extend,Nat.ne_of_lt hi] using a
      have a := part true k rfl
      have b := part false (k+1) rfl
      have h := Nat.add_le_add a b
      simp only [Bool.decide_eq_true,Bool.decide_eq_false,split_length] at h
      exact h

private def matchesRule (n : Nat) (r : GroundRule) (x : AtomSet) :=
  r.head = n ∧ (∀ b ∈ r.pos, input n x b = true) ∧ (∀ c ∈ r.neg, input n x c = false)

def EquivalentDNF (t : Nat) (Q : GroundProgram) :=
  Q.numAtoms = 2*t+1 ∧ InRange Q ∧
    ∀ x, reductTp Q (input (2*t) x) (input (2*t) x) (2*t) =
      aggStep (quorum t) (input (2*t) x) (input (2*t) x) (2*t)

/-- The comparison class is inhabited for every threshold, including zero. -/
theorem exists_equivalent (t : Nat) : ∃ Q, EquivalentDNF t Q := by
  refine ⟨expand (quorum t),rfl,expand_range (quorum_wf t),fun x => ?_⟩
  rw [(expand_spec (quorum t)).step]

private theorem cover_iff {t : Nat} (e : EquivalentDNF t Q) (x : AtomSet) :
    (∃ r ∈ Q.rules, matchesRule (2*t) r x) ↔ t ≤ card (2*t) x := by
  have h := Bool.eq_iff_iff.mp (e.2.2 x)
  rw [reductTp_iff,quorum_step,e.1,and_iff_right (Nat.lt_succ_self _)] at h
  have a : (List.range (2*t)).filter (input (2*t) x) = (List.range (2*t)).filter x := by
    apply List.filter_congr
    intro i hi
    simp [input,List.mem_range.mp hi]
  unfold card at h
  rw [a] at h
  exact h

private theorem intersect {n : Nat} {r : GroundRule} {x y : AtomSet}
    (a : matchesRule n r x) (b : matchesRule n r y) : matchesRule n r (fun i => x i && y i) := by
  refine ⟨a.1,?_,?_⟩
  · intro i hi
    have p := a.2.1 i hi
    have q := b.2.1 i hi
    simp only [input,Bool.and_eq_true] at *
    exact ⟨p.1,p.2,q.2⟩
  · intro i hi
    have p := a.2.2 i hi
    unfold input at p ⊢
    rw [← Bool.and_assoc,p]
    rfl

theorem normal_dnf_lower_bound {t : Nat} (e : EquivalentDNF t Q) :
    Nat.choose (2*t) t ≤ Q.rules.length := by
  apply cover_bound _ _ _ (matchesRule (2*t))
  · intro x h
    exact (cover_iff e x).mpr (Nat.le_of_eq h.symm)
  · intro r hr x y hx hy rx ry i hi
    have le := (cover_iff e _).mp ⟨r,hr,intersect rx ry⟩
    have sub (u v : AtomSet) (hu : card (2*t) u = t)
        (h : t ≤ card (2*t) (fun j => u j && v j)) (a : u i = true) : v i = true := by
      cases hv : v i with
      | true => rfl
      | false =>
        have lt : card (2*t) (fun j => u j && v j) < card (2*t) u :=
          filter_len_lt _ _ _ (fun _ _ z => ((Bool.and_eq_true ..).mp z).1)
            ⟨i,List.mem_range.mpr hi,by simp [hv],a⟩
        omega
    exact Bool.eq_iff_iff.mpr ⟨sub x y hx le,sub y x hy (by simpa only [Bool.and_comm] using le)⟩

theorem exponential (t : Nat) : 2^t ≤ Nat.choose (2*t) t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have up (n k : Nat) : Nat.choose n k ≤ Nat.choose (n+1) k := by
      cases k with
      | zero => simp [Nat.choose,Dsig.ConcreteSecurity.choose]
      | succ k => exact Nat.le_add_left _ _
    have diag : Nat.choose (2*t) t ≤ Nat.choose (2*t+1) (t+1) := Nat.le_add_right _ _
    rw [Nat.pow_succ,Nat.mul_succ]
    change 2^t * 2 ≤ Nat.choose (2*t+1) t + Nat.choose (2*t+1) (t+1)
    have := up (2*t) t
    omega

theorem exponential_separation {t : Nat} (e : EquivalentDNF t Q) :
    (quorum t).rules.length = 1 ∧ literalCount (quorum t).rules = 2*t ∧
    2^t ≤ Nat.choose (2*t) t ∧ Nat.choose (2*t) t ≤ Q.rules.length ∧
    ∀ (s : Array WfsVal) (r : Array Nat), s.size = 2*t+1 → r.size = 2*t+1 →
      (checkAggSingleCounted (quorum t) s r).2 = 2*(2*t+1) + 1 + 2*t :=
  ⟨rfl,by simp [literalCount,quorum,unitBody],exponential t,normal_dnf_lower_bound e,quorum_visits t⟩

#assert_std_axioms quorum_wf quorum_step quorum_visits exists_equivalent normal_dnf_lower_bound exponential
  exponential_separation

end Quorum

/-! ## Tropical distances

A row contains (destination, cost) pairs. Any target admits the empty
path of cost zero. A missing distance means infinity. The order for
least fixed points is reverse numerical order, with infinity at bottom.
-/
namespace Tropical

structure Graph where
  n : Nat
  target : AtomSet
  edges : Nat → List (Nat × Nat)

def Graph.WF (G : Graph) := ∀ u, u < G.n → ∀ e ∈ G.edges u, e.1 < G.n

abbrev Dist := Nat → Option Nat

inductive Path (G : Graph) : Nat → Nat → Nat → Prop
  | stop {u} : G.target u = true → Path G u 0 0
  | step {u v w l c} : (v,w) ∈ G.edges u → Path G v l c → Path G u (l+1) (w+c)

variable {G : Graph} {d : Dist} {r : Nat → Nat}

def Below (x : Option Nat) (c : Nat) := ∃ b, x = some b ∧ b ≤ c

def Shortest (G : Graph) (d : Dist) :=
  ∀ u, u < G.n →
    (∀ l c, Path G u l c → Below (d u) c) ∧
    (∀ b, d u = some b → ∃ l, Path G u l b)

def Feasible (G : Graph) (d : Dist) :=
  ∀ u, u < G.n →
    (G.target u = true → d u = some 0) ∧
    ∀ e ∈ G.edges u, ∀ c, d e.1 = some c → Below (d u) (e.2 + c)

/-- Bellman equality as a lower bound and an attaining summand. -/
def Bellman (G : Graph) (d : Dist) :=
  Feasible G d ∧ ∀ u, u < G.n → ∀ b, d u = some b →
    G.target u = true ∨ ∃ e ∈ G.edges u, ∃ c, d e.1 = some c ∧ e.2 + c = b

def Progress (u v w b c : Nat) (r : Nat → Nat) :=
  w+c < b ∨ (w+c = b ∧ r v < r u)

structure Cert (G : Graph) (d : Dist) (r : Nat → Nat) : Prop where
  bounded : ∀ u, u < G.n → r u < G.n
  lower : Feasible G d
  support : ∀ u, u < G.n → ∀ b, d u = some b →
    G.target u = true ∨ ∃ e ∈ G.edges u, ∃ c, d e.1 = some c ∧ Progress u e.1 e.2 b c r

def InfoLE (G : Graph) (x y : Dist) :=
  ∀ u, u < G.n → ∀ b, x u = some b → Below (y u) b

def LeastBellman (G : Graph) (d : Dist) :=
  Bellman G d ∧ ∀ x, Bellman G x → InfoLE G d x

private theorem least_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ m, m < n ∧ P m
    · obtain ⟨m,hm,p⟩ := a
      exact ih m hm p
    · exact ⟨n,hn,fun m p => Nat.le_of_not_lt (fun lt => a ⟨m,lt,p⟩)⟩

theorem exists_shortest (G : Graph) : ∃ d, Shortest G d := by
  have one (u : Nat) : ∃ x : Option Nat,
      (∀ l c, Path G u l c → Below x c) ∧ (∀ b, x = some b → ∃ l, Path G u l b) := by
    by_cases a : ∃ b l, Path G u l b
    · obtain ⟨b,h,m⟩ := least_nat _ a
      refine ⟨some b,fun l c p => ⟨b,rfl,m c ⟨l,p⟩⟩,?_⟩
      rintro _ e
      cases e
      exact h
    · exact ⟨none,fun l c p => (a ⟨c,l,p⟩).elim,fun _ h => by cases h⟩
  exact ⟨fun u => Classical.choose (one u),fun u _ => Classical.choose_spec (one u)⟩

theorem Feasible.paths (h : Feasible G d) (wf : G.WF) {u l c : Nat} (p : Path G u l c)
    (hu : u < G.n) : Below (d u) c := by
  induction p with
  | stop a => exact ⟨0,(h _ hu).1 a,Nat.le_refl _⟩
  | @step u v w l c e p ih =>
    obtain ⟨b,db,le⟩ := ih (wf u hu _ e)
    obtain ⟨b',db',le'⟩ := (h u hu).2 _ e b db
    exact ⟨b',db',Nat.le_trans le' (Nat.add_le_add_left le w)⟩

private theorem tight {u b : Nat} (h : Feasible G d) (hu : u < G.n)
    (db : d u = some b) (e : Nat × Nat) (he : e ∈ G.edges u)
    {c : Nat} (dc : d e.1 = some c) (p : Progress u e.1 e.2 b c r) :
    e.2+c = b ∧ r e.1 < r u := by
  obtain ⟨z,dz,l⟩ := (h u hu).2 e he c dc
  have := Option.some.inj (dz.symm.trans db)
  exact p.resolve_left (by omega)

theorem Cert.shortest (h : Cert G d r) (wf : G.WF) : Shortest G d := by
  have attained (j : Nat) : ∀ u, u < G.n → r u = j → ∀ b, d u = some b → ∃ l, Path G u l b := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro u hu hj b db
      rcases h.support u hu b db with goal | ⟨⟨v,w⟩,he,c,dc,p⟩
      · have e := Option.some.inj (db.symm.trans ((h.lower u hu).1 goal))
        subst b
        exact ⟨0,.stop goal⟩
      · obtain ⟨eq,lt⟩ := tight h.lower hu db _ he dc p
        obtain ⟨l,path⟩ := ih (r v) (by change r v < r u at lt; omega) v (wf u hu _ he) rfl c dc
        subst b
        exact ⟨l+1,.step he path⟩
  exact fun u hu => ⟨fun _ _ p => h.lower.paths wf p hu,attained _ u hu rfl⟩

/-- The least path length attaining a distance is a secondary key.
Order compression gives a bounded rank without changing any strict comparison. -/
theorem Shortest.cert (h : Shortest G d) (wf : G.WF) : ∃ r, Cert G d r := by
  have one (u : Nat) : ∃ l, ∀ b, u < G.n → d u = some b →
      Path G u l b ∧ ∀ m, Path G u m b → l ≤ m := by
    by_cases hu : u < G.n
    · cases e : d u with
      | none => exact ⟨0,by simp⟩
      | some b =>
        obtain ⟨l,p,q⟩ := least_nat _ ((h u hu).2 b e)
        exact ⟨l,by intro _ _ a; cases a; exact ⟨p,q⟩⟩
    · exact ⟨0,fun _ b => (hu b).elim⟩
  let key := fun u => Classical.choose (one u)
  let rank := fun u => ((List.range G.n).filter fun v => decide (key v < key u)).length
  have ord (v u : Nat) (hv : v < G.n) (lt : key v < key u) : rank v < rank u := by
    apply filter_len_lt
    · intro i _ hi
      exact decide_eq_true (Nat.lt_trans (of_decide_eq_true hi) lt)
    · exact ⟨v,List.mem_range.mpr hv,by simp,decide_eq_true lt⟩
  refine ⟨rank,?_,?_,?_⟩
  · intro u hu
    have a := filter_len_lt (List.range G.n) (fun i => decide (key i < key u)) (fun _ => true)
      (fun _ _ _ => rfl) ⟨u,List.mem_range.mpr hu,by simp,rfl⟩
    rwa [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_range] at a
  · intro u hu
    constructor
    · intro a
      obtain ⟨b,db,le⟩ := (h u hu).1 _ _ (.stop a)
      exact db.trans (congrArg some (Nat.eq_zero_of_le_zero le))
    · rintro ⟨v,w⟩ e c dc
      obtain ⟨l,p⟩ := (h v (wf u hu _ e)).2 c dc
      exact (h u hu).1 _ _ (.step e p)
  · intro u hu b db
    have path : Path G u (key u) b := (Classical.choose_spec (one u) b hu db).1
    generalize hk : key u = j at path
    cases path with
    | stop a => exact .inl a
    | @step _ v w l c e p =>
      have hv : v < G.n := wf u hu _ e
      obtain ⟨z,dz,le⟩ := (h v hv).1 _ _ p
      obtain ⟨m,q⟩ := (h v hv).2 z dz
      obtain ⟨y,dy,hy⟩ := (h u hu).1 _ _ (.step e q)
      have eq := Option.some.inj (dy.symm.trans db)
      have ez : z = c := by omega
      subst z
      have a : key v ≤ l := (Classical.choose_spec (one v) c hv dz).2 _ p
      exact .inr ⟨(v,w),e,c,dz,.inr ⟨rfl,ord v u hv (by omega)⟩⟩

theorem Cert.bellman (h : Cert G d r) : Bellman G d := by
  refine ⟨h.lower,?_⟩
  intro u hu b db
  rcases h.support u hu b db with g | ⟨e,he,c,dc,p⟩
  · exact .inl g
  · exact .inr ⟨e,he,c,dc,(tight h.lower hu db e he dc p).1⟩

theorem Shortest.least (h : Shortest G d) (wf : G.WF) : LeastBellman G d := by
  obtain ⟨r,c⟩ := h.cert wf
  refine ⟨c.bellman,?_⟩
  intro x hx u hu b db
  obtain ⟨l,p⟩ := (h u hu).2 b db
  exact hx.1.paths wf p hu

theorem tropical_exact (wf : G.WF) (d : Dist) :
    ((∃ r, Cert G d r) ↔ Shortest G d) ∧ (Shortest G d ↔ LeastBellman G d) := by
  refine ⟨⟨fun ⟨_,c⟩ => c.shortest wf,fun h => h.cert wf⟩,fun h => h.least wf,?_⟩
  intro h u hu
  refine ⟨fun _ _ p => h.1.1.paths wf p hu,?_⟩
  intro b db
  obtain ⟨x,hx⟩ := exists_shortest G
  obtain ⟨c,dc,le⟩ := h.2 x (hx.least wf).1 u hu b db
  obtain ⟨l,p⟩ := (hx u hu).2 c dc
  obtain ⟨z,dz,le'⟩ := h.1.1.paths wf p hu
  have := Option.some.inj (dz.symm.trans db)
  exact ⟨l,by rwa [show b = c by omega]⟩

#assert_std_axioms exists_shortest Feasible.paths Cert.shortest Shortest.cert Cert.bellman
  Shortest.least tropical_exact

/-- In one pass each edge contributes a lower-bound check and a
possible witness. Infinity provides no finite support. -/
private def safe (d : Dist) (u : Nat) (e : Nat × Nat) : Bool :=
  match d e.1,d u with
  | none,_ => true
  | some _,none => false
  | some c,some b => decide (b ≤ e.2+c)

private def witness (d : Dist) (r : Nat → Nat) (u : Nat) (e : Nat × Nat) : Bool :=
  match d e.1,d u with
  | some c,some b => decide (e.2+c < b ∨ (e.2+c = b ∧ r e.1 < r u))
  | _,_ => false

private def edgesPass (d : Dist) (r : Nat → Nat) (u : Nat)
    (v : Bool × Bool × Nat) (e : Nat × Nat) : Bool × Bool × Nat :=
  (v.1 && safe d u e,v.2.1 || witness d r u e,v.2.2+1)

private theorem edges_spec (d : Dist) (r : Nat → Nat) (u : Nat) (xs : List (Nat × Nat))
    (v : Bool × Bool × Nat) :
    xs.foldl (edgesPass d r u) v =
      (v.1 && xs.all (safe d u),v.2.1 || xs.any (witness d r u),v.2.2+xs.length) := by
  induction xs generalizing v with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    simp [edgesPass,Bool.and_assoc,Bool.or_assoc,Nat.add_assoc,Nat.add_comm 1]

private def checkRow (G : Graph) (d : Dist) (r : Nat → Nat) (u : Nat) : Bool × Nat :=
  let s := (G.edges u).foldl (edgesPass d r u) (true,false,0)
  (decide (r u < G.n) && (!G.target u || decide (d u = some 0)) &&
    s.1 && (G.target u || (d u).isNone || s.2.1),1+s.2.2)

private def RowOK (G : Graph) (d : Dist) (r : Nat → Nat) (u : Nat) :=
  r u < G.n ∧
  (G.target u = true → d u = some 0) ∧
  (∀ e ∈ G.edges u, ∀ c, d e.1 = some c → Below (d u) (e.2+c)) ∧
  ∀ b, d u = some b → G.target u = true ∨
    ∃ e ∈ G.edges u, ∃ c, d e.1 = some c ∧ Progress u e.1 e.2 b c r

private theorem row_correct (G : Graph) (d : Dist) (r : Nat → Nat) (u : Nat) :
    (checkRow G d r u).1 = true ↔ RowOK G d r u := by
  have lo (e : Nat × Nat) : safe d u e = true ↔
      ∀ c, d e.1 = some c → Below (d u) (e.2+c) := by
    unfold safe
    cases d e.1 <;> cases d u <;> simp [Below]
  have hi (b : Nat) (hb : d u = some b) (e : Nat × Nat) :
      witness d r u e = true ↔ ∃ c, d e.1 = some c ∧ Progress u e.1 e.2 b c r := by
    unfold witness
    rw [hb]
    cases d e.1 <;> simp [Progress]
  have imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by cases x <;> simp
  simp only [checkRow,edges_spec,Bool.true_and,Bool.false_or,Bool.and_eq_true,imp,
    decide_eq_true_eq,List.all_eq_true,lo,RowOK,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases hb : d u with
  | none => simp
  | some b => simp [List.any_eq_true,hi b hb]

private def scanRows (G : Graph) (d : Dist) (r : Nat → Nat) (xs : List Nat) (v : Bool × Nat) :=
  xs.foldl (fun t u =>
    let q := checkRow G d r u
    (t.1 && q.1,t.2 + q.2)) v

def checkTropical (G : Graph) (d : Dist) (r : Nat → Nat) : Bool × Nat :=
  scanRows G d r (List.range G.n) (true,0)

def edgeCount (G : Graph) := ((List.range G.n).map fun u => (G.edges u).length).sum

private theorem scanRows_eq (G : Graph) (d : Dist) (r : Nat → Nat) (xs : List Nat) (v : Bool × Nat) :
    scanRows G d r xs v =
      (v.1 && xs.all (fun u => (checkRow G d r u).1),
        v.2 + xs.length + (xs.map fun u => (G.edges u).length).sum) := by
  unfold scanRows
  induction xs generalizing v with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldl_cons,ih]
    have c : (checkRow G d r u).2 = 1+(G.edges u).length := by simp [checkRow,edges_spec]
    simp only [c,List.all_cons,Bool.and_assoc,List.length_cons,List.map_cons,List.sum_cons,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

theorem checkTropical_spec (G : Graph) (d : Dist) (r : Nat → Nat) :
    ((checkTropical G d r).1 = true ↔ Cert G d r) ∧
      (checkTropical G d r).2 = G.n + edgeCount G := by
  simp only [checkTropical,scanRows_eq,Bool.true_and,List.all_eq_true,List.mem_range,
    row_correct,List.length_range,Nat.zero_add,edgeCount]
  refine ⟨⟨fun h => ⟨fun u b => (h u b).1,fun u b => ⟨(h u b).2.1,(h u b).2.2.1⟩,
    fun u b => (h u b).2.2.2⟩,?_⟩,trivial⟩
  exact fun h u b => ⟨h.bounded u b,(h.lower u b).1,(h.lower u b).2,h.support u b⟩

/-- Every finite non-target vertex in an accepted tropical certificate has an
outgoing edge satisfying `Progress`. -/
theorem checkTropical_progress (G : Graph) (d : Dist) (r : Nat → Nat) {u b : Nat}
    (hc : (checkTropical G d r).1 = true) (hu : u < G.n) (ht : G.target u = false)
    (hb : d u = some b) :
    ∃ e ∈ G.edges u, ∃ c, d e.1 = some c ∧ Progress u e.1 e.2 b c r := by
  rcases ((checkTropical_spec G d r).1.mp hc).support u hu b hb with g | h
  · rw [ht] at g
    exact Bool.noConfusion g
  · exact h

theorem quantitative_tie_breaking (wf : G.WF) (d : Dist) :
    ((∃ r, (checkTropical G d r).1 = true) ↔ Shortest G d ∧ LeastBellman G d) ∧
    ∀ r, (checkTropical G d r).2 = G.n + edgeCount G := by
  refine ⟨?_,fun r => (checkTropical_spec G d r).2⟩
  rw [exists_congr (fun r => (checkTropical_spec G d r).1),(tropical_exact wf d).1]
  exact ⟨fun h => ⟨h,h.least wf⟩,And.left⟩

/-- Vertex zero has a zero loop and a cost-five exit to target one.
Every candidate below five satisfies the unranked minimum equation. -/
def zeroCycle : Graph := ⟨2,fun i => decide (i = 1),fun i => if i = 0 then [(0,0),(1,5)] else []⟩
def guess (b : Nat) : Dist := fun i => some (if i = 0 then b else 0)

theorem cycle_wf : zeroCycle.WF := by
  intro u hu
  change u < 2 at hu
  rcases show u = 0 ∨ u = 1 by omega with rfl | rfl <;> simp [zeroCycle]

#tooth zero_cycle_spurious : ∀ b : Nat, b < 5 →
    Bellman zeroCycle (guess b) ∧ ¬ Shortest zeroCycle (guess b) ∧
    checkTropical zeroCycle (guess 5) (fun i => if i = 0 then 1 else 0) = (true,4) := by
  intro b hb
  refine ⟨⟨?_,?_⟩,?_,by decide⟩
  · intro u hu
    change u < 2 at hu
    rcases show u = 0 ∨ u = 1 by omega with rfl | rfl <;>
      simp [zeroCycle,guess,Below] <;> omega
  · intro u hu c hc
    change u < 2 at hu
    rcases show u = 0 ∨ u = 1 by omega with rfl | rfl
    · exact .inr ⟨(0,0),List.mem_cons_self,b,rfl,by simpa [guess] using hc⟩
    · exact .inl rfl
  · intro h
    obtain ⟨r,c⟩ := h.cert cycle_wf
    have a := c.support 0 (by decide) b rfl
    simp [zeroCycle,guess,Progress] at a
    omega

/-- An isolated zero cycle has infinite distance. Assigning it zero
satisfies Bellman equality but supplies no decreasing edge. -/
#tooth no_exit :
    let g : Graph := ⟨1,empty,fun _ => [(0,0)]⟩
    Bellman g (fun _ => some 0) ∧
    checkTropical g (fun _ => some 0) (fun _ => 0) = (false,2) ∧
    checkTropical g (fun _ => none) (fun _ => 0) = (true,2) := by
  refine ⟨⟨?_,?_⟩,by decide,by decide⟩
  · intro u _
    simp [empty,Below]
  · intro u _ b hb
    exact .inr ⟨(0,0),List.mem_cons_self,0,rfl,Option.some.inj hb⟩

#assert_std_axioms checkTropical_spec checkTropical_progress quantitative_tie_breaking cycle_wf zero_cycle_spurious no_exit
end Tropical

/-! ## Separating examples

The parameter below changes exactly the indicated test in a direct
formulation of the certificate. The unmodified formulation is proved
equal to the executable scan on every input.
-/
namespace Boundaries

inductive Variation where
  | original | omitClosure | omitTrue | omitFalse | omitUndefined
  | tieTrue | tieUndefined | strictPositiveBlock | tieBothNegative
  | strictUndefinedNegative | allowEqualityAtBlock | omitRankBound
  deriving DecidableEq

private def atMost (s : AtomSet) (k : Nat → Nat) (i : Nat) : AtomSet :=
  fun j => s j && decide (k j ≤ k i)

private def validRule (v : Variation) (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (r : AggRule) : Bool :=
  let a := r.head
  let p := if v = .strictPositiveBlock then negated (earlier f k a) else unblocked f k a
  let q := if v = .tieBothNegative then negated (atMost t k a) else negated (earlier t k a)
  let b := score r p q
  decide (a < n) && r.pos.all (fun x => decide (x.1 < n)) &&
    r.neg.all (fun x => decide (x.1 < n)) &&
    (decide (v = .omitClosure) || (decide (score r t f < r.threshold) || t a)) &&
    (decide (v = .omitFalse) || (!f a ||
      if v = .allowEqualityAtBlock then decide (b ≤ r.threshold) else decide (b < r.threshold)))

private def supportPos (v : Variation) (t f : AtomSet) (k : Nat → Nat) (i : Nat) : AtomSet :=
  if t i then (if v = .tieTrue then atMost t k i else earlier t k i)
  else if v = .tieUndefined then atMost (negated f) k i else earlier (negated f) k i

private def supportNeg (v : Variation) (t f : AtomSet) (k : Nat → Nat) (i : Nat) : AtomSet :=
  if t i then (if v = .tieBothNegative then atMost f k i else earlier f k i)
  else if v = .strictUndefinedNegative then earlier (negated t) k i else negated t

def test (v : Variation) (P : AggProgram) (s : Array WfsVal) (rank : Array Nat) : Bool :=
  let t := trueSet s
  let f := falseSet s
  let k := fun i => rank.getD i 0
  if s.size = P.numAtoms ∧ rank.size = P.numAtoms then
    P.rules.all (validRule v P.numAtoms t f k) &&
    (List.range P.numAtoms).all fun i =>
      (decide (v = .omitRankBound) || decide (k i < P.numAtoms)) &&
      ((decide (v = .omitTrue) && t i) || (decide (v = .omitUndefined) && !t i) ||
        f i || P.rules.any fun r => decide (r.head = i ∧
          r.threshold ≤ score r (supportPos v t f k i) (supportNeg v t f k i)))
  else false

theorem original_eq (P : AggProgram) (s : Array WfsVal) (rank : Array Nat) :
    test .original P s rank = checkAggSingle P s rank := by
  apply Bool.eq_iff_iff.mpr
  unfold test checkAggSingle checkAggSingleCounted
  dsimp only
  split
  · rw [scan_iff]
    simp [validRule,good,List.all_eq_true,List.any_eq_true,Fires,supportPos,supportNeg,
      posTests,negTests]
  · rfl

private def positiveLoop : AggProgram := ⟨1,[⟨0,[(0,7)],[],7⟩]⟩
private def negativeLoop : AggProgram := ⟨1,[⟨0,[],[(0,2)],2⟩]⟩
private def negPair : AggProgram := ⟨2,[⟨0,[],[(1,4)],4⟩,⟨1,[],[(0,9)],9⟩]⟩
private def depends : AggProgram := ⟨2,[⟨0,[(1,1)],[],1⟩,⟨1,[],[(1,1)],1⟩]⟩

#tooth closure_required :
    let p : AggProgram := ⟨1,[⟨0,[],[],0⟩]⟩
    test .omitClosure p #[.undefVal] #[0] = true ∧
    checkAggSingle p #[.undefVal] #[0] = false ∧ aggWfsT p 0 = true := by decide

#tooth true_support_required :
    let p : AggProgram := ⟨1,[]⟩
    test .omitTrue p #[.trueVal] #[0] = true ∧
    checkAggSingle p #[.trueVal] #[0] = false ∧ aggWfsF p 0 = true := by decide

#tooth true_descent_strict :
    test .tieTrue positiveLoop #[.trueVal] #[0] = true ∧
    checkAggSingle positiveLoop #[.trueVal] #[0] = false ∧ aggWfsF positiveLoop 0 = true := by decide

#tooth false_blocking_strict_threshold :
    test .omitFalse depends #[.falseVal,.undefVal] #[0,0] = true ∧
    test .allowEqualityAtBlock depends #[.falseVal,.undefVal] #[0,0] = true ∧
    checkAggSingle depends #[.falseVal,.undefVal] #[0,0] = false ∧ aggWfsF depends 0 = false := by decide

#tooth positive_block_needs_ties :
    test .strictPositiveBlock positiveLoop #[.falseVal] #[0] = false ∧
    checkAggSingle positiveLoop #[.falseVal] #[0] = true := by decide

#tooth undefined_descent_strict :
    test .omitUndefined positiveLoop #[.undefVal] #[0] = true ∧
    test .tieUndefined positiveLoop #[.undefVal] #[0] = true ∧
    checkAggSingle positiveLoop #[.undefVal] #[0] = false := by decide

#tooth undefined_negative_is_unranked :
    test .strictUndefinedNegative negativeLoop #[.undefVal] #[0] = false ∧
    checkAggSingle negativeLoop #[.undefVal] #[0] = true := by decide

/-- The two negative directions cannot *both* allow ties. -/
#tooth negative_cycle_ties :
    test .tieBothNegative negPair #[.trueVal,.falseVal] #[0,0] = true ∧
    checkAggSingle negPair #[.trueVal,.falseVal] #[0,0] = false ∧
    checkAggSingle negPair #[.undefVal,.undefVal] #[0,0] = true := by decide

/-- The bound controls the representation. Shifting all ranks does not
change derivability but can break the bounded-certificate contract. -/
#tooth rank_range :
    test .omitRankBound negativeLoop #[.undefVal] #[1] = true ∧
    checkAggSingle negativeLoop #[.undefVal] #[1] = false := by decide

/-- A signed coefficient in the increasing argument destroys monotonicity. -/
#tooth unsplit_negative :
    let g := fun s : AtomSet => (0 : Int) ≤ 0 - (weight s [(0,1)] : Int)
    SubSet empty (atoms 1) ∧ g empty ∧ ¬ g (atoms 1) :=
  ⟨fun _ h => Bool.noConfusion h,by decide,by decide⟩

#tooth shift_required :
    let neg := [(0,2)]
    (1 : Int) > 0 - (weight empty neg : Int) ∧
    1 ≤ weight (negated empty) neg ∧ weight (negated empty) neg < 1 + mass neg := by decide

private def huge : Flat :=
  ⟨2,#[⟨1,0,0⟩,⟨0,2^64,2⟩],#[0,0,2],#[(1,2^64-1),(1,1)]⟩

#tooth carry_changes_answer :
    checkAggSingleFlatCounted huge #[.falseVal,.trueVal] #[0,0] = (false,8) ∧
    checkAggSingleFlatCounted huge #[.trueVal,.trueVal] #[1,0] = (true,8) ∧
    checkAggSingleCounted huge.decode #[.falseVal,.trueVal] #[0,0] = (false,8) := by decide

#tooth malformed_offsets :
    checkAggSingleFlat {huge with offsets := #[0,3,2]} #[.trueVal,.trueVal] #[1,0] = false ∧
    checkAggSingleFlat {huge with offsets := #[0,0,1]} #[.trueVal,.trueVal] #[1,0] = false ∧
    checkAggSingleFlat {huge with offsets := #[0,0]} #[.trueVal,.trueVal] #[1,0] = false := by decide

#assert_std_axioms original_eq closure_required true_support_required true_descent_strict
  false_blocking_strict_threshold positive_block_needs_ties undefined_descent_strict
  undefined_negative_is_unranked negative_cycle_ties rank_range unsplit_negative shift_required
  carry_changes_answer malformed_offsets

end Boundaries
end Dsig.Logic.AggregateSingleRank
