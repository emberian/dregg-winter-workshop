import JointObservation
import CommonPlan

/-!
Quantitative disclosure over continuing market decisions.

A population is a list of possible hidden states with multiplicities. It
can contain private policy profiles, tapes for the entire interaction,
pending receipts and an observable ledger. Fix the observer's own coins.
The step function is deterministic given this state. It must include all
visible effects in its reply, including aborts, addresses and timing if
observable. Requests may include pooling another party's observations
or exercising a previously offline claim. Represent unavailable actions
by a reply, never by silently omitting a possible world.

The observer tries to classify a run as left or right. Scores are counts
of correct classifications across the two populations. Divide by their
combined nonzero length for success under the encoded priors. No assumption
of independence between queries or between parties is needed.

This is semantics of the supplied interface. Authenticated persistent
state, enforcement of the allowed requests and cryptographic simulation of
the observations are independent requirements.
-/
namespace Coordination.JointPrivacy

set_option autoImplicit false
variable {S Q R : Type}

inductive Test (Q R : Type) where
  | guess (left : Bool)
  | ask (q : Q) (next : R → Test Q R)

/-- Only the named coalition's requests, to a bounded depth. -/
inductive Can (qs : List Q) : Nat → Test Q R → Prop where
  | guess {n b} : Can qs n (.guess b)
  | ask {n q next} : q ∈ qs → (∀ r, Can qs n (next r)) → Can qs (n+1) (.ask q next)

variable (step : S → Q → R × S)

def eval : Test Q R → S → Bool
  | .guess b, _ => b
  | .ask q next, s => eval (next (step s q).1) (step s q).2

def client : Test Q R → JointObservation.Client Q R
  | .guess _ => .stop
  | .ask q next => .ask q (fun r => client (next r))

def classify : Test Q R → List R → Bool
  | .guess b, _ => b
  | .ask _ _, [] => false
  | .ask _ next, r::rs => classify (next r) rs

/-- The optimizer has no privileged view of the state at run time. -/
theorem transcript (t : Test Q R) (s : S) :
    eval step t s = classify t (JointObservation.run step (client t) s) := by
  induction t generalizing s with
  | guess => rfl
  | ask q next ih => exact ih _ _

def score (t : Test Q R) (x y : List S) : Nat :=
  x.countP (eval step t) + y.countP (fun s => !eval step t s)

theorem score_le (t : Test Q R) (x y : List S) :
    score step t x y ≤ x.length + y.length :=
  Nat.add_le_add List.countP_le_length List.countP_le_length

private theorem constant (x : List S) (b : Bool) :
    (x.countP fun _ => b) = if b then x.length else 0 := by
  induction x with
  | nil => simp
  | cons a x ih => cases b <;> simp [ih]

@[simp] theorem score_guess (b : Bool) (x y : List S) :
    score step (.guess b) x y = if b then x.length else y.length := by
  change (x.countP fun _ => b) + (y.countP fun _ => !b) = _
  rw [constant,constant]
  cases b <;> simp

variable [DecidableEq R]

/-- The residual population after a visible reply. Keep multiplicities,
including asymmetries in the posterior odds. -/
def after (q : Q) (r : R) (x : List S) : List S :=
  (x.filter fun s => decide ((step s q).1 = r)).map fun s => (step s q).2

structure Alphabet (R : Type) where
  replies : List R
  distinct : replies.Nodup
  all : ∀ r, r ∈ replies

def total (rs : List R) (f : R → Nat) := (rs.map f).sum

omit [DecidableEq R] in
private theorem total_add (rs : List R) (f g : R → Nat) :
    total rs (fun r => f r + g r) = total rs f + total rs g := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

omit [DecidableEq R] in
private theorem total_le (rs : List R) {f g : R → Nat} (h : ∀ r, f r ≤ g r) :
    total rs f ≤ total rs g := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons a rs ih => exact Nat.add_le_add (h a) ih

private theorem single (a : R) (rs : List R) (v : R → Nat) (nd : rs.Nodup) :
    total rs (fun r => if a = r then v r else 0) =
      if a ∈ rs then v a else 0 := by
  induction rs with
  | nil => simp [total]
  | cons b rs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rw [show total (b::rs) (fun r => if a = r then v r else 0) =
        (if a = b then v b else 0) + total rs (fun r => if a = r then v r else 0)
        from rfl, ih rest]
    by_cases e : a = b
    · subst b; simp [absent]
    · simp [e]

variable (alphabet : Alphabet R)
include alphabet in
private theorem partition (x : List S) (q : Q) (f : R → S → Bool) :
    (x.countP fun s => f (step s q).1 (step s q).2) =
      total alphabet.replies (fun r => (after step q r x).countP (f r)) := by
  induction x with
  | nil =>
    simp [after, total]
    induction alphabet.replies with
    | nil => rfl
    | cons _ _ ih => simp [← ih]
  | cons s x ih =>
    have part : (fun r => (after step q r (s::x)).countP (f r)) =
        (fun r => (after step q r x).countP (f r) +
          if (step s q).1 = r then (if f r (step s q).2 then 1 else 0) else 0) := by
      funext r
      by_cases h : (step s q).1 = r <;> simp [after, h, List.countP_cons]
    rw [part, total_add, single _ _ _ alphabet.distinct, List.countP_cons, ih]
    simp [alphabet.all]

theorem split (q : Q) (next : R → Test Q R) (x y : List S) :
    score step (.ask q next) x y = total alphabet.replies (fun r =>
      score step (next r) (after step q r x) (after step q r y)) := by
  unfold score
  rw [total_add, ← partition step alphabet x q (fun r => eval step (next r)),
      ← partition step alphabet y q (fun r s => !eval step (next r) s)]
  rfl

section Search

variable {A : Type}

private def pick (v : A → Nat) (a : A) : List A → A
  | [] => a
  | b :: bs =>
    let t := pick v a bs
    if v b > v t then b else t

private theorem pick_spec (v : A → Nat) (a : A) (as : List A) :
    pick v a as ∈ a::as ∧ ∀ b ∈ a::as, v b ≤ v (pick v a as) := by
  induction as with
  | nil => simp [pick]
  | cons b bs ih =>
    rw [pick]
    by_cases cmp : v b > v (pick v a bs)
    · simp only [cmp, ↓reduceIte]
      refine ⟨by simp, fun z hz => ?_⟩
      by_cases e : z = b
      · exact Nat.le_of_eq (congrArg v e)
      have hz' : z ∈ a :: bs := by simpa [e] using hz
      exact Nat.le_trans (ih.2 _ hz') (Nat.le_of_lt cmp)
    · simp only [cmp, ↓reduceIte]
      constructor
      · simp only [List.mem_cons] at *
        exact ih.1.imp_right (Or.inr)
      · intro z hz
        by_cases e : z = b
        · subst z; omega
        exact ih.2 _ (by simpa [e] using hz)

variable (qs : List Q)

def stop (x y : List S) : Test Q R := .guess (decide (y.length ≤ x.length))

/-- Produce an adaptive observer. This is exponential in the number of
requests in the worst case. A finite command menu and posterior filtering
suffice. No enumeration of the reply type is needed at run time. -/
def best : Nat → List S → List S → Test Q R
  | 0, x, y => stop x y
  | n+1, x, y => pick (fun t => score step t x y) (stop x y)
      (qs.map fun q => .ask q (fun r => best n (after step q r x) (after step q r y)))

theorem best_can (n : Nat) (x y : List S) : Can qs n (best step qs n x y) := by
  induction n generalizing x y with
  | zero => exact .guess
  | succ n ih =>
    rw [best]
    apply (fun t ht => show Can qs (n+1) t from ?_) _ (pick_spec _ _ _).1
    rcases List.mem_cons.mp ht with h | h
    · rw [h]; exact .guess
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
      exact .ask mem (fun _ => ih _ _)

def value (n : Nat) (x y : List S) : Nat := score step (best step qs n x y) x y

/-- A compositional upper bound. Stopping must be affordable and the
total potential after revealing a reply can never exceed today's budget.
The children are *unnormalized* populations. -/
structure Bound (budget : Nat → List S → List S → Nat) : Prop where
  stop : ∀ n x y, max x.length y.length ≤ budget n x y
  ask : ∀ n x y q, q ∈ qs → total alphabet.replies (fun r =>
    budget n (after step q r x) (after step q r y)) ≤ budget (n+1) x y

theorem Bound.sound {budget : Nat → List S → List S → Nat}
    (b : Bound step alphabet qs budget) {n : Nat} {t : Test Q R} (h : Can qs n t)
    (x y : List S) : score step t x y ≤ budget n x y := by
  induction h generalizing x y with
  | guess =>
    apply Nat.le_trans _ (b.stop _ _ _)
    rw [score_guess]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  | ask mem _ ih =>
    rw [split step alphabet]
    exact Nat.le_trans (total_le _ (fun r => ih r _ _)) (b.ask _ _ _ _ mem)

theorem value_bound : Bound step alphabet qs (value step qs) := by
  constructor
  · intro n x y
    have e : score step (stop x y) x y = max x.length y.length := by
      rw [stop, score_guess]
      split <;> simp_all <;> omega
    rw [← e]
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      rw [value,best]
      exact (pick_spec (fun t => score step t x y) _ _).2 _ List.mem_cons_self
  · intro n x y q mem
    unfold value
    rw [← split step alphabet q (fun r => best step qs n (after step q r x) (after step q r y)) x y]
    rw [best]
    exact (pick_spec (fun t => score step t x y) _ _).2 _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,mem,rfl⟩))

include alphabet in
theorem optimal {n : Nat} {t : Test Q R} (h : Can qs n t) (x y : List S) :
    score step t x y ≤ value step qs n x y :=
  Bound.sound step alphabet qs (value_bound step alphabet qs) h x y

/-- A single potential suffices for the entire interaction. Its bound can
be tight simultaneously at all budgets and all posteriors. -/
theorem certificate_iff (n : Nat) (x y : List S) (cap : Nat) :
    (∀ t : Test Q R, Can qs n t → score step t x y ≤ cap) ↔
    ∃ budget, Bound step alphabet qs budget ∧ budget n x y ≤ cap := by
  constructor
  · intro h
    exact ⟨value step qs, value_bound step alphabet qs, h _ (best_can step qs n x y)⟩
  · rintro ⟨budget,b,le⟩ t h
    exact Nat.le_trans (Bound.sound step alphabet qs b h x y) le

end Search

section Composition

variable {A B C : Type} (other : A → B → C × A)

/-- Product of two capabilities. The same observer may interleave
requests arbitrarily and choose the next component after seeing the
entire history of replies. The components have no hidden shared writer. -/
def parallel (p : S × A) : Q ⊕ B → (R ⊕ C) × (S × A)
  | .inl q => (.inl (step p.1 q).1, (step p.1 q).2, p.2)
  | .inr b => (.inr (other p.2 b).1, p.1, (other p.2 b).2)

private def left : Test (Q ⊕ B) (R ⊕ C) → A → Test Q R
  | .guess b, _ => .guess b
  | .ask (.inl q) k, z => .ask q (fun r => left (k (.inl r)) z)
  | .ask (.inr b) k, z => left (k (.inr (other z b).1)) (other z b).2

private def right : Test (Q ⊕ B) (R ⊕ C) → S → Test B C
  | .guess b, _ => .guess b
  | .ask (.inl q) k, x => right (k (.inl (step x q).1)) (step x q).2
  | .ask (.inr b) k, x => .ask b (fun c => right (k (.inr c)) x)

omit [DecidableEq R] in
private theorem eval_left (t : Test (Q ⊕ B) (R ⊕ C)) (x : S) (z : A) :
    eval (parallel step other) t (x,z) = eval step (left other t z) x := by
  induction t generalizing x z with
  | guess => rfl
  | ask q k ih => cases q <;> exact ih _ _ _

omit [DecidableEq R] in
private theorem eval_right (t : Test (Q ⊕ B) (R ⊕ C)) (x : S) (z : A) :
    eval (parallel step other) t (x,z) = eval other (right step t x) z := by
  induction t generalizing x z with
  | guess => rfl
  | ask q k ih => cases q <;> exact ih _ _ _

def cross (x : List S) (z : List A) := x.flatMap fun s => z.map (Prod.mk s)

private theorem rows (x : List S) (z : List A) (p : S × A → Bool) :
    (cross x z).countP p = total x (fun s => z.countP (fun a => p (s,a))) := by
  simp [cross,total,List.countP_flatMap,Function.comp_def,List.countP_map]

private theorem cols (x : List S) (z : List A) (p : S × A → Bool) :
    (cross x z).countP p = total z (fun a => x.countP (fun s => p (s,a))) := by
  induction x with
  | nil =>
    simp [cross,total]
    induction z with
    | nil => rfl
    | cons _ _ ih => simp [← ih]
  | cons s x ih =>
    rw [show cross (s::x) z = z.map (Prod.mk s) ++ cross x z from rfl,
      List.countP_append,ih,List.countP_map,Nat.add_comm]
    simp only [List.countP_cons,total_add]
    congr 1
    clear ih
    induction z with
    | nil => rfl
    | cons a z ih =>
      simp only [List.countP_cons,total,List.map_cons,List.sum_cons,Function.comp_apply] at *
      omega

private theorem total_charge (xs : List A) {f g : A → Nat} (d : Nat)
    (h : ∀ a, f a ≤ g a + d) :
    total xs f ≤ total xs g + xs.length * d := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have one := h a
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

/-- One-sided excess for every observer. On equal-mass populations this
bounds optimal success by (N + d) / (2N). An arbitrary guess can be
complemented, so either sign of an advantage can be used. -/
def Excess (x y : List S) (d : Nat) : Prop :=
  ∀ t : Test Q R, x.countP (eval step t) ≤ y.countP (eval step t) + d

omit [DecidableEq R] in
theorem excess_iff (x y : List S) (d : Nat) :
    Excess step x y d ↔ ∀ t, score step t x y ≤ y.length + d := by
  have count (t : Test Q R) :
      y.countP (eval step t) + y.countP (fun s => !eval step t s) = y.length := by
    induction y with
    | nil => rfl
    | cons a ys ih =>
      cases h : eval step t a <;>
        simp only [List.countP_cons,h,List.length_cons] <;> simp <;> omega
  unfold Excess score
  exact forall_congr' (fun t => by have := count t; omega)

omit [DecidableEq R] in
/-- With independent tapes conditional on the world, normalized excess
adds. Exact privacy (zero excess) is preserved. The two worlds can
induce different policies in *both* components. -/
theorem compose {x y : List S} {z w : List A} {d e : Nat}
    (h : Excess step x y d) (g : Excess other z w e) :
    Excess (parallel step other) (cross x z) (cross y w) (z.length * d + y.length * e) := by
  intro t
  let p := eval (parallel step other) t
  have h₁ : (cross x z).countP p ≤ (cross y z).countP p + z.length * d := by
    rw [cols,cols]
    apply total_charge
    intro a
    simpa only [p,eval_left] using h (left other t a)
  have h₂ : (cross y z).countP p ≤ (cross y w).countP p + y.length * e := by
    rw [rows,rows]
    apply total_charge
    intro s
    simpa only [p,eval_right] using g (right step t s)
  change (cross x z).countP p ≤ (cross y w).countP p + _
  omega

end Composition

namespace Deferred

/-!
A delayed status opening for the actual shared-permission example in
CommonPlan. Every successful clearing makes B's participation equal to
the private policy bit. A public receipt for the first A action is the
same on both sides and is omitted. The invoice observer sees a uniform
index and a uniform mark. Independently, an operator can request one
masked status at an index of its choice. A wrong-index request returns
the masked zero and consumes the same authorization. The issuer of a
private recovery receipt can separately give its intended holder the
right index and the pad for the status.

This section compares reusing the invoice mark as that pad with giving
the holder an independent pad. Neither realization is the S03 wire.
All requests, including index selection, are modeled as observations of
an already chosen plan. If a holder has to post a transaction in order
to open a receipt, the transaction and its side effects need their own
model.
-/

open CommonPlan.Shared
variable {I : Type} [DecidableEq I]

/-- An arbitrary valid plan, possibly depending on all coins. -/
abbrev Resolve (I : Type) := ∀ s : Bool, I → Bool → Bool →
  {x : PrefixNet.Plan Bool // succeeds s x}

def defaultResolve : Resolve I := fun s _ _ _ => ⟨settle s, covered s⟩

abbrev Request (I : Type) := Option I
abbrev Reply (I : Type) := Option (I × Bool)
abbrev Observer (I : Type) := Test (Request I) (Reply I)

structure Account (I : Type) where
  invoice : I × Bool
  available : Option (I → Bool)

def respond (a : Account I) : Request I → Reply I × Account I
  | none => (some a.invoice, a)
  | some j => (a.available.map (fun f => (j,f j)), ⟨a.invoice,none⟩)

variable (resolve : Resolve I)

def prepare (s : Bool) (i : I) (mark pad : Bool) : Account I :=
  let x := (resolve s i mark pad).val
  ⟨(i,mark), some (fun j => pad ^^ (decide (j = i) && decide (1 ≤ x true)))⟩

theorem prepared (s : Bool) (i : I) (b d : Bool) :
    prepare resolve s i b d =
    ⟨(i,b),some (fun j => d ^^ (decide (j = i) && s))⟩ := by
  have e : decide (1 ≤ (resolve s i b d).val true) = s := by
    exact Bool.eq_iff_iff.mpr (by simp [reveals s _ (resolve s i b d).property])
  simp [prepare,e]

/-- A holder with the authorized pad can still perform the intended
opening when it owns the unconsumed status request. -/
theorem recover (s : Bool) (i : I) (b d : Bool) :
    ((respond (prepare resolve s i b d) (some i)).1.map (fun p => p.2 ^^ d)) =
      some s := by
  cases d <;> cases s <;> simp [prepared,respond]

/-- Equal numbers of simulated accounts in the two worlds. -/
def reused (s : Bool) (i : I) :=
  [prepare resolve s i false false, prepare resolve s i true true]

def independent (s : Bool) (i : I) :=
  [prepare resolve s i false false, prepare resolve s i false true,
   prepare resolve s i true false, prepare resolve s i true true]

def points (t : Observer I) (s : Bool) (i : I) (b d : Bool) :=
  eval respond t (prepare resolve s i b d)

omit [DecidableEq I] in
private theorem dead (qs : List (Request I)) (h : none ∉ qs)
    {n : Nat} {t : Observer I} (can : Can qs n t) (a b : I × Bool) :
    eval respond t ⟨a,none⟩ = eval respond t ⟨b,none⟩ := by
  induction can with
  | guess => rfl
  | @ask _ q _ mem _ ih =>
    cases q with
    | none => exact False.elim (h mem)
    | some j => exact ih none

private theorem visible_invoice {n : Nat} {t : Observer I} (ok : Can [none] n t)
    (i : I) (b : Bool) :
    points resolve t true i b b = points resolve t false i b b := by
  induction ok with
  | guess => rfl
  | @ask _ q _ mem _ ih =>
    have empty : q = none := by simpa using mem
    subst q
    exact ih (some (i,b))

private theorem visible_status (qs : List (Request I)) (h : none ∉ qs)
    {n : Nat} {t : Observer I} (can : Can qs n t) (i : I) :
    ((reused resolve true i).map (eval respond t)).Perm
      ((reused resolve false i).map (eval respond t)) := by
  cases can with
  | guess => exact .refl _
  | @ask _ q next mem ok =>
    cases q with
    | none => exact False.elim (h mem)
    | some j =>
      by_cases e : j = i
      · subst j
        have a := dead qs h (ok (some (i,true))) (i,false) (i,true)
        have b := dead qs h (ok (some (i,false))) (i,false) (i,true)
        simp only [reused, prepared, List.map_cons,List.map_nil,eval,respond]
        simp [a,b]
        exact List.Perm.swap _ _ _
      · simp [reused,prepared,eval,respond,e]

private theorem independent_pair (t : Observer I) (i : I) (b : Bool) :
    ([prepare resolve true i b false,prepare resolve true i b true].map (eval respond t)).Perm
      ([prepare resolve false i b false,prepare resolve false i b true].map (eval respond t)) := by
  induction t with
  | guess => exact .refl _
  | ask q next ih =>
    cases q with
    | none => exact ih (some (i,b))
    | some j =>
      by_cases e : j = i
      · subst j
        simp [prepared,eval,respond]
        exact List.Perm.swap _ _ _
      · simp [prepared,eval,respond,e]

omit [DecidableEq I] in
private theorem balanced (t : Observer I) (x y : List (Account I))
    (eq : (x.map (eval respond t)).Perm (y.map (eval respond t))) :
    score respond t x y = y.length := by
  have c := eq.countP_eq id
  simp [List.countP_map] at c
  rw [score, c]
  clear c eq
  induction y with
  | nil => rfl
  | cons a ys ih =>
    cases h : eval respond t a <;>
      simp only [List.countP_cons, h, List.length_cons] <;> simp <;> omega

omit [DecidableEq I] in
private theorem add_score (t : Observer I) (x y u v : List (Account I)) :
    score respond t (x ++ u) (y ++ v) = score respond t x y + score respond t u v := by
  simp only [score,List.countP_append]
  omega

/-- Either observer in isolation learns nothing, even with repeated
calls. A constant guess already has this score. -/
theorem isolated (is : List I) (qs : List (Request I))
    {n : Nat} {t : Observer I} (can : Can qs n t)
    (alone : qs = [none] ∨ none ∉ qs) :
    score respond t (is.flatMap (reused resolve true)) (is.flatMap (reused resolve false)) =
    2 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have h : ((reused resolve true i).map (eval respond t)).Perm
        ((reused resolve false i).map (eval respond t)) := by
      rcases alone with rfl | h
      · have a := visible_invoice resolve can i false
        have b := visible_invoice resolve can i true
        unfold points at a b
        simp [reused,a,b]
      · exact visible_status resolve qs h can i
    rw [List.flatMap_cons,List.flatMap_cons,add_score,balanced _ _ _ h,ih]
    simp [reused,Nat.mul_add,Nat.add_comm]

/-- Independent marks protect the coalition even with adaptive pooling
and arbitrarily many retries on the same single-use authorization. -/
theorem pooled (is : List I) (t : Observer I) :
    score respond t (is.flatMap (independent resolve true)) (is.flatMap (independent resolve false)) =
    4 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have h : ((independent resolve true i).map (eval respond t)).Perm
        ((independent resolve false i).map (eval respond t)) :=
      (independent_pair resolve t i false).append (independent_pair resolve t i true)
    rw [List.flatMap_cons,List.flatMap_cons,add_score,balanced _ _ _ h,ih]
    simp [independent,Nat.mul_add,Nat.add_comm]

/-- The observer commits to a query sequence but has an arbitrary
classifier for the entire transcript, including all delayed openings. -/
def fixed : List (Request I) → (List (Reply I) → Bool) → Observer I
  | [], d => .guess (d [])
  | q::qs, d => .ask q (fun r => fixed qs (fun rs => d (r::rs)))

omit [DecidableEq I] in
theorem fixed_eval (qs : List (Request I)) (d : List (Reply I) → Bool) (a : Account I) :
    eval respond (fixed qs d) a =
      d (JointObservation.run respond (JointObservation.fixed qs) a) := by
  induction qs generalizing a d with
  | nil => rfl
  | cons q qs ih => exact ih _ _

def first : List (Request I) → Option I
  | [] => none
  | none::qs => first qs
  | some j::_ => some j

private theorem off_index (qs : List (Request I)) (i : I) (b : Bool)
    (miss : first qs ≠ some i) (d : List (Reply I) → Bool) :
    points resolve (fixed qs d) true i b b =
      points resolve (fixed qs d) false i b b := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih miss (fun rs => d (some (i,b)::rs))
    | some j =>
      have ne : j ≠ i := by simpa [first] using miss
      simp [points,fixed,prepared,eval,respond,ne]

private theorem missed_pair (qs : List (Request I)) (i : I)
    (miss : first qs ≠ some i) (d : List (Reply I) → Bool) :
    score respond (fixed qs d) (reused resolve true i) (reused resolve false i) = 2 := by
  apply balanced (fixed qs d) (reused resolve true i) (reused resolve false i)
  have a := off_index resolve qs i false miss d
  have b := off_index resolve qs i true miss d
  unfold points at a b
  simp [reused,a,b]

private def gain (i : I) (j : Option I) : Nat := if j = some i then 2 else 0

private theorem gain_sum (is : List I) (distinct : is.Nodup) (j : Option I) :
    total is (fun i => gain i j) = if ∃ i ∈ is, j = some i then 2 else 0 := by
  cases j with
  | none =>
    simp [gain,total]
    clear distinct
    induction is with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | some j =>
    simpa [gain] using (single j is (fun _ => 2) distinct)

private theorem fixed_le (is : List I) (qs : List (Request I)) (d : List (Reply I) → Bool) :
    score respond (fixed qs d) (is.flatMap (reused resolve true)) (is.flatMap (reused resolve false)) ≤
      2 * is.length + total is (fun i => gain i (first qs)) := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,add_score]
    have h : score respond (fixed qs d) (reused resolve true i) (reused resolve false i)
        ≤ 2 + gain i (first qs) := by
      by_cases e : first qs = some i
      · simpa [reused,gain,e] using
          (score_le respond (fixed qs d) (reused resolve true i) (reused resolve false i))
      · rw [missed_pair resolve qs i e d]; omega
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

/-- The best fixed sequence has success at most 1/2 + 1/(2n) with
n distinct possible invoice indices. The bound holds for every length. -/
theorem precommitted (is : List I) (distinct : is.Nodup)
    (qs : List (Request I)) (d : List (Reply I) → Bool) :
    score respond (fixed qs d) (is.flatMap (reused resolve true)) (is.flatMap (reused resolve false)) ≤
      2 * is.length + 2 := by
  have h := fixed_le resolve is qs d
  rw [gain_sum is distinct] at h
  split at h <;> omega

def compare : List (Reply I) → Bool
  | some (_,b) :: some (_,d) :: _ => b ^^ d
  | _ => false

private theorem fixed_score (is : List I) (j : I) :
    score respond (fixed [none,some j] compare) (is.flatMap (reused resolve true))
      (is.flatMap (reused resolve false)) =
      2 * is.length + total is (fun i => gain i (some j)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,add_score,ih]
    have h : score respond (fixed [none,some j] compare)
        (reused resolve true i) (reused resolve false i) = 2 + gain i (some j) := by
      by_cases e : j = i
      · subst j
        simp [score, reused, fixed, prepared, respond, eval, compare, gain]
      · rw [missed_pair resolve _ i (by simp [first,e]) compare]
        simp [gain,e]
    rw [h]
    simp only [total,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem attainable (is : List I) (distinct : is.Nodup) (j : I) (active : j ∈ is) :
    score respond (fixed [none,some j] compare) (is.flatMap (reused resolve true))
      (is.flatMap (reused resolve false)) = 2 * is.length + 2 := by
  rw [fixed_score, gain_sum is distinct,
      ite_eq_left (show ∃ i ∈ is, some j = some i from ⟨j,active,rfl⟩)]

def contingent : Observer I :=
  .ask none (fun r =>
    match r with
    | none => .guess false
    | some (i,b) => .ask (some i) fun z => .guess (compare [some (i,b),z]))

omit [DecidableEq I] in
theorem contingent_can (is : List I) (covers : ∀ i, i ∈ is) :
    Can (none :: is.map some) 2 (contingent (I:=I)) := by
  refine .ask (List.mem_cons_self) ?_
  rintro (_ | ⟨i,b⟩)
  · exact .guess
  · exact .ask (by simp [covers]) (fun _ => .guess)

/-- Asking for the *observed* index, even after returning from offline
storage, attains 100% classification. No query sequence independent of
the first reply has that property when there are at least two indices. -/
theorem adaptive (is : List I) :
    score respond contingent (is.flatMap (reused resolve true)) (is.flatMap (reused resolve false)) =
      4 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,add_score, ih]
    have h : score respond contingent (reused resolve true i) (reused resolve false i) = 4 := by
      simp [score, reused, contingent, prepared, respond, eval, compare]
    rw [h,List.length_cons]
    omega


theorem fresh_bound (is : List I) :
    Excess respond (is.flatMap (independent resolve true))
      (is.flatMap (independent resolve false)) 0 := by
  apply (excess_iff ..).mpr
  intro t
  rw [pooled]
  clear t
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    change 4 * (_ + 1) ≤ 4 + _ + 0
    omega

/-- The private interface survives arbitrary interleavings with every
other grant that has zero excess and independently chosen coins.
The two underlying policy bits can coincide. -/
theorem interleave {A B C : Type} (other : A → B → C × A)
    {z w : List A} (ok : Excess other z w 0) (is : List I) :
    Excess (parallel respond other)
      (cross (is.flatMap (independent resolve true)) z)
      (cross (is.flatMap (independent resolve false)) w) 0 := by
  simpa using compose respond other (fresh_bound resolve is) ok

/-- Duplicating the same unopened account creates two separate
consumption flags. A second copy can open another index against the
same pad. This is a different state service from one shared spent flag. -/
def copies (otherIndex : I → I) :
    Test (Request I ⊕ Request I) (Reply I ⊕ Reply I) :=
  .ask (.inl none) fun
    | .inl (some (i,_)) =>
      .ask (.inl (some i)) fun
        | .inl r =>
          .ask (.inr (some (otherIndex i))) fun
            | .inr z => .guess (compare [r,z])
            | _ => .guess false
        | _ => .guess false
    | _ => .guess false

theorem copied_status (otherIndex : I → I) (s : Bool) (i : I) (b d : Bool)
    (diff : otherIndex i ≠ i) :
    let a := prepare resolve s i b d
    eval (parallel respond respond) (copies otherIndex) (a,a) = s := by
  cases s <;> cases d <;> simp [copies,eval,parallel,respond,prepared,compare,diff]

end Deferred

#print axioms certificate_iff
#print axioms compose
#print axioms Deferred.precommitted
#print axioms Deferred.attainable
#print axioms Deferred.adaptive
#print axioms Deferred.isolated
#print axioms Deferred.pooled
#print axioms Deferred.recover
#print axioms Deferred.interleave
#print axioms Deferred.copied_status

end Coordination.JointPrivacy
