import PanZk.Zkvm.DagPcdAndMegacircuit
import Dsig.Tactics.StdAxioms

/-!
# Ordered segment trees with shared evidence

A vertex names a single proof instance under one registered statement.
An execution join consumes the ordered pair of child statements. Other
reads are evidence dependencies only. They are still checked, but do not
advance the journal. Height is a topological rank, independent of the
number of calls. The receiver checks the total count and both endpoints.

The local extraction premise is scoped to one run, one graph and its
registrations. Its bad events include failures of binding, extraction or
of the public matrix query check. We derive no cryptographic bounds on
them here. In particular a parent verifier must actually enforce its
links to accepted children.
-/
namespace PanZk.Zkvm.TreeSound
open PanZk.Zkvm.DagPcdAndMegacircuit
set_option autoImplicit false

variable {K D : Type} {n : Nat}

structure Segment (K D : Type) where
  key : K
  start : D
  stop : D
  count : Nat
  deriving DecidableEq

def Join (l r out : Segment K D) : Prop :=
  l.key = out.key ∧ r.key = out.key ∧ l.stop = r.start ∧
  out.start = l.start ∧ out.stop = r.stop ∧ out.count = l.count + r.count

/-- Reparenthesizing changes the proof layout, but preserves every
    externally visible field, including the count and the policy. -/
theorem rotate {a b c ab root : Segment K D}
    (h : Join a b ab) (k : Join ab c root) :
    ∃ bc, Join b c bc ∧ Join a bc root := by
  obtain ⟨ha,hb,hab,hs,ht,hn⟩ := h
  obtain ⟨hl,hc,hm,hi,ho,hk⟩ := k
  exact ⟨⟨root.key,b.start,c.stop,b.count + c.count⟩,
    ⟨hb.trans hl,hc,ht.symm.trans hm,rfl,rfl,rfl⟩,
    ⟨ha.trans hl,rfl,hab,hi.trans hs,ho,by simp only [hk,hn,Nat.add_assoc]⟩⟩

inductive Trace (step : D → D → Prop) : D → Nat → D → Prop where
  | nil (s) : Trace step s 0 s
  | push {a b c k} : Trace step a k b → step b c → Trace step a (k+1) c

theorem Trace.append {step : D → D → Prop} {a b c : D} {i j : Nat}
    (left : Trace step a i b) (right : Trace step b j c) :
    Trace step a (i+j) c := by
  induction right with
  | nil => exact left
  | push _ e ih => exact .push ih e

structure Graph (K D : Type) (n : Nat) where
  claim : Fin n → Segment K D
  children : Fin n → Option (Fin n × Fin n)
  reads : Fin n → List (Fin n)
  height : Fin n → Nat

def Graph.parents (g : Graph K D n) (i : Fin n) : List (Fin n) :=
  match g.children i with
  | none => g.reads i
  | some (l,r) => l :: r :: g.reads i

variable (g : Graph K D n) (step : K → D → D → Prop) (lanes : K → Nat)

def Valid (s : Segment K D) : Prop :=
  0 < s.count ∧ lanes s.key ∣ s.count ∧ Trace (step s.key) s.start s.count s.stop

theorem joined {a b c : Segment K D} (link : Join a b c)
    (left : Valid step lanes a) (right : Valid step lanes b) : Valid step lanes c := by
  obtain ⟨ka,kb,seam,start,stop,count⟩ := link
  unfold Valid at *
  rw [ka,seam] at left
  rw [kb] at right
  rw [start,stop,count]
  exact ⟨Nat.add_pos_left left.1 _, Nat.dvd_add left.2.1 right.2.1,
    left.2.2.append right.2.2⟩

/-- Only the leaf case assumes extraction of an execution. Interior
    nodes need local joins and verification of their direct inputs.

    This is the extraction premise of every theorem below that takes it.
    It is supplied by the caller for one run, one graph and its
    registrations: each vertex's verifier must enforce it outside that
    vertex's `bad` event. No theorem in the tree builds it for a deployed
    graph; `CycleSound.checked_journal` passes it through as a premise. -/
def Local (accept bad : Fin n → Prop) : Prop :=
  ∀ i, accept i → ¬bad i →
    (∀ p ∈ g.parents i, accept p ∧ g.height p < g.height i) ∧
    match g.children i with
    | none => Valid step lanes (g.claim i)
    | some (l,r) => Join (g.claim l) (g.claim r) (g.claim i)

/-- An accepted root whose whole dependency cone avoids `bad` has a valid
    segment. Premise `localOK` (`Local`) is the caller's; see `Local`. -/
theorem induction_at {accept bad : Fin n → Prop} (localOK : Local g step lanes accept bad)
    (root : Fin n) (ok : accept root)
    (clean : ∀ i, InCausalCone g.parents i root → ¬bad i) :
    Valid step lanes (g.claim root) := by
  induction root using (measure g.height).wf.induction with
  | h i ih =>
    obtain ⟨parents,body⟩ := localOK i ok (clean i (.refl i))
    have sub (p : Fin n) (hp : p ∈ g.parents i) : Valid step lanes (g.claim p) := by
      obtain ⟨good,lt⟩ := parents p hp
      exact ih p lt good (fun j hj => clean j (.step hp hj))
    cases e : g.children i with
    | none => simpa only [e] using body
    | some pair =>
      obtain ⟨l,r⟩ := pair
      apply joined step lanes (a := g.claim l) (b := g.claim r)
      · simpa only [e] using body
      · exact sub l (by simp [Graph.parents,e])
      · exact sub r (by simp [Graph.parents,e])

/-- One false accepted conclusion must localize to the dependency cone.
    Premise `localOK` (`Local`) is the caller's; see `Local`. -/
theorem locate {accept bad : Fin n → Prop} (localOK : Local g step lanes accept bad)
    (root : Fin n) (ok : accept root) (fail : ¬Valid step lanes (g.claim root)) :
    ∃ i, InCausalCone g.parents i root ∧ bad i := by
  apply Classical.byContradiction
  intro h
  exact fail (induction_at g step lanes localOK root ok (fun i hi hb => h ⟨i,hi,hb⟩))


/-- Read-only evidence must itself be accepted, with sound execution,
    even when a parent does not include its count.
    Premise `localOK` (`Local`) is the caller's; see `Local`. -/
theorem all_inputs {accept bad : Fin n → Prop} (localOK : Local g step lanes accept bad)
    {i root : Fin n} (ok : accept root)
    (clean : ∀ j, InCausalCone g.parents j root → ¬bad j)
    (cone : InCausalCone g.parents i root) :
    accept i ∧ Valid step lanes (g.claim i) := by
  induction cone with
  | refl => exact ⟨ok, induction_at g step lanes localOK _ ok clean⟩
  | step hp _ ih =>
    exact ih ((localOK _ ok (clean _ (.refl _))).1 _ hp).1
      (fun j hj => clean j (.step hp hj))

section Endpoints

/-- In the Rust endpoint book the encoded operation includes the entry,
    both arguments and its registered fuel. A request includes the
    proposed new state root as well as this operation. -/
structure Frontier (D : Type) where
  root : D
  history : D
  deriving DecidableEq

structure Request (D : Type) where
  op : D
  after : D
  deriving DecidableEq

variable (hash : D → D → D) (legal : K → D → D → D → Prop)

def commit (s : Frontier D) := hash s.root s.history
def advance (s : Frontier D) (r : Request D) : Frontier D :=
  ⟨r.after, hash (commit hash s) r.op⟩

/-- A leaf extractor gives a trace over commitments. The verifier has
    yet to relate it to the particular requests in its own journal. -/
def Edge (key : K) (a b : D) : Prop :=
  ∃ s r, legal key s.root r.op r.after ∧ a = commit hash s ∧
    b = commit hash (advance hash s r)

def Clash (a b c d : D) : Prop := (a,b) ≠ (c,d) ∧ hash a b = hash c d

/-- Two different preimages at a specific receiver-requested edge.
    Global injectivity of a compressing hash would be an untenable premise. -/
def Mismatch (key : K) (s : Frontier D) (r : Request D) : Prop :=
  ∃ (f : Frontier D) (x : Request D), legal key f.root x.op x.after ∧
    commit hash (advance hash f x) = commit hash (advance hash s r) ∧
    (Clash hash x.after (advance hash f x).history r.after (advance hash s r).history ∨
     Clash hash (commit hash f) x.op (commit hash s) r.op ∨
     Clash hash f.root f.history s.root s.history)

def Located (key : K) (s : Frontier D) (xs : List (Request D)) : Prop :=
  ∃ front r rest, xs = front ++ r :: rest ∧
    Mismatch hash legal key (front.foldl (advance hash) s) r

private theorem peel {key : K} {s : Frontier D} {r : Request D} {a : D}
    (e : Edge hash legal key a (commit hash (advance hash s r))) :
    (a = commit hash s ∧ legal key s.root r.op r.after) ∨ Mismatch hash legal key s r := by
  obtain ⟨f,x,h,rfl,eq⟩ := e
  by_cases outer : (x.after,(advance hash f x).history) = (r.after,(advance hash s r).history)
  · obtain ⟨after,history⟩ := Prod.mk.inj outer
    by_cases inner : (commit hash f,x.op) = (commit hash s,r.op)
    · obtain ⟨same,op⟩ := Prod.mk.inj inner
      by_cases fields : (f.root,f.history) = (s.root,s.history)
      · have root := (Prod.mk.inj fields).1
        exact .inl ⟨same, by simpa only [root,op,after] using h⟩
      · exact .inr ⟨f,x,h,eq.symm,.inr (.inr ⟨fields,same⟩)⟩
    · exact .inr ⟨f,x,h,eq.symm,.inr (.inl ⟨inner,history⟩)⟩
  · exact .inr ⟨f,x,h,eq.symm,.inl ⟨outer,eq.symm⟩⟩

inductive Path (key : K) (start : D) : List (Request D) → D → Prop where
  | nil : Path key start [] start
  | push {xs mid r} : Path key start xs mid → legal key mid r.op r.after →
      Path key start (xs ++ [r]) r.after

theorem recover {key : K} (s : Frontier D) (xs : List (Request D))
    (run : Trace (Edge hash legal key) (commit hash s) xs.length
      (commit hash (xs.foldl (advance hash) s))) :
    Path legal key s.root xs (xs.foldl (advance hash) s).root ∨ Located hash legal key s xs := by
  generalize hx : xs.reverse = ys
  have e : xs = ys.reverse := by rw [← hx, List.reverse_reverse]
  clear hx
  subst xs
  induction ys with
  | nil => exact .inl .nil
  | cons r ys ih =>
    rw [List.reverse_cons] at run ⊢
    simp only [List.length_append, List.length_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at run ⊢
    cases run with
    | push before last =>
      rcases peel hash legal last with ⟨same,h⟩ | bad
      · rw [same] at before
        rcases ih before with path | ⟨front,x,rest,eq,clash⟩
        · exact .inl (.push path h)
        · exact .inr ⟨front,x,rest ++ [r],by simp [eq],clash⟩
      · exact .inr ⟨ys.reverse,r,[],rfl,bad⟩

/-- EndpointJournal::verify_folded_extension at any tree depth. The
    retained pin fixes s, and xs, key, and lengths belong to the receiver.
    Premise `localOK` (`Local` over `Edge`) is the caller's; see `Local`. -/
theorem journal {accept bad : Fin n → Prop}
    (localOK : Local g (Edge hash legal) lanes accept bad) (root : Fin n) (ok : accept root)
    (key : K) (s : Frontier D) (xs : List (Request D))
    (pins : g.claim root = ⟨key,commit hash s,commit hash (xs.foldl (advance hash) s),xs.length⟩) :
    Path legal key s.root xs (xs.foldl (advance hash) s).root ∨
    Located hash legal key s xs ∨ ∃ i, InCausalCone g.parents i root ∧ bad i := by
  by_cases h : Valid (Edge hash legal) lanes (g.claim root)
  · rw [pins] at h
    exact (recover hash legal s xs h.2.2).imp_right Or.inl
  · exact .inr (.inr (locate g _ _ localOK root ok h))

/-- Receiver projection of the start, end and local application count. -/
def requested (key : K) (s : Frontier D) (xs : List (Request D)) : Segment K D :=
  ⟨key,commit hash s,commit hash (xs.foldl (advance hash) s),xs.length⟩

/-- The receiver's computed seam forces a unique joined statement. -/
theorem requested_join_iff (key : K) (s : Frontier D) (xs ys : List (Request D))
    (out : Segment K D) :
    Join (requested hash key s xs)
         (requested hash key (xs.foldl (advance hash) s) ys) out ↔
    out = requested hash key s (xs ++ ys) := by
  cases out
  simp only [Join, requested, List.foldl_append, List.length_append, Segment.mk.injEq]
  grind

end Endpoints

section Accounting

/-- Union over requested tips. Filtering indices by membership rather
    than enumerating paths accounts for reconvergence and repeated reads. -/
noncomputable def cone (roots : List (Fin n)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun i =>
    decide (∃ r ∈ roots, InCausalCone g.parents i r)

theorem cone_nodup (roots : List (Fin n)) : (cone g roots).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

theorem mem_cone {roots : List (Fin n)} {i : Fin n} :
    i ∈ cone g roots ↔ ∃ r ∈ roots, InCausalCone g.parents i r := by
  classical
  simp [cone, List.mem_finRange]

variable {Ω : Type}

/-- Repeated trials encode multiplicities. Arbitrary correlations between
    bad events at different vertices are allowed. -/
noncomputable def hits (xs : List Ω) (f : Ω → Prop) : Nat := by
  classical
  exact (xs.map (fun x => if f x then 1 else 0)).sum

private theorem union_hits (bad : Ω → Fin n → Prop) (xs : List Ω) (vs : List (Fin n))
    (event : Ω → Prop) (cover : ∀ x, event x → ∃ i ∈ vs, bad x i) :
    hits xs event ≤ (vs.map (fun i => hits xs (fun x => bad x i))).sum := by
  classical
  induction vs generalizing event with
  | nil =>
    have h : event = (fun _ => False) := by
      funext x
      exact propext ⟨fun hx => by simpa using cover x hx, False.elim⟩
    rw [h]
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [hits,List.map_cons,List.sum_cons,ite_false,Nat.zero_add,
        List.map_nil,List.sum_nil] at ih ⊢
      exact ih
  | cons i vs ih =>
    have h := ih (fun x => event x ∧ ¬ bad x i) (by
      intro x hx
      obtain ⟨j,hj,hbad⟩ := cover x hx.1
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (hx.2 hbad).elim
      · exact ⟨j,hj,hbad⟩)
    simp only [List.map_cons,List.sum_cons]
    refine Nat.le_trans ?_ (Nat.add_le_add_left h _)
    clear h ih
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [hits,List.map_cons,List.sum_cons] at *
      by_cases e : event x <;> by_cases b : bad x i <;> simp only [e,b,not_true,
        not_false_eq_true,and_false,and_true,ite_true,ite_false] <;> omega

/-- The union bound for invalid accepted committed traces. Divide both
    sides by the same nonzero trial count to obtain empirical probabilities.
    A hash clash in recovering a particular public request remains a
    separate alternative in journal.
    Premise `contract` (`Local` at every trial) is the caller's; see
    `Local`. -/
theorem shared_bound (roots : List (Fin n)) (xs : List Ω)
    (accept bad : Ω → Fin n → Prop)
    (contract : ∀ x, Local g step lanes (accept x) (bad x)) :
    hits xs (fun x => ∃ r ∈ roots, accept x r ∧ ¬ Valid step lanes (g.claim r)) ≤
      ((cone g roots).map fun i => hits xs (fun x => bad x i)).sum := by
  apply union_hits bad
  rintro x ⟨r,hr,ok,fail⟩
  obtain ⟨i,hi,hb⟩ := locate g step lanes (contract x) r ok fail
  exact ⟨i,(mem_cone g).mpr ⟨r,hr,hi⟩,hb⟩

end Accounting

section CheckedSplit
variable (hash : D → D → D) (legal : K → D → D → D → Prop)

/-- A receiver can join two existing tips sharing evidence without
    assuming a new parent. Both are evaluated under the same fixed log.
    Either child may itself have arbitrary depth.
    Premise `localOK` (`Local` over `Edge`) is the caller's; see `Local`. -/
theorem checked_split {accept bad : Fin n → Prop}
    (localOK : Local g (Edge hash legal) lanes accept bad) (l r : Fin n)
    (left : accept l) (right : accept r)
    (key : K) (s : Frontier D) (xs ys : List (Request D))
    (lp : g.claim l = requested hash key s xs)
    (rp : g.claim r = requested hash key (xs.foldl (advance hash) s) ys) :
    Path legal key s.root (xs ++ ys) ((xs ++ ys).foldl (advance hash) s).root ∨
    Located hash legal key s (xs ++ ys) ∨
    ∃ i ∈ cone g [l,r], bad i := by
  by_cases fail : ∃ i ∈ cone g [l,r], bad i
  · exact .inr (.inr fail)
  have clean (v : Fin n) (hv : v ∈ [l,r]) (i : Fin n)
      (hi : InCausalCone g.parents i v) (hb : bad i) : False :=
    fail ⟨i,(mem_cone g).mpr ⟨v,hv,hi⟩,hb⟩
  have a := induction_at g _ _ localOK l left (clean l (by simp))
  have b := induction_at g _ _ localOK r right (clean r (by simp))
  rw [lp] at a
  rw [rp] at b
  have link := (requested_join_iff hash key s xs ys _).mpr rfl
  exact (recover hash legal s (xs ++ ys)
    (joined _ _ link a b).2.2).imp_right Or.inl

end CheckedSplit

section Controls

private def consecutive (_ : Nat) (x y : Nat) := y = x + 1

private theorem single (x : Nat) :
    Valid consecutive (fun _ => 1) ⟨42,x,x+1,1⟩ :=
  ⟨Nat.zero_lt_succ 0, Nat.dvd_refl 1, .push (.nil x) rfl⟩

/-- The second child is locally valid at its actual tip. Even matching
    keys, an external start, a tip and both counts cannot replace the seam. -/
example :
    let l : Segment Nat Nat := ⟨42,0,1,1⟩
    let r : Segment Nat Nat := ⟨42,7,8,1⟩
    let out : Segment Nat Nat := ⟨42,0,8,2⟩
    Valid consecutive (fun _ => 1) l ∧ Valid consecutive (fun _ => 1) r ∧
    out.start = l.start ∧ out.stop = r.stop ∧ out.count = l.count + r.count ∧
    ¬Join l r out ∧ ¬Valid consecutive (fun _ => 1) out := by
  refine ⟨single 0, single 7, rfl, rfl, rfl, fun h => (by decide : (1 : Nat) ≠ 7) h.2.2.1, ?_⟩
  rintro ⟨_, _, run⟩
  cases run with
  | push earlier e =>
    cases earlier with
    | push first f =>
      cases first
      unfold consecutive at e f
      simp only at e f
      omega

/-- Two execution inputs and two extra reads of the first input.
    The first input is also read by the second. -/
private def reuse : Graph Nat Nat 3 where
  claim i := if i.val = 2 then ⟨42,0,2,2⟩ else ⟨42,i.val,i.val+1,1⟩
  children i := if i.val = 2 then some (0,1) else none
  reads i := if i.val = 0 then [] else if i.val = 1 then [0] else [0,0]
  height i := i.val

/-- Repeated reads and repeated roots leave three distinct obligations.
    The journal still covers just two operations. -/
example :
    cone reuse [2,1,2] = [0,1,2] ∧
    Valid consecutive (fun _ => 1) (reuse.claim 2) ∧ (reuse.claim 2).count = 2 := by
  refine ⟨?_, joined consecutive (fun _ => 1) (a := reuse.claim 0) (b := reuse.claim 1)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (single 0) (single 1), rfl⟩
  classical
  have all (i : Fin 3) : i ∈ cone reuse [2,1,2] := by
    apply (mem_cone reuse).mpr
    refine ⟨2,by simp,?_⟩
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl | rfl | rfl
    · exact inCausalCone_parent (by decide)
    · exact inCausalCone_parent (by decide)
    · exact .refl _
  unfold cone at *
  rw [List.filter_eq_self.mpr]
  · decide
  · intro i _
    exact (List.mem_filter.mp (all i)).2

end Controls

#assert_std_axioms checked_split
#assert_std_axioms requested_join_iff
#assert_std_axioms rotate
#assert_std_axioms all_inputs
#assert_std_axioms journal
#assert_std_axioms cone_nodup
#assert_std_axioms shared_bound
end PanZk.Zkvm.TreeSound
