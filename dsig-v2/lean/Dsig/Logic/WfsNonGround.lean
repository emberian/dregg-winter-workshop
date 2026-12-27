import Dsig.Logic.WfsSolver
import Dsig.Datalog.Positive
import Std

/-! Safe normal Datalog over a finite signature. The full grounding is a
specification only. The checker joins against the supplied positive envelope
and the solver computes the least such envelope. -/
namespace Dsig.Logic.WfsNonGround
open Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank Dsig.Datalog.Positive
open Std
set_option autoImplicit false

structure Clause where
  head : Atom
  pos : List Atom
  neg : List Atom
  deriving Repr, DecidableEq

structure Schema where
  arity : List Nat
  clauses : List Clause
  deriving Repr, DecidableEq

@[inline] def ground (a : Atom) (e : Nat → Nat) : Fact := (a.rel, a.args.map (Term.eval e))

def used (bs : List Atom) : List Term := bs.flatMap (·.args)

def Clause.safe (c : Clause) : Bool :=
  (used (c.head :: c.neg)).all fun t => match t with
  | .const _ => true
  | .var v => (used c.pos).contains (.var v)

def Clause.Safe (c : Clause) : Prop :=
  ∀ v, Term.var v ∈ used (c.head :: c.neg) → Term.var v ∈ used c.pos

theorem safe_iff (c : Clause) : c.safe = true ↔ c.Safe := by
  rw [Clause.safe, List.all_eq_true]
  constructor
  · exact fun h v hv => List.contains_iff_mem.mp (h (.var v) hv)
  · rintro h (_|v) hv
    · rfl
    · exact List.contains_iff_mem.mpr (h v hv)

def typed (P : Schema) (f : Fact) : Prop := P.arity[f.1]? = some f.2.length

def valid (P : Schema) (db : List Fact) : Bool :=
  db.all (fun f => P.arity[f.1]? == some f.2.length) &&
  P.clauses.all fun c => c.safe &&
    (c.head :: c.pos ++ c.neg).all fun a => P.arity[a.rel]? == some a.args.length

def WF (P : Schema) (db : List Fact) : Prop :=
  (∀ f ∈ db, typed P f) ∧ ∀ c ∈ P.clauses, c.Safe ∧
    ∀ a ∈ c.head :: c.pos ++ c.neg, P.arity[a.rel]? = some a.args.length

theorem valid_iff (P : Schema) (db : List Fact) : valid P db = true ↔ WF P db := by
  simp only [valid, WF, typed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, safe_iff]

/-! Partial substitutions. A visit represents every total substitution
extending it, so even the empty join has just one row. -/
abbrev Env := Nat → Option Nat
def Fits (s : Env) (e : Nat → Nat) := ∀ v x, s v = some x → e v = x
def total (s : Env) (v : Nat) : Nat := (s v).getD 0

def bindArgs : List Term → List Nat → Env → Option Env
  | [], [], s => some s
  | .const c :: ts, x :: xs, s => if c = x then bindArgs ts xs s else none
  | .var v :: ts, x :: xs, s =>
    if (s v).getD x = x then bindArgs ts xs (fun w => if w = v then some x else s w)
    else none
  | _, _, _ => none

theorem bind_iff (ts : List Term) (xs : List Nat) (s : Env) (e : Nat → Nat) :
    (∃ u, bindArgs ts xs s = some u ∧ Fits u e) ↔
      Fits s e ∧ ts.map (Term.eval e) = xs := by
  induction ts generalizing xs s with
  | nil => cases xs <;> simp [bindArgs]
  | cons t ts ih =>
    cases xs with
    | nil => cases t <;> simp [bindArgs]
    | cons x xs =>
      cases t with
      | const c =>
        by_cases h : c = x <;> simp [bindArgs, Term.eval, h, ih]
      | var v =>
        have step : ((s v).getD x = x ∧ Fits (fun w => if w = v then some x else s w) e) ↔
            Fits s e ∧ e v = x := by
          constructor
          · rintro ⟨h,hu⟩
            have hv := hu v x (by simp)
            refine ⟨fun w y hw => ?_,hv⟩
            by_cases he : w = v
            · subst w; simpa [hw, ← hv] using h.symm
            · exact hu w y (by simpa [he] using hw)
          · rintro ⟨hs,hv⟩
            refine ⟨?_,fun w y hw => ?_⟩
            · cases h : s v with
              | none => rfl
              | some y => exact (hs v y h).symm.trans hv
            · dsimp only at hw; split at hw
              · subst w; exact hv.trans (Option.some.inj hw)
              · exact hs w y hw
        simp only [bindArgs, List.map_cons, List.cons.injEq, Term.eval, ← and_assoc, ← step]
        by_cases hx : (s v).getD x = x <;> simp [hx,ih]

abbrev Key := Nat × Option Nat
abbrev Buckets := HashMap Key (List Fact)
@[inline] def add (m : Buckets) (k : Key) (f : Fact) := m.insert k (f :: m[k]?.getD [])
@[inline] def index (key : Fact → Key) (A : List Fact) : Buckets :=
  A.foldl (fun m f => add m (key f) f) {}

private theorem bucket (key : Fact → Key) (A : List Fact) (k : Key) (f : Fact) :
    f ∈ (index key A)[k]?.getD [] ↔ f ∈ A ∧ key f = k := by
  suffices ∀ m : Buckets, f ∈ (A.foldl (fun m g => add m (key g) g) m)[k]?.getD [] ↔
      (f ∈ A ∧ key f = k) ∨ f ∈ m[k]?.getD [] by
    simpa [index] using this {}
  induction A with
  | nil => simp
  | cons a as ih =>
    intro m
    rw [List.foldl_cons, ih]
    simp only [add, HashMap.getElem?_insert, beq_iff_eq, List.mem_cons]
    split <;> try simp only [Option.getD_some, List.mem_cons]
    all_goals grind

def relKey (f : Fact) : Key := (f.1, none)
def colKey (f : Fact) : Key := (f.1, f.2.head?)
def first (a : Atom) (s : Env) : Option Nat :=
  match a.args with
  | [] => none
  | .const x :: _ => some x
  | .var v :: _ => s v

/-- A bound leading column selects its own bucket. Otherwise use the
whole relation. Each index is built once, outside the nested loops. -/
def choices (rel col : Buckets) (a : Atom) (s : Env) :=
  match first a s with
  | none => rel[(a.rel, (none : Option Nat))]?.getD []
  | some x => col[(a.rel, some x)]?.getD []

def join (rel col : Buckets) : List Atom → Env → List Env
  | [], s => [s]
  | a :: bs, s => (choices rel col a s).flatMap fun f =>
    match bindArgs a.args f.2 s with
    | none => []
    | some u => join rel col bs u

def matchPos (A : List Fact) := join (index relKey A) (index colKey A)

private theorem choice_iff (A : List Fact) (a : Atom) (s : Env) (e : Nat → Nat)
    (hs : Fits s e) (f : Fact) (hx : a.args.map (Term.eval e) = f.2) :
    f ∈ choices (index relKey A) (index colKey A) a s ↔ f ∈ A ∧ ground a e = f := by
  have hx' : ∀ x, first a s = some x → f.2.head? = some x := by
    intro x he
    rw [← hx]
    unfold first at he
    split at he
    · contradiction
    · rename_i ha; simpa [ha, Term.eval] using he
    · rename_i v ts ha
      simp [ha, Term.eval, hs v x he]
  unfold choices
  split
  · rw [bucket]; cases f; simp [relKey, ground,hx,eq_comm]
  · rename_i x h
    rw [bucket]; cases f; simp [colKey,ground,hx,hx' x h,eq_comm]

theorem mem_matchPos_iff (A : List Fact) (bs : List Atom) (s : Env) (e : Nat → Nat) :
    (∃ u ∈ matchPos A bs s, Fits u e) ↔
    Fits s e ∧ ∀ b ∈ bs, ground b e ∈ A := by
  induction bs generalizing s with
  | nil => simp [matchPos,join]
  | cons a bs ih =>
    unfold matchPos at *
    rw [join, List.forall_mem_cons]
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨f,hf,hu⟩ := List.mem_flatMap.mp hu
      split at hu
      · contradiction
      · rename_i v hv
        obtain ⟨hve,hbs⟩ := (ih v).mp ⟨u,hu,he⟩
        obtain ⟨hs,hx⟩ := (bind_iff _ _ _ _).mp ⟨_,hv,hve⟩
        obtain ⟨hm,eq⟩ := (choice_iff A a s e hs f hx).mp hf
        exact ⟨hs,eq.symm ▸ hm,hbs⟩
    · rintro ⟨hs,ha,hbs⟩
      obtain ⟨v,hv,hve⟩ := (bind_iff a.args (ground a e).2 s e).mpr ⟨hs,rfl⟩
      obtain ⟨u,hu,he⟩ := (ih v).mpr ⟨hve,hbs⟩
      refine ⟨u,List.mem_flatMap.mpr ⟨ground a e,
        (choice_iff A a s e hs _ rfl).mpr ⟨ha,rfl⟩,?_⟩,he⟩
      simp only [hv,hu]

private theorem binds {ts : List Term} {xs : List Nat} {s u : Env}
    (h : bindArgs ts xs s = some u) (v : Nat)
    (hv : s v ≠ none ∨ Term.var v ∈ ts) : u v ≠ none := by
  induction ts generalizing xs s with
  | nil => cases xs <;> simp [bindArgs] at h hv; subst u; exact hv
  | cons t ts ih =>
    cases xs with
    | nil => cases t <;> simp [bindArgs] at h
    | cons x xs =>
      cases t with
      | const c =>
        rw [bindArgs] at h
        split at h
        · exact ih h (by simpa using hv)
        · contradiction
      | var w =>
        rw [bindArgs] at h
        split at h
        · apply ih h
          by_cases he : v = w
          · simp [he]
          · simpa [he] using hv
        · contradiction

private theorem joined {A : List Fact} {bs : List Atom} {s u : Env}
    (h : u ∈ matchPos A bs s) (v : Nat)
    (hv : s v ≠ none ∨ Term.var v ∈ used bs) : u v ≠ none := by
  unfold matchPos at *
  induction bs generalizing s with
  | nil => simp [join] at h; subst u; simpa [used] using hv
  | cons a bs ih =>
    rw [join] at h
    obtain ⟨f,_,hm⟩ := List.mem_flatMap.mp h
    split at hm
    · contradiction
    · rename_i w hw
      apply ih hm
      simp only [used,List.flatMap_cons,List.mem_append] at hv
      exact (or_assoc.symm.mp hv).imp (binds hw v) id

structure Instance where
  head : Fact
  pos : List Fact
  neg : List Fact
  deriving Repr, DecidableEq

@[inline] def Clause.instantiate (c : Clause) (e : Nat → Nat) : Instance :=
  ⟨ground c.head e, c.pos.map (ground · e), c.neg.map (ground · e)⟩

def instances (P : Schema) (db A : List Fact) : List Instance :=
  let visit := matchPos A
  db.map (fun f => ⟨f,[],[]⟩) ++ P.clauses.flatMap fun c =>
    (visit c.pos (fun _ => none)).map fun u => c.instantiate (total u)

/-- Keep index construction outside every clause callback even after
the compiler eta-expands a partially applied function. -/
def indexedInstances (P : Schema) (db A : List Fact) : List Instance :=
  let rel := index relKey A
  let col := index colKey A
  db.map (fun f => ⟨f,[],[]⟩) ++ P.clauses.flatMap fun c =>
    (join rel col c.pos (fun _ => none)).map fun u => c.instantiate (total u)

@[csimp] theorem instances_indexed : instances = indexedInstances := rfl

theorem mem_instances_iff {P : Schema} {db A : List Fact} (wf : WF P db) (r : Instance) :
    r ∈ instances P db A ↔ (∃ f ∈ db, Instance.mk f [] [] = r) ∨
      ∃ c ∈ P.clauses, ∃ e, (∀ b ∈ c.pos, ground b e ∈ A) ∧ c.instantiate e = r := by
  simp only [instances, List.mem_append,List.mem_map,List.mem_flatMap]
  apply or_congr_right
  refine exists_congr fun c => and_congr_right fun hc => ?_
  constructor
  · rintro ⟨u,hu,eq⟩
    have ht : Fits u (total u) := fun v x hx => by simp [total,hx]
    exact ⟨_,((mem_matchPos_iff _ _ _ _).mp ⟨u,hu,ht⟩).2,eq⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨u,hu,he'⟩ := (mem_matchPos_iff A c.pos (fun _ => none) e).mpr
      ⟨by simp [Fits],he⟩
    have agree (a : Atom) (ha : a ∈ c.head :: c.neg ∨ a ∈ c.pos) :
        ground a (total u) = ground a e := by
      unfold ground
      apply congrArg (Prod.mk a.rel)
      apply List.map_eq_map_iff.mpr
      rintro (_|v) hv
      · rfl
      · have hm : Term.var v ∈ used c.pos := by
          rcases ha with h|h
          · exact (wf.2 c hc).1 v (List.mem_flatMap.mpr ⟨a,h,hv⟩)
          · exact List.mem_flatMap.mpr ⟨a,h,hv⟩
        have hne := joined hu v (Or.inr hm)
        cases h : u v with
        | none => contradiction
        | some x => simp [Term.eval,total,h,he' v x h]
    refine ⟨u,hu,?_⟩
    simp only [Clause.instantiate,Instance.mk.injEq,List.map_eq_map_iff]
    exact ⟨agree _ (by simp),fun a ha => agree a (.inr ha),fun a ha => agree a (by simp [ha])⟩

/-! A balanced binary search tree gives both the canonical table order
and the index into the two parallel columns. -/
local instance : Ord Fact := lexOrd

def canon (xs : List Fact) : List Fact := (TreeMap.ofList xs.zipIdx).keys
def Ordered (A : List Fact) := A.Pairwise fun f g => compare f g = .lt

theorem mem_canon {f : Fact} {xs : List Fact} : f ∈ canon xs ↔ f ∈ xs := by
  simp [canon,TreeMap.mem_keys,TreeMap.mem_ofList,List.zipIdx_map_fst]

theorem ordered_canon (xs : List Fact) : Ordered (canon xs) := TreeMap.ordered_keys

theorem Ordered.nodup {A : List Fact} (h : Ordered A) : A.Nodup :=
  List.Pairwise.imp (fun {a b} hab he => by subst b; simp at hab) h

def sorted : List Fact → Bool
  | a :: b :: xs => compare a b == .lt && sorted (b :: xs)
  | _ => true

theorem sorted_iff (A : List Fact) : sorted A = true ↔ Ordered A := by
  induction A with
  | nil => simp [sorted,Ordered]
  | cons a xs ih =>
    cases xs with
    | nil => simp [sorted,Ordered]
    | cons b xs =>
      rw [sorted, Bool.and_eq_true, beq_iff_eq, ih]
      unfold Ordered
      conv => rhs; rw [List.pairwise_cons]
      constructor
      · rintro ⟨hab,h⟩
        refine ⟨?_,h⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hab
        · exact TransCmp.lt_trans hab ((List.pairwise_cons.mp h).1 x hm)
      · exact fun h => ⟨h.1 b List.mem_cons_self,h.2⟩

def findFact (A : List Fact) : Fact → Option Nat :=
  let t := TreeMap.ofList A.zipIdx
  fun f => t[f]?

theorem findFact_eq {A : List Fact} (h : A.Nodup) (f : Fact) :
    findFact A f = if f ∈ A then some (A.idxOf f) else none := by
  unfold findFact
  split
  · rename_i hm
    apply TreeMap.getElem?_ofList_of_mem (compare_self (a := f))
    · have hp : (A.zipIdx.map Prod.fst).Nodup := by simpa [List.zipIdx_map_fst]
      simpa only [List.Nodup,List.pairwise_map,compare_eq_iff_eq] using hp
    · exact List.mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_some_iff.mpr ⟨_,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)⟩)
  · apply TreeMap.getElem?_eq_none
    simpa [TreeMap.mem_ofList,List.zipIdx_map_fst]

def number (A : List Fact) : Fact → Nat :=
  let get := findFact A
  fun f => (get f).getD A.length

theorem number_eq {A : List Fact} (h : A.Nodup) (f : Fact) :
    number A f = A.idxOf f := by
  simp only [number,findFact_eq h]
  split
  · rfl
  · exact (List.idxOf_eq_length (by assumption)).symm

theorem lt_iff {A : List Fact} (h : A.Nodup) (f : Fact) : number A f < A.length ↔ f ∈ A := by
  rw [number_eq h,List.idxOf_lt_length_iff]

theorem numbered {A : List Fact} (h : A.Nodup) {i : Nat} (hi : i < A.length) :
    number A A[i] = i := by rw [number_eq h,h.idxOf_getElem i hi]

theorem injective {A : List Fact} (h : A.Nodup) {f g : Fact} (hf : f ∈ A) (hg : g ∈ A)
    (he : number A f = number A g) : f = g := by
  rw [number_eq h, number_eq h] at he
  have h1 : A[A.idxOf f]? = some f :=
    List.getElem?_eq_some_iff.mpr ⟨_,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hf)⟩
  rw [he] at h1
  exact Option.some.inj (h1.symm.trans (List.getElem?_eq_some_iff.mpr
    ⟨_,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hg)⟩))

def tuples (D : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => D.flatMap fun x => (tuples D n).map (x :: ·)

theorem mem_tuples (D : List Nat) (n : Nat) (xs : List Nat) :
    xs ∈ tuples D n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ D := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [tuples]
  | succ n ih =>
    cases xs <;> simp [tuples,ih] <;> grind

theorem tuple_count (D : List Nat) (n : Nat) : (tuples D n).length = D.length ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih => simp [tuples,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat,
      Nat.pow_succ,Nat.mul_comm]

def allFacts (P : Schema) (D : List Nat) :=
  (List.range P.arity.length).flatMap fun i =>
    (tuples D (P.arity.getD i 0)).map (Prod.mk i)

def capacity (P : Schema) (n : Nat) : Nat :=
  ((List.range P.arity.length).map fun i => n ^ (P.arity.getD i 0)).sum

theorem capacity_eq (P : Schema) (D : List Nat) :
    capacity P D.length = (allFacts P D).length := by
  simp [capacity,allFacts,List.length_flatMap,tuple_count]

def Inside (P : Schema) (D : List Nat) (f : Fact) := typed P f ∧ ∀ x ∈ f.2, x ∈ D

theorem mem_allFacts {P : Schema} {D : List Nat} {f : Fact} :
    f ∈ allFacts P D ↔ Inside P D f := by
  obtain ⟨i,xs⟩ := f
  simp only [allFacts, List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    Inside,typed,List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨_,hi,_,hx,rfl,rfl⟩
    obtain ⟨hl,hd⟩ := (mem_tuples _ _ _).mp hx
    exact ⟨⟨hi,by simpa [List.getD_eq_getElem?_getD,hi] using hl.symm⟩,hd⟩
  · rintro ⟨⟨hi,hl⟩,hd⟩
    exact ⟨i,hi,xs,(mem_tuples _ _ _).mpr
      ⟨by simp [List.getD_eq_getElem?_getD,hi,hl],hd⟩,rfl,rfl⟩

def herbrand (P : Schema) (N : Nat) := canon (allFacts P (List.range N))

def Clause.terms (c : Clause) := used (c.head :: c.pos ++ c.neg)
def constants (P : Schema) (db : List Fact) : List Nat :=
  db.flatMap Prod.snd ++ (P.clauses.flatMap Clause.terms).filterMap fun t =>
    match t with | .const x => some x | .var _ => none

def adom (P : Schema) (db : List Fact) : List Nat :=
  (TreeMap.ofList (constants P db).zipIdx).keys

def Covers (P : Schema) (db A : List Fact) (N : Nat) :=
  (∀ x ∈ constants P db, x < N) ∧ ∀ f ∈ A, ∀ x ∈ f.2, x < N

def Within (P : Schema) (db A : List Fact) (D : List Nat) :=
  constants P db ⊆ D ∧ ∀ f ∈ A, Inside P D f

private theorem within_instances {P : Schema} {db A : List Fact} {D : List Nat}
    (wf : WF P db) (h : Within P db A D) {r : Instance} (hr : r ∈ instances P db A) :
    Inside P D r.head ∧ (∀ f ∈ r.pos, Inside P D f) ∧ (∀ f ∈ r.neg, Inside P D f) := by
  rcases (mem_instances_iff wf _).mp hr with ⟨f,hf,rfl⟩|⟨c,hc,e,hp,rfl⟩
  · exact ⟨⟨wf.1 f hf,fun x hx => h.1 (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_,hf,hx⟩))⟩,by simp,by simp⟩
  have good (a : Atom) (ha : a ∈ c.head :: c.neg) : Inside P D (ground a e) := by
    have hm : a ∈ c.head :: c.pos ++ c.neg := by simp at ha ⊢; grind
    refine ⟨by simpa [typed,ground] using (wf.2 c hc).2 a hm,?_⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    cases t with
    | const x =>
      exact h.1 (List.mem_append_right _ (List.mem_filterMap.mpr ⟨Term.const x,
        List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨a,hm,ht⟩⟩,rfl⟩))
    | var v =>
      obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp
        ((wf.2 c hc).1 v (List.mem_flatMap.mpr ⟨a,ha,ht⟩))
      exact (h.2 _ (hp b hb)).2 _ (List.mem_map_of_mem hv)
  simp only [Clause.instantiate,List.forall_mem_map]
  exact ⟨good _ List.mem_cons_self,fun b hb => h.2 _ (hp b hb),
    fun b hb => good b (List.mem_cons_of_mem _ hb)⟩

def Closed (P : Schema) (db A : List Fact) :=
  ∀ r ∈ instances P db A, r.head ∈ A

theorem instances_mono {P : Schema} {db A B : List Fact} (wf : WF P db) (sub : A ⊆ B) :
    instances P db A ⊆ instances P db B := by
  intro r hr
  rw [mem_instances_iff wf] at *
  exact hr.imp id fun ⟨c,hc,e,hp,eq⟩ => ⟨c,hc,e,fun a ha => sub (hp a ha),eq⟩

theorem pos_mem {P : Schema} {db A : List Fact} (wf : WF P db)
    {r : Instance} (hr : r ∈ instances P db A) : ∀ f ∈ r.pos, f ∈ A := by
  rcases (mem_instances_iff wf _).mp hr with ⟨_,_,rfl⟩|⟨c,hc,e,hp,rfl⟩
  · simp
  · exact List.forall_mem_map.mpr hp

theorem restrict_instances {P : Schema} {db A B : List Fact} (wf : WF P db)
    {r : Instance} (hr : r ∈ instances P db B) (hp : ∀ f ∈ r.pos, f ∈ A) :
    r ∈ instances P db A := by
  rw [mem_instances_iff wf] at hr ⊢
  rcases hr with h|⟨c,hc,e,_,rfl⟩
  · exact .inl h
  · exact .inr ⟨c,hc,e,List.forall_mem_map.mp hp,rfl⟩

private theorem grow {A B : List Fact} (nd : A.Nodup) (sub : A ⊆ B) {f : Fact}
    (hf : f ∈ B) (ha : f ∉ A) : A.length < B.length :=
  (List.nodup_cons.mpr ⟨ha,nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hf,sub⟩)

def step (P : Schema) (db A : List Fact) :=
  canon (A ++ (instances P db A).map Instance.head)

def loop (P : Schema) (db : List Fact) : Nat → List Fact → List Fact
  | 0, A => A
  | k+1, A =>
    let B := step P db A
    if B.length ≤ A.length then A else loop P db k B

def envelope (P : Schema) (db : List Fact) :=
  loop P db (capacity P (adom P db).length) (canon db)

structure Least (P : Schema) (db A : List Fact) : Prop where
  ordered : Ordered A
  within : Within P db A (adom P db)
  closed : Closed P db A
  least : ∀ B, Closed P db B → A ⊆ B

theorem envelope_least {P : Schema} {db : List Fact} (wf : WF P db) :
    Least P db (envelope P db) := by
  have sub : constants P db ⊆ adom P db := by
    intro x hx; simpa [adom,TreeMap.mem_ofList,List.zipIdx_map_fst]
  suffices ∀ k A, Ordered A → Within P db A (adom P db) →
      (∀ B, Closed P db B → A ⊆ B) → capacity P (adom P db).length ≤ A.length + k →
      Least P db (loop P db k A) by
    refine this _ _ (ordered_canon _) ⟨sub,?_⟩ ?_ (by omega)
    · intro f hf
      have hm := mem_canon.mp hf
      exact ⟨wf.1 f hm,fun x hx => sub (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨f,hm,hx⟩))⟩
    · intro B hb f hf
      exact hb ⟨f,[],[]⟩ ((mem_instances_iff wf _).mpr (.inl ⟨_,mem_canon.mp hf,rfl⟩))
  intro k
  induction k with
  | zero =>
    intro A ho hw hl hk
    refine ⟨ho,hw,?_,hl⟩
    intro r hr
    apply Classical.byContradiction
    intro hn
    have h := grow ho.nodup (B := allFacts P (adom P db))
      (fun _ ha => mem_allFacts.mpr (hw.2 _ ha))
      (mem_allFacts.mpr (within_instances wf hw hr).1) hn
    rw [capacity_eq] at hk
    omega
  | succ k ih =>
    intro A ho hw hl hk
    have inc : A ⊆ step P db A := fun _ ha => mem_canon.mpr (List.mem_append_left _ ha)
    rw [loop]
    dsimp only
    split
    · rename_i h
      refine ⟨ho,hw,?_,hl⟩
      intro r hr
      exact Classical.byContradiction fun hn => Nat.not_lt_of_ge h (grow ho.nodup inc
        (mem_canon.mpr (List.mem_append_right _ (List.mem_map_of_mem hr))) hn)
    · refine ih _ (ordered_canon _) ⟨sub,?_⟩ ?_ (by omega)
      · intro f hf
        rcases List.mem_append.mp (mem_canon.mp hf) with h|h
        · exact hw.2 f h
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
          exact (within_instances wf hw hr).1
      · intro B hb f hf
        rcases List.mem_append.mp (mem_canon.mp hf) with h|h
        · exact hl B hb h
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
          exact hb _ (instances_mono wf (hl B hb) hr)

/-- Missing negative facts are false. Missing heads or positive facts
instead get the invalid index n, rejected by the rule scan. -/
@[inline] def encode (idx : Fact → Nat) (n : Nat) (r : Instance) : GroundRule :=
  ⟨idx r.head, r.pos.map idx, (r.neg.map idx).filter (· < n)⟩

def activeProgram (P : Schema) (db A : List Fact) : GroundProgram :=
  ⟨A.length,(instances P db A).map (encode (number A) A.length)⟩

/-! Compiled indexing. The hash table refines the balanced search tree
on every input, even with duplicate rows. It is constructed once. -/
def numberRows : List Fact → Nat → HashMap Fact Nat → HashMap Fact Nat
  | [], _, m => m
  | f :: fs, i, m => numberRows fs (i+1) (m.insert f i)

theorem numberRows_lookup (A : List Fact) (k : Fact) :
    findFact A k = (numberRows A 0 (HashMap.emptyWithCapacity A.length))[k]? := by
  unfold findFact
  rw [TreeMap.Equiv.getElem?_eq TreeMap.ofList_equiv_foldl]
  suffices ∀ (i : Nat) (t : TreeMap Fact Nat) (h : HashMap Fact Nat), t[k]? = h[k]? →
      ((A.zipIdx i).foldl (fun m p => m.insert p.1 p.2) t)[k]? =
      (numberRows A i h)[k]? from this _ _ _ (by simp)
  induction A with
  | nil => exact fun _ _ _ h => h
  | cons x xs ih =>
    intro i t h e
    simp only [List.zipIdx_cons,List.foldl_cons,numberRows]
    apply ih
    simp [TreeMap.getElem?_insert, HashMap.getElem?_insert, e, beq_iff_eq]

/-- A composition of binary relations needs one relation scan and one
bound-column probe. For arbitrary clauses keep both access paths. -/
def requested (column : Bool) (c : Clause) : List Nat :=
  match c.pos with
  | [⟨b,[.var u,.var v]⟩,⟨d,[.var v',.var w]⟩] =>
    if u != v && v == v' && w != u && w != v then [if column then d else b]
    else c.pos.map (·.rel)
  | _ => c.pos.map (·.rel)

def mask (n : Nat) (xs : List Nat) :=
  xs.foldl (fun m i => m.setIfInBounds i true) (Array.replicate n false)

private theorem mask_mem (n : Nat) (xs : List Nat) {i : Nat} (hi : i ∈ xs) :
    (mask n xs).getD i true = true := by
  suffices ∀ m : Array Bool, i ∈ xs ∨ m.getD i true = true →
      (xs.foldl (fun m i => m.setIfInBounds i true) m).getD i true = true from
    this _ (.inl hi)
  clear hi
  induction xs with
  | nil => exact fun _ h => h.resolve_left (by simp)
  | cons x xs ih =>
    intro m h
    rw [List.foldl_cons]
    apply ih
    by_cases he : x = i
    · subst x
      right
      by_cases b : i < m.size <;> simp [Array.getD_eq_getD_getElem?,b]
    · simpa [Array.getD_eq_getD_getElem?,he,Ne.symm he] using h

@[inline] def restricted (cap : Nat) (ks : Array Bool) (key : Fact → Key) (A : List Fact) :=
  A.foldl (fun m f => if ks.getD f.1 true then add m (key f) f else m)
    (HashMap.emptyWithCapacity cap : Buckets)

private theorem restricted_get (cap : Nat) (ks : Array Bool) (key : Fact → Key)
    (hk : ∀ f, (key f).1 = f.1) (A : List Fact) (r : Nat) (x : Option Nat)
    (h : ks.getD r true = true) :
    (restricted cap ks key A)[(r,x)]? = (index key A)[(r,x)]? := by
  suffices ∀ m t : Buckets, m[(r,x)]? = t[(r,x)]? →
      (A.foldl (fun m f => if ks.getD f.1 true then add m (key f) f else m) m)[(r,x)]? =
      (A.foldl (fun m f => add m (key f) f) t)[(r,x)]? from this _ _ (by simp)
  induction A with
  | nil => exact fun _ _ e => e
  | cons a as ih =>
    intro m t e
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    by_cases he : key a = (r,x)
    · have ha : a.1 = r := (hk a).symm.trans (congrArg Prod.fst he)
      simp [add,ha,h,he,e]
    · split <;> simp [add,HashMap.getElem?_insert,he,e,beq_iff_eq]

def enabled (P : Schema) (column : Bool) :=
  mask P.arity.length (P.clauses.flatMap (requested column))

private theorem enabled_mem {P : Schema} {c : Clause} (hc : c ∈ P.clauses)
    (column : Bool) {r : Nat} (hr : r ∈ requested column c) :
    (enabled P column).getD r true = true :=
  mask_mem _ _ (List.mem_flatMap.mpr ⟨c,hc,hr⟩)

@[inline] def valueAt (idx : Fact → Nat) (e : Nat → Nat) (a : Atom) : Nat :=
  idx (a.rel, match a.args with
    | [x, y] => [x.eval e, y.eval e]
    | ts => ts.map (Term.eval e))

/-- Fuse the join and substitution for B(u,v), D(v,w) with three distinct
variables. The head and negative literals remain unrestricted. The general
branch handles every other body, including repeated variables. -/
@[inline] def plan (rel col : Buckets) (idx : Fact → Nat) (n : Nat) (c : Clause) :=
  let general := fun _ : Unit =>
    (join rel col c.pos (fun _ => none)).map fun s => encode idx n (c.instantiate (total s))
  match c.pos with
  | [⟨b,[.var u, .var v]⟩, ⟨d,[.var v', .var w]⟩] =>
    if u != v && v == v' && w != u && w != v then
      (rel[(b,(none : Option Nat))]?.getD []).flatMap fun (f : Fact) =>
        match f.2 with
        | [x,y] =>
          (col[(d,some y)]?.getD []).filterMap fun (g : Fact) =>
            match g.2 with
            | [y',z] =>
              if y' == y then
                let e := fun i => if i == w then z else if i == v then y else if i == u then x else 0
                let neg := c.neg.filterMap fun a =>
                  let j := valueAt idx e a
                  if j < n then some j else none
                some (GroundRule.mk (valueAt idx e c.head) [idx (b,f.2),idx (d,g.2)] neg)
              else none
            | _ => none
        | _ => []
    else general ()
  | _ => general ()

private theorem valueAt_eq (idx : Fact → Nat) (e : Nat → Nat) (a : Atom) :
    valueAt idx e a = idx (ground a e) := by
  unfold valueAt ground
  split <;> simp_all

private theorem filterMap_flat {α β : Type} (xs : List α) (f : α → Option β) :
    xs.filterMap f = xs.flatMap (fun x => (f x).toList) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : f a <;> simp [h,ih]

private theorem emit_neg (idx : Fact → Nat) (n : Nat) (e : Nat → Nat) (ns : List Atom) :
    ns.filterMap (fun a => let j := valueAt idx e a; if j < n then some j else none) =
    ((ns.map (ground · e)).map idx).filter (· < n) := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons,List.map_cons,List.filter_cons,valueAt_eq]
    by_cases h : idx (ground a e) < n <;> simp [h,valueAt_eq] at * <;> exact ih

theorem plan_eq (rel col : Buckets) (idx : Fact → Nat) (n : Nat) (c : Clause) :
    plan rel col idx n c =
    (join rel col c.pos (fun _ => none)).map fun s => encode idx n (c.instantiate (total s)) := by
  rcases c with ⟨a,ps,ns⟩
  simp only [plan]
  split
  · rename_i b u v d v' w
    split
    · rename_i h
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
      obtain ⟨⟨⟨huv,rfl⟩,hwu⟩,hwv⟩ := h
      simp only [join,choices,first,List.map_flatMap]
      congr 1
      funext f
      rcases f with ⟨_,_|⟨x,_|⟨y,_|zs⟩⟩⟩
      all_goals simp only [bindArgs,Option.getD_none,↓reduceIte,Ne.symm huv,
        List.map_nil] <;> try rfl
      rw [filterMap_flat,List.map_flatMap]
      congr 1
      funext g
      rcases g with ⟨_,_|⟨y',_|⟨z,_|zs⟩⟩⟩
      all_goals simp only [bindArgs,Option.getD_none,↓reduceIte,hwu,hwv,Option.getD_some,
        List.map_nil] <;> try rfl
      all_goals by_cases h : y' = y
      all_goals simp [h, Ne.symm] <;> try rfl
      rw [emit_neg]
      have eval : total (fun i => if i = w then some z else if i = v then some y else
          if i = v then some y else if i = u then some x else none) =
          (fun i => if i = w then z else if i = v then y else if i = u then x else 0) := by
        funext i
        unfold total
        by_cases hw : i = w <;> by_cases hv : i = v <;> by_cases hu : i = u <;>
          simp [hw,hv,hu,Ne.symm hwv,Ne.symm hwu,huv]
      simp [huv,Ne.symm hwu,Ne.symm hwv,valueAt_eq,encode,Clause.instantiate,
        ground,eval,Term.eval]
    · rfl
  · rfl

private theorem join_restrict (A : List Fact) (ks : Bool → Array Bool)
    (ps : List Atom) (s : Env)
    (h : ∀ k r, r ∈ ps.map (·.rel) → (ks k).getD r true = true) :
    join (restricted 0 (ks false) relKey A) (restricted A.length (ks true) colKey A) ps s =
      matchPos A ps s := by
  unfold matchPos
  induction ps generalizing s with
  | nil => rfl
  | cons a ps ih =>
    have aux (k) := h k a.rel (by simp)
    have ht := ih (h := fun k r hr => h k r (by simp [hr]))
    simp only [join,choices,ht,restricted_get 0 _ relKey (fun _ => rfl) _ _ _ (aux false),
      restricted_get A.length _ colKey (fun _ => rfl) _ _ _ (aux true)]

private theorem plan_restrict (A : List Fact) (ks : Bool → Array Bool)
    (idx : Fact → Nat) (c : Clause)
    (h : ∀ k r, r ∈ requested k c → (ks k).getD r true = true) :
    plan (restricted 0 (ks false) relKey A) (restricted A.length (ks true) colKey A)
        idx A.length c =
      plan (index relKey A) (index colKey A) idx A.length c := by
  rcases c with ⟨a,ps,ns⟩
  simp only [plan,requested] at h ⊢
  split at *
  · rename_i b u v d v' w
    split at *
    · rename_i hp
      simp only [ite_eq_left hp]
      have hb := h false b (by simp)
      have hd := h true d (by simp)
      simp only [restricted_get 0 _ relKey (fun _ => rfl) _ _ _ hb,
        restricted_get A.length _ colKey (fun _ => rfl) _ _ _ hd]
    · rename_i hp
      simp only [ite_eq_right hp]
      rw [join_restrict A ks _ _ h]; rfl
  · rw [join_restrict A ks _ _ h]; rfl

def indexedProgram (P : Schema) (db A : List Fact) : GroundProgram :=
  let n := A.length
  let ids := numberRows A 0 (HashMap.emptyWithCapacity n)
  let idx := fun f : Fact => ids[f]?.getD n
  let rel := restricted 0 (enabled P false) relKey A
  let col := restricted n (enabled P true) colKey A
  ⟨n,db.map (fun f => ⟨idx f,[],[]⟩) ++ P.clauses.flatMap (plan rel col idx n)⟩

@[csimp] theorem activeProgram_indexed : activeProgram = indexedProgram := by
  funext P db A
  simp only [indexedProgram,activeProgram,instances,number,numberRows_lookup,List.map_append,List.map_map,
    List.map_flatMap,Function.comp_def]
  congr 2
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro c hc
  rw [plan_restrict A (enabled P) _ c (fun k _ hr => enabled_mem hc k hr),plan_eq]
  rfl

/-- On the complete base every positive join is over all tuples of its
relation. No absent negative literal is erased (see full_grounding_iff below). -/
def groundProgram (P : Schema) (db : List Fact) (N : Nat) :=
  activeProgram P db (herbrand P N)

theorem range_iff {P : Schema} {db A : List Fact} (wf : WF P db) (nd : A.Nodup) :
    InRange (activeProgram P db A) ↔ Closed P db A := by
  simp only [InRange,activeProgram,List.forall_mem_map,encode,List.forall_mem_filter,
    decide_eq_true_eq,lt_iff nd,Closed]
  exact ⟨fun h r hr => (h r hr).1,fun h r hr => ⟨h r hr,pos_mem wf hr,by simp⟩⟩

private theorem full_inside {P : Schema} {db : List Fact} {N : Nat}
    (hc : ∀ x ∈ constants P db, x < N) : Within P db (herbrand P N) (List.range N) :=
  ⟨fun x hx => List.mem_range.mpr (hc x hx),fun _ hf => mem_allFacts.mp (mem_canon.mp hf)⟩

private theorem full_rule {P : Schema} {db : List Fact} {N : Nat}
    (wf : WF P db) (hc : ∀ x ∈ constants P db, x < N) {r : Instance}
    (hr : r ∈ instances P db (herbrand P N)) :
    r.head ∈ herbrand P N ∧ (∀ f ∈ r.pos, f ∈ herbrand P N) ∧
      ∀ f ∈ r.neg, f ∈ herbrand P N := by
  obtain ⟨hh,hp,hn⟩ := within_instances wf (full_inside hc) hr
  exact ⟨mem_canon.mpr (mem_allFacts.mpr hh),pos_mem wf hr,
    fun f hf => mem_canon.mpr (mem_allFacts.mpr (hn f hf))⟩

theorem full_range {P : Schema} {db : List Fact} {N : Nat}
    (wf : WF P db) (hc : ∀ x ∈ constants P db, x < N) : InRange (groundProgram P db N) :=
  (range_iff wf (ordered_canon _).nodup).mpr fun _ hr => (full_rule wf hc hr).1

/-- Full-grounding interface. Every substitution over the domain is
present, including all substitutions of variables local to positive joins. -/
theorem full_substitutions {P : Schema} {db : List Fact} {N : Nat}
    (wf : WF P db) (hc : ∀ x ∈ constants P db, x < N) {c : Clause} (hm : c ∈ P.clauses)
    (e : Nat → Nat) (he : ∀ v, Term.var v ∈ c.terms → e v < N) :
    c.instantiate e ∈ instances P db (herbrand P N) := by
  refine (mem_instances_iff wf _).mpr (.inr ⟨_,hm,e,?_,rfl⟩)
  intro b hb
  have ha : b ∈ c.head :: c.pos ++ c.neg := by simp [hb]
  refine mem_canon.mpr (mem_allFacts.mpr ⟨by simpa [typed,ground] using (wf.2 c hm).2 b ha,?_⟩)
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have ht' : t ∈ c.terms := List.mem_flatMap.mpr ⟨b,ha,ht⟩
  apply List.mem_range.mpr
  cases t with
  | var v => exact he v ht'
  | const x => exact hc x (List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨Term.const x,List.mem_flatMap.mpr ⟨c,hm,ht'⟩,rfl⟩))


/-- The specification as a conventional grounding. This form neither
mentions joins nor drops any negative atom. The range guard is on the
variables that occur, so a variable-free clause works even for N = 0. -/
def indexedRule (H : List Fact) (r : Instance) : GroundRule :=
  ⟨H.idxOf r.head, r.pos.map (H.idxOf ·), r.neg.map (H.idxOf ·)⟩

theorem full_grounding_iff {P : Schema} {db : List Fact} {N : Nat}
    (wf : WF P db) (hc : ∀ x ∈ constants P db, x < N) (r : GroundRule) :
    r ∈ (groundProgram P db N).rules ↔
      (∃ f ∈ db, indexedRule (herbrand P N) ⟨f,[],[]⟩ = r) ∨
      ∃ c ∈ P.clauses, ∃ e : Nat → Nat, (∀ v, Term.var v ∈ c.terms → e v < N) ∧
        indexedRule (herbrand P N) (c.instantiate e) = r := by
  let H := herbrand P N
  have nd : H.Nodup := (ordered_canon _).nodup
  have agree (q : Instance) (hq : q ∈ instances P db H) :
      encode (number H) H.length q = indexedRule H q := by
    have keep : (q.neg.map (number H)).filter (· < H.length) = q.neg.map (number H) := by
      apply List.filter_eq_self.mpr
      intro i hi
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
      exact decide_eq_true ((lt_iff nd f).mpr ((full_rule wf hc hq).2.2 f hf))
    unfold encode indexedRule
    rw [keep,funext (number_eq nd)]
  change r ∈ (instances P db H).map (encode (number H) H.length) ↔ _
  rw [List.map_congr_left agree,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hh,hp,hn⟩ := full_rule wf hc hq
    rcases (mem_instances_iff wf _).mp hq with ⟨x,hx,rfl⟩|⟨c,hm,e,_,rfl⟩
    · exact .inl ⟨x,hx,rfl⟩
    refine .inr ⟨c,hm,e,?_,rfl⟩
    intro v hv
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp hv
    have hg : ground a e ∈ H := by
      simp only [List.mem_cons,List.mem_append] at ha
      rcases ha with (rfl | h) | h
      · exact hh
      · exact hp _ (List.mem_map_of_mem h)
      · exact hn _ (List.mem_map_of_mem h)
    exact List.mem_range.mp ((full_inside hc).2 _ hg |>.2 _ (List.mem_map_of_mem ht))
  · rintro (⟨f,hf,rfl⟩|⟨c,hm,e,he,rfl⟩)
    · exact ⟨_,(mem_instances_iff wf _).mpr (.inl ⟨_,hf,rfl⟩),rfl⟩
    · exact ⟨_,full_substitutions wf hc hm e he,rfl⟩

/-! The fast proposal uses fewer than 2^32 active facts. A wider
column is needed for unconditional completeness on arbitrary finite inputs.
Stored levels are always zero based. The shift belongs to the embedding. -/
inductive Ranks where
  | packed (words : Levels)
  | wide (words : Array Nat)
  deriving Repr, DecidableEq

instance : Coe Levels Ranks := ⟨Ranks.packed⟩
def Ranks.size : Ranks → Nat
  | .packed w => w.size
  | .wide w => w.size
@[inline] def Ranks.read : Ranks → Nat → Nat
  | .packed w => readLevel w
  | .wide w => fun i => w.getD i 0

@[inline] def admissible (n : Nat) (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) : Bool :=
  decide (r.head < n) && r.pos.all (· < n) && r.neg.all (· < n) &&
  (!(r.pos.all t && r.neg.all f) || t r.head) &&
  (!f r.head || (r.pos.any (fun b => f b && decide (k b ≤ k r.head)) ||
    r.neg.any (fun c => t c && decide (k c < k r.head))))

@[inline] def support (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) : Bool :=
  if t r.head then
    r.pos.all (fun b => t b && decide (k b < k r.head)) &&
    r.neg.all (fun c => f c && decide (k c < k r.head))
  else
    r.neg.all (fun c => !t c) &&
    r.pos.all (fun b => !f b && decide (k b < k r.head))

@[inline] def marks (p : GroundRule → Bool) (rs : List GroundRule) (s : Array Bool) :=
  rs.foldl (fun m r => if p r then m.setIfInBounds r.head true else m) s

theorem marks_iff (p : GroundRule → Bool) (rs : List GroundRule) (s : Array Bool)
    (i : Nat) (hi : i < s.size) :
    (marks p rs s).getD i false = true ↔
      s.getD i false = true ∨ ∃ r ∈ rs, r.head = i ∧ p r = true := by
  induction rs generalizing s with
  | nil => simp [marks]
  | cons r rs ih =>
    unfold marks at *
    rw [List.foldl_cons,ih _ (by split <;> simpa)]
    by_cases h : p r
    · by_cases he : r.head = i
      · simp [h,he,Array.getD_eq_getD_getElem?,hi]
      · simp [h,Array.getD_eq_getD_getElem?,he]
    · simp [h]

def checkCore (G : GroundProgram) (v : Values) (k : Ranks) :=
  let t := flatT v
  let f := flatF v
  decide (v.size = G.numAtoms ∧ k.size = G.numAtoms) &&
  G.rules.all (admissible G.numAtoms t f k.read) &&
  (let m := marks (support t f k.read) G.rules (Array.replicate G.numAtoms false)
   allN G.numAtoms fun i => decide ((v.getD i 0).toNat < 3 ∧ k.read i < G.numAtoms) &&
     (f i || m.getD i false))

theorem checkCore_iff (G : GroundProgram) (v : Values) (k : Ranks) :
    checkCore G v k = true ↔ InRange G ∧ v.size = G.numAtoms ∧ k.size = G.numAtoms ∧
    (∀ i, i < G.numAtoms → (v.getD i 0).toNat < 3) ∧
    SingleRankCert G (flatT v) (flatF v) k.read := by
  have ma (i : Nat) (hi : i < G.numAtoms) :
      (marks (support (flatT v) (flatF v) k.read) G.rules
        (Array.replicate G.numAtoms false)).getD i false = true ↔
      ∃ r ∈ G.rules, r.head = i ∧ support (flatT v) (flatF v) k.read r = true := by
    rw [marks_iff _ _ _ _ (by simpa)]
    simp [Array.getD_eq_getD_getElem?,hi]
  have rule (r : GroundRule) : admissible G.numAtoms (flatT v) (flatF v) k.read r = true ↔
      (r.head < G.numAtoms ∧ (∀ b ∈ r.pos, b < G.numAtoms) ∧ (∀ c ∈ r.neg, c < G.numAtoms)) ∧
      ((∀ b ∈ r.pos, flatT v b = true) → (∀ c ∈ r.neg, flatF v c = true) → flatT v r.head = true) ∧
      (flatF v r.head = true → (∃ b ∈ r.pos, flatF v b = true ∧ k.read b ≤ k.read r.head) ∨
        (∃ c ∈ r.neg, flatT v c = true ∧ k.read c < k.read r.head)) := by
    simp only [admissible,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
    grind
  simp only [checkCore,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,rule,
    allN_iff,Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨hv,hk⟩,rs⟩,atms⟩
    have bound (i : Nat) (h : ¬ i < G.numAtoms) : v.getD i 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (show v.size ≤ i by omega)]
    have bt (i : Nat) (ht : flatT v i = true) : i < G.numAtoms := by
      apply Classical.byContradiction; intro h; simp [flatT,bound i h] at ht
    have bf (i : Nat) (hf : flatF v i = true) : i < G.numAtoms := by
      apply Classical.byContradiction; intro h; simp [flatF,bound i h] at hf
    have dis (i : Nat) : ¬(flatT v i = true ∧ flatF v i = true) := by simp [flatT,flatF]; grind
    refine ⟨fun r hr => (rs r hr).1,hv,hk,fun i hi => (atms i hi).1.1,
      ⟨⟨bt,bf,fun i _ => dis i,fun i hi => (atms i hi).1.2,fun r hr => (rs r hr).2.1,?_,?_⟩,?_⟩⟩
    · intro i ht
      have hi := bt i ht
      obtain ⟨r,hr,he,hs⟩ := (ma i hi).mp ((atms i hi).2.resolve_left fun hf => dis i ⟨ht,hf⟩)
      exact ⟨r,hr,he,by simpa [support,he,ht] using hs⟩
    · rintro i hf r hr rfl; exact (rs r hr).2.2 hf
    · intro i hi ht hf
      obtain ⟨r,hr,he,hs⟩ := (ma i hi).mp ((atms i hi).2.resolve_left (by simp [hf]))
      exact ⟨r,hr,he,by simpa [support,he,ht] using hs⟩
  · rintro ⟨hr,hv,hk,hc,cert⟩
    refine ⟨⟨⟨hv,hk⟩,fun r h => ⟨hr r h,cert.closed_t r h,fun hf =>
      cert.f_unfounded _ hf r h rfl⟩⟩,fun i hi => ⟨⟨hc i hi,cert.bounded_rank i hi⟩,?_⟩⟩
    cases hf : flatF v i with
    | true => exact .inl rfl
    | false =>
      apply Or.inr
      apply (ma i hi).mpr
      cases ht : flatT v i with
      | true =>
        obtain ⟨r,h,he,hs⟩ := cert.t_rank i ht
        exact ⟨r,h,he,by simpa [support,he,ht] using hs⟩
      | false =>
        obtain ⟨r,h,he,hs⟩ := cert.u_rank i hi ht hf
        exact ⟨r,h,he,by simpa [support,he,ht] using hs⟩

def checkNonGroundSingle (P : Schema) (db : List Fact) (A : Array Fact)
    (v : Values) (k : Ranks) : Bool :=
  valid P db && sorted A.toList &&
    A.toList.all (fun f => P.arity[f.1]? == some f.2.length) &&
    checkCore (activeProgram P db A.toList) v k

theorem check_iff (P : Schema) (db : List Fact) (A : Array Fact) (v : Values) (k : Ranks) :
    checkNonGroundSingle P db A v k = true ↔
    ((WF P db ∧ Ordered A.toList) ∧ ∀ f ∈ A.toList, typed P f) ∧
    checkCore (activeProgram P db A.toList) v k = true := by
  simp only [checkNonGroundSingle,Bool.and_eq_true,valid_iff,sorted_iff,List.all_eq_true,
    typed,beq_iff_eq]

structure Answer where
  table : Array Fact
  vals : Values
  ranks : Ranks
  deriving Repr

/-- The proposal may fail for any reason, including overflow of a CSR
offset. The independent scan always uses the original Nat-indexed rules. -/
def propose (G : GroundProgram) : Option (Values × Ranks) :=
  if G.numAtoms < 2^32 ∧ G.rules.length < 2^32 ∧
      ((G.rules.map fun r => r.pos.length + r.neg.length).sum < 2^32) then
    (solveAndCertify (FlatProgram.ofGround G)).map fun x => (x.1,.packed x.2)
  else none

def fallback (G : GroundProgram) : Values × Ranks :=
  (referenceValues G,.wide (Array.ofFn fun i : Fin G.numAtoms => modelRank G i))

def certify (G : GroundProgram) : Values × Ranks :=
  match propose G with
  | some (v,k) => if checkCore G v k then (v,k) else fallback G
  | none => fallback G

theorem fallback_ok {G : GroundProgram} (hr : InRange G) :
    checkCore G (fallback G).1 (fallback G).2 = true := by
  let v := referenceValues G
  have ht : flatT v = wfsT G := by
    funext i
    by_cases hi : i < G.numAtoms
    · cases h : wfsT G i <;> cases h' : wfsF G i <;>
        simp [flatT,v,referenceValues,Array.getD_eq_getD_getElem?,hi,h,h']
    · have e := Bool.eq_false_iff.mpr fun h => hi (wfs_bounded_T G h)
      simp [flatT,v,referenceValues,Array.getD_eq_getD_getElem?,hi,e]
  have hf : flatF v = wfsF G := by
    funext i
    by_cases hi : i < G.numAtoms
    · have hd := wfs_disjoint G i
      cases h : wfsT G i <;> cases h' : wfsF G i <;>
        simp [flatF,v,referenceValues,Array.getD_eq_getD_getElem?,hi,h,h'] at *
    · have e := Bool.eq_false_iff.mpr fun h => hi (wfs_bounded_F G h)
      simp [flatF,v,referenceValues,Array.getD_eq_getD_getElem?,hi,e]
  apply (checkCore_iff ..).mpr
  refine ⟨hr,by simp [fallback,referenceValues],by simp [fallback,Ranks.size],?_,?_⟩
  · intro i hi
    simp [fallback,referenceValues,Array.getD_eq_getD_getElem?,hi]
    split <;> first | decide | split <;> decide
  · change SingleRankCert G (flatT v) (flatF v) _
    rw [ht,hf]
    have get (i : Nat) (hi : i < G.numAtoms) : (fallback G).2.read i = modelRank G i := by
      simp [fallback,Ranks.read,Array.getD_eq_getD_getElem?,hi]
    have c := modelRank_spec hr
    refine ⟨⟨c.bounded_t,c.bounded_f,c.disjoint,fun i hi => by rw [get i hi]; exact c.bounded_rank _ hi,
      c.closed_t,?_,?_⟩,?_⟩
    · intro i ti
      obtain ⟨r,h,he,hp,hn⟩ := c.t_rank i ti
      rw [get i (c.bounded_t i ti)]
      refine ⟨r,h,he,fun b hb => ?_,fun b hb => ?_⟩
      · rw [get _ ((hr r h).2.1 b hb)]; exact hp b hb
      · rw [get _ ((hr r h).2.2 b hb)]; exact hn b hb
    · intro i fi r h he
      rw [get i (c.bounded_f i fi)]
      rcases c.f_unfounded i fi r h he with ⟨b,hb,fb,le⟩|⟨b,hb,tb,lt⟩
      · exact .inl ⟨b,hb,fb,by rwa [get _ ((hr r h).2.1 b hb)]⟩
      · exact .inr ⟨b,hb,tb,by rwa [get _ ((hr r h).2.2 b hb)]⟩
    · intro i hi ti fi
      obtain ⟨r,h,he,hn,hp⟩ := c.u_rank i hi ti fi
      rw [get i hi]
      refine ⟨r,h,he,hn,fun b hb => ?_⟩
      rw [get _ ((hr r h).2.1 b hb)]; exact hp b hb

theorem certify_ok {G : GroundProgram} (hr : InRange G) :
    checkCore G (certify G).1 (certify G).2 = true := by
  unfold certify
  split
  · split
    · assumption
    · exact fallback_ok hr
  · exact fallback_ok hr

def solveNonGroundAndCertify (P : Schema) (db : List Fact) : Option Answer :=
  if valid P db then
    let A := envelope P db
    let ans := certify (activeProgram P db A)
    some ⟨A.toArray,ans.1,ans.2⟩
  else none

theorem solver_complete {P : Schema} {db : List Fact} (wf : WF P db) :
    ∃ ans, solveNonGroundAndCertify P db = some ans ∧
      checkNonGroundSingle P db ans.table ans.vals ans.ranks = true ∧
      Least P db ans.table.toList := by
  rw [solveNonGroundAndCertify,(valid_iff _ _).mpr wf,ite_eq_left rfl]
  have h := envelope_least wf
  refine ⟨_,rfl,?_,by simpa using h⟩
  rw [check_iff]
  exact ⟨⟨⟨wf,h.ordered⟩,fun f hf => (h.within.2 f hf).1⟩,
    certify_ok ((range_iff wf h.ordered.nodup).mpr h.closed)⟩

theorem solver_none (P : Schema) (db : List Fact) :
    solveNonGroundAndCertify P db = none ↔ ¬ WF P db := by
  simp [solveNonGroundAndCertify,valid_iff]

/-! Reindexing into the full base. Only at this point does a domain
size enter. All missing facts have the same rank zero. -/
def extend {α : Type} (A : List Fact) (d : α) (v : Nat → α) (f : Fact) :=
  if f ∈ A then v (number A f) else d

def view {α : Type} (H : List Fact) (d : α) (v : Fact → α) (i : Nat) :=
  if hi : i < H.length then v H[i] else d

theorem view_get {α : Type} {H : List Fact} (nd : H.Nodup)
    (d : α) (v : Fact → α) {f : Fact} (hf : f ∈ H) : view H d v (number H f) = v f := by
  rw [view,dite_eq_left ((lt_iff nd f).mpr hf)]
  exact congrArg v (injective nd (List.getElem_mem _) hf (numbered nd _))

def shift (A H : List Fact) := if A.length < H.length then 1 else 0

def liftRanks (A H : List Fact) (k : Nat → Nat) :=
  view H 0 (extend A 0 (fun i => k i + shift A H))

def liftSet (A H : List Fact) (d : Bool) (s : AtomSet) :=
  view H false (extend A d s)

theorem shift_bound {A H : List Fact} (nd : A.Nodup) (sub : A ⊆ H) {i : Nat}
    (hi : i < A.length) : i + shift A H < H.length := by
  have := nd.length_le_of_subset sub
  unfold shift; split <;> omega

private theorem encode_mem {A : List Fact} {P : Schema} {db : List Fact} {r : Instance}
    (hr : r ∈ instances P db A) :
    encode (number A) A.length r ∈ (activeProgram P db A).rules := List.mem_map_of_mem hr

private theorem neg_mem {A : List Fact} (nd : A.Nodup) {r : Instance} {f : Fact}
    (hf : f ∈ r.neg) (ha : f ∈ A) : number A f ∈ (encode (number A) A.length r).neg :=
  List.mem_filter.mpr ⟨List.mem_map_of_mem hf,decide_eq_true ((lt_iff nd f).mpr ha)⟩

private theorem neg_cases {A : List Fact} (nd : A.Nodup) {r : Instance} {i : Nat}
    (hi : i ∈ (encode (number A) A.length r).neg) :
    ∃ f ∈ r.neg, f ∈ A ∧ number A f = i := by
  obtain ⟨hm,hlt⟩ := List.mem_filter.mp hi
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  exact ⟨f,hf,(lt_iff nd f).mp (of_decide_eq_true hlt),rfl⟩

theorem lift_certificate {P : Schema} {db A H : List Fact} {t f : AtomSet} {k : Nat → Nat}
    (wf : WF P db) (na : A.Nodup) (nh : H.Nodup) (sub : A ⊆ H)
    (ca : Closed P db A)
    (c : SingleRankCert (activeProgram P db A) t f k) :
    SingleRankCert (activeProgram P db H) (liftSet A H false t) (liftSet A H true f)
      (liftRanks A H k) := by
  let T := liftSet A H false t
  let F := liftSet A H true f
  let K := liftRanks A H k
  have te (x : Fact) (hx : x ∈ A) : T (number H x) = t (number A x) := by
    simp only [T,liftSet,view_get nh _ _ (sub hx),extend,ite_eq_left hx]
  have fe (x : Fact) (hx : x ∈ A) : F (number H x) = f (number A x) := by
    simp only [F,liftSet,view_get nh _ _ (sub hx),extend,ite_eq_left hx]
  have ke (x : Fact) (hx : x ∈ A) : K (number H x) = k (number A x) + shift A H := by
    simp only [K,liftRanks,view_get nh _ _ (sub hx),extend,ite_eq_left hx]
  have outside (x : Fact) (hx : x ∈ H) (ha : x ∉ A) :
      T (number H x) = false ∧ F (number H x) = true ∧ K (number H x) = 0 := by
    simp only [T,F,K,liftSet,liftRanks,view_get nh _ _ hx,extend,ite_eq_right ha,and_self]
  have bt (i : Nat) (hi : T i = true) : i < H.length := by
    by_cases h : i < H.length
    · exact h
    · simp [T,liftSet,view,h] at hi
  have bf (i : Nat) (hi : F i = true) : i < H.length := by
    by_cases h : i < H.length
    · exact h
    · simp [F,liftSet,view,h] at hi
  have reprA (i : Nat) (hi : i < H.length) (hs : T i = true ∨ F i = false) :
      ∃ x ∈ A, number H x = i := by
    have he := numbered nh hi
    refine ⟨H[i],?_,he⟩
    apply Classical.byContradiction
    intro ha
    have h := outside _ (List.getElem_mem hi) ha
    rw [he] at h
    grind
  have hm {r : Instance} (hr : r ∈ instances P db A) := instances_mono wf sub hr
  change SingleRankCert _ T F K
  refine ⟨⟨bt,bf,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi h
    obtain ⟨x,hx,rfl⟩ := reprA i hi (.inl h.1)
    rw [te x hx,fe x hx] at h
    exact c.disjoint _ ((lt_iff na _).mpr hx) h
  · intro i hi
    change i < H.length at hi
    change K i < H.length
    unfold K; rw [liftRanks,view,dite_eq_left hi,extend]
    split
    · rename_i h
      exact shift_bound na sub (c.bounded_rank _ ((lt_iff na _).mpr h))
    · omega
  · intro r hr hp hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have all (x : Fact) (hx : x ∈ q.pos) : x ∈ A := by
      apply Classical.byContradiction
      intro ha
      have h := hp _ (List.mem_map_of_mem hx)
      rw [(outside _ (pos_mem wf hq _ hx) ha).1] at h
      contradiction
    have haq := restrict_instances wf hq all
    change T (number H q.head) = true
    rw [te _ (ca _ haq)]
    apply c.closed_t _ (encode_mem haq)
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      rw [← te x (all x hx)]
      exact hp _ (List.mem_map_of_mem hx)
    · intro i hi
      obtain ⟨x,hx,ha,rfl⟩ := neg_cases na hi
      rw [← fe x ha]; exact hn _ (neg_mem nh hx (sub ha))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := reprA i (bt i hi) (.inl hi)
    rw [te x hx] at hi
    obtain ⟨r,hr,eq,hp,hn⟩ := c.t_rank _ hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have he := injective na (ca _ hq) hx eq
    refine ⟨_,encode_mem (hm hq),congrArg (number H) he,?_,?_⟩
    · intro i hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
      have ha := pos_mem wf hq b hb
      rw [te b ha,ke b ha,ke x hx]
      exact ⟨(hp _ (List.mem_map_of_mem hb)).1,
        Nat.add_lt_add_right (hp _ (List.mem_map_of_mem hb)).2 _⟩
    · intro i hi
      obtain ⟨b,hb,hh,rfl⟩ := neg_cases nh hi
      rw [ke x hx]
      by_cases ha : b ∈ A
      · rw [fe b ha,ke b ha]
        exact ⟨(hn _ (neg_mem na hb ha)).1,Nat.add_lt_add_right (hn _ (neg_mem na hb ha)).2 _⟩
      · obtain ⟨_,ef,ek⟩ := outside b hh ha
        exact ⟨ef,by rw [ek,shift,ite_eq_left (grow na sub hh ha)]; omega⟩
  · rintro i hi r hr rfl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    change F (number H q.head) = true at hi
    by_cases all : ∀ b ∈ q.pos, b ∈ A
    · have ha := restrict_instances wf hq all
      have hh := ca _ ha
      rw [fe _ hh] at hi
      rcases c.f_unfounded _ hi _ (encode_mem ha) rfl with ⟨i,hi,fi,le⟩|⟨i,hi,ti,lt⟩
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
        refine .inl ⟨number H b,List.mem_map_of_mem hb,?_,?_⟩
        · rwa [fe b (all b hb)]
        · change K _ ≤ K (number H q.head)
          rw [ke b (all b hb),ke _ hh]; exact Nat.add_le_add_right le _
      · obtain ⟨b,hb,hba,rfl⟩ := neg_cases na hi
        refine .inr ⟨_,neg_mem nh hb (sub hba),?_,?_⟩
        · rwa [te b hba]
        · change K _ < K (number H q.head)
          rw [ke b hba,ke _ hh]; exact Nat.add_lt_add_right lt _
    · obtain ⟨b,hb⟩ := Classical.not_forall.mp all
      obtain ⟨hb,hba⟩ := Classical.not_imp.mp hb
      have h := outside b (pos_mem wf hq b hb) hba
      exact .inl ⟨number H b,List.mem_map_of_mem hb,h.2.1,by rw [h.2.2]; exact Nat.zero_le _⟩
  · intro i hi ti fi
    obtain ⟨x,hx,rfl⟩ := reprA i hi (.inr fi)
    rw [te x hx] at ti
    rw [fe x hx] at fi
    obtain ⟨r,hr,eq,hn,hp⟩ := c.u_rank _ ((lt_iff na _).mpr hx) ti fi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have he := injective na (ca _ hq) hx eq
    refine ⟨_,encode_mem (hm hq),congrArg (number H) he,?_,?_⟩
    · intro i hi
      obtain ⟨b,hb,hh,rfl⟩ := neg_cases nh hi
      by_cases ha : b ∈ A
      · rw [te b ha]; exact hn _ (neg_mem na hb ha)
      · exact (outside b hh ha).1
    · intro i hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
      have ha := pos_mem wf hq b hb
      rw [fe b ha,ke b ha,ke x hx]
      exact ⟨(hp _ (List.mem_map_of_mem hb)).1,
        Nat.add_lt_add_right (hp _ (List.mem_map_of_mem hb)).2 _⟩

/-- A pair of true/false bits. Both zero means undefined. The total
extension convention for facts outside the signature or domain is false. -/
def reported (A : Array Fact) (v : Values) (x : Fact) : Bool × Bool :=
  (extend A.toList false (flatT v) x, extend A.toList true (flatF v) x)

def model (P : Schema) (db : List Fact) (N : Nat) (x : Fact) : Bool × Bool :=
  let G := groundProgram P db N
  let H := herbrand P N
  (extend H false (wfsT G) x,extend H true (wfsF G) x)

theorem check_sound {P : Schema} {db : List Fact} {A : Array Fact} {v : Values}
    {k : Ranks} {N : Nat} (ok : checkNonGroundSingle P db A v k = true)
    (cv : Covers P db A.toList N) :
    A.toList ⊆ herbrand P N ∧ reported A v = model P db N := by
  obtain ⟨⟨⟨wf,ho⟩,ht⟩,hc⟩ := (check_iff ..).mp ok
  obtain ⟨hr,_,_,_,c⟩ := (checkCore_iff ..).mp hc
  let H := herbrand P N
  have nh : H.Nodup := (ordered_canon _).nodup
  have sub : A.toList ⊆ H := fun x hx => mem_canon.mpr (mem_allFacts.mpr
    ⟨ht x hx,fun y hy => List.mem_range.mpr (cv.2 x hx y hy)⟩)
  have full := full_range wf cv.1
  have cert := lift_certificate wf ho.nodup nh sub ((range_iff wf ho.nodup).mp hr)
    c
  obtain ⟨t,f⟩ := (wfsSingleRank_iff full _ _).mp ⟨_,cert⟩
  refine ⟨sub,?_⟩
  funext x
  by_cases h : x ∈ H
  · have te := t (number H x)
    have fe := f (number H x)
    simp only [liftSet,view_get nh _ _ h] at te fe
    exact Prod.ext (te.trans (by simp only [model,extend,show x ∈ herbrand P N from h,↓reduceIte];rfl))
      (fe.trans (by simp only [model,extend,show x ∈ herbrand P N from h,↓reduceIte];rfl))
  · have ha : x ∉ A.toList := fun hx => h (sub hx)
    simp [reported,model,extend,ha,show x ∉ herbrand P N from h]

theorem least_covers {P : Schema} {db A : List Fact} {N : Nat} (hl : Least P db A)
    (hc : ∀ x ∈ constants P db, x < N) : Covers P db A N := by
  refine ⟨hc,fun f hf x hx => hc x ?_⟩
  simpa [adom,TreeMap.mem_ofList,List.zipIdx_map_fst] using (hl.within.2 f hf).2 x hx

theorem solver_sound {P : Schema} {db : List Fact} {ans : Answer}
    (h : solveNonGroundAndCertify P db = some ans) :
    checkNonGroundSingle P db ans.table ans.vals ans.ranks = true ∧
    Least P db ans.table.toList ∧
    ∀ N, (∀ x ∈ constants P db, x < N) → reported ans.table ans.vals = model P db N := by
  have wf : WF P db := Classical.byContradiction fun hn =>
    by have := h.symm.trans ((solver_none P db).mpr hn); contradiction
  obtain ⟨a,ha,ok,hl⟩ := solver_complete wf
  have := Option.some.inj (ha.symm.trans h)
  subst a
  exact ⟨ok,hl,fun _ hc => (check_sound ok (least_covers hl hc)).2⟩

theorem subHerbrand_exact {P : Schema} {db : List Fact} {N : Nat} (wf : WF P db)
    (hc : ∀ x ∈ constants P db, x < N) (s : Fact → Bool × Bool) :
    (∃ A v k, checkNonGroundSingle P db A v k = true ∧ Covers P db A.toList N ∧
      reported A v = s) ↔ s = model P db N := by
  constructor
  · rintro ⟨A,v,k,ok,h,rfl⟩
    exact (check_sound ok h).2
  · rintro rfl
    obtain ⟨ans,ha,ok,hl⟩ := solver_complete wf
    exact ⟨_,_,_,ok,least_covers hl hc,(solver_sound ha).2.2 N hc⟩

theorem domain_independent {P : Schema} {db : List Fact} {A : Array Fact} {v : Values}
    {k : Ranks} {M N : Nat} (ok : checkNonGroundSingle P db A v k = true)
    (hm : Covers P db A.toList M) (hn : Covers P db A.toList N) :
    model P db M = model P db N :=
  (check_sound ok hm).2.symm.trans (check_sound ok hn).2

#assert_std_axioms instances_indexed numberRows_lookup plan_eq activeProgram_indexed safe_iff valid_iff mem_matchPos_iff mem_instances_iff findFact_eq
  capacity_eq envelope_least full_range full_substitutions full_grounding_iff checkCore_iff fallback_ok certify_ok
  shift_bound lift_certificate check_sound solver_complete solver_none solver_sound
  subHerbrand_exact domain_independent

end Dsig.Logic.WfsNonGround
