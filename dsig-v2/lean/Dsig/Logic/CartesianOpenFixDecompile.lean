import Dsig.Logic.ParitySinglePerm
import Dsig.Logic.OpenFixDoubleCat

/-!
# From interval certificates to traced diagrams

Ranks are addresses. A subterm starting at a owns a half-open interval of
addresses. Its remaining forward references are ports for later states.
At a horizontal cut the right states themselves become the shared interface,
so gluing introduces no relay vertices. At a feedback cut the two copies of
the apex become one state. We prove equality of the edge relations, including
loops, as well as soundness for all plays.

The two imported certificates use opposite conventions for progress. The
permutation tests the *source* of a backwards jump. OpenFix tests the
*destination* of a non-decreasing step. We construct the latter ranks by
pasting and tracing, without identifying them with the parser's addresses.
-/

namespace Dsig.Logic.CartesianOpenFixDecompile
open Dsig.Logic.SimplicialNerveCocycle Dsig.Logic.ParitySinglePerm
open Dsig.Logic.OpenFixDoubleCat
set_option autoImplicit false

/-- Finite directed graph. Only addresses below n are vertices, as for
`Evaluation.csr`. Repeated destinations denote the same edge. -/
structure Graph where
  n : Nat
  pr : Nat → Nat
  adj : Nat → List Nat

inductive TracedFixTerm where
  | empty
  | atom (p : Nat) (forward : List Nat)
  | seq (l r : TracedFixTerm)
  | nuTrace (body : TracedFixTerm) (p : Nat) (back forward : List Nat)
  deriving Repr

namespace TracedFixTerm

def size : TracedFixTerm → Nat
  | .empty => 0
  | .atom .. => 1
  | .seq l r => l.size + r.size
  | .nuTrace t .. => t.size + 1

def row : TracedFixTerm → Nat → Nat × List Nat
  | .empty, _ => (0, [])
  | .atom p f, _ => (p, f)
  | .seq l r, i => if i < l.size then l.row i else r.row (i - l.size)
  | .nuTrace t p b f, i => if i < t.size then t.row i else (p, b ++ f)

def denoteGraph (t : TracedFixTerm) : Graph :=
  ⟨t.size, fun i => (t.row i).1, fun i => (t.row i).2⟩

def serial : TracedFixTerm → Nat → List Nat
  | .empty, _ => []
  | .atom .., a => [a]
  | .seq l r, a => l.serial a ++ r.serial (a + l.size)
  | .nuTrace t .., a => t.serial a ++ [a + t.size]

def flattenRanks (t : TracedFixTerm) := t.serial 0

theorem serial_eq (t : TracedFixTerm) (a : Nat) :
    t.serial a = List.range' a t.size := by
  induction t generalizing a with
  | empty | atom => rfl
  | seq l r il ir => rw [serial, il, ir, size, List.range'_append_1]
  | nuTrace t p b f ih => rw [serial, ih, size, List.range'_1_concat]

theorem flattenRanks_eq (t : TracedFixTerm) : t.flattenRanks = List.range t.size := by
  rw [flattenRanks, serial_eq, List.range_eq_range']
#assert_std_axioms serial_eq flattenRanks_eq

/-- Local typing permits unresolved forward references. A trace with no
returns is an ordinary extension by a singleton of either polarity. -/
def Typed : TracedFixTerm → Nat → Prop
  | .empty, _ => True
  | .atom _ f, a => ∀ v ∈ f, a < v
  | .seq l r, a => l.Typed a ∧ r.Typed (a + l.size)
  | .nuTrace t p b f, a =>
    t.Typed a ∧ (∀ i, i < t.size → (t.row i).1 ≤ p) ∧
    (∀ v ∈ b, a ≤ v ∧ v ≤ a + t.size) ∧
    (b ≠ [] → p % 2 = 0) ∧ (∀ v ∈ f, a + t.size < v)

def WellTyped (t : TracedFixTerm) := t.Typed 0 ∧
  ∀ i, i < t.size → ∀ v ∈ (t.row i).2, v < t.size

theorem scope {t : TracedFixTerm} {a : Nat} (h : t.Typed a) (i : Nat) (hi : i < t.size)
    (v : Nat) (hv : v ∈ (t.row i).2) : a ≤ v := by
  induction t generalizing a i with
  | empty => simp [size] at hi
  | atom => exact Nat.le_of_lt (h v hv)
  | seq l r il ir =>
    rw [row] at hv
    rw [size] at hi
    split at hv
    · exact il h.1 i (by assumption) hv
    · exact Nat.le_trans (Nat.le_add_right _ _) (ir h.2 _ (by omega) hv)
  | nuTrace t p b f ih =>
    rw [row] at hv
    split at hv
    · exact ih h.1 _ (by assumption) hv
    rcases List.mem_append.mp hv with u|u
    · exact (h.2.2.1 v u).1
    have := h.2.2.2.2 v u
    omega
#assert_std_axioms scope
end TracedFixTerm

open TracedFixTerm

/-! ## The parser. Frames hold a complete left subtree and an unclosed root.
Reducing one frame plugs the current tree into its right hole. -/

abbrev Edges := Nat → List Nat

def branch (A : Array Nat) (E : Edges) (i : Nat) (l r : TracedFixTerm) : TracedFixTerm :=
  .seq (.nuTrace l (val A i) ((E i).filter (· ≤ i)) ((E i).filter (i < ·))) r

structure Frame where
  root : Nat
  left : TracedFixTerm

abbrev Stack := List Frame

def shift (A : Array Nat) (E : Edges) (i : Nat) : Stack → TracedFixTerm → Stack × Nat
  | [], t => ([⟨i,t⟩], 0)
  | f :: s, t =>
    if val A f.root ≤ val A i then
      let z := shift A E i s (branch A E f.root f.left t)
      (z.1, z.2 + 1)
    else (⟨i,t⟩ :: f :: s, 0)

def parse (A : Array Nat) (E : Edges) : Nat → Stack × Nat
  | 0 => ([],0)
  | i+1 =>
    let prev := parse A E i
    let z := shift A E i prev.1 .empty
    (z.1, prev.2 + z.2 + 1)

def drain (A : Array Nat) (E : Edges) : Stack → TracedFixTerm → TracedFixTerm
  | [], t => t
  | f :: s, t => drain A E s (branch A E f.root f.left t)

def shuntingYardParse (A : Array Nat) (E : Edges) :=
  drain A E (parse A E A.size).1 .empty

theorem shift_popLE (A : Array Nat) (E : Edges) (i : Nat) (s : Stack) (t : TracedFixTerm) :
    let z := shift A E i s t
    let p := popLE A (val A i) (s.map Frame.root)
    z.1.map Frame.root = i :: p.1 ∧ z.2 = p.2 := by
  induction s generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons f s ih =>
    simp only [shift, List.map_cons, popLE]
    split
    · obtain ⟨a,b⟩ := ih (branch A E f.root f.left t)
      exact ⟨a,congrArg Nat.succ b⟩
    exact ⟨rfl,rfl⟩

theorem parse_sweep (A : Array Nat) (E : Edges) (n : Nat) :
    (parse A E n).1.map Frame.root = (sweep A n).stack ∧
    (parse A E n).2 = (sweep A n).ops := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have z := shift_popLE A E n (parse A E n).1 .empty
    simp only [ih.1] at z
    simp only [parse, sweep, ih.2, z.1, z.2, and_self]

/-- One shift and one reduction per vertex, including the final drain. -/
theorem parser_operations (A : Array Nat) (E : Edges) :
    (parse A E A.size).2 + (parse A E A.size).1.length = 2 * A.size := by
  obtain ⟨s,c⟩ := parse_sweep A E A.size
  rw [c, ← List.length_map (f := Frame.root), s]
  exact (stack_operations A).1
#assert_std_axioms shift_popLE parse_sweep parser_operations

variable {A : Array Nat} {E : Edges} {a b i j n : Nat} {t : TracedFixTerm}

/-- Independently specified by its interval, including both empty children. -/
inductive Tree (A : Array Nat) (E : Edges) : Nat → Nat → TracedFixTerm → Prop
  | nil (a : Nat) : Tree A E a a .empty
  | node {a i b l r} : a ≤ i → i < b → Dominates A a (b-1) i →
      Tree A E a i l → Tree A E (i+1) b r → Tree A E a b (branch A E i l r)

def argMaxTree (A : Array Nat) (E : Edges) (a b : Nat) : TracedFixTerm :=
  if h : a < b then
    let i := argMax A a (b-1)
    branch A E i (argMaxTree A E a i) (argMaxTree A E (i+1) b)
  else .empty
termination_by b - a
decreasing_by
  all_goals
    have d := argMax_spec A (show a ≤ b-1 by omega)
    have := d.lo
    have := d.hi
    omega

theorem Tree.canonical (h : Tree A E a b t) : t = argMaxTree A E a b := by
  induction h with
  | nil => rw [argMaxTree, dite_eq_right (by omega)]
  | @node a i b l r ai ib d _ _ il ir =>
    rw [argMaxTree, dite_eq_left (by omega)]
    dsimp only
    rw [← d.unique (argMax_spec A (by omega)), il, ir]

private def boundary : Stack → Nat
  | [] => 0
  | f :: _ => f.root + 1

private def Below (A : Array Nat) (a b : Nat) :=
  0 < a → ∀ k, a ≤ k → k < b → val A k < val A (a-1)

private inductive Pending (A : Array Nat) (E : Edges) : Stack → Prop
  | nil : Pending A E []
  | push {s i l} : Pending A E s → boundary s ≤ i →
      Tree A E (boundary s) i l →
      (∀ k, boundary s ≤ k → k < i → val A k ≤ val A i) →
      (0 < boundary s → val A i < val A (boundary s-1)) →
      Pending A E (⟨i,l⟩ :: s)

private theorem reduce_spec {s : Stack} {l : TracedFixTerm}
    (lo : boundary s ≤ i) (hi : i+1 ≤ b) (left : Tree A E (boundary s) i l)
    (weak : ∀ k, boundary s ≤ k → k < i → val A k ≤ val A i)
    (prev : 0 < boundary s → val A i < val A (boundary s-1))
    (right : Tree A E (i+1) b t) (small : Below A (i+1) b) :
    Tree A E (boundary s) b (branch A E i l t) ∧ Below A (boundary s) b ∧
    ∀ k, boundary s ≤ k → k < b → val A k ≤ val A i := by
  have strict := small (by omega)
  rw [Nat.add_sub_cancel] at strict
  have w (k : Nat) (x : boundary s ≤ k) (y : k < b) : val A k ≤ val A i := by
    rcases Nat.lt_trichotomy k i with h|h|h
    · exact weak k x h
    · subst k; omega
    exact Nat.le_of_lt (strict k h y)
  exact ⟨.node lo hi ⟨lo,by omega,fun k x y => w k x (by omega),
      fun k x y => strict k x (by omega)⟩ left right,
    fun p k x y => Nat.lt_of_le_of_lt (w k x y) (prev p),w⟩

private theorem shift_spec {s : Stack} (h : Pending A E s) (hi : boundary s ≤ n)
    (tree : Tree A E (boundary s) n t) (small : Below A (boundary s) n)
    (w : ∀ k, boundary s ≤ k → k < n → val A k ≤ val A n) :
    Pending A E (shift A E n s t).1 ∧ boundary (shift A E n s t).1 = n+1 := by
  induction h generalizing t with
  | nil => exact ⟨.push .nil hi tree w (by simp [boundary]),rfl⟩
  | @push s i l old lo left weak prev ih =>
    rw [shift]
    split
    · rename_i cmp
      obtain ⟨u,v,f⟩ := reduce_spec lo hi left weak prev tree small
      exact ih (by change i+1 ≤ n at hi; omega) u v
        (fun k x y => Nat.le_trans (f k x y) cmp)
    · rename_i cmp
      exact ⟨.push (.push old lo left weak prev) hi tree w
        (fun _ => Nat.lt_of_not_ge cmp),rfl⟩

private theorem pending (A : Array Nat) (E : Edges) (n : Nat) :
    Pending A E (parse A E n).1 ∧ boundary (parse A E n).1 = n := by
  induction n with
  | zero => exact ⟨.nil,rfl⟩
  | succ n ih =>
    have eq := ih.2
    exact shift_spec (t := .empty) ih.1 (Nat.le_of_eq eq) (by rw [eq]; exact .nil _)
      (fun _ _ x y => by omega) (fun _ x y => by omega)

private theorem drain_spec {s : Stack} (h : Pending A E s) (hi : boundary s ≤ n)
    (tree : Tree A E (boundary s) n t) (small : Below A (boundary s) n) :
    Tree A E 0 n (drain A E s t) := by
  induction h generalizing t with
  | nil => exact tree
  | @push s i l _ lo left weak prev ih =>
    obtain ⟨u,v,_⟩ := reduce_spec lo hi left weak prev tree small
    exact ih (by change i+1 ≤ n at hi; omega) u v

theorem shuntingYard_tree (A : Array Nat) (E : Edges) :
    Tree A E 0 A.size (shuntingYardParse A E) := by
  obtain ⟨h,eq⟩ := pending A E A.size
  exact drain_spec (t := .empty) h (Nat.le_of_eq eq) (by rw [eq]; exact .nil _)
    (fun _ _ x y => by omega)

theorem shuntingYard_eq_argMaxTree (A : Array Nat) (E : Edges) :
    shuntingYardParse A E = argMaxTree A E 0 A.size :=
  (shuntingYard_tree A E).canonical
#assert_std_axioms Tree.canonical shuntingYard_tree shuntingYard_eq_argMaxTree



/-- Read actual child pointers, without interval queries. Fuel makes this
total even on a malformed cyclic table. -/
def readSpine (T : CartesianSpine A) (E : Edges) : Nat → Option Nat → TracedFixTerm
  | 0, _ | _, none => .empty
  | d+1, some i =>
    branch A E i (readSpine T E d (T.lc i)) (readSpine T E d (T.rc i))

private theorem readSpine_tree {T : CartesianSpine A} (ok : T.check = true)
    (E : Edges) (d a b : Nat) (o : Option Nat) (ab : a ≤ b) (len : b-a ≤ d)
    (node : if a < b then T.Node o a (b-1) else o = none) :
    Tree A E a b (readSpine T E d o) := by
  induction d generalizing a b o with
  | zero =>
    have z : a = b := by omega
    subst b
    exact .nil _
  | succ d ih =>
    split at node
    · cases o with
      | none => cases node.1
      | some i =>
        obtain ⟨_,hi,l,r⟩ := node
        change i < A.size at hi
        change T.lo i = a at l
        change T.hi i = b-1 at r
        have dom := (CartesianSpine.box ok hi).toDominates
        obtain ⟨_,_,_,cl,cr⟩ := (CartesianSpine.check_iff.mp ok).2 i hi
        rw [l,r] at dom
        rw [l] at cl
        rw [r] at cr
        have := dom.lo
        have := dom.hi
        rw [readSpine]
        refine .node dom.lo (by omega) dom (ih a i _ dom.lo (by omega) ?_)
          (ih (i+1) b _ (by omega) (by omega) ?_)
        · split at cl <;> rename_i h
          · rw [ite_eq_left h]; exact cl.1
          · rw [ite_eq_right h]; exact cl
        · split at cr
          · rw [ite_eq_left (by omega)]; exact cr.1
          · rw [ite_eq_right (by omega)]; exact cr
    · subst o
      have z : a = b := by omega
      subst b
      exact .nil _

theorem shuntingYard_eq_checkedSpine {T : CartesianSpine A} (ok : T.check = true) (E : Edges) :
    shuntingYardParse A E = readSpine T E A.size T.root ∧ monotoneLeftBound A = T.L := by
  have root := (CartesianSpine.check_iff.mp ok).1.2.2.2.2
  have tr := readSpine_tree ok E A.size 0 A.size T.root (by omega) (by omega) (by
    split at root
    · rw [ite_eq_right (by omega)]; exact root
    · rw [ite_eq_left (by omega)]; exact root)
  exact ⟨(shuntingYard_eq_argMaxTree A E).trans tr.canonical.symm,
    CartesianSpine.monotoneLeftBound_eq ok⟩
#assert_std_axioms shuntingYard_eq_checkedSpine

/-! ## Why these are horizontal and guarded cuts -/

def Ranked (A : Array Nat) (E : Edges) : Prop :=
  ∀ u, u < A.size → ∀ v ∈ E u, v < A.size ∧
    (v ≤ u → val A u % 2 = 0 ∧ val (monotoneLeftBound A) u ≤ v)

theorem right_barrier (d : Dominates A a b i) (hb : b < A.size)
    (l : i < j) (r : j ≤ b) : i+1 ≤ val (monotoneLeftBound A) j := by
  have h := (stack_spec A).2 j (by omega)
  apply Nat.lt_of_not_ge
  intro f
  exact Nat.not_le_of_gt (d.strict j l r) (h.inside i f (by omega))

theorem no_right_to_left_backedge (h : Ranked A E) (d : Dominates A a b i)
    (hb : b < A.size) (l : i < j) (r : j ≤ b) (v : Nat) (e : v ∈ E j) :
    i < v := by
  have barrier := right_barrier d hb l r
  by_cases f : v ≤ j
  · exact Nat.le_trans barrier ((h j (by omega) v e).2 f).2
  omega
#assert_std_axioms right_barrier no_right_to_left_backedge

theorem Tree.rows (h : Tree A E a b t) :
    a + t.size = b ∧ ∀ k, a ≤ k → k < b →
      (t.row (k-a)).1 = val A k ∧ (∀ v, v ∈ (t.row (k-a)).2 ↔ v ∈ E k) := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ _ => by omega⟩
  | @node a i b l r ai ib d _ _ il ir =>
    obtain ⟨sl,hl⟩ := il
    obtain ⟨sr,hr⟩ := ir
    simp only [branch, size, row]
    refine ⟨by omega,fun k x y => ?_⟩
    rcases Nat.lt_trichotomy k i with z|z|z
    · simp only [show k-a < l.size by omega, show k-a < l.size+1 by omega, ↓reduceIte]
      exact hl k x z
    · subst k
      simp only [show ¬ i-a < l.size by omega, show i-a < l.size+1 by omega, ↓reduceIte]
      refine ⟨trivial,fun v => ?_⟩
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        (show v ≤ i ∨ i < v by omega).elim (fun u => .inl ⟨h,u⟩) (fun u => .inr ⟨h,u⟩)⟩
    · simp only [show ¬ k-a < l.size+1 by omega, ↓reduceIte,
        show k-a-(l.size+1) = k-(i+1) by omega]
      exact hr k z y

theorem Tree.typed (tr : Tree A E a b t) (h : Ranked A E) (endpt : b ≤ A.size)
    (cut : ∀ u, a ≤ u → u < b → ∀ v ∈ E u, a ≤ v) : t.Typed a := by
  induction tr with
  | nil => trivial
  | @node a i b l r ai ib d left right il ir =>
    obtain ⟨sz,rows⟩ := left.rows
    simp only [branch, Typed, size]
    refine ⟨⟨il (by omega) (fun u x y => cut u x (by omega)),?_,?_,?_,?_⟩,?_⟩
    · intro k hk
      have p := (rows (a+k) (by omega) (by omega)).1
      rw [Nat.add_sub_cancel_left] at p
      rw [p]
      exact d.weak _ (by omega) (by omega)
    · intro v hv
      obtain ⟨e,z⟩ := List.mem_filter.mp hv
      exact ⟨cut i ai ib v e, by rw [sz]; exact of_decide_eq_true z⟩
    · intro ne
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨e,z⟩ := List.mem_filter.mp hv
      exact ((h i (by omega) v e).2 (of_decide_eq_true z)).1
    · intro v hv
      rw [sz]
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    · rw [← Nat.add_assoc,sz]
      exact ir endpt (fun u x y v e => no_right_to_left_backedge h d (by omega) x (by omega) v e)

theorem decompile_ranked (h : Ranked A E) :
    let u := shuntingYardParse A E
    u.WellTyped ∧ u.flattenRanks = List.range A.size ∧ u.size = A.size ∧
    ∀ i, i < A.size → u.denoteGraph.pr i = val A i ∧
      ∀ v, v ∈ u.denoteGraph.adj i ↔ v ∈ E i := by
  intro u
  have tr := shuntingYard_tree A E
  obtain ⟨sz,rows⟩ := tr.rows
  rw [Nat.zero_add] at sz
  refine ⟨⟨tr.typed h (Nat.le_refl _) (fun _ _ _ _ _ => Nat.zero_le _),?_⟩,
    (flattenRanks_eq u).trans (congrArg List.range sz),sz,fun i e => rows i (by omega) e⟩
  intro i hi v hv
  change i < u.size at hi
  rw [show u.size = A.size from sz] at hi ⊢
  exact (h i hi v (((rows i (by omega) hi).2 v).mp hv)).1
#assert_std_axioms Tree.rows Tree.typed decompile_ranked


/-! ## Realizing the constructors in OpenFix

We use universally owned vertices, so every edge is active, even when there
are several choices. The interpretation at offset a retains internal edges.
A parent supplies precisely the wires whose destination has become internal.
-/

abbrev Closed := OpenParitySys emptyPort emptyPort

def single (p : Nat) : Closed := ⟨1, fun _ => p, fun _ => true, fun _ _ => false⟩

def ports (R : Closed) : PortSig := ⟨R.k,R.intPrio,fun _ => true⟩

def room (M : Closed) (I O : PortSig) (enter leave wire : Nat → Nat → Bool) :
    OpenParitySys I O where
  k := M.k
  intPrio := M.intPrio
  intOwner := fun _ => true
  edge
    | .mid x, .mid y => M.edge (.mid x) (.mid y)
    | .mid x, .out y => leave x y
    | .inp x, .mid y => enter x y
    | .inp x, .out y => wire x y
    | _, _ => false

def exits (L R : Closed) (cross : Nat → Nat → Bool) :=
  room L emptyPort (ports R) (fun _ _ => false) cross (fun _ _ => false)

def entries (R : Closed) : OpenParitySys (ports R) emptyPort where
  k := 0
  intPrio := Fin.elim0
  intOwner := Fin.elim0
  edge
    | .inp x, .inp y => R.edge (.mid x) (.mid y)
    | _, _ => false

def paste (L R : Closed) (a : Nat) (l : TracedFixTerm) : Closed :=
  hcomp (exits L R (fun i j => decide (a + l.size + j ∈ (l.row i).2))) (entries R)

abbrev apex (p : Nat) := singletonPort p true

def cutLoop (M : Closed) (a : Nat) (l : TracedFixTerm) (p : Nat) (back : List Nat) :
    OpenParitySys (emptyPort ⊕ₚ apex p) (emptyPort ⊕ₚ apex p) :=
  room M _ _ (fun _ y => decide (a + y ∈ back))
    (fun x _ => decide (a + l.size ∈ (l.row x).2))
    (fun _ _ => decide (a + l.size ∈ back))

def loop (M : Closed) (a : Nat) (l : TracedFixTerm) (p : Nat) (back : List Nat) : Closed :=
  traceSys (apex p) emptyPort emptyPort (cutLoop M a l p back)

def realize : TracedFixTerm → Nat → Closed
  | .empty, _ => hid emptyPort
  | .atom p _, _ => single p
  | .seq l r, a => paste (realize l a) (realize r (a + l.size)) a l
  | .nuTrace t p b _, a =>
    if b = [] then paste (realize t a) (single p) a t else loop (realize t a) a t p b

structure Reads (M : Closed) (a : Nat) (t : TracedFixTerm) : Prop where
  count : M.k = t.size
  priority : ∀ x, M.intPrio x = (t.row x.val).1
  owner : ∀ x, M.intOwner x = true
  edges : ∀ x y, M.edge (.mid x) (.mid y) = true ↔ a + y.val ∈ (t.row x.val).2

variable {L R M : Closed} {l r : TracedFixTerm} {p : Nat} {back f : List Nat}

private theorem reads_atom (h : Typed (.atom p f) a) : Reads (single p) a (.atom p f) := by
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,fun x y => ⟨(by intro e; cases e),fun e => ?_⟩⟩
  have := h _ e
  have : y.val < 1 := y.isLt
  omega

private theorem reads_paste (u : Reads L a l) (v : Reads R (a+l.size) r) (hr : r.Typed (a+l.size)) :
    Reads (paste L R a l) a (.seq l r) := by
  have sl := u.count
  have sr := v.count
  refine ⟨by change L.k + R.k = l.size + r.size; omega,?_,?_,?_⟩
  · intro x
    have hx : x.val < L.k + R.k := x.isLt
    by_cases h : x.val < L.k
    · simpa [paste, hcomp, exits, room, entries, ports, row, h, show x.val < l.size by omega]
        using u.priority ⟨x.val,h⟩
    · have pr := v.priority ⟨x.val-L.k, by omega⟩
      simpa [paste, hcomp, exits, room, entries, ports, row, h, hx, ← sl] using pr
  · intro x
    have hx : x.val < L.k + R.k := x.isLt
    by_cases h : x.val < L.k <;> simp [paste,hcomp,exits,room,entries,ports,h,hx]
  intro x y
  have hx : x.val < L.k + R.k := x.isLt
  have hy : y.val < L.k + R.k := y.isLt
  by_cases ex : x.val < L.k <;> by_cases ey : y.val < L.k
  · simpa [paste,hcomp,projLeft?,projRight?,exits,room,entries,ports,ex,ey,row,← sl]
      using u.edges ⟨x.val,ex⟩ ⟨y.val,ey⟩
  · simp [paste,hcomp,projLeft?,projRight?,exits,room,entries,ports,ex,ey,hy,row,← sl,
      show a+L.k+(y.val-L.k) = a+y.val by omega]
  · simp [paste,hcomp,projLeft?,projRight?,exits,room,entries,ports,ex,ey,hx,row,← sl]
    intro e
    have := scope hr (x.val-L.k) (by omega) _ e
    omega
  · have edge := v.edges ⟨x.val-L.k, by omega⟩ ⟨y.val-L.k, by omega⟩
    simpa [paste,hcomp,projLeft?,projRight?,exits,room,entries,ports,ex,ey,hx,hy,row,← sl,
      show a+L.k+(y.val-L.k) = a+y.val by omega] using edge

private theorem reads_loop (u : Reads M a l) (fw : ∀ v ∈ f, a+l.size < v) :
    Reads (loop M a l p back) a (.nuTrace l p back f) := by
  have sl := u.count
  refine ⟨by change M.k+1 = l.size+1; omega,?_,?_,?_⟩
  · intro x
    by_cases h : x.val < M.k
    · simpa [loop,traceSys,cutLoop,room,row,h,← sl] using u.priority ⟨x.val,h⟩
    · simp [loop,traceSys,cutLoop,room,row,h,← sl,apex,singletonPort]
  · intro x
    by_cases h : x.val < M.k <;> simp [loop,traceSys,cutLoop,room,h,apex,singletonPort]
  intro x y
  have hy : y.val < M.k+1 := y.isLt
  have no : a+y.val ∉ f := fun e => by have := fw _ e; omega
  by_cases ex : x.val < M.k <;> by_cases ey : y.val < M.k
  · simpa [loop,traceSys,preimageTrace,cutLoop,room,ex,ey,row,← sl]
      using u.edges ⟨x.val,ex⟩ ⟨y.val,ey⟩
  · simp [loop,traceSys,preimageTrace,cutLoop,room,ex,row,← sl, show y.val = M.k by omega]
  · simp [loop,traceSys,preimageTrace,cutLoop,room,ex,ey,row,← sl,no]
  · have e : y.val = M.k := by omega
    rw [e] at no
    simp [loop,traceSys,preimageTrace,cutLoop,room,ex,row,← sl,no,e]

theorem realization (h : t.Typed a) : Reads (realize t a) a t := by
  induction t generalizing a with
  | empty => exact ⟨rfl,fun x => Fin.elim0 x,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  | atom => exact reads_atom h
  | seq l r il ir => exact reads_paste (il h.1) (ir h.2) h.2
  | nuTrace l p b f ih =>
    rw [realize]
    split
    · rename_i e
      subst b
      have hf : Typed (.atom p f) (a+l.size) := h.2.2.2.2
      have z := reads_paste (ih h.1) (reads_atom hf) hf
      exact ⟨z.count,fun x => by simpa [row] using z.priority x, z.owner,
        fun x y => by simpa [row] using z.edges x y⟩
    exact reads_loop (ih h.1) h.2.2.2.2
#assert_std_axioms realization


/-! ## Inductive certificate synthesis. Opening a body reserves rank zero
for exits and a fresh rank above all its states for entries. -/

abbrev CN (M : Closed) := Node emptyPort emptyPort M.k

def Certified (M : Closed) : Prop :=
  ∃ (B : Nat) (r : CN M → Nat) (σ : CN M → CN M),
    (∀ x, r (.mid x) < B) ∧ OpenParityCert M (fun _ => true) σ r

private def extendRank {I O : PortSig} {k : Nat}
    (r : Node emptyPort emptyPort k → Nat) (B : Nat) : Node I O k → Nat
  | .inp _ => B+1
  | .mid x => r (.mid x)+1
  | .out _ => 0

private theorem room_cert (M : Closed) (I O : PortSig) (enter leave wire : Nat → Nat → Bool)
    (own : ∀ x, M.intOwner x = true) (oi : ∀ x, I.owner x = true)
    {B : Nat} {r : CN M → Nat} {σ : CN M → CN M}
    (lt : ∀ x, r (.mid x) < B) (c : OpenParityCert M (fun _ => true) σ r) :
    OpenParityCert (room M I O enter leave wire) (fun _ => true) id (extendRank r B) := by
  have odd (u : Node I O M.k) (ne : u.isExit = false) :
      (room M I O enter leave wire).owner u = true := by
    cases u with
    | inp x => exact oi x
    | mid x => rfl
    | out => cases ne
  refine ⟨fun u _ ne e => by rw [odd u ne] at e; contradiction,
    fun _ _ _ _ _ _ => rfl,fun u _ ne e => by rw [odd u ne] at e; contradiction,?_⟩
  intro u v _ ne _ he
  cases u with
  | out => cases ne
  | inp i =>
    cases v with
    | inp => cases he
    | out => exact .inl (Nat.zero_lt_succ _)
    | mid x => exact .inl (Nat.succ_lt_succ (lt x))
  | mid x =>
    cases v with
    | inp => cases he
    | out => exact .inl (Nat.zero_lt_succ _)
    | mid y =>
      rcases c.odd_progress (.mid x) (.mid y) rfl rfl (own x) he with d|⟨a,e,g⟩
      · exact .inl (Nat.succ_lt_succ d)
      refine .inr ⟨Nat.succ_le_succ a,e,fun w _ u v => ?_⟩
      cases w with
      | inp => exact False.elim (Nat.not_le_of_lt (lt y) (Nat.le_of_succ_le_succ v))
      | out => exact False.elim (Nat.not_succ_le_zero _ u)
      | mid z => exact g (.mid z) rfl (Nat.le_of_succ_le_succ u) (Nat.le_of_succ_le_succ v)

private def inputRank (M : Closed) (r : CN M → Nat) : Node (ports M) emptyPort 0 → Nat
  | .inp i => r (.mid i)
  | .mid x | .out x => Fin.elim0 x

private theorem entries_cert {r : CN M → Nat} {σ : CN M → CN M}
    (own : ∀ x, M.intOwner x = true) (c : OpenParityCert M (fun _ => true) σ r) :
    OpenParityCert (entries M) (fun _ => true) id (inputRank M r) := by
  have odd (u : Node (ports M) emptyPort 0) : (entries M).owner u = true := by
    cases u with
    | inp => rfl
    | mid x | out x => exact Fin.elim0 x
  refine ⟨fun u _ _ e => by rw [odd u] at e; contradiction,
    fun _ _ _ _ _ _ => rfl,fun u _ _ e => by rw [odd u] at e; contradiction,?_⟩
  intro u v _ _ _ he
  cases u with
  | mid x | out x => exact Fin.elim0 x
  | inp x =>
    cases v with
    | mid y | out y => exact Fin.elim0 y
    | inp y =>
      rcases c.odd_progress (.mid x) (.mid y) rfl rfl (own x) he with d|⟨a,e,g⟩
      · exact .inl d
      refine .inr ⟨a,e,fun w _ u v => ?_⟩
      cases w with
      | mid z | out z => exact Fin.elim0 z
      | inp z => exact g (.mid z) rfl u v

theorem paste_cert (ol : ∀ x, L.intOwner x = true) (or' : ∀ x, R.intOwner x = true)
    (cl : Certified L) (cr : Certified R) (a : Nat) (l : TracedFixTerm) :
    Certified (paste L R a l) := by
  obtain ⟨B,r,_,lt,c⟩ := cl
  obtain ⟨D,s,_,lt',d⟩ := cr
  let N := exits L R (fun i j => decide (a + l.size + j ∈ (l.row i).2))
  have left : OpenParityCert N (fun _ => true) id (extendRank r B) :=
    room_cert L _ _ _ _ _ ol (fun i => Fin.elim0 i) lt c
  have right := entries_cert or' d
  have h := cert_hcomp_linear N (entries R) D
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v _ => by
      cases v with
      | inp i => exact lt' i
      | mid x | out x => exact Fin.elim0 x) left right
  have eq : pastedRegion (I := emptyPort) (K := ports R) (O := emptyPort)
      (k₁ := N.k) (k₂ := (entries R).k) (fun _ => true) (fun _ => true) = fun _ => true := by
    funext u
    cases u with
    | inp x | out x => exact Fin.elim0 x
    | mid x => simp [pastedRegion]
  rw [eq] at h
  refine ⟨B+1+D,_,_,?_,h⟩
  intro x
  have hx : x.val < L.k + R.k := x.isLt
  by_cases ex : x.val < L.k
  · have := lt ⟨x.val,ex⟩
    simp only [pastedRank,N,exits,room,ex,↓reduceDIte,extendRank]
    omega
  · have := lt' ⟨x.val-L.k,by omega⟩
    simp only [pastedRank,N,exits,room,ports,ex,hx,↓reduceDIte,inputRank]
    omega

theorem loop_cert (u : Reads M a l) (c : Certified M) (even : p % 2 = 0)
    (dom : ∀ i, i < l.size → (l.row i).1 ≤ p) (b : List Nat) :
    Certified (loop M a l p b) := by
  obtain ⟨B,r,_,lt,cert⟩ := c
  let N := cutLoop M a l p b
  have pre : OpenParityCert N (fun _ => true) id (extendRank r B) :=
    room_cert M _ _ _ _ _ u.owner (fun i => by simp [emptyPort,apex,singletonPort]) lt cert
  have guard : EvenApexGuarded N (fun _ => true) := by
    refine fun _ _ => ⟨even, fun w _ => ?_⟩
    cases w with
    | inp | out => simp [OpenParitySys.prio, emptyPort,apex,singletonPort]
    | mid x =>
      change M.intPrio x ≤ p
      exact Nat.le_trans (Nat.le_of_eq (u.priority x)) (dom _ (by rw [← u.count]; exact x.isLt))
  have h := cert_trace_guarded N (B+2) (fun _ _ => rfl) (fun _ _ => rfl) guard
    (fun v _ => by
      cases v with
      | inp => exact Nat.lt_succ_self _
      | out => exact Nat.zero_lt_succ _
      | mid x => exact Nat.succ_lt_succ (Nat.lt_succ_of_lt (lt x))) pre
  refine ⟨B+3,_,_,?_,h⟩
  intro x
  have hx : x.val < M.k+1 := x.isLt
  simp only [tracedRank,N,cutLoop,room]
  split
  · rename_i ex
    have := lt ⟨x.val,ex⟩
    simp only [extendRank]
    omega
  omega
#assert_std_axioms paste_cert loop_cert

private theorem single_cert (p : Nat) : Certified (single p) := by
  have odd (u : CN (single p)) : (single p).owner u = true := by
    cases u with
    | mid => rfl
    | inp x | out x => exact Fin.elim0 x
  exact ⟨1,fun _ => 0,id,fun _ => Nat.zero_lt_one,
    fun u _ _ e => by rw [odd u] at e; contradiction,
    fun _ _ _ _ _ _ => rfl,fun u _ _ e => by rw [odd u] at e; contradiction,
    fun _ _ _ _ _ he => by cases he⟩

theorem diagram_cert (h : t.Typed a) : Certified (realize t a) := by
  induction t generalizing a with
  | empty =>
    refine ⟨0,fun _ => 0,id,fun x => Fin.elim0 x,?_⟩
    constructor <;> intro u <;> cases u <;> exact Fin.elim0 (by assumption)
  | atom => exact single_cert _
  | seq l r il ir =>
    exact paste_cert (realization h.1).owner (realization h.2).owner (il h.1) (ir h.2) _ _
  | nuTrace t p b f ih =>
    rw [realize]
    split
    · exact paste_cert (realization h.1).owner (fun _ => rfl) (ih h.1) (single_cert p) _ _
    · exact loop_cert (realization h.1) (ih h.1) (h.2.2.2.1 (by assumption)) h.2.1 _
#assert_std_axioms diagram_cert


/-! ## Graph isomorphism and semantic soundness -/

structure Iso (H K : Graph) (rank inv : Nat → Nat) : Prop where
  forward : ∀ x, x < H.n → rank x < K.n ∧ inv (rank x) = x
  backward : ∀ y, y < K.n → inv y < H.n ∧ rank (inv y) = y
  priority : ∀ x, x < H.n → K.pr (rank x) = H.pr x
  edges : ∀ x, x < H.n → ∀ y, y < H.n →
    (rank y ∈ K.adj (rank x) ↔ y ∈ H.adj x)

def Traced (H : Graph) := ∃ (t : TracedFixTerm) (r s : Nat → Nat),
  t.WellTyped ∧ Iso H t.denoteGraph r s

def next {m : Nat} (i : Fin (m+1)) : Fin (m+1) :=
  ⟨(i.val+1) % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def EvenCycles (H : Graph) : Prop :=
  ∀ (m : Nat) (c : Fin (m+1) → Nat), (∀ i, c i < H.n) →
    (∀ i, c (next i) ∈ H.adj (c i)) →
    ∃ i, H.pr (c i) % 2 = 0 ∧ ∀ j, H.pr (c j) ≤ H.pr (c i)

def NoOddLimsup (H : Graph) : Prop :=
  ∀ (π : Nat → Nat), (∀ i, π i < H.n) → (∀ i, π (i+1) ∈ H.adj (π i)) →
    ∀ p, (∀ N, ∃ k, N ≤ k ∧ H.pr (π k) = p) →
      (∃ N, ∀ k, N ≤ k → H.pr (π k) ≤ p) → p % 2 = 0

variable {H K : Graph}

/-- A genuine isomorphism on the internal states, with both inverse laws
and reflection as well as preservation of edges. -/
structure DiagramIso (H : Graph) (M : Closed) (r s : Nat → Nat) : Prop where
  forward : ∀ x, x < H.n → r x < M.k ∧ s (r x) = x
  backward : ∀ y, y < M.k → s y < H.n ∧ r (s y) = y
  priority : ∀ x (hx : x < H.n), M.intPrio ⟨r x,(forward x hx).1⟩ = H.pr x
  owner : ∀ x, M.intOwner x = true
  edges : ∀ x (hx : x < H.n) y (hy : y < H.n),
    M.edge (.mid ⟨r x,(forward x hx).1⟩) (.mid ⟨r y,(forward y hy).1⟩) = true ↔ y ∈ H.adj x

theorem diagram_iso {r s : Nat → Nat} (h : t.WellTyped) (g : Iso H t.denoteGraph r s) :
    DiagramIso H (realize t 0) r s := by
  have d := realization h.1
  have eq : (realize t 0).k = t.denoteGraph.n := d.count
  refine ⟨fun x hx => ⟨by rw [eq]; exact (g.forward x hx).1,(g.forward x hx).2⟩,
    fun y hy => g.backward y (by rw [← eq]; exact hy),?_,d.owner,?_⟩
  · intro x hx
    exact (d.priority _).trans (g.priority x hx)
  · intro x hx y hy
    rw [d.edges,Nat.zero_add]
    exact g.edges x hx y hy
#assert_std_axioms diagram_iso

theorem diagram_semantics {r s : Nat → Nat} (iso : DiagramIso H M r s) (c : Certified M) :
    EvenCycles H ∧ NoOddLimsup H := by
  obtain ⟨_,_,σ,_,cert⟩ := c
  let atNode (x : Nat) (hx : x < H.n) : CN M := .mid ⟨r x,(iso.forward x hx).1⟩
  have step (x y : Nat) (hx : x < H.n) (hy : y < H.n) (e : y ∈ H.adj x) :
      StratStep M (fun _ => true) σ (atNode x hx) (atNode y hy) :=
    ⟨rfl,rfl,(iso.edges x hx y hy).mpr e, fun o => by
      have z : M.owner (atNode x hx) = true := iso.owner _
      rw [z] at o; contradiction⟩
  have pr (x : Nat) (hx : x < H.n) : M.prio (atNode x hx) = H.pr x := iso.priority x hx
  constructor
  · intro m f h e
    obtain ⟨i,even,dom⟩ := cert_every_cycle_even_max cert m (fun i => atNode _ (h i))
      (fun i => step _ _ (h i) (h (next i)) (e i))
    exact ⟨i,by rwa [← pr _ (h i)],fun j => by rw [← pr _ (h j),← pr _ (h i)]; exact dom j⟩
  intro π h e p inf lim
  by_cases ev : p % 2 = 0
  · exact ev
  apply False.elim
  apply cert_no_odd_limsup cert (fun i => atNode _ (h i))
    ⟨rfl,fun i => step _ _ (h i) (h (i+1)) (e i)⟩ p (by omega)
  obtain ⟨N,le⟩ := lim
  refine ⟨N,fun i hi => by rw [pr _ (h i)]; exact le i hi,fun n => ?_⟩
  obtain ⟨i,u,v⟩ := inf n
  exact ⟨i,u,(pr _ (h i)).trans v⟩

theorem traced_sound (h : Traced H) : EvenCycles H ∧ NoOddLimsup H := by
  obtain ⟨_,_,_,w,e⟩ := h
  exact diagram_semantics (diagram_iso w e) (diagram_cert w.1)
#assert_std_axioms diagram_semantics traced_sound

/-- Repeated occurrences of the candidate maximum must revisit some vertex. -/
private theorem repeat_hit (π : Nat → Nat) (P : Nat → Prop) (n N : Nat)
    (hit : ∀ k, ∃ i, k ≤ i ∧ P i)
    (bd : ∀ i, N ≤ i → P i → π i < n) :
    ∃ i j, N ≤ i ∧ i < j ∧ P i ∧ π i = π j := by
  classical
  induction n generalizing N with
  | zero =>
    obtain ⟨i,h,e⟩ := hit N
    exact False.elim (Nat.not_lt_zero _ (bd i h e))
  | succ n ih =>
    by_cases last : ∃ i, N ≤ i ∧ P i ∧ π i = n
    · obtain ⟨i,a,b,d⟩ := last
      by_cases more : ∃ j, i < j ∧ P j ∧ π j = n
      · obtain ⟨j,r,_,s⟩ := more
        exact ⟨i,j,a,r,b,d.trans s.symm⟩
      obtain ⟨x,y,l,r,e,f⟩ := ih (i+1) (fun j u v =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (bd j (by omega) v))
          (fun eq => more ⟨j,u,v,eq⟩))
      exact ⟨x,y,by omega,r,e,f⟩
    exact ih N (fun j u v => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (bd j u v))
      (fun eq => last ⟨j,u,v,eq⟩))

theorem cycles_limsup (h : EvenCycles H) : NoOddLimsup H := by
  rintro π valid step p hit ⟨N,lim⟩
  obtain ⟨i,j,a,b,e,d⟩ := repeat_hit π (fun k => H.pr (π k) = p) H.n N hit
    (fun k _ _ => valid k)
  let m := j-i-1
  have len : i+(m+1) = j := by unfold m; omega
  let c (x : Fin (m+1)) := π (i+x.val)
  have edge (x : Fin (m+1)) : c (next x) ∈ H.adj (c x) := by
    have eq : c (next x) = π (i+x.val+1) := by
      change π (i+((x.val+1)%(m+1))) = _
      by_cases u : x.val+1 < m+1
      · rw [Nat.mod_eq_of_lt u,Nat.add_assoc]
      rw [show x.val+1 = m+1 by omega, Nat.mod_self,Nat.add_zero,
        show i+x.val+1 = j by omega,d]
    rw [eq]
    exact step _
  obtain ⟨x,ev,mx⟩ := h m c (fun _ => valid _) edge
  have lower : H.pr (π i) ≤ H.pr (c x) := mx ⟨0,by omega⟩
  have eq : H.pr (c x) = p := Nat.le_antisymm (lim (i+x.val) (by omega)) (e ▸ lower)
  rwa [← eq]
#assert_std_axioms cycles_limsup


/-! ## One-player specialization of the executable CSR checker

Odd chooses every move. Thus winning for Even quantifies over *all* edges,
and an empty row wins for Even. The input certificate is just the rank array.
-/

open Dsig.Logic.ParitySinglePerm.Evaluation

def Graph.rows (H : Graph) : List Row :=
  (List.range H.n).map fun i => ⟨true,H.pr i,H.adj i⟩

def Graph.game (H : Graph) := csr H.rows

theorem Graph.wf (H : Graph) : H.game.WF := csr_wf _

@[simp] theorem Graph.num (H : Graph) : H.game.numVerts = H.n := by
  simp [game,csr_numVerts,rows]

theorem Graph.own (h : i < H.n) : H.game.own i = true := by
  rw [game,csr_own _ (by simp [rows,h])]
  simp [rows]

theorem Graph.priority (h : i < H.n) : H.game.pr i = H.pr i := by
  rw [game,csr_pr _ (by simp [rows,h])]
  simp [rows]

theorem Graph.edge (h : i < H.n) : j ∈ H.game.adj i ↔ j ∈ H.adj i ∧ j < H.n := by
  rw [game,csr_adj _ (by simp [rows,h])]
  simp [rows]
#assert_std_axioms Graph.wf Graph.num Graph.own Graph.priority Graph.edge

def certOfRank (H : Graph) (r : Array Nat) : SinglePermCert :=
  ⟨Array.replicate H.n false, Array.replicate H.n 0, r⟩

def checkRank (H : Graph) (r : Array Nat) :=
  checkParitySinglePerm H.game (certOfRank H r)

def HasPerm (H : Graph) := ∃ r, checkRank H r = true

/-- Same word-RAM accounting as the two-player checker on the materialized
CSR, plus two length-n arrays of constants. -/
def checkRankCounted (H : Graph) (r : Array Nat) :=
  let z := checkParitySinglePermCounted H.game (certOfRank H r)
  (z.1, z.2 + 2*H.n)

theorem checkRank_linear (H : Graph) (r : Array Nat) :
    (checkRankCounted H r).1 = checkRank H r ∧
    (checkRankCounted H r).2 ≤ 7*H.n + 2*H.game.dst.size := by
  obtain ⟨e,b⟩ := linear_cost H.game (certOfRank H r)
  rw [H.num] at b
  exact ⟨e,by simp only [checkRankCounted]; omega⟩
#assert_std_axioms checkRank_linear

structure Order (H : Graph) (r s : Nat → Nat) : Prop where
  forward : ∀ v, v < H.n → r v < H.n ∧ s (r v) = v
  backward : ∀ i, i < H.n → s i < H.n ∧ r (s i) = i
  jump : ∀ u, u < H.n → ∀ v ∈ H.adj u, v < H.n → r v ≤ r u →
    H.pr u % 2 = 0 ∧ ∀ k, k < H.n → r v ≤ r k → r k ≤ r u → H.pr k ≤ H.pr u

variable {G : ParityGame} {C : SinglePermCert} {rank : Array Nat}

theorem inverse_right (h : checkParitySinglePerm G C = true) (e : i < G.numVerts) :
    val (inverse G C) i < G.numVerts ∧ C.r (val (inverse G C) i) = i := by
  have rows := (check_iff.mp h).2.2
  have perm := ranks_perm (C := C) (G := G) (fun v a => (rows v a).1)
    (fun _ a _ b => rank_injective h a b)
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr e))
  have f := List.mem_range.mp m
  rw [(rows v f).2.1]
  exact ⟨f,rfl⟩

private theorem all_false (H : Graph) (rank : Array Nat) (v : Nat) :
    (certOfRank H rank).w v = false := by
  by_cases h : v < H.n <;> simp [SinglePermCert.w,certOfRank,h]

theorem order_of_checked (h : checkParitySinglePerm H.game C = true)
    (win : ∀ v, v < H.n → C.w v = false) :
    Order H C.r (val (inverse H.game C)) := by
  constructor
  · intro v e
    have z := (check_iff.mp h).2.2 v (by rwa [H.num])
    exact ⟨by rw [← H.num]; exact z.1,z.2.1⟩
  · intro i e
    simpa only [H.num] using inverse_right h (i := i) (by rwa [H.num])
  intro u hu v e hv back
  have f : Region H.game C false u := ⟨by rwa [H.num],win u hu⟩
  have g : Step H.game C false u v :=
    ⟨(Graph.edge hu).mpr ⟨e,hv⟩,fun o => by rw [Graph.own hu] at o; contradiction⟩
  obtain ⟨p,d⟩ := (active h f g).2.resolve_left (Nat.not_lt.mpr back)
  rw [Graph.priority hu] at p
  refine ⟨by simp [side] at p; omega,fun k hk a b => ?_⟩
  rw [← Graph.priority hu,← Graph.priority hk]
  exact d k (by rwa [H.num]) a b

def unrank (H : Graph) (rank : Array Nat) := val (inverse H.game (certOfRank H rank))

theorem checked_order (h : checkRank H rank = true) :
    Order H (val rank) (unrank H rank) :=
  order_of_checked h (fun v _ => all_false H rank v)
#assert_std_axioms inverse_right order_of_checked checked_order

/-- The checker accepts the actual permutation, without needing choices,
a cycle decomposition or auxiliary endpoints from the producer. -/
theorem check_of_order {s : Nat → Nat} (sz : rank.size = H.n) (h : Order H (val rank) s) :
    checkRank H rank = true := by
  let D := certOfRank H rank
  have rng (v : Nat) (e : v < H.game.numVerts) : D.r v < H.game.numVerts := by
    rw [H.num] at e ⊢
    exact (h.forward v e).1
  have read (v : Nat) (e : v < H.n) : val (inverse H.game D) (D.r v) = v := by
    apply scatter_read rng _ _ (Nat.le_refl _) (by rwa [H.num])
    intro i hi j hj eq
    rw [H.num] at hi hj
    exact (h.forward i hi).2.symm.trans ((congrArg s eq).trans (h.forward j hj).2)
  have cut : evenCount H.game D = H.n := by
    unfold evenCount
    rw [List.filter_eq_self.mpr (by intro v _; simp [D,all_false])]
    simp [ParityGame.verts]
  refine check_iff.mpr ⟨H.wf,by simp [Sized,certOfRank,sz],?_⟩
  intro u hu
  have eu : u < H.n := by rwa [H.num] at hu
  have ru := rng u hu
  change Local H.game D _ _ _ _
  refine ⟨ru,read u eu,?_,?_,?_⟩
  · rw [cut,show D.w u = false from all_false _ _ _]
    rw [H.num] at ru
    simp [Nat.not_le_of_lt ru]
  · simp [D,certOfRank,SinglePermCert.move,val,eu]
    omega
  rw [ite_eq_right (by rw [Graph.own eu,show D.w u = false from all_false _ _ _]; decide)]
  intro v ev
  obtain ⟨edge,hv⟩ := (Graph.edge eu).mp ev
  refine ⟨(all_false H rank v).trans (all_false H rank u).symm,?_⟩
  by_cases f : D.r u < D.r v
  · exact .inl f
  obtain ⟨p,dom⟩ := h.jump u eu v edge hv (Nat.le_of_not_lt f)
  refine .inr ⟨by rw [Graph.priority eu,show D.w u = false from all_false _ _ _]; simp [side,p],?_⟩
  have b := (stack_spec (priorities H.game D)).2 (D.r u) (by rw [priorities_size]; exact ru)
  apply (b.iff (Nat.le_of_not_lt f)).mpr
  intro k l r
  have ek : k < H.n := by rw [H.num] at ru; omega
  obtain ⟨es,eq⟩ := h.backward k ek
  have z : D.r (s k) = k := eq
  rw [readPr ru (read u eu), ← z, readPr (rng _ (by rwa [H.num])) (read _ es),
    Graph.priority eu,Graph.priority es]
  exact dom _ es (by rw [eq]; exact l) (by rw [eq]; exact r)
#assert_std_axioms check_of_order

theorem limsup_solver (h : NoOddLimsup H) (v : Nat) (e : v < H.n) :
    (solveParityCertifying H.game).w v = false := by
  apply (winner_iff (solveParityCertifying_complete H.wf) (by rwa [H.num])).mpr
  refine ⟨id,fun u => u < H.n,e,fun _ a => by rwa [H.num],
    fun _ a o => by rw [Graph.own a] at o; contradiction,
    fun _ _ a b _ => ((Graph.edge a).mp b).2,?_⟩
  intro π start step x li
  have valid (k : Nat) : π k < H.n := by
    induction k with
    | zero => rwa [start]
    | succ k ih => exact ((Graph.edge ih).mp (step k).1).2
  have ev := h π valid (fun k => ((Graph.edge (valid k)).mp (step k).1).1) x
    (by simpa only [Graph.priority (valid _)] using li.1)
    (by simpa only [Graph.priority (valid _)] using li.2)
  simp [side,ev]

theorem cycles_checked (h : EvenCycles H) :
    checkRank H (solveParityCertifying H.game).rank = true := by
  have c := solveParityCertifying_complete H.wf
  exact check_of_order ((check_iff.mp c).2.1.2.2.trans H.num)
    (order_of_checked c (limsup_solver (cycles_limsup h)))
#assert_std_axioms limsup_solver cycles_checked


/-! ## Reindex once, then parse -/

def gather (H : Graph) (s : Nat → Nat) := Array.ofFn fun i : Fin H.n => H.pr (s i)

def relabel (H : Graph) (r s : Nat → Nat) : Edges := fun i =>
  ((H.adj (s i)).filter (· < H.n)).map r

def decompileIn (H : Graph) (r s : Nat → Nat) : TracedFixTerm :=
  shuntingYardParse (gather H s) (relabel H r s)

def decompileCartesian (H : Graph) (rank : Array Nat) :=
  decompileIn H (val rank) (unrank H rank)

variable {ρ τ : Nat → Nat}

theorem Order.ranked (o : Order H ρ τ) : Ranked (gather H τ) (relabel H ρ τ) := by
  have sz : (gather H τ).size = H.n := Array.size_ofFn
  have get (i : Nat) (e : i < H.n) : val (gather H τ) i = H.pr (τ i) := by
    simp [val,gather,e]
  intro u hu v e
  have bound : u < H.n := by rwa [sz] at hu
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp e
  obtain ⟨edge,d⟩ := List.mem_filter.mp m
  have hy : y < H.n := of_decide_eq_true d
  obtain ⟨hx,r⟩ := o.backward _ bound
  refine ⟨by rw [sz]; exact (o.forward y hy).1,fun b => ?_⟩
  obtain ⟨p,dom⟩ := o.jump _ hx y edge hy (by rwa [r])
  rw [get _ bound]
  refine ⟨p,((stack_spec _).2 u hu |>.iff b).mpr ?_⟩
  intro k l z
  have ek : k < H.n := by omega
  obtain ⟨e₁,e₂⟩ := o.backward _ ek
  rw [get _ ek,get _ bound]
  exact dom _ e₁ (by rwa [e₂]) (by rwa [e₂,r])
#assert_std_axioms Order.ranked

theorem Order.roundTrip (o : Order H ρ τ) :
    let u := decompileIn H ρ τ
    u.WellTyped ∧ u.flattenRanks = List.range H.n ∧ Iso H u.denoteGraph ρ τ ∧
    DiagramIso H (realize u 0) ρ τ := by
  intro u
  obtain ⟨typed,flat,sz,rows⟩ := decompile_ranked o.ranked
  have len : (gather H τ).size = H.n := Array.size_ofFn
  have count : u.denoteGraph.n = H.n := sz.trans len
  have iso : Iso H u.denoteGraph ρ τ := by
    refine ⟨fun x e => ⟨by rw [count]; exact (o.forward x e).1,(o.forward x e).2⟩,
      fun y e => o.backward y (by rwa [count] at e),?_,?_⟩
    · intro x e
      obtain ⟨a,b⟩ := o.forward x e
      exact (rows (ρ x) (by rwa [len])).1.trans (by simp [gather,val,a,b])
    intro x e y f
    obtain ⟨a,b⟩ := o.forward x e
    apply ((rows (ρ x) (by rwa [len])).2 (ρ y)).trans
    unfold relabel
    rw [b]
    constructor
    · intro h
      obtain ⟨z,m,eq⟩ := List.mem_map.mp h
      obtain ⟨edge,d⟩ := List.mem_filter.mp m
      have sy := (o.forward y f).2
      have t := (o.forward z (of_decide_eq_true d)).2
      rw [eq,sy] at t
      exact t.symm ▸ edge
    exact fun h => List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨h,decide_eq_true f⟩,rfl⟩
  exact ⟨typed,flat.trans (congrArg List.range len),iso,diagram_iso typed iso⟩

theorem decompile_roundTrip (h : checkRank H rank = true) :
    let u := decompileCartesian H rank
    u.WellTyped ∧ u.flattenRanks = List.range H.n ∧
    Iso H u.denoteGraph (val rank) (unrank H rank) ∧
    DiagramIso H (realize u 0) (val rank) (unrank H rank) :=
  (checked_order h).roundTrip

theorem checked_traced (h : HasPerm H) : Traced H := by
  obtain ⟨r,e⟩ := h
  have z := decompile_roundTrip e
  exact ⟨_,_,_,z.1,z.2.2.1⟩

theorem even_cycles_iff_tracedTerm (H : Graph) : EvenCycles H ↔ Traced H :=
  ⟨fun h => checked_traced ⟨_,cycles_checked h⟩,fun h => (traced_sound h).1⟩

theorem coherence_tfae (H : Graph) :
    (EvenCycles H ↔ HasPerm H) ∧ (HasPerm H ↔ Traced H) ∧
    (Traced H ↔ EvenCycles H) ∧ (EvenCycles H ↔ NoOddLimsup H) := by
  have c : EvenCycles H → HasPerm H := fun h => ⟨_,cycles_checked h⟩
  exact ⟨⟨c,fun h => (traced_sound (checked_traced h)).1⟩,
    ⟨checked_traced,fun h => c (traced_sound h).1⟩,(even_cycles_iff_tracedTerm H).symm,
    ⟨cycles_limsup,fun h => by
      have z := solveParityCertifying_complete H.wf
      have w := check_of_order ((check_iff.mp z).2.1.2.2.trans H.num)
        (order_of_checked z (limsup_solver h))
      exact (traced_sound (checked_traced ⟨_,w⟩)).1⟩⟩
#assert_std_axioms Order.roundTrip decompile_roundTrip checked_traced
  even_cycles_iff_tracedTerm coherence_tfae


/-! ## Serialization is itself an accepted permutation. This direction works
for arbitrary well-typed syntax, including noncanonical associations of seq. -/

theorem typed_step (h : t.Typed a) (hi : i < t.size) (e : a+j ∈ (t.row i).2) (b : j ≤ i) :
    (t.row i).1 % 2 = 0 ∧ ∀ k, j ≤ k → k ≤ i → (t.row k).1 ≤ (t.row i).1 := by
  induction t generalizing a i j with
  | empty => simp [size] at hi
  | atom =>
    have := h _ e
    rw [size] at hi
    omega
  | seq l r il ir =>
    rw [size] at hi
    rw [row] at e ⊢
    split at e <;> rename_i z
    · rw [ite_eq_left z]
      obtain ⟨p,f⟩ := il h.1 z e b
      refine ⟨p,fun k u v => ?_⟩
      rw [row,ite_eq_left (by omega)]
      exact f k u v
    rw [ite_eq_right z]
    have u := scope h.2 (i-l.size) (by omega) _ e
    rw [show a+j = a+l.size+(j-l.size) by omega] at e
    obtain ⟨p,f⟩ := ir h.2 (by omega) e (by omega)
    refine ⟨p,fun k x y => ?_⟩
    rw [row,ite_eq_right (by omega)]
    exact f _ (by omega) (by omega)
  | nuTrace t p bs fw ih =>
    rw [size] at hi
    rw [row] at e ⊢
    split at e <;> rename_i z
    · rw [ite_eq_left z]
      obtain ⟨q,f⟩ := ih h.1 z e b
      refine ⟨q,fun k u v => ?_⟩
      rw [row,ite_eq_left (by omega)]
      exact f _ u v
    rw [ite_eq_right z]
    rcases List.mem_append.mp e with m|m
    · refine ⟨h.2.2.2.1 (List.ne_nil_of_mem m),fun k _ _ => ?_⟩
      rw [row]
      split
      · exact h.2.1 _ (by assumption)
      exact Nat.le_refl _
    have := h.2.2.2.2 _ m
    omega

theorem identity_checked (o : Order H id id) :
    checkRank H (List.range H.n).toArray = true := by
  have eq (v : Nat) (e : v < H.n) : val (List.range H.n).toArray v = v := by simp [val,e]
  apply check_of_order (s := id) (by simp)
  refine ⟨fun v e => ⟨by rwa [eq v e],eq v e⟩,fun v e => ⟨e,eq v e⟩,?_⟩
  intro u hu v e hv b
  rw [eq v hv,eq u hu] at b
  obtain ⟨p,g⟩ := o.jump u hu v e hv b
  refine ⟨p,fun k hk => ?_⟩
  rw [eq k hk,eq v hv,eq u hu]
  exact g k hk

theorem flatten_checked (h : t.WellTyped) :
    checkRank t.denoteGraph t.flattenRanks.toArray = true := by
  rw [flattenRanks_eq]
  apply identity_checked
  refine ⟨fun _ e => ⟨e,rfl⟩,fun _ e => ⟨e,rfl⟩,?_⟩
  intro u hu v e _ b
  have f : 0+v ∈ (t.row u).2 := by rw [Nat.zero_add]; exact e
  obtain ⟨p,d⟩ := typed_step h.1 hu f b
  exact ⟨p,fun k _ x y => d k x y⟩
#assert_std_axioms typed_step identity_checked flatten_checked

/-- The same address list is a valid order in the solver's list-based
language of dominions, before conversion to the flat checker. -/
theorem flatten_jump (h : t.WellTyped) (hi : i < t.size) (e : j ∈ (t.row i).2) :
    Jump t.denoteGraph.game false t.flattenRanks i j := by
  have hj := h.2 _ hi _ e
  rw [flattenRanks_eq]
  have idx (k : Nat) (hk : k < t.size) : (List.range t.size).idxOf k = k := by
    have n : (List.range t.size).Nodup := List.nodup_range
    have z := n.idxOf_getElem k (by simpa using hk)
    rw [List.getElem_range] at z
    exact z
  refine ⟨List.mem_range.mpr hj,?_⟩
  rw [idx _ hi,idx _ hj]
  by_cases f : i < j
  · exact .inl f
  obtain ⟨p,d⟩ := typed_step h.1 hi (j := j) (by rwa [Nat.zero_add]) (Nat.le_of_not_lt f)
  have pr (k : Nat) (hk : k < t.size) : t.denoteGraph.game.pr k = (t.row k).1 :=
    Graph.priority (H := t.denoteGraph) hk
  refine .inr ⟨by rw [pr i hi]; simp [side,p],fun k hk => ?_⟩
  have x := List.mem_range.mp hk
  rw [idx k x,pr k x,pr i hi]
  exact d k
#assert_std_axioms flatten_jump

/-! ## The two certified strategy graphs

Even occupies the initial segment. Subtract the cut on the Odd segment
and add one to its priorities. This changes polarity and preserves every
comparison, including ties. Nothing is solved again.
-/

def start (G : ParityGame) (C : SinglePermCert) (p : Bool) :=
  if p then evenCount G C else 0

def width (G : ParityGame) (C : SinglePermCert) (p : Bool) :=
  if p then G.numVerts - evenCount G C else evenCount G C

def slot (G : ParityGame) (C : SinglePermCert) (p : Bool) (v : Nat) :=
  C.r v - start G C p

def vertex (G : ParityGame) (C : SinglePermCert) (p : Bool) (i : Nat) :=
  val (inverse G C) (start G C p + i)

def regionGraph (G : ParityGame) (C : SinglePermCert) (p : Bool) : Graph :=
  let u := vertex G C p
  ⟨width G C p, fun i => G.pr (u i) + p.toNat,
    fun i => ((G.adj (u i)).filter fun v =>
      decide (G.own (u i) = p → v = C.move (u i))).map (slot G C p)⟩

variable {q : Bool} {u v : Nat}

theorem slot_spec (h : checkParitySinglePerm G C = true) (e : Region G C q v) :
    slot G C q v < width G C q ∧ vertex G C q (slot G C q v) = v ∧
    C.r v = start G C q + slot G C q v := by
  obtain ⟨a,b,d,_⟩ := (check_iff.mp h).2.2 v e.1
  rw [e.2] at d
  have z : start G C q + slot G C q v = C.r v := by
    cases q <;> simp [start,slot] at d ⊢ <;> omega
  refine ⟨?_,by rw [vertex,z]; exact b,z.symm⟩
  cases q <;> simp [width,slot,start] at d ⊢ <;> omega

theorem vertex_spec (h : checkParitySinglePerm G C = true) (hi : i < width G C q) :
    Region G C q (vertex G C q i) ∧ slot G C q (vertex G C q i) = i ∧
    C.r (vertex G C q i) = start G C q + i := by
  have cut : evenCount G C ≤ G.numVerts := by
    simpa [ParityGame.verts,evenCount] using
      (List.length_filter_le (fun v => !(C.w v)) G.verts)
  have x : start G C q + i < G.numVerts := by
    cases q <;> simp [width,start] at hi ⊢ <;> omega
  obtain ⟨b,r⟩ := inverse_right h x
  change vertex G C q i < G.numVerts at b
  change C.r (vertex G C q i) = _ at r
  refine ⟨⟨b,?_⟩,by rw [slot,r,Nat.add_sub_cancel_left],r⟩
  rw [((check_iff.mp h).2.2 _ b).2.2.1]
  change decide (evenCount G C ≤ C.r (vertex G C q i)) = q
  rw [r]
  cases q <;> simp [width,start] at hi ⊢ <;> omega

theorem region_edges (h : checkParitySinglePerm G C = true) (e : Region G C q u) :
    j ∈ (regionGraph G C q).adj (slot G C q u) ↔
      ∃ v, Step G C q u v ∧ Region G C q v ∧ slot G C q v = j := by
  simp only [regionGraph,(slot_spec h e).2.1,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨v,⟨a,b⟩,rfl⟩
    exact ⟨v,⟨a,b⟩,(active h e ⟨a,b⟩).1,rfl⟩
  · rintro ⟨v,⟨a,b⟩,_,rfl⟩
    exact ⟨v,⟨a,b⟩,rfl⟩
#assert_std_axioms slot_spec vertex_spec region_edges

theorem region_order (h : checkParitySinglePerm G C = true) (q : Bool) :
    Order (regionGraph G C q) id id := by
  refine ⟨fun _ e => ⟨e,rfl⟩,fun _ e => ⟨e,rfl⟩,?_⟩
  intro i hi j e _ back
  obtain ⟨a,b,r⟩ := vertex_spec h (q := q) (i := i) hi
  rw [← b] at e
  obtain ⟨v,st,w,z⟩ := (region_edges h a).mp e
  have rv := (slot_spec h w).2.2
  change j ≤ i at back
  obtain ⟨even,dom⟩ := (active h a st).2.resolve_left (by omega)
  simp only [regionGraph,id]
  constructor
  · cases q <;> simp [side] at even ⊢ <;> omega
  intro k hk l u
  obtain ⟨reg,_,eq⟩ := vertex_spec h (q := q) (i := k) hk
  exact Nat.add_le_add_right (dom _ reg.1 (by omega) (by omega)) _
#assert_std_axioms region_order


def decompileRegion (G : ParityGame) (C : SinglePermCert) (p : Bool) :=
  decompileIn (regionGraph G C p) id id

theorem winning_regions (h : checkParitySinglePerm G C = true) (q : Bool) :
    let D := regionGraph G C q
    let T := decompileRegion G C q
    checkRank D (List.range D.n).toArray = true ∧
    T.WellTyped ∧ T.flattenRanks = List.range D.n ∧
    Iso D T.denoteGraph id id ∧ DiagramIso D (realize T 0) id id ∧
    EvenCycles D ∧ NoOddLimsup D ∧
    (∀ v, Region G C q v → T.denoteGraph.pr (slot G C q v) = G.pr v + q.toNat) ∧
    (∀ v w, Region G C q v → Region G C q w →
      (slot G C q w ∈ T.denoteGraph.adj (slot G C q v) ↔ Step G C q v w)) := by
  intro D T
  have o := region_order h q
  obtain ⟨typed,flat,iso,diagram⟩ := o.roundTrip
  obtain ⟨cycles,plays⟩ := diagram_semantics diagram (diagram_cert typed.1)
  refine ⟨identity_checked o,typed,flat,iso,diagram,cycles,plays,?_,?_⟩
  · intro v hv
    exact (iso.priority _ (slot_spec h hv).1).trans (by
      change G.pr (vertex G C q (slot G C q v)) + q.toNat = _
      rw [(slot_spec h hv).2.1])
  intro v w hv hw
  apply (iso.edges _ (slot_spec h hv).1 _ (slot_spec h hw).1).trans
  rw [region_edges h hv]
  constructor
  · rintro ⟨x,e,r,eq⟩
    have f := (slot_spec h r).2.1
    rw [eq,(slot_spec h hw).2.1] at f
    exact f.symm ▸ e
  exact fun e => ⟨w,e,hw,rfl⟩
#assert_std_axioms winning_regions

/-! ## Necessity and executable examples -/

/-- The only edge jumps over the apex. It must survive both the inner
singleton extension and the outer cut, without a relay at rank one. -/
theorem forward_over_apex :
    let A := #[1,2,0]
    let E : Edges := fun i => if i = 0 then [2] else []
    let M := realize (shuntingYardParse A E) 0
    M.k = 3 ∧ M.edge (.mid ⟨0,by decide⟩) (.mid ⟨2,by decide⟩) = true ∧
    M.edge (.mid ⟨0,by decide⟩) (.mid ⟨1,by decide⟩) = false ∧
    M.edge (.mid ⟨2,by decide⟩) (.mid ⟨0,by decide⟩) = false := by decide
#assert_std_axioms forward_over_apex

/-- With weak right ties the split after vertex zero would be legal.
The actual interval checker accepts the edge 1 → 0, impossible across that cut. -/
#tooth weak_right_crossing :
    let A := #[4,4]
    let H : Graph := ⟨2,val A,fun i => if i = 1 then [0] else []⟩
    checkRank H #[0,1] = true ∧ val A 1 = val A 0 ∧
    (∀ k, k ≤ 1 → val A k ≤ val A 0) ∧ ¬ Dominates A 0 1 0 ∧
    argMax A 0 1 = 1 ∧ 0 ∈ H.adj 1 ∧ val (monotoneLeftBound A) 1 = 0 ∧
    ¬ (∀ u, 0 < u → u ≤ 1 → ∀ v ∈ H.adj u, 0 < v) := by
  intro A H
  refine ⟨by decide +revert,rfl,?_,?_,by decide +revert,by decide +revert,
    by decide +revert,fun f => Nat.lt_irrefl _ (f 1 (by decide) (by decide) 0 List.mem_cons_self)⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> exact Nat.le_refl _
  · intro d
    exact Nat.lt_irrefl 4 (d.strict 1 (by decide) (by decide))

/-- A single return from an odd apex to itself is already a closed odd
cycle. A return into a body need not form a cycle if there is no path back. -/
#tooth odd_feedback :
    let T := nuTrace empty 3 [0] []
    ¬ T.WellTyped ∧ 0 ∈ T.denoteGraph.adj 0 ∧ T.denoteGraph.pr 0 = 3 ∧
    (realize T 0).edge (.mid ⟨0,by decide⟩) (.mid ⟨0,by decide⟩) = true ∧
    ¬ EvenCycles T.denoteGraph := by
  intro T
  refine ⟨fun w => ?_,by decide +revert,rfl,by decide +revert,fun h => ?_⟩
  · have z : 3 % 2 = 0 := w.1.2.2.2.1 (by decide)
    contradiction
  · obtain ⟨_,p,_⟩ := h 0 (fun _ => 0) (fun _ => Nat.zero_lt_one)
      (fun _ => List.mem_cons_self)
    exact absurd p (show ¬ 3 % 2 = 0 by decide)
#assert_std_axioms weak_right_crossing odd_feedback

end Dsig.Logic.CartesianOpenFixDecompile
