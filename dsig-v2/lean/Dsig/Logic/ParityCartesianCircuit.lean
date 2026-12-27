import Dsig.Logic.ParitySinglePerm
import Dsig.Logic.WfsDualRank
import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# A Cartesian tree circuit for parity games

The graph determines the wiring. The order, inverse, moves, priority
permutation and Cartesian tree are private columns. Comparison uses the
high bit of a subtraction borrow chain. A lookup reads one private column.
-/

namespace Dsig.Logic.ParityCartesianCircuit
open Dsig.Logic.ParitySinglePerm Dsig.Logic.SimplicialNerveCocycle
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Logic.WfsDualRank (borrow64Row borrow64Row_sat_iff borrow64Eq_topBit
  computeBorrow64 computeBorrow64_spec)
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Trace := Nat → Word
abbrev Col := Fin 11

def bits (n : Nat) := n.log2+1
def cap (n : Nat) := 2^bits n
def arena (n : Nat) := 11 * cap n

theorem cap_gt (n : Nat) : n < cap n := Nat.lt_log2_self

def loc (n : Nat) (c : Col) (i : Nat) := c.val * cap n + i % cap n
def tab (n : Nat) (c : Nat) : ShoutTableDecl := ⟨bits n,1,.witnessSlice (c*cap n)⟩
def tables (n : Nat) := (List.range 11).map (tab n)

def bit (p : Bool) : Word := if p then 1#64 else 0#64

private theorem bit_inj {p q : Bool} : bit p = bit q ↔ p = q := by
  cases p <;> cases q <;> decide

private theorem loc_lt (n : Nat) (c : Col) (i : Nat) : loc n c i < arena n := by
  have t := Nat.mul_le_mul_right (cap n) (show c.val+1 ≤ 11 from c.isLt)
  rw [Nat.succ_mul] at t
  have := Nat.mod_lt i (Nat.lt_of_le_of_lt (Nat.zero_le _) (cap_gt n))
  unfold loc arena
  omega

/-- A pointer column is one of rank, left, right, root. -/
abbrev Ptr := Fin 4
def ptr (p : Ptr) : Col := ⟨p.val+1,by omega⟩

inductive Term where
  | lit (a : Nat)
  | cell (c : Col) (i : Nat)
  | read (c : Col) (p : Ptr) (i : Nat)

def Term.eval (n : Nat) (w : Trace) : Term → Word
  | lit a => .ofNat 64 a
  | cell c i => w (loc n c i)
  | read c p i => w (loc n c (w (loc n (ptr p) i)).toNat)

structure Code where
  rows : List SlabAndRow := []
  reads : List ShoutReadRow := []

def Code.join (a b : Code) : Code := ⟨a.rows++b.rows,a.reads++b.reads⟩

def Code.Holds (n : Nat) (w : Trace) (a : Code) :=
  (∀ r ∈ a.rows, r.Sat w) ∧ (∀ r ∈ a.reads, r.Sat (tables n) w)

def gate (r : SlabAndRow) : Code := ⟨[r],[]⟩

variable {n i j : Nat} {w m : Trace}

private theorem holds_join {a b : Code} :
    (a.join b).Holds n w ↔ a.Holds n w ∧ b.Holds n w := by
  simp only [Code.join,Code.Holds,forall_mem_append']
  exact and_and_and_comm

private theorem holds_gate {r : SlabAndRow} : (gate r).Holds n w ↔ r.Sat w := by
  simp [Code.Holds,gate]

def Term.emit (n i : Nat) : Term → Code
  | lit a => gate (.eqLin (.word i) (.const (.ofNat 64 a)))
  | cell c k => gate (.eqLin (.word i) (.word (loc n c k)))
  | read c p k => ⟨[],[⟨c.val,.word (loc n (ptr p) k),[.word i]⟩]⟩

def Pointers (n : Nat) (w : Trace) : Prop :=
  ∀ p k, (w (loc n (ptr p) k)).toNat < cap n

private theorem load_iff (c : Col) (p : Ptr) (k : Nat) :
    ((Term.read c p k).emit n i).Holds n w ↔
      (w (loc n (ptr p) k)).toNat < cap n ∧ w i = (Term.read c p k).eval n w := by
  have ht : (tables n)[c.val]? = some (tab n c.val) := by
    simp [tables]
  simp only [Term.emit,Code.Holds,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,true_and,and_true,ShoutReadRow.Sat,ht,Option.some.injEq,eval_word]
  constructor
  · rintro ⟨d,rfl,_,a,b⟩
    refine ⟨a,?_⟩
    have e := b 0 (by simp)
    have aux : (w (loc n (ptr p) k)).toNat < cap n := a
    unfold loc at aux
    simpa [Term.eval,loc,tab,ShoutTableDecl.entryWord,eval_word,Nat.mod_eq_of_lt aux] using e
  · rintro ⟨a,b⟩
    refine ⟨_,rfl,rfl,a,?_⟩
    intro j hj
    have z : j = 0 := by simp at hj; omega
    subst j
    unfold loc at a
    simpa [Term.eval,loc,tab,ShoutTableDecl.entryWord,eval_word,Nat.mod_eq_of_lt a] using b

private theorem load_sound {t : Term} (h : (t.emit n i).Holds n w) : w i = t.eval n w := by
  cases t with
  | read c p k => exact ((load_iff c p k).mp h).2
  | _ => simpa only [Term.emit,holds_gate,eqLin_sat_iff,eval_word,eval_const,Term.eval] using h

private theorem load_complete (h : Pointers n w) {t : Term} (e : w i = t.eval n w) :
    (t.emit n i).Holds n w := by
  cases t with
  | read c p k => exact (load_iff c p k).mpr ⟨h p k,e⟩
  | _ => simpa only [Term.emit,holds_gate,eqLin_sat_iff,eval_word,eval_const,Term.eval] using e

inductive Test where
  | lt (a b : Term)
  | neg (a : Test)
  | both (a b : Test)

namespace Test

def eval (n : Nat) (w : Trace) : Test → Bool
  | lt a b => decide ((a.eval n w).toNat < (b.eval n w).toNat)
  | neg a => !(a.eval n w)
  | both a b => a.eval n w && b.eval n w

def words : Test → Nat
  | lt _ _ => 4
  | neg a => 1+a.words
  | both a b => 1+a.words+b.words

def emit (n i : Nat) : Test → Code
  | lt a b =>
    (a.emit n (i+1)).join ((b.emit n (i+2)).join
      ((gate (borrow64Row (.word (i+1)) (.word (i+2)) (i+3))).join
       (gate (.eqLin (.word i) (.shift (i+3) (.srl 63))))))
  | neg a =>
    (gate (.eqLin (.word i) ((SlabLin.word (i+1)).xor (.const 1#64)))).join (a.emit n (i+1))
  | both a b =>
    (gate ⟨.word (i+1),.word (i+1+a.words),.word i⟩).join
      ((a.emit n (i+1)).join (b.emit n (i+1+a.words)))

private theorem cmp_iff (a b : Term) :
    ((lt a b).emit n i).Holds n w ↔
      (a.emit n (i+1)).Holds n w ∧ (b.emit n (i+2)).Holds n w ∧
      Dsig.Logic.WfsDualRank.borrow64Eq (w (i+1)) (w (i+2)) (w (i+3)) ∧
      w i = w (i+3) >>> 63 := by
  simp only [emit,holds_join,holds_gate,borrow64Row_sat_iff,eval_word,eqLin_sat_iff,
    eval_shift,eval_srl _ _ (by decide : (63 : UInt8).toNat < 64),
    show (63 : UInt8).toNat = 63 from rfl]

private theorem neg_iff (a : Test) : ((neg a).emit n i).Holds n w ↔
    w i = w (i+1) ^^^ 1#64 ∧ (a.emit n (i+1)).Holds n w := by
  simp only [emit,holds_join,holds_gate,eqLin_sat_iff,eval_word,eval_xor,eval_const]

private theorem both_iff (a b : Test) : ((both a b).emit n i).Holds n w ↔
    w i = w (i+1) &&& w (i+1+a.words) ∧
    (a.emit n (i+1)).Holds n w ∧ (b.emit n (i+1+a.words)).Holds n w := by
  simp only [emit,holds_join,holds_gate,SlabAndRow.Sat,eval_word,BitVec.xor_eq_zero_iff]
  rw [eq_comm]

private theorem bit_neg (p : Bool) : bit (!p) = bit p ^^^ 1#64 := by cases p <;> decide
private theorem bit_and (p q : Bool) : bit (p && q) = bit p &&& bit q := by
  cases p <;> cases q <;> decide

theorem sound {t : Test} (h : (t.emit n i).Holds n w) : w i = bit (t.eval n w) := by
  induction t generalizing i with
  | lt a b =>
    obtain ⟨x,y,z,r⟩ := (cmp_iff a b).mp h
    rw [r,borrow64Eq_topBit z,load_sound x,load_sound y]
    simp [eval,bit]
  | neg a ih =>
    obtain ⟨x,y⟩ := (neg_iff a).mp h
    rw [x,ih y,eval,bit_neg]
  | both a b u v =>
    obtain ⟨x,y,z⟩ := (both_iff a b).mp h
    rw [x,u y,v z,eval,bit_and]
#assert_std_axioms sound

/-- Preorder layout of the witness for a comparison expression. -/
def fill (n : Nat) (w : Trace) : Test → List Word
  | lt a b => [bit ((lt a b).eval n w),a.eval n w,b.eval n w,computeBorrow64 (a.eval n w) (b.eval n w)]
  | neg a => bit ((neg a).eval n w) :: a.fill n w
  | both a b => bit ((both a b).eval n w) :: (a.fill n w ++ b.fill n w)

theorem fill_length (t : Test) : (t.fill n w).length = t.words := by
  induction t <;> simp only [fill,words,List.length_cons,List.length_nil,List.length_append, *] <;> omega

def At (w : Trace) (i : Nat) (l : List Word) := ∀ j, ∀ h : j < l.length, w (i+j) = l[j]

private theorem at_cons {x : Word} {l : List Word} :
    At w i (x::l) ↔ w i = x ∧ At w (i+1) l := by
  refine ⟨fun h => ⟨h 0 (by simp),fun k hk => ?_⟩,fun ⟨a,b⟩ j hj => ?_⟩
  · rw [show i+1+k = i+(k+1) by omega]
    exact h (k+1) (by simpa using hk)
  cases j with
  | zero => exact a
  | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b j (by simpa using hj)

private theorem at_append {a b : List Word} (h : At w i (a++b)) :
    At w i a ∧ At w (i+a.length) b := by
  constructor
  · intro j hj
    have z := h j (by simp; omega)
    rw [List.getElem_append_left hj] at z
    exact z
  · intro j hj
    have z := h (a.length+j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at z
    simpa [Nat.add_assoc] using z

theorem complete (p : Pointers n w) (t : Test) (f : At w i (t.fill n w)) :
    (t.emit n i).Holds n w := by
  induction t generalizing i with
  | lt a b =>
    simp only [fill,at_cons] at f
    obtain ⟨x,y,z,r,_⟩ := f
    have g := computeBorrow64_spec (a.eval n w) (b.eval n w)
    apply (cmp_iff a b).mpr
    refine ⟨load_complete p y,load_complete p z,?_,?_⟩
    · change w (i+3) = _ at r
      rw [r,y,z]; exact g
    change w (i+3) = _ at r
    rw [r,borrow64Eq_topBit g,x]
    simp [eval,bit]
  | neg a ih =>
    obtain ⟨x,y⟩ := at_cons.mp f
    exact (neg_iff a).mpr ⟨by rw [x,eval,bit_neg,← sound (ih y)],ih y⟩
  | both a b u v =>
    obtain ⟨x,y⟩ := at_cons.mp f
    obtain ⟨z,r⟩ := at_append y
    rw [fill_length] at r
    exact (both_iff a b).mpr ⟨by rw [x,eval,bit_and,← sound (u z),← sound (v r)],u z,v r⟩
#assert_std_axioms complete

def le (a b : Term) := neg (lt b a)
def same (a b : Term) := both (le a b) (le b a)
def either (a b : Test) := neg (both (neg a) (neg b))
def imp (a b : Test) := neg (both a (neg b))

def every (f : Nat → Test) : List Nat → Test
  | [] => lt (.lit 0) (.lit 1)
  | x::xs => both (f x) (every f xs)

def any (f : Nat → Test) (l : List Nat) := neg (every (fun x => neg (f x)) l)

theorem eval_lt (a b : Term) :
    (lt a b).eval n w = true ↔ (a.eval n w).toNat < (b.eval n w).toNat := by simp [eval]
theorem eval_le (a b : Term) :
    (le a b).eval n w = true ↔ (a.eval n w).toNat ≤ (b.eval n w).toNat := by simp [le,eval]
theorem eval_same (a b : Term) :
    (same a b).eval n w = true ↔ (a.eval n w).toNat = (b.eval n w).toNat := by
  rw [same,eval,Bool.and_eq_true,eval_le,eval_le]; omega
theorem eval_both (a b : Test) :
    (both a b).eval n w = true ↔ a.eval n w = true ∧ b.eval n w = true := by simp [eval]
theorem eval_either (a b : Test) :
    (either a b).eval n w = true ↔ a.eval n w = true ∨ b.eval n w = true := by
  simp only [either,eval]
  cases a.eval n w <;> cases b.eval n w <;> decide
theorem eval_imp (a b : Test) :
    (imp a b).eval n w = true ↔ (a.eval n w = true → b.eval n w = true) := by
  simp only [imp,eval]
  cases a.eval n w <;> cases b.eval n w <;> decide
theorem eval_every (f : Nat → Test) (l : List Nat) :
    (every f l).eval n w = true ↔ ∀ x ∈ l, (f x).eval n w = true := by
  induction l with
  | nil => exact iff_of_true (by rfl) (by simp)
  | cons x xs ih => simp only [every,eval_both,ih,List.forall_mem_cons]

theorem eval_any (f : Nat → Test) (l : List Nat) :
    (any f l).eval n w = true ↔ ∃ x ∈ l, (f x).eval n w = true := by
  rw [any,eval,Bool.not_eq_true',Bool.eq_false_iff,Ne,eval_every]
  simp [eval]

end Test

def realize (n : Nat) (m : Trace) (t : Test) : Trace :=
  let aux := (t.fill n m).toArray
  fun i => if i < arena n then m i else aux[i-arena n]?.getD 0#64

theorem realize_input (m : Trace) (t : Test) (e : i < arena n) :
    realize n m t i = m i := by simp [realize,e]

private theorem realize_term (m : Trace) (t : Test) (a : Term) :
    a.eval n (realize n m t) = a.eval n m := by
  cases a <;> simp only [Term.eval,realize_input _ _ (loc_lt _ _ _)]

private theorem realize_eval (m : Trace) (t s : Test) :
    s.eval n (realize n m t) = s.eval n m := by
  induction s <;> simp only [Test.eval,realize_term, *]

private theorem realize_fill (m : Trace) (t s : Test) :
    s.fill n (realize n m t) = s.fill n m := by
  induction s <;> simp only [Test.fill,realize_eval,realize_term, *]

theorem realize_holds (p : Pointers n m) (t : Test) :
    (t.emit n (arena n)).Holds n (realize n m t) := by
  apply Test.complete
  · intro a b; rw [realize_input _ _ (loc_lt _ _ _)]; exact p _ _
  rw [realize_fill]
  intro j h
  simp [realize, Nat.not_lt_of_le (Nat.le_add_right (arena n) j),h]
#assert_std_axioms realize_holds

/-! ## Relational specification of the eleven columns

In order the columns hold the winning bit, rank, left child, right child,
root, chosen destination, inverse rank, priority in rank order, left and
right endpoints, and the number of Even vertices. Only row zero is used
for the two scalars. Unused child pointers are ignored.
-/

abbrev Matrix := Col → Nat → Nat
def matrix (n : Nat) (w : Trace) : Matrix := fun c k => (w (loc n c k)).toNat

variable {G : ParityGame} {M : Matrix} {v u : Nat}

def Fits (G : ParityGame) : Prop :=
  G.numVerts < 2^64 ∧ ∀ v, v < G.numVerts → G.pr v < 2^64

def Header (n : Nat) (M : Matrix) :=
  M 10 0 ≤ n ∧ (0 < n → M 4 0 < n ∧ M 8 (M 4 0) = 0 ∧ M 9 (M 4 0) = n-1)

def Branch (n : Nat) (M : Matrix) (i : Nat) :=
  M 8 i ≤ i ∧ i ≤ M 9 i ∧ M 9 i < n ∧
  (M 8 i < i → M 2 i < n ∧ M 8 (M 2 i) = M 8 i ∧ M 9 (M 2 i) = i-1 ∧ M 7 (M 2 i) ≤ M 7 i) ∧
  (i < M 9 i → M 3 i < n ∧ M 8 (M 3 i) = i+1 ∧ M 9 (M 3 i) = M 9 i ∧ M 7 (M 3 i) < M 7 i)

def Edge (G : ParityGame) (M : Matrix) (v u : Nat) :=
  M 0 u = M 0 v ∧ (M 1 v < M 1 u ∨
    (side (G.pr v)).toNat = M 0 v ∧ M 8 (M 1 v) ≤ M 1 u)

def Vertex (G : ParityGame) (M : Matrix) (v : Nat) :=
  M 1 v < G.numVerts ∧ M 6 (M 1 v) = v ∧ M 7 (M 1 v) = G.pr v ∧
  M 5 v < G.numVerts ∧
  (M 10 0 ≤ M 1 v → M 0 v = 1) ∧ (M 1 v < M 10 0 → M 0 v = 0) ∧
  ((G.own v).toNat = M 0 v → ∃ u ∈ G.adj v, M 5 v = u ∧ Edge G M v u) ∧
  ((G.own v).toNat ≠ M 0 v → ∀ u ∈ G.adj v, Edge G M v u)

def Valid (G : ParityGame) (M : Matrix) :=
  Header G.numVerts M ∧ ∀ v, v < G.numVerts → Branch G.numVerts M v ∧ Vertex G M v

open Test Term

def header (n : Nat) :=
  both (le (cell 10 0) (lit n)) (imp (lt (lit 0) (lit n))
    (both (lt (cell 4 0) (lit n)) (both (same (read 8 3 0) (lit 0)) (same (read 9 3 0) (lit (n-1))))))

def branch (n i : Nat) :=
  both (le (cell 8 i) (lit i)) (both (le (lit i) (cell 9 i)) (both (lt (cell 9 i) (lit n))
    (both
      (imp (lt (cell 8 i) (lit i))
        (both (lt (cell 2 i) (lit n)) (both (same (read 8 1 i) (cell 8 i))
          (both (same (read 9 1 i) (lit (i-1))) (le (read 7 1 i) (cell 7 i))))))
      (imp (lt (lit i) (cell 9 i))
        (both (lt (cell 3 i) (lit n)) (both (same (read 8 2 i) (lit (i+1)))
          (both (same (read 9 2 i) (cell 9 i)) (lt (read 7 2 i) (cell 7 i)))))))))

def edge (G : ParityGame) (v u : Nat) :=
  both (same (cell 0 u) (cell 0 v)) (either (lt (cell 1 v) (cell 1 u))
    (both (same (lit (side (G.pr v)).toNat) (cell 0 v)) (le (read 8 0 v) (cell 1 u))))

def vertex (G : ParityGame) (v : Nat) :=
  both (lt (cell 1 v) (lit G.numVerts)) (both (same (read 6 0 v) (lit v))
  (both (same (read 7 0 v) (lit (G.pr v))) (both (lt (cell 5 v) (lit G.numVerts))
  (both (imp (le (cell 10 0) (cell 1 v)) (same (cell 0 v) (lit 1)))
  (both (imp (lt (cell 1 v) (cell 10 0)) (same (cell 0 v) (lit 0)))
  (both (imp (same (lit (G.own v).toNat) (cell 0 v))
          (Test.any (fun u => both (same (cell 5 v) (lit u)) (edge G v u)) (G.adj v)))
        (imp (neg (same (lit (G.own v).toNat) (cell 0 v)))
          (every (edge G v) (G.adj v)))))))))

def constraints (G : ParityGame) :=
  both (header G.numVerts) (every (fun v => both (branch G.numVerts v) (vertex G v)) G.verts)

private theorem literal {k : Nat} (h : k < 2^64) : ((lit k).eval n w).toNat = k := by
  simp only [Term.eval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem bit_small (p : Bool) : p.toNat < 2^64 := by cases p <;> decide

private theorem header_eval (h : n < 2^64) :
    (header n).eval n w = true ↔ Header n (matrix n w) := by
  simp only [header,eval_both,eval_le,eval_lt,eval_imp,eval_same,literal h,
    literal (by decide : 0 < 2^64),literal (show n-1 < 2^64 by omega)]
  rfl

private theorem branch_eval (h : n < 2^64) (e : i < n) :
    (branch n i).eval n w = true ↔ Branch n (matrix n w) i := by
  simp only [branch,eval_both,eval_le,eval_lt,eval_imp,eval_same,literal h,
    literal (show i < 2^64 by omega),literal (show i-1 < 2^64 by omega),
    literal (show i+1 < 2^64 by omega)]
  rfl

private theorem edge_eval (G : ParityGame) (v u : Nat) :
    (edge G v u).eval n w = true ↔ Edge G (matrix n w) v u := by
  simp only [edge,eval_both,eval_either,eval_le,eval_lt,eval_same,literal (bit_small _)]
  rfl

private theorem eval_neg (a : Test) :
    a.neg.eval n w = true ↔ ¬ a.eval n w = true := by simp [Test.eval]

private theorem vertex_eval (wf : G.WF) (fit : Fits G) (e : v < G.numVerts) :
    (vertex G v).eval n w = true ↔ Vertex G (matrix n w) v := by
  have small := fit.1
  have ev (u : Nat) (hu : u ∈ G.adj v) :
      ((lit u).eval n w).toNat = u := literal (Nat.lt_trans (ParityGame.closed wf e hu) small)
  simp only [vertex,eval_both,eval_le,eval_lt,eval_same,eval_imp,eval_neg,eval_any,eval_every,
    edge_eval,literal small,literal (Nat.lt_trans e small),literal (fit.2 _ e),
    literal (by decide : 0 < 2^64),literal (by decide : 1 < 2^64),literal (bit_small _)]
  unfold Vertex
  have ex : (∃ u ∈ G.adj v, ((cell 5 v).eval n w).toNat = ((lit u).eval n w).toNat ∧
      Edge G (matrix n w) v u) ↔
      ∃ u ∈ G.adj v, matrix n w 5 v = u ∧ Edge G (matrix n w) v u := by
    constructor
    · rintro ⟨u,hu,t,b⟩
      rw [ev u hu] at t; exact ⟨_,hu,t,b⟩
    · rintro ⟨u,hu,t,b⟩
      exact ⟨_,hu,by rw [ev u hu]; exact t,b⟩
  rw [ex]
  rfl

theorem constraints_iff (wf : G.WF) (fit : Fits G) :
    (constraints G).eval G.numVerts w = true ↔ Valid G (matrix G.numVerts w) := by
  simp only [constraints,eval_both,header_eval fit.1,eval_every,ParityGame.verts,List.mem_range,Valid]
  exact ⟨fun ⟨a,b⟩ => ⟨a,fun v e => ⟨(branch_eval fit.1 e).mp (b v e).1,
    (vertex_eval wf fit e).mp (b v e).2⟩⟩, fun ⟨a,b⟩ => ⟨a,fun v e =>
      ⟨(branch_eval fit.1 e).mpr (b v e).1,(vertex_eval wf fit e).mpr (b v e).2⟩⟩⟩
#assert_std_axioms constraints_iff

/-! ## Decoding an arbitrary satisfying assignment -/

def column (n : Nat) (M : Matrix) (c : Col) := Array.ofFn fun i : Fin n => M c i

theorem col_read (M : Matrix) (c : Col) (e : i < n) :
    val (column n M c) i = M c i := by simp [val,column,e]

def tree (n : Nat) (M : Matrix) : CartesianSpine (column n M 7) :=
  ⟨if n = 0 then none else some (M 4 0),
   Array.ofFn fun i : Fin n => if M 8 i < i.val then some (M 2 i) else none,
   Array.ofFn fun i : Fin n => if i.val < M 9 i then some (M 3 i) else none,
   column n M 8,column n M 9⟩

private theorem tree_checked (a : Header n M) (b : ∀ i, i < n → Branch n M i) :
    (tree n M).check = true := by
  apply CartesianSpine.check_iff.mpr
  have sz : (column n M 7).size = n := Array.size_ofFn
  constructor
  · refine ⟨by simp [tree,column],by simp [tree,column],by simp [tree,column],by simp [tree,column],?_⟩
    rw [sz]
    by_cases z : n = 0
    · simp [tree,z]
    obtain ⟨r,l,h⟩ := a.2 (by omega)
    rw [ite_eq_right z]
    simp only [tree, z, ↓reduceIte,CartesianSpine.Node,Option.getD_some,sz,
      CartesianSpine.lo,CartesianSpine.hi,col_read M _ r,r,l,h,and_self]
  intro i hi
  rw [sz] at hi
  obtain ⟨l,r,f,u,t⟩ := b i hi
  have x : (tree n M).lc i = if M 8 i < i then some (M 2 i) else none := by
    simp [tree,CartesianSpine.lc,hi]
  have y : (tree n M).rc i = if i < M 9 i then some (M 3 i) else none := by
    simp [tree,CartesianSpine.rc,hi]
  unfold CartesianSpine.Row
  rw [sz,x,y]
  simp only [tree,CartesianSpine.lo,CartesianSpine.hi,col_read M _ hi]
  refine ⟨l,r,f,?_,?_⟩
  · split <;> rename_i z
    · obtain ⟨q,j,k,g⟩ := u z
      simp only [CartesianSpine.Node,CartesianSpine.lo,CartesianSpine.hi,Option.getD_some,
        col_read M _ q,sz]
      exact ⟨⟨trivial,q,j,k⟩,g⟩
    · rfl
  · split <;> rename_i z
    · obtain ⟨q,j,k,g⟩ := t z
      simp only [CartesianSpine.Node,CartesianSpine.lo,CartesianSpine.hi,Option.getD_some,
        col_read M _ q,sz]
      exact ⟨⟨trivial,q,j,k⟩,g⟩
    · rfl

def decode (G : ParityGame) (M : Matrix) : SinglePermCert :=
  ⟨Array.ofFn fun i : Fin G.numVerts => decide (M 0 i = 1),
    column G.numVerts M 5, column G.numVerts M 1⟩

private theorem decode_at (a : Valid G M) (e : v < G.numVerts) :
    let C := decode G M
    C.r v = M 1 v ∧ C.move v = M 5 v ∧ (C.w v).toNat = M 0 v ∧
    C.w v = decide (M 10 0 ≤ C.r v) := by
  have r : (decode G M).r v = M 1 v := col_read _ _ e
  have t : (decode G M).w v = decide (M 0 v = 1) := by simp [decode, SinglePermCert.w,e]
  refine ⟨r,col_read _ _ e,?_⟩
  obtain ⟨_,_,_,_,x,y,_⟩ := (a.2 v e).2
  rw [r,t]
  by_cases h : M 10 0 ≤ M 1 v
  · simp [h,x h]
  simp [h,y (by omega)]

private theorem rank_data (a : Valid G M) :
    let C := decode G M
    (G.verts.map C.r).Perm G.verts ∧
    ∀ v, v < G.numVerts → C.r v < G.numVerts ∧ val (inverse G C) (C.r v) = v := by
  let C := decode G M
  have rng (v : Nat) (e : v < G.numVerts) : C.r v < G.numVerts := by
    rw [(decode_at a e).1]; exact (a.2 v e).2.1
  have inv (v : Nat) (e : v < G.numVerts) : M 6 (C.r v) = v := by
    rw [(decode_at a e).1]; exact (a.2 v e).2.2.1
  have inj (i : Nat) (h : i < G.numVerts) (j : Nat) (g : j < G.numVerts) (q : C.r i = C.r j) :
      i = j := (inv i h).symm.trans ((congrArg (M 6) q).trans (inv j g))
  exact ⟨ranks_perm rng inj,fun v e => ⟨rng v e,scatter_read rng inj _ (Nat.le_refl _) e⟩⟩

theorem decoded_bounds (a : Valid G M) :
    bounds G (decode G M) = column G.numVerts M 8 := by
  let C := decode G M
  have eq : priorities G C = column G.numVerts M 7 := by
    apply Array.ext (priorities_size.trans Array.size_ofFn.symm)
    intro i hi hj
    have e : i < G.numVerts := by rw [priorities_size] at hi; exact hi
    have key : val (priorities G C) i = M 7 i := by
      have h := (rank_data a).1.mem_iff.mpr (List.mem_range.mpr e)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have t := List.mem_range.mp hv
      obtain ⟨x,y⟩ := (rank_data a).2 v t
      rw [readPr x y,(decode_at a t).1]
      exact (a.2 v t).2.2.2.1.symm
    rw [Array.getElem_ofFn]
    simpa only [val,Array.getElem?_eq_getElem hi,Option.getD_some] using key
  unfold bounds
  rw [eq]
  exact CartesianSpine.monotoneLeftBound_eq (tree_checked a.1 (fun i e => (a.2 i e).1))
#assert_std_axioms decoded_bounds

private theorem nat_bool {p q : Bool} : p.toNat = q.toNat ↔ p = q := by
  cases p <;> cases q <;> decide

private theorem edge_iff (a : Valid G M) (e : v < G.numVerts) (f : u < G.numVerts) :
    Edge G M v u ↔ Legal G (decode G M) (bounds G (decode G M)) v u := by
  obtain ⟨x,_,y,_⟩ := decode_at a e
  obtain ⟨t,_,z,_⟩ := decode_at a f
  unfold Edge Legal
  rw [decoded_bounds a,x,t,col_read M _ (a.2 v e).2.1,← y,← z,nat_bool,nat_bool]

theorem decode_checked (wf : G.WF) (a : Valid G M) :
    checkParitySinglePerm G (decode G M) = true := by
  let C := decode G M
  obtain ⟨perm,r⟩ := rank_data a
  have cut := cut_eq a.1.1 perm (fun _ e => (decode_at a e).2.2.2)
  refine ParitySinglePerm.check_iff.mpr ⟨wf,by simp [Sized,decode,column],?_⟩
  intro v e
  obtain ⟨_,b,c,d⟩ := decode_at a e
  obtain ⟨_,_,_,f,_,_,g,t⟩ := (a.2 v e).2
  refine ⟨(r v e).1,(r v e).2,by rw [cut]; exact d,by rw [b]; exact f,?_⟩
  split <;> rename_i o
  · obtain ⟨u,hu,q,z⟩ := g ((nat_bool.mpr o).trans c)
    rw [b,q]
    exact ⟨hu,(edge_iff a e (ParityGame.closed wf e hu)).mp z⟩
  intro u hu
  exact (edge_iff a e (ParityGame.closed wf e hu)).mp
    (t (fun h => o (nat_bool.mp (h.trans c.symm))) u hu)
#assert_std_axioms decode_checked

/-! ## Filling the private columns from a checked order -/

variable {C : SinglePermCert}
abbrev Spine (G : ParityGame) (C : SinglePermCert) := CartesianSpine (priorities G C)
variable {T : Spine G C}

def fields (G : ParityGame) (C : SinglePermCert) (T : Spine G C) (i : Nat) (c : Col) : Nat :=
  match c.val with
  | 0 => (C.w i).toNat
  | 1 => C.r i
  | 2 => (T.lc i).getD 0
  | 3 => (T.rc i).getD 0
  | 4 => T.root.getD 0
  | 5 => C.move i
  | 6 => val (inverse G C) i
  | 7 => val (priorities G C) i
  | 8 => T.lo i
  | 9 => T.hi i
  | _ => evenCount G C

def data (G : ParityGame) (C : SinglePermCert) (T : Spine G C) : Matrix :=
  fun c i => let j := i % cap G.numVerts
             if j < G.numVerts then fields G C T j c else 0

private theorem field_at (e : i < G.numVerts) (T : Spine G C) (c : Col) :
    data G C T c i = fields G C T i c := by
  simp [data,Nat.mod_eq_of_lt (Nat.lt_trans e (cap_gt _)),e]

private theorem root_info (t : T.check = true) (e : 0 < G.numVerts) :
    T.root.getD 0 < G.numVerts ∧ T.lo (T.root.getD 0) = 0 ∧
    T.hi (T.root.getD 0) = G.numVerts-1 := by
  have h := (CartesianSpine.check_iff.mp t).1.2.2.2.2
  unfold CartesianSpine.Node at h
  rw [priorities_size,ite_eq_right (by omega)] at h
  exact h.2

private theorem cut_bound (G : ParityGame) (C : SinglePermCert) : evenCount G C ≤ G.numVerts := by
  have h := List.length_filter_le (fun v => !(C.w v)) G.verts
  simpa only [evenCount,ParityGame.verts,List.length_range] using h

private theorem data_header (t : T.check = true) : Header G.numVerts (data G C T) := by
  by_cases e : 0 < G.numVerts
  · obtain ⟨r,l,b⟩ := root_info t e
    have z : data G C T 4 0 = T.root.getD 0 := field_at e T 4
    refine ⟨by rw [field_at e]; exact cut_bound G C,fun _ => ?_⟩
    rw [z,field_at r,field_at r]
    exact ⟨r,l,b⟩
  · simp [Header,data,e]

private theorem data_branch (t : T.check = true) (e : i < G.numVerts) :
    Branch G.numVerts (data G C T) i := by
  have sz := priorities_size (G := G) (C := C)
  obtain ⟨a,b,c,l,r⟩ := (CartesianSpine.check_iff.mp t).2 i (by omega)
  rw [sz] at c
  unfold Branch
  simp only [field_at e]
  refine ⟨a,b,c,fun h => ?_,fun h => ?_⟩
  · rw [ite_eq_left (show T.lo i < i from h)] at l
    have q : fields G C T i 2 < G.numVerts := Nat.lt_of_lt_of_eq l.1.2.1 sz
    rw [field_at q,field_at q,field_at q]
    exact ⟨q,l.1.2.2.1,l.1.2.2.2,l.2⟩
  · rw [ite_eq_left (show i < T.hi i from h)] at r
    have q : fields G C T i 3 < G.numVerts := Nat.lt_of_lt_of_eq r.1.2.1 sz
    rw [field_at q,field_at q,field_at q]
    exact ⟨q,r.1.2.2.1,r.1.2.2.2,r.2⟩

private theorem data_edge (t : T.check = true) (e : v < G.numVerts) (f : u < G.numVerts)
    (r : C.r v < G.numVerts) (h : Legal G C (bounds G C) v u) : Edge G (data G C T) v u := by
  have x : fields G C T v 1 < G.numVerts := r
  unfold Edge
  simp only [field_at e,field_at f,field_at x]
  unfold Legal bounds at h
  rw [CartesianSpine.monotoneLeftBound_eq t] at h
  refine ⟨nat_bool.mpr h.1,?_⟩
  rcases h.2 with a|⟨a,b⟩
  · exact .inl a
  exact .inr ⟨nat_bool.mpr a,b⟩

private theorem data_vertex (h : checkParitySinglePerm G C = true) (t : T.check = true)
    (e : v < G.numVerts) : Vertex G (data G C T) v := by
  obtain ⟨wf,_,g⟩ := ParitySinglePerm.check_iff.mp h
  obtain ⟨r,inv,a,b,m⟩ := g v e
  have x : fields G C T v 1 < G.numVerts := r
  have y : 0 < G.numVerts := by omega
  unfold Vertex
  simp only [field_at e,field_at x,field_at y]
  refine ⟨r,inv,readPr r inv,b,?_,?_,?_,?_⟩
  · change evenCount G C ≤ C.r v → (C.w v).toNat = 1
    intro z; simp [a,z]
  · change C.r v < evenCount G C → (C.w v).toNat = 0
    intro z; simp [a,Nat.not_le_of_lt z]
  · intro o
    have q : G.own v = C.w v := nat_bool.mp o
    rw [ite_eq_left q] at m
    exact ⟨_,m.1,rfl,data_edge t e b r m.2⟩
  intro o u hu
  rw [ite_eq_right (show G.own v ≠ C.w v from fun z => o (nat_bool.mpr z))] at m
  exact data_edge t e (ParityGame.closed wf e hu) r (m u hu)

theorem data_valid (h : checkParitySinglePerm G C = true) (t : T.check = true) :
    Valid G (data G C T) :=
  ⟨data_header t,fun _ e => ⟨data_branch t e,data_vertex h t e⟩⟩
#assert_std_axioms data_valid

private theorem ptr_bound (h : checkParitySinglePerm G C = true) (t : T.check = true)
    (e : i < G.numVerts) (p : Ptr) : fields G C T i (ptr p) < G.numVerts := by
  have sz := priorities_size (G := G) (C := C)
  obtain ⟨_,_,_,l,r⟩ := (CartesianSpine.check_iff.mp t).2 i (by omega)
  have casesP : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
  rcases casesP with rfl|rfl|rfl|rfl
  · exact ((ParitySinglePerm.check_iff.mp h).2.2 i e).1
  · change (T.lc i).getD 0 < G.numVerts
    split at l
    · exact Nat.lt_of_lt_of_eq l.1.2.1 sz
    rw [l]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) e
  · change (T.rc i).getD 0 < G.numVerts
    split at r
    · exact Nat.lt_of_lt_of_eq r.1.2.1 sz
    rw [r]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) e
  exact (root_info t (by omega)).1

private theorem small (fit : Fits G) (h : checkParitySinglePerm G C = true) (t : T.check = true)
    (c : Col) (e : i < G.numVerts) : fields G C T i c < 2^64 := by
  have sz := priorities_size (G := G) (C := C)
  have ⟨l,r,b,_⟩ := (CartesianSpine.check_iff.mp t).2 i (by omega)
  have y := fit.1
  have g := (ParitySinglePerm.check_iff.mp h).2.2
  have perm := ranks_perm (G := G) (C := C) (fun j hj => (g j hj).1)
    (fun _ a _ b => rank_injective h a b)
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr e))
  have z := List.mem_range.mp hv
  have x : val (inverse G C) i = v := eq ▸ (g v z).2.1
  have u : val (priorities G C) i = G.pr v := eq ▸ readPr (g v z).1 (g v z).2.1
  have casesC : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨
      c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by revert c; decide
  rcases casesC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bit_small _
  · exact Nat.lt_trans (ptr_bound h t e 0) y
  · exact Nat.lt_trans (ptr_bound h t e 1) y
  · exact Nat.lt_trans (ptr_bound h t e 2) y
  · exact Nat.lt_trans (ptr_bound h t e 3) y
  · exact Nat.lt_trans (g i e).2.2.2.1 y
  · change val (inverse G C) i < _; omega
  · change val (priorities G C) i < _; rw [u]; exact fit.2 _ z
  · change T.lo i < _; omega
  · change T.hi i < _; omega
  exact Nat.lt_of_le_of_lt (cut_bound G C) y

def store (n : Nat) (M : Matrix) : Trace := fun j =>
  .ofNat 64 (M ⟨(j / cap n) % 11, Nat.mod_lt _ (by decide)⟩ (j % cap n))

theorem store_data (fit : Fits G) (h : checkParitySinglePerm G C = true) (t : T.check = true) :
    matrix G.numVerts (store G.numVerts (data G C T)) = data G C T := by
  funext c i
  let n := G.numVerts
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (cap_gt n)
  have div : loc n c i / cap n = c.val := by
    unfold loc
    rw [Nat.mul_comm, Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.mod_lt i pos),Nat.add_zero]
  have md : loc n c i % cap n = i % cap n := by
    unfold loc
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_mod]
  change (store n (data G C T) (loc n c i)).toNat = _
  unfold store
  simp only [div,md,Nat.mod_eq_of_lt c.isLt,Fin.eta,BitVec.toNat_ofNat]
  unfold data
  simp only [show cap n = cap G.numVerts from rfl,Nat.mod_mod]
  split
  · exact Nat.mod_eq_of_lt (small fit h t c (by assumption))
  · rfl
#assert_std_axioms store_data

theorem store_ptr (fit : Fits G) (h : checkParitySinglePerm G C = true) (t : T.check = true) :
    Pointers G.numVerts (store G.numVerts (data G C T)) := by
  intro p k
  change matrix G.numVerts _ (ptr p) k < _
  rw [store_data fit h t]
  unfold data
  dsimp only
  split
  · exact Nat.lt_trans (ptr_bound h t (by assumption) p) (cap_gt _)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (cap_gt _)
#assert_std_axioms store_ptr

/-! ## Public interface -/

def emitParitySinglePermCircuit (G : ParityGame) : SlabCircuit :=
  let t := constraints G
  let b := arena G.numVerts
  let code := t.emit G.numVerts b
  { numWords := b + t.words
    pubIoWords := G.verts.map (loc G.numVerts 0)
    andRows := SlabAndRow.eqLin (.word b) (.const 1#64) :: code.rows
    shoutTables := tables G.numVerts
    shoutReads := code.reads }

def publicBits (G : ParityGame) (C : SinglePermCert) := G.verts.map fun v => bit (C.w v)
def parityWinPubIo (G : ParityGame) := publicBits G (solveParityCertifying G)

def witness (G : ParityGame) (C : SinglePermCert) (T : Spine G C) :=
  realize G.numVerts (store G.numVerts (data G C T)) (constraints G)

def generateWitness (G : ParityGame) : Trace :=
  let C := solveParityCertifying G
  witness G C (CartesianSpine.build (priorities G C))

variable {pub : List Word}

private theorem sat_iff :
    (emitParitySinglePermCircuit G).Sat pub w ↔
    pub = G.verts.map (fun v => w (loc G.numVerts 0 v)) ∧
    w (arena G.numVerts) = 1#64 ∧
    ((constraints G).emit G.numVerts (arena G.numVerts)).Holds G.numVerts w := by
  rw [sat_iff_pubIo]
  simp only [emitParitySinglePermCircuit, SlabCircuit.allAndRows, SlabCircuit.allShoutReads,
    List.map_map,Function.comp_def,List.flatMap_nil,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,forall_const,eqLin_sat_iff,eval_word,eval_const,
    Code.Holds,true_and,and_assoc]

private theorem word_bit {x : Word} {p : Bool} (e : x.toNat = p.toNat) : x = bit p := by
  apply BitVec.eq_of_toNat_eq
  rw [e]; cases p <;> rfl

theorem witness_sat (fit : Fits G) (h : checkParitySinglePerm G C = true) (t : T.check = true) :
    (emitParitySinglePermCircuit G).Sat (publicBits G C) (witness G C T) := by
  have g := realize_holds (store_ptr fit h t) (constraints G)
  have x := store_data fit h t
  have wf := (ParitySinglePerm.check_iff.mp h).1
  have a : (constraints G).eval G.numVerts (store G.numVerts (data G C T)) = true :=
    (constraints_iff wf fit).mpr (by rw [x]; exact data_valid h t)
  apply sat_iff.mpr
  refine ⟨?_,?_,g⟩
  · apply List.map_congr_left
    intro i hi
    unfold witness
    rw [realize_input _ _ (loc_lt _ _ _)]
    apply Eq.symm
    apply word_bit
    change matrix G.numVerts _ 0 i = _
    rw [x,field_at (List.mem_range.mp hi)]
    rfl
  · unfold witness
    rw [Test.sound g,realize_eval,a]; rfl
#assert_std_axioms witness_sat

theorem generateWitness_sat (wf : G.WF) (fit : Fits G) :
    (emitParitySinglePermCircuit G).Sat (parityWinPubIo G) (generateWitness G) :=
  witness_sat fit (solveParityCertifying_complete wf) (CartesianSpine.build_checked _)
#assert_std_axioms generateWitness_sat

theorem circuit_sound (wf : G.WF) (fit : Fits G) (h : (emitParitySinglePermCircuit G).Sat pub w) :
    pub = parityWinPubIo G := by
  obtain ⟨e,r,z⟩ := sat_iff.mp h
  have t : (constraints G).eval G.numVerts w = true :=
    bit_inj.mp ((Test.sound z).symm.trans r)
  have g := (constraints_iff wf fit).mp t
  have c := decode_checked wf g
  rw [e]
  apply List.map_congr_left
  intro i hi
  have f := List.mem_range.mp hi
  rw [← winners_unique c (solveParityCertifying_complete wf) f]
  exact word_bit (decode_at g f).2.2.1.symm
#assert_std_axioms circuit_sound

/-- Exactness in the 64-bit constraint model. -/
theorem circuit_exact (wf : G.WF) (fit : Fits G) (pub : List Word) :
    (∃ w, (emitParitySinglePermCircuit G).Sat pub w) ↔ pub = parityWinPubIo G := by
  refine ⟨fun ⟨_,h⟩ => circuit_sound wf fit h,fun e => ?_⟩
  rw [e]
  exact ⟨_,generateWitness_sat wf fit⟩
#assert_std_axioms circuit_exact

/-! ## Exact size and index bounds -/

def Term.loads : Term → Nat
  | .read .. => 1
  | _ => 0

def Test.loads : Test → Nat
  | .lt a b => a.loads + b.loads
  | .neg a => a.loads
  | .both a b => a.loads + b.loads

private theorem term_count (n i : Nat) (t : Term) :
    (t.emit n i).reads.length = t.loads ∧
    (t.emit n i).rows.length + t.loads = 1 := by
  cases t <;> exact ⟨rfl,rfl⟩

private theorem emit_count (n : Nat) (t : Test) (i : Nat) :
    (t.emit n i).reads.length = t.loads ∧
    (t.emit n i).rows.length + t.loads = t.words := by
  induction t generalizing i with
  | lt a b =>
    have := term_count n (i+1) a
    have := term_count n (i+2) b
    simp only [Test.emit,Code.join,gate,List.length_append,List.length_cons,List.length_nil,
      Test.loads,words]
    omega
  | neg a ih =>
    have := ih (i+1)
    simp only [Test.emit,Code.join,gate,List.length_append,List.length_cons,List.length_nil,
      Test.loads,words]
    omega
  | both a b u v =>
    have := u (i+1)
    have := v (i+1+a.words)
    simp only [Test.emit,Code.join,gate,List.length_append,List.length_cons,List.length_nil,
      Test.loads,words]
    omega

private theorem every_cost (f : Nat → Test) (x y : Nat)
    (h : ∀ u, (f u).words = x ∧ (f u).loads = y) (l : List Nat) :
    (every f l).words = 4+(1+x)*l.length ∧ (every f l).loads = y*l.length := by
  induction l with
  | nil => simp [every,words,Test.loads,Term.loads]
  | cons i l ih =>
    simp only [every,words,Test.loads,(h i).1,(h i).2,List.length_cons,Nat.mul_succ]
    omega

private theorem vertex_cost (G : ParityGame) (v : Nat) :
    (vertex G v).words = 112 + 89*(G.adj v).length ∧
    (vertex G v).loads = 4 + 2*(G.adj v).length := by
  have a := every_cost (edge G v) 37 1 (fun _ => ⟨rfl,rfl⟩) (G.adj v)
  have b := every_cost (fun u => neg (both (same (cell 5 v) (lit u)) (edge G v u)))
    50 1 (fun _ => ⟨rfl,rfl⟩) (G.adj v)
  simp only [vertex,Test.any,imp,same,le,words,Test.loads,Term.loads] at a b ⊢
  omega

private theorem degrees (wf : G.WF) (i : Nat) (h : i ≤ G.numVerts) :
    ((List.range i).flatMap G.adj).length = G.off i := by
  induction i with
  | zero => exact wf.2.2.2.1.symm
  | succ i ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih (by omega)]
    have := wf.2.2.2.2.2.1 i (List.mem_range.mpr h)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ParityGame.adj,
      ParityGame.edges,List.length_map,List.length_range']
    omega

private theorem all_cost (G : ParityGame) (l : List Nat) :
    let s := every (fun v => both (branch G.numVerts v) (vertex G v)) l
    s.words = 4 + 213*l.length + 89*(l.flatMap G.adj).length ∧
    s.loads = 14*l.length + 2*(l.flatMap G.adj).length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons v l ih =>
    have b : (branch G.numVerts v).words = 99 := rfl
    have a : (branch G.numVerts v).loads = 10 := rfl
    have := vertex_cost G v
    simp only [every,words,Test.loads,List.length_cons,List.flatMap_cons,List.length_append]
    dsimp only at ih
    omega

private theorem total_cost (wf : G.WF) :
    (constraints G).words = 46 + 213*G.numVerts + 89*G.dst.size ∧
    (constraints G).loads = 4 + 14*G.numVerts + 2*G.dst.size := by
  have h := all_cost G G.verts
  have d : (G.verts.flatMap G.adj).length = G.dst.size :=
    (degrees wf _ (Nat.le_refl _)).trans wf.2.2.2.2.1
  have l : G.verts.length = G.numVerts := List.length_range
  have a : (header G.numVerts).words = 41 := rfl
  have b : (header G.numVerts).loads = 4 := rfl
  dsimp only at h
  simp only [constraints,words,Test.loads]
  omega

/-- Exact numbers for the unoptimized emitter, including all borrow words,
padding for the eleven lookup columns, and the final truth assertion. -/
theorem circuit_counts (wf : G.WF) :
    let c := emitParitySinglePermCircuit G
    let n := G.numVerts
    let m := G.dst.size
    c.pubIoWords.length = n ∧ c.numWords = 11*cap n + 46 + 213*n + 89*m ∧
    c.allAndRows.length = 43 + 199*n + 87*m ∧ c.allShoutReads.length = 4 + 14*n + 2*m ∧
    c.mulRows = [] ∧ c.shoutTables.length = 11 := by
  have := total_cost wf
  have := emit_count G.numVerts (constraints G) (arena G.numVerts)
  change (G.verts.map (loc G.numVerts 0)).length = _ ∧
    arena G.numVerts + (constraints G).words = _ ∧
    ((constraints G).emit G.numVerts (arena G.numVerts)).rows.length + 1 = _ ∧
    ((constraints G).emit G.numVerts (arena G.numVerts)).reads.length = _ ∧ _ ∧ _
  refine ⟨by simp [ParityGame.verts],?_,?_,?_,rfl,rfl⟩ <;> unfold arena at * <;> omega
#assert_std_axioms circuit_counts

theorem circuit_linear (wf : G.WF) :
    (emitParitySinglePermCircuit G).numWords ≤ 68 + 235*G.numVerts + 89*G.dst.size := by
  have h : cap G.numVerts ≤ 2*(G.numVerts+1) := by
    by_cases z : G.numVerts = 0
    · rw [z]; decide
    have := Nat.log2_self_le z
    unfold cap bits
    rw [Nat.pow_succ]; omega
  rw [(circuit_counts wf).2.1]
  omega
#assert_std_axioms circuit_linear

private def Safe (k : Nat) (a : Code) :=
  (∀ r ∈ a.rows, r.Bounded k) ∧ (∀ r ∈ a.reads, r.Bounded k 11)

variable {k : Nat}

private theorem safe_join {a b : Code} : Safe k (a.join b) ↔ Safe k a ∧ Safe k b := by
  simp only [Code.join,Safe,forall_mem_append']
  exact and_and_and_comm

private theorem safe_gate {r : SlabAndRow} : Safe k (gate r) ↔ r.Bounded k := by
  simp [Safe,gate]

private theorem safe_eq {a b : SlabLin} (u : a.Bounded k) (v : b.Bounded k) :
    (SlabAndRow.eqLin a b).Bounded k :=
  ⟨bounded_zero _,bounded_zero _,bounded_xor u v⟩

private theorem safe_term (t : Term) (h : arena n ≤ k) (e : i < k) :
    Safe k (t.emit n i) := by
  cases t with
  | lit a => exact safe_gate.mpr (safe_eq (bounded_word e) (bounded_const _ _))
  | cell c j =>
    exact safe_gate.mpr (safe_eq (bounded_word e) (bounded_word (Nat.lt_of_lt_of_le (loc_lt n c j) h)))
  | read c p j =>
    simp only [Term.emit,Safe,List.forall_mem_cons,List.not_mem_nil,false_implies,
      forall_const, true_and,and_true,ShoutReadRow.Bounded]
    exact ⟨c.isLt,bounded_word (Nat.lt_of_lt_of_le (loc_lt _ _ _) h),bounded_word e⟩

private theorem positive (t : Test) : 0 < t.words := by
  cases t <;> simp only [words] <;> omega

private theorem safe_emit (t : Test) (h : arena n ≤ k) (e : i+t.words ≤ k) :
    Safe k (t.emit n i) := by
  induction t generalizing i with
  | lt a b =>
    simp only [words] at e
    simp only [Test.emit,safe_join,safe_gate]
    have x := bounded_word (show i+1 < k by omega)
    have y := bounded_word (show i+2 < k by omega)
    have z : i+3 < k := by omega
    have g := bounded_shift z (.sll 1)
    exact ⟨safe_term a h (by omega),safe_term b h (by omega),
      ⟨bounded_xor x y,bounded_xor y g,bounded_xor g (bounded_word z)⟩,
      safe_eq (bounded_word (by omega)) (bounded_shift z _)⟩
  | neg a ih =>
    simp only [words] at e
    have := positive a
    simp only [Test.emit,safe_join,safe_gate]
    exact ⟨safe_eq (bounded_word (by omega)) (bounded_xor (bounded_word (by omega))
      (bounded_const _ _)),ih (by omega)⟩
  | both a b u v =>
    simp only [words] at e
    have := positive b
    simp only [Test.emit,safe_join,safe_gate]
    exact ⟨⟨bounded_word (by omega),bounded_word (by omega),bounded_word (by omega)⟩,
      u (by omega),v (by omega)⟩

theorem circuit_wf (G : ParityGame) : (emitParitySinglePermCircuit G).WF := by
  let n := G.numVerts
  let k := arena n + (constraints G).words
  have base : arena n ≤ k := Nat.le_add_right _ _
  have top : arena n < k := Nat.lt_add_of_pos_right (positive _)
  have s := safe_emit (constraints G) base (i := arena n) (Nat.le_refl _)
  refine ⟨?_,?_,fun _ h => absurd h List.not_mem_nil,?_,s.2⟩
  · intro j h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact Nat.lt_of_lt_of_le (loc_lt _ _ _) base
  · intro r h
    change r ∈ SlabAndRow.eqLin (.word (arena n)) (.const 1#64) ::
      ((constraints G).emit n (arena n)).rows at h
    rcases List.mem_cons.mp h with rfl|a
    · exact safe_eq (bounded_word top) (bounded_const _ _)
    exact s.1 r a
  · intro t h
    change t ∈ (List.range 11).map (tab n) at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have u := Nat.mul_le_mul_right (cap n) (show i+1 ≤ 11 from List.mem_range.mp hi)
    rw [Nat.succ_mul] at u
    refine ⟨by exact Nat.zero_lt_one,?_⟩
    change i*cap n + cap n*1 ≤ k
    rw [Nat.mul_one]
    exact Nat.le_trans u base
#assert_std_axioms circuit_wf

/-- Equal odd self-loops put the cut at zero. Neither switching both public
bits nor placing the equal right child under the first root is sound. -/
#tooth tied_odd_loops :
    let G : ParityGame := ⟨2,#[true,true],#[1,1],#[0,1,2],#[0,1]⟩
    let C : SinglePermCert := ⟨#[true,true],#[0,1],#[0,1]⟩
    let T : Spine G C := ⟨some 1,#[none,some 0],#[none,none],#[0,0],#[0,1]⟩
    let U : Spine G C := ⟨some 0,#[none,none],#[some 1,none],#[0,1],#[1,1]⟩
    evenCount G C = 0 ∧ T.check = true ∧ U.check = false ∧
    (emitParitySinglePermCircuit G).Sat [1#64,1#64] (witness G C T) ∧
    ¬ ∃ w, (emitParitySinglePermCircuit G).Sat [0#64,0#64] w := by
  intro G C T U
  have h : checkParitySinglePerm G C = true := by decide +revert
  have fit : Fits G := by
    refine ⟨by decide +revert,?_⟩
    intro v e
    change v < 2 at e
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl <;> decide +revert
  have t : T.check = true := by rfl
  have sat := witness_sat fit h t
  refine ⟨by rfl,t,by rfl,sat,?_⟩
  have wf := (ParitySinglePerm.check_iff.mp h).1
  rintro ⟨w,bad⟩
  have eq := (circuit_sound wf fit bad).trans (circuit_sound wf fit sat).symm
  exact (by decide : [0#64,0#64] ≠ [1#64,1#64]) eq
#assert_std_axioms tied_odd_loops

end Dsig.Logic.ParityCartesianCircuit
