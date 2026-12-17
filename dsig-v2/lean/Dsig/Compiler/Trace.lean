import Std.Data.HashMap
import Dsig.Compiler.UniformRowBlockSound
import Dsig.BinField.Algebra
import Dsig.Tactics.StdAxioms

/-! # Straight-line programs read off a compiled verifier definition

A compiled verifier module (`Dsig.Verifier.WiringC`, `IntMulC`, `UnifiedC`,
`ClaimBatchC`) is scalar Lean over a class of field operations whose control
flow reads statement words and `UInt64` arguments, and a field value only
through `isZero`, whose contract ("true only if zero") allows the constant
`false`. Run over the free instance (handles are the operation trees that
made them, `isZero` false), it yields one tree per result, the same for every
point; this module turns such a tree into a straight-line program and proves
that replaying the program at any point gives the tree's value there.

## Decisions

* **Trees, not registers, are the recording instance's handles.** The field
  operations of the compiled classes take no token (`mul : H → H → H`), so a
  pure instance cannot hand out a fresh register per product; the Rust
  recorders do that by side effect on an arena. A handle here is a `Tree`.
  Values read back from the scratch list are the very trees pushed, so the
  trees share structure in memory, and a module's recording costs one node
  per operation.
* **Sharing is recovered by `linearize`.** It emits each structurally
  distinct subtree once, keyed by a hash map on trees (`St.memo`): a node's
  hash is cached in the node (`mkMul`, `mkAdd`), and tree equality
  (`Tree.feq`) first compares pointers (`withPtrEq`), so a subtree reached
  twice through the scratch list costs one lookup, not a traversal.
* **Constants fold at recording.** `mkMul` and `mkAdd` drop a structural zero
  or one (`0 · x = 0`, `1 · x = x`, `0 + x = x`); this is what the compiled
  code's `isZero` skipping does at a point, done once for every point.
* **Leaves are the inputs.** `Leaf.coord i` (coordinate `i` of the point),
  `Leaf.recv tag d i` (value `i` of the message `tag` received after `d`
  challenges), `Leaf.draw d` (challenge `d`), `Leaf.cst k a b` (a constant of
  the statement or the field the compiled code reads through an operation,
  kind `k`), and zero and one. An `Interp` gives each its value; the module
  that records says which (`WiringCRecord.AtPoint`).
* **Operations.** Products, sums and differences (`Op`), and `frob j a`, `j`
  squarings (`Dsig.BinField.sqIter`): a field automorphism in characteristic
  two, which rows can read for free (`Term.frob`).
* **`eq` is a product of coordinates.** The compiled code's `eq b n i` (a table
  read in the Rust) records as `eqTree b n i`, the product of `x_{b+j}` or
  `1 + x_{b+j}` over the bits of `i`, low bit first (`eqTree_eval`: it is
  `eqVec`); two reads whose indices agree above bit `j` share the product of
  the factors from `j` on.

## Results

* `Tree.eval`: a tree's value under an interpretation of the leaves.
* `replay`: the values a program's steps give its registers, in order.
* `lin_spec`: `lin` extends the program (every register keeps its value),
  keeps the memo's registers equal to their trees, and returns a register
  whose replayed value is the tree's value.
* `linearize_eval`, `linearizeAll_eval`: for every interpretation, replaying
  `linearize pre r` gives, at the returned register, `r.eval`, and replaying
  `linearizeAll roots` gives each root's value at its register.
-/

namespace Dsig.Compiler.Trace

open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Trees -/

/-- An input of the program. -/
inductive Leaf where
  | zero
  | one
  | coord (i : UInt64)
  | recv (tag d i : Nat)
  | draw (d : Nat)
  | cst (k a b : UInt64)
  deriving DecidableEq, Hashable, Repr

/-- A binary operation. -/
inductive Op where
  | mul
  | add
  | sub
  deriving DecidableEq, Hashable, Repr

/-- An operation tree; an inner node caches its hash (`mkMul`, `mkAdd`, `mkSub`, `mkFrob`). -/
inductive Tree where
  | leaf (l : Leaf)
  | node (o : Op) (h : UInt64) (a b : Tree)
  | frob (h : UInt64) (j : Nat) (a : Tree)

instance : Inhabited Tree := ⟨.leaf .zero⟩

/-- The cached hash. -/
def Tree.hsh : Tree → UInt64
  | .leaf l => hash l
  | .node _ h _ _ => h
  | .frob h _ _ => h

/-- Structural equality that answers `true` at once for pointer-equal trees. -/
def Tree.feq : (a b : Tree) → { r : Bool // r = true ↔ a = b }
  | .leaf l, .leaf l' => ⟨decide (l = l'), by simp⟩
  | .node o h a b, .node o' h' a' b' =>
    ⟨o == o' && h == h' && withPtrEq a a' (fun _ => (Tree.feq a a').1) (fun e => (Tree.feq a a').2.2 e)
        && withPtrEq b b' (fun _ => (Tree.feq b b').1) (fun e => (Tree.feq b b').2.2 e),
      by simp only [withPtrEq, Bool.and_eq_true, beq_iff_eq, (Tree.feq a a').2, (Tree.feq b b').2,
        Tree.node.injEq, and_assoc]⟩
  | .frob h j a, .frob h' j' a' =>
    ⟨h == h' && j == j' && withPtrEq a a' (fun _ => (Tree.feq a a').1) (fun e => (Tree.feq a a').2.2 e),
      by simp only [withPtrEq, Bool.and_eq_true, beq_iff_eq, (Tree.feq a a').2, Tree.frob.injEq, and_assoc]⟩
  | .leaf _, .node .. => ⟨false, by simp⟩
  | .leaf _, .frob .. => ⟨false, by simp⟩
  | .node .., .leaf _ => ⟨false, by simp⟩
  | .node .., .frob .. => ⟨false, by simp⟩
  | .frob .., .leaf _ => ⟨false, by simp⟩
  | .frob .., .node .. => ⟨false, by simp⟩

instance : DecidableEq Tree := fun a b => decidable_of_iff _ (Tree.feq a b).2

instance : Hashable Tree := ⟨Tree.hsh⟩

instance : LawfulHashable Tree where
  hash_eq a b h := by cases eq_of_beq h; rfl

def zeroT : Tree := .leaf .zero
def oneT : Tree := .leaf .one

/-- `a · b`, folding a structural zero or one. -/
def mkMul (a b : Tree) : Tree :=
  match a, b with
  | .leaf .zero, _ => zeroT
  | _, .leaf .zero => zeroT
  | .leaf .one, _ => b
  | _, .leaf .one => a
  | _, _ => .node .mul (mixHash (mixHash 0x6d75 a.hsh) b.hsh) a b

/-- `a + b`, folding a structural zero. -/
def mkAdd (a b : Tree) : Tree :=
  match a, b with
  | .leaf .zero, _ => b
  | _, .leaf .zero => a
  | _, _ => .node .add (mixHash (mixHash 0x6164 a.hsh) b.hsh) a b

/-- `a - b`, folding a structural zero `b`. -/
def mkSub (a b : Tree) : Tree :=
  match b with
  | .leaf .zero => a
  | _ => .node .sub (mixHash (mixHash 0x7375 a.hsh) b.hsh) a b

/-- `a^(2^j)`, folding `j = 0` and the constants. -/
def mkFrob (a : Tree) (j : Nat) : Tree :=
  if j = 0 then a
  else match a with
    | .leaf .zero => a
    | .leaf .one => a
    | _ => .frob (mixHash (mixHash 0x6672 a.hsh) (hash j)) j a

/-- A transcript event of a recorded run, in the order the compiled definition makes them: a
    statement word absorbed (message `tag`), a value absorbed (the tree it is), value `i` of
    message `tag` received after `d` challenges (the leaf `recv tag d i`), challenge `d` drawn
    (the leaf `draw d`). The transcript's port relation is stated over this list. -/
inductive TEv where
  | absorbWord (tag : Nat) (w : UInt64)
  | absorb (tag : Nat) (h : Tree)
  | recv (tag d i : Nat)
  | draw (d : Nat)

/-- The token of a recording instance whose module reads a transcript: the scratch list of
    trees, the number of challenges drawn (the `d` of the leaves `recv tag d i` and `draw d` it
    pushes), the trees `assertZero` was given, and the transcript events, in order. -/
structure RTok where
  s : Array Tree
  d : Nat
  asserts : Array Tree
  ev : Array TEv

/-- The token a recording starts from, on the scratch list `s`. -/
def RTok.start (s : Array Tree) : RTok := ⟨s, 0, #[], #[]⟩

/-! ## Values -/

/-- The values of the leaves. -/
structure Interp (F : Type) where
  coord : UInt64 → F
  recv : Nat → Nat → Nat → F
  draw : Nat → F
  cst : UInt64 → UInt64 → UInt64 → F

variable {F : Type} [LawfulCommRing F]

def Leaf.eval (I : Interp F) : Leaf → F
  | .zero => CommRingOps.zero
  | .one => CommRingOps.one
  | .coord i => I.coord i
  | .recv tag d i => I.recv tag d i
  | .draw d => I.draw d
  | .cst k a b => I.cst k a b

def Op.eval : Op → F → F → F
  | .mul => CommRingOps.mul
  | .add => CommRingOps.add
  | .sub => CommRingOps.sub

/-- A tree's value. -/
def Tree.eval (I : Interp F) : Tree → F
  | .leaf l => l.eval I
  | .node o _ a b => o.eval (a.eval I) (b.eval I)
  | .frob _ j a => Dsig.BinField.sqIter (a.eval I) j

theorem mkMul_eval (I : Interp F) (a b : Tree) : (mkMul a b).eval I = CommRingOps.mul (a.eval I) (b.eval I) := by
  unfold mkMul
  split
  · simp [zeroT, Tree.eval, Leaf.eval, LawfulCommRing.zero_mul]
  · simp [zeroT, Tree.eval, Leaf.eval, LawfulCommRing.mul_zero]
  · simp [Tree.eval, Leaf.eval, LawfulCommRing.one_mul]
  · simp [Tree.eval, Leaf.eval, LawfulCommRing.mul_one]
  · rfl

theorem sqIter_zero (j : Nat) : Dsig.BinField.sqIter (CommRingOps.zero : F) j = CommRingOps.zero := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Dsig.BinField.sqIter, LawfulCommRing.zero_mul, ih]

theorem sqIter_one (j : Nat) : Dsig.BinField.sqIter (CommRingOps.one : F) j = CommRingOps.one := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Dsig.BinField.sqIter, LawfulCommRing.one_mul, ih]

theorem mkSub_eval (I : Interp F) (a b : Tree) : (mkSub a b).eval I = CommRingOps.sub (a.eval I) (b.eval I) := by
  unfold mkSub
  split
  · simp [Tree.eval, Leaf.eval, LawfulCommRing.sub_zero]
  · rfl

theorem mkFrob_eval (I : Interp F) (a : Tree) (j : Nat) :
    (mkFrob a j).eval I = Dsig.BinField.sqIter (a.eval I) j := by
  unfold mkFrob
  split
  · next h => subst h; rfl
  · split
    · simp [Tree.eval, Leaf.eval, sqIter_zero]
    · simp [Tree.eval, Leaf.eval, sqIter_one]
    · rfl

theorem mkAdd_eval (I : Interp F) (a b : Tree) : (mkAdd a b).eval I = CommRingOps.add (a.eval I) (b.eval I) := by
  unfold mkAdd
  split
  · simp [Tree.eval, Leaf.eval, LawfulCommRing.zero_add]
  · simp [Tree.eval, Leaf.eval, LawfulCommRing.add_zero]
  · rfl

/-! ## `eq` as a product -/

/-- `eq(x_b .. x_{b+n-1}, i)`: the factor of bit 0 of `i` times the rest. -/
def eqTree (b : UInt64) : Nat → Nat → Tree
  | 0, _ => oneT
  | n + 1, i => mkMul (if i % 2 = 1 then .leaf (.coord b) else mkAdd oneT (.leaf (.coord b))) (eqTree (b + 1) n (i / 2))

/-- The `n` coordinates from `b` (indices wrap in `UInt64`). -/
def coords (I : Interp F) (b : UInt64) (n : Nat) : List F :=
  (List.range n).map fun u => I.coord (b + UInt64.ofNat u)

omit [LawfulCommRing F] in
theorem coords_succ (I : Interp F) (b : UInt64) (n : Nat) :
    coords I b (n + 1) = I.coord b :: coords I (b + 1) n := by
  simp only [coords, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    congr 1
    rw [show UInt64.ofNat (u + 1) = UInt64.ofNat u + 1 from UInt64.ofNat_add u 1]
    rw [UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat u) 1, ← UInt64.add_assoc]

open Dsig.Compiler.UniformRowBlockSound (eqVec) in
/-- `eqTree` is the multilinear equality indicator of its coordinates. -/
theorem eqTree_eval (I : Interp F) : ∀ (n : Nat) (b : UInt64) (i : Nat),
    (eqTree b n i).eval I = eqVec (coords I b n) i
  | 0, _, _ => rfl
  | n + 1, b, i => by
    rw [eqTree, mkMul_eval, eqTree_eval I n (b + 1) (i / 2), coords_succ, eqVec]
    congr 1
    split <;> simp [Tree.eval, Leaf.eval, mkAdd_eval, oneT]

/-! ## Programs -/

/-- A step of a straight-line program: an input, an operation on two earlier registers, or `j`
    squarings of one. -/
inductive Step where
  | leaf (l : Leaf)
  | op (o : Op) (a b : Nat)
  | frob (j a : Nat)
  deriving DecidableEq, Repr

/-- A step's value, given the values of the registers before it. -/
def Step.eval (I : Interp F) (vs : Array F) : Step → F
  | .leaf l => l.eval I
  | .op o a b => o.eval (vs.getD a CommRingOps.zero) (vs.getD b CommRingOps.zero)
  | .frob j a => Dsig.BinField.sqIter (vs.getD a CommRingOps.zero) j

/-- The values of a program's registers, register `r` holding step `r`'s value. -/
def replay (I : Interp F) (p : Array Step) : Array F :=
  p.foldl (fun vs s => vs.push (s.eval I vs)) #[]

theorem replay_push (I : Interp F) (p : Array Step) (s : Step) :
    replay I (p.push s) = (replay I p).push (s.eval I (replay I p)) := by
  simp [replay]

theorem replay_size (I : Interp F) (p : Array Step) : (replay I p).size = p.size :=
  Array.foldl_induction (fun i (vs : Array F) => vs.size = i) rfl
    (fun _ vs h => by simp only [Array.size_push, h])

/-- A register of `p` keeps its value when a step is appended. -/
theorem replay_push_get (I : Interp F) (p : Array Step) (s : Step) (r : Nat) (v : F)
    (h : (replay I p)[r]? = some v) : (replay I (p.push s))[r]? = some v := by
  rw [replay_push, Array.getElem?_push]
  have hr : r < (replay I p).size := by
    rcases Nat.lt_or_ge r (replay I p).size with e | e
    · exact e
    · rw [Array.getElem?_eq_none e] at h; cases h
  rw [ite_eq_right_iff.2 (fun e => absurd e (by omega)), h]

/-! ## Linearizing a tree -/

/-- The program so far and the register of each tree already emitted. -/
structure St where
  prog : Array Step
  memo : Std.HashMap Tree Nat

def St.empty : St := ⟨#[], {}⟩

/-- Append step `s` for tree `t`. -/
def emit (st : St) (t : Tree) (s : Step) : St × Nat :=
  (⟨st.prog.push s, st.memo.insert t st.prog.size⟩, st.prog.size)

/-- The register holding `t`, emitting the steps of its subtrees not emitted yet. -/
def lin (st : St) (t : Tree) : St × Nat :=
  match st.memo[t]? with
  | some r => (st, r)
  | none =>
    match t with
    | .leaf l => emit st (.leaf l) (.leaf l)
    | .node o h a b =>
      let p := lin st a
      let q := lin p.1 b
      emit q.1 (.node o h a b) (.op o p.2 q.2)
    | .frob h j a =>
      let p := lin st a
      emit p.1 (.frob h j a) (.frob j p.2)

/-- `lin` over a list of trees, in order. -/
def linAll (st : St) : List Tree → St
  | [] => st
  | t :: ts => linAll (lin st t).1 ts

/-- The program of `root`, after the trees `pre` (other outputs, such as asserted values; each
    tree is emitted once however often it occurs): the steps and the register of `root`. Only the
    subtrees of `pre` and `root` are emitted. `lin` recurses as deep as the tree (a sum of `count`
    terms is `count` deep). -/
def linearize (pre : List Tree) (root : Tree) : Array Step × Nat :=
  let p := lin (linAll St.empty pre) root
  (p.1.prog, p.2)

/-- The memo's registers hold their trees' values. -/
def St.Ok (I : Interp F) (st : St) : Prop :=
  ∀ (k : Tree) (r : Nat), st.memo[k]? = some r → (replay I st.prog)[r]? = some (k.eval I)

/-- `st'` extends `st`: every register of `st` keeps its value. -/
def Ext (I : Interp F) (st st' : St) : Prop :=
  ∀ (r : Nat) (v : F), (replay I st.prog)[r]? = some v → (replay I st'.prog)[r]? = some v

theorem Ext.refl (I : Interp F) (st : St) : Ext I st st := fun _ _ h => h

theorem Ext.trans {I : Interp F} {a b c : St} (h1 : Ext I a b) (h2 : Ext I b c) : Ext I a c :=
  fun r v h => h2 r v (h1 r v h)

theorem emit_spec (I : Interp F) (st : St) (t : Tree) (s : Step) (hok : st.Ok I)
    (hs : s.eval I (replay I st.prog) = t.eval I) :
    (emit st t s).1.Ok I ∧ Ext I st (emit st t s).1 ∧
      (replay I (emit st t s).1.prog)[(emit st t s).2]? = some (t.eval I) := by
  have hnew : (replay I (st.prog.push s))[st.prog.size]? = some (t.eval I) := by
    rw [replay_push, Array.getElem?_push, ite_eq_left_iff.2 (fun e => absurd (replay_size I st.prog).symm e), hs]
  refine ⟨?_, fun r v h => replay_push_get I st.prog s r v h, hnew⟩
  intro k r hk
  simp only [emit, Std.HashMap.getElem?_insert, beq_iff_eq] at hk
  split at hk
  · next e => cases e; cases hk; exact hnew
  · exact replay_push_get I st.prog s r _ (hok k r hk)

/-- **`lin` emits a tree.** From a state whose memo is sound, `lin st t` is a state whose memo is
    sound and that extends `st`, and the register it returns replays to `t`'s value. -/
theorem lin_spec (I : Interp F) (t : Tree) : ∀ (st : St), st.Ok I →
    (lin st t).1.Ok I ∧ Ext I st (lin st t).1 ∧
      (replay I (lin st t).1.prog)[(lin st t).2]? = some (t.eval I) := by
  induction t with
  | leaf l =>
    intro st hok
    unfold lin
    split
    · next r hr => exact ⟨hok, Ext.refl I st, hok _ _ hr⟩
    · exact emit_spec I st _ _ hok rfl
  | node o h a b iha ihb =>
    intro st hok
    unfold lin
    split
    · next r hr => exact ⟨hok, Ext.refl I st, hok _ _ hr⟩
    · obtain ⟨o1, e1, v1⟩ := iha st hok
      obtain ⟨o2, e2, v2⟩ := ihb _ o1
      obtain ⟨o3, e3, v3⟩ := emit_spec I (lin (lin st a).1 b).1 (.node o h a b)
        (.op o (lin st a).2 (lin (lin st a).1 b).2) o2 (by
          simp only [Step.eval, Tree.eval, Array.getD_eq_getD_getElem?, e2 _ _ v1, v2, Option.getD_some])
      exact ⟨o3, Ext.trans (Ext.trans e1 e2) e3, v3⟩
  | frob h j a iha =>
    intro st hok
    unfold lin
    split
    · next r hr => exact ⟨hok, Ext.refl I st, hok _ _ hr⟩
    · obtain ⟨o1, e1, v1⟩ := iha st hok
      obtain ⟨o3, e3, v3⟩ := emit_spec I (lin st a).1 (.frob h j a) (.frob j (lin st a).2) o1 (by
          simp only [Step.eval, Tree.eval, Array.getD_eq_getD_getElem?, v1, Option.getD_some])
      exact ⟨o3, Ext.trans e1 e3, v3⟩

theorem linAll_ok (I : Interp F) : ∀ (ts : List Tree) (st : St), st.Ok I → (linAll st ts).Ok I
  | [], _, h => h
  | t :: ts, st, h => linAll_ok I ts _ (lin_spec I t st h).1

theorem empty_ok (I : Interp F) : St.empty.Ok I := by
  intro k r h
  simp [St.empty] at h

/-- **The program replays to the tree.** For every interpretation of the leaves, the register
    `linearize pre root` returns holds `root`'s value after its steps are replayed. -/
theorem linearize_eval (I : Interp F) (pre : List Tree) (root : Tree) :
    (replay I (linearize pre root).1)[(linearize pre root).2]? = some (root.eval I) :=
  (lin_spec I root _ (linAll_ok I pre _ (empty_ok I))).2.2

/-- **The value of the root register.** `linearize_eval` read as a value. -/
theorem linearize_getD (I : Interp F) (pre : List Tree) (root : Tree) :
    (replay I (linearize pre root).1).getD (linearize pre root).2 CommRingOps.zero = root.eval I := by
  rw [Array.getD_eq_getD_getElem?, linearize_eval]; rfl

/-- `lin` over a list of trees, with the register of each. -/
def linRegs (st : St) : List Tree → St × List Nat
  | [] => (st, [])
  | t :: ts =>
    let p := lin st t
    let q := linRegs p.1 ts
    (q.1, p.2 :: q.2)

/-- The program of several trees: its steps and the register of each tree, in order. -/
def linearizeAll (roots : List Tree) : Array Step × List Nat :=
  let p := linRegs St.empty roots
  (p.1.prog, p.2)

theorem linRegs_spec (I : Interp F) : ∀ (ts : List Tree) (st : St), st.Ok I →
    (linRegs st ts).1.Ok I ∧ Ext I st (linRegs st ts).1 ∧ (linRegs st ts).2.length = ts.length ∧
      ∀ k (hk : k < ts.length), (replay I (linRegs st ts).1.prog)[(linRegs st ts).2.getD k 0]? =
        some (ts[k].eval I)
  | [], st, h => ⟨h, Ext.refl I st, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | t :: ts, st, h => by
    obtain ⟨o1, e1, v1⟩ := lin_spec I t st h
    obtain ⟨o2, e2, l2, v2⟩ := linRegs_spec I ts _ o1
    refine ⟨o2, Ext.trans e1 e2, by simp [linRegs, l2], fun k hk => ?_⟩
    cases k with
    | zero => exact e2 _ _ v1
    | succ k => exact v2 k (by simpa using hk)

theorem linRegs_length : ∀ (st : St) (ts : List Tree), (linRegs st ts).2.length = ts.length
  | _, [] => rfl
  | st, _ :: ts => by simp only [linRegs, List.length_cons, linRegs_length _ ts]

/-- One register per root. -/
theorem linearizeAll_length (roots : List Tree) : (linearizeAll roots).2.length = roots.length :=
  linRegs_length _ _

/-- **Every root's register replays to the root.** -/
theorem linearizeAll_eval (I : Interp F) (roots : List Tree) (k : Nat) (hk : k < roots.length) :
    (replay I (linearizeAll roots).1).getD ((linearizeAll roots).2.getD k 0) CommRingOps.zero =
      roots[k].eval I := by
  show (replay I (linRegs St.empty roots).1.prog).getD ((linRegs St.empty roots).2.getD k 0) _ = _
  rw [Array.getD_eq_getD_getElem?, (linRegs_spec I roots St.empty (empty_ok I)).2.2.2 k hk]; rfl

#assert_std_axioms lin_spec linearize_eval linearize_getD linearizeAll_eval

end Dsig.Compiler.Trace
