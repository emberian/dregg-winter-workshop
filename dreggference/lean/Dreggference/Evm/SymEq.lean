-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymMatch

/-!
# Equality of symbolic terms that short-cuts on shared nodes

The lifter builds expressions, byte strings, stores and memories as graphs that share subterms (a
word used twice is one node). The derived `DecidableEq` instances compare them as the trees they
denote, which is exponential in a block that reuses its results (a 512-bit `mulDiv`).
`Expr.decEqP`, `Data.decEqP`, `Store.decEqP`, `Mem.decEqP` check pointer equality first at every
node (`withPtrEqDecEq`), so comparing two graphs costs their size. The `csimp` lemmas make every
definition compiled after this module use them wherever it decides such an equality (a segment's
cut data in `Seg.planTree`, the duplicates `Seg.pubWords` drops); the kernel and every proof are
unchanged, since both decide one proposition.

`Mem.byteFast` is `Mem.byte` with a write's extent read off its byte string's static size
(`Data.size`, `Data.length_bytes`) instead of its evaluated bytes, so a read passes over the writes
that do not cover it without evaluating their bytes; `csimp` makes it the compiled `Mem.byte` of
every later definition (`memWord`, the published memory records, the receiver's memory checks).
-/

namespace Dreggference.Evm.Sym
set_option autoImplicit false

deriving instance DecidableEq for Data
deriving instance DecidableEq for Store
deriving instance DecidableEq for Mem

/-! ## Equality that short-cuts on shared nodes -/

/-- Decide `r`, which is `p ∧ q`, by deciding `p` and then, only if it holds, `q`. -/
@[inline] def decAndThen {p q r : Prop} (h : r = (p ∧ q)) (dp : Decidable p)
    (dq : Unit → Decidable q) : Decidable r :=
  match dp with
  | isFalse hp => isFalse fun hr => hp (cast h hr).1
  | isTrue hp => match dq () with
    | isFalse hq => isFalse fun hr => hq (cast h hr).2
    | isTrue hq => isTrue (cast h.symm ⟨hp, hq⟩)

/-- Decide `r`, which is `p`. -/
@[inline] def decOf {p r : Prop} (h : r = p) (dp : Decidable p) : Decidable r :=
  match dp with
  | isFalse hp => isFalse fun hr => hp (cast h hr)
  | isTrue hp => isTrue (cast h.symm hp)

mutual
/-- Equality of expressions that checks pointer equality first at every node
(`withPtrEqDecEq`): comparing two graphs that share subterms costs the size of the graphs, not
of the trees they denote. Constructors that differ fall to the derived instance, which answers
on the constructors alone. -/
def Expr.decEqP (a b : Expr) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .lit n, .lit m => decOf (Expr.lit.injEq n m) inferInstance
    | .arg b n, .arg b' m =>
      decAndThen (Expr.arg.injEq b n b' m) (Expr.decEqP b b') fun _ => inferInstance
    | .env n, .env m => decOf (Expr.env.injEq n m) inferInstance
    | .obs n, .obs m => decOf (Expr.obs.injEq n m) inferInstance
    | .rdsize n, .rdsize m => decOf (Expr.rdsize.injEq n m) inferInstance
    | .op1 o x, .op1 o' x' =>
      decAndThen (Expr.op1.injEq o x o' x') inferInstance fun _ => Expr.decEqP x x'
    | .op2 o x y, .op2 o' x' y' =>
      decAndThen (Expr.op2.injEq o x y o' x' y') inferInstance fun _ =>
        decAndThen rfl (Expr.decEqP x x') fun _ => Expr.decEqP y y'
    | .op3 o x y z, .op3 o' x' y' z' =>
      decAndThen (Expr.op3.injEq o x y z o' x' y' z') inferInstance fun _ =>
        decAndThen rfl (Expr.decEqP x x') fun _ =>
          decAndThen rfl (Expr.decEqP y y') fun _ => Expr.decEqP z z'
    | .keccak d, .keccak d' => decOf (Expr.keccak.injEq d d') (Data.decEqP d d')
    | .load h k, .load h' k' =>
      decAndThen (Expr.load.injEq h k h' k') (Store.decEqP h h') fun _ => Expr.decEqP k k'
    | .word d, .word d' => decOf (Expr.word.injEq d d') (Data.decEqP d d')
    | .keccakR h o l, .keccakR h' o' l' =>
      decAndThen (Expr.keccakR.injEq h o l h' o' l') (Mem.decEqP h h') fun _ =>
        decAndThen rfl (Expr.decEqP o o') fun _ => Expr.decEqP l l'
    | x, y => decEq x y
/-- `Expr.decEqP` for byte strings. -/
def Data.decEqP (a b : Data) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .nil, .nil => isTrue rfl
    | .cons x xs, .cons x' xs' =>
      decAndThen (Data.cons.injEq x xs x' xs') (Expr.decEqP x x') fun _ => Data.decEqP xs xs'
    | .part e s l xs, .part e' s' l' xs' =>
      decAndThen (Data.part.injEq e s l xs e' s' l' xs') (Expr.decEqP e e') fun _ =>
        decAndThen rfl inferInstance fun _ => decAndThen rfl inferInstance fun _ =>
          Data.decEqP xs xs'
    | .cd b o l xs, .cd b' o' l' xs' =>
      decAndThen (Data.cd.injEq b o l xs b' o' l' xs') (Expr.decEqP b b') fun _ =>
        decAndThen rfl inferInstance fun _ => decAndThen rfl inferInstance fun _ =>
          Data.decEqP xs xs'
    | .lit bs xs, .lit bs' xs' =>
      decAndThen (Data.lit.injEq bs xs bs' xs') inferInstance fun _ => Data.decEqP xs xs'
    | .rd j o l xs, .rd j' o' l' xs' =>
      decAndThen (Data.rd.injEq j o l xs j' o' l' xs') inferInstance fun _ =>
        decAndThen rfl inferInstance fun _ => decAndThen rfl inferInstance fun _ =>
          Data.decEqP xs xs'
    | .zeros l xs, .zeros l' xs' =>
      decAndThen (Data.zeros.injEq l xs l' xs') inferInstance fun _ => Data.decEqP xs xs'
    | .mem h c o l xs, .mem h' c' o' l' xs' =>
      decAndThen (Data.mem.injEq h c o l xs h' c' o' l' xs') (Mem.decEqP h h') fun _ =>
        decAndThen rfl (Expr.decEqP c c') fun _ => decAndThen rfl inferInstance fun _ =>
          decAndThen rfl inferInstance fun _ => Data.decEqP xs xs'
    | x, y => decEq x y
/-- `Expr.decEqP` for stores. -/
def Store.decEqP (a b : Store) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .init, .init => isTrue rfl
    | .write h k v, .write h' k' v' =>
      decAndThen (Store.write.injEq h k v h' k' v') (Store.decEqP h h') fun _ =>
        decAndThen rfl (Expr.decEqP k k') fun _ => Expr.decEqP v v'
    | x, y => decEq x y
/-- `Expr.decEqP` for memories. -/
def Mem.decEqP (a b : Mem) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .write h c o d, .write h' c' o' d' =>
      decAndThen (Mem.write.injEq h c o d h' c' o' d') (Mem.decEqP h h') fun _ =>
        decAndThen rfl (Expr.decEqP c c') fun _ => decAndThen rfl inferInstance fun _ =>
          Data.decEqP d d'
    | .copy h c src o l, .copy h' c' src' o' l' =>
      decAndThen (Mem.copy.injEq h c src o l h' c' src' o' l') (Mem.decEqP h h') fun _ =>
        decAndThen rfl (Expr.decEqP c c') fun _ => decAndThen rfl inferInstance fun _ =>
          decAndThen rfl (Expr.decEqP o o') fun _ => Expr.decEqP l l'
    | x, y => decEq x y
end

@[csimp] theorem instDecidableEqExpr_eq_decEqP : @instDecidableEqExpr = @Expr.decEqP := by
  funext a b; exact Subsingleton.elim _ _

@[csimp] theorem instDecidableEqData_eq_decEqP : @instDecidableEqData = @Data.decEqP := by
  funext a b; exact Subsingleton.elim _ _

@[csimp] theorem instDecidableEqStore_eq_decEqP : @instDecidableEqStore = @Store.decEqP := by
  funext a b; exact Subsingleton.elim _ _

@[csimp] theorem instDecidableEqMem_eq_decEqP : @instDecidableEqMem = @Mem.decEqP := by
  funext a b; exact Subsingleton.elim _ _

/-- Boolean equality of expressions through `Expr.decEqP`. -/
def Expr.beqP (a b : Expr) : Bool := @decide (a = b) (Expr.decEqP a b)

theorem Expr.beqP_eq (a b : Expr) : a.beqP b = decide (a = b) :=
  Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (@of_decide_eq_true _ (Expr.decEqP a b) h),
    fun h => @decide_eq_true _ (Expr.decEqP a b) (of_decide_eq_true h)⟩

/-- Boolean equality of memories through `Mem.decEqP`. -/
def Mem.beqP (a b : Mem) : Bool := @decide (a = b) (Mem.decEqP a b)

theorem Mem.beqP_eq (a b : Mem) : a.beqP b = decide (a = b) :=
  Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (@of_decide_eq_true _ (Mem.decEqP a b) h),
    fun h => @decide_eq_true _ (Mem.decEqP a b) (of_decide_eq_true h)⟩

/-! ## Memory bytes, compiled -/

/-- `Mem.byte`, a write's extent read off its byte string's static size. -/
def Mem.byteFast (env : Env) : Mem → Nat → UInt8
  | .zero, _ => 0
  | .entry b, j => env.mem b j
  | .write h c o d, j =>
    let base := (c.eval env).toNat + o
    if base ≤ j ∧ j < base + d.size then (d.bytes env).getD (j - base) 0 else h.byteFast env j
  | .copy h c s o l, j =>
    let dst := (c.eval env).toNat
    if dst ≤ j ∧ j < dst + s.count env (l.eval env).toNat then
      s.byte env (h.byteFast env) ((o.eval env).toNat + (j - dst))
    else h.byteFast env j

theorem Mem.byteFast_eq (env : Env) : ∀ (h : Mem) (j : Nat), h.byteFast env j = h.byte env j
  | .zero, _ => rfl
  | .entry _, _ => rfl
  | .write h c o d, j => by
    simp only [Mem.byteFast, Mem.byte, Data.length_bytes, Mem.byteFast_eq env h j]
  | .copy h c s o l, j => by
    have e : h.byteFast env = h.byte env := funext (Mem.byteFast_eq env h)
    simp only [Mem.byteFast, Mem.byte, e]

@[csimp] theorem Mem.byte_eq_byteFast : @Mem.byte = @Mem.byteFast := by
  funext env h j; exact (Mem.byteFast_eq env h j).symm

end Dreggference.Evm.Sym
