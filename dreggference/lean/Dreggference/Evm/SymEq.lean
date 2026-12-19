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

`Expr.evalF`, `Data.bytesF`, `Store.evalF`, `Mem.byteF` are the evaluators with a write's extent
read off its byte string's static size (`Data.size`, `Data.length_bytes`) instead of its evaluated
bytes, so a read passes over the writes that do not cover it without evaluating their bytes, and a
memory read's base evaluated once for its bytes; they call each other, so the fast read holds
inside an expression's memory words too (`.word (.mem ..)`, which `Mem.byte` alone, called from
`Data.bytes` compiled in `Sym`, did not). `csimp` makes them the compiled evaluators of every later
definition (`Tree.run`, the published words, the receiver's checks).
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

/-! ## Evaluation, compiled -/

open Jaune

mutual
/-- `Expr.eval`, compiled through `Data.bytesF` and `Mem.byteF`. -/
def Expr.evalF (env : Env) : Expr → U256
  | .lit n => n.toU256
  | .arg b off => Bytes.toU256 (env.ctx.calldata.sliceD ((b.evalF env).toNat + off) 32 0)
  | .env e => e.read env.ctx
  | .obs i => env.obs i
  | .op1 o a => o.fn env.ctx (a.evalF env)
  | .op2 o a b => o.fn (a.evalF env) (b.evalF env)
  | .op3 o a b c => o.fn (a.evalF env) (b.evalF env) (c.evalF env)
  | .keccak ws => (ws.bytesF env).keccak
  | .load h k => h.evalF env (k.evalF env)
  | .word d => Bytes.toU256 (d.bytesF env)
  | .rdsize j => (env.rd j).length.toU256
  | .keccakR h x l =>
    let base := (x.evalF env).toNat
    Bytes.keccak ((List.range (l.evalF env).toNat).map (fun k => h.byteF env (base + k)))
/-- `Data.bytes`, a memory read's base evaluated once. -/
def Data.bytesF (env : Env) : Data → Bytes
  | .nil => []
  | .cons w ws => (w.evalF env).toBytes ++ ws.bytesF env
  | .part e s l ws => (e.evalF env).toBytes.sliceD s l 0 ++ ws.bytesF env
  | .cd b o l ws => env.ctx.calldata.sliceD ((b.evalF env).toNat + o) l 0 ++ ws.bytesF env
  | .lit bs ws => bs ++ ws.bytesF env
  | .rd j o l ws => (env.rd j).sliceD o l 0 ++ ws.bytesF env
  | .zeros l ws => List.replicate l 0 ++ ws.bytesF env
  | .mem h c o l ws =>
    let base := (c.evalF env).toNat + o
    (List.range l).map (fun k => h.byteF env (base + k)) ++ ws.bytesF env
def Store.evalF (env : Env) : Store → U256 → U256
  | .init => env.store
  | .write h k v => fun x => if x = k.evalF env then v.evalF env else h.evalF env x
/-- `Mem.byte`, a write's extent read off its byte string's static size (`Data.size`), so a read
passes over the writes that do not cover it without evaluating their bytes. -/
def Mem.byteF (env : Env) : Mem → Nat → UInt8
  | .zero, _ => 0
  | .entry b, j => env.mem b j
  | .write h c o d, j =>
    let base := (c.evalF env).toNat + o
    if base ≤ j ∧ j < base + d.size then (d.bytesF env).getD (j - base) 0 else h.byteF env j
  | .copy h c s o l, j =>
    let dst := (c.evalF env).toNat
    if dst ≤ j ∧ j < dst + s.count env (l.evalF env).toNat then
      s.byte env (h.byteF env) ((o.evalF env).toNat + (j - dst))
    else h.byteF env j
end

mutual
theorem Expr.evalF_eq (env : Env) : ∀ e : Expr, e.evalF env = e.eval env
  | .lit _ => rfl
  | .arg b _ => by simp only [Expr.evalF, Expr.eval, Expr.evalF_eq env b]
  | .env _ => rfl
  | .obs _ => rfl
  | .op1 _ a => by simp only [Expr.evalF, Expr.eval, Expr.evalF_eq env a]
  | .op2 _ a b => by simp only [Expr.evalF, Expr.eval, Expr.evalF_eq env a, Expr.evalF_eq env b]
  | .op3 _ a b c => by
    simp only [Expr.evalF, Expr.eval, Expr.evalF_eq env a, Expr.evalF_eq env b, Expr.evalF_eq env c]
  | .keccak ws => by simp only [Expr.evalF, Expr.eval, Data.bytesF_eq env ws]
  | .load h k => by simp only [Expr.evalF, Expr.eval, Store.evalF_eq env h, Expr.evalF_eq env k]
  | .word d => by simp only [Expr.evalF, Expr.eval, Data.bytesF_eq env d]
  | .rdsize _ => rfl
  | .keccakR h x l => by
    have e : h.byteF env = h.byte env := funext (Mem.byteF_eq env h)
    simp only [Expr.evalF, Expr.eval, Expr.evalF_eq env x, Expr.evalF_eq env l, e]
theorem Data.bytesF_eq (env : Env) : ∀ d : Data, d.bytesF env = d.bytes env
  | .nil => rfl
  | .cons w ws => by simp only [Data.bytesF, Data.bytes, Expr.evalF_eq env w, Data.bytesF_eq env ws]
  | .part e _ _ ws => by simp only [Data.bytesF, Data.bytes, Expr.evalF_eq env e, Data.bytesF_eq env ws]
  | .cd b _ _ ws => by simp only [Data.bytesF, Data.bytes, Expr.evalF_eq env b, Data.bytesF_eq env ws]
  | .lit _ ws => by simp only [Data.bytesF, Data.bytes, Data.bytesF_eq env ws]
  | .rd _ _ _ ws => by simp only [Data.bytesF, Data.bytes, Data.bytesF_eq env ws]
  | .zeros _ ws => by simp only [Data.bytesF, Data.bytes, Data.bytesF_eq env ws]
  | .mem h c _ _ ws => by
    have e : h.byteF env = h.byte env := funext (Mem.byteF_eq env h)
    simp only [Data.bytesF, Data.bytes, Expr.evalF_eq env c, Data.bytesF_eq env ws, e]
theorem Store.evalF_eq (env : Env) : ∀ h : Store, h.evalF env = h.eval env
  | .init => rfl
  | .write h k v => by
    funext x
    simp only [Store.evalF, Store.eval, Expr.evalF_eq env k, Expr.evalF_eq env v, Store.evalF_eq env h]
theorem Mem.byteF_eq (env : Env) : ∀ (h : Mem) (j : Nat), h.byteF env j = h.byte env j
  | .zero, _ => rfl
  | .entry _, _ => rfl
  | .write h c o d, j => by
    simp only [Mem.byteF, Mem.byte, Data.length_bytes, Expr.evalF_eq env c, Data.bytesF_eq env d,
      Mem.byteF_eq env h j]
  | .copy h c s o l, j => by
    have e : h.byteF env = h.byte env := funext (Mem.byteF_eq env h)
    simp only [Mem.byteF, Mem.byte, Expr.evalF_eq env c, Expr.evalF_eq env o, Expr.evalF_eq env l, e]
end

@[csimp] theorem Expr.eval_eq_evalF : @Expr.eval = @Expr.evalF := by
  funext env e; exact (Expr.evalF_eq env e).symm

@[csimp] theorem Data.bytes_eq_bytesF : @Data.bytes = @Data.bytesF := by
  funext env d; exact (Data.bytesF_eq env d).symm

@[csimp] theorem Store.eval_eq_evalF : @Store.eval = @Store.evalF := by
  funext env h; exact (Store.evalF_eq env h).symm

@[csimp] theorem Mem.byte_eq_byteF : @Mem.byte = @Mem.byteF := by
  funext env h j; exact (Mem.byteF_eq env h j).symm

end Dreggference.Evm.Sym
