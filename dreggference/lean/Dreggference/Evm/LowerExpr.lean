-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymSimp
import Dreggference.Evm.LowerArith
import Dreggference.Evm.LowerBits
import Dreggference.Evm.LowerKeccak

/-!
# Lowering lifted EVM expressions to word-circuit limbs

`compileE L ins e` builds, in `SlabM`, the four little-endian 64-bit limbs of the 256-bit value
of `e`. The atoms of a relation (call data words, context words, observed words) are given in
`ins` as limbs the circuit already holds (its public inputs); the storage words read at entry
are given in `L`, each with the limbs of its published key and word; everything else is
computed: literals as constants, `ADD`/`SUB` through the carry chain, `LT`/`GT` from the
subtraction's borrow, `EQ`/`ISZERO` through the zero test, `AND`/`OR`/`XOR`/`NOT` limb-wise,
the multiplicative operations through the multiplier (`LowerArith`: `MUL`, `DIV`, `MOD`, `SDIV`,
`SMOD`, `ADDMOD`, `MULMOD`, `EXP` by a literal), the bit operations (`LowerBits`: `SHL`, `SHR`,
`SAR`, `BYTE`, `SIGNEXTEND` as wiring when the amount or index is a literal, through its bits
otherwise; `SLT`, `SGT`, `CLZ`), a storage read at entry as its published word with its key
checked against the published key, a storage read after writes as a select on key equality, and
Keccak-256 of whole words through `keccakMsgW`.

`ins` is also the memo. `compileE` returns the limbs and `ins` extended by every node it
computed, newest first, so a subterm that occurs again (the lifter's expressions share subterms:
`DUP` copies a whole subterm, so a path's expressions are small graphs in memory and can be
exponential as trees) is found by `Inputs.find` and lowered once. `Inputs.find` compares through
`Expr.decEqP`, which answers at once for two pointers to the same node.

What the lowering does not take (an atom missing from `ins`, a storage key missing from `L`,
`EXP` by an operand, `BLOCKHASH`, `BLOBHASH`, a Keccak-256 of bytes that are not whole words,
`MLOAD` of composed bytes, the return data size) emits `failRow`, a row no witness satisfies.
So the decision "everything on the path is lowered" is made during the one memoised lowering
(`lowered`: the circuit holds no `failRow`), and `compileE_sound` needs no hypothesis about
which operations occur: when every entry of `ins` and `L` holds in `env`, the returned limbs
hold `e.eval env`, every entry of the returned memo holds, and its keys include `ins`'s.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256
set_option autoImplicit false

deriving instance DecidableEq for Data
deriving instance DecidableEq for Store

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
    | .arg n, .arg m => decOf (Expr.arg.injEq n m) inferInstance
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
    | .cd o l xs, .cd o' l' xs' =>
      decAndThen (Data.cd.injEq o l xs o' l' xs') inferInstance fun _ =>
        decAndThen rfl inferInstance fun _ => Data.decEqP xs xs'
    | .lit bs xs, .lit bs' xs' =>
      decAndThen (Data.lit.injEq bs xs bs' xs') inferInstance fun _ => Data.decEqP xs xs'
    | .rd j o l xs, .rd j' o' l' xs' =>
      decAndThen (Data.rd.injEq j o l xs j' o' l' xs') inferInstance fun _ =>
        decAndThen rfl inferInstance fun _ => decAndThen rfl inferInstance fun _ =>
          Data.decEqP xs xs'
    | .zeros l xs, .zeros l' xs' =>
      decAndThen (Data.zeros.injEq l xs l' xs') inferInstance fun _ => Data.decEqP xs xs'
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
end

/-- Boolean equality of expressions through `Expr.decEqP`. -/
def Expr.beqP (a b : Expr) : Bool := @decide (a = b) (Expr.decEqP a b)

theorem Expr.beqP_eq (a b : Expr) : a.beqP b = decide (a = b) :=
  Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (@of_decide_eq_true _ (Expr.decEqP a b) h),
    fun h => @decide_eq_true _ (Expr.decEqP a b) (of_decide_eq_true h)⟩

/-! ## Expressions -/

/-- Limbs the circuit holds for expressions: the atoms of a relation, then every node the
lowering computed, newest first. -/
abbrev Inputs := List (Expr × List SlabLin)

def Inputs.find (ins : Inputs) (e : Expr) : Option (List SlabLin) :=
  (ins.find? fun p => p.1.beqP e).map (·.2)

theorem Inputs.not_mem_of_find {ins : Inputs} {e : Expr} (h : ins.find e = none) :
    e ∉ ins.map Prod.fst := by
  unfold Inputs.find at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  intro hm
  obtain ⟨⟨e', ls⟩, hm2, he⟩ := List.mem_map.mp hm
  simp only at he
  subst he
  exact absurd (by rw [Expr.beqP_eq]; exact decide_eq_true rfl) (h _ hm2)

theorem Inputs.find_mem {ins : Inputs} {e : Expr} {ls : List SlabLin} (h : ins.find e = some ls) :
    (e, ls) ∈ ins := by
  unfold Inputs.find at h
  obtain ⟨⟨e', ls'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Expr.beqP_eq, decide_eq_true_eq] at hp
  subst hp
  exact hm

/-- The literal an expression is, if it is one. -/
def Expr.litOf? : Expr → Option Nat
  | .lit n => some n
  | _ => none

theorem Expr.litOf?_some {e : Expr} {n : Nat} (h : e.litOf? = some n) : e = .lit n := by
  cases e <;> simp [Expr.litOf?] at h; rw [h]

/-! ## What is not lowered -/

/-- A row no witness satisfies: `0 & 0 = 1`. -/
def failRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.const 1#64⟩

theorem failRow_unsat (w : Nat → BitVec 64) : ¬ failRow.Sat w := by
  simp [failRow, SlabAndRow.Sat, eval_zero, eval_const]

/-- An operation the lowering does not take: the circuit becomes unsatisfiable. -/
def failW : SlabM Unit := emitRow failRow

theorem failW_sound (w : Nat → BitVec 64) : SlabSound w failW (fun _ => False) :=
  (emitRow_sound w failRow).weaken fun _ h => failRow_unsat w h

theorem failW_noPub : NoPub failW := NoPub.of (emitRow_pubIoRev _)

/-- Every operation of the circuit is lowered: it holds no `failRow`. -/
def lowered (c : SlabCircuit) : Bool := !c.andRows.contains failRow

/-! ## Storage words read at entry -/

/-- The storage words read at entry that a circuit holds: the key's expression, and the limbs of
the key and of the word it publishes for it. -/
abbrev Loads := List (Expr × List SlabLin × List SlabLin)

def Loads.find (L : Loads) (k : Expr) : Option (List SlabLin × List SlabLin) :=
  (L.find? fun p => p.1.beqP k).map (·.2)

theorem Loads.find_mem {L : Loads} {k : Expr} {kc vc : List SlabLin}
    (h : L.find k = some (kc, vc)) : (k, kc, vc) ∈ L := by
  unfold Loads.find at h
  obtain ⟨⟨k', kc', vc'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Expr.beqP_eq, decide_eq_true_eq] at hp
  subst hp
  exact hm

/-- What the published words of `L` claim of `env`: storage at entry holds each published word
at its published key. -/
def LoadsHold (w : Nat → BitVec 64) (env : Env) (L : Loads) : Prop :=
  ∀ k kc vc, (k, kc, vc) ∈ L → kc.length = 4 ∧ vc.length = 4 ∧
    (env.store (Nat.toU256 (linsVal w kc))).toNat = linsVal w vc

/-! ## One node over its operands' limbs -/

/-- A one-operand operation on its operand's limbs `x`. -/
def op1L : Op1 → List SlabLin → SlabM (List SlabLin)
  | .iszero, x => do
    let f ← isZeroW x
    return flagLins f
  | .not, x => pure (notLins x)
  | .clz, x => clzL x
  | .blobhash, _ | .blockhash, _ => do failW; pure (litLins 0)

/-- A two-operand operation of `a` and `b` on their limbs `x` and `y`. A literal shift amount or
byte index is wiring; `EXP` by an operand that is not a literal is not lowered (`failW`). -/
def op2L : Op2 → Expr → Expr → List SlabLin → List SlabLin → SlabM (List SlabLin)
  | .add, _, _, x, y => addW x y
  | .sub, _, _, x, y => do
    let r ← subW x y
    return r.1
  | .lt, _, _, x, y => do
    let r ← subW x y
    return flagLins r.2
  | .gt, _, _, x, y => do
    let r ← subW y x
    return flagLins r.2
  | .eq, _, _, x, y => do
    let f ← isZeroW (List.zipWith SlabLin.xor x y)
    return flagLins f
  | .and, _, _, x, y => andW x y
  | .xor, _, _, x, y => pure (List.zipWith SlabLin.xor x y)
  | .or, _, _, x, y => do
    let u ← andW x y
    return List.zipWith SlabLin.xor (List.zipWith SlabLin.xor x y) u
  | .mul, _, _, x, y => mulL x y
  | .div, _, _, x, y => do
    let r ← divModL x y
    return r.1
  | .mod, _, _, x, y => do
    let r ← divModL x y
    return r.2
  | .sdiv, _, _, x, y => sdivL x y
  | .smod, _, _, x, y => smodL x y
  | .exp, _, b, x, _ => match b with
    | .lit n => expK x (Nat.toU256 n).toNat
    | _ => do failW; pure (litLins 0)
  | .shl, a, _, x, y => match a.litOf? with
    | some n => shlK n y
    | none => shlL x y
  | .shr, a, _, x, y => match a.litOf? with
    | some n => shrK n y
    | none => shrL x y
  | .sar, a, _, x, y => match a.litOf? with
    | some n => sarK n y
    | none => sarL x y
  | .byte, a, _, x, y => match a.litOf? with
    | some n => byteK n y
    | none => byteL x y
  | .signextend, a, _, x, y => match a.litOf? with
    | some n => signextendK n y
    | none => signextendL x y
  | .slt, _, _, x, y => sltL x y
  | .sgt, _, _, x, y => sgtL x y

/-- A three-operand operation on its operands' limbs. -/
def op3L : Op3 → List SlabLin → List SlabLin → List SlabLin → SlabM (List SlabLin)
  | .addmod, x, y, z => addmodL x y z
  | .mulmod, x, y, z => mulmodL x y z

/-- A storage read at key limbs `key` through one write of `v` at `k`, over the read `old`
beneath it. -/
def readThroughW (key k v old : List SlabLin) : SlabM (List SlabLin) := do
  let f ← isZeroW (List.zipWith SlabLin.xor key k)
  selectW f v old

/-! ## The lowering -/

mutual
def compileE (L : Loads) (ins : Inputs) (e : Expr) : SlabM (List SlabLin × Inputs) :=
  match ins.find e with
  | some ls => pure (ls, ins)
  | none => match e with
    | .lit n => pure (litLins n, ins)
    | .op1 o a => do
      let ra ← compileE L ins a
      let r ← op1L o ra.1
      return (r, (.op1 o a, r) :: ra.2)
    | .op2 o a b => do
      let ra ← compileE L ins a
      let rb ← compileE L ra.2 b
      let r ← op2L o a b ra.1 rb.1
      return (r, (.op2 o a b, r) :: rb.2)
    | .op3 o a b c => do
      let ra ← compileE L ins a
      let rb ← compileE L ra.2 b
      let rc ← compileE L rb.2 c
      let r ← op3L o ra.1 rb.1 rc.1
      return (r, (.op3 o a b c, r) :: rc.2)
    | .load .init k => match L.find k with
      | some (kc, vc) => do
        let rk ← compileE L ins k
        assertLins rk.1 kc
        return (vc, (.load .init k, vc) :: rk.2)
      | none => do failW; pure (litLins 0, ins)
    | .load (.write h k v) x => do
      let rx ← compileE L ins x
      let rk ← compileE L rx.2 k
      let rv ← compileE L rk.2 v
      let ro ← compileE L rv.2 (.load h x)
      let r ← readThroughW rx.1 rk.1 rv.1 ro.1
      return (r, (.load (.write h k v) x, r) :: ro.2)
    | .keccak d => do
      let rd ← compileData L ins d
      let r ← keccakMsgW rd.1
      return (r, (.keccak d, r) :: rd.2)
    | _ => do failW; pure (litLins 0, ins)
termination_by sizeOf e
/-- The message words of a byte string of whole words: each word's limbs byte swapped. -/
def compileData (L : Loads) (ins : Inputs) (d : Data) : SlabM (List WWord × Inputs) :=
  match d with
  | .nil => pure ([], ins)
  | .cons x xs => do
    let r ← compileE L ins x
    let m ← wordMsgW r.1
    let rs ← compileData L r.2 xs
    return (m ++ rs.1, rs.2)
  | _ => do failW; pure ([], ins)
termination_by sizeOf d
end

/-- Every entry's limbs hold its expression's value. -/
def InputsHold (w : Nat → BitVec 64) (env : Env) (ins : Inputs) : Prop :=
  ∀ e ls, (e, ls) ∈ ins → ls.length = 4 ∧ linsVal w ls = (e.eval env).toNat

theorem InputsHold.cons {w : Nat → BitVec 64} {env : Env} {ins : Inputs} {e : Expr}
    {ls : List SlabLin} (hins : InputsHold w env ins) (he : Holds w ls (e.eval env)) :
    InputsHold w env ((e, ls) :: ins) := by
  intro e' ls' hm
  rcases List.mem_cons.mp hm with hm | hm
  · simp only [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact he
  · exact hins e' ls' hm

theorem InputsHold.append {w : Nat → BitVec 64} {env : Env} {ins ins' : Inputs}
    (h : InputsHold w env ins) (h' : InputsHold w env ins') : InputsHold w env (ins ++ ins') := by
  intro e ls hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h e ls hm
  · exact h' e ls hm

/-- What `compileE ins e` returns, `r`: limbs holding `e`'s value, and a memo whose entries hold
and whose keys include `ins`'s. -/
structure Compiled (w : Nat → BitVec 64) (env : Env) (ins : Inputs) (e : Expr)
    (r : List SlabLin × Inputs) : Prop where
  holds : Holds w r.1 (e.eval env)
  memo : InputsHold w env r.2
  keys : ins.map Prod.fst ⊆ r.2.map Prod.fst

theorem Compiled.node {w : Nat → BitVec 64} {env : Env} {ins m : Inputs} {e : Expr}
    {r : List SlabLin} (hm : InputsHold w env m) (hk : ins.map Prod.fst ⊆ m.map Prod.fst)
    (hr : Holds w r (e.eval env)) : Compiled w env ins e (r, (e, r) :: m) :=
  ⟨hr, hm.cons hr, List.subset_cons_of_subset _ hk⟩

theorem op1L_sound (w : Nat → BitVec 64) (env : Env) (o : Op1) (a : Expr) {x : List SlabLin}
    (hx : Holds w x (a.eval env)) :
    SlabSound w (op1L o x) (fun r => Holds w r ((Expr.op1 o a).eval env)) := by
  cases o with
  | iszero =>
    rw [op1L]
    apply (isZeroW_sound w x).step; intro f ⟨_, hfv⟩
    apply SlabSound.pure
    show Holds w (flagLins f) (U256.eqCheck (a.eval env) 0)
    unfold U256.eqCheck
    have := holds_flag (b := decide (a.eval env = 0)) (w := w) (f := f) (by
      rw [hfv, hx.2]
      by_cases h : a.eval env = 0 <;> simp [h, toNat_eq_zero_iff])
    simpa using this
  | not =>
    rw [op1L]
    apply SlabSound.pure
    refine ⟨by simp [notLins, hx.1], ?_⟩
    show linsVal w (notLins x) = (~~~ a.eval env).toNat
    rw [linsVal_notLins, hx.1, hx.2, U256.toNat_complement]
  | clz => exact clzL_sound w _ _ hx
  | blobhash | blockhash => rw [op1L]; exact (failW_sound w).step fun _ h => h.elim

theorem op2L_sound (w : Nat → BitVec 64) (env : Env) (o : Op2) (a b : Expr)
    {x y : List SlabLin} (hx : Holds w x (a.eval env)) (hy : Holds w y (b.eval env)) :
    SlabSound w (op2L o a b x y) (fun r => Holds w r ((Expr.op2 o a b).eval env)) := by
  cases o with
  | add =>
    rw [op2L]
    refine (addW_sound w x y (by rw [hx.1, hy.1])).weaken fun r ⟨hl, hv⟩ => ?_
    refine ⟨by rw [hl, hx.1], ?_⟩
    show _ = (a.eval env + b.eval env).toNat
    rw [hv, hx.1, hx.2, hy.2, U256.toNat_add]; rfl
  | sub =>
    rw [op2L]
    apply (subW_sound w x y (by rw [hx.1, hy.1])).step; intro r ⟨hl, hv, _, _⟩
    apply SlabSound.pure
    refine ⟨by rw [hl, hx.1], ?_⟩
    show _ = (a.eval env - b.eval env).toNat
    rw [hv, hx.1, hx.2, hy.2, U256.toNat_sub]
    have := U256.toNat_lt (a.eval env)
    have := U256.toNat_lt (b.eval env)
    show _ = (2 ^ 256 + (a.eval env).toNat - (b.eval env).toNat) % 2 ^ 256
    congr 1; omega
  | lt =>
    rw [op2L]
    apply (subW_sound w x y (by rw [hx.1, hy.1])).step; intro r ⟨_, _, _, hf⟩
    apply SlabSound.pure
    show Holds w (flagLins r.2) (U256.ltCheck (a.eval env) (b.eval env))
    unfold U256.ltCheck
    have := holds_flag (b := decide (a.eval env < b.eval env)) (w := w) (f := r.2) (by
      rw [hf, hx.2, hy.2]; simp [U256.lt_iff_toNat_lt_toNat])
    simpa using this
  | gt =>
    rw [op2L]
    apply (subW_sound w y x (by rw [hx.1, hy.1])).step; intro r ⟨_, _, _, hf⟩
    apply SlabSound.pure
    show Holds w (flagLins r.2) (U256.gtCheck (a.eval env) (b.eval env))
    unfold U256.gtCheck
    have := holds_flag (b := decide (b.eval env < a.eval env)) (w := w) (f := r.2) (by
      rw [hf, hx.2, hy.2]; simp [U256.lt_iff_toNat_lt_toNat])
    simpa [GT.gt] using this
  | eq =>
    rw [op2L]
    apply (isZeroW_sound w _).step; intro f ⟨_, hfv⟩
    apply SlabSound.pure
    show Holds w (flagLins f) (U256.eqCheck (a.eval env) (b.eval env))
    unfold U256.eqCheck
    have := holds_flag (b := decide (a.eval env = b.eval env)) (w := w) (f := f) (by
      rw [hfv]
      by_cases h : a.eval env = b.eval env
      · rw [if_pos ((eq_iff_xor_zero hx hy).mpr h)]; simp [h]
      · rw [if_neg (fun h' => h ((eq_iff_xor_zero hx hy).mp h'))]; simp [h])
    simpa using this
  | and =>
    rw [op2L]
    refine (andW_sound w x y).weaken fun r hr => ?_
    apply Holds.of_limbs
    show _ = u256Limbs (U256.and (a.eval env) (b.eval env))
    rw [hr, hx.limbs, hy.limbs, u256Limbs_and]
  | xor =>
    rw [op2L]
    apply SlabSound.pure
    apply Holds.of_limbs
    show _ = u256Limbs (U256.xor (a.eval env) (b.eval env))
    rw [map_zipWith_xor, hx.limbs, hy.limbs, u256Limbs_xor]
  | or =>
    rw [op2L]
    apply (andW_sound w x y).step; intro u hu
    apply SlabSound.pure
    apply Holds.of_limbs
    show _ = u256Limbs (U256.or (a.eval env) (b.eval env))
    rw [map_zipWith_xor, map_zipWith_xor, hu, hx.limbs, hy.limbs, u256Limbs_or]
    generalize u256Limbs (a.eval env) = p
    generalize u256Limbs (b.eval env) = q
    induction p generalizing q with
    | nil => rfl
    | cons c p ih =>
      cases q with
      | nil => rfl
      | cons d q =>
        simp only [List.zipWith_cons_cons, ih q, ← or_eq_xor_and]
  | mul => exact mulL_sound w hx hy
  | div =>
    rw [op2L]
    apply (divModL_sound w hx hy).step; intro r hr
    exact SlabSound.pure w _ hr.1
  | mod =>
    rw [op2L]
    apply (divModL_sound w hx hy).step; intro r hr
    exact SlabSound.pure w _ hr.2
  | sdiv => exact sdivL_sound w hx hy
  | smod => exact smodL_sound w hx hy
  | exp =>
    cases b with
    | lit n =>
      rw [op2L]
      refine (expK_sound w hx _).weaken fun r hr => ?_
      show Holds w r (U256.exp (a.eval env) (Nat.toU256 n))
      rw [← expK_exp]; exact hr
    | _ => simp only [op2L]; exact (failW_sound w).step fun _ h => h.elim
  | shl =>
    rw [op2L]
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact shlK_sound w _ _ _ hy
    | none => exact shlL_sound w _ _ _ _ hx hy
  | shr =>
    rw [op2L]
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact shrK_sound w _ _ _ hy
    | none => exact shrL_sound w _ _ _ _ hx hy
  | sar =>
    rw [op2L]
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact sarK_sound w _ _ _ hy
    | none => exact sarL_sound w _ _ _ _ hx hy
  | byte =>
    rw [op2L]
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact byteK_sound w _ _ _ hy
    | none => exact byteL_sound w _ _ _ _ hx hy
  | signextend =>
    rw [op2L]
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact signextendK_sound w _ _ _ hy
    | none => exact signextendL_sound w _ _ _ _ hx hy
  | slt => exact sltL_sound w _ _ _ _ hx hy
  | sgt => exact sgtL_sound w _ _ _ _ hx hy

theorem op3L_sound (w : Nat → BitVec 64) (env : Env) (o : Op3) (a b c : Expr)
    {x y z : List SlabLin} (hx : Holds w x (a.eval env)) (hy : Holds w y (b.eval env))
    (hz : Holds w z (c.eval env)) :
    SlabSound w (op3L o x y z) (fun r => Holds w r ((Expr.op3 o a b c).eval env)) := by
  cases o with
  | addmod => exact addmodL_sound w hx hy hz
  | mulmod => exact mulmodL_sound w hx hy hz

theorem readThroughW_sound (w : Nat → BitVec 64) {key k' v' old : List SlabLin} {x k v o : U256}
    (hkey : Holds w key x) (hk' : Holds w k' k) (hv' : Holds w v' v) (hold : Holds w old o) :
    SlabSound w (readThroughW key k' v' old) (fun r => Holds w r (if x = k then v else o)) := by
  unfold readThroughW
  apply (isZeroW_sound w _).step; intro f ⟨hfc, hfv⟩
  refine (selectW_sound w f v' old _ _ hfc hv' hold).weaken fun r hr => ?_
  have hb : (bit0 w f = 1) ↔ x = k := by
    rcases carryBit_cases hfc with ⟨he, hbit⟩ | ⟨he, hbit⟩
    · rw [hbit]
      rw [he] at hfv
      constructor
      · intro h; cases h
      · intro h
        rw [if_pos ((eq_iff_xor_zero hkey hk').mpr h)] at hfv
        cases hfv
    · rw [hbit]
      rw [he] at hfv
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases hne : x = k
      · exact hne
      · rw [if_neg (fun h' => hne ((eq_iff_xor_zero hkey hk').mp h'))] at hfv
        cases hfv
  by_cases hxk : x = k
  · rw [if_pos (hb.mpr hxk)] at hr; rw [if_pos hxk]; exact hr
  · rw [if_neg (fun h' => hxk (hb.mp h'))] at hr; rw [if_neg hxk]; exact hr


theorem compileE_cases (w : Nat → BitVec 64) (env : Env) (L : Loads) (ins : Inputs)
    (hins : InputsHold w env ins) (e : Expr)
    (hnode : ins.find e = none → SlabSound w (compileE L ins e) (Compiled w env ins e)) :
    SlabSound w (compileE L ins e) (Compiled w env ins e) := by
  cases hf : ins.find e with
  | some ls =>
    rw [compileE.eq_def, hf]
    exact SlabSound.pure w _ ⟨hins e ls (Inputs.find_mem hf), hins, List.Subset.refl _⟩
  | none => exact hnode hf

/-- What `compileData ins d` returns: message words whose bytes are `d`'s, and a memo whose
entries hold and whose keys include `ins`'s. -/
def DataCompiled (w : Nat → BitVec 64) (env : Env) (ins : Inputs) (d : Data)
    (r : List WWord × Inputs) : Prop :=
  (r.1.map (·.val w)).flatMap le8 = d.bytes env ∧ InputsHold w env r.2 ∧
    ins.map Prod.fst ⊆ r.2.map Prod.fst

mutual
/-- **The lowering of an expression.** From a memo and entry reads whose entries hold in `env`:
the returned limbs hold the expression's value, every entry of the returned memo holds, and its
keys include the memo's. -/
theorem compileE_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (ins : Inputs) (hins : InputsHold w env ins) (e : Expr) :
    SlabSound w (compileE L ins e) (Compiled w env ins e) := by
  refine compileE_cases w env L ins hins e (fun hf => ?_)
  match e with
  | .lit n =>
    rw [compileE.eq_def, hf]
    exact SlabSound.pure w _ ⟨⟨rfl, linsVal_litLins w n⟩, hins, List.Subset.refl _⟩
  | .op1 o a =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL ins hins a).step; intro ra ha
    apply (op1L_sound w env o a ha.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node ha.memo ha.keys hr)
  | .op2 o a b =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL ins hins a).step; intro ra ha
    apply (compileE_sound w env L hL ra.2 ha.memo b).step; intro rb hb
    apply (op2L_sound w env o a b ha.holds hb.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node hb.memo (ha.keys.trans hb.keys) hr)
  | .op3 o a b c =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL ins hins a).step; intro ra ha
    apply (compileE_sound w env L hL ra.2 ha.memo b).step; intro rb hb
    apply (compileE_sound w env L hL rb.2 hb.memo c).step; intro rc hc
    apply (op3L_sound w env o a b c ha.holds hb.holds hc.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node hc.memo ((ha.keys.trans hb.keys).trans hc.keys) hr)
  | .load .init k =>
    rw [compileE.eq_def, hf]
    dsimp only
    rcases hk : L.find k with _ | ⟨kc, vc⟩
    · exact (failW_sound w).step fun _ h => h.elim
    · obtain ⟨hkl, hvl, hst⟩ := hL k kc vc (Loads.find_mem hk)
      apply (compileE_sound w env L hL ins hins k).step; intro rk hrk
      apply (assertLins_sound w rk.1 kc (by rw [hrk.holds.1, hkl])).step; intro _ heq
      apply SlabSound.pure
      refine Compiled.node hrk.memo hrk.keys ⟨hvl, ?_⟩
      show linsVal w vc = (env.store (k.eval env)).toNat
      rw [← hst, ← heq, hrk.holds.2, toU256_toNat]
  | .load (.write h k v) x =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL ins hins x).step; intro rx hrx
    apply (compileE_sound w env L hL rx.2 hrx.memo k).step; intro rk hrk
    have k2 := hrx.keys.trans hrk.keys
    apply (compileE_sound w env L hL rk.2 hrk.memo v).step; intro rv hrv
    have k3 := k2.trans hrv.keys
    apply (compileE_sound w env L hL rv.2 hrv.memo (.load h x)).step; intro ro hro
    apply (readThroughW_sound w hrx.holds hrk.holds hrv.holds hro.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node hro.memo (k3.trans hro.keys) hr)
  | .keccak d =>
    rw [compileE.eq_def, hf]
    apply (compileData_sound w env L hL ins hins d).step; intro rd ⟨hb, hm, hk⟩
    apply (keccakMsgW_sound w rd.1 (d.bytes env) hb).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node hm hk hr)
  | .arg _ | .env _ | .obs _ | .word _ | .rdsize _ =>
    rw [compileE.eq_def, hf]
    exact (failW_sound w).step fun _ h => h.elim
termination_by sizeOf e
/-- The lowering of a byte string of whole words. -/
theorem compileData_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (ins : Inputs) (hins : InputsHold w env ins) (d : Data) :
    SlabSound w (compileData L ins d) (DataCompiled w env ins d) := by
  match d with
  | .nil =>
    rw [compileData.eq_def]
    exact SlabSound.pure w _ ⟨rfl, hins, List.Subset.refl _⟩
  | .cons x xs =>
    rw [compileData.eq_def]
    apply (compileE_sound w env L hL ins hins x).step; intro r hr
    apply (wordMsgW_sound w r.1 _ hr.holds).step; intro m hm
    apply (compileData_sound w env L hL r.2 hr.memo xs).step; intro rs ⟨hrs, hmemo, hkeys⟩
    apply SlabSound.pure
    refine ⟨?_, hmemo, hr.keys.trans hkeys⟩
    rw [List.map_append, List.flatMap_append, hm, hrs]
    rfl
  | .part .. | .cd .. | .lit .. | .rd .. | .zeros .. =>
    rw [compileData.eq_def]
    exact (failW_sound w).step fun _ h => h.elim
termination_by sizeOf d
end

/-! ## Public words -/

theorem op1L_noPub (o : Op1) (x : List SlabLin) : NoPub (op1L o x) := by
  cases o with
  | iszero => exact NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _
  | not => exact NoPub.pure _
  | clz => exact NoPub.of (fun s => by simp [op1L, clzL])
  | blobhash | blockhash => exact NoPub.bind failW_noPub fun _ => NoPub.pure _

theorem op2L_noPub (o : Op2) (a b : Expr) (x y : List SlabLin) : NoPub (op2L o a b x y) := by
  cases o <;> simp only [op2L]
  case add => exact NoPub.of (addW_pubIoRev _ _)
  case sub | lt | gt =>
    exact NoPub.bind (NoPub.of (subW_pubIoRev _ _)) fun _ => NoPub.pure _
  case eq => exact NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _
  case and => exact NoPub.of (andW_pubIoRev _ _)
  case xor => exact NoPub.pure _
  case or => exact NoPub.bind (NoPub.of (andW_pubIoRev _ _)) fun _ => NoPub.pure _
  case mul => exact NoPub.of (mulL_pubIoRev _ _)
  case div | mod => exact NoPub.bind (NoPub.of (divModL_pubIoRev _ _)) fun _ => NoPub.pure _
  case sdiv => exact NoPub.of (sdivL_pubIoRev _ _)
  case smod => exact NoPub.of (smodL_pubIoRev _ _)
  case exp =>
    split
    · exact NoPub.of (expK_pubIoRev _ _)
    · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
  case shl =>
    split
    · exact NoPub.of (shlK_pubIoRev _ _)
    · exact NoPub.of (shlL_pubIoRev _ _)
  case shr =>
    split
    · exact NoPub.of (shrK_pubIoRev _ _)
    · exact NoPub.of (shrL_pubIoRev _ _)
  case sar =>
    split
    · exact NoPub.of (sarK_pubIoRev _ _)
    · exact NoPub.of (sarL_pubIoRev _ _)
  case byte =>
    split
    · exact NoPub.of (byteK_pubIoRev _ _)
    · exact NoPub.of (byteL_pubIoRev _ _)
  case signextend =>
    split
    · exact NoPub.of (signextendK_pubIoRev _ _)
    · exact NoPub.of (signextendL_pubIoRev _ _)
  case slt => exact NoPub.of (fun s => by simp [sltL])
  case sgt => exact NoPub.of (fun s => by simp [sgtL, sltL])

theorem op3L_noPub (o : Op3) (x y z : List SlabLin) : NoPub (op3L o x y z) := by
  cases o with
  | addmod => exact NoPub.of (addmodL_pubIoRev _ _ _)
  | mulmod => exact NoPub.of (mulmodL_pubIoRev _ _ _)

theorem readThroughW_noPub (key k v old : List SlabLin) : NoPub (readThroughW key k v old) :=
  NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => selectW_noPub _ _ _

mutual
theorem compileE_noPub (L : Loads) (ins : Inputs) (e : Expr) : NoPub (compileE L ins e) := by
  rw [compileE.eq_def]
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.pure _
    · exact NoPub.bind (compileE_noPub L ins _) fun _ =>
        NoPub.bind (op1L_noPub _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L ins _) fun ra =>
        NoPub.bind (compileE_noPub L ra.2 _) fun _ =>
        NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L ins _) fun ra =>
        NoPub.bind (compileE_noPub L ra.2 _) fun rb =>
        NoPub.bind (compileE_noPub L rb.2 _) fun _ =>
        NoPub.bind (op3L_noPub _ _ _ _) fun _ => NoPub.pure _
    · split
      · exact NoPub.bind (compileE_noPub L ins _) fun _ =>
          NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => NoPub.pure _
      · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L ins _) fun rx =>
        NoPub.bind (compileE_noPub L rx.2 _) fun rk =>
        NoPub.bind (compileE_noPub L rk.2 _) fun rv =>
        NoPub.bind (compileE_noPub L rv.2 _) fun _ =>
        NoPub.bind (readThroughW_noPub _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileData_noPub L ins _) fun _ =>
        NoPub.bind (keccakMsgW_noPub _) fun _ => NoPub.pure _
    · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by sizeOf e
theorem compileData_noPub (L : Loads) (ins : Inputs) (d : Data) : NoPub (compileData L ins d) := by
  rw [compileData.eq_def]
  split
  · exact NoPub.pure _
  · exact NoPub.bind (compileE_noPub L ins _) fun r => NoPub.bind (wordMsgW_noPub _) fun _ =>
      NoPub.bind (compileData_noPub L r.2 _) fun _ => NoPub.pure _
  · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by sizeOf d
end

end Dreggference.Evm.Sym
