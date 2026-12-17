-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymSimp
import Dreggference.Evm.LowerArith
import Dreggference.Evm.LowerBits
import Dreggference.Evm.LowerKeccak
import Dreggference.Evm.LowerBytes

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
Keccak-256 of any byte string through `keccakLayW` (`LowerKeccak`: literal bytes are constants of
the layout, every other piece is placed as message words at its byte offset, call data and return
data 32 bytes at a time from the atom words that hold them).

`ins` is also the memo. `compileE` returns the limbs and `ins` extended by every node it
computed, newest first, so a subterm that occurs again (the lifter's expressions share subterms:
`DUP` copies a whole subterm, so a path's expressions are small graphs in memory and can be
exponential as trees) is found by `Inputs.find` and lowered once. `Inputs.find` compares through
`Expr.decEqP`, which answers at once for two pointers to the same node.

What the lowering does not take (an atom missing from `ins`, which is where a call data word at a
computed offset lands: the path's plan holds atoms only for call data at literal offsets; a
memory read the lifter did not resolve (`Data.mem`), until memory reads are published as records; a storage key missing from `L`,
`EXP` by an operand, `BLOCKHASH`, `BLOBHASH`, `MLOAD` of more than 32 composed bytes, the return
data size) emits `failRow`, a row no witness satisfies.
So the decision "everything on the path is lowered" is made during the one memoised lowering
(`lowered`: the circuit holds no `failRow`), and `compileE_sound` needs no hypothesis about
which operations occur: when every entry of `ins` and `L` holds in `env`, the returned limbs
hold `e.eval env`, every entry of the returned memo holds, and its keys include `ins`'s.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256
open Dreggference.Evm.SlabSolve (DivHint)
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

/-! ## Words read against published records -/

/-- The words a circuit reads against published records. `st`: storage words at entry, each with
its key's expression and the limbs of the published key and word. `cd`: call data words at a
computed offset (`Expr.arg b o` with `b` not a literal), each with its base expression and literal
offset and the limbs of the published base and word. -/
structure Loads where
  st : List (Expr × List SlabLin × List SlabLin) := []
  cd : List ((Expr × Nat) × List SlabLin × List SlabLin) := []

def Loads.find (L : Loads) (k : Expr) : Option (List SlabLin × List SlabLin) :=
  (L.st.find? fun p => p.1.beqP k).map (·.2)

theorem Loads.find_mem {L : Loads} {k : Expr} {kc vc : List SlabLin}
    (h : L.find k = some (kc, vc)) : (k, kc, vc) ∈ L.st := by
  unfold Loads.find at h
  obtain ⟨⟨k', kc', vc'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Expr.beqP_eq, decide_eq_true_eq] at hp
  subst hp
  exact hm

/-- The call data record of base `b` and offset `o`. -/
def Loads.findCd (L : Loads) (b : Expr) (o : Nat) : Option (List SlabLin × List SlabLin) :=
  (L.cd.find? fun p => p.1.1.beqP b && p.1.2 == o).map (·.2)

theorem Loads.findCd_mem {L : Loads} {b : Expr} {o : Nat} {kc vc : List SlabLin}
    (h : L.findCd b o = some (kc, vc)) : ((b, o), kc, vc) ∈ L.cd := by
  unfold Loads.findCd at h
  obtain ⟨⟨⟨b', o'⟩, kc', vc'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Expr.beqP_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact hm

/-- What the published words of `L` claim of `env`: storage at entry holds each published word
at its published key, and each published call data word is the call's 32 bytes from its
published base plus its offset. -/
structure LoadsHold (w : Nat → BitVec 64) (env : Env) (L : Loads) : Prop where
  st : ∀ k kc vc, (k, kc, vc) ∈ L.st → kc.length = 4 ∧ vc.length = 4 ∧
    (env.store (Nat.toU256 (linsVal w kc))).toNat = linsVal w vc
  cd : ∀ b o kc vc, ((b, o), kc, vc) ∈ L.cd → kc.length = 4 ∧ vc.length = 4 ∧
    (Bytes.toU256 (env.ctx.calldata.sliceD (linsVal w kc + o) 32 0)).toNat = linsVal w vc

/-! ## One node over its operands' limbs -/

/-- A one-operand operation on its operand's limbs `x`. -/
def op1L : Op1 → List SlabLin → SlabM (List SlabLin)
  | .iszero, x => do
    let f ← isZeroW x
    return flagLins f
  | .not, x => pure (notLins x)
  | .clz, x => clzL x
  | .blobhash, _ | .blockhash, _ => do failW; pure (litLins 0)

/-- A builder's limbs with no division hint. -/
@[inline] def noH (m : SlabM (List SlabLin)) : SlabM (List SlabLin × List DivHint) := do
  let r ← m
  return (r, [])

theorem noH_sound {w : Nat → BitVec 64} {m : SlabM (List SlabLin)} {P : List SlabLin → Prop}
    (h : SlabSound w m P) : SlabSound w (noH m) (fun r => P r.1) :=
  h.step fun r hr => SlabSound.pure w _ hr

theorem noH_holds {w : Nat → BitVec 64} {m : SlabM (List SlabLin)} {x : U256}
    (h : SlabSound w m (fun r => Holds w r x)) : SlabSound w (noH m) (fun r => Holds w r.1 x) :=
  h.step fun r hr => SlabSound.pure w _ hr

theorem noH_noPub {m : SlabM (List SlabLin)} (h : NoPub m) : NoPub (noH m) :=
  NoPub.bind h fun _ => NoPub.pure _

/-- The power of two a literal is: `k` with `n = 2^k`, `1 ≤ k < 256`. -/
def pow2Of? (n : Nat) : Option Nat :=
  if 2 ^ n.log2 = n ∧ 1 ≤ n.log2 ∧ n.log2 < 256 then some n.log2 else none

theorem pow2Of?_some {n k : Nat} (h : pow2Of? n = some k) : n = 2 ^ k ∧ 1 ≤ k ∧ k < 256 := by
  unfold pow2Of? at h
  split at h
  · next hc => cases h; exact ⟨hc.1.symm, hc.2.1, hc.2.2⟩
  · cases h

/-- A two-operand operation of `a` and `b` on their limbs `x` and `y`, with the division hints
of the quotient and remainder words it allocates (`DivHint`, for the witness). A literal shift
amount or byte index is wiring; `EXP` takes a literal exponent, or a literal power of two as its
base (`expPow2L`); any other `EXP` is not lowered (`failW`). -/
def op2L : Op2 → Expr → Expr → List SlabLin → List SlabLin → SlabM (List SlabLin × List DivHint)
  | .add, _, _, x, y => noH (addW x y)
  | .sub, _, _, x, y => noH do
    let r ← subW x y
    return r.1
  | .lt, _, _, x, y => noH do
    let r ← subW x y
    return flagLins r.2
  | .gt, _, _, x, y => noH do
    let r ← subW y x
    return flagLins r.2
  | .eq, _, _, x, y => noH do
    let f ← isZeroW (List.zipWith SlabLin.xor x y)
    return flagLins f
  | .and, _, _, x, y => noH (andW x y)
  | .xor, _, _, x, y => noH (pure (List.zipWith SlabLin.xor x y))
  | .or, _, _, x, y => noH do
    let u ← andW x y
    return List.zipWith SlabLin.xor (List.zipWith SlabLin.xor x y) u
  | .mul, a, b, x, y => match b.pow2?, a.pow2? with
    | some k, _ => noH (shlK k x)
    | none, some k => noH (shlK k y)
    | none, none => noH (mulL x y)
  | .div, _, b, x, y => match b.pow2? with
    | some k => noH (shrK k x)
    | none => do
      let r ← divModL x y
      return (r.1, [⟨x, y, r.1, r.2⟩])
  | .mod, _, b, x, y => match b.pow2? with
    | some k => noH (modPow2W k x)
    | none => do
      let r ← divModL x y
      return (r.2, [⟨x, y, r.1, r.2⟩])
  | .sdiv, _, _, x, y => do
    let r ← sdivL x y
    return (r.1, [r.2])
  | .smod, _, _, x, y => do
    let r ← smodL x y
    return (r.1, [r.2])
  | .exp, a, b, x, y => match b with
    | .lit n => noH (expK x (Nat.toU256 n).toNat)
    | _ => match a.litOf?.bind pow2Of? with
      | some k => noH (expPow2L k y)
      | none => noH do failW; pure (litLins 0)
  | .shl, a, _, x, y => noH (match a.litOf? with
    | some n => shlK n y
    | none => shlL x y)
  | .shr, a, _, x, y => noH (match a.litOf? with
    | some n => shrK n y
    | none => shrL x y)
  | .sar, a, _, x, y => noH (match a.litOf? with
    | some n => sarK n y
    | none => sarL x y)
  | .byte, a, _, x, y => noH (match a.litOf? with
    | some n => byteK n y
    | none => byteL x y)
  | .signextend, a, _, x, y => noH (match a.litOf? with
    | some n => signextendK n y
    | none => signextendL x y)
  | .slt, _, _, x, y => noH (sltL x y)
  | .sgt, _, _, x, y => noH (sgtL x y)

/-- A three-operand operation on its operands' limbs (`c` the modulus), with its division hint.
`MULMOD` by a power of two `2^k` is the low `k` bits of the product. -/
def op3L : Op3 → Expr → List SlabLin → List SlabLin → List SlabLin →
    SlabM (List SlabLin × List DivHint)
  | .addmod, _, x, y, z => do
    let r ← addmodL x y z
    return (r.1, [r.2])
  | .mulmod, c, x, y, z => match c.pow2? with
    | some k => noH do
      let p ← mulL x y
      modPow2W k p
    | none =>
      if c.constOf? 3 = some (2 ^ 256 - 1) then noH (mulmodMaxL x y) else do
        let r ← mulmodL x y z
        return (r.1, [r.2])

/-- A storage read at key limbs `key` through one write of `v` at `k`, over the read `old`
beneath it. -/
def readThroughW (key k v old : List SlabLin) : SlabM (List SlabLin) := do
  let f ← isZeroW (List.zipWith SlabLin.xor key k)
  selectW f v old

/-! ## Call data and return data in a byte string -/

/-- The `l` bytes from byte `c` of a byte string whose 32-byte words from any byte are the atoms
`get`, placed from byte `o`: 32 bytes at a time, each from the atom of the word it starts. An atom
`get` does not hold is not lowered (`failW`). -/
def chunksW (get : Nat → Option (List SlabLin)) (o c l : Nat) : SlabM (List (Nat × Nat)) :=
  if l = 0 then pure [] else
  match get c with
  | none => do failW; pure []
  | some ls => do
    let p ← placePieceW o ls 0 (min l 32)
    let rest ← chunksW get (o + 32) (c + 32) (l - 32)
    return p ++ rest
termination_by l
decreasing_by omega

theorem chunksW_noPub (get : Nat → Option (List SlabLin)) (o c l : Nat) :
    NoPub (chunksW get o c l) := by
  rw [chunksW.eq_def]
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind (placePieceW_noPub _ _ _ _) fun _ =>
        NoPub.bind (chunksW_noPub get _ _ _) fun _ => NoPub.pure _
termination_by l
decreasing_by omega

/-- **Call data or return data bytes, placed.** When every atom `get` holds is the word of the
bytes `B` from its byte, the placed words add exactly `B`'s `l` bytes from `c` (zero past `B`'s
end) at byte `o`. -/
theorem chunksW_sound (w : Nat → BitVec 64) (get : Nat → Option (List SlabLin)) (B : Bytes)
    (hget : ∀ c ls, get c = some ls → Holds w ls (Bytes.toU256 (Jaune.List.sliceD B c 32 0)))
    (o c l : Nat) :
    SlabSound w (chunksW get o c l)
      (fun r => ∀ p, TrieKeccak.placed w r p = atB o (Jaune.List.sliceD B c l 0) p) := by
  rw [chunksW.eq_def]
  split
  · next h0 =>
    subst h0
    exact SlabSound.pure w _ fun p => by rw [placed_nil, sliceD_eq_map]; simp [atB_nil]
  · next h0 =>
    split
    · exact (failW_sound w).step fun _ h => h.elim
    · next ls hls =>
      apply (placePieceW_sound w o (hget c ls hls) 0 (min l 32) (by omega)).step; intro pw hpw
      apply (chunksW_sound w get B hget (o + 32) (c + 32) (l - 32)).step; intro rs hrs
      apply SlabSound.pure
      intro p
      rw [placed_append, hpw p, hrs p, toBytes_toU256 _ (length_sliceD B c 32),
        sliceD_head B c _ (by omega)]
      by_cases hl : l ≤ 32
      · rw [Nat.min_eq_left hl, show l - 32 = 0 by omega, sliceD_eq_map B (c + 32) 0, List.range_zero,
          List.map_nil, atB_nil, UInt8.xor_zero]
      · have e : Jaune.List.sliceD B c l 0 =
            Jaune.List.sliceD B c 32 0 ++ Jaune.List.sliceD B (c + 32) (l - 32) 0 := by
          rw [sliceD_add]; congr 1; omega
        rw [Nat.min_eq_right (by omega), e, atB_append, length_sliceD]
termination_by l
decreasing_by omega

/-! ## The memo -/

/-- What the lowering has computed: the limbs of expressions (the atoms first, then every node
lowered, newest first), and the division hints of the advice words it allocated. -/
structure Memo where
  ins : Inputs
  hints : List DivHint := []

/-- The memo with `e`'s limbs and the hints of its lowering. -/
def Memo.add (m : Memo) (e : Expr) (ls : List SlabLin) (hs : List DivHint) : Memo :=
  { ins := (e, ls) :: m.ins, hints := hs ++ m.hints }

def Memo.keys (m : Memo) : List Expr := m.ins.map Prod.fst

/-! ## Call data at a computed offset -/

/-- The memo with the call data word at base `b` (whose limbs are `bl`) and offset `c`: unchanged
where it holds that word (an atom, or a word read before), else with the word read against its
record, the base's limbs checked equal to the record's published base. -/
def argW (L : Loads) (b : Expr) (bl : List SlabLin) (m : Memo) (c : Nat) : SlabM Memo :=
  match m.ins.find (.arg b c) with
  | some _ => pure m
  | none => match L.findCd b c with
    | some (kc, vc) => do
      assertLins bl kc
      pure (m.add (.arg b c) vc [])
    | none => pure m

/-- `argW` at the `n` offsets `c`, `c + 32`, .... -/
def argsW (L : Loads) (b : Expr) (bl : List SlabLin) : Memo → Nat → Nat → SlabM Memo
  | m, _, 0 => pure m
  | m, c, n + 1 => do
    let m' ← argW L b bl m c
    argsW L b bl m' (c + 32) n

/-! ## The lowering -/

mutual
def compileE (L : Loads) (m : Memo) (e : Expr) : SlabM (List SlabLin × Memo) :=
  match m.ins.find e with
  | some ls => pure (ls, m)
  | none => match e with
    | .lit n => pure (litLins n, m)
    | .op1 o a => do
      let ra ← compileE L m a
      let r ← op1L o ra.1
      return (r, ra.2.add (.op1 o a) r [])
    | .op2 o a b => do
      let ra ← compileE L m a
      let rb ← compileE L ra.2 b
      let r ← op2L o a b ra.1 rb.1
      return (r.1, rb.2.add (.op2 o a b) r.1 r.2)
    | .op3 o a b c => do
      let ra ← compileE L m a
      let rb ← compileE L ra.2 b
      let rc ← compileE L rb.2 c
      let r ← op3L o c ra.1 rb.1 rc.1
      return (r.1, rc.2.add (.op3 o a b c) r.1 r.2)
    | .load .init k => match L.find k with
      | some (kc, vc) => do
        let rk ← compileE L m k
        assertLins rk.1 kc
        return (vc, rk.2.add (.load .init k) vc [])
      | none => do failW; pure (litLins 0, m)
    | .load (.write h k v) x => do
      let rx ← compileE L m x
      let rk ← compileE L rx.2 k
      let rv ← compileE L rk.2 v
      let ro ← compileE L rv.2 (.load h x)
      let r ← readThroughW rx.1 rk.1 rv.1 ro.1
      return (r, ro.2.add (.load (.write h k v) x) r [])
    | .keccak d => do
      let rd ← compileData L m 0 d
      let dg ← TrieKeccak.keccakLayW d.size ⟨d.cbytes, rd.1⟩
      let r ← digestW dg
      return (r, rd.2.add (.keccak d) r [])
    | .word d =>
      if d.size ≤ 32 then do
        let r ← compileWord L m d
        return (r.1, r.2.add (.word d) r.1 [])
      else do failW; pure (litLins 0, m)
    | .arg b o => do
      let rb ← compileE L m b
      let m' ← argW L b rb.1 rb.2 o
      match m'.ins.find (.arg b o) with
      | some ls => pure (ls, m')
      | none => do failW; pure (litLins 0, m)
    | _ => do failW; pure (litLins 0, m)
termination_by sizeOf e
/-- The message words of a byte string from byte `o`, placed at their byte offsets (the layout's
`pl`): each word or piece of a word as its big-endian bytes, call data and return data from the
atom words that hold them; literal bytes and zeros are the layout's constants (`Data.cbytes`). -/
def compileData (L : Loads) (m : Memo) (o : Nat) (d : Data) : SlabM (List (Nat × Nat) × Memo) :=
  match d with
  | .nil => pure ([], m)
  | .cons x xs => do
    let r ← compileE L m x
    let p ← placeWordW o r.1
    let rs ← compileData L r.2 (o + 32) xs
    return (p ++ rs.1, rs.2)
  | .part x s l xs => do
    let r ← compileE L m x
    let p ← placePieceW o r.1 s (min l 32)
    let rs ← compileData L r.2 (o + l) xs
    return (p ++ rs.1, rs.2)
  | .cd b c l xs => do
    let rb ← compileE L m b
    let m' ← argsW L b rb.1 rb.2 c ((l + 31) / 32)
    let p ← chunksW (fun c' => m'.ins.find (.arg b c')) o c l
    let rs ← compileData L m' (o + l) xs
    return (p ++ rs.1, rs.2)
  | .rd j c l xs => do
    let p ← chunksW (fun c' => m.ins.find (.word (.rd j c' 32 .nil))) o c l
    let rs ← compileData L m (o + l) xs
    return (p ++ rs.1, rs.2)
  | .lit bs xs => compileData L m (o + bs.length) xs
  | .zeros l xs => compileData L m (o + l) xs
  | .mem _ _ _ _ _ => do failW; pure ([], m)
termination_by sizeOf d
/-- The limbs of the number the bytes of `d` spell, for `d` of at most 32 bytes: each piece
shifted into place (`pieceW`, wiring) and added. Call data bytes and return data bytes are read
from the atom words that hold them (`.arg o`, `.word (.rd j o 32 .nil)`). -/
def compileWord (L : Loads) (m : Memo) (d : Data) : SlabM (List SlabLin × Memo) :=
  match d with
  | .nil => pure (litLins 0, m)
  | .cons x xs => do
    let rx ← compileE L m x
    let v ← pieceW rx.1 0 32 xs.size
    let rs ← compileWord L rx.2 xs
    let r ← addW v rs.1
    return (r, rs.2)
  | .part x s l xs => do
    let rx ← compileE L m x
    let v ← pieceW rx.1 s l xs.size
    let rs ← compileWord L rx.2 xs
    let r ← addW v rs.1
    return (r, rs.2)
  | .lit bs xs => do
    let rs ← compileWord L m xs
    let r ← addW (litLins (Bytes.toNat bs * 256 ^ xs.size)) rs.1
    return (r, rs.2)
  | .zeros _ xs => compileWord L m xs
  | .cd b o l xs => do
    let rb ← compileE L m b
    let m' ← argW L b rb.1 rb.2 o
    match m'.ins.find (.arg b o) with
    | some ls => do
      let v ← pieceW ls 0 l xs.size
      let rs ← compileWord L m' xs
      let r ← addW v rs.1
      return (r, rs.2)
    | none => do failW; pure (litLins 0, m)
  | .rd j o l xs => match m.ins.find (.word (.rd j o 32 .nil)) with
    | some ls => do
      let v ← pieceW ls 0 l xs.size
      let rs ← compileWord L m xs
      let r ← addW v rs.1
      return (r, rs.2)
    | none => do failW; pure (litLins 0, m)
  | .mem _ _ _ _ _ => do failW; pure (litLins 0, m)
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

/-- Every expression entry of the memo holds. -/
def MemoHold (w : Nat → BitVec 64) (env : Env) (m : Memo) : Prop := InputsHold w env m.ins

theorem MemoHold.add {w : Nat → BitVec 64} {env : Env} {m : Memo} {e : Expr} {ls : List SlabLin}
    (hs : List DivHint) (hm : MemoHold w env m) (he : Holds w ls (e.eval env)) :
    MemoHold w env (m.add e ls hs) :=
  InputsHold.cons hm he

theorem Memo.keys_add (m : Memo) (e : Expr) (ls : List SlabLin) (hs : List DivHint) :
    m.keys ⊆ (m.add e ls hs).keys :=
  List.subset_cons_of_subset _ (List.Subset.refl _)

/-- What `compileE m e` returns, `r`: limbs holding `e`'s value, and a memo whose entries hold
and whose keys include `m`'s. -/
structure Compiled (w : Nat → BitVec 64) (env : Env) (m : Memo) (e : Expr)
    (r : List SlabLin × Memo) : Prop where
  holds : Holds w r.1 (e.eval env)
  memo : MemoHold w env r.2
  keys : m.keys ⊆ r.2.keys

theorem Compiled.node {w : Nat → BitVec 64} {env : Env} {m m' : Memo} {e : Expr}
    {r : List SlabLin} (hs : List DivHint) (hm : MemoHold w env m') (hk : m.keys ⊆ m'.keys)
    (hr : Holds w r (e.eval env)) : Compiled w env m e (r, m'.add e r hs) :=
  ⟨hr, hm.add hs hr, hk.trans (Memo.keys_add m' e r hs)⟩

/-- **A call data word read against its record.** When the base's limbs hold its value, the
memo's entries still hold: the record's word is the call data word at the base's value plus the
offset, because the published base is checked equal to the base. -/
theorem argW_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (b : Expr) {bl : List SlabLin} (hb : Holds w bl (b.eval env)) (m : Memo) (hm : MemoHold w env m)
    (c : Nat) : SlabSound w (argW L b bl m c) (fun m' => MemoHold w env m' ∧ m.keys ⊆ m'.keys) := by
  unfold argW
  split
  · exact SlabSound.pure w _ ⟨hm, List.Subset.refl _⟩
  · split
    · next kc vc hf =>
      obtain ⟨hkl, hvl, hcd⟩ := hL.cd b c kc vc (Loads.findCd_mem hf)
      apply (assertLins_sound w bl kc (by rw [hb.1, hkl])).step; intro _ heq
      refine SlabSound.pure w _ ⟨hm.add [] ⟨hvl, ?_⟩, Memo.keys_add m _ vc []⟩
      show linsVal w vc = (Bytes.toU256 (env.ctx.calldata.sliceD ((b.eval env).toNat + c) 32 0)).toNat
      rw [← hcd, ← heq, hb.2]
    · exact SlabSound.pure w _ ⟨hm, List.Subset.refl _⟩

theorem argsW_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (b : Expr) {bl : List SlabLin} (hb : Holds w bl (b.eval env)) :
    ∀ (m : Memo), MemoHold w env m → ∀ c n,
      SlabSound w (argsW L b bl m c n) (fun m' => MemoHold w env m' ∧ m.keys ⊆ m'.keys)
  | _, hm, _, 0 => SlabSound.pure w _ ⟨hm, List.Subset.refl _⟩
  | m, hm, c, n + 1 => by
    unfold argsW
    apply (argW_sound w env L hL b hb m hm c).step; intro m1 ⟨hm1, hk1⟩
    exact (argsW_sound w env L hL b hb m1 hm1 (c + 32) n).weaken fun _ ⟨h, hk⟩ => ⟨h, hk1.trans hk⟩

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
    SlabSound w (op2L o a b x y) (fun r => Holds w r.1 ((Expr.op2 o a b).eval env)) := by
  cases o with
  | add =>
    rw [op2L]; apply noH_holds
    refine (addW_sound w x y (by rw [hx.1, hy.1])).weaken fun r ⟨hl, hv⟩ => ?_
    refine ⟨by rw [hl, hx.1], ?_⟩
    show _ = (a.eval env + b.eval env).toNat
    rw [hv, hx.1, hx.2, hy.2, U256.toNat_add]; rfl
  | sub =>
    rw [op2L]; apply noH_holds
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
    rw [op2L]; apply noH_holds
    apply (subW_sound w x y (by rw [hx.1, hy.1])).step; intro r ⟨_, _, _, hf⟩
    apply SlabSound.pure
    show Holds w (flagLins r.2) (U256.ltCheck (a.eval env) (b.eval env))
    unfold U256.ltCheck
    have := holds_flag (b := decide (a.eval env < b.eval env)) (w := w) (f := r.2) (by
      rw [hf, hx.2, hy.2]; simp [U256.lt_iff_toNat_lt_toNat])
    simpa using this
  | gt =>
    rw [op2L]; apply noH_holds
    apply (subW_sound w y x (by rw [hx.1, hy.1])).step; intro r ⟨_, _, _, hf⟩
    apply SlabSound.pure
    show Holds w (flagLins r.2) (U256.gtCheck (a.eval env) (b.eval env))
    unfold U256.gtCheck
    have := holds_flag (b := decide (b.eval env < a.eval env)) (w := w) (f := r.2) (by
      rw [hf, hx.2, hy.2]; simp [U256.lt_iff_toNat_lt_toNat])
    simpa [GT.gt] using this
  | eq =>
    rw [op2L]; apply noH_holds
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
    rw [op2L]; apply noH_holds
    refine (andW_sound w x y).weaken fun r hr => ?_
    apply Holds.of_limbs
    show _ = u256Limbs (U256.and (a.eval env) (b.eval env))
    rw [hr, hx.limbs, hy.limbs, u256Limbs_and]
  | xor =>
    rw [op2L]; apply noH_holds
    apply SlabSound.pure
    apply Holds.of_limbs
    show _ = u256Limbs (U256.xor (a.eval env) (b.eval env))
    rw [map_zipWith_xor, hx.limbs, hy.limbs, u256Limbs_xor]
  | or =>
    rw [op2L]; apply noH_holds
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
  | mul =>
    rw [op2L]
    cases hb : b.pow2? with
    | some k =>
      obtain ⟨hbv, hk⟩ := Expr.pow2?_eval hb env
      apply noH_holds
      refine (shlK_sound w k _ x hx).weaken fun r hr => ⟨hr.1, ?_⟩
      show _ = (a.eval env * b.eval env).toNat
      rw [hr.2, hbv, U256.toNat_mul_mod, toNat_pow2 hk, U256.toNat_shiftLeft, Nat.shiftLeft_eq,
        toNat_lit_small (by omega : k < 2 ^ 256)]
    | none =>
      cases ha : a.pow2? with
      | some k =>
        obtain ⟨hav, hk⟩ := Expr.pow2?_eval ha env
        apply noH_holds
        refine (shlK_sound w k _ y hy).weaken fun r hr => ⟨hr.1, ?_⟩
        show _ = (a.eval env * b.eval env).toNat
        rw [hr.2, hav, U256.toNat_mul_mod, toNat_pow2 hk, U256.toNat_shiftLeft, Nat.shiftLeft_eq,
          toNat_lit_small (by omega : k < 2 ^ 256), Nat.mul_comm (2 ^ k)]
      | none => exact noH_holds (mulL_sound w hx hy)
  | div =>
    rw [op2L]
    cases hb : b.pow2? with
    | some k =>
      obtain ⟨hbv, hk⟩ := Expr.pow2?_eval hb env
      apply noH_holds
      refine (shrK_sound w k _ x hx).weaken fun r hr => ⟨hr.1, ?_⟩
      show _ = (a.eval env / b.eval env).toNat
      rw [hr.2, hbv, toNat_div_all, toNat_pow2 hk, U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        toNat_lit_small (by omega : k < 2 ^ 256)]
    | none =>
      apply (divModL_sound w hx hy).step; intro r hr
      exact SlabSound.pure w _ hr.1
  | mod =>
    rw [op2L]
    cases hb : b.pow2? with
    | some k =>
      obtain ⟨hbv, hk⟩ := Expr.pow2?_eval hb env
      apply noH_holds
      refine (modPow2W_sound w hk hx).weaken fun r hr => ⟨hr.1, ?_⟩
      show _ = (a.eval env % b.eval env).toNat
      have hlt : (a.eval env).toNat % 2 ^ k < 2 ^ 256 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hr.2, hbv, toNat_mod_all, toNat_pow2 hk, if_neg (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)),
        toNat_lit_small hlt]
    | none =>
      apply (divModL_sound w hx hy).step; intro r hr
      exact SlabSound.pure w _ hr.2
  | sdiv =>
    rw [op2L]
    exact (sdivL_sound w hx hy).step fun r hr => SlabSound.pure w _ hr
  | smod =>
    rw [op2L]
    exact (smodL_sound w hx hy).step fun r hr => SlabSound.pure w _ hr
  | exp =>
    have hexp : ∀ (b' : Expr), (∀ n, b' ≠ .lit n) → Holds w y (b'.eval env) →
        SlabSound w (match a.litOf?.bind pow2Of? with
          | some k => noH (expPow2L k y)
          | none => noH do failW; pure (litLins 0))
          (fun r => Holds w r.1 ((Expr.op2 .exp a b').eval env)) := by
      intro b' _ hy'
      cases hk : a.litOf?.bind pow2Of? with
      | some k =>
        obtain ⟨n, hn, hp⟩ := Option.bind_eq_some_iff.mp hk
        obtain ⟨rfl, hk1, hk2⟩ := pow2Of?_some hp
        rw [Expr.litOf?_some hn]
        exact noH_holds (expPow2L_sound w hk1 hk2 hy')
      | none => exact noH_holds ((failW_sound w).step fun _ h => h.elim)
    cases b with
    | lit n =>
      rw [op2L]; apply noH_holds
      refine (expK_sound w hx _).weaken fun r hr => ?_
      show Holds w r (U256.exp (a.eval env) (Nat.toU256 n))
      rw [← expK_exp]; exact hr
    | _ => simp only [op2L]; exact hexp _ (fun _ h => by cases h) hy
  | shl =>
    rw [op2L]; apply noH_holds
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact shlK_sound w _ _ _ hy
    | none => exact shlL_sound w _ _ _ _ hx hy
  | shr =>
    rw [op2L]; apply noH_holds
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact shrK_sound w _ _ _ hy
    | none => exact shrL_sound w _ _ _ _ hx hy
  | sar =>
    rw [op2L]; apply noH_holds
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact sarK_sound w _ _ _ hy
    | none => exact sarL_sound w _ _ _ _ hx hy
  | byte =>
    rw [op2L]; apply noH_holds
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact byteK_sound w _ _ _ hy
    | none => exact byteL_sound w _ _ _ _ hx hy
  | signextend =>
    rw [op2L]; apply noH_holds
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact signextendK_sound w _ _ _ hy
    | none => exact signextendL_sound w _ _ _ _ hx hy
  | slt => exact noH_holds (sltL_sound w _ _ _ _ hx hy)
  | sgt => exact noH_holds (sgtL_sound w _ _ _ _ hx hy)

theorem op3L_sound (w : Nat → BitVec 64) (env : Env) (o : Op3) (a b c : Expr)
    {x y z : List SlabLin} (hx : Holds w x (a.eval env)) (hy : Holds w y (b.eval env))
    (hz : Holds w z (c.eval env)) :
    SlabSound w (op3L o c x y z) (fun r => Holds w r.1 ((Expr.op3 o a b c).eval env)) := by
  cases o with
  | addmod => exact (addmodL_sound w hx hy hz).step fun r hr => SlabSound.pure w _ hr
  | mulmod =>
    rw [op3L]
    cases hc : c.pow2? with
    | some k =>
      obtain ⟨hcv, hk⟩ := Expr.pow2?_eval hc env
      apply noH_holds
      apply (mulL_sound w hx hy).step; intro p hp
      refine (modPow2W_sound w hk hp).weaken fun r hr => ⟨hr.1, ?_⟩
      show _ = (U256.mulmod (a.eval env) (b.eval env) (c.eval env)).toNat
      have hlt : (a.eval env * b.eval env).toNat % 2 ^ k < 2 ^ 256 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hr.2, toNat_lit_small hlt, hcv, toNat_mulmod_all, toNat_pow2 hk,
        if_neg (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)), U256.toNat_mul_mod,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k ≤ 256))]
    | none =>
      dsimp only
      split
      · next hmax =>
        have hcv := Expr.constOf?_eval env 3 c _ hmax
        apply noH_holds
        show SlabSound w (mulmodMaxL x y) fun r => Holds w r (U256.mulmod (a.eval env) (b.eval env) (c.eval env))
        rw [hcv]
        exact mulmodMaxL_sound w hx hy
      · exact (mulmodL_sound w hx hy hz).step fun r hr => SlabSound.pure w _ hr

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


theorem compileE_cases (w : Nat → BitVec 64) (env : Env) (L : Loads) (m : Memo)
    (hm : MemoHold w env m) (e : Expr)
    (hnode : m.ins.find e = none → SlabSound w (compileE L m e) (Compiled w env m e)) :
    SlabSound w (compileE L m e) (Compiled w env m e) := by
  cases hf : m.ins.find e with
  | some ls =>
    rw [compileE.eq_def, hf]
    exact SlabSound.pure w _ ⟨hm e ls (Inputs.find_mem hf), hm, List.Subset.refl _⟩
  | none => exact hnode hf

/-- What `compileData m o d` returns: placed words that, with `d`'s constant bytes, spell `d`'s
bytes from byte `o`, and a memo whose entries hold and whose keys include `m`'s. -/
def DataCompiled (w : Nat → BitVec 64) (env : Env) (m : Memo) (o : Nat) (d : Data)
    (r : List (Nat × Nat) × Memo) : Prop :=
  (∀ p, TrieKeccak.placed w r.1 p ^^^ atB o d.cbytes p = atB o (d.bytes env) p) ∧
    MemoHold w env r.2 ∧ m.keys ⊆ r.2.keys

/-- What `compileWord m d` returns: limbs of the number `d`'s bytes spell, and a memo whose
entries hold and whose keys include `m`'s. -/
def WordCompiled (w : Nat → BitVec 64) (env : Env) (m : Memo) (d : Data)
    (r : List SlabLin × Memo) : Prop :=
  Holds w r.1 (Nat.toU256 (Bytes.toNat (d.bytes env))) ∧ MemoHold w env r.2 ∧ m.keys ⊆ r.2.keys

/-- The first `l` bytes of a 32-byte word read from bytes are the first `l` of those bytes. -/
theorem toNat_sliceD_word (cd : Bytes) (o l : Nat) (hl : l ≤ 32) :
    Bytes.toNat (Jaune.List.sliceD (Bytes.toU256 (Jaune.List.sliceD cd o 32 0)).toBytes 0 l 0) =
      Bytes.toNat (Jaune.List.sliceD cd o l 0) := by
  rw [toBytes_toU256 _ (length_sliceD cd o 32), sliceD_head cd o l hl]

theorem word_add {w : Nat → BitVec 64} {v r : List SlabLin} {P R : Nat} {m : Nat}
    (hv : Holds w v (Nat.toU256 (P * 256 ^ m))) (hr : Holds w r (Nat.toU256 R))
    (hR : R < 256 ^ m) (hlt : P * 256 ^ m + R < 2 ^ 256) :
    SlabSound w (addW v r) (fun s => Holds w s (Nat.toU256 (P * 256 ^ m + R))) := by
  refine (addW_sound w v r (by rw [hv.1, hr.1])).weaken fun s ⟨hl, hs⟩ => ⟨by rw [hl, hv.1], ?_⟩
  have hP : P * 256 ^ m < 2 ^ 256 := by omega
  have hR' : R < 2 ^ 256 := by omega
  rw [hs, hv.1, hv.2, hr.2, toNat_lit_small hP, toNat_lit_small hR', toNat_lit_small hlt,
    Nat.mod_eq_of_lt (by simpa using hlt)]

theorem bytes_lt (env : Env) (d : Data) (hd : d.size ≤ 32) : Bytes.toNat (d.bytes env) < 2 ^ 256 := by
  have := Bytes.toNat_lt_of_length_le (show (d.bytes env).length ≤ 32 by rw [Data.length_bytes]; exact hd)
  exact Nat.lt_of_lt_of_le this (by decide)

mutual
/-- **The lowering of an expression.** From a memo and entry reads whose entries hold in `env`:
the returned limbs hold the expression's value, every entry of the returned memo holds, and its
keys include the memo's. -/
theorem compileE_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (e : Expr) :
    SlabSound w (compileE L m e) (Compiled w env m e) := by
  refine compileE_cases w env L m hm e (fun hf => ?_)
  match e with
  | .lit n =>
    rw [compileE.eq_def, hf]
    exact SlabSound.pure w _ ⟨⟨rfl, linsVal_litLins w n⟩, hm, List.Subset.refl _⟩
  | .op1 o a =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL m hm a).step; intro ra ha
    apply (op1L_sound w env o a ha.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node [] ha.memo ha.keys hr)
  | .op2 o a b =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL m hm a).step; intro ra ha
    apply (compileE_sound w env L hL ra.2 ha.memo b).step; intro rb hb
    apply (op2L_sound w env o a b ha.holds hb.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node r.2 hb.memo (ha.keys.trans hb.keys) hr)
  | .op3 o a b c =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL m hm a).step; intro ra ha
    apply (compileE_sound w env L hL ra.2 ha.memo b).step; intro rb hb
    apply (compileE_sound w env L hL rb.2 hb.memo c).step; intro rc hc
    apply (op3L_sound w env o a b c ha.holds hb.holds hc.holds).step; intro r hr
    exact SlabSound.pure w _
      (Compiled.node r.2 hc.memo ((ha.keys.trans hb.keys).trans hc.keys) hr)
  | .load .init k =>
    rw [compileE.eq_def, hf]
    dsimp only
    rcases hk : L.find k with _ | ⟨kc, vc⟩
    · exact (failW_sound w).step fun _ h => h.elim
    · obtain ⟨hkl, hvl, hst⟩ := hL.st k kc vc (Loads.find_mem hk)
      apply (compileE_sound w env L hL m hm k).step; intro rk hrk
      apply (assertLins_sound w rk.1 kc (by rw [hrk.holds.1, hkl])).step; intro _ heq
      apply SlabSound.pure
      refine Compiled.node [] hrk.memo hrk.keys ⟨hvl, ?_⟩
      show linsVal w vc = (env.store (k.eval env)).toNat
      rw [← hst, ← heq, hrk.holds.2, toU256_toNat]
  | .load (.write h k v) x =>
    rw [compileE.eq_def, hf]
    apply (compileE_sound w env L hL m hm x).step; intro rx hrx
    apply (compileE_sound w env L hL rx.2 hrx.memo k).step; intro rk hrk
    have k2 := hrx.keys.trans hrk.keys
    apply (compileE_sound w env L hL rk.2 hrk.memo v).step; intro rv hrv
    have k3 := k2.trans hrv.keys
    apply (compileE_sound w env L hL rv.2 hrv.memo (.load h x)).step; intro ro hro
    apply (readThroughW_sound w hrx.holds hrk.holds hrv.holds hro.holds).step; intro r hr
    exact SlabSound.pure w _ (Compiled.node [] hro.memo (k3.trans hro.keys) hr)
  | .keccak d =>
    rw [compileE.eq_def, hf]
    apply (compileData_sound w env L hL m hm 0 d).step; intro rd ⟨hb, hmd, hk⟩
    apply (TrieKeccak.keccakLayW_sound w d.size ⟨d.cbytes, rd.1⟩).step; intro dg hdg
    have hdg' := hdg (d.bytes env) (Data.length_bytes env d) fun p => by
      show byteAt d.cbytes p ^^^ TrieKeccak.placed w rd.1 p = _
      rw [TrieKeccak.byteAt_eq_getD, ← atB_zero, ← atB_zero, ← hb p, UInt8.xor_comm]
    apply (digestW_sound w dg (d.bytes env) hdg').step; intro r hr
    exact SlabSound.pure w _ (Compiled.node [] hmd hk hr)
  | .word d =>
    rw [compileE.eq_def, hf]
    dsimp only
    split
    · next hd =>
      apply (compileWord_sound w env L hL m hm d hd).step; intro r ⟨hr, hmr, hk⟩
      apply SlabSound.pure
      refine Compiled.node [] hmr hk ?_
      show Holds w r.1 (Bytes.toU256 (d.bytes env))
      rw [Bytes.toU256_eq _ (by rw [Data.length_bytes]; exact hd)]
      exact hr
    · exact (failW_sound w).step fun _ h => h.elim
  | .arg b o =>
    rw [compileE.eq_def, hf]
    dsimp only
    apply (compileE_sound w env L hL m hm b).step; intro rb hrb
    apply (argW_sound w env L hL b hrb.holds rb.2 hrb.memo o).step; intro m' ⟨hm', hk'⟩
    split
    · next ls hls =>
      exact SlabSound.pure w _ ⟨hm' _ ls (Inputs.find_mem hls), hm', hrb.keys.trans hk'⟩
    · exact (failW_sound w).step fun _ h => h.elim
  | .env _ | .obs _ | .rdsize _ =>
    rw [compileE.eq_def, hf]
    exact (failW_sound w).step fun _ h => h.elim
termination_by sizeOf e
/-- The lowering of a byte string from byte `o`. -/
theorem compileData_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (o : Nat) (d : Data) :
    SlabSound w (compileData L m o d) (DataCompiled w env m o d) := by
  match d with
  | .nil =>
    rw [compileData.eq_def]
    exact SlabSound.pure w _ ⟨fun p => by
      show TrieKeccak.placed w [] p ^^^ atB o [] p = atB o [] p
      rw [placed_nil, atB_nil, UInt8.xor_zero], hm, List.Subset.refl _⟩
  | .cons x xs =>
    rw [compileData.eq_def]
    apply (compileE_sound w env L hL m hm x).step; intro r hr
    apply (placeWordW_sound w o hr.holds).step; intro pw hpw
    apply (compileData_sound w env L hL r.2 hr.memo (o + 32) xs).step; intro rs ⟨hrs, hmemo, hkeys⟩
    apply SlabSound.pure
    refine ⟨fun p => ?_, hmemo, hr.keys.trans hkeys⟩
    show TrieKeccak.placed w (pw ++ rs.1) p ^^^ atB o (List.replicate 32 0 ++ xs.cbytes) p =
      atB o ((x.eval env).toBytes ++ xs.bytes env) p
    rw [placed_append, hpw p, atB_append, atB_append, atB_replicate, List.length_replicate,
      U256.length_toBytes, UInt8.zero_xor, UInt8.xor_assoc, hrs p]
  | .part x s l xs =>
    rw [compileData.eq_def]
    apply (compileE_sound w env L hL m hm x).step; intro r hr
    apply (placePieceW_sound w o hr.holds s (min l 32) (by omega)).step; intro pw hpw
    apply (compileData_sound w env L hL r.2 hr.memo (o + l) xs).step; intro rs ⟨hrs, hmemo, hkeys⟩
    apply SlabSound.pure
    refine ⟨fun p => ?_, hmemo, hr.keys.trans hkeys⟩
    show TrieKeccak.placed w (pw ++ rs.1) p ^^^ atB o (List.replicate l 0 ++ xs.cbytes) p =
      atB o (Jaune.List.sliceD (x.eval env).toBytes s l 0 ++ xs.bytes env) p
    have hpiece : atB o (Jaune.List.sliceD (x.eval env).toBytes s (min l 32) 0) p =
        atB o (Jaune.List.sliceD (x.eval env).toBytes s l 0) p := by
      by_cases hl : l ≤ 32
      · rw [Nat.min_eq_left hl]
      · have e : Jaune.List.sliceD (x.eval env).toBytes s l 0 =
            Jaune.List.sliceD (x.eval env).toBytes s 32 0 ++ List.replicate (l - 32) 0 := by
          rw [← sliceD_past (x.eval env).toBytes (s + 32) (l - 32) (by rw [U256.length_toBytes]; omega),
            sliceD_add]
          congr 1; omega
        rw [Nat.min_eq_right (by omega), e, atB_append, atB_replicate, UInt8.xor_zero]
    rw [placed_append, hpw p, hpiece, atB_append, atB_append, atB_replicate, List.length_replicate,
      length_sliceD, UInt8.zero_xor, UInt8.xor_assoc, hrs p]
  | .cd b c l xs =>
    rw [compileData.eq_def]
    apply (compileE_sound w env L hL m hm b).step; intro rb hrb
    apply (argsW_sound w env L hL b hrb.holds rb.2 hrb.memo c ((l + 31) / 32)).step
    intro m' ⟨hm', hk'⟩
    have hget : ∀ c' ls, m'.ins.find (.arg b c') = some ls →
        Holds w ls (Bytes.toU256 (Jaune.List.sliceD (env.ctx.calldata.drop (b.eval env).toNat) c' 32 0)) :=
      fun c' ls h => by
        have ha : Holds w ls ((Expr.arg b c').eval env) := hm' _ ls (Inputs.find_mem h)
        rwa [show (Expr.arg b c').eval env =
          Bytes.toU256 (Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + c') 32 0) from rfl,
          ← sliceD_drop_base] at ha
    apply (chunksW_sound w _ _ hget o c l).step; intro pw hpw
    apply (compileData_sound w env L hL m' hm' (o + l) xs).step; intro rs ⟨hrs, hmemo, hkeys⟩
    apply SlabSound.pure
    refine ⟨fun p => ?_, hmemo, (hrb.keys.trans hk').trans hkeys⟩
    show TrieKeccak.placed w (pw ++ rs.1) p ^^^ atB o (List.replicate l 0 ++ xs.cbytes) p =
      atB o (Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + c) l 0 ++ xs.bytes env) p
    rw [← sliceD_drop_base, placed_append, hpw p, atB_append, atB_append, atB_replicate, List.length_replicate,
      length_sliceD, UInt8.zero_xor, UInt8.xor_assoc, hrs p]
  | .rd j c l xs =>
    rw [compileData.eq_def]
    have hget : ∀ c' ls, m.ins.find (.word (.rd j c' 32 .nil)) = some ls →
        Holds w ls (Bytes.toU256 (Jaune.List.sliceD (env.rd j) c' 32 0)) := by
      intro c' ls h
      have := hm _ ls (Inputs.find_mem h)
      rwa [show (Expr.word (.rd j c' 32 .nil)).eval env =
          Bytes.toU256 (Jaune.List.sliceD (env.rd j) c' 32 0) by
            show Bytes.toU256 (Jaune.List.sliceD (env.rd j) c' 32 0 ++ []) = _
            rw [List.append_nil]] at this
    apply (chunksW_sound w _ (env.rd j) hget o c l).step; intro pw hpw
    apply (compileData_sound w env L hL m hm (o + l) xs).step; intro rs ⟨hrs, hmemo, hkeys⟩
    apply SlabSound.pure
    refine ⟨fun p => ?_, hmemo, hkeys⟩
    show TrieKeccak.placed w (pw ++ rs.1) p ^^^ atB o (List.replicate l 0 ++ xs.cbytes) p =
      atB o (Jaune.List.sliceD (env.rd j) c l 0 ++ xs.bytes env) p
    rw [placed_append, hpw p, atB_append, atB_append, atB_replicate, List.length_replicate,
      length_sliceD, UInt8.zero_xor, UInt8.xor_assoc, hrs p]
  | .lit bs xs =>
    rw [compileData.eq_def]
    refine (compileData_sound w env L hL m hm (o + bs.length) xs).weaken
      fun rs ⟨hrs, hmemo, hkeys⟩ => ⟨fun p => ?_, hmemo, hkeys⟩
    show TrieKeccak.placed w rs.1 p ^^^ atB o (bs ++ xs.cbytes) p = atB o (bs ++ xs.bytes env) p
    rw [atB_append, atB_append, ← hrs p, ← UInt8.xor_assoc, UInt8.xor_comm (TrieKeccak.placed w rs.1 p),
      UInt8.xor_assoc]
  | .zeros l xs =>
    rw [compileData.eq_def]
    refine (compileData_sound w env L hL m hm (o + l) xs).weaken
      fun rs ⟨hrs, hmemo, hkeys⟩ => ⟨fun p => ?_, hmemo, hkeys⟩
    show TrieKeccak.placed w rs.1 p ^^^ atB o (List.replicate l 0 ++ xs.cbytes) p =
      atB o (List.replicate l 0 ++ xs.bytes env) p
    rw [atB_append, atB_append, atB_replicate, List.length_replicate, UInt8.zero_xor,
      UInt8.zero_xor, hrs p]
  | .mem _ _ _ _ _ =>
    rw [compileData.eq_def]
    exact (failW_sound w).step fun _ h => h.elim
termination_by sizeOf d
/-- The lowering of a word composed of byte pieces. -/
theorem compileWord_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (d : Data) (hd : d.size ≤ 32) :
    SlabSound w (compileWord L m d) (WordCompiled w env m d) := by
  match d with
  | .nil =>
    rw [compileWord.eq_def]
    exact SlabSound.pure w _ ⟨⟨rfl, by rw [linsVal_litLins]; rfl⟩, hm, List.Subset.refl _⟩
  | .cons x xs =>
    have hs : Data.size (.cons x xs) = 32 + xs.size := rfl
    rw [compileWord.eq_def]
    apply (compileE_sound w env L hL m hm x).step; intro rx hrx
    apply (pieceW_sound w hrx.holds 0 32 xs.size (by omega)).step; intro v hv
    apply (compileWord_sound w env L hL rx.2 hrx.memo xs (by omega)).step; intro rs ⟨hrs, hmr, hk⟩
    rw [sliceD_full _ (U256.length_toBytes _)] at hv
    have hR := Bytes.toNat_lt (xs.bytes env)
    rw [Data.length_bytes] at hR
    have hb : Bytes.toNat ((Data.cons x xs).bytes env) =
        Bytes.toNat (x.eval env).toBytes * 256 ^ xs.size + Bytes.toNat (xs.bytes env) := by
      show Bytes.toNat ((x.eval env).toBytes ++ xs.bytes env) = _
      rw [toNat_app, Data.length_bytes]
    apply (word_add hv hrs hR (hb ▸ bytes_lt env _ hd)).step; intro r hr
    exact SlabSound.pure w _ ⟨hb ▸ hr, hmr, hrx.keys.trans hk⟩
  | .part x s l xs =>
    have hs : Data.size (.part x s l xs) = l + xs.size := rfl
    rw [compileWord.eq_def]
    apply (compileE_sound w env L hL m hm x).step; intro rx hrx
    apply (pieceW_sound w hrx.holds s l xs.size (by omega)).step; intro v hv
    apply (compileWord_sound w env L hL rx.2 hrx.memo xs (by omega)).step; intro rs ⟨hrs, hmr, hk⟩
    have hR := Bytes.toNat_lt (xs.bytes env)
    rw [Data.length_bytes] at hR
    have hb : Bytes.toNat ((Data.part x s l xs).bytes env) =
        Bytes.toNat (Jaune.List.sliceD (x.eval env).toBytes s l 0) * 256 ^ xs.size +
          Bytes.toNat (xs.bytes env) := by
      show Bytes.toNat (Jaune.List.sliceD (x.eval env).toBytes s l 0 ++ xs.bytes env) = _
      rw [toNat_app, Data.length_bytes]
    apply (word_add hv hrs hR (hb ▸ bytes_lt env _ hd)).step; intro r hr
    exact SlabSound.pure w _ ⟨hb ▸ hr, hmr, hrx.keys.trans hk⟩
  | .lit bs xs =>
    have hs : Data.size (.lit bs xs) = bs.length + xs.size := rfl
    rw [compileWord.eq_def]
    apply (compileWord_sound w env L hL m hm xs (by omega)).step; intro rs ⟨hrs, hmr, hk⟩
    have hR := Bytes.toNat_lt (xs.bytes env)
    rw [Data.length_bytes] at hR
    have hb : Bytes.toNat ((Data.lit bs xs).bytes env) =
        Bytes.toNat bs * 256 ^ xs.size + Bytes.toNat (xs.bytes env) := by
      show Bytes.toNat (bs ++ xs.bytes env) = _
      rw [toNat_app, Data.length_bytes]
    apply (word_add (⟨rfl, linsVal_litLins w _⟩ : Holds w _ _) hrs hR
      (hb ▸ bytes_lt env _ hd)).step; intro r hr
    exact SlabSound.pure w _ ⟨hb ▸ hr, hmr, hk⟩
  | .zeros l xs =>
    have hs : Data.size (.zeros l xs) = l + xs.size := rfl
    rw [compileWord.eq_def]
    refine (compileWord_sound w env L hL m hm xs (by omega)).weaken fun r ⟨hr, hmr, hk⟩ =>
      ⟨?_, hmr, hk⟩
    have hb : Bytes.toNat ((Data.zeros l xs).bytes env) = Bytes.toNat (xs.bytes env) := by
      show Bytes.toNat (List.replicate l 0 ++ xs.bytes env) = _
      rw [toNat_app, toNat_rep0, Nat.zero_mul, Nat.zero_add]
    rw [hb]; exact hr
  | .cd b o l xs =>
    have hs : Data.size (.cd b o l xs) = l + xs.size := rfl
    rw [compileWord.eq_def]
    dsimp only
    apply (compileE_sound w env L hL m hm b).step; intro rb hrb
    apply (argW_sound w env L hL b hrb.holds rb.2 hrb.memo o).step; intro m' ⟨hm', hk'⟩
    split
    · next ls hf =>
      have ha : Holds w ls ((Expr.arg b o).eval env) := hm' _ ls (Inputs.find_mem hf)
      apply (pieceW_sound w ha 0 l xs.size (by omega)).step; intro v hv
      rw [show (Expr.arg b o).eval env = Bytes.toU256
          (Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + o) 32 0) from rfl,
        toNat_sliceD_word _ _ _ (by omega)] at hv
      apply (compileWord_sound w env L hL m' hm' xs (by omega)).step; intro rs ⟨hrs, hmr, hk⟩
      have hR := Bytes.toNat_lt (xs.bytes env)
      rw [Data.length_bytes] at hR
      have hb : Bytes.toNat ((Data.cd b o l xs).bytes env) =
          Bytes.toNat (Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + o) l 0) * 256 ^ xs.size +
            Bytes.toNat (xs.bytes env) := by
        show Bytes.toNat (Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + o) l 0 ++ xs.bytes env) = _
        rw [toNat_app, Data.length_bytes]
      apply (word_add hv hrs hR (hb ▸ bytes_lt env _ hd)).step; intro r hr
      exact SlabSound.pure w _ ⟨hb ▸ hr, hmr, (hrb.keys.trans hk').trans hk⟩
    · exact (failW_sound w).step fun _ h => h.elim
  | .rd j o l xs =>
    have hs : Data.size (.rd j o l xs) = l + xs.size := rfl
    rw [compileWord.eq_def]
    dsimp only
    rcases hf : m.ins.find (.word (.rd j o 32 .nil)) with _ | ls
    · exact (failW_sound w).step fun _ h => h.elim
    · have ha : Holds w ls ((Expr.word (.rd j o 32 .nil)).eval env) := hm _ ls (Inputs.find_mem hf)
      apply (pieceW_sound w ha 0 l xs.size (by omega)).step; intro v hv
      rw [show (Expr.word (.rd j o 32 .nil)).eval env =
          Bytes.toU256 (Jaune.List.sliceD (env.rd j) o 32 0) by
            show Bytes.toU256 (Jaune.List.sliceD (env.rd j) o 32 0 ++ []) = _
            rw [List.append_nil],
        toNat_sliceD_word _ _ _ (by omega)] at hv
      apply (compileWord_sound w env L hL m hm xs (by omega)).step; intro rs ⟨hrs, hmr, hk⟩
      have hR := Bytes.toNat_lt (xs.bytes env)
      rw [Data.length_bytes] at hR
      have hb : Bytes.toNat ((Data.rd j o l xs).bytes env) =
          Bytes.toNat (Jaune.List.sliceD (env.rd j) o l 0) * 256 ^ xs.size +
            Bytes.toNat (xs.bytes env) := by
        show Bytes.toNat (Jaune.List.sliceD (env.rd j) o l 0 ++ xs.bytes env) = _
        rw [toNat_app, Data.length_bytes]
      apply (word_add hv hrs hR (hb ▸ bytes_lt env _ hd)).step; intro r hr
      exact SlabSound.pure w _ ⟨hb ▸ hr, hmr, hk⟩
  | .mem _ _ _ _ _ =>
    rw [compileWord.eq_def]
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
  case add => exact noH_noPub (NoPub.of (addW_pubIoRev _ _))
  case sub | lt | gt =>
    exact noH_noPub (NoPub.bind (NoPub.of (subW_pubIoRev _ _)) fun _ => NoPub.pure _)
  case eq => exact noH_noPub (NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _)
  case and => exact noH_noPub (NoPub.of (andW_pubIoRev _ _))
  case xor => exact noH_noPub (NoPub.pure _)
  case or => exact noH_noPub (NoPub.bind (NoPub.of (andW_pubIoRev _ _)) fun _ => NoPub.pure _)
  case mul =>
    split
    · exact noH_noPub (NoPub.of (shlK_pubIoRev _ _))
    · exact noH_noPub (NoPub.of (shlK_pubIoRev _ _))
    · exact noH_noPub (NoPub.of (mulL_pubIoRev _ _))
  case div =>
    split
    · exact noH_noPub (NoPub.of (shrK_pubIoRev _ _))
    · exact NoPub.bind (NoPub.of (divModL_pubIoRev _ _)) fun _ => NoPub.pure _
  case mod =>
    split
    · exact noH_noPub (NoPub.of (modPow2W_pubIoRev _ _))
    · exact NoPub.bind (NoPub.of (divModL_pubIoRev _ _)) fun _ => NoPub.pure _
  case sdiv => exact NoPub.bind (NoPub.of (sdivL_pubIoRev _ _)) fun _ => NoPub.pure _
  case smod => exact NoPub.bind (NoPub.of (smodL_pubIoRev _ _)) fun _ => NoPub.pure _
  case exp =>
    split
    · exact noH_noPub (NoPub.of (expK_pubIoRev _ _))
    · split
      · exact noH_noPub (NoPub.of (expPow2L_pubIoRev _ _))
      · exact noH_noPub (NoPub.bind failW_noPub fun _ => NoPub.pure _)
  case shl =>
    apply noH_noPub; split
    · exact NoPub.of (shlK_pubIoRev _ _)
    · exact NoPub.of (shlL_pubIoRev _ _)
  case shr =>
    apply noH_noPub; split
    · exact NoPub.of (shrK_pubIoRev _ _)
    · exact NoPub.of (shrL_pubIoRev _ _)
  case sar =>
    apply noH_noPub; split
    · exact NoPub.of (sarK_pubIoRev _ _)
    · exact NoPub.of (sarL_pubIoRev _ _)
  case byte =>
    apply noH_noPub; split
    · exact NoPub.of (byteK_pubIoRev _ _)
    · exact NoPub.of (byteL_pubIoRev _ _)
  case signextend =>
    apply noH_noPub; split
    · exact NoPub.of (signextendK_pubIoRev _ _)
    · exact NoPub.of (signextendL_pubIoRev _ _)
  case slt => exact noH_noPub (NoPub.of (fun s => by simp [sltL]))
  case sgt => exact noH_noPub (NoPub.of (fun s => by simp [sgtL, sltL]))

theorem op3L_noPub (o : Op3) (c : Expr) (x y z : List SlabLin) : NoPub (op3L o c x y z) := by
  cases o with
  | addmod => exact NoPub.bind (NoPub.of (addmodL_pubIoRev _ _ _)) fun _ => NoPub.pure _
  | mulmod =>
    simp only [op3L]
    split
    · exact noH_noPub (NoPub.bind (NoPub.of (mulL_pubIoRev _ _)) fun _ =>
        NoPub.of (modPow2W_pubIoRev _ _))
    · split
      · exact noH_noPub (NoPub.of (mulmodMaxL_pubIoRev _ _))
      · exact NoPub.bind (NoPub.of (mulmodL_pubIoRev _ _ _)) fun _ => NoPub.pure _

theorem readThroughW_noPub (key k v old : List SlabLin) : NoPub (readThroughW key k v old) :=
  NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => selectW_noPub _ _ _

theorem pieceW_noPub (xs : List SlabLin) (s l m : Nat) : NoPub (pieceW xs s l m) :=
  NoPub.of (pieceW_pubIoRev xs s l m)

theorem argW_noPub (L : Loads) (b : Expr) (bl : List SlabLin) (m : Memo) (c : Nat) :
    NoPub (argW L b bl m c) := by
  unfold argW
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => NoPub.pure _
    · exact NoPub.pure _

theorem argsW_noPub (L : Loads) (b : Expr) (bl : List SlabLin) :
    ∀ (m : Memo) (c n : Nat), NoPub (argsW L b bl m c n)
  | _, _, 0 => NoPub.pure _
  | m, c, n + 1 => NoPub.bind (argW_noPub L b bl m c) fun m' => argsW_noPub L b bl m' (c + 32) n

mutual
theorem compileE_noPub (L : Loads) (m : Memo) (e : Expr) : NoPub (compileE L m e) := by
  rw [compileE.eq_def]
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.pure _
    · exact NoPub.bind (compileE_noPub L m _) fun _ =>
        NoPub.bind (op1L_noPub _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L m _) fun ra =>
        NoPub.bind (compileE_noPub L ra.2 _) fun _ =>
        NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L m _) fun ra =>
        NoPub.bind (compileE_noPub L ra.2 _) fun rb =>
        NoPub.bind (compileE_noPub L rb.2 _) fun _ =>
        NoPub.bind (op3L_noPub _ _ _ _ _) fun _ => NoPub.pure _
    · split
      · exact NoPub.bind (compileE_noPub L m _) fun _ =>
          NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => NoPub.pure _
      · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L m _) fun rx =>
        NoPub.bind (compileE_noPub L rx.2 _) fun rk =>
        NoPub.bind (compileE_noPub L rk.2 _) fun rv =>
        NoPub.bind (compileE_noPub L rv.2 _) fun _ =>
        NoPub.bind (readThroughW_noPub _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileData_noPub L m _ _) fun _ =>
        NoPub.bind (NoPub.of (TrieKeccak.keccakLayW_pubIoRev _ _)) fun _ =>
        NoPub.bind (digestW_noPub _) fun _ => NoPub.pure _
    · split
      · exact NoPub.bind (compileWord_noPub L m _) fun _ => NoPub.pure _
      · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L m _) fun rb => NoPub.bind (argW_noPub _ _ _ _ _) fun _ => by
        split
        · exact NoPub.pure _
        · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by sizeOf e
theorem compileData_noPub (L : Loads) (m : Memo) (o : Nat) (d : Data) :
    NoPub (compileData L m o d) := by
  rw [compileData.eq_def]
  split
  · exact NoPub.pure _
  · exact NoPub.bind (compileE_noPub L m _) fun r => NoPub.bind (placeWordW_noPub _ _) fun _ =>
      NoPub.bind (compileData_noPub L r.2 _ _) fun _ => NoPub.pure _
  · exact NoPub.bind (compileE_noPub L m _) fun r => NoPub.bind (placePieceW_noPub _ _ _ _) fun _ =>
      NoPub.bind (compileData_noPub L r.2 _ _) fun _ => NoPub.pure _
  · exact NoPub.bind (compileE_noPub L m _) fun rb => NoPub.bind (argsW_noPub _ _ _ _ _ _) fun m' =>
      NoPub.bind (chunksW_noPub _ _ _ _) fun _ =>
      NoPub.bind (compileData_noPub L m' _ _) fun _ => NoPub.pure _
  · exact NoPub.bind (chunksW_noPub _ _ _ _) fun _ =>
      NoPub.bind (compileData_noPub L m _ _) fun _ => NoPub.pure _
  · exact compileData_noPub L m _ _
  · exact compileData_noPub L m _ _
  · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by sizeOf d
theorem compileWord_noPub (L : Loads) (m : Memo) (d : Data) : NoPub (compileWord L m d) := by
  rw [compileWord.eq_def]
  split
  · exact NoPub.pure _
  · exact NoPub.bind (compileE_noPub L m _) fun r => NoPub.bind (pieceW_noPub _ _ _ _) fun _ =>
      NoPub.bind (compileWord_noPub L r.2 _) fun _ =>
      NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
  · exact NoPub.bind (compileE_noPub L m _) fun r => NoPub.bind (pieceW_noPub _ _ _ _) fun _ =>
      NoPub.bind (compileWord_noPub L r.2 _) fun _ =>
      NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
  · exact NoPub.bind (compileWord_noPub L m _) fun _ =>
      NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
  · exact compileWord_noPub L m _
  · exact NoPub.bind (compileE_noPub L m _) fun rb => NoPub.bind (argW_noPub _ _ _ _ _) fun m' => by
      split
      · exact NoPub.bind (pieceW_noPub _ _ _ _) fun _ => NoPub.bind (compileWord_noPub L m' _) fun _ =>
          NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
      · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
  · split
    · exact NoPub.bind (pieceW_noPub _ _ _ _) fun _ => NoPub.bind (compileWord_noPub L m _) fun _ =>
        NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
    · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
  · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by sizeOf d
end

end Dreggference.Evm.Sym
