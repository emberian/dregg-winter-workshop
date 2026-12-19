-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSimp
import Dreggference.Evm.LowerArith
import Dreggference.Evm.LowerBits
import Dreggference.Evm.LowerKeccak
import Dreggference.Evm.LowerBytes
import Dreggference.Evm.LowerMem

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

**Memory.** A read of the symbolic memory that the lifter did not resolve (`Data.mem h b o l`)
is lowered a 32-byte word at a time, at addresses that are multiples of 32: the form of the frame's
read/write table, which is keyed by aligned words (`MemCheck`, `BlockTable`). A computed base is
checked to be a multiple of 32 below `2^128` (`checkBaseW`, three AND rows), so every word address
the lowering forms is aligned and the byte positions inside each word are literals. The word at an
address (`memWordW`) is zero in the empty memory of frame entry; in a segment's entry memory
(`Mem.entry`) it is a published record (address, word), the computed address checked equal to the
published one (`Loads.mem`; the receiver discharges the word against its table, `LoadsHold.mem`);
through a write it is the word beneath merged with the written bytes for the window word of the
write that the address is (`memWinsW`, `mergeW`): decided by the addresses' form where it can be
(`MAddr.same?`), else selected on the addresses' equality. The bytes are then taken from the words
by wiring (`memChunkW`, `memPlaceW`, `compileWin`). The design is the aligned variant: an execution
whose computed base is not a multiple of 32 below `2^128` is no witness of the template's circuit
(the base check fails), never a wrong one; an unaligned variant (a second key over a public shape
bit, with the in-word position a witnessed shift) is the other half of the design, not built.

What the lowering does not take (an atom missing from `ins`, a storage key missing from `L`, a
memory record missing from `L`, `EXP` by an operand, `BLOCKHASH`, `BLOBHASH`, `MLOAD` of more than
32 composed bytes, the return data size) emits `failRow`, a row no witness satisfies.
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
  /-- Memory words read as published records (a read of the frame's read/write table): the memory
  read (a segment's entry memory, or that memory after some of the segment's writes), the
  address's form (base expression, or none for base zero, and displacement), and the limbs of the
  published address and word. -/
  mem : List ((Mem × Option Expr × Nat) × List SlabLin × List SlabLin) := []
  /-- Range requests (`Expr.keccakR`): the memory, the offset and the length expressions, and the
  limbs of the published offset, length and answer words. The answer is Keccak-256 of the memory's
  bytes over the published offset and length (`LoadsHold.req`): a public function of a range the
  frame's table shows, discharged outside the circuit. -/
  req : List ((Mem × Expr × Expr) × List SlabLin × List SlabLin × List SlabLin) := []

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

/-- Pointer-first equality of optional expressions. -/
def optBeqP : Option Expr → Option Expr → Bool
  | none, none => true
  | some x, some y => x.beqP y
  | _, _ => false

/-- The memory record of memory `h` at the address of form `be`, `d`. -/
def Loads.findMem (L : Loads) (h : Mem) (be : Option Expr) (d : Nat) :
    Option (List SlabLin × List SlabLin) :=
  (L.mem.find? fun p => p.1.1.beqP h && optBeqP p.1.2.1 be && p.1.2.2 == d).map (·.2)

theorem Loads.findMem_mem {L : Loads} {h : Mem} {be : Option Expr} {d : Nat} {kc vc : List SlabLin}
    (hf : L.findMem h be d = some (kc, vc)) : ∃ be' d', ((h, be', d'), kc, vc) ∈ L.mem := by
  unfold Loads.findMem at hf
  obtain ⟨⟨⟨h', be', d'⟩, kc', vc'⟩, hfd, he⟩ := Option.map_eq_some_iff.mp hf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.mem_of_find?_eq_some hfd
  have hp := List.find?_some hfd
  simp only [Bool.and_eq_true, beq_iff_eq, Mem.beqP_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨rfl, _⟩, _⟩ := hp
  exact ⟨be', d', hm⟩

/-- The range request of memory `h` over the offset `x` and the length `l`. -/
def Loads.findReq (L : Loads) (h : Mem) (x l : Expr) :
    Option (List SlabLin × List SlabLin × List SlabLin) :=
  (L.req.find? fun p => p.1.1.beqP h && p.1.2.1.beqP x && p.1.2.2.beqP l).map (·.2)

theorem Loads.findReq_mem {L : Loads} {h : Mem} {x l : Expr} {oc lc ac : List SlabLin}
    (hf : L.findReq h x l = some (oc, lc, ac)) : ((h, x, l), oc, lc, ac) ∈ L.req := by
  unfold Loads.findReq at hf
  obtain ⟨⟨⟨h', x', l'⟩, oc', lc', ac'⟩, hfd, he⟩ := Option.map_eq_some_iff.mp hf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hm := List.mem_of_find?_eq_some hfd
  have hp := List.find?_some hfd
  simp only [Bool.and_eq_true, Mem.beqP_eq, Expr.beqP_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact hm

/-- What the published words of `L` claim of `env`: storage at entry holds each published word
at its published key, each published call data word is the call's 32 bytes from its published
base plus its offset, each published memory word at an aligned published address is its
memory's word there, and each published request answer is Keccak-256 of its memory's bytes over
the published offset and length. -/
structure LoadsHold (w : Nat → BitVec 64) (env : Env) (L : Loads) : Prop where
  st : ∀ k kc vc, (k, kc, vc) ∈ L.st → kc.length = 4 ∧ vc.length = 4 ∧
    (env.store (Nat.toU256 (linsVal w kc))).toNat = linsVal w vc
  cd : ∀ b o kc vc, ((b, o), kc, vc) ∈ L.cd → kc.length = 4 ∧ vc.length = 4 ∧
    (Bytes.toU256 (env.ctx.calldata.sliceD (linsVal w kc + o) 32 0)).toNat = linsVal w vc
  mem : ∀ h be d kc vc, ((h, be, d), kc, vc) ∈ L.mem → kc.length = 4 ∧ vc.length = 4 ∧
    (linsVal w kc % 32 = 0 → linsVal w vc = (memWord env h (linsVal w kc)).toNat)
  req : ∀ h x l oc lc ac, ((h, x, l), oc, lc, ac) ∈ L.req → oc.length = 4 ∧ lc.length = 4 ∧
    ac.length = 4 ∧ linsVal w ac = (Bytes.keccak (memBytes env h (linsVal w oc) (linsVal w lc))).toNat

/-- `L` with only the memory records and requests of memories at most `T` writes over their root. -/
def Loads.upTo (L : Loads) (T : Nat) : Loads :=
  { L with mem := L.mem.filter fun p => p.1.1.depth ≤ T, req := L.req.filter fun p => p.1.1.depth ≤ T }

theorem LoadsHold.upTo {w : Nat → BitVec 64} {env : Env} {L : Loads} (h : LoadsHold w env L) (T : Nat) :
    LoadsHold w env (L.upTo T) :=
  ⟨h.st, h.cd, fun hm be d kc vc hx => h.mem hm be d kc vc (List.mem_of_mem_filter hx),
    fun hm x l oc lc ac hx => h.req hm x l oc lc ac (List.mem_of_mem_filter hx)⟩

theorem LoadsHold.upTo_le {w : Nat → BitVec 64} {env : Env} {L : Loads} {S T : Nat}
    (h : LoadsHold w env (L.upTo T)) (hST : S ≤ T) : LoadsHold w env (L.upTo S) := by
  refine ⟨h.st, h.cd, fun hm be d kc vc hx => h.mem hm be d kc vc ?_,
    fun hm x l oc lc ac hx => h.req hm x l oc lc ac ?_⟩
  · obtain ⟨hx, hd⟩ := List.mem_filter.1 hx
    exact List.mem_filter.2 ⟨hx, by simp only [decide_eq_true_eq] at hd ⊢; omega⟩
  · obtain ⟨hx, hd⟩ := List.mem_filter.1 hx
    exact List.mem_filter.2 ⟨hx, by simp only [decide_eq_true_eq] at hd ⊢; omega⟩

/-! ## Words that are `0` or `1` -/

/-- The limbs of a word that is `0` or `1` are its low limb and three zeros. -/
theorem Holds.flag {w : Nat → BitVec 64} {x : List SlabLin} {v : U256} (hx : Holds w x v)
    (hv : v = 0 ∨ v = 1) :
    ∃ x0 x1 x2 x3, x = [x0, x1, x2, x3] ∧ x1.eval w = 0#64 ∧ x2.eval w = 0#64 ∧ x3.eval w = 0#64 ∧
      x0.eval w = (if v = 0 then 0#64 else 1#64) := by
  obtain ⟨hl, hv'⟩ := hx
  match x, hl with
  | [x0, x1, x2, x3], _ =>
    have h1 := (x1.eval w).isLt
    have h2 := (x2.eval w).isLt
    have h3 := (x3.eval w).isLt
    have h0 := (x0.eval w).isLt
    have hval : v.toNat = 0 ∨ v.toNat = 1 := by
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum : (x0.eval w).toNat + 2 ^ 64 * ((x1.eval w).toNat + 2 ^ 64 * ((x2.eval w).toNat +
        2 ^ 64 * ((x3.eval w).toNat + 2 ^ 64 * 0))) = v.toNat := hv'
    refine ⟨x0, x1, x2, x3, rfl, ?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
    · rcases hv with rfl | rfl
      · rw [if_pos rfl]; apply BitVec.eq_of_toNat_eq
        have : (0 : U256).toNat = 0 := rfl
        rw [BitVec.toNat_zero]; omega
      · rw [if_neg (by decide)]; apply BitVec.eq_of_toNat_eq
        have : (1 : U256).toNat = 1 := rfl
        rw [show (1#64).toNat = 1 from rfl]; omega

/-- `ISZERO` of a word that is `0` or `1`: its low limb with the low bit flipped (wiring). -/
def flipFlag : List SlabLin → List SlabLin
  | x0 :: rest => x0.xor (SlabLin.const 1#64) :: rest
  | [] => []

theorem flipFlag_holds {w : Nat → BitVec 64} {x : List SlabLin} {v : U256} (hx : Holds w x v)
    (hv : v = 0 ∨ v = 1) : Holds w (flipFlag x) (U256.eqCheck v 0) := by
  obtain ⟨x0, x1, x2, x3, rfl, e1, e2, e3, e0⟩ := hx.flag hv
  refine ⟨rfl, ?_⟩
  show ((x0.xor (SlabLin.const 1#64)).eval w).toNat + 2 ^ 64 * ((x1.eval w).toNat + 2 ^ 64 *
    ((x2.eval w).toNat + 2 ^ 64 * ((x3.eval w).toNat + 2 ^ 64 * 0))) = _
  rw [eval_xor, eval_const, e0, e1, e2, e3]
  rcases hv with rfl | rfl <;> rfl

/-- `EQ` of two words that are `0` or `1`: the low limbs' XOR with the low bit flipped
(wiring). -/
def eqFlags : List SlabLin → List SlabLin → List SlabLin
  | x0 :: rest, y0 :: _ => (x0.xor y0).xor (SlabLin.const 1#64) :: rest
  | _, _ => []

theorem eqFlags_holds {w : Nat → BitVec 64} {x y : List SlabLin} {u v : U256} (hx : Holds w x u)
    (hy : Holds w y v) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    Holds w (eqFlags x y) (U256.eqCheck u v) := by
  obtain ⟨x0, x1, x2, x3, rfl, e1, e2, e3, e0⟩ := hx.flag hu
  obtain ⟨y0, y1, y2, y3, rfl, -, -, -, f0⟩ := hy.flag hv
  refine ⟨rfl, ?_⟩
  show (((x0.xor y0).xor (SlabLin.const 1#64)).eval w).toNat + 2 ^ 64 * ((x1.eval w).toNat + 2 ^ 64 *
    ((x2.eval w).toNat + 2 ^ 64 * ((x3.eval w).toNat + 2 ^ 64 * 0))) = _
  rw [eval_xor, eval_xor, eval_const, e0, f0, e1, e2, e3]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rfl

/-! ## One node over its operands' limbs -/

/-- A one-operand operation of `a` on its limbs `x`. `ISZERO` of a word that is `0` or `1` by
its form (`Expr.isFlag`) is its low bit flipped, wiring. -/
def op1L : Op1 → Expr → List SlabLin → SlabM (List SlabLin)
  | .iszero, a, x =>
    if a.isFlag then pure (flipFlag x) else do
      let f ← isZeroW x
      return flagLins f
  | .not, _, x => pure (notLins x)
  | .clz, _, x => clzL x
  | .blobhash, _, _ | .blockhash, _, _ => do failW; pure (litLins 0)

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
  | .eq, a, b, x, y => noH (if a.isFlag && b.isFlag then pure (eqFlags x y) else do
    let f ← isZeroW (List.zipWith SlabLin.xor x y)
    return flagLins f)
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

/-! ## Checked `MUL` -/

/-- The factors of a product checked by one of them: `(x, y, sw)` when `z` is `x` and `v` is `y`
(`sw` false), or `z` is `y` and `v` is `x` (`sw` true). -/
def chkPick (x y z v : Expr) : Option (Expr × Expr × Bool) :=
  if z.beqP x && v.beqP y then some (x, y, false)
  else if z.beqP y && v.beqP x then some (x, y, true) else none

/-- Solidity's checked-multiplication test, `EQ` of the quotient of a product `x * y` by one of
its factors with the other factor, in either operand order of `EQ`: the factors, and whether the
divisor is `y`. -/
def chkMul? : Op2 → Expr → Expr → Option (Expr × Expr × Bool)
  | .eq, .op2 .div (.op2 .mul x y) z, v => chkPick x y z v
  | .eq, v, .op2 .div (.op2 .mul x y) z => chkPick x y z v
  | _, _, _ => none

theorem chkPick_some {x y z v x' y' : Expr} {sw : Bool} (h : chkPick x y z v = some (x', y', sw)) :
    x' = x ∧ y' = y ∧ z = (if sw then y else x) ∧ v = (if sw then x else y) := by
  unfold chkPick at h
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, Expr.beqP_eq, decide_eq_true_eq] at hc
    exact ⟨rfl, rfl, by simp [hc.1], by simp [hc.2]⟩
  · split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Expr.beqP_eq, decide_eq_true_eq] at hc
      exact ⟨rfl, rfl, by simp [hc.1], by simp [hc.2]⟩
    · cases h

/-- The factors are smaller than the test. -/
theorem chkMul?_size {o : Op2} {a b x y : Expr} {sw : Bool} (h : chkMul? o a b = some (x, y, sw)) :
    sizeOf x < 1 + sizeOf o + sizeOf a + sizeOf b ∧ sizeOf y < 1 + sizeOf o + sizeOf a + sizeOf b := by
  unfold chkMul? at h
  split at h <;> first
    | (obtain ⟨rfl, rfl, -, -⟩ := chkPick_some h; simp only [Expr.op2.sizeOf_spec]; omega)
    | cases h

theorem eqCheck_comm (a b : U256) : U256.eqCheck a b = U256.eqCheck b a := by
  unfold U256.eqCheck
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem U256.mul_comm' (a b : U256) : a * b = b * a :=
  U256.toNat_inj _ _ (by rw [U256.toNat_mul_mod, U256.toNat_mul_mod, Nat.mul_comm])

/-- **The value of a checked-multiplication test**, by the factor it divides by. -/
theorem chkMul?_eval {o : Op2} {a b x y : Expr} {sw : Bool} (h : chkMul? o a b = some (x, y, sw))
    (env : Env) :
    (Expr.op2 o a b).eval env = if sw then U256.eqCheck ((y.eval env * x.eval env) / y.eval env) (x.eval env)
      else U256.eqCheck ((x.eval env * y.eval env) / x.eval env) (y.eval env) := by
  have hm : (x.eval env * y.eval env) = (y.eval env * x.eval env) := U256.mul_comm' _ _
  unfold chkMul? at h
  split at h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := chkPick_some h
    cases sw
    · exact rfl
    · show U256.eqCheck ((x.eval env * y.eval env) / y.eval env) (x.eval env) = _
      rw [hm]; exact rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := chkPick_some h
    cases sw
    · show U256.eqCheck (y.eval env) ((x.eval env * y.eval env) / x.eval env) = _
      rw [eqCheck_comm]; exact rfl
    · show U256.eqCheck (x.eval env) ((x.eval env * y.eval env) / y.eval env) = _
      rw [eqCheck_comm, hm]; exact rfl
  · cases h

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


/-- A memory read of the 32 bytes at a base not known to be aligned (`Expr.unal`): the memory and
the base. -/
def Data.unalWord? : Data → Option (Mem × Expr)
  | .mem h b 0 32 .nil => if b.unal then some (h, b) else none
  | _ => none

theorem Data.unalWord?_some {d : Data} {h : Mem} {b : Expr} (hu : d.unalWord? = some (h, b)) :
    d = .mem h b 0 32 .nil := by
  unfold Data.unalWord? at hu
  split at hu
  · split at hu
    · cases hu; rfl
    · cases hu
  · cases hu

theorem Data.unalWord?_size {d : Data} {h : Mem} {b : Expr} (hu : d.unalWord? = some (h, b)) :
    sizeOf b < sizeOf d ∧ sizeOf h < sizeOf d := by
  rw [Data.unalWord?_some hu]; simp only [Data.mem.sizeOf_spec]; omega

/-- A write of one whole word at a base not known to be aligned (`MSTORE` at a computed address):
its value. -/
def unalV? (c : Expr) (o : Nat) (d : Data) : Option Expr :=
  match o, d with
  | 0, .cons v .nil => if c.unal then some v else none
  | _, _ => none

theorem unalV?_some {c : Expr} {o : Nat} {d : Data} {v : Expr} (hu : unalV? c o d = some v) :
    o = 0 ∧ d = .cons v .nil := by
  unfold unalV? at hu
  split at hu
  · split at hu
    · cases hu; exact ⟨rfl, rfl⟩
    · cases hu
  · cases hu

theorem unalV?_size {c : Expr} {o : Nat} {d : Data} {v : Expr} (hu : unalV? c o d = some v) :
    sizeOf v < sizeOf d := by
  rw [(unalV?_some hu).2]; simp only [Data.cons.sizeOf_spec]; omega

theorem addW_holds (w : Nat → BitVec 64) {x y : List SlabLin} {u v : U256} (hx : Holds w x u)
    (hy : Holds w y v) : SlabSound w (addW x y) (fun r => Holds w r (u + v)) :=
  (addW_sound w x y (by rw [hx.1, hy.1])).weaken fun r ⟨hl, hv⟩ =>
    ⟨by rw [hl, hx.1], by rw [hv, hx.1, hx.2, hy.2, U256.toNat_add]; rfl⟩

/-! ## The lowering -/

mutual
def compileE (L : Loads) (m : Memo) (e : Expr) : SlabM (List SlabLin × Memo) :=
  match m.ins.find e with
  | some ls => pure (ls, m)
  | none => match e with
    | .lit n => pure (litLins n, m)
    | .op1 o a => do
      let ra ← compileE L m a
      let r ← op1L o a ra.1
      return (r, ra.2.add (.op1 o a) r [])
    | .op2 o a b =>
      match hc : chkMul? o a b with
      | some (x, y, sw) => do
        have := chkMul?_size hc
        let rx ← compileE L m x
        let ry ← compileE L rx.2 y
        let r ← chkMulL (if sw then ry.1 else rx.1) (if sw then rx.1 else ry.1)
        return (r.2, (ry.2.add (.op2 .mul x y) r.1 []).add (.op2 o a b) r.2 [])
      | none => do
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
      match hu : d.unalWord? with
      | some (h, b) => do
        have := Data.unalWord?_size hu
        let rb ← compileE L m b
        let rs ← op2L .mod b (.lit 32) rb.1 (litLins 32)
        let ra ← op2L .sub b (ualS b) rb.1 rs.1
        checkBaseW ra.1
        let a0 ← addrW ⟨some (ualA b, ra.1), 0⟩
        let w0 ← memWordW L ((rb.2.add (ualS b) rs.1 rs.2).add (ualA b) ra.1 ra.2) h ⟨some (ualA b, ra.1), 0⟩ a0
        let a1 ← addrW ⟨some (ualA b, ra.1), 32⟩
        let w1 ← memWordW L w0.2 h ⟨some (ualA b, ra.1), 32⟩ a1
        let r8 ← op2L .shl (.lit 3) (ualS b) (litLins 3) rs.1
        let rr ← op2L .sub (.lit 256) (ualS8 b) (litLins 256) r8.1
        let hi ← op2L .shl (ualS8 b) (.word (.mem h (ualA b) 0 32 .nil)) r8.1 w0.1
        let lo ← op2L .shr (ualR b) (.word (.mem h (ualA b) 32 32 .nil)) rr.1 w1.1
        let r ← op2L .add (.op2 .shl (ualS8 b) (.word (.mem h (ualA b) 0 32 .nil)))
          (.op2 .shr (ualR b) (.word (.mem h (ualA b) 32 32 .nil))) hi.1 lo.1
        return (r.1, w1.2.add (.word d) r.1 (r8.2 ++ rr.2 ++ hi.2 ++ lo.2 ++ r.2))
      | none =>
        if d.size ≤ 32 then do
          let r ← compileWin L m d 0 d.size 0
          return (r.1, r.2.add (.word d) r.1 [])
        else do failW; pure (litLins 0, m)
    | .arg b o => do
      let rb ← compileE L m b
      let m' ← argW L b rb.1 rb.2 o
      match m'.ins.find (.arg b o) with
      | some ls => pure (ls, m')
      | none => do failW; pure (litLins 0, m)
    | .keccakR h x l => match L.findReq h x l with
      | some (oc, lc, ac) => do
        let rx ← compileE L m x
        let rl ← compileE L rx.2 l
        assertLins rx.1 oc
        assertLins rl.1 lc
        return (ac, rl.2.add (.keccakR h x l) ac [])
      | none => do failW; pure (litLins 0, m)
    | _ => do failW; pure (litLins 0, m)
termination_by (sizeOf e, 2)
/-- The message words of a byte string from byte `o`, placed at their byte offsets (the layout's
`pl`): each word or piece of a word as its big-endian bytes, call data and return data from the
atom words that hold them, memory from its words (`memPlaceW`); literal bytes and zeros are the
layout's constants (`Data.cbytes`). -/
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
  | .mem h b c l xs => do
    let rb ← memBase L m b
    if rb.2.1 + c + l < 2 ^ 127 then do
      let r ← memPlaceW L rb.2.2 h rb.1 (rb.2.1 + c) o l
      let rs ← compileData L r.2 (o + l) xs
      return (r.1 ++ rs.1, rs.2)
    else do failW; pure ([], m)
termination_by (sizeOf d, 2)
/-- The limbs of the number the `n` bytes of `d` from byte `a` spell (zero past its end), times
`256^sh`, for `n + sh ≤ 32`: each piece's bytes as a piece of the word that holds them (`pieceW`,
wiring) and added. Call data and return data bytes are read from the atom words that hold them,
memory bytes from its words (`memChunkW`). -/
def compileWin (L : Loads) (m : Memo) (d : Data) (a n sh : Nat) : SlabM (List SlabLin × Memo) :=
  if n = 0 then pure (litLins 0, m) else
  match d with
  | .nil => pure (litLins 0, m)
  | .cons x xs =>
    if 32 ≤ a then compileWin L m xs (a - 32) n sh else do
      let rx ← compileE L m x
      let v ← pieceW rx.1 a (min n (32 - a)) (n - min n (32 - a) + sh)
      winRest L rx.2 xs v (n - min n (32 - a)) sh
  | .part x s l xs =>
    if l ≤ a then compileWin L m xs (a - l) n sh else do
      let rx ← compileE L m x
      let v ← pieceW rx.1 (s + a) (min n (l - a)) (n - min n (l - a) + sh)
      winRest L rx.2 xs v (n - min n (l - a)) sh
  | .cd b c l xs =>
    if l ≤ a then compileWin L m xs (a - l) n sh else do
      let rb ← compileE L m b
      let m' ← argW L b rb.1 rb.2 (c + a)
      match m'.ins.find (.arg b (c + a)) with
      | some ls => do
        let v ← pieceW ls 0 (min n (l - a)) (n - min n (l - a) + sh)
        winRest L m' xs v (n - min n (l - a)) sh
      | none => do failW; pure (litLins 0, m)
  | .rd j c l xs =>
    if l ≤ a then compileWin L m xs (a - l) n sh else
      match m.ins.find (.word (.rd j (c + a) 32 .nil)) with
      | some ls => do
        let v ← pieceW ls 0 (min n (l - a)) (n - min n (l - a) + sh)
        winRest L m xs v (n - min n (l - a)) sh
      | none => do failW; pure (litLins 0, m)
  | .lit bs xs =>
    if bs.length ≤ a then compileWin L m xs (a - bs.length) n sh else
      winRest L m xs (litLins (Bytes.toNat (Jaune.List.sliceD bs a (min n (bs.length - a)) 0) *
        256 ^ (n - min n (bs.length - a) + sh))) (n - min n (bs.length - a)) sh
  | .zeros l xs =>
    if l ≤ a then compileWin L m xs (a - l) n sh else
      if n - min n (l - a) = 0 then pure (litLins 0, m) else compileWin L m xs 0 (n - min n (l - a)) sh
  | .mem h b c l xs =>
    if l ≤ a then compileWin L m xs (a - l) n sh else do
      let rb ← memBase L m b
      if rb.2.1 + c + l < 2 ^ 127 then do
        let v ← memChunkW L rb.2.2 h rb.1 (rb.2.1 + c + a) (min n (l - a)) (n - min n (l - a) + sh)
        winRest L v.2 xs v.1 (n - min n (l - a)) sh
      else do failW; pure (litLins 0, m)
termination_by (sizeOf d, 2)
/-- A piece's limbs `v` followed by the first `r` bytes of `xs`, times `256^sh`. -/
def winRest (L : Loads) (m : Memo) (xs : Data) (v : List SlabLin) (r sh : Nat) :
    SlabM (List SlabLin × Memo) :=
  if r = 0 then pure (v, m) else do
    let rs ← compileWin L m xs 0 r sh
    let s ← addW v rs.1
    return (s, rs.2)
termination_by (sizeOf xs, 3)
/-- A memory read's base: a literal as displacement, any other word lowered and checked usable as
an address (`checkBaseW`). -/
def memBase (L : Loads) (m : Memo) (b : Expr) : SlabM (Option (Expr × List SlabLin) × Nat × Memo) :=
  match b.litOf? with
  | some n => pure (none, n % W, m)
  | none => do
    let rb ← compileE L m b
    checkBaseW rb.1
    pure (some (b, rb.1), 0, rb.2)
termination_by (sizeOf b, 3)
/-- **A memory word** at an aligned address `a` (limbs `al`): a published record of the memory at
that address's form where `L` holds one (a read of the frame's table), its address checked against
the record's; else zero in the empty memory, and through a write the word beneath merged with the
written bytes for the window word of the write that `a` is (`memWinsW`). A segment's entry memory
is read only through records. -/
def memWordW (L : Loads) (m : Memo) (h : Mem) (a : MAddr) (al : List SlabLin) :
    SlabM (List SlabLin × Memo) :=
  match L.findMem h (a.base.map (·.1)) a.disp, h with
  | some (kc, vc), _ => do
    assertLins al kc
    pure (vc, m)
  | none, .zero => pure (litLins 0, m)
  | none, .entry _ | none, .copy .. => do failW; pure (litLins 0, m)
  | none, .write h' c o d =>
    match hu : unalV? c o d with
    | some v => do
      have := unalV?_size hu
      let ro ← memWordW L m h' a al
      let rc ← compileE L ro.2 c
      let rs ← op2L .mod c (.lit 32) rc.1 (litLins 32)
      let ra ← op2L .sub c (ualS c) rc.1 rs.1
      checkBaseW ra.1
      let rv ← compileE L rc.2 v
      let r8 ← op2L .shl (.lit 3) (ualS c) (litLins 3) rs.1
      let rr ← op2L .sub (.lit 256) (ualS8 c) (litLins 256) r8.1
      let t1 ← shrL rr.1 ro.1
      let t2 ← shlL rr.1 t1
      let t3 ← shrL r8.1 rv.1
      let m0 ← addW t2 t3
      let u1 ← shlL rr.1 rv.1
      let u2 ← shlL r8.1 ro.1
      let u3 ← shrL r8.1 u2
      let m1 ← addW u1 u3
      let a32 ← op2L .add (ualA c) (.lit 32) ra.1 (litLins 32)
      let x1 ← readThroughW al a32.1 m1 ro.1
      let x0 ← readThroughW al ra.1 m0 x1
      pure (x0, rv.2)
    | none =>
    match winHit a c o d with
    | .miss => memWordW L m h' a al
    | .cover k => compileWin L m d (32 * k - winS c o) 32 0
    | .open => do
      let ro ← memWordW L m h' a al
      let rc ← memBase L ro.2 c
      if rc.2.1 + o + d.size < 2 ^ 127 then
        memWinsW L rc.2.2 d ro.1 a al rc.1 (32 * ((rc.2.1 + o) / 32)) ((rc.2.1 + o) % 32)
          (List.range (winCount ((rc.2.1 + o) % 32) d.size)) ro.1
      else do failW; pure (litLins 0, m)
termination_by (sizeOf h, 0)
/-- Over the window words `ks` of a write of `d` at window base `wb + wd0` and byte `s`: the word
`old` merged for the window word the address `a` is, else `acc`. A window word decided different
from `a` by form is skipped, one decided equal taken; any other is selected on the addresses'
equality. -/
def memWinsW (L : Loads) (m : Memo) (d : Data) (old : List SlabLin) (a : MAddr) (al : List SlabLin)
    (wb : Option (Expr × List SlabLin)) (wd0 s : Nat) :
    List Nat → List SlabLin → SlabM (List SlabLin × Memo)
  | [], acc => pure (acc, m)
  | k :: ks, acc =>
    match a.same? ⟨wb, wd0 + 32 * k⟩ with
    | some false => memWinsW L m d old a al wb wd0 s ks acc
    | sm => do
      let rw ← compileWin L m d (32 * k + winLo s k - s) (winHi s d.size k - winLo s k)
        (32 - winHi s d.size k)
      let mg ← mergeW old rw.1 (winLo s k) (winHi s d.size k)
      let acc' ← match sm with
        | some true => pure mg
        | _ => do
          let wl ← addrW ⟨wb, wd0 + 32 * k⟩
          readThroughW al wl mg acc
      memWinsW L rw.2 d old a al wb wd0 s ks acc'
termination_by ks _ => (sizeOf d, 4 + ks.length)
/-- The `t ≤ 32` bytes of memory `h` from `bo + c` (`bo` a checked base or zero), times `256^sh`:
from the word at `bo + 32 ⌊c/32⌋`, and the next where they run past it. -/
def memChunkW (L : Loads) (m : Memo) (h : Mem) (bo : Option (Expr × List SlabLin)) (c t sh : Nat) :
    SlabM (List SlabLin × Memo) := do
  let a0 ← addrW ⟨bo, 32 * (c / 32)⟩
  let w0 ← memWordW L m h ⟨bo, 32 * (c / 32)⟩ a0
  let p0 ← pieceW w0.1 (c % 32) (min t (32 - c % 32)) (t - min t (32 - c % 32) + sh)
  if t - min t (32 - c % 32) = 0 then pure (p0, w0.2) else do
    let a1 ← addrW ⟨bo, 32 * (c / 32) + 32⟩
    let w1 ← memWordW L w0.2 h ⟨bo, 32 * (c / 32) + 32⟩ a1
    let p1 ← pieceW w1.1 0 (t - min t (32 - c % 32)) sh
    let r ← addW p0 p1
    pure (r, w1.2)
termination_by (sizeOf h, 1)
/-- The `l` bytes of memory `h` from `bo + c`, placed from byte `o`, 32 at a time. -/
def memPlaceW (L : Loads) (m : Memo) (h : Mem) (bo : Option (Expr × List SlabLin)) (c o l : Nat) :
    SlabM (List (Nat × Nat) × Memo) :=
  if l = 0 then pure ([], m) else do
    let r ← memChunkW L m h bo c (min l 32) (32 - min l 32)
    let p ← placePieceW o r.1 0 (min l 32)
    let rs ← memPlaceW L r.2 h bo (c + 32) (o + 32) (l - min l 32)
    return (p ++ rs.1, rs.2)
termination_by (sizeOf h, 2 + l)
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
    SlabSound w (op1L o a x) (fun r => Holds w r ((Expr.op1 o a).eval env)) := by
  cases o with
  | iszero =>
    rw [op1L]
    split
    · next hf => exact SlabSound.pure w _ (flipFlag_holds hx (Expr.isFlag_eval hf env))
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
    split
    · next hf =>
      simp only [Bool.and_eq_true] at hf
      exact SlabSound.pure w _ (eqFlags_holds hx hy (Expr.isFlag_eval hf.1 env) (Expr.isFlag_eval hf.2 env))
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

/-- Limbs holding `v`, and a memo whose entries hold and whose keys include `m`'s. -/
abbrev Gives (w : Nat → BitVec 64) (env : Env) (m : Memo) (v : U256) (r : List SlabLin × Memo) : Prop :=
  Holds w r.1 v ∧ MemoHold w env r.2 ∧ m.keys ⊆ r.2.keys

/-- What `compileWin m d a n sh` returns: limbs of the number the `n` bytes of `d` from `a` spell,
times `256^sh`. -/
abbrev WinCompiled (w : Nat → BitVec 64) (env : Env) (m : Memo) (d : Data) (a n sh : Nat)
    (r : List SlabLin × Memo) : Prop :=
  Gives w env m (Nat.toU256 (Bytes.toNat (Jaune.List.sliceD (d.bytes env) a n 0) * 256 ^ sh)) r

/-- What `memBase m b` returns: a checked base or none, and a displacement, that add to `b`'s value. -/
abbrev BaseOk (w : Nat → BitVec 64) (env : Env) (m : Memo) (b : Expr)
    (r : Option (Expr × List SlabLin) × Nat × Memo) : Prop :=
  (∀ e bl, r.1 = some (e, bl) →
    Holds w bl (e.eval env) ∧ (e.eval env).toNat % 32 = 0 ∧ (e.eval env).toNat < 2 ^ 128) ∧
  (r.1.elim 0 fun p => (p.1.eval env).toNat) + r.2.1 = (b.eval env).toNat ∧
  MemoHold w env r.2.2 ∧ m.keys ⊆ r.2.2.keys

/-- The first `l` bytes of a 32-byte word read from bytes are the first `l` of those bytes. -/
theorem toNat_sliceD_word (cd : Bytes) (o l : Nat) (hl : l ≤ 32) :
    Bytes.toNat (Jaune.List.sliceD (Bytes.toU256 (Jaune.List.sliceD cd o 32 0)).toBytes 0 l 0) =
      Bytes.toNat (Jaune.List.sliceD cd o l 0) := by
  rw [toBytes_toU256 _ (length_sliceD cd o 32), sliceD_head cd o l hl]

theorem bytes_lt (env : Env) (d : Data) (hd : d.size ≤ 32) : Bytes.toNat (d.bytes env) < 2 ^ 256 := by
  have := Bytes.toNat_lt_of_length_le (show (d.bytes env).length ≤ 32 by rw [Data.length_bytes]; exact hd)
  exact Nat.lt_of_lt_of_le this (by decide)

theorem sliceD_app_skip (P R : Bytes) (a n : Nat) (h : P.length ≤ a) :
    Jaune.List.sliceD (P ++ R) a n 0 = Jaune.List.sliceD R (a - P.length) n 0 := by
  rw [sliceD_eq_map, sliceD_eq_map]
  apply List.map_congr_left; intro k _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show P.length ≤ a + k by omega)]
  congr 2; omega

theorem sliceD_app_take (P R : Bytes) (a n : Nat) (h : a < P.length) :
    Jaune.List.sliceD (P ++ R) a n 0 = Jaune.List.sliceD P a (min n (P.length - a)) 0 ++
      Jaune.List.sliceD R 0 (n - min n (P.length - a)) 0 := by
  rw [sliceD_eq_map, sliceD_eq_map, sliceD_eq_map]
  conv => lhs; rw [show n = min n (P.length - a) + (n - min n (P.length - a)) by omega, List.range_add,
    List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro k hk
    have := List.mem_range.mp hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show a + k < P.length by omega)]
  · apply List.map_congr_left; intro k hk
    have := List.mem_range.mp hk
    simp only [Function.comp, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega

theorem sliceD_sliceD (X : Bytes) (s l a t : Nat) (h : a + t ≤ l) :
    Jaune.List.sliceD (Jaune.List.sliceD X s l 0) a t 0 = Jaune.List.sliceD X (s + a) t 0 := by
  rw [sliceD_eq_map, sliceD_eq_map, sliceD_eq_map]
  apply List.map_congr_left; intro k hk
  have := List.mem_range.mp hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show a + k < l by omega),
    Option.map_some, Option.getD_some, Nat.add_assoc]

theorem sliceD_replicate0 (l a t : Nat) (h : a + t ≤ l) :
    Jaune.List.sliceD (List.replicate l (0 : UInt8)) a t 0 = List.replicate t 0 := by
  rw [sliceD_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, show a + i < l by omega]

theorem num_lt (X : Bytes) (sh : Nat) (h : X.length + sh ≤ 32) :
    Bytes.toNat X * 256 ^ sh < 256 ^ (X.length + sh) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Bytes.toNat_lt X) (Nat.pow_pos (by decide))

theorem pow_le_256 {k : Nat} (h : k ≤ 32) : (256 : Nat) ^ k ≤ 2 ^ 256 := by
  rw [show (2 : Nat) ^ 256 = 256 ^ 32 by rw [← pow8]]
  exact Nat.pow_le_pow_right (by decide) h

theorem toU256_inj_small {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    Nat.toU256 x = Nat.toU256 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg U256.toNat h
    rwa [toNat_lit_small hx, toNat_lit_small hy] at this
  · intro h; rw [h]

theorem memWord_zero (env : Env) (p : Nat) : (memWord env .zero p).toNat = 0 := by
  unfold memWord
  rw [Bytes.toU256_toNat _ (by rw [length_memBytes])]
  have : memBytes env .zero p 32 = List.replicate 32 0 := by
    simp only [memBytes, Mem.byte]
    rw [List.map_const', List.length_range]
  rw [this, toNat_rep0]

/-- A number of `t` bytes, times `256^(32-t)`, has those bytes first. -/
theorem sliceD_toBytes_top (bs : Bytes) (h : bs.length ≤ 32) :
    Jaune.List.sliceD (Nat.toU256 (Bytes.toNat bs * 256 ^ (32 - bs.length))).toBytes 0 bs.length 0 = bs := by
  have hl : (bs ++ List.replicate (32 - bs.length) (0 : UInt8)).length = 32 := by simp; omega
  have e : Nat.toU256 (Bytes.toNat bs * 256 ^ (32 - bs.length)) =
      Bytes.toU256 (bs ++ List.replicate (32 - bs.length) 0) := by
    rw [Bytes.toU256_eq _ (by omega), toNat_app, toNat_rep0, List.length_replicate, Nat.add_zero]
  rw [e, toBytes_toU256 _ hl, sliceD_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]

theorem sliceD_zero {α : Type} (xs : List α) (s : Nat) (d : α) : Jaune.List.sliceD xs s 0 d = [] := by
  rw [sliceD_eq_map]; rfl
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
    dsimp only
    split
    · next x y sw hc =>
      have := chkMul?_size hc
      apply (compileE_sound w env L hL m hm x).step; intro rx hx
      apply (compileE_sound w env L hL rx.2 hx.memo y).step; intro ry hy
      have hk := hx.keys.trans hy.keys
      have hm' : ∀ r : List SlabLin × List SlabLin,
          Holds w r.1 (x.eval env * y.eval env) → Holds w r.2 ((Expr.op2 o a b).eval env) →
          Compiled w env m (.op2 o a b) (r.2, (ry.2.add (.op2 .mul x y) r.1 []).add (.op2 o a b) r.2 []) :=
        fun r h1 h2 => Compiled.node [] (hy.memo.add [] h1)
          (hk.trans (Memo.keys_add ry.2 _ r.1 [])) h2
      rw [chkMul?_eval hc env] at hm'
      cases sw
      · exact (chkMulL_sound w hx.holds hy.holds).step fun r ⟨h1, h2⟩ => SlabSound.pure w _ (hm' r h1 h2)
      · exact (chkMulL_sound w hy.holds hx.holds).step fun r ⟨h1, h2⟩ =>
          SlabSound.pure w _ (hm' r (by rw [U256.mul_comm']; exact h1) h2)
    · apply (compileE_sound w env L hL m hm a).step; intro ra ha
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
    · next h b hu =>
      have hd := Data.unalWord?_some hu
      apply (compileE_sound w env L hL m hm b).step; intro rb hrb
      apply (op2L_sound w env .mod b (.lit 32) hrb.holds ⟨rfl, linsVal_litLins w 32⟩).step; intro rs hrs
      apply (op2L_sound w env .sub b (ualS b) hrb.holds hrs).step; intro ra hra
      apply (checkBaseW_sound w hra).step; intro _ hbase
      have hm1 : MemoHold w env ((rb.2.add (ualS b) rs.1 rs.2).add (ualA b) ra.1 ra.2) :=
        (hrb.memo.add rs.2 hrs).add ra.2 hra
      have hk1 : m.keys ⊆ ((rb.2.add (ualS b) rs.1 rs.2).add (ualA b) ra.1 ra.2).keys :=
        hrb.keys.trans ((Memo.keys_add _ _ _ _).trans (Memo.keys_add _ _ _ _))
      have hok : ∀ D, D < 2 ^ 128 → MAddr.Ok w env ⟨some (ualA b, ra.1), D⟩ := fun D hD =>
        ⟨fun e bl he => by cases he; exact ⟨hra, hbase⟩, hD⟩
      have hval : ∀ D, MAddr.val env ⟨some (ualA b, ra.1), D⟩ = ((ualA b).eval env).toNat + D := fun _ => rfl
      apply (addrW_sound w env _ (hok 0 (by decide))).step; intro a0 ha0
      apply (memWordW_sound w env L hL _ hm1 h _ a0 (hok 0 (by decide)) ha0 (by rw [hval]; have hb1 : ((ualA b).eval env).toNat % 32 = 0 := hbase.1; omega)).step
      intro w0 ⟨hw0, hmw0, hkw0⟩
      apply (addrW_sound w env _ (hok 32 (by decide))).step; intro a1 ha1
      apply (memWordW_sound w env L hL _ hmw0 h _ a1 (hok 32 (by decide)) ha1 (by rw [hval]; have hb1 : ((ualA b).eval env).toNat % 32 = 0 := hbase.1; omega)).step
      intro w1 ⟨hw1, hmw1, hkw1⟩
      apply (op2L_sound w env .shl (.lit 3) (ualS b) ⟨rfl, linsVal_litLins w 3⟩ hrs).step; intro r8 hr8
      apply (op2L_sound w env .sub (.lit 256) (ualS8 b) ⟨rfl, linsVal_litLins w 256⟩ hr8).step; intro rr hrr
      apply (op2L_sound w env .shl (ualS8 b) (.word (.mem h (ualA b) 0 32 .nil)) hr8
        (by rw [word_mem_eval]; exact hw0)).step; intro hi hhi
      apply (op2L_sound w env .shr (ualR b) (.word (.mem h (ualA b) 32 32 .nil)) hrr
        (by rw [word_mem_eval]; exact hw1)).step; intro lo hlo
      apply (op2L_sound w env .add _ _ hhi hlo).step; intro r hr
      apply SlabSound.pure
      refine Compiled.node _ hmw1 (hk1.trans (hkw0.trans hkw1)) ?_
      rw [hd, ← ualWord_eval]
      exact hr
    · split
      · next hd =>
        apply (compileWin_sound w env L hL m hm d 0 d.size 0 (by omega)).step; intro r ⟨hr, hmr, hk⟩
        apply SlabSound.pure
        refine Compiled.node [] hmr hk ?_
        show Holds w r.1 (Bytes.toU256 (d.bytes env))
        rw [Bytes.toU256_eq _ (by rw [Data.length_bytes]; exact hd)]
        rwa [sliceD_full _ (Data.length_bytes env d), Nat.pow_zero, Nat.mul_one] at hr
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
  | .keccakR h x l =>
    rw [compileE.eq_def, hf]
    dsimp only
    rcases hk : L.findReq h x l with _ | ⟨oc, lc, ac⟩
    · exact (failW_sound w).step fun _ h => h.elim
    · obtain ⟨hol, hll, hal, hans⟩ := hL.req h x l oc lc ac (Loads.findReq_mem hk)
      apply (compileE_sound w env L hL m hm x).step; intro rx hrx
      apply (compileE_sound w env L hL rx.2 hrx.memo l).step; intro rl hrl
      apply (assertLins_sound w rx.1 oc (by rw [hrx.holds.1, hol])).step; intro _ hxo
      apply (assertLins_sound w rl.1 lc (by rw [hrl.holds.1, hll])).step; intro _ hll'
      apply SlabSound.pure
      refine Compiled.node [] hrl.memo (hrx.keys.trans hrl.keys) ⟨hal, ?_⟩
      rw [hans, ← hxo, ← hll', hrx.holds.2, hrl.holds.2]
      rfl
  | .env _ | .obs _ | .rdsize _ =>
    rw [compileE.eq_def, hf]
    exact (failW_sound w).step fun _ h => h.elim
termination_by (sizeOf e, 2)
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
  | .mem h b c l xs =>
    rw [compileData.eq_def]
    apply (memBase_sound w env L hL m hm b).step; intro rb ⟨hbo, hbv, hmb, hkb⟩
    split
    · next hlt =>
      apply (memPlaceW_sound w env L hL h rb.1 hbo rb.2.2 hmb (rb.2.1 + c) o l (Or.inr (by omega))).step
      intro r ⟨hpl, hmr, hkr⟩
      apply (compileData_sound w env L hL r.2 hmr (o + l) xs).step; intro rs ⟨hrs, hmemo, hkeys⟩
      apply SlabSound.pure
      refine ⟨fun p => ?_, hmemo, (hkb.trans hkr).trans hkeys⟩
      have hP : (rb.1.elim 0 fun p => (p.1.eval env).toNat) + (rb.2.1 + c) = (b.eval env).toNat + c := by
        omega
      rw [hP] at hpl
      show TrieKeccak.placed w (r.1 ++ rs.1) p ^^^ atB o (List.replicate l 0 ++ xs.cbytes) p =
        atB o (memBytes env h ((b.eval env).toNat + c) l ++ xs.bytes env) p
      rw [placed_append, hpl p, atB_append, atB_append, atB_replicate, List.length_replicate,
        length_memBytes, UInt8.zero_xor, UInt8.xor_assoc, hrs p]
    · exact (failW_sound w).step fun _ h => h.elim
termination_by (sizeOf d, 2)/-- The lowering of the bytes `[a, a + n)` of a byte string as a number, times `256^sh`. -/
theorem compileWin_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (d : Data) (a n sh : Nat) (hn : n + sh ≤ 32) :
    SlabSound w (compileWin L m d a n sh) (WinCompiled w env m d a n sh) := by
  rw [compileWin.eq_def]
  split
  · next h0 =>
    subst h0
    refine SlabSound.pure w _ ⟨⟨rfl, ?_⟩, hm, List.Subset.refl _⟩
    rw [linsVal_litLins, sliceD_zero, show Bytes.toNat [] = 0 from rfl, Nat.zero_mul]
  · next hn0 =>
    match d with
    | .nil =>
      refine SlabSound.pure w _ ⟨⟨rfl, ?_⟩, hm, List.Subset.refl _⟩
      show _ = (Nat.toU256 (Bytes.toNat (Jaune.List.sliceD [] a n 0) * 256 ^ sh)).toNat
      rw [sliceD_past [] a n (by simp), toNat_rep0, Nat.zero_mul, linsVal_litLins]
    | .cons x xs =>
      dsimp only
      have hb : (Data.cons x xs).bytes env = (x.eval env).toBytes ++ xs.bytes env := rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - 32) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by rw [U256.length_toBytes]; omega), U256.length_toBytes]
        exact hr
      · next ha =>
        apply (compileE_sound w env L hL m hm x).step; intro rx hrx
        apply (pieceW_sound w hrx.holds a (min n (32 - a)) (n - min n (32 - a) + sh) (by omega)).step
        intro v hv
        refine (winRest_sound w env L hL rx.2 hrx.memo xs v (n - min n (32 - a)) sh _ hv
          (by rw [length_sliceD]; omega)).weaken fun r ⟨hr, hmr, hkr⟩ => ⟨?_, hmr, hrx.keys.trans hkr⟩
        rw [hb, sliceD_app_take _ _ _ _ (by rw [U256.length_toBytes]; omega), U256.length_toBytes]
        exact hr
    | .part x s l xs =>
      dsimp only
      have hb : (Data.part x s l xs).bytes env =
          Jaune.List.sliceD (x.eval env).toBytes s l 0 ++ xs.bytes env := rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - l) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by rw [length_sliceD]; omega), length_sliceD]
        exact hr
      · next ha =>
        apply (compileE_sound w env L hL m hm x).step; intro rx hrx
        apply (pieceW_sound w hrx.holds (s + a) (min n (l - a)) (n - min n (l - a) + sh) (by omega)).step
        intro v hv
        rw [← sliceD_sliceD _ s l a _ (by omega)] at hv
        refine (winRest_sound w env L hL rx.2 hrx.memo xs v (n - min n (l - a)) sh _ hv
          (by rw [length_sliceD]; omega)).weaken fun r ⟨hr, hmr, hkr⟩ => ⟨?_, hmr, hrx.keys.trans hkr⟩
        rw [hb, sliceD_app_take _ _ _ _ (by rw [length_sliceD]; omega), length_sliceD]
        exact hr
    | .cd b c l xs =>
      dsimp only
      have hb : (Data.cd b c l xs).bytes env =
          Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + c) l 0 ++ xs.bytes env := rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - l) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by rw [length_sliceD]; omega), length_sliceD]
        exact hr
      · next ha =>
        apply (compileE_sound w env L hL m hm b).step; intro rb hrb
        apply (argW_sound w env L hL b hrb.holds rb.2 hrb.memo (c + a)).step; intro m' ⟨hm', hk'⟩
        split
        · next ls hf =>
          have hls : Holds w ls ((Expr.arg b (c + a)).eval env) := hm' _ ls (Inputs.find_mem hf)
          apply (pieceW_sound w hls 0 (min n (l - a)) (n - min n (l - a) + sh) (by omega)).step
          intro v hv
          rw [show (Expr.arg b (c + a)).eval env = Bytes.toU256
              (Jaune.List.sliceD env.ctx.calldata ((b.eval env).toNat + (c + a)) 32 0) from rfl,
            toNat_sliceD_word _ _ _ (by omega), ← Nat.add_assoc,
            ← sliceD_sliceD _ _ l a _ (by omega)] at hv
          refine (winRest_sound w env L hL m' hm' xs v (n - min n (l - a)) sh _ hv
            (by rw [length_sliceD]; omega)).weaken fun r ⟨hr, hmr, hkr⟩ =>
              ⟨?_, hmr, (hrb.keys.trans hk').trans hkr⟩
          rw [hb, sliceD_app_take _ _ _ _ (by rw [length_sliceD]; omega), length_sliceD]
          exact hr
        · exact (failW_sound w).step fun _ h => h.elim
    | .rd j c l xs =>
      dsimp only
      have hb : (Data.rd j c l xs).bytes env = Jaune.List.sliceD (env.rd j) c l 0 ++ xs.bytes env := rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - l) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by rw [length_sliceD]; omega), length_sliceD]
        exact hr
      · next ha =>
        split
        · next ls hf =>
          have hls : Holds w ls ((Expr.word (.rd j (c + a) 32 .nil)).eval env) := hm _ ls (Inputs.find_mem hf)
          apply (pieceW_sound w hls 0 (min n (l - a)) (n - min n (l - a) + sh) (by omega)).step
          intro v hv
          rw [show (Expr.word (.rd j (c + a) 32 .nil)).eval env =
              Bytes.toU256 (Jaune.List.sliceD (env.rd j) (c + a) 32 0) by
                show Bytes.toU256 (Jaune.List.sliceD (env.rd j) (c + a) 32 0 ++ []) = _
                rw [List.append_nil],
            toNat_sliceD_word _ _ _ (by omega), ← sliceD_sliceD _ _ l a _ (by omega)] at hv
          refine (winRest_sound w env L hL m hm xs v (n - min n (l - a)) sh _ hv
            (by rw [length_sliceD]; omega)).weaken fun r ⟨hr, hmr, hkr⟩ => ⟨?_, hmr, hkr⟩
          rw [hb, sliceD_app_take _ _ _ _ (by rw [length_sliceD]; omega), length_sliceD]
          exact hr
        · exact (failW_sound w).step fun _ h => h.elim
    | .lit bs xs =>
      dsimp only
      have hb : (Data.lit bs xs).bytes env = bs ++ xs.bytes env := rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - bs.length) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by omega)]
        exact hr
      · next ha =>
        have hX := num_lt (Jaune.List.sliceD bs a (min n (bs.length - a)) 0) (n - min n (bs.length - a) + sh)
          (by rw [length_sliceD]; omega)
        rw [length_sliceD] at hX
        refine (winRest_sound w env L hL m hm xs _ (n - min n (bs.length - a)) sh
          (Jaune.List.sliceD bs a (min n (bs.length - a)) 0) ⟨rfl, linsVal_litLins w _⟩
          (by rw [length_sliceD]; omega)).weaken fun r ⟨hr, hmr, hkr⟩ => ⟨?_, hmr, hkr⟩
        rw [hb, sliceD_app_take _ _ _ _ (by omega)]
        exact hr
    | .zeros l xs =>
      dsimp only
      have hb : (Data.zeros l xs).bytes env = List.replicate l 0 ++ xs.bytes env := rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - l) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by simp; omega), List.length_replicate]
        exact hr
      · next ha =>
        have e : Jaune.List.sliceD ((Data.zeros l xs).bytes env) a n 0 =
            List.replicate (min n (l - a)) 0 ++ Jaune.List.sliceD (xs.bytes env) 0 (n - min n (l - a)) 0 := by
          rw [hb, sliceD_app_take _ _ _ _ (by simp; omega), List.length_replicate,
            sliceD_replicate0 _ _ _ (by omega)]
        split
        · next hz =>
          refine SlabSound.pure w _ ⟨⟨rfl, ?_⟩, hm, List.Subset.refl _⟩
          rw [linsVal_litLins, e, hz, sliceD_zero, List.append_nil, toNat_rep0, Nat.zero_mul]
        · refine (compileWin_sound w env L hL m hm xs 0 (n - min n (l - a)) sh (by omega)).weaken
            fun r ⟨hr, hmr, hkr⟩ => ⟨?_, hmr, hkr⟩
          rw [e, toNat_app, toNat_rep0, Nat.zero_mul, Nat.zero_add]
          exact hr
    | .mem h b c l xs =>
      dsimp only
      have hb : (Data.mem h b c l xs).bytes env = memBytes env h ((b.eval env).toNat + c) l ++ xs.bytes env :=
        rfl
      split
      · next ha =>
        refine (compileWin_sound w env L hL m hm xs (a - l) n sh hn).weaken fun r hr => ?_
        unfold WinCompiled; rw [hb, sliceD_app_skip _ _ _ _ (by rw [length_memBytes]; omega), length_memBytes]
        exact hr
      · next ha =>
        apply (memBase_sound w env L hL m hm b).step; intro rb ⟨hbo, hbv, hmb, hkb⟩
        split
        · next hlt =>
          apply (memChunkW_sound w env L hL h rb.1 hbo rb.2.2 hmb (rb.2.1 + c + a) (min n (l - a))
            (n - min n (l - a) + sh) (by omega) (by omega)).step
          intro v ⟨hv, hmv, hkv⟩
          have hP : (rb.1.elim 0 fun p => (p.1.eval env).toNat) + (rb.2.1 + c + a) =
              (b.eval env).toNat + c + a := by omega
          rw [hP, ← sliceD_memBytes env h _ a _ l (by omega)] at hv
          refine (winRest_sound w env L hL v.2 hmv xs v.1 (n - min n (l - a)) sh _ hv
            (by rw [length_sliceD]; omega)).weaken fun r ⟨hr, hmr, hkr⟩ =>
              ⟨?_, hmr, (hkb.trans hkv).trans hkr⟩
          rw [hb, sliceD_app_take _ _ _ _ (by rw [length_memBytes]; omega), length_memBytes]
          exact hr
        · exact (failW_sound w).step fun _ h => h.elim
termination_by (sizeOf d, 2)
/-- A piece's number `X`, then the first `r` bytes of `xs`, times `256^sh`. -/
theorem winRest_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (xs : Data) (v : List SlabLin) (r sh : Nat) (X : Bytes)
    (hv : Holds w v (Nat.toU256 (Bytes.toNat X * 256 ^ (r + sh)))) (hX : X.length + r + sh ≤ 32) :
    SlabSound w (winRest L m xs v r sh)
      (Gives w env m (Nat.toU256 (Bytes.toNat (X ++ Jaune.List.sliceD (xs.bytes env) 0 r 0) * 256 ^ sh))) := by
  rw [winRest.eq_def]
  split
  · next h0 =>
    subst h0
    refine SlabSound.pure w _ ⟨?_, hm, List.Subset.refl _⟩
    rw [sliceD_eq_map, List.range_zero, List.map_nil, List.append_nil]
    simpa using hv
  · apply (compileWin_sound w env L hL m hm xs 0 r sh (by omega)).step; intro rs ⟨hrs, hmr, hkr⟩
    have hR := num_lt (Jaune.List.sliceD (xs.bytes env) 0 r 0) sh (by rw [length_sliceD]; omega)
    rw [length_sliceD] at hR
    have hT := mul_add_lt (Bytes.toNat_lt X) hR
    rw [← Nat.pow_add, show X.length + (r + sh) = X.length + r + sh by omega] at hT
    apply (word_add hv hrs hR (Nat.lt_of_lt_of_le hT (pow_le_256 hX))).step
    intro s hs
    refine SlabSound.pure w _ ⟨?_, hmr, hkr⟩
    rw [toNat_app, length_sliceD, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
    exact hs
termination_by (sizeOf xs, 3)
/-- A memory read's base: checked, with a displacement, adding to the base's value. -/
theorem memBase_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (b : Expr) :
    SlabSound w (memBase L m b) (BaseOk w env m b) := by
  rw [memBase.eq_def]
  split
  · next n hn =>
    obtain rfl := Expr.litOf?_some hn
    refine SlabSound.pure w _ ⟨(fun _ _ h => nomatch h), ?_, hm, List.Subset.refl _⟩
    simp only [Option.elim, Nat.zero_add]
    rw [show (Expr.lit n).eval env = n.toU256 from rfl, lit_toNat]
  · apply (compileE_sound w env L hL m hm b).step; intro rb hrb
    apply (checkBaseW_sound w hrb.holds).step; intro _ ⟨h32, h128⟩
    refine SlabSound.pure w _ ⟨fun e bl h => ?_, by simp [Option.elim], hrb.memo, hrb.keys⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hrb.holds, h32, h128⟩
termination_by (sizeOf b, 3)
/-- **A memory word.** At an aligned address the lowering holds, the limbs hold the memory's word
there, given the published entry words (`LoadsHold.mem`). -/
theorem memWordW_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (h : Mem) (a : MAddr) (al : List SlabLin) (ha : a.Ok w env)
    (hal : Holds w al (Nat.toU256 (a.val env))) (hA : a.val env % 32 = 0) :
    SlabSound w (memWordW L m h a al) (Gives w env m (memWord env h (a.val env))) := by
  cases hf : L.findMem h (a.base.map (·.1)) a.disp with
  | some p =>
    obtain ⟨kc, vc⟩ := p
    rw [memWordW.eq_def, hf]
    dsimp only
    obtain ⟨be', d', hmem⟩ := Loads.findMem_mem hf
    obtain ⟨hkl, hvl, hv⟩ := hL.mem h be' d' kc vc hmem
    apply (assertLins_sound w al kc (by rw [hal.1, hkl])).step; intro _ heq
    refine SlabSound.pure w _ ⟨⟨hvl, ?_⟩, hm, List.Subset.refl _⟩
    have hk : linsVal w kc % 32 = 0 := by
      rw [← heq, hal.2, toNat_lit_small (by have := ha.val_lt; omega)]; exact hA
    rw [hv hk, ← heq, hal.2, toNat_lit_small (by have := ha.val_lt; omega)]
  | none =>
  match h with
  | .zero =>
    rw [memWordW.eq_def, hf]
    exact SlabSound.pure w _ ⟨⟨rfl, by rw [linsVal_litLins, memWord_zero]; rfl⟩, hm, List.Subset.refl _⟩
  | .entry b =>
    rw [memWordW.eq_def, hf]
    exact (failW_sound w).step fun _ h => h.elim
  | .copy .. =>
    rw [memWordW.eq_def, hf]
    exact (failW_sound w).step fun _ h => h.elim
  | .write h' c o d =>
    rw [memWordW.eq_def, hf]
    dsimp only
    split
    · next v hu =>
      obtain ⟨rfl, rfl⟩ := unalV?_some hu
      apply (memWordW_sound w env L hL m hm h' a al ha hal hA).step; intro ro ⟨hro, hmo, hko⟩
      apply (compileE_sound w env L hL ro.2 hmo c).step; intro rc hrc
      apply (op2L_sound w env .mod c (.lit 32) hrc.holds ⟨rfl, linsVal_litLins w 32⟩).step; intro rs hrs
      apply (op2L_sound w env .sub c (ualS c) hrc.holds hrs).step; intro ra hra
      apply (checkBaseW_sound w hra).step; intro _ hbase
      apply (compileE_sound w env L hL rc.2 hrc.memo v).step; intro rv hrv
      apply (op2L_sound w env .shl (.lit 3) (ualS c) ⟨rfl, linsVal_litLins w 3⟩ hrs).step; intro r8 hr8
      apply (op2L_sound w env .sub (.lit 256) (ualS8 c) ⟨rfl, linsVal_litLins w 256⟩ hr8).step; intro rr hrr
      apply (shrL_sound w _ _ _ _ hrr hro).step; intro t1 ht1
      apply (shlL_sound w _ _ _ _ hrr ht1).step; intro t2 ht2
      apply (shrL_sound w _ _ _ _ hr8 hrv.holds).step; intro t3 ht3
      apply (addW_holds w ht2 ht3).step; intro m0 hm0
      apply (shlL_sound w _ _ _ _ hrr hrv.holds).step; intro u1 hu1
      apply (shlL_sound w _ _ _ _ hr8 hro).step; intro u2 hu2
      apply (shrL_sound w _ _ _ _ hr8 hu2).step; intro u3 hu3
      apply (addW_holds w hu1 hu3).step; intro m1 hm1
      apply (op2L_sound w env .add (ualA c) (.lit 32) hra ⟨rfl, linsVal_litLins w 32⟩).step; intro a32 ha32
      apply (readThroughW_sound w hal ha32 hm1 hro).step; intro x1 hx1
      apply (readThroughW_sound w hal hra hm0 hx1).step; intro x0 hx0
      refine SlabSound.pure w _ ⟨?_, hrv.memo, hko.trans (hrc.keys.trans hrv.keys)⟩
      rw [memWord_write_unal env h' c v _ hA]
      have hR : ((Expr.op2 .sub (.lit 256) (ualS8 c)).eval env).toNat = 256 - 8 * ((c.eval env).toNat % 32) :=
        ualR_eval env c
      have hS : ((Expr.op2 .shl (.lit 3) (ualS c)).eval env).toNat = 8 * ((c.eval env).toNat % 32) :=
        ualS8_eval env c
      have hAc : ((ualA c).eval env).toNat = (c.eval env).toNat - (c.eval env).toNat % 32 := ualA_eval env c
      have hb128 : ((ualA c).eval env).toNat < 2 ^ 128 := hbase.2
      have hlt := ha.val_lt
      have hAc' : ((Expr.op2 .sub c (ualS c)).eval env).toNat = (c.eval env).toNat - (c.eval env).toNat % 32 :=
        ualA_eval env c
      have e0 : Nat.toU256 (a.val env) = (Expr.op2 .sub c (ualS c)).eval env ↔
          a.val env = (c.eval env).toNat - (c.eval env).toNat % 32 := by
        constructor
        · intro h; have := congrArg U256.toNat h; rwa [toNat_lit_small (by omega), hAc'] at this
        · intro h; apply U256.toNat_inj; rw [toNat_lit_small (by omega), hAc']; exact h
      have e32 : ((Expr.op2 .add (ualA c) (.lit 32)).eval env).toNat =
          (c.eval env).toNat - (c.eval env).toNat % 32 + 32 := by
        show ((ualA c).eval env + Nat.toU256 32).toNat = _
        rw [U256.toNat_add_eq_of_add_no_overflow _ _ (by unfold U256.AddNoOverflow; rw [toNat_lit_small (by decide)]; omega),
          toNat_lit_small (by decide), hAc]
      have e1 : Nat.toU256 (a.val env) = (Expr.op2 .add (ualA c) (.lit 32)).eval env ↔
          a.val env = (c.eval env).toNat - (c.eval env).toNat % 32 + 32 := by
        constructor
        · intro h; have := congrArg U256.toNat h; rwa [toNat_lit_small (by omega), e32] at this
        · intro h; apply U256.toNat_inj; rw [toNat_lit_small (by omega), e32]; exact h
      rw [hR, hS] at hx0
      by_cases h0 : a.val env = (c.eval env).toNat - (c.eval env).toNat % 32
      · rw [if_pos h0]; rw [if_pos (e0.2 h0)] at hx0; exact hx0
      · rw [if_neg h0]; rw [if_neg (fun h => h0 (e0.1 h))] at hx0
        by_cases h1 : a.val env = (c.eval env).toNat - (c.eval env).toNat % 32 + 32
        · rw [if_pos h1]; rw [if_pos (e1.2 h1)] at hx0; exact hx0
        · rw [if_neg h1]; rw [if_neg (fun h => h1 (e1.1 h))] at hx0; exact hx0
    · split
      · next hw =>
        rw [memWord_write_miss env h' c o d a ha hA (winHit_miss hw)]
        exact memWordW_sound w env L hL m hm h' a al ha hal hA
      · next k hw =>
        rw [memWord_write_cover env h' c o d a ha hA k (winHit_cover hw)]
        exact compileWin_sound w env L hL m hm d _ 32 0 (by omega)
      · next hw =>
        apply (memWordW_sound w env L hL m hm h' a al ha hal hA).step; intro ro ⟨hro, hmo, hko⟩
        apply (memBase_sound w env L hL ro.2 hmo c).step; intro rc ⟨hbo, hbv, hmc, hkc⟩
        split
        · next hlt =>
          have hW0 : ((rc.1.elim 0 fun p => (p.1.eval env).toNat) + 32 * ((rc.2.1 + o) / 32)) % 32 = 0 := by
            cases hb : rc.1 with
            | none => simp only [Option.elim]; omega
            | some p =>
              obtain ⟨e, bl⟩ := p
              have := (hbo e bl hb).2.1
              simp only [Option.elim]; omega
          refine (memWinsW_sound w env L hL rc.2.2 hmc d ro.1 _ a al ha hal rc.1 hbo
            (32 * ((rc.2.1 + o) / 32)) ((rc.2.1 + o) % 32) (by omega) hro
            (List.range (winCount ((rc.2.1 + o) % 32) d.size)) (fun k hk => by
              have := List.mem_range.mp hk; unfold winCount at this; omega) ro.1 _ hro).weaken
            fun r ⟨hr, hmr, hkr⟩ => ⟨?_, hmr, (hko.trans hkc).trans hkr⟩
          rw [memWord_write env h' c o d _ ((rc.2.1 + o) % 32) _ (by omega) (by omega) hW0 hA]
          exact hr
        · exact (failW_sound w).step fun _ h => h.elim
termination_by (sizeOf h, 0)
/-- Over a write's window words `ks`: the merge for the window word the address is, else `v`. -/
theorem memWinsW_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (m : Memo) (hm : MemoHold w env m) (d : Data) (old : List SlabLin) (x : U256) (a : MAddr)
    (al : List SlabLin) (ha : a.Ok w env) (hal : Holds w al (Nat.toU256 (a.val env)))
    (wb : Option (Expr × List SlabLin))
    (hwb : ∀ e bl, wb = some (e, bl) →
      Holds w bl (e.eval env) ∧ (e.eval env).toNat % 32 = 0 ∧ (e.eval env).toNat < 2 ^ 128)
    (wd0 s : Nat) (hs32 : s < 32) (hold : Holds w old x) (ks : List Nat) (hks : ∀ k ∈ ks, wd0 + 32 * k < 2 ^ 128)
    (acc : List SlabLin) (v : U256) (hacc : Holds w acc v) :
    SlabSound w (memWinsW L m d old a al wb wd0 s ks acc)
      (Gives w env m (winFold (a.val env) ((wb.elim 0 fun p => (p.1.eval env).toNat) + wd0)
        (winMerge env d s x) ks v)) := by
  match ks with
  | [] =>
    rw [memWinsW.eq_def]
    exact SlabSound.pure w _ ⟨hacc, hm, List.Subset.refl _⟩
  | k :: ks =>
    have hWok : MAddr.Ok w env ⟨wb, wd0 + 32 * k⟩ := ⟨hwb, hks k List.mem_cons_self⟩
    have hWval : MAddr.val env ⟨wb, wd0 + 32 * k⟩ = (wb.elim 0 fun p => (p.1.eval env).toNat) + wd0 + 32 * k := by
      simp only [MAddr.val]; omega
    have hks' : ∀ k' ∈ ks, wd0 + 32 * k' < 2 ^ 128 := fun k' h => hks k' (List.mem_cons_of_mem _ h)
    rw [memWinsW.eq_def]
    simp only [winFold]
    cases hs : a.same? ⟨wb, wd0 + 32 * k⟩ with
    | some r =>
      have hr := MAddr.same?_some hs env
      rw [hWval] at hr
      cases r with
      | false =>
        dsimp only
        have hne : ¬ a.val env = (wb.elim 0 fun p => (p.1.eval env).toNat) + wd0 + 32 * k := by
          intro he; rw [he] at hr; simp at hr
        rw [if_neg hne]
        exact memWinsW_sound w env L hL m hm d old x a al ha hal wb hwb wd0 s hs32 hold ks hks' acc v hacc
      | true =>
        dsimp only
        have heq : a.val env = (wb.elim 0 fun p => (p.1.eval env).toNat) + wd0 + 32 * k := by
          have := hr.symm; simpa using this
        rw [if_pos heq]
        apply (compileWin_sound w env L hL m hm d _ _ _ (by unfold winHi winLo; split <;> omega)).step
        intro rw ⟨hrw, hmw, hkw⟩
        apply (mergeW_sound w hold hrw (length_sliceD _ _ _) (by unfold winHi winLo; split <;> omega)
          (by unfold winHi; omega)).step
        intro mg hmg
        refine (memWinsW_sound w env L hL rw.2 hmw d old x a al ha hal wb hwb wd0 s hs32 hold ks hks' mg _ hmg).weaken
          fun r ⟨h1, h2, h3⟩ => ⟨h1, h2, hkw.trans h3⟩
    | none =>
      dsimp only
      apply (compileWin_sound w env L hL m hm d _ _ _ (by unfold winHi winLo; split <;> omega)).step
      intro rw ⟨hrw, hmw, hkw⟩
      apply (mergeW_sound w hold hrw (length_sliceD _ _ _) (by unfold winHi winLo; split <;> omega)
        (by unfold winHi; omega)).step
      intro mg hmg
      apply (addrW_sound w env _ hWok).step; intro wl hwl
      apply (readThroughW_sound w hal hwl hmg hacc).step; intro acc' hacc'
      have hiff := toU256_inj_small (x := a.val env) (y := MAddr.val env ⟨wb, wd0 + 32 * k⟩)
        (by have := ha.val_lt; omega) (by have := hWok.val_lt; omega)
      have hacc2 : Holds w acc' (if a.val env = (wb.elim 0 fun p => (p.1.eval env).toNat) + wd0 + 32 * k then
          winMerge env d s x k else v) := by
        by_cases hh : a.val env = (wb.elim 0 fun p => (p.1.eval env).toNat) + wd0 + 32 * k
        · rw [if_pos hh]; rw [if_pos (hiff.mpr (hh.trans hWval.symm))] at hacc'; exact hacc'
        · rw [if_neg hh]; rw [if_neg (fun h' => hh ((hiff.mp h').trans hWval))] at hacc'; exact hacc'
      exact (memWinsW_sound w env L hL rw.2 hmw d old x a al ha hal wb hwb wd0 s hs32 hold ks hks' acc' _ hacc2).weaken
        fun r ⟨h1, h2, h3⟩ => ⟨h1, h2, hkw.trans h3⟩
termination_by (sizeOf d, 4 + ks.length)
/-- The `t ≤ 32` bytes of memory from a checked base plus `c`, times `256^sh`. -/
theorem memChunkW_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (h : Mem) (bo : Option (Expr × List SlabLin))
    (hbo : ∀ e bl, bo = some (e, bl) →
      Holds w bl (e.eval env) ∧ (e.eval env).toNat % 32 = 0 ∧ (e.eval env).toNat < 2 ^ 128)
    (m : Memo) (hm : MemoHold w env m) (c t sh : Nat) (hc : c < 2 ^ 127) (ht : t + sh ≤ 32) :
    SlabSound w (memChunkW L m h bo c t sh)
      (Gives w env m (Nat.toU256 (Bytes.toNat
        (memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c) t) * 256 ^ sh))) := by
  have hOk0 : MAddr.Ok w env ⟨bo, 32 * (c / 32)⟩ := ⟨hbo, by show 32 * (c / 32) < 2 ^ 128; omega⟩
  have hOk1 : MAddr.Ok w env ⟨bo, 32 * (c / 32) + 32⟩ := ⟨hbo, by show 32 * (c / 32) + 32 < 2 ^ 128; omega⟩
  have hv0 : MAddr.val env ⟨bo, 32 * (c / 32)⟩ = (bo.elim 0 fun p => (p.1.eval env).toNat) + 32 * (c / 32) := rfl
  have hv1 : MAddr.val env ⟨bo, 32 * (c / 32) + 32⟩ =
      (bo.elim 0 fun p => (p.1.eval env).toNat) + 32 * (c / 32) + 32 := by simp only [MAddr.val]; omega
  have hm0 := hOk0.val_mod (by show 32 * (c / 32) % 32 = 0; omega)
  have hm1 := hOk1.val_mod (by show (32 * (c / 32) + 32) % 32 = 0; omega)
  have hsplit := memBytes_two env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + 32 * (c / 32)) (c % 32) t
    (by omega) (by omega)
  rw [show (bo.elim 0 fun p => (p.1.eval env).toNat) + 32 * (c / 32) + c % 32 =
    (bo.elim 0 fun p => (p.1.eval env).toNat) + c by omega] at hsplit
  rw [memChunkW.eq_def]
  apply (addrW_sound w env _ hOk0).step; intro a0 ha0
  apply (memWordW_sound w env L hL m hm h _ a0 hOk0 ha0 hm0).step; intro w0 ⟨hw0, hmw0, hkw0⟩
  rw [hv0] at hw0
  apply (pieceW_sound w hw0 (c % 32) (min t (32 - c % 32)) (t - min t (32 - c % 32) + sh) (by omega)).step
  intro p0 hp0
  split
  · next h1 =>
    refine SlabSound.pure w _ ⟨?_, hmw0, hkw0⟩
    rw [hsplit, h1, sliceD_zero, List.append_nil]
    rw [h1, Nat.zero_add] at hp0
    exact hp0
  · next h1 =>
    apply (addrW_sound w env _ hOk1).step; intro a1 ha1
    apply (memWordW_sound w env L hL w0.2 hmw0 h _ a1 hOk1 ha1 hm1).step; intro w1 ⟨hw1, hmw1, hkw1⟩
    rw [hv1] at hw1
    apply (pieceW_sound w hw1 0 (t - min t (32 - c % 32)) sh (by omega)).step; intro p1 hp1
    have hR := num_lt (Jaune.List.sliceD (memWord env h ((bo.elim 0 fun p => (p.1.eval env).toNat) +
      32 * (c / 32) + 32)).toBytes 0 (t - min t (32 - c % 32)) 0) sh (by rw [length_sliceD]; omega)
    rw [length_sliceD] at hR
    have hT := num_lt (memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c) t) sh
      (by rw [length_memBytes]; omega)
    rw [length_memBytes] at hT
    rw [hsplit, toNat_app, length_sliceD, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add] at hT
    apply (word_add hp0 hp1 hR (Nat.lt_of_lt_of_le hT (pow_le_256 (by omega)))).step; intro r hr
    refine SlabSound.pure w _ ⟨?_, hmw1, hkw0.trans hkw1⟩
    rw [hsplit, toNat_app, length_sliceD, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
    exact hr
termination_by (sizeOf h, 1)
/-- The `l` bytes of memory from a checked base plus `c`, placed from byte `o`. -/
theorem memPlaceW_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L)
    (h : Mem) (bo : Option (Expr × List SlabLin))
    (hbo : ∀ e bl, bo = some (e, bl) →
      Holds w bl (e.eval env) ∧ (e.eval env).toNat % 32 = 0 ∧ (e.eval env).toNat < 2 ^ 128)
    (m : Memo) (hm : MemoHold w env m) (c o l : Nat) (hcl : l = 0 ∨ c + l < 2 ^ 127) :
    SlabSound w (memPlaceW L m h bo c o l) (fun r =>
      (∀ p, TrieKeccak.placed w r.1 p =
        atB o (memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c) l) p) ∧
      MemoHold w env r.2 ∧ m.keys ⊆ r.2.keys) := by
  rw [memPlaceW.eq_def]
  split
  · next h0 =>
    subst h0
    exact SlabSound.pure w _ ⟨fun p => by simp [memBytes, placed_nil, atB_nil], hm, List.Subset.refl _⟩
  · next h0 =>
    have hc : c + l < 2 ^ 127 := hcl.resolve_left h0
    apply (memChunkW_sound w env L hL h bo hbo m hm c (min l 32) (32 - min l 32) (by omega) (by omega)).step
    intro r ⟨hr, hmr, hkr⟩
    apply (placePieceW_sound w o hr 0 (min l 32) (by omega)).step; intro p hp
    have htop := sliceD_toBytes_top (memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c) (min l 32))
      (by rw [length_memBytes]; omega)
    rw [length_memBytes] at htop
    apply (memPlaceW_sound w env L hL h bo hbo r.2 hmr (c + 32) (o + 32) (l - min l 32)
      (by by_cases hl : l ≤ 32
          · left; omega
          · right; omega)).step
    intro rs ⟨hrs, hmrs, hkrs⟩
    refine SlabSound.pure w _ ⟨fun q => ?_, hmrs, hkr.trans hkrs⟩
    have e : memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c) l =
        memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c) (min l 32) ++
          memBytes env h ((bo.elim 0 fun p => (p.1.eval env).toNat) + c + min l 32) (l - min l 32) := by
      rw [← memBytes_add]; congr 1; omega
    rw [placed_append, hp q, htop, hrs q, e, atB_append, length_memBytes]
    by_cases hl : l ≤ 32
    · rw [show l - min l 32 = 0 by omega]
      simp [memBytes, atB_nil]
    · rw [show min l 32 = 32 by omega, Nat.add_assoc]
termination_by (sizeOf h, 2 + l)
end
/-! ## Public words -/

theorem op1L_noPub (o : Op1) (a : Expr) (x : List SlabLin) : NoPub (op1L o a x) := by
  cases o with
  | iszero =>
    simp only [op1L]; split
    · exact NoPub.pure _
    · exact NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _
  | not => exact NoPub.pure _
  | clz => exact NoPub.of (fun s => by simp [op1L, clzL])
  | blobhash | blockhash => exact NoPub.bind failW_noPub fun _ => NoPub.pure _

theorem op2L_noPub (o : Op2) (a b : Expr) (x y : List SlabLin) : NoPub (op2L o a b x y) := by
  cases o <;> simp only [op2L]
  case add => exact noH_noPub (NoPub.of (addW_pubIoRev _ _))
  case sub | lt | gt =>
    exact noH_noPub (NoPub.bind (NoPub.of (subW_pubIoRev _ _)) fun _ => NoPub.pure _)
  case eq =>
    exact noH_noPub (by
      split
      · exact NoPub.pure _
      · exact NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _)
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
        NoPub.bind (op1L_noPub _ _ _) fun _ => NoPub.pure _
    · split
      · next x y sw hc =>
        have := chkMul?_size hc
        exact NoPub.bind (compileE_noPub L m x) fun rx =>
          NoPub.bind (compileE_noPub L rx.2 y) fun ry =>
          NoPub.bind (NoPub.of (chkMulL_pubIoRev _ _)) fun _ => NoPub.pure _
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
      · next h b hu =>
        obtain ⟨hsb, hsh⟩ := Data.unalWord?_size hu
        exact NoPub.bind (compileE_noPub L m _) fun rb =>
          NoPub.bind (op2L_noPub _ _ _ _ _) fun rs => NoPub.bind (op2L_noPub _ _ _ _ _) fun ra =>
          NoPub.bind (NoPub.of (checkBaseW_pubIoRev _)) fun _ =>
          NoPub.bind (NoPub.of (addrW_pubIoRev _)) fun a0 => NoPub.bind (memWordW_noPub L _ h _ a0) fun w0 =>
          NoPub.bind (NoPub.of (addrW_pubIoRev _)) fun a1 => NoPub.bind (memWordW_noPub L _ h _ a1) fun w1 =>
          NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.bind (op2L_noPub _ _ _ _ _) fun _ =>
          NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.bind (op2L_noPub _ _ _ _ _) fun _ =>
          NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.pure _
      · split
        · exact NoPub.bind (compileWin_noPub L m _ _ _ _) fun _ => NoPub.pure _
        · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub L m _) fun rb => NoPub.bind (argW_noPub _ _ _ _ _) fun _ => by
        split
        · exact NoPub.pure _
        · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · split
      · exact NoPub.bind (compileE_noPub L m _) fun rx =>
          NoPub.bind (compileE_noPub L rx.2 _) fun _ =>
          NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ =>
          NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => NoPub.pure _
      · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by (sizeOf e, 2)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf; subst_vars; apply Prod.Lex.left; simp only [Expr.op2.sizeOf_spec]; omega)
    | (simp_wf; subst_vars; apply Prod.Lex.left; simp only [Expr.word.sizeOf_spec]; omega)
    | (apply Prod.Lex.left; simp only [Expr.word.sizeOf_spec]; omega)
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
  · exact NoPub.bind (memBase_noPub L m _) fun rb => by
      split
      · exact NoPub.bind (memPlaceW_noPub L _ _ _ _ _ _) fun r =>
          NoPub.bind (compileData_noPub L r.2 _ _) fun _ => NoPub.pure _
      · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by (sizeOf d, 2)
theorem compileWin_noPub (L : Loads) (m : Memo) (d : Data) (a n sh : Nat) :
    NoPub (compileWin L m d a n sh) := by
  rw [compileWin.eq_def]
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.pure _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · exact NoPub.bind (compileE_noPub L m _) fun rx =>
          NoPub.bind (pieceW_noPub _ _ _ _) fun _ => winRest_noPub L _ _ _ _ _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · exact NoPub.bind (compileE_noPub L m _) fun rx =>
          NoPub.bind (pieceW_noPub _ _ _ _) fun _ => winRest_noPub L _ _ _ _ _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · exact NoPub.bind (compileE_noPub L m _) fun rb => NoPub.bind (argW_noPub _ _ _ _ _) fun m' => by
          split
          · exact NoPub.bind (pieceW_noPub _ _ _ _) fun _ => winRest_noPub L _ _ _ _ _
          · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · split
        · exact NoPub.bind (pieceW_noPub _ _ _ _) fun _ => winRest_noPub L _ _ _ _ _
        · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · exact winRest_noPub L _ _ _ _ _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · split
        · exact NoPub.pure _
        · exact compileWin_noPub L m _ _ _ _
    · split
      · exact compileWin_noPub L m _ _ _ _
      · exact NoPub.bind (memBase_noPub L m _) fun rb => by
          split
          · exact NoPub.bind (memChunkW_noPub L _ _ _ _ _ _) fun v => winRest_noPub L _ _ _ _ _
          · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by (sizeOf d, 2)
theorem winRest_noPub (L : Loads) (m : Memo) (xs : Data) (v : List SlabLin) (r sh : Nat) :
    NoPub (winRest L m xs v r sh) := by
  rw [winRest.eq_def]
  split
  · exact NoPub.pure _
  · exact NoPub.bind (compileWin_noPub L m _ _ _ _) fun _ =>
      NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
termination_by (sizeOf xs, 3)
theorem memBase_noPub (L : Loads) (m : Memo) (b : Expr) : NoPub (memBase L m b) := by
  rw [memBase.eq_def]
  split
  · exact NoPub.pure _
  · exact NoPub.bind (compileE_noPub L m _) fun _ =>
      NoPub.bind (NoPub.of (checkBaseW_pubIoRev _)) fun _ => NoPub.pure _
termination_by (sizeOf b, 3)
theorem memWordW_noPub (L : Loads) (m : Memo) (h : Mem) (a : MAddr) (al : List SlabLin) :
    NoPub (memWordW L m h a al) := by
  cases hf : L.findMem h (a.base.map (·.1)) a.disp with
  | some p =>
    rw [memWordW.eq_def, hf]
    exact NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => NoPub.pure _
  | none =>
  match h with
  | .zero => rw [memWordW.eq_def, hf]; exact NoPub.pure _
  | .entry b =>
    rw [memWordW.eq_def, hf]
    exact NoPub.bind failW_noPub fun _ => NoPub.pure _
  | .copy .. =>
    rw [memWordW.eq_def, hf]
    exact NoPub.bind failW_noPub fun _ => NoPub.pure _
  | .write h' c o d =>
    rw [memWordW.eq_def, hf]
    dsimp only
    split
    · next v hu =>
      have := unalV?_size hu
      exact NoPub.bind (memWordW_noPub L m h' a al) fun ro => NoPub.bind (compileE_noPub L _ c) fun rc =>
        NoPub.bind (op2L_noPub _ _ _ _ _) fun rs => NoPub.bind (op2L_noPub _ _ _ _ _) fun ra =>
        NoPub.bind (NoPub.of (checkBaseW_pubIoRev _)) fun _ => NoPub.bind (compileE_noPub L _ v) fun rv =>
        NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.bind (op2L_noPub _ _ _ _ _) fun _ =>
        NoPub.bind (NoPub.of (shrL_pubIoRev _ _)) fun _ => NoPub.bind (NoPub.of (shlL_pubIoRev _ _)) fun _ =>
        NoPub.bind (NoPub.of (shrL_pubIoRev _ _)) fun _ => NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ =>
        NoPub.bind (NoPub.of (shlL_pubIoRev _ _)) fun _ => NoPub.bind (NoPub.of (shlL_pubIoRev _ _)) fun _ =>
        NoPub.bind (NoPub.of (shrL_pubIoRev _ _)) fun _ => NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ =>
        NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.bind (readThroughW_noPub _ _ _ _) fun _ =>
        NoPub.bind (readThroughW_noPub _ _ _ _) fun _ => NoPub.pure _
    · split
      · exact memWordW_noPub L m h' a al
      · exact compileWin_noPub L m d _ _ _
      · exact NoPub.bind (memWordW_noPub L m h' a al) fun ro => NoPub.bind (memBase_noPub L _ c) fun rc => by
          split
          · exact memWinsW_noPub L _ d _ a al _ _ _ _ _
          · exact NoPub.bind failW_noPub fun _ => NoPub.pure _
termination_by (sizeOf h, 0)
theorem memWinsW_noPub (L : Loads) (m : Memo) (d : Data) (old : List SlabLin) (a : MAddr)
    (al : List SlabLin) (wb : Option (Expr × List SlabLin)) (wd0 s : Nat) (ks : List Nat)
    (acc : List SlabLin) : NoPub (memWinsW L m d old a al wb wd0 s ks acc) := by
  match ks with
  | [] => rw [memWinsW.eq_def]; exact NoPub.pure _
  | k :: ks =>
    rw [memWinsW.eq_def]
    dsimp only
    split
    · exact memWinsW_noPub L m d old a al wb wd0 s ks acc
    · refine NoPub.bind (compileWin_noPub L m d _ _ _) fun rw => NoPub.bind (mergeW_noPub _ _ _ _) fun mg => ?_
      split
      · exact NoPub.bind (NoPub.pure _) fun acc' => memWinsW_noPub L rw.2 d old a al wb wd0 s ks acc'
      · exact NoPub.bind (NoPub.of (addrW_pubIoRev _)) fun _ => NoPub.bind (readThroughW_noPub _ _ _ _)
          fun acc' => memWinsW_noPub L rw.2 d old a al wb wd0 s ks acc'
termination_by (sizeOf d, 4 + ks.length)
theorem memChunkW_noPub (L : Loads) (m : Memo) (h : Mem) (bo : Option (Expr × List SlabLin))
    (c t sh : Nat) : NoPub (memChunkW L m h bo c t sh) := by
  rw [memChunkW.eq_def]
  refine NoPub.bind (NoPub.of (addrW_pubIoRev _)) fun a0 => NoPub.bind (memWordW_noPub L m h _ a0) fun w0 =>
    NoPub.bind (pieceW_noPub _ _ _ _) fun p0 => ?_
  split
  · exact NoPub.pure _
  · exact NoPub.bind (NoPub.of (addrW_pubIoRev _)) fun a1 => NoPub.bind (memWordW_noPub L _ h _ a1) fun w1 =>
      NoPub.bind (pieceW_noPub _ _ _ _) fun _ => NoPub.bind (NoPub.of (addW_pubIoRev _ _)) fun _ => NoPub.pure _
termination_by (sizeOf h, 1)
theorem memPlaceW_noPub (L : Loads) (m : Memo) (h : Mem) (bo : Option (Expr × List SlabLin))
    (c o l : Nat) : NoPub (memPlaceW L m h bo c o l) := by
  rw [memPlaceW.eq_def]
  split
  · exact NoPub.pure _
  · exact NoPub.bind (memChunkW_noPub L m h bo c _ _) fun r => NoPub.bind (placePieceW_noPub _ _ _ _) fun _ =>
      NoPub.bind (memPlaceW_noPub L r.2 h bo (c + 32) (o + 32) _) fun _ => NoPub.pure _
termination_by (sizeOf h, 2 + l)
end

#assert_std_axioms compileE_sound compileData_sound compileWin_sound memWordW_sound memWinsW_sound
  memChunkW_sound memPlaceW_sound compileE_noPub

end Dreggference.Evm.Sym
