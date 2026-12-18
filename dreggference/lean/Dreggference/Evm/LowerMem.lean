-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerBytes
import Dreggference.Evm.LowerKeccak
import Dreggference.Evm.LowerBits

/-!
# Memory words for the lowering

The lowering (`LowerExpr`) reads a frame's memory a 32-byte word at a time, at addresses that are
multiples of 32: the form of the read/write table, which is keyed by aligned words. This module
holds what that needs below the lowering's own recursion:

* `memBytes env h p t`, `memWord env h p`: the `t` bytes, and the word, of the symbolic memory `h`
  from byte `p` on, in an environment.
* `MAddr`: an address the lowering holds, a computed base word (its expression and its limbs) or
  base zero, plus a literal displacement; `addrW` its limbs; `MAddr.same?` decides two addresses
  equal or different from their form alone where it can.
* `checkBaseW`: the rows that make a computed base usable as an address: a multiple of 32 below
  `2^128` (three AND rows). An execution whose base is not is no witness of the circuit: the
  template's variant is the aligned one.
* `mergeW`: the word after a write over part of it, from the word before and the written bytes.
* `memBytes_write_hit`, `memBytes_write_miss`, `winFold_range`: the word at an aligned address of a
  memory written at `W0 + s` is the merge for the write's window word it is, and the word beneath
  where it is none of them.
* `winHit`, `memWord_write_miss`, `memWord_write_cover`: a write whose window words the address
  forms decide different from the read word is passed over, and one that fills the word decided
  equal to it is the word, whatever lies beneath: the lowering then lowers neither the write's base
  nor the writes under it.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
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
    | x, y => decEq x y
end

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

/-- The number of writes a memory is over its root. -/
def Mem.depth : Mem → Nat
  | .write h _ _ _ => h.depth + 1
  | _ => 0

/-! ## Words of a symbolic memory -/

/-- The `t` bytes of the memory `h` from byte `p` on. -/
def memBytes (env : Env) (h : Mem) (p t : Nat) : Bytes := (List.range t).map fun k => h.byte env (p + k)

/-- The 32 bytes of the memory `h` from byte `p` on, as a word. -/
def memWord (env : Env) (h : Mem) (p : Nat) : U256 := Bytes.toU256 (memBytes env h p 32)

theorem length_memBytes (env : Env) (h : Mem) (p t : Nat) : (memBytes env h p t).length = t := by
  simp [memBytes]

theorem memBytes_add (env : Env) (h : Mem) (p t t' : Nat) :
    memBytes env h p (t + t') = memBytes env h p t ++ memBytes env h (p + t) t' := by
  simp only [memBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, Nat.add_assoc]

theorem toBytes_memWord (env : Env) (h : Mem) (p : Nat) :
    (memWord env h p).toBytes = memBytes env h p 32 :=
  toBytes_toU256 _ (length_memBytes env h p 32)

theorem sliceD_memBytes (env : Env) (h : Mem) (p s t n : Nat) (hst : s + t ≤ n) :
    Jaune.List.sliceD (memBytes env h p n) s t 0 = memBytes env h (p + s) t := by
  rw [sliceD_eq_map]
  unfold memBytes
  apply List.map_congr_left
  intro k hk
  have hk' : s + k < n := by have := List.mem_range.mp hk; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk',
    Option.map_some, Option.getD_some, Nat.add_assoc]

/-! ## Addresses -/

/-- An address the lowering holds: a computed base word (its expression and its limbs), or `none`
for base zero, plus a literal displacement. -/
structure MAddr where
  base : Option (Expr × List SlabLin)
  disp : Nat

/-- The address's value in an environment. -/
def MAddr.val (env : Env) (a : MAddr) : Nat := (a.base.elim 0 fun p => (p.1.eval env).toNat) + a.disp

/-- What the lowering knows of an address it holds: the base's limbs hold the base's value, which
is a multiple of 32 below `2^128` (`checkBaseW` where the base was lowered), and the
displacement is below `2^128`. -/
structure MAddr.Ok (w : Nat → BitVec 64) (env : Env) (a : MAddr) : Prop where
  base : ∀ e bl, a.base = some (e, bl) →
    Holds w bl (e.eval env) ∧ (e.eval env).toNat % 32 = 0 ∧ (e.eval env).toNat < 2 ^ 128
  disp : a.disp < 2 ^ 128

theorem MAddr.Ok.val_lt {w : Nat → BitVec 64} {env : Env} {a : MAddr} (ha : a.Ok w env) :
    a.val env < 2 ^ 129 := by
  have hd := ha.disp
  unfold MAddr.val
  cases hb : a.base with
  | none => simp only [Option.elim]; omega
  | some p =>
    obtain ⟨e, bl⟩ := p
    have := (ha.base e bl hb).2.2
    simp only [Option.elim]; omega

/-- An address whose base is a multiple of 32 and whose displacement is one is one. -/
theorem MAddr.Ok.val_mod {w : Nat → BitVec 64} {env : Env} {a : MAddr} (ha : a.Ok w env)
    (hd : a.disp % 32 = 0) : a.val env % 32 = 0 := by
  unfold MAddr.val
  cases hb : a.base with
  | none => simp only [Option.elim]; omega
  | some p =>
    obtain ⟨e, bl⟩ := p
    have := (ha.base e bl hb).2.1
    simp only [Option.elim]; omega

/-- The limbs of an address. -/
def addrW (a : MAddr) : SlabM (List SlabLin) :=
  match a.base with
  | none => pure (litLins a.disp)
  | some (_, bl) => if a.disp = 0 then pure bl else addW bl (litLins a.disp)

@[simp] theorem addrW_pubIoRev (a : MAddr) (s : SlabSt) : ((addrW a).run s).2.pubIoRev = s.pubIoRev := by
  unfold addrW; split
  · rfl
  · split
    · rfl
    · simp

theorem addrW_sound (w : Nat → BitVec 64) (env : Env) (a : MAddr) (ha : a.Ok w env) :
    SlabSound w (addrW a) (fun r => Holds w r (Nat.toU256 (a.val env))) := by
  have hlt := ha.val_lt
  have hv : (Nat.toU256 (a.val env)).toNat = a.val env := toNat_lit_small (by omega)
  unfold addrW
  split
  · next hb =>
    refine SlabSound.pure w _ ⟨rfl, ?_⟩
    rw [linsVal_litLins, hv, toNat_lit_small (by have := ha.disp; omega)]
    simp [MAddr.val, hb, Option.elim]
  · next e bl hb =>
    obtain ⟨hbl, _, hblt⟩ := ha.base e bl hb
    split
    · next h0 =>
      refine SlabSound.pure w _ ⟨hbl.1, ?_⟩
      rw [hbl.2, hv]; simp [MAddr.val, hb, Option.elim, h0]
    · refine (addW_sound w bl (litLins a.disp) (by rw [hbl.1]; rfl)).weaken fun r ⟨hl, hr⟩ =>
        ⟨by rw [hl, hbl.1], ?_⟩
      have hd := ha.disp
      rw [hr, hbl.1, hbl.2, linsVal_litLins, toNat_lit_small (by omega), hv]
      simp only [MAddr.val, hb, Option.elim]
      exact Nat.mod_eq_of_lt (by omega)

/-- Whether two addresses are equal, decided from their form: both of base zero, or of the same
base expression, compare their displacements. -/
def MAddr.same? (a b : MAddr) : Option Bool :=
  match a.base, b.base with
  | none, none => some (a.disp == b.disp)
  | some (x, _), some (y, _) => if x.beqP y then some (a.disp == b.disp) else none
  | _, _ => none

theorem MAddr.same?_some {a b : MAddr} {r : Bool} (h : a.same? b = some r) (env : Env) :
    r = decide (a.val env = b.val env) := by
  unfold MAddr.same? at h
  unfold MAddr.val
  split at h
  · next ha hb =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [ha, hb, Option.elim]
    by_cases hd : a.disp = b.disp <;> simp [hd]
  · next x _ y _ ha hb =>
    split at h
    · next hxy =>
      rw [Expr.beqP_eq, decide_eq_true_eq] at hxy
      subst hxy
      simp only [Option.some.injEq] at h
      subst h
      simp only [ha, hb, Option.elim]
      by_cases hd : a.disp = b.disp <;> simp [hd]
    · cases h
  · cases h

/-! ## A computed base as an address -/

/-- The rows that make a computed base usable as an address: its low five bits are zero and its
two high limbs are zero. -/
def checkBaseW (bl : List SlabLin) : SlabM Unit :=
  match bl with
  | [l0, _, l2, l3] =>
    emitRows [⟨l0, SlabLin.const 31#64, SlabLin.zero⟩, SlabAndRow.eqLin l2 SlabLin.zero,
      SlabAndRow.eqLin l3 SlabLin.zero]
  | _ => emitRow ⟨SlabLin.zero, SlabLin.zero, SlabLin.const 1#64⟩

@[simp] theorem checkBaseW_pubIoRev (bl : List SlabLin) (s : SlabSt) :
    ((checkBaseW bl).run s).2.pubIoRev = s.pubIoRev := by
  unfold checkBaseW; split <;> rfl

theorem checkBaseW_sound (w : Nat → BitVec 64) {bl : List SlabLin} {x : U256} (hx : Holds w bl x) :
    SlabSound w (checkBaseW bl) (fun _ => x.toNat % 32 = 0 ∧ x.toNat < 2 ^ 128) := by
  match bl, hx with
  | [l0, l1, l2, l3], hx =>
    unfold checkBaseW
    refine (emitRows_sound w _).weaken fun _ h => ?_
    have r0 := h _ List.mem_cons_self
    have r2 := (eqLin_sat_iff w _ _).1 (h (SlabAndRow.eqLin l2 SlabLin.zero) (by simp))
    have r3 := (eqLin_sat_iff w _ _).1 (h (SlabAndRow.eqLin l3 SlabLin.zero) (by simp))
    simp only [SlabAndRow.Sat, eval_const, eval_zero, BitVec.xor_zero] at r0
    rw [eval_zero] at r2 r3
    have h31 : (l0.eval w).toNat % 32 = 0 := by
      have e := congrArg BitVec.toNat r0
      rw [BitVec.toNat_and, show (31#64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at e
      simpa using e
    have hv := hx.2
    simp only [linsVal, r2, r3, BitVec.toNat_zero] at hv
    have := (l1.eval w).isLt
    constructor <;> omega

/-! ## A word after a write over part of it -/

/-- The word `x` with its bytes `[lo, hi)` replaced by `D`. -/
def mergeVal (x : U256) (D : Bytes) (lo hi : Nat) : U256 :=
  Bytes.toU256 (Jaune.List.sliceD x.toBytes 0 lo 0 ++ D ++ Jaune.List.sliceD x.toBytes hi (32 - hi) 0)

theorem word_add {w : Nat → BitVec 64} {v r : List SlabLin} {P R : Nat} {m : Nat}
    (hv : Holds w v (Nat.toU256 (P * 256 ^ m))) (hr : Holds w r (Nat.toU256 R))
    (hR : R < 256 ^ m) (hlt : P * 256 ^ m + R < 2 ^ 256) :
    SlabSound w (addW v r) (fun s => Holds w s (Nat.toU256 (P * 256 ^ m + R))) := by
  refine (addW_sound w v r (by rw [hv.1, hr.1])).weaken fun s ⟨hl, hs⟩ => ⟨by rw [hl, hv.1], ?_⟩
  have hP : P * 256 ^ m < 2 ^ 256 := by omega
  have hR' : R < 2 ^ 256 := by omega
  rw [hs, hv.1, hv.2, hr.2, toNat_lit_small hP, toNat_lit_small hR', toNat_lit_small hlt,
    Nat.mod_eq_of_lt (by simpa using hlt)]

/-- The word `old` with its bytes `[lo, hi)` replaced by the bytes whose number, times
`256^(32-hi)`, `win` holds. -/
def mergeHi (old win : List SlabLin) (hi : Nat) : SlabM (List SlabLin) :=
  if hi = 32 then pure win else do
    let p1 ← pieceW old hi (32 - hi) 0
    addW win p1

def mergeLo (old q : List SlabLin) (lo : Nat) : SlabM (List SlabLin) :=
  if lo = 0 then pure q else do
    let p0 ← pieceW old 0 lo (32 - lo)
    addW p0 q

def mergeW (old win : List SlabLin) (lo hi : Nat) : SlabM (List SlabLin) := do
  let q ← mergeHi old win hi
  mergeLo old q lo

theorem mergeW_noPub (old win : List SlabLin) (lo hi : Nat) : NoPub (mergeW old win lo hi) := by
  unfold mergeW
  refine NoPub.bind ?_ fun q => ?_
  · unfold mergeHi; split
    · exact NoPub.pure _
    · exact NoPub.bind (NoPub.of (pieceW_pubIoRev _ _ _ _)) fun _ => NoPub.of (addW_pubIoRev _ _)
  · unfold mergeLo; split
    · exact NoPub.pure _
    · exact NoPub.bind (NoPub.of (pieceW_pubIoRev _ _ _ _)) fun _ => NoPub.of (addW_pubIoRev _ _)

theorem mul_add_lt {D A X B : Nat} (hD : D < A) (hX : X < B) : D * B + X < A * B :=
  calc D * B + X < D * B + B := by omega
    _ = (D + 1) * B := by rw [Nat.succ_mul]
    _ ≤ A * B := Nat.mul_le_mul_right _ hD

theorem mergeW_sound (w : Nat → BitVec 64) {old win : List SlabLin} {x : U256} {D : Bytes}
    {lo hi : Nat} (hx : Holds w old x)
    (hwin : Holds w win (Nat.toU256 (Bytes.toNat D * 256 ^ (32 - hi))))
    (hD : D.length = hi - lo) (hlh : lo ≤ hi) (hh : hi ≤ 32) :
    SlabSound w (mergeW old win lo hi) (fun r => Holds w r (mergeVal x D lo hi)) := by
  have hX1l : (Jaune.List.sliceD x.toBytes hi (32 - hi) 0).length = 32 - hi := length_sliceD _ _ _
  have hX0l : (Jaune.List.sliceD x.toBytes 0 lo 0).length = lo := length_sliceD _ _ _
  have hval : mergeVal x D lo hi =
      Nat.toU256 (Bytes.toNat (Jaune.List.sliceD x.toBytes 0 lo 0) * 256 ^ (32 - lo) +
        (Bytes.toNat D * 256 ^ (32 - hi) + Bytes.toNat (Jaune.List.sliceD x.toBytes hi (32 - hi) 0))) := by
    unfold mergeVal
    rw [Bytes.toU256_eq _ (by simp only [List.length_append, hX0l, hD, hX1l]; omega)]
    rw [List.append_assoc, toNat_app, toNat_app, List.length_append, hD, hX1l,
      show hi - lo + (32 - hi) = 32 - lo by omega]
  have hX1 := Bytes.toNat_lt (Jaune.List.sliceD x.toBytes hi (32 - hi) 0)
  have hX0 := Bytes.toNat_lt (Jaune.List.sliceD x.toBytes 0 lo 0)
  have hDl := Bytes.toNat_lt D
  rw [hX1l] at hX1; rw [hX0l] at hX0; rw [hD] at hDl
  rw [hval]
  generalize hX1d : Bytes.toNat (Jaune.List.sliceD x.toBytes hi (32 - hi) 0) = X1 at hX1 ⊢
  generalize hX0d : Bytes.toNat (Jaune.List.sliceD x.toBytes 0 lo 0) = X0 at hX0 ⊢
  generalize hDd : Bytes.toNat D = DN at hDl hwin ⊢
  have h256 : (2 : Nat) ^ 256 = 256 ^ 32 := by rw [← pow8]
  have hR : DN * 256 ^ (32 - hi) + X1 < 256 ^ (32 - lo) := by
    rw [show 32 - lo = (hi - lo) + (32 - hi) by omega, Nat.pow_add]
    exact mul_add_lt hDl hX1
  have htot : X0 * 256 ^ (32 - lo) + (DN * 256 ^ (32 - hi) + X1) < 2 ^ 256 := by
    have e : (256 : Nat) ^ 32 = 256 ^ lo * 256 ^ (32 - lo) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h256, e]
    exact mul_add_lt hX0 hR
  unfold mergeW
  have hq : SlabSound w (mergeHi old win hi)
      (fun q => Holds w q (Nat.toU256 (DN * 256 ^ (32 - hi) + X1))) := by
    unfold mergeHi
    split
    · next h32 =>
      subst h32
      have : X1 = 0 := by simpa using hX1
      subst this
      exact SlabSound.pure w _ (by simpa using hwin)
    · apply (pieceW_sound w hx hi (32 - hi) 0 (by omega)).step; intro p1 hp1
      rw [Nat.pow_zero, Nat.mul_one, hX1d] at hp1
      exact word_add hwin hp1 hX1 (by omega)
  apply hq.step; intro q hq'
  unfold mergeLo
  split
  · next h0 =>
    subst h0
    have : X0 = 0 := by simpa using hX0
    subst this
    exact SlabSound.pure w _ (by simpa using hq')
  · apply (pieceW_sound w hx 0 lo (32 - lo) (by omega)).step; intro p0 hp0
    rw [hX0d] at hp0
    exact word_add hp0 hq' hR htot

/-! ## The word at an aligned address of a written memory -/

/-- Three pieces of a 32-byte string: `f` below `lo`, `g` on `[lo, hi)`, `f` from `hi`. -/
theorem three_piece (f g : Nat → UInt8) {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ 32) :
    (List.range lo).map f ++ ((List.range (hi - lo)).map fun k => g (lo + k)) ++
        ((List.range (32 - hi)).map fun k => f (hi + k)) =
      (List.range 32).map fun i => if lo ≤ i ∧ i < hi then g i else f i := by
  rw [show List.range 32 = List.range (lo + (hi - lo) + (32 - hi)) by congr 1; omega,
    List.range_add, List.range_add,
    List.map_append, List.map_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    · apply List.map_congr_left; intro i hi'
      have := List.mem_range.mp hi'
      rw [if_neg (by omega)]
    · apply List.map_congr_left; intro i hi'
      have := List.mem_range.mp hi'
      simp only [Function.comp]
      rw [if_pos (by omega)]
  · apply List.map_congr_left; intro i hi'
    have := List.mem_range.mp hi'
    simp only [Function.comp]
    rw [if_neg (by omega), show lo + (hi - lo) + i = hi + i by omega]

/-- **A window word of a write.** A memory written with `d` at `P = W0 + s` (`s < 32`): its word at
`W0 + 32k` is the word beneath with bytes `[lo, hi)` taken from `d`, where `lo` is `s` for `k = 0`
and `0` after, and `hi` is where `d` ends in the word, at most 32. -/
theorem memBytes_write_hit (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data) (W0 s k lo hi : Nat)
    (hP : (c.eval env).toNat + o = W0 + s) (hs : s < 32)
    (hlo : lo = if k = 0 then s else 0) (hhi : hi = min 32 (s + d.size - 32 * k)) :
    memBytes env (.write h c o d) (W0 + 32 * k) 32 =
      Jaune.List.sliceD (memBytes env h (W0 + 32 * k) 32) 0 lo 0 ++
        Jaune.List.sliceD (d.bytes env) (32 * k + lo - s) (hi - lo) 0 ++
        Jaune.List.sliceD (memBytes env h (W0 + 32 * k) 32) hi (32 - hi) 0 := by
  have hlh : lo ≤ hi := by subst hlo hhi; split <;> omega
  have hh : hi ≤ 32 := by omega
  rw [sliceD_memBytes env h _ 0 lo 32 (by omega), sliceD_memBytes env h _ hi (32 - hi) 32 (by omega),
    sliceD_eq_map]
  have e2 : (List.range (hi - lo)).map (fun k' => (d.bytes env).getD (32 * k + lo - s + k') 0) =
      (List.range (hi - lo)).map (fun k' => (d.bytes env).getD (32 * k + (lo + k') - s) 0) := by
    apply List.map_congr_left; intro i _; congr 1; subst hlo; split <;> omega
  rw [e2]
  have e3 := three_piece (fun i => h.byte env (W0 + 32 * k + i))
    (fun i => (d.bytes env).getD (32 * k + i - s) 0) hlh hh
  unfold memBytes
  simp only [Nat.add_zero, Nat.add_assoc] at e3 ⊢
  rw [e3]
  apply List.map_congr_left; intro i hi'
  have hi32 := List.mem_range.mp hi'
  simp only [Mem.byte, Data.length_bytes]
  rw [hP]
  have hcond : (W0 + s ≤ W0 + (32 * k + i) ∧ W0 + (32 * k + i) < W0 + s + d.size) ↔ (lo ≤ i ∧ i < hi) := by
    subst hlo hhi; split <;> omega
  by_cases hc : lo ≤ i ∧ i < hi
  · rw [if_pos (hcond.mpr hc), if_pos hc]; congr 1; omega
  · rw [if_neg (fun h' => hc (hcond.mp h')), if_neg hc]

/-- Where the bytes of a write at `W0 + s` start in its window word `k`. -/
def winLo (s k : Nat) : Nat := if k = 0 then s else 0

/-- Where the `len` bytes of a write at `W0 + s` end in its window word `k`, at most 32. -/
def winHi (s len k : Nat) : Nat := min 32 (s + len - 32 * k)

/-- The number of window words of `len` bytes from `W0 + s`. -/
def winCount (s len : Nat) : Nat := (s + len + 31) / 32

/-- **A word no window word of a write is.** An aligned word of a memory written at `W0 + s`
(`W0` aligned) that is none of the write's window words is the word beneath. -/
theorem memBytes_write_miss (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data) (W0 s A : Nat)
    (hP : (c.eval env).toNat + o = W0 + s) (hs : s < 32) (hW : W0 % 32 = 0) (hA : A % 32 = 0)
    (hne : ∀ k, k < winCount s d.size → A ≠ W0 + 32 * k) :
    memBytes env (.write h c o d) A 32 = memBytes env h A 32 := by
  unfold memBytes
  apply List.map_congr_left; intro i hi'
  have hi32 := List.mem_range.mp hi'
  simp only [Mem.byte, Data.length_bytes]
  rw [hP, if_neg]
  intro ⟨h1, h2⟩
  have hk := hne ((A - W0) / 32)
  unfold winCount at hk
  omega

def winFold (A W0 : Nat) (f : Nat → U256) : List Nat → U256 → U256
  | [], v => v
  | k :: ks, v => winFold A W0 f ks (if A = W0 + 32 * k then f k else v)

theorem winFold_append (A W0 : Nat) (f : Nat → U256) :
    ∀ (l1 l2 : List Nat) (v : U256), winFold A W0 f (l1 ++ l2) v = winFold A W0 f l2 (winFold A W0 f l1 v)
  | [], _, _ => rfl
  | k :: l1, l2, v => winFold_append A W0 f l1 l2 _

theorem winFold_range (A W0 : Nat) (f : Nat → U256) (v : U256) :
    ∀ n, winFold A W0 f (List.range n) v =
      if ∃ k, k < n ∧ A = W0 + 32 * k then f ((A - W0) / 32) else v
  | 0 => by simp [winFold]
  | n + 1 => by
    rw [List.range_succ, winFold_append, winFold_range A W0 f v n]
    simp only [winFold]
    by_cases hA : A = W0 + 32 * n
    · rw [if_pos hA, if_pos ⟨n, by omega, hA⟩]
      congr 1; omega
    · rw [if_neg hA]
      by_cases hex : ∃ k, k < n ∧ A = W0 + 32 * k
      · rw [if_pos hex, if_pos (let ⟨k, hk, he⟩ := hex; ⟨k, by omega, he⟩)]
      · rw [if_neg hex, if_neg]
        intro ⟨k, hk, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hex ⟨k, hk, he⟩
        · exact hA he

/-- The merged word of window `k` of a write of `d` at `W0 + s`, over the word `old`. -/
def winMerge (env : Env) (d : Data) (s : Nat) (old : U256) (k : Nat) : U256 :=
  mergeVal old (Jaune.List.sliceD (d.bytes env) (32 * k + winLo s k - s) (winHi s d.size k - winLo s k) 0)
    (winLo s k) (winHi s d.size k)

/-- **The word at an aligned address of a written memory.** A memory written with `d` at
`P = W0 + s` (`W0` aligned, `s < 32`): its word at an aligned `A` is, over the write's window words
in order, the merge of the word beneath for the window word `A` is, else the word beneath. -/
theorem memWord_write (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data) (W0 s A : Nat)
    (hP : (c.eval env).toNat + o = W0 + s) (hs : s < 32) (hW : W0 % 32 = 0) (hA : A % 32 = 0) :
    memWord env (.write h c o d) A =
      winFold A W0 (winMerge env d s (memWord env h A)) (List.range (winCount s d.size))
        (memWord env h A) := by
  rw [winFold_range]
  split
  · next hex =>
    obtain ⟨k, _, hk⟩ := hex
    have hk' : (A - W0) / 32 = k := by omega
    rw [hk', hk]
    unfold winMerge mergeVal
    rw [toBytes_memWord]
    unfold memWord
    rw [memBytes_write_hit env h c o d W0 s k (winLo s k) (winHi s d.size k) hP hs
      rfl rfl]
  · next hex =>
    unfold memWord
    rw [memBytes_write_miss env h c o d W0 s A hP hs hW hA fun k hk he => hex ⟨k, hk, he⟩]

/-- **The bytes of a range of at most 32 from two window words.** The `t ≤ 32` bytes from
`W0 + s` (`s < 32`) are the bytes from `s` of the word at `W0`, then the first of the word at
`W0 + 32`. -/
theorem memBytes_two (env : Env) (h : Mem) (W0 s t : Nat) (hs : s < 32) (ht : t ≤ 32) :
    memBytes env h (W0 + s) t =
      Jaune.List.sliceD (memWord env h W0).toBytes s (min t (32 - s)) 0 ++
        Jaune.List.sliceD (memWord env h (W0 + 32)).toBytes 0 (t - min t (32 - s)) 0 := by
  rw [toBytes_memWord, toBytes_memWord, sliceD_memBytes env h _ s _ 32 (by omega),
    sliceD_memBytes env h _ 0 _ 32 (by omega),
    show W0 + 32 + 0 = W0 + s + min t (32 - s) + (32 - s - min t (32 - s)) by omega]
  by_cases hts : t ≤ 32 - s
  · rw [Nat.min_eq_left hts, Nat.sub_self]; simp [memBytes]
  · rw [Nat.min_eq_right (by omega), show 32 - s - (32 - s) = 0 by omega, Nat.add_zero, ← memBytes_add]
    congr 1; omega
#assert_std_axioms memWord_write memBytes_two mergeW_sound checkBaseW_sound addrW_sound MAddr.same?_some

/-! ## A write decided by its address form -/

/-- Where a write at base `c` plus `o` starts in its first window word, with the base taken as the
lowering takes it (`memBase`): a literal base as a displacement, any other as an aligned word. -/
def winS (c : Expr) (o : Nat) : Nat :=
  match c with
  | .lit n => (n % W + o) % 32
  | _ => o % 32

/-- Window word `k` of a write at base `c` plus `o`, as an address form: base zero and the aligned
displacement for a literal base, else the base expression (no limbs: `MAddr.same?` reads only the
form) and the aligned part of `o`. -/
def winAddr (c : Expr) (o k : Nat) : MAddr :=
  match c with
  | .lit n => ⟨none, 32 * ((n % W + o) / 32) + 32 * k⟩
  | _ => ⟨some (c, []), 32 * (o / 32) + 32 * k⟩

/-- How a write of `d` at `c + o` meets the aligned address `a`, decided from the forms alone:
`miss` where every window word of the write is decided different from `a` (or the write is empty),
`cover k` where window word `k` is decided equal to `a` and the write fills all of its 32 bytes,
`open` otherwise. -/
inductive WinHit where
  | miss
  | cover (k : Nat)
  | open
  deriving Repr

/-- Every window word of a write of `d` at `c + o` is decided different from `a` by form (or the
write is empty). -/
def winMiss (a : MAddr) (c : Expr) (o : Nat) (d : Data) : Bool :=
  d.size == 0 || (List.range (winCount (winS c o) d.size)).all
    (fun k => a.same? (winAddr c o k) == some false)

/-- A window word of a write of `d` at `c + o` decided equal to `a` by form and filled by the
write. -/
def winCover? (a : MAddr) (c : Expr) (o : Nat) (d : Data) : Option Nat :=
  (List.range (winCount (winS c o) d.size)).find? fun k =>
    a.same? (winAddr c o k) == some true && winLo (winS c o) k == 0 &&
      winHi (winS c o) d.size k == 32

def winHit (a : MAddr) (c : Expr) (o : Nat) (d : Data) : WinHit :=
  if winMiss a c o d then .miss
  else match winCover? a c o d with
    | some k => .cover k
    | none => .open

theorem winMiss_spec {a : MAddr} {c : Expr} {o : Nat} {d : Data} (h : winMiss a c o d = true) :
    d.size = 0 ∨ ∀ k, k < winCount (winS c o) d.size → a.same? (winAddr c o k) = some false := by
  unfold winMiss at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun k hk => by simpa using h k hk

theorem winCover?_spec {a : MAddr} {c : Expr} {o : Nat} {d : Data} {k : Nat}
    (h : winCover? a c o d = some k) :
    k < winCount (winS c o) d.size ∧ a.same? (winAddr c o k) = some true ∧
      winLo (winS c o) k = 0 ∧ winHi (winS c o) d.size k = 32 := by
  unfold winCover? at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_range.mp hm, hp.1.1, hp.1.2, hp.2⟩

theorem winHit_miss {a : MAddr} {c : Expr} {o : Nat} {d : Data} (h : winHit a c o d = .miss) :
    winMiss a c o d = true := by
  unfold winHit at h
  split at h
  · assumption
  · split at h <;> cases h

theorem winHit_cover {a : MAddr} {c : Expr} {o : Nat} {d : Data} {k : Nat}
    (h : winHit a c o d = .cover k) : winCover? a c o d = some k := by
  unfold winHit at h
  split at h
  · cases h
  · split at h
    · next k' hk => cases h; exact hk
    · cases h

/-- A form comparison with a computed base decides only against the same base. -/
theorem MAddr.same?_base {a : MAddr} {c : Expr} {l : List SlabLin} {d : Nat} {r : Bool}
    (h : a.same? ⟨some (c, l), d⟩ = some r) : ∃ bl, a.base = some (c, bl) := by
  unfold MAddr.same? at h
  split at h
  · next hb => cases hb
  · next x bl y _ ha hb =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    split at h
    · next hxy =>
      rw [Expr.beqP_eq, decide_eq_true_eq] at hxy
      exact ⟨bl, hxy ▸ ha⟩
    · cases h
  · cases h

/-- The value of window word `k`, and where the write starts in window word 0: the base's value
plus `o` is `W0 + winS c o` with `W0` the value of window word 0. -/
theorem winAddr_val (env : Env) (c : Expr) (o k : Nat) :
    (winAddr c o k).val env = (winAddr c o 0).val env + 32 * k ∧
      (c.eval env).toNat + o = (winAddr c o 0).val env + winS c o := by
  cases c <;> simp only [winAddr, winS, MAddr.val, Option.elim] <;>
    first
    | (rw [show (Expr.lit _).eval env = Nat.toU256 _ from rfl, lit_toNat]; omega)
    | omega

theorem winS_lt (c : Expr) (o : Nat) : winS c o < 32 := by
  cases c <;> simp only [winS] <;> omega

/-- Window word 0 of a write is aligned where its base is a literal, or a computed base the read
address shares (and `a.Ok` checked). -/
theorem winAddr_aligned {w : Nat → BitVec 64} {env : Env} {a : MAddr} (ha : a.Ok w env)
    {c : Expr} {o k : Nat} {r : Bool} (hs : a.same? (winAddr c o k) = some r) :
    (winAddr c o 0).val env % 32 = 0 := by
  cases c with
  | lit n => simp only [winAddr, MAddr.val, Option.elim]; omega
  | _ =>
    simp only [winAddr] at hs ⊢
    obtain ⟨bl, hb⟩ := MAddr.same?_base hs
    have := (ha.base _ bl hb).2.1
    simp only [MAddr.val, Option.elim]; omega

/-- **A write decided elsewhere.** Where every window word of a write is decided different from
the aligned address `a` by form, the memory's word there is the word beneath. -/
theorem memWord_write_miss (env : Env) {w : Nat → BitVec 64} (h : Mem) (c : Expr) (o : Nat) (d : Data)
    (a : MAddr) (ha : a.Ok w env) (hA : a.val env % 32 = 0) (hm : winMiss a c o d = true) :
    memWord env (.write h c o d) (a.val env) = memWord env h (a.val env) := by
  rcases winMiss_spec hm with hd | hall
  · unfold memWord memBytes
    congr 1
    apply List.map_congr_left; intro i _
    simp only [Mem.byte, Data.length_bytes, hd]
    rw [if_neg (by omega)]
  · by_cases hd : d.size = 0
    · unfold memWord memBytes
      congr 1
      apply List.map_congr_left; intro i _
      simp only [Mem.byte, Data.length_bytes, hd]
      rw [if_neg (by omega)]
    · have h0 : 0 < winCount (winS c o) d.size := by unfold winCount; omega
      have hW := winAddr_aligned ha (hall 0 h0)
      unfold memWord
      rw [memBytes_write_miss env h c o d _ (winS c o) _ (winAddr_val env c o 0).2 (winS_lt c o) hW hA]
      intro k hk he
      have := MAddr.same?_some (hall k hk) env
      rw [(winAddr_val env c o k).1, ← he] at this
      simp at this

/-- **A write that covers the word.** Where window word `k` of a write is decided equal to the
aligned address `a` by form and the write fills all 32 of its bytes, the memory's word there is
those bytes, whatever is beneath. -/
theorem memWord_write_cover (env : Env) {w : Nat → BitVec 64} (h : Mem) (c : Expr) (o : Nat) (d : Data)
    (a : MAddr) (ha : a.Ok w env) (hA : a.val env % 32 = 0) (k : Nat) (hc : winCover? a c o d = some k) :
    memWord env (.write h c o d) (a.val env) =
      Nat.toU256 (Bytes.toNat (Jaune.List.sliceD (d.bytes env) (32 * k - winS c o) 32 0) * 256 ^ 0) := by
  obtain ⟨hk, hs, hlo, hhi⟩ := winCover?_spec hc
  have hW := winAddr_aligned ha hs
  have he : a.val env = (winAddr c o 0).val env + 32 * k := by
    have := MAddr.same?_some hs env
    rw [(winAddr_val env c o k).1] at this
    simpa using this
  rw [memWord_write env h c o d _ (winS c o) _ (winAddr_val env c o 0).2 (winS_lt c o) hW hA,
    winFold_range, if_pos ⟨k, hk, he⟩, show (a.val env - (winAddr c o 0).val env) / 32 = k by omega]
  unfold winMerge mergeVal
  rw [hlo, hhi, Nat.add_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
  have hl : (Jaune.List.sliceD (d.bytes env) (32 * k - winS c o) 32 0).length = 32 := length_sliceD _ _ _
  have e0 : ∀ (x : Bytes) (i : Nat), Jaune.List.sliceD x i 0 0 = [] :=
    fun x i => List.eq_nil_of_length_eq_zero (length_sliceD _ _ _)
  simp only [e0, Nat.sub_self, List.nil_append, List.append_nil]
  rw [Bytes.toU256_eq _ (by omega)]
#assert_std_axioms memWord_write_miss memWord_write_cover

end Dreggference.Evm.Sym
