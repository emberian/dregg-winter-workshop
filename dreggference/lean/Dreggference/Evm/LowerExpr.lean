-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSimp
import Dreggference.Evm.LowerArith
import Dreggference.Evm.LowerBits

/-!
# Lowering lifted EVM expressions to word-circuit limbs

`compileE ins e` builds, in `SlabM`, the four little-endian 64-bit limbs of the 256-bit value of
`e`. The atoms of a relation (call data words, context words, storage words at entry) are given
in `ins` as limbs the circuit already holds (its public inputs); everything else is computed:
literals as constants, `ADD`/`SUB` through the carry chain, `LT`/`GT` from the subtraction's
borrow, `EQ`/`ISZERO` through the zero test, `AND`/`OR`/`XOR`/`NOT` limb-wise, the
multiplicative operations through the multiplier (`LowerArith`: `MUL`, `DIV`, `MOD`, `SDIV`,
`SMOD`, `ADDMOD`, `MULMOD`, `EXP` by a literal), the bit operations (`LowerBits`: `SHL`, `SHR`,
`SAR`, `BYTE`, `SIGNEXTEND` as wiring when the amount or index is a literal, through its bits
otherwise; `SLT`, `SGT`, `CLZ`), and a storage read after writes as a select on key equality.

`compileE_sound`: when every atom's limbs hold the atom's value in `env`, the returned limbs hold
`e.eval env`, for every expression `Supported` accepts. Keccak-256 is lowered in `LowerKeccak`.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Expressions -/

/-- Limbs the circuit already holds for an atom. -/
abbrev Inputs := List (Expr × List SlabLin)

def Inputs.find (ins : Inputs) (e : Expr) : Option (List SlabLin) := (ins.find? (·.1 = e)).map (·.2)

theorem Inputs.not_mem_of_find {ins : Inputs} {e : Expr} (h : ins.find e = none) :
    e ∉ ins.map Prod.fst := by
  unfold Inputs.find at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  intro hm
  obtain ⟨⟨e', ls⟩, hm2, he⟩ := List.mem_map.mp hm
  simp only at he
  subst he
  exact absurd (decide_eq_true rfl) (h _ hm2)

/-- The literal an expression is, if it is one. -/
def Expr.litOf? : Expr → Option Nat
  | .lit n => some n
  | _ => none

theorem Expr.litOf?_some {e : Expr} {n : Nat} (h : e.litOf? = some n) : e = .lit n := by
  cases e <;> simp [Expr.litOf?] at h; rw [h]

/-- The one-operand operations `compileE` lowers. -/
def Op1.lowered : Op1 → Bool
  | .iszero | .not | .clz => true
  | _ => false

/-- The two-operand operations `compileE` lowers, given the second operand: `EXP` needs a
literal exponent. -/
def Op2.lowered : Op2 → Expr → Bool
  | .exp, .lit _ => true
  | .exp, _ => false
  | _, _ => true

mutual
/-- The operations `compileE` lowers, given the atom expressions `keys`. -/
def Supported (keys : List Expr) : Expr → Bool
  | .lit _ => true
  | .op1 o a => o.lowered && Supported keys a
  | .op2 o a b => o.lowered b && Supported keys a && Supported keys b
  | .op3 _ a b c => Supported keys a && Supported keys b && Supported keys c
  | e@(.load h x) => decide (e ∈ keys) || (Supported keys x && supLoad keys h x)
  | e => decide (e ∈ keys)
/-- A read of `x` through the writes of `h` that `compileE` can select. -/
def supLoad (keys : List Expr) : Store → Expr → Bool
  | .init, _ => false
  | .write h k v, x => Supported keys k && Supported keys v &&
      (decide (Expr.load h x ∈ keys) || supLoad keys h x)
end

theorem supported_load (keys : List Expr) (h : Store) (x : Expr) :
    Supported keys (.load h x) = (decide (Expr.load h x ∈ keys) || (Supported keys x && supLoad keys h x)) := by
  rw [Supported]

theorem supported_load_write {keys : List Expr} {h : Store} {k v x : Expr}
    (hs : Supported keys (.load (.write h k v) x) = true) :
    Expr.load (.write h k v) x ∈ keys ∨
      (Supported keys (.load h x) = true ∧ Supported keys k = true ∧ Supported keys v = true ∧
        Supported keys x = true) := by
  rw [supported_load] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hs
  rcases hs with hm | ⟨hx, hsl⟩
  · exact Or.inl hm
  · rw [supLoad] at hsl
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsl
    obtain ⟨⟨hk, hv⟩, hr⟩ := hsl
    refine Or.inr ⟨?_, hk, hv, hx⟩
    rw [supported_load]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    rcases hr with hr | hr
    · exact Or.inl hr
    · exact Or.inr ⟨hx, hr⟩

def compileE (ins : Inputs) (e : Expr) : SlabM (List SlabLin) :=
  match ins.find e with
  | some ls => pure ls
  | none => match e with
    | .lit n => pure (litLins n)
    | .op1 .iszero a => do
      let x ← compileE ins a
      let f ← isZeroW x
      return flagLins f
    | .op1 .not a => do
      let x ← compileE ins a
      return notLins x
    | .op2 .add a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      addW x y
    | .op2 .sub a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let r ← subW x y
      return r.1
    | .op2 .lt a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let r ← subW x y
      return flagLins r.2
    | .op2 .gt a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let r ← subW y x
      return flagLins r.2
    | .op2 .eq a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let f ← isZeroW (List.zipWith SlabLin.xor x y)
      return flagLins f
    | .op2 .and a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      andW x y
    | .op2 .xor a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      return List.zipWith SlabLin.xor x y
    | .op2 .or a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let u ← andW x y
      return List.zipWith SlabLin.xor (List.zipWith SlabLin.xor x y) u
    | .op2 .mul a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      mulL x y
    | .op2 .div a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let r ← divModL x y
      return r.1
    | .op2 .mod a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      let r ← divModL x y
      return r.2
    | .op2 .sdiv a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      sdivL x y
    | .op2 .smod a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      smodL x y
    | .op2 .exp a (.lit n) => do
      let x ← compileE ins a
      expK x (Nat.toU256 n).toNat
    | .op2 .shl a b => do
      let y ← compileE ins b
      match a.litOf? with
      | some n => shlK n y
      | none => do
        let x ← compileE ins a
        shlL x y
    | .op2 .shr a b => do
      let y ← compileE ins b
      match a.litOf? with
      | some n => shrK n y
      | none => do
        let x ← compileE ins a
        shrL x y
    | .op2 .sar a b => do
      let y ← compileE ins b
      match a.litOf? with
      | some n => sarK n y
      | none => do
        let x ← compileE ins a
        sarL x y
    | .op2 .byte a b => do
      let y ← compileE ins b
      match a.litOf? with
      | some n => byteK n y
      | none => do
        let x ← compileE ins a
        byteL x y
    | .op2 .signextend a b => do
      let y ← compileE ins b
      match a.litOf? with
      | some n => signextendK n y
      | none => do
        let x ← compileE ins a
        signextendL x y
    | .op2 .slt a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      sltL x y
    | .op2 .sgt a b => do
      let x ← compileE ins a
      let y ← compileE ins b
      sgtL x y
    | .op1 .clz a => do
      let x ← compileE ins a
      clzL x
    | .op3 .addmod a b c => do
      let x ← compileE ins a
      let y ← compileE ins b
      let z ← compileE ins c
      addmodL x y z
    | .op3 .mulmod a b c => do
      let x ← compileE ins a
      let y ← compileE ins b
      let z ← compileE ins c
      mulmodL x y z
    | .load (.write h k v) x => do
      let key ← compileE ins x
      let k' ← compileE ins k
      let v' ← compileE ins v
      let old ← compileE ins (.load h x)
      let f ← isZeroW (List.zipWith SlabLin.xor key k')
      selectW f v' old
    | _ => pure (litLins 0)
termination_by sizeOf e

/-! ## Soundness -/

/-- Every atom's limbs hold the atom's value. -/
def InputsHold (w : Nat → BitVec 64) (env : Env) (ins : Inputs) : Prop :=
  ∀ e ls, (e, ls) ∈ ins → ls.length = 4 ∧ linsVal w ls = (e.eval env).toNat

theorem Inputs.find_mem {ins : Inputs} {e : Expr} {ls : List SlabLin} (h : ins.find e = some ls) :
    (e, ls) ∈ ins := by
  unfold Inputs.find at h
  obtain ⟨⟨e', ls'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  subst hp
  exact hm

theorem compileE_cases (w : Nat → BitVec 64) (env : Env) (ins : Inputs)
    (hins : InputsHold w env ins) (e : Expr)
    (hnode : ins.find e = none → SlabSound w (compileE ins e) (fun ls => Holds w ls (e.eval env))) :
    SlabSound w (compileE ins e) (fun ls => Holds w ls (e.eval env)) := by
  cases hf : ins.find e with
  | some ls =>
    unfold compileE
    rw [hf]
    exact SlabSound.pure w _ (hins e ls (Inputs.find_mem hf))
  | none => exact hnode hf

theorem compileE_sound (w : Nat → BitVec 64) (env : Env) (ins : Inputs)
    (hins : InputsHold w env ins) (e : Expr) (hs : Supported (ins.map Prod.fst) e = true) :
    SlabSound w (compileE ins e) (fun ls => Holds w ls (e.eval env)) := by
  match e, hs with
  | .lit n, _ =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    exact SlabSound.pure w _ ⟨rfl, linsVal_litLins w n⟩
  | .op1 .iszero a, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op1.lowered, Bool.true_and] at hs
    apply (compileE_sound w env ins hins a hs).step; intro x hx
    apply (isZeroW_sound w x).step; intro f ⟨_, hfv⟩
    apply SlabSound.pure
    show Holds w (flagLins f) (U256.eqCheck (a.eval env) 0)
    unfold U256.eqCheck
    have := holds_flag (b := decide (a.eval env = 0)) (w := w) (f := f) (by
      rw [hfv, hx.2]
      by_cases h : a.eval env = 0 <;> simp [h, toNat_eq_zero_iff])
    simpa using this
  | .op1 .not a, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op1.lowered, Bool.true_and] at hs
    apply (compileE_sound w env ins hins a hs).step; intro x hx
    apply SlabSound.pure
    refine ⟨by simp [notLins, hx.1], ?_⟩
    show linsVal w (notLins x) = (~~~ a.eval env).toNat
    rw [linsVal_notLins, hx.1, hx.2, U256.toNat_complement]
  | .op2 .add a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    refine (addW_sound w x y (by rw [hx.1, hy.1])).weaken fun r ⟨hl, hv⟩ => ?_
    refine ⟨by rw [hl, hx.1], ?_⟩
    show _ = (a.eval env + b.eval env).toNat
    rw [hv, hx.1, hx.2, hy.2, U256.toNat_add]; rfl
  | .op2 .sub a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply (subW_sound w x y (by rw [hx.1, hy.1])).step; intro r ⟨hl, hv, _, _⟩
    apply SlabSound.pure
    refine ⟨by rw [hl, hx.1], ?_⟩
    show _ = (a.eval env - b.eval env).toNat
    rw [hv, hx.1, hx.2, hy.2, U256.toNat_sub]
    have := U256.toNat_lt (a.eval env)
    have := U256.toNat_lt (b.eval env)
    show _ = (2 ^ 256 + (a.eval env).toNat - (b.eval env).toNat) % 2 ^ 256
    congr 1; omega
  | .op2 .lt a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply (subW_sound w x y (by rw [hx.1, hy.1])).step; intro r ⟨_, _, _, hf⟩
    apply SlabSound.pure
    show Holds w (flagLins r.2) (U256.ltCheck (a.eval env) (b.eval env))
    unfold U256.ltCheck
    have := holds_flag (b := decide (a.eval env < b.eval env)) (w := w) (f := r.2) (by
      rw [hf, hx.2, hy.2]; simp [U256.lt_iff_toNat_lt_toNat])
    simpa using this
  | .op2 .gt a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply (subW_sound w y x (by rw [hx.1, hy.1])).step; intro r ⟨_, _, _, hf⟩
    apply SlabSound.pure
    show Holds w (flagLins r.2) (U256.gtCheck (a.eval env) (b.eval env))
    unfold U256.gtCheck
    have := holds_flag (b := decide (b.eval env < a.eval env)) (w := w) (f := r.2) (by
      rw [hf, hx.2, hy.2]; simp [U256.lt_iff_toNat_lt_toNat])
    simpa [GT.gt] using this
  | .op2 .eq a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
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
  | .op2 .and a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    refine (andW_sound w x y).weaken fun r hr => ?_
    apply Holds.of_limbs
    show _ = u256Limbs (U256.and (a.eval env) (b.eval env))
    rw [hr, hx.limbs, hy.limbs, u256Limbs_and]
  | .op2 .xor a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply SlabSound.pure
    apply Holds.of_limbs
    show _ = u256Limbs (U256.xor (a.eval env) (b.eval env))
    rw [map_zipWith_xor, hx.limbs, hy.limbs, u256Limbs_xor]
  | .op2 .or a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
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
  | .load (.write h k v) x, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    rcases supported_load_write hs with hm | ⟨hh, hk, hv, hx⟩
    · exact absurd hm (Inputs.not_mem_of_find hf)
    apply (compileE_sound w env ins hins x hx).step; intro key hkey
    apply (compileE_sound w env ins hins k hk).step; intro k' hk'
    apply (compileE_sound w env ins hins v hv).step; intro v' hv'
    apply (compileE_sound w env ins hins (.load h x) hh).step; intro old hold
    apply (isZeroW_sound w _).step; intro f ⟨hfc, hfv⟩
    refine (selectW_sound w f v' old _ _ hfc hv' hold).weaken fun r hr => ?_
    show Holds w r (if x.eval env = k.eval env then v.eval env else h.eval env (x.eval env))
    have hb : (bit0 w f = 1) ↔ x.eval env = k.eval env := by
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
        by_cases hne : x.eval env = k.eval env
        · exact hne
        · rw [if_neg (fun h' => hne ((eq_iff_xor_zero hkey hk').mp h'))] at hfv
          cases hfv
    by_cases hxk : x.eval env = k.eval env
    · rw [if_pos (hb.mpr hxk)] at hr; rw [if_pos hxk]; exact hr
    · rw [if_neg (fun h' => hxk (hb.mp h'))] at hr; rw [if_neg hxk]; exact hr
  | .arg _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .env _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .keccak _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .load .init _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, supLoad, Inputs.not_mem_of_find hf] at hs
  | .obs _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .op2 .mul a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    exact mulL_sound w hx hy
  | .op2 .div a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply (divModL_sound w hx hy).step; intro r hr
    exact SlabSound.pure w _ hr.1
  | .op2 .mod a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply (divModL_sound w hx hy).step; intro r hr
    exact SlabSound.pure w _ hr.2
  | .op2 .sdiv a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    exact sdivL_sound w hx hy
  | .op2 .smod a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    exact smodL_sound w hx hy
  | .op2 .exp a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    cases b with
    | lit n =>
      rw [compileE, hf]
      simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_true] at hs
      apply (compileE_sound w env ins hins a hs).step; intro x hx
      refine (expK_sound w hx _).weaken fun r hr => ?_
      show Holds w r (U256.exp (a.eval env) (Nat.toU256 n))
      rw [← expK_exp]; exact hr
    | _ => simp [Supported, Op2.lowered] at hs
  | .op2 .shl a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact shlK_sound w _ _ _ hy
    | none =>
      apply (compileE_sound w env ins hins a hs.1).step; intro x hx
      exact shlL_sound w _ _ _ _ hx hy
  | .op2 .shr a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact shrK_sound w _ _ _ hy
    | none =>
      apply (compileE_sound w env ins hins a hs.1).step; intro x hx
      exact shrL_sound w _ _ _ _ hx hy
  | .op2 .sar a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact sarK_sound w _ _ _ hy
    | none =>
      apply (compileE_sound w env ins hins a hs.1).step; intro x hx
      exact sarL_sound w _ _ _ _ hx hy
  | .op2 .byte a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact byteK_sound w _ _ _ hy
    | none =>
      apply (compileE_sound w env ins hins a hs.1).step; intro x hx
      exact byteL_sound w _ _ _ _ hx hy
  | .op2 .signextend a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    cases hl : a.litOf? with
    | some n =>
      rw [Expr.litOf?_some hl]
      exact signextendK_sound w _ _ _ hy
    | none =>
      apply (compileE_sound w env ins hins a hs.1).step; intro x hx
      exact signextendL_sound w _ _ _ _ hx hy
  | .op2 .slt a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    exact sltL_sound w _ _ _ _ hx hy
  | .op2 .sgt a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op2.lowered, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    exact sgtL_sound w _ _ _ _ hx hy
  | .op1 .clz a, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Op1.lowered, Bool.true_and] at hs
    apply (compileE_sound w env ins hins a hs).step; intro x hx
    exact clzL_sound w _ _ hx
  | .op3 .addmod a b c, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.1.2).step; intro y hy
    apply (compileE_sound w env ins hins c hs.2).step; intro z hz
    exact addmodL_sound w hx hy hz
  | .op3 .mulmod a b c, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.1.2).step; intro y hy
    apply (compileE_sound w env ins hins c hs.2).step; intro z hz
    exact mulmodL_sound w hx hy hz
  | .word _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .rdsize _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .op1 .blobhash _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Op1.lowered] at hs
  | .op1 .blockhash _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Op1.lowered] at hs
termination_by sizeOf e

end Dreggference.Evm.Sym
