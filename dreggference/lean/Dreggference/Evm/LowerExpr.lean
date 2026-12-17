-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymSimp
import PanZk.Zkvm.Word256

/-!
# Lowering lifted EVM expressions to word-circuit limbs

`compileE ins e` builds, in `SlabM`, the four little-endian 64-bit limbs of the 256-bit value of
`e`. The atoms of a relation (call data words, context words, storage words at entry) are given
in `ins` as limbs the circuit already holds (its public inputs); everything else is computed:
literals as constants, `ADD`/`SUB` through the carry chain, `LT`/`GT` from the subtraction's
borrow, `EQ`/`ISZERO` through the zero test, `AND`/`OR`/`XOR`/`NOT` limb-wise, and a storage
read after writes as a select on key equality.

`compileE_sound`: when every atom's limbs hold the atom's value in `env`, the returned limbs hold
`e.eval env`, for every expression `Supported` accepts. Keccak-256 is lowered in `LowerKeccak`.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Limbs of a word -/

/-- The four 64-bit limbs of a word, least significant first. -/
def u256Limbs (x : U256) : List (BitVec 64) :=
  [x.2.2.toBitVec, x.2.1.toBitVec, x.1.2.toBitVec, x.1.1.toBitVec]

theorem linsVal_limbs {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256}
    (h : ls.map (·.eval w) = u256Limbs x) : linsVal w ls = x.toNat := by
  have hl : ls.length = 4 := by
    have := congrArg List.length h
    simpa [u256Limbs] using this
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  match ls, hl, h with
  | [l0, l1, l2, l3], _, h =>
    simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, -⟩ := h
    show (l0.eval w).toNat + 2 ^ 64 * ((l1.eval w).toNat + 2 ^ 64 * ((l2.eval w).toNat +
      2 ^ 64 * ((l3.eval w).toNat + 2 ^ 64 * 0))) = U256.toNat ((a, b), (c, d))
    rw [h0, h1, h2, h3, limbs]
    simp only [UInt64.toNat_toBitVec]
    omega

theorem limbs_of_linsVal {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256}
    (hl : ls.length = 4) (h : linsVal w ls = x.toNat) : ls.map (·.eval w) = u256Limbs x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  match ls, hl with
  | [l0, l1, l2, l3], _ =>
    have e : (l0.eval w).toNat + 2 ^ 64 * ((l1.eval w).toNat + 2 ^ 64 * ((l2.eval w).toNat +
        2 ^ 64 * ((l3.eval w).toNat + 2 ^ 64 * 0))) = U256.toNat ((a, b), (c, d)) := h
    rw [limbs] at e
    have := (l0.eval w).isLt; have := (l1.eval w).isLt
    have := (l2.eval w).isLt; have := (l3.eval w).isLt
    have := UInt64.toNat_lt a; have := UInt64.toNat_lt b
    have := UInt64.toNat_lt c; have := UInt64.toNat_lt d
    simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [UInt64.toNat_toBitVec] <;>
      omega

/-- The limbs of a natural read modulo `2 ^ 256`, as constants. -/
def litLins (n : Nat) : List SlabLin :=
  [SlabLin.const (BitVec.ofNat 64 n), SlabLin.const (BitVec.ofNat 64 (n / 2 ^ 64)),
   SlabLin.const (BitVec.ofNat 64 (n / 2 ^ 128)), SlabLin.const (BitVec.ofNat 64 (n / 2 ^ 192))]

theorem linsVal_litLins (w : Nat → BitVec 64) (n : Nat) :
    linsVal w (litLins n) = (Nat.toU256 n).toNat := by
  rw [lit_toNat]
  show (BitVec.ofNat 64 n).toNat + 2 ^ 64 * ((BitVec.ofNat 64 (n / 2 ^ 64)).toNat +
    2 ^ 64 * ((BitVec.ofNat 64 (n / 2 ^ 128)).toNat + 2 ^ 64 * ((BitVec.ofNat 64 (n / 2 ^ 192)).toNat +
    2 ^ 64 * 0))) = n % W
  simp only [BitVec.toNat_ofNat]
  unfold W
  omega

/-- A flag value as limbs. -/
def flagLins (f : SlabLin) : List SlabLin := [f, SlabLin.zero, SlabLin.zero, SlabLin.zero]

theorem linsVal_flagLins (w : Nat → BitVec 64) (f : SlabLin) :
    linsVal w (flagLins f) = (f.eval w).toNat := by
  show (f.eval w).toNat + 2 ^ 64 * ((SlabLin.zero.eval w).toNat + 2 ^ 64 * ((SlabLin.zero.eval w).toNat +
    2 ^ 64 * ((SlabLin.zero.eval w).toNat + 2 ^ 64 * 0))) = _
  rw [eval_zero]; simp

theorem flag_toNat (b : Bool) : (if b then (1 : U256) else 0).toNat = if b then 1 else 0 := by
  cases b <;> rfl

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

mutual
/-- The operations `compileE` lowers, given the atom expressions `keys`. -/
def Supported (keys : List Expr) : Expr → Bool
  | .lit _ => true
  | .op1 o a =>
    (match o with
      | .iszero | .not => true
      | _ => false) && Supported keys a
  | .op2 o a b =>
    (match o with
      | .add | .sub | .lt | .gt | .eq | .and | .or | .xor => true
      | _ => false) && Supported keys a && Supported keys b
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

/-- Select `a` when the flag `f` is `1` and `b` when it is `0`, limb by limb. -/
def selectW (f : SlabLin) (as bs : List SlabLin) : SlabM (List SlabLin) := do
  let fw ← materializeW [f]
  let m ← isNonZeroMaskW (fw.headD default)
  let d ← andW (List.replicate as.length m.lin) (List.zipWith SlabLin.xor as bs)
  return List.zipWith SlabLin.xor bs d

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

theorem u256Limbs_inj {x y : U256} (h : u256Limbs x = u256Limbs y) : x = y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  simp only [u256Limbs, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [UInt64.toBitVec_inj.mp h1, UInt64.toBitVec_inj.mp h2, UInt64.toBitVec_inj.mp h3,
    UInt64.toBitVec_inj.mp h4]

theorem u256Limbs_and (x y : U256) :
    u256Limbs (U256.and x y) = List.zipWith (· &&& ·) (u256Limbs x) (u256Limbs y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  rfl

theorem u256Limbs_xor (x y : U256) :
    u256Limbs (U256.xor x y) = List.zipWith (· ^^^ ·) (u256Limbs x) (u256Limbs y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  rfl

theorem u256Limbs_or (x y : U256) :
    u256Limbs (U256.or x y) = List.zipWith (· ||| ·) (u256Limbs x) (u256Limbs y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  rfl

theorem map_zipWith_xor (w : Nat → BitVec 64) : ∀ (as bs : List SlabLin),
    (List.zipWith SlabLin.xor as bs).map (·.eval w) =
      List.zipWith (· ^^^ ·) (as.map (·.eval w)) (bs.map (·.eval w))
  | a :: as, b :: bs => by
    simp only [List.zipWith_cons_cons, List.map_cons, eval_xor, map_zipWith_xor w as bs]
  | [], _ => rfl
  | _ :: _, [] => rfl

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

/-- The value relation of a lowered word. -/
def Holds (w : Nat → BitVec 64) (ls : List SlabLin) (x : U256) : Prop :=
  ls.length = 4 ∧ linsVal w ls = x.toNat

theorem Holds.limbs {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256} (h : Holds w ls x) :
    ls.map (·.eval w) = u256Limbs x := limbs_of_linsVal h.1 h.2

theorem Holds.of_limbs {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256}
    (h : ls.map (·.eval w) = u256Limbs x) : Holds w ls x := by
  refine ⟨?_, linsVal_limbs h⟩
  have := congrArg List.length h
  simpa [u256Limbs] using this

theorem holds_flag {w : Nat → BitVec 64} {f : SlabLin} {b : Bool}
    (hf : (f.eval w).toNat = if b then 1 else 0) : Holds w (flagLins f) (if b then 1 else 0) :=
  ⟨rfl, by rw [linsVal_flagLins, hf, flag_toNat]⟩

theorem eq_iff_xor_zero {w : Nat → BitVec 64} {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    linsVal w (List.zipWith SlabLin.xor xs ys) = 0 ↔ x = y := by
  rw [linsVal_eq_zero]
  constructor
  · intro h
    apply u256Limbs_inj
    rw [← hx.limbs, ← hy.limbs]
    have hz : ∀ v ∈ (List.zipWith SlabLin.xor xs ys).map (·.eval w), v = 0#64 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact h a ha
    rw [map_zipWith_xor] at hz
    have hl : (xs.map (·.eval w)).length = (ys.map (·.eval w)).length := by
      simp [hx.1, hy.1]
    clear h hx hy
    generalize xs.map (·.eval w) = p at *
    generalize ys.map (·.eval w) = q at *
    induction p generalizing q with
    | nil => cases q <;> simp_all
    | cons a p ih =>
      cases q with
      | nil => simp at hl
      | cons b q =>
        simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
        rw [BitVec.xor_eq_zero_iff.1 hz.1, ih q hz.2 (by simpa using hl)]
  · intro hxy
    subst hxy
    intro a ha
    have hm : a.eval w ∈ (List.zipWith SlabLin.xor xs ys).map (·.eval w) := List.mem_map_of_mem ha
    rw [map_zipWith_xor, hx.limbs, hy.limbs] at hm
    generalize u256Limbs x = p at hm
    induction p with
    | nil => simp at hm
    | cons c p ih =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hm
      rcases hm with h | h
      · rw [h, BitVec.xor_self]
      · exact ih h

theorem select_list (m : BitVec 64) (hm : m = BitVec.allOnes 64 ∨ m = 0#64) :
    ∀ (p q : List (BitVec 64)), p.length = q.length →
      List.zipWith (· ^^^ ·) q (List.zipWith (· &&& ·) (List.replicate p.length m)
        (List.zipWith (· ^^^ ·) p q)) = if m = BitVec.allOnes 64 then p else q
  | [], [], _ => by split <;> rfl
  | a :: p, b :: q, hl => by
    have ih := select_list m hm p q (by simpa using hl)
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih]
    rcases hm with rfl | rfl
    · simp only [ite_true, BitVec.allOnes_and]
      rw [← BitVec.xor_assoc, BitVec.xor_comm b a, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · have : (0#64 : BitVec 64) ≠ BitVec.allOnes 64 := by decide
      simp only [this, ite_false, BitVec.zero_and, BitVec.xor_zero]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- Value semantics of `selectW`. -/
theorem selectW_sound (w : Nat → BitVec 64) (f : SlabLin) (as bs : List SlabLin) (x y : U256)
    (hf : CarryBit w f) (ha : Holds w as x) (hb : Holds w bs y) :
    SlabSound w (selectW f as bs) (fun r => Holds w r (if bit0 w f = 1 then x else y)) := by
  unfold selectW
  apply (materializeW_sound w [f]).step; intro fw hfw
  have hfw1 : fw.length = 1 := by
    have := congrArg List.length hfw; simpa using this
  obtain ⟨g, rfl⟩ : ∃ g, fw = [g] := by
    match fw, hfw1 with
    | [g], _ => exact ⟨g, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfw
  apply (isNonZeroMaskW_sound w g).step; intro m hm
  apply (andW_sound w _ _).step; intro d hd
  apply SlabSound.pure
  apply Holds.of_limbs
  have hxl := ha.limbs
  have hyl := hb.limbs
  rw [map_zipWith_xor, hd, map_zipWith_xor, hxl, hyl, ha.1]
  rw [show (List.replicate 4 m.lin).map (·.eval w) = List.replicate (u256Limbs x).length (m.val w) by
    simp [u256Limbs]]
  have hmask : m.val w = BitVec.allOnes 64 ∨ m.val w = 0#64 := by
    rw [hm]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [select_list (m.val w) hmask (u256Limbs x) (u256Limbs y) rfl]
  rw [hm, show g.val w = f.eval w from hfw]
  rcases carryBit_cases hf with ⟨he, hbit⟩ | ⟨he, hbit⟩
  · rw [he, hbit, if_pos rfl]
    have : (0#64 : BitVec 64) ≠ BitVec.allOnes 64 := by decide
    rw [if_neg this, if_neg (by decide)]
  · rw [he, hbit]
    have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    rw [if_neg h10, if_pos rfl, if_pos rfl]

theorem toNat_eq_zero_iff (x : U256) : x.toNat = 0 ↔ x = 0 := by
  constructor
  · intro h; apply U256.toNat_inj; rw [h]; rfl
  · intro h; rw [h]; rfl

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
    simp only [Supported, Bool.true_and] at hs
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
    simp only [Supported, Bool.true_and] at hs
    apply (compileE_sound w env ins hins a hs).step; intro x hx
    apply SlabSound.pure
    refine ⟨by simp [notLins, hx.1], ?_⟩
    show linsVal w (notLins x) = (~~~ a.eval env).toNat
    rw [linsVal_notLins, hx.1, hx.2, U256.toNat_complement]
  | .op2 .add a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    refine (addW_sound w x y (by rw [hx.1, hy.1])).weaken fun r ⟨hl, hv⟩ => ?_
    refine ⟨by rw [hl, hx.1], ?_⟩
    show _ = (a.eval env + b.eval env).toNat
    rw [hv, hx.1, hx.2, hy.2, U256.toNat_add]; rfl
  | .op2 .sub a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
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
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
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
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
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
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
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
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    refine (andW_sound w x y).weaken fun r hr => ?_
    apply Holds.of_limbs
    show _ = u256Limbs (U256.and (a.eval env) (b.eval env))
    rw [hr, hx.limbs, hy.limbs, u256Limbs_and]
  | .op2 .xor a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
    apply (compileE_sound w env ins hins a hs.1).step; intro x hx
    apply (compileE_sound w env ins hins b hs.2).step; intro y hy
    apply SlabSound.pure
    apply Holds.of_limbs
    show _ = u256Limbs (U256.xor (a.eval env) (b.eval env))
    rw [map_zipWith_xor, hx.limbs, hy.limbs, u256Limbs_xor]
  | .op2 .or a b, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    rw [compileE, hf]
    simp only [Supported, Bool.true_and, Bool.and_eq_true] at hs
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
  | .word _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .rdsize _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .op3 _ _ _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .op1 .clz _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op1 .blobhash _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op1 .blockhash _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .exp _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .mul _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .div _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .mod _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .sdiv _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .smod _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .slt _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .sgt _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .byte _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .signextend _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .shl _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .shr _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
  | .op2 .sar _ _, hs =>
    refine compileE_cases w env ins hins _ (fun hf => ?_)
    simp [Supported] at hs
termination_by sizeOf e

end Dreggference.Evm.Sym
